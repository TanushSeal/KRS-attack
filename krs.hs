{-# LANGUAGE MultiParamTypeClasses  #-}
{-# LANGUAGE FunctionalDependencies #-}
{-# LANGUAGE FlexibleInstances      #-}
{-# LANGUAGE BangPatterns           #-}

{- |
Lecture Demonstration: Theorem 2 Attack on Fiat-Shamir GKR
Paper: "How to Prove False Statements: Practical Attacks on Fiat-Shamir"
       (Khovratovich, Rothblum, Soukhanov, 2025)

Demonstrates end-to-end:
  1. A real finite field F_p (p = 10^9 + 7 = 11 mod 12, so -1 is QNR and x^3 is a bijection).
  2. A real strong Fiat-Shamir GKR argument (sumcheck + line restriction + MLPCS + circuit digest).
  3. Automatic compilation of Construction 2 (C* = IF-THEN-ELSE o C_1) into a layered circuit.
  4. Functional equivalence verification: C*(x, w) == C(x, w) for all (x, w).
  5. Forging an accepting proof for a mathematically IMPOSSIBLE claim:
       C*( (1,1), w ) == (0,0)  <==>  w_0^2 = -1 and w_1^2 = -1 in F_p.
-}

module Main where

import           Control.Monad      (foldM, when, zipWithM)
import           Data.Bits          (shiftL)
import qualified Data.IntMap.Strict as IM
import qualified Data.Map.Strict    as M

--------------------------------------------------------------------------------
-- 1. Finite Field F_p (p = 10^9 + 7)
--------------------------------------------------------------------------------

-- p = 1000000007 satisfies:
--   * p mod 4 == 3  =>  -1 is a quadratic non-residue (w^2 + 1 = 0 has NO solution!)
--   * p mod 3 == 2  =>  gcd(3, p-1) = 1, so x |-> x^3 is a bijection (clean MiMC S-box)
prime :: Integer
prime = 1000000007

newtype Fp = Fp { unFp :: Integer }
  deriving (Eq, Ord)

instance Show Fp where
  show (Fp x) = show x

mkFp :: Integer -> Fp
mkFp !x = Fp (x `mod` prime)

instance Num Fp where
  Fp a + Fp b   = mkFp (a + b)
  Fp a - Fp b   = mkFp (a - b)
  Fp a * Fp b   = mkFp (a * b)
  negate (Fp a) = mkFp (negate a)
  abs           = id
  signum (Fp 0) = Fp 0
  signum _      = Fp 1
  fromInteger   = mkFp

fpPow :: Fp -> Integer -> Fp
fpPow _ 0 = 1
fpPow b e
  | even e    = let !h = fpPow b (e `div` 2) in h * h
  | otherwise = b * fpPow b (e - 1)

fpInv :: Fp -> Fp
fpInv (Fp 0) = error "fpInv: division by zero"
fpInv a      = fpPow a (prime - 2)

--------------------------------------------------------------------------------
-- 2. Tagless-Final Arithmetic DSL (Runs both concretely on Fp AND as a Circuit!)
--------------------------------------------------------------------------------

class Monad m => ArithM m a | m -> a where
  cConst :: Fp -> m a
  cAdd   :: a -> a -> m a
  cSub   :: a -> a -> m a
  cMul   :: a -> a -> m a

cNeg :: ArithM m a => a -> m a
cNeg x = do
  z <- cConst 0
  cSub z x

-- Concrete evaluator monad
newtype Id a = Id { runId :: a }

instance Functor Id where
  fmap f (Id x) = Id (f x)

instance Applicative Id where
  pure = Id
  Id f <*> Id x = Id (f x)

instance Monad Id where
  Id x >>= k = k x

instance ArithM Id Fp where
  cConst   = return
  cAdd x y = return (x + y)
  cSub x y = return (x - y)
  cMul x y = return (x * y)

-- Balanced binary tree reduction keeps circuit depth logarithmic
treeSumM :: ArithM m a => [a] -> m a
treeSumM []  = cConst 0
treeSumM [x] = return x
treeSumM xs  = pairUp xs >>= treeSumM
  where
    pairUp []       = return []
    pairUp [x]      = return [x]
    pairUp (x:y:zs) = do s <- cAdd x y; rest <- pairUp zs; return (s : rest)

treeProdM :: ArithM m a => [a] -> m a
treeProdM []  = cConst 1
treeProdM [x] = return x
treeProdM xs  = pairUp xs >>= treeProdM
  where
    pairUp []       = return []
    pairUp [x]      = return [x]
    pairUp (x:y:zs) = do p <- cMul x y; rest <- pairUp zs; return (p : rest)

accumM :: ArithM m a => Int -> [(Int, a)] -> m [a]
accumM n pairs = do
  let grouped = IM.fromListWith (++) [(i, [v]) | (i, v) <- pairs]
  z <- cConst 0
  mapM (\i -> case IM.lookup i grouped of
                Nothing -> return z
                Just vs -> treeSumM vs) [0 .. n - 1]

--------------------------------------------------------------------------------
-- 3. Layered Arithmetic Circuits & Bottom-Up Circuit Compiler
--------------------------------------------------------------------------------

data Gate
  = GConst !Fp
  | GCopy  !Int
  | GAdd   !Int !Int
  | GSub   !Int !Int
  | GMul   !Int !Int
  deriving (Eq, Show)

-- GKR layer convention:
--   lcLayers !! 0       = output layer
--   lcLayers !! (D - 1) = layer reading directly from the input layer (layer D)
--   Input layer has size 2 ^ lcInputVars.
data LayeredCircuit = LayeredCircuit
  { lcInputVars :: !Int
  , lcLayers    :: ![[Gate]]
  } deriving (Eq, Show)

data Wire
  = WNode  !Int !Int  -- (builderDepth >= 0, wireIndex)
  | WConst !Fp        -- compile-time constant (folded automatically)
  deriving (Eq, Show)

data CBState = CBState
  { cbLayers     :: !(IM.IntMap (Int, [Gate]))       -- depth -> (count, reversed gates)
  , cbConstCache :: !(IM.IntMap (M.Map Fp Int))      -- depth -> (const -> idx)
  , cbRelayCache :: !(M.Map (Int, Int) Int)          -- (srcDepth, srcIdx) -> idx at srcDepth+1
  }

emptyCBState :: CBState
emptyCBState = CBState IM.empty IM.empty M.empty

newtype CB a = CB { runCB :: CBState -> (a, CBState) }

instance Functor CB where
  fmap f (CB g) = CB $ \s -> let (x, s') = g s in (f x, s')

instance Applicative CB where
  pure x = CB $ \s -> (x, s)
  CB gf <*> CB gx = CB $ \s ->
    let (f, s1) = gf s
        (x, s2) = gx s1
    in (f x, s2)

instance Monad CB where
  CB gx >>= k = CB $ \s ->
    let (x, s1) = gx s
    in runCB (k x) s1

addGate :: Int -> Gate -> CB Int
addGate d gate = CB $ \st ->
  let (cnt, revGs) = IM.findWithDefault (0, []) d (cbLayers st)
      !newLayers   = IM.insert d (cnt + 1, gate : revGs) (cbLayers st)
  in (cnt, st { cbLayers = newLayers })

emitConstAt :: Int -> Fp -> CB Int
emitConstAt d c = CB $ \st ->
  let layerMap = IM.findWithDefault M.empty d (cbConstCache st)
  in case M.lookup c layerMap of
       Just idx -> (idx, st)
       Nothing  ->
         let (idx, st1) = runCB (addGate d (GConst c)) st
             newMap     = M.insert c idx layerMap
             newCache   = IM.insert d newMap (cbConstCache st1)
         in (idx, st1 { cbConstCache = newCache })

relayOneStep :: Int -> Int -> CB Int
relayOneStep d i = CB $ \st ->
  case M.lookup (d, i) (cbRelayCache st) of
    Just idx -> (idx, st)
    Nothing  ->
      let (idx, st1) = runCB (addGate (d + 1) (GCopy i)) st
          newCache   = M.insert (d, i) idx (cbRelayCache st1)
      in (idx, st1 { cbRelayCache = newCache })

relayTo :: Int -> Wire -> CB Int
relayTo targetD (WNode d i)
  | d == targetD = return i
  | d <  targetD = do
      i' <- relayOneStep d i
      relayTo targetD (WNode (d + 1) i')
  | otherwise    = error "relayTo: cannot relay backwards"
relayTo _ (WConst _) = error "relayTo: unexpected WConst"

emitBinOp :: (Int -> Int -> Gate) -> Wire -> Wire -> CB Wire
emitBinOp mkGate (WNode d1 i1) (WNode d2 i2) = do
  let d = max d1 d2
  i1' <- relayTo d (WNode d1 i1)
  i2' <- relayTo d (WNode d2 i2)
  idx <- addGate (d + 1) (mkGate i1' i2')
  return (WNode (d + 1) idx)
emitBinOp mkGate (WNode d i) (WConst c) = do
  let d' = max 1 d
  i'  <- relayTo d' (WNode d i)
  ci  <- emitConstAt d' c
  idx <- addGate (d' + 1) (mkGate i' ci)
  return (WNode (d' + 1) idx)
emitBinOp mkGate (WConst c) (WNode d i) = do
  let d' = max 1 d
  ci  <- emitConstAt d' c
  i'  <- relayTo d' (WNode d i)
  idx <- addGate (d' + 1) (mkGate ci i')
  return (WNode (d' + 1) idx)
emitBinOp _ (WConst _) (WConst _) =
  error "emitBinOp: constants must be folded first"

instance ArithM CB Wire where
  cConst = return . WConst

  cAdd (WConst a) (WConst b) = return (WConst (a + b))
  cAdd (WConst 0) w          = return w
  cAdd w          (WConst 0) = return w
  cAdd w1         w2         = emitBinOp GAdd w1 w2

  cSub (WConst a) (WConst b) = return (WConst (a - b))
  cSub w          (WConst 0) = return w
  cSub w1         w2         = emitBinOp GSub w1 w2

  cMul (WConst a) (WConst b) = return (WConst (a * b))
  cMul (WConst 0) _          = return (WConst 0)
  cMul _          (WConst 0) = return (WConst 0)
  cMul (WConst 1) w          = return w
  cMul w          (WConst 1) = return w
  cMul w1         w2         = emitBinOp GMul w1 w2

nextPow2 :: Int -> Int
nextPow2 n = head (dropWhile (< max 2 n) (iterate (* 2) 1))

log2Int :: Int -> Int
log2Int 1 = 0
log2Int n = 1 + log2Int (n `div` 2)

padLayer :: [Gate] -> [Gate]
padLayer gs = gs ++ replicate (nextPow2 (length gs) - length gs) (GConst 0)

-- Finalize a CB computation into GKR-ordered layers (output layer first).
-- All output wires are placed in exact order in the top layer.
compileToLayers :: CB [Wire] -> [[Gate]]
compileToLayers comp =
  let (outWires, st0) = runCB comp emptyCBState
      maxWireD        = maximum (1 : [d | WNode d _ <- outWires])
      outD            = maxWireD + 1
      -- Intermediate (dead) computations may have produced gates at depths
      -- >= outD. No output depends on them, so discard them: otherwise they
      -- would be mixed into the output layer and shift the output wires.
      st1 = st0 { cbLayers     = IM.filterWithKey (\d _ -> d < outD) (cbLayers st0)
                , cbConstCache = IM.filterWithKey (\d _ -> d < outD) (cbConstCache st0)
                , cbRelayCache = M.filterWithKey (\(d, _) _ -> d + 1 < outD) (cbRelayCache st0)
                }
      emitOut (WConst c)  = addGate outD (GConst c) >> return ()
      emitOut w@(WNode{}) = do
        i' <- relayTo maxWireD w
        _  <- addGate outD (GCopy i')
        return ()
      (_, stFinal)    = runCB (mapM_ emitOut outWires) st1
      getLayer d      = case IM.lookup d (cbLayers stFinal) of
                          Nothing       -> padLayer []
                          Just (_, rev) -> padLayer (reverse rev)
  in [getLayer d | d <- [outD, outD - 1 .. 1]]

-- Evaluate a layered circuit polymorphically (works on both Fp and Wire!)
evalGateM :: ArithM m a => [a] -> Gate -> m a
evalGateM _    (GConst c) = cConst c
evalGateM prev (GCopy x)  = return (prev !! x)
evalGateM prev (GAdd x y) = cAdd (prev !! x) (prev !! y)
evalGateM prev (GSub x y) = cSub (prev !! x) (prev !! y)
evalGateM prev (GMul x y) = cMul (prev !! x) (prev !! y)

evalLayersM :: ArithM m a => [[Gate]] -> [a] -> m [[a]]
evalLayersM [] inputs = return [inputs]
evalLayersM (layer : rest) inputs = do
  below <- evalLayersM rest inputs
  curr  <- mapM (evalGateM (head below)) layer
  return (curr : below)

evalCircuitTrace :: LayeredCircuit -> [Fp] -> [[Fp]]
evalCircuitTrace lc inputs = runId (evalLayersM (lcLayers lc) inputs)

evalCircuit :: LayeredCircuit -> [Fp] -> [Fp]
evalCircuit lc inputs = head (evalCircuitTrace lc inputs)

--------------------------------------------------------------------------------
-- 4. Algebraic Fiat-Shamir Hash (MiMC Sponge) & MLPCS
--------------------------------------------------------------------------------

-- 3-round MiMC permutation: z |-> (z + c_k)^3 (bijection on F_{10^9+7}, degree 27)
mimcConstants :: [Fp]
mimcConstants = [mkFp 0x1234567, mkFp 0x89abcdef, mkFp 0x13579bdf]

mimcPerm :: ArithM m a => a -> m a
mimcPerm z0 = foldM step z0 mimcConstants
  where
    step z c = do
      rc <- cConst c
      t  <- cAdd z rc
      t2 <- cMul t t
      cMul t2 t

newtype Transcript a = Transcript { trState :: a }
  deriving (Show)

trInit :: ArithM m a => Fp -> m (Transcript a)
trInit salt = Transcript <$> cConst salt

trAbsorb :: ArithM m a => Transcript a -> a -> m (Transcript a)
trAbsorb (Transcript st) x = do
  s <- cAdd st x
  Transcript <$> mimcPerm s

trAbsorbMany :: ArithM m a => Transcript a -> [a] -> m (Transcript a)
trAbsorbMany = foldM trAbsorb

trSqueeze :: ArithM m a => Transcript a -> m (a, Transcript a)
trSqueeze (Transcript st) = do
  one <- cConst 1
  s   <- cAdd st one
  out <- mimcPerm s
  return (out, Transcript out)

-- Strong Fiat-Shamir circuit digest <C>: hashes the full gate-by-gate description of C
circuitDigest :: Fp -> LayeredCircuit -> Fp
circuitDigest fsSalt lc =
  let domainSep = mkFp 9999991
      encGate (GConst c) = [0, c]
      encGate (GCopy x)  = [1, mkFp (fromIntegral x)]
      encGate (GAdd x y) = [2, mkFp (fromIntegral x), mkFp (fromIntegral y)]
      encGate (GSub x y) = [3, mkFp (fromIntegral x), mkFp (fromIntegral y)]
      encGate (GMul x y) = [4, mkFp (fromIntegral x), mkFp (fromIntegral y)]
      encLayer gs = mkFp (fromIntegral (length gs)) : concatMap encGate gs
      flat = [domainSep, mkFp (fromIntegral (lcInputVars lc)),
              mkFp (fromIntegral (length (lcLayers lc)))]
             ++ concatMap encLayer (lcLayers lc)
      tr0 = runId (trInit fsSalt)
      tr1 = runId (trAbsorbMany tr0 flat)
  in fst (runId (trSqueeze tr1))

-- Multilinear Polynomial Commitment Scheme (MLPCS)
-- Algebraic hash-based commitment computable in a low-depth arithmetic circuit.
-- (Any concrete MLPCS expressible as an arithmetic circuit yields the same attack.)
mlpcsCommit :: ArithM m a => Fp -> [a] -> m a
mlpcsCommit pcsKey ws = do
  tr0 <- trInit pcsKey
  tr1 <- trAbsorbMany tr0 ws
  fst <$> trSqueeze tr1

mlpcsOpen :: [Fp] -> [Fp] -> (Fp, [Fp])
mlpcsOpen w rW = (runId (mleEval w rW), w)

mlpcsVerify :: Fp -> Fp -> [Fp] -> Fp -> [Fp] -> Bool
mlpcsVerify pcsKey alpha rW vW opening =
  length opening == (1 `shiftL` length rW)
    && runId (mlpcsCommit pcsKey opening) == alpha
    && runId (mleEval opening rW) == vW

--------------------------------------------------------------------------------
-- 5. Multilinear Extensions (LSB-First) & Lagrange Interpolation
--------------------------------------------------------------------------------

-- eqTable [r_0, ..., r_{s-1}] has length 2^s where entry idx = prod_k eq(r_k, bit_k(idx)),
-- with bit_0 being the LEAST SIGNIFICANT BIT of idx.
-- Thus index 0 <-> (0,0,...,0) and index 1 <-> (1,0,...,0).
eqTable :: ArithM m a => [a] -> m [a]
eqTable [] = do
  one <- cConst 1
  return [one]
eqTable (r0 : rs) = do
  sub   <- eqTable rs
  one   <- cConst 1
  oneMR <- cSub one r0
  concat <$> mapM (\v -> do a <- cMul oneMR v; b <- cMul r0 v; return [a, b]) sub

mleEval :: ArithM m a => [a] -> [a] -> m a
mleEval vals pt = do
  eqs   <- eqTable pt
  prods <- zipWithM cMul vals eqs
  treeSumM prods

-- Evaluate the unique degree <= (length ys - 1) polynomial through
-- (0, ys!!0), (1, ys!!1), ..., (d, ys!!d) at point x.
-- All denominators are fixed compile-time constants => NO dynamic divisions!
lagrangeEval :: ArithM m a => [a] -> a -> m a
lagrangeEval ys x = do
  let d = length ys - 1
  terms <- mapM (term d) (zip [0 .. d] ys)
  treeSumM terms
  where
    term d (k, yk) = do
      let denom    = product [mkFp (fromIntegral (k - j)) | j <- [0 .. d], j /= k]
          invDenom = fpInv denom
      cInv    <- cConst invDenom
      factors <- mapM (\j -> do cj <- cConst (mkFp (fromIntegral j)); cSub x cj)
                      [j | j <- [0 .. d], j /= k]
      num     <- treeProdM factors
      scaled  <- cMul yk cInv
      cMul scaled num

--------------------------------------------------------------------------------
-- 6. GKR Protocol (Linear-Time Sumcheck + Line Restriction)
--------------------------------------------------------------------------------

data LayerProof a = LayerProof
  { lpSumcheckMsgs :: ![(a, a, a)]  -- (g(0), g(1), g(2)) for each of the 2*s_{i+1} rounds
  , lpValB         :: !a            -- claimed V_{i+1}(b*)
  , lpValC         :: !a            -- claimed V_{i+1}(c*)
  , lpLinePoly     :: ![a]          -- q(0), q(1), ..., q(s_{i+1}) where q(t) = V_{i+1}((1-t)b* + t*c*)
  } deriving (Show)

data FSGKRProof = FSGKRProof
  { pfComm        :: !Fp
  , pfLayerProofs :: ![LayerProof Fp]
  , pfWitnessVal  :: !Fp
  , pfPCSProof    :: ![Fp]
  } deriving (Show)

-- Polymorphic sumcheck prover for sum_{z in {0,1}^s} (A(z)*V(z) + B(z))
sumcheckProve :: ArithM m a
              => Int -> [a] -> [a] -> [a] -> Transcript a
              -> m ([(a, a, a)], [a], a, Transcript a)
sumcheckProve 0 _ [vFinal] _ tr = return ([], [], vFinal, tr)
sumcheckProve 0 _ _        _ _  = error "sumcheckProve: malformed folded array"
sumcheckProve rounds arrA arrV arrB tr = do
  let pairs (p:q:rs) = (p, q) : pairs rs
      pairs _        = []
      pA = pairs arrA
      pV = pairs arrV
      pB = pairs arrB
  two <- cConst 2
  let evalTriple ((a0, a1), (v0, v1), (b0, b1)) = do
        t0 <- cMul a0 v0 >>= (`cAdd` b0)
        t1 <- cMul a1 v1 >>= (`cAdd` b1)
        a2 <- cMul two a1 >>= (`cSub` a0)
        v2 <- cMul two v1 >>= (`cSub` v0)
        b2 <- cMul two b1 >>= (`cSub` b0)
        t2 <- cMul a2 v2 >>= (`cAdd` b2)
        return (t0, t1, t2)
  triples <- mapM evalTriple (zip3 pA pV pB)
  g0 <- treeSumM [x | (x, _, _) <- triples]
  g1 <- treeSumM [y | (_, y, _) <- triples]
  g2 <- treeSumM [z | (_, _, z) <- triples]
  tr1 <- trAbsorbMany tr [g0, g1, g2]
  (rho, tr2) <- trSqueeze tr1
  let foldPair (u0, u1) = do
        diff <- cSub u1 u0
        step <- cMul rho diff
        cAdd u0 step
  arrA' <- mapM foldPair pA
  arrV' <- mapM foldPair pV
  arrB' <- mapM foldPair pB
  (restMsgs, restChals, vFinal, trFinal) <- sumcheckProve (rounds - 1) arrA' arrV' arrB' tr2
  return ((g0, g1, g2) : restMsgs, rho : restChals, vFinal, trFinal)

-- Polymorphic single-layer GKR prover (works on both Fp and Wire!)
gkrLayerProve :: ArithM m a
              => [Gate] -> Int -> [a] -> [a] -> Transcript a
              -> m (LayerProof a, [a], a, Transcript a)
gkrLayerProve gates sNext vNext rCurr tr0 = do
  let nNext = 1 `shiftL` sNext
  eqR <- eqTable rCurr

  -- Phase 1: sum over x in {0,1}^{sNext} (folding out y)
  let phase1Terms (g, gate) =
        let w = eqR !! g
        in case gate of
             GConst _ -> return ([], [])
             GCopy x  -> return ([(x, w)], [])
             GAdd x y -> do wy <- cMul w (vNext !! y); return ([(x, w)], [(x, wy)])
             GSub x y -> do wy <- cMul w (vNext !! y); nwy <- cNeg wy; return ([(x, w)], [(x, nwy)])
             GMul x y -> do wy <- cMul w (vNext !! y); return ([(x, wy)], [])
  p1 <- mapM phase1Terms (zip [0 ..] gates)
  arrA <- accumM nNext (concatMap fst p1)
  arrB <- accumM nNext (concatMap snd p1)
  (msgs1, bStar, vB, tr1) <- sumcheckProve sNext arrA vNext arrB tr0

  -- Phase 2: fix x = b*, sum over y in {0,1}^{sNext}
  eqB <- eqTable bStar
  let phase2Terms (g, gate) =
        let w = eqR !! g
        in case gate of
             GConst _ -> return ([], [])
             GCopy x  -> do wb <- cMul w (eqB !! x); wbvb <- cMul wb vB; return ([], [(0, wbvb)])
             GAdd x y -> do wb <- cMul w (eqB !! x); wbvb <- cMul wb vB; return ([(y, wb)], [(y, wbvb)])
             GSub x y -> do wb <- cMul w (eqB !! x); nwb <- cNeg wb; wbvb <- cMul wb vB; return ([(y, nwb)], [(y, wbvb)])
             GMul x y -> do wb <- cMul w (eqB !! x); wbvb <- cMul wb vB; return ([(y, wbvb)], [])
  p2 <- mapM phase2Terms (zip [0 ..] gates)
  arrC <- accumM nNext (concatMap fst p2)
  arrD <- accumM nNext (concatMap snd p2)
  (msgs2, cStar, vC, tr2) <- sumcheckProve sNext arrC vNext arrD tr1

  -- Line restriction: reduce two claims (b*, vB) and (c*, vC) to one claim (rNext, vNextClaim)
  let evalLineAt k = do
        ck <- cConst (mkFp (fromIntegral k))
        pt <- zipWithM (\b c -> do d <- cSub c b; t <- cMul ck d; cAdd b t) bStar cStar
        mleEval vNext pt
  qsRest <- mapM evalLineAt [2 .. sNext]
  let qs = vB : vC : qsRest
  tr3 <- trAbsorbMany tr2 qs
  (rStar, tr4) <- trSqueeze tr3
  rNext <- zipWithM (\b c -> do d <- cSub c b; t <- cMul rStar d; cAdd b t) bStar cStar
  vNextClaim <- lagrangeEval qs rStar
  return (LayerProof (msgs1 ++ msgs2) vB vC qs, rNext, vNextClaim, tr4)

-- Multi-layer GKR prover (polymorphic)
gkrProveLayers :: ArithM m a
               => [[Gate]] -> [[a]] -> [a] -> Transcript a
               -> m ([LayerProof a], [a], a, Transcript a)
gkrProveLayers [] _ rCurr tr = error "gkrProveLayers: empty layers"
gkrProveLayers [gLayer] [_, vNext] rCurr tr = do
  let sNext = log2Int (length vNext)
  (lp, rNext, vNextClaim, tr') <- gkrLayerProve gLayer sNext vNext rCurr tr
  return ([lp], rNext, vNextClaim, tr')
gkrProveLayers (gLayer : restLayers) (_ : vNext : restVals) rCurr tr = do
  let sNext = log2Int (length vNext)
  (lp, rNext, _, tr1) <- gkrLayerProve gLayer sNext vNext rCurr tr
  (restProofs, rFinal, vFinal, trFinal) <- gkrProveLayers restLayers (vNext : restVals) rNext tr1
  return (lp : restProofs, rFinal, vFinal, trFinal)
gkrProveLayers _ _ _ _ = error "gkrProveLayers: layer/trace length mismatch"

-- Honest end-to-end FS-GKR Prover
proveHonestFSGKR :: Fp -> Fp -> LayeredCircuit -> [Fp] -> [Fp] -> [Fp] -> FSGKRProof
proveHonestFSGKR pcsKey fsSalt lc x w claimedY =
  let psi   = circuitDigest fsSalt lc
      alpha = runId (mlpcsCommit pcsKey w)
      tr0   = runId (trInit fsSalt)
      tr1   = runId (trAbsorbMany tr0 ([psi] ++ x ++ claimedY ++ [alpha]))
      (r0, tr2) = runId (trSqueeze tr1)
      trace = evalCircuitTrace lc (x ++ w)
      (layerProofs, rIn, _, _) = runId (gkrProveLayers (lcLayers lc) trace [r0] tr2)
      (vW, pcsProof) = mlpcsOpen w [head rIn]
  in FSGKRProof alpha layerProofs vW pcsProof

-- Honest end-to-end FS-GKR Verifier (completely oblivious to any attack!)
verifySumcheck :: [(Fp, Fp, Fp)] -> Fp -> Transcript Fp
               -> Either String (Fp, [Fp], Transcript Fp)
verifySumcheck [] claim tr = Right (claim, [], tr)
verifySumcheck ((g0, g1, g2) : rest) claim tr = do
  when (g0 + g1 /= claim) $
    Left ("Sumcheck round check failed: g(0)+g(1) = " ++ show (g0 + g1) ++ " /= " ++ show claim)
  let tr1        = runId (trAbsorbMany tr [g0, g1, g2])
      (rho, tr2) = runId (trSqueeze tr1)
      nextClaim  = runId (lagrangeEval [g0, g1, g2] rho)
  (finalClaim, chals, trFinal) <- verifySumcheck rest nextClaim tr2
  return (finalClaim, rho : chals, trFinal)

gkrLayerVerify :: [Gate] -> Int -> [Fp] -> Fp -> LayerProof Fp -> Transcript Fp
               -> Either String ([Fp], Fp, Transcript Fp)
gkrLayerVerify gates sNext rCurr claim0 (LayerProof scMsgs vB vC qs) tr0 = do
  let eqR       = runId (eqTable rCurr)
      constVal  = sum [eqR !! g * c | (g, GConst c) <- zip [0 ..] gates]
      initClaim = claim0 - constVal
  when (length scMsgs /= 2 * sNext) $
    Left "Sumcheck message count mismatch"
  (finalClaim, chals, tr1) <- verifySumcheck scMsgs initClaim tr0
  let (bStar, cStar) = splitAt sNext chals
      eqB      = runId (eqTable bStar)
      eqC      = runId (eqTable cStar)
      copyEval = sum [eqR !! g * eqB !! x * eqC !! 0 | (g, GCopy x)  <- zip [0 ..] gates]
      addEval  = sum [eqR !! g * eqB !! x * eqC !! y | (g, GAdd x y) <- zip [0 ..] gates]
      subEval  = sum [eqR !! g * eqB !! x * eqC !! y | (g, GSub x y) <- zip [0 ..] gates]
      mulEval  = sum [eqR !! g * eqB !! x * eqC !! y | (g, GMul x y) <- zip [0 ..] gates]
      expected = copyEval * vB
               + addEval  * (vB + vC)
               + subEval  * (vB - vC)
               + mulEval  * (vB * vC)
  when (finalClaim /= expected) $
    Left ("Sumcheck final check failed: got " ++ show finalClaim ++ ", expected " ++ show expected)
  when (length qs /= sNext + 1) $
    Left "Line restriction polynomial has wrong length"
  when (head qs /= vB || (qs !! 1) /= vC) $
    Left "Line restriction endpoint mismatch (q(0) /= vB or q(1) /= vC)"
  let tr2          = runId (trAbsorbMany tr1 qs)
      (rStar, tr3) = runId (trSqueeze tr2)
      rNext        = zipWith (\b c -> b + rStar * (c - b)) bStar cStar
      vNextClaim   = runId (lagrangeEval qs rStar)
  return (rNext, vNextClaim, tr3)

verifyFSGKR :: Fp -> Fp -> LayeredCircuit -> [Fp] -> [Fp] -> FSGKRProof -> Either String ()
verifyFSGKR pcsKey fsSalt lc x y (FSGKRProof alpha layerProofs vW pcsProof) = do
  let layers = lcLayers lc
      depth  = length layers
  when (length x /= 2 || length y /= 2) $
    Left "Expected x in F^2 and y in F^2"
  when (length layerProofs /= depth) $
    Left "Proof layer count does not match circuit depth"
  let psi       = circuitDigest fsSalt lc
      tr0       = runId (trInit fsSalt)
      tr1       = runId (trAbsorbMany tr0 ([psi] ++ x ++ y ++ [alpha]))
      (r0, tr2) = runId (trSqueeze tr1)
      claim0    = runId (mleEval y [r0])
      step (rCurr, claimCurr, trCurr) (i, gLayer, lp) =
        let sNext = if i + 1 < depth
                      then log2Int (length (layers !! (i + 1)))
                      else lcInputVars lc
        in gkrLayerVerify gLayer sNext rCurr claimCurr lp trCurr
  (rIn, vIn, _) <- foldM step ([r0], claim0, tr2) (zip3 [0 ..] layers layerProofs)
  -- Input layer is [x0, x1, w0, w1] (LSB-first):
  --   MLE([x0, x1, w0, w1])(rIn0, rIn1) = (1 - rIn1)*MLE(x)(rIn0) + rIn1*MLE(w)(rIn0)
  let rIn0       = rIn !! 0
      rIn1       = rIn !! 1
      vX         = runId (mleEval x [rIn0])
      expectedIn = (1 - rIn1) * vX + rIn1 * vW
  when (expectedIn /= vIn) $
    Left ("Input layer MLE mismatch: expected " ++ show expectedIn ++ ", got " ++ show vIn)
  when (not (mlpcsVerify pcsKey alpha [rIn0] vW pcsProof)) $
    Left "MLPCS opening verification failed"
  return ()

--------------------------------------------------------------------------------
-- 7. Construction 2 & Theorem 2 Attack
--------------------------------------------------------------------------------

-- Fixed 3-layer arithmetic circuit for IF-THEN-ELSE(a, b, c0, c1, d0, d1, 0, 0):
--   out_i = (a - b) * (c_i - d_i) + d_i
-- If a == b     => outputs (d0, d1)
-- If a == b + 1 => outputs (c0, c1)
ifteLayers :: [[Gate]]
ifteLayers =
  [ -- Layer 0 (size 2, output): (a-b)*(c_i-d_i) + d_i
    [ GAdd 0 2
    , GAdd 1 3
    ]
    -- Layer 1 (size 4): products and relayed d_i
  , [ GMul 0 1
    , GMul 0 2
    , GCopy 3
    , GCopy 4
    ]
    -- Layer 2 (size 8, reads from u = [a, b, c0, c1, d0, d1, 0, 0])
  , [ GSub 0 1   -- 0: a - b
    , GSub 2 4   -- 1: c0 - d0
    , GSub 3 5   -- 2: c1 - d1
    , GCopy 4    -- 3: d0
    , GCopy 5    -- 4: d1
    , GConst 0   -- 5: 0
    , GConst 0   -- 6: 0
    , GConst 0   -- 7: 0
    ]
  ]

-- Target circuit C(x, w) = (w_0^2 + x_0, w_1^2 + x_1)
-- Written polymorphically so we can both evaluate C and embed C inside C*!
targetCircuit :: ArithM m a => [a] -> [a] -> m [a]
targetCircuit [x0, x1] [w0, w1] = do
  w0sq <- cMul w0 w0
  w1sq <- cMul w1 w1
  y0   <- cAdd w0sq x0
  y1   <- cAdd w1sq x1
  return [y0, y1]
targetCircuit _ _ = error "targetCircuit: expected x in F^2, w in F^2"

-- Construction 2: Build C* = IF-THEN-ELSE o C_1 functionally equivalent to targetCircuit
buildAttackCircuit :: Fp -> Fp -> [Fp] -> LayeredCircuit
buildAttackCircuit pcsKey fsSalt yStar =
  let c1Layers = compileToLayers $ do
        -- Input layer wires at builder-depth 0: [x0, x1, w0, w1]
        let x0 = WNode 0 0
            x1 = WNode 0 1
            w0 = WNode 0 2
            w1 = WNode 0 3
        -- Step 1: y = C(x, w)
        y <- targetCircuit [x0, x1] [w0, w1]

        -- Step 2: gamma = g(x, w, y)
        --   (2.1) Interpret w_0 as circuit digest psi
        let psi = w0
        --   (2.2) alpha = comm(w)
        alpha <- mlpcsCommit pcsKey [w0, w1]
        --   (2.3) r = h(psi, x, y*, alpha)
        yStarW <- mapM cConst yStar
        tr0    <- trInit fsSalt
        tr1    <- trAbsorbMany tr0 ([psi, x0, x1] ++ yStarW ++ [alpha])
        (r0, tr2) <- trSqueeze tr1
        --   (2.4) Simulate honest GKR prover for IF-THEN-ELSE on u_fake = (0, 0, y, y*, 0, 0)
        z <- cConst 0
        let uFake = [z, z, y !! 0, y !! 1, yStarW !! 0, yStarW !! 1, z, z]
        ifteTrace <- evalLayersM ifteLayers uFake
        (_, rPrime, _, _) <- gkrProveLayers ifteLayers ifteTrace [r0] tr2
        --   (2.5) gamma = first coordinate of r'
        let gamma = head rPrime

        -- Step 3: u_real = (gamma, gamma - 1, y, y*, 0, 0)
        one         <- cConst 1
        gammaMinus1 <- cSub gamma one
        return [gamma, gammaMinus1, y !! 0, y !! 1, yStarW !! 0, yStarW !! 1, z, z]

  in LayeredCircuit
       { lcInputVars = 2
       , lcLayers    = ifteLayers ++ c1Layers
       }

-- Theorem 2 Forgery Algorithm: produces an accepting proof for C*(x*, w) == y*
forgeTheorem2Proof :: Fp -> Fp -> LayeredCircuit -> [Fp] -> [Fp] -> (FSGKRProof, [Fp], [Fp], [Fp], [Fp], Fp, Fp)
forgeTheorem2Proof pcsKey fsSalt cStar xStar yStar =
  let -- Prover sets witness w = (<C*>, 0)
      psi   = circuitDigest fsSalt cStar
      wAtk  = [psi, 0]
      alpha = runId (mlpcsCommit pcsKey wAtk)
      yReal = runId (targetCircuit xStar wAtk)

      -- Initial Fiat-Shamir challenge r0
      tr0       = runId (trInit fsSalt)
      tr1       = runId (trAbsorbMany tr0 ([psi] ++ xStar ++ yStar ++ [alpha]))
      (r0, tr2) = runId (trSqueeze tr1)

      -- Phase 2 (IF-THEN-ELSE, layers 0..2): run HONEST GKR prover on u_fake!
      uFake     = [0, 0, yReal !! 0, yReal !! 1, yStar !! 0, yStar !! 1, 0, 0]
      ifteTrace = runId (evalLayersM ifteLayers uFake)
      (proofsIFTE, rPrime, vFakeAtRPrime, trAfterIFTE) =
        runId (gkrProveLayers ifteLayers ifteTrace [r0] tr2)

      -- Phase 1 (C_1, layers 3..D-1): run HONEST GKR prover on the REAL trace of C_1(x*, w)!
      c1Layers  = drop (length ifteLayers) (lcLayers cStar)
      c1Trace   = runId (evalLayersM c1Layers (xStar ++ wAtk))
      uReal     = head c1Trace
      vRealAtRPrime = runId (mleEval uReal rPrime)

      (proofsC1, rIn, _, _) =
        runId (gkrProveLayers c1Layers c1Trace rPrime trAfterIFTE)

      -- Step 5: Honest MLPCS opening for w_attack at rIn_0
      (vW, pcsProof) = mlpcsOpen wAtk [head rIn]
      proof = FSGKRProof alpha (proofsIFTE ++ proofsC1) vW pcsProof
  in (proof, wAtk, uFake, uReal, rPrime, vFakeAtRPrime, vRealAtRPrime)

--------------------------------------------------------------------------------
-- 8. Lecture Demonstration Driver
--------------------------------------------------------------------------------

main :: IO ()
main = do
  let pcsKey = mkFp 424242
      fsSalt = mkFp 13371337
      xStar  = [1, 1]
      yStar  = [0, 0]

  putStrLn "======================================================================"
  putStrLn "  THEOREM 2 ATTACK ON FIAT-SHAMIR GKR (Khovratovich-Rothblum-Soukhanov)"
  putStrLn "======================================================================"

  -- 1. Show the false statement
  let eulerCheck = fpPow (mkFp (-1)) ((prime - 1) `div` 2)
  putStrLn $ "\n[1] Setup & Impossible Statement"
  putStrLn $ "    Field prime p        = " ++ show prime ++ " (p mod 4 = " ++ show (prime `mod` 4) ++ ")"
  putStrLn $ "    Euler's criterion    : (-1)^((p-1)/2) = " ++ show eulerCheck ++ " (= -1 mod p)"
  putStrLn $ "    Target circuit C     : C(x, w) = (w_0^2 + x_0, w_1^2 + x_1)"
  putStrLn $ "    Public input x*      = " ++ show xStar
  putStrLn $ "    Claimed output y*    = " ++ show yStar
  putStrLn $ "    Mathematical truth   : FALSE (no w in F_p^2 satisfies w_0^2 = -1, w_1^2 = -1)"

  -- 2. Construct C*
  putStrLn "\n[2] Compiling Backdoored Circuit C* = IF-THEN-ELSE o C_1 (Construction 2)..."
  let cStar      = buildAttackCircuit pcsKey fsSalt yStar
      depth      = length (lcLayers cStar)
      totalGates = sum (map length (lcLayers cStar))
      maxWidth   = maximum (map length (lcLayers cStar))
      digestC    = circuitDigest fsSalt cStar
  putStrLn $ "    Depth of C*          = " ++ show depth ++ " layers"
  putStrLn $ "    Total padded gates   = " ++ show totalGates ++ " (max layer width = " ++ show maxWidth ++ ")"
  putStrLn $ "    Circuit digest <C*>  = " ++ show digestC

  -- 3. Verify functional equivalence
  putStrLn "\n[3] Verifying Functional Equivalence: C*(x, w) == C(x, w)"
  let testCases =
        [ ([1, 1], [digestC, 0])   -- the exact attack witness!
        , ([1, 1], [0, 0])
        , ([7, 9], [123, 456])
        , ([999, 12345], [55555, 77777])
        ]
      checkEq (x, w) = do
        let yC  = runId (targetCircuit x w)
            yCs = evalCircuit cStar (x ++ w)
        putStrLn $ "    x=" ++ show x ++ ", w=" ++ show w
                ++ "  =>  C=" ++ show yC ++ ", C*=" ++ show yCs
                ++ "  [equal=" ++ show (yC == yCs) ++ "]"
  mapM_ checkEq testCases

  -- 4. Sanity check: honest prover on TRUE vs FALSE claims
  putStrLn "\n[4] Verifier Sanity Checks (Honest Prover)"
  let wAtk       = [digestC, 0]
      yTrue      = evalCircuit cStar (xStar ++ wAtk)
      honestGood = proveHonestFSGKR pcsKey fsSalt cStar xStar wAtk yTrue
      honestBad  = proveHonestFSGKR pcsKey fsSalt cStar xStar wAtk yStar
  putStrLn $ "    Honest proof for TRUE  claim C*(x*, w) = " ++ show yTrue ++ " : "
          ++ either ("REJECTED: " ++) (const "ACCEPTED")
                    (verifyFSGKR pcsKey fsSalt cStar xStar yTrue honestGood)
  putStrLn $ "    Honest proof for FALSE claim C*(x*, w) = " ++ show yStar ++ " : "
          ++ either ("REJECTED (" ++) (const "ACCEPTED")
                    (verifyFSGKR pcsKey fsSalt cStar xStar yStar honestBad) ++ ")"

  -- 5. Mount Theorem 2 attack
  putStrLn "\n[5] Mounting Theorem 2 Attack on FALSE Claim: exists w s.t. C*(x*, w) = (0, 0)"
  let (forgedProof, _, uFake, uReal, rPrime, vFake, vReal) =
        forgeTheorem2Proof pcsKey fsSalt cStar xStar yStar
  putStrLn $ "    Attack witness w     = (<C*>, 0) = " ++ show wAtk
  putStrLn $ "    Actual C*(x*, w)     = " ++ show yTrue ++ "  (NOT (0, 0)!)"
  putStrLn $ "    IF-THEN-ELSE point r'= " ++ show rPrime
  putStrLn $ "    u_fake (Phase 2)     = " ++ show uFake
  putStrLn $ "    u_real (Phase 1)     = " ++ show uReal
  putStrLn $ "    Notice u_real[0] == r'[0] (gamma = " ++ show (head uReal) ++ ")!"
  putStrLn $ "    Proposition 7 check  :"
  putStrLn $ "      MLE(u_fake)(r')    = " ++ show vFake
  putStrLn $ "      MLE(u_real)(r')    = " ++ show vReal
  putStrLn $ "      Exact collision?   = " ++ show (vFake == vReal)

  -- 6. Run the completely honest strong-FS GKR verifier
  putStrLn "\n[6] Running Honest Strong Fiat-Shamir GKR Verifier on Forged Proof..."
  case verifyFSGKR pcsKey fsSalt cStar xStar yStar forgedProof of
    Right ()  -> putStrLn "    >>> VERIFIER RESULT: ACCEPTED!! (False statement proved!) <<<"
    Left  err -> putStrLn $ "    >>> VERIFIER RESULT: REJECTED: " ++ err ++ " <<<"
