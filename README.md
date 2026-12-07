# Proving a false statement to an honest verifier

A working demonstration, in Haskell, of the **Theorem 2 attack on Fiat–Shamir GKR** from

> D. Khovratovich, R. D. Rothblum, L. Soukhanov,
> *How to Prove False Statements: Practical Attacks on Fiat-Shamir* (2025).

## About

The program builds a non-interactive proof of a **false** statement, and an unmodified,
honest verifier accepts it.

- **The statement.** Over the field F_p with p = 10⁹ + 7, it claims that some witness `w`
  gives `C((1,1), w) = (0,0)`, where `C(x, w) = (w₀² + x₀, w₁² + x₁)`. That would need
  `w₀² = −1`, which is impossible because p ≡ 3 (mod 4).
- **The circuit C\*.** The program builds a circuit `C* = IF-THEN-ELSE ∘ C₁` that computes
  *exactly the same function* as `C`. Inside, `C₁` predicts the Fiat–Shamir challenges of a
  proof about `C*` itself. It reads the circuit's own digest from the witness, which gets
  around *strong* Fiat–Shamir.
- **The forgery.** The cheating prover joins two honest GKR proofs: one for a fake input to
  the IF-THEN-ELSE gadget and one for the real computation of `C₁`. The two proofs meet at a
  point where their multilinear extensions are equal.

Everything is implemented from scratch in a single file of about 800 lines, using only
`base` and `containers`:

- arithmetic in the finite field;
- a circuit compiler: arithmetic written once can either compute numbers or emit layered-circuit
  gates;
- a MiMC sponge hash, a circuit digest and a polynomial commitment;
- the GKR prover and verifier, using a two-phase sumcheck and line restriction;
- the attack itself.

For a step-by-step explanation of the code and the mathematics, see the companion notes
`krs-guide.tex` (build instructions below).

## Files

| File | Contents |
|---|---|
| `krs.hs` | The complete program |
| `krs-guide.tex` | Companion notes for teaching (LaTeX) |
| `README.md` | This file |

## Requirements

**To run the program**

- **GHC 9.x.** Tested with GHC 9.10.3. The easiest way to install it is [GHCup](https://www.haskell.org/ghcup/).
- **The GMP development library**, which GHC needs when linking:
  - Debian/Ubuntu: `sudo apt install libgmp-dev`
  - Fedora: `sudo dnf install gmp-devel`
  - Arch: `sudo pacman -S gmp`
- No other Haskell packages. `containers` ships with GHC, so Cabal and Stack aren't needed.

**To build the notes (optional)**

- A LaTeX distribution such as TeX Live, with the standard packages `amsmath`, `amsthm`,
  `listings`, `tikz`, `booktabs`, `hyperref`, `microtype`, `geometry` and `lmodern`.

## Compiling and running

```sh
ghc -O2 krs.hs
./krs
```

This creates `krs.o`, `krs.hi` and the executable `krs` next to the source. To keep the build
files out of the folder:

```sh
mkdir -p build
ghc -O2 -outputdir build -o build/krs krs.hs
./build/krs
```

The program runs in about a second. It prints six steps and should finish with:

```
[6] Running Honest Strong Fiat-Shamir GKR Verifier on Forged Proof...
    >>> VERIFIER RESULT: ACCEPTED!! (False statement proved!) <<<
```

| Step | What it shows |
|---|---|
| [1] | The statement and why it is false |
| [2] | C\* is built (876 layers, about 24k gates) |
| [3] | C\* agrees with C on test inputs (`equal=True` everywhere) |
| [4] | The verifier works against an honest prover: it accepts the true claim and rejects the false one |
| [5] | The attack: u_real[0] = r'[0], and the multilinear extensions are equal at r' |
| [6] | The honest verifier accepts the forged proof |


