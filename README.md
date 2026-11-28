# Periodicity modulo k for e.g.f.s G(e^x − 1) with non-integral coefficients

**Sanay Shah** (University of Virginia) and **Calvin Guo** (Princeton University)

This repository contains the paper, the Lean 4 formalization, and the numerical experiments behind our proof of Peter Bala's conjecture for [OEIS A370092](https://oeis.org/A370092) and its generalization.

📄 **Paper:** [`paper/shah_guo_periodicity.pdf`](paper/shah_guo_periodicity.pdf) (LaTeX source alongside)

## Results

Let a(n) = n! [x^n] G(e^x − 1), where G(y) = Σ c_m y^m has rational coefficients.

- **Theorem A (lcm criterion).** If c_m · m! is divisible by Λ(m) = lcm(1, …, m − 1) for m ≥ 5 (with Λ(1) = Λ(2) = Λ(3) = 1 and Λ(4) = 3), then every a(n) is an integer and, for every k > 2, a(n) mod k is eventually periodic with period dividing φ(k). No single coefficient condition can be weakened.
- **Theorem B (dyadic bound).** The same conclusion holds when c_m ∈ ℤ[1/2] and v₂(c_m) > −2m/5. The constant 2/5 is sharp: G = y⁵/4 fails modulo 4.
- **Theorem C (odd primes).** For an odd prime p, the conclusion holds when c_m ∈ ℤ[1/p] and v_p(c_m) > −m/(2p − 1), and this is sharp.
- **Corollary.** Bala's conjecture for A370092 holds, and the same periodicity holds for A370456 and A370163.

## What is machine-checked

| File | Statement | Status |
| --- | --- | --- |
| [`lean/A370092/Proof.lean`](lean/A370092/Proof.lean) | `oeis_370092_conjecture_0`, the [OEIS Open](https://arxiv.org/abs/2608.11941) statement of Bala's conjecture for A370092 | Proved |
| [`lean/A370092/General.lean`](lean/A370092/General.lean) | `DyadicEGF.dyadic_periodic` (Theorem B), `DyadicEGF.sharpness` (y⁵/4 fails mod 4), `DyadicEGF.seq_eq_egf` (link to the e.g.f.) | Proved |

Both files compile with Lean 4.27.0 and Mathlib v4.27.0, with no `sorry`, no `native_decide` and no added axioms. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`.

Theorems A and C are not formalized. They rely on Kwong's theorem on minimum periods of Stirling numbers (Fibonacci Quart. 27 (1989), 217–221), which is not in Mathlib.

### Checking the proofs yourself

```bash
# install elan (Lean version manager): https://github.com/leanprover/elan
cd lean
lake exe cache get          # download prebuilt Mathlib
lake env lean A370092/Proof.lean
lake env lean A370092/General.lean
```

Each command should finish with no errors; besides a few linter and deprecation warnings, it prints only the `#print axioms` lines listed above.

## Experiments

The scripts in [`experiments/`](experiments/) reproduce the numerical evidence cited in the paper: periods of A370092 modulo many k, the dyadic and odd-prime thresholds, Kwong's period formulas, and randomized tests of the lcm criterion. They need Python 3 with `sympy`.

## AI assistance

AI systems did substantial parts of this work. Claude Opus 5.5 (Anthropic) found the informal proofs and the lcm criterion, and wrote the final Lean lemmas and the general Lean file. Claude Fable 5.2 wrote most of the Lean framework for A370092. The note on AI assistance at the end of the paper gives the full account, including the authors' contributions.

## License and attribution

Code in this repository is released under the Apache License 2.0 (see [`LICENSE`](LICENSE)). The definitions in `Proof.lean` reproduce the statement of `oeis_370092_conjecture_0` from Google DeepMind's [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) project (Apache 2.0), as used in the OEIS Open benchmark. The paper is © 2026 the authors.

## Citation

```bibtex
@misc{shah_guo_2026_periodicity,
  author = {Shah, Sanay and Guo, Calvin},
  title  = {Periodicity modulo $k$ for exponential generating functions $G(e^x-1)$ with non-integral coefficients},
  year   = {2026},
  note   = {Preprint},
  url    = {https://github.com/sanaykshah/bala-conjecture-a370092}
}
```
