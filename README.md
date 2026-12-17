# Lean proofs for "The Estimated Benhabib–Bisin–Luo Model Has No Stationary Wealth Distribution"

Machine-checked proofs (Lean 4 + Mathlib) of the results in Alexis Akira Toda, "The Estimated
Benhabib–Bisin–Luo Model Has No Stationary Wealth Distribution" (comment on [Benhabib, Bisin,
and Luo, 2019, *American Economic Review*](https://doi.org/10.1257/aer.20151684)): Lemma 2.1, Lemma 2.2, Theorem 1 and Theorem 2.

`PaperResults.lean` lists every result with the Lean theorems that prove it and checks that
they use only the standard axioms. `ROADMAP.md` lists what is assumed and the modeling choices.
`BBL_comment_numbers.py` reproduces every number quoted in the comment.

## Folder structure

| File | Content |
|---|---|
| `BBL/LifeCycle.lean` | The life-cycle problem; first-order inequality; Lemma 2.1 (bounds (3) and `g(a)/a → R^T`) |
| `BBL/Explosive.lean` | `h_z`, `M̄(z)`, `L(z)`; `a > M̄ ⇒ h(a) > a`; `Y > L ⇒ h(a) > a` for all `a ≥ 0` |
| `BBL/Dynamics.lean` | The economy (types, bequest function, transition matrix); Lemma 2.2, pathwise part |
| `BBL/Stationary.lean` | Stationary distributions of `(a_n, z_n)`; Lemma 2.2, support part; nonexistence (Theorem 1) |
| `BBL/Markov.lean` | Markov chains on a filtered probability space; `a_n → ∞` almost surely (Theorem 1) |
| `BBL/PerronFrobenius.lean` | Spectral radius and the Perron–Frobenius theorem (from bubble-necessity-lean; not in Mathlib) |
| `BBL/FiniteChain.lean` | Stationary distribution of an irreducible stochastic matrix (existence, uniqueness, positivity); Poisson equation |
| `BBL/Ergodic.lean` | Strong law for bounded martingale differences; ergodic theorem for finite irreducible chains (not in Mathlib) |
| `BBL/GrowthRate.lean` | Growth rate (8) and Theorem 1 in one statement |
| `BBL/Spectral.lean` | `PDv = λv` with `v ≫ 0`; strict Jensen step `log λ > ∑ ϖ log G` |
| `BBL/Relative.lean` | Aggregate wealth `W_n`, relative wealth `x_n`, top shares; Theorem 2 |
| `ROADMAP.md` | Status of every result, hypotheses, and modeling choices |
| `PaperResults.lean` | Lists each result with the Lean theorems that prove it, and checks their axioms |
| `BBL_comment_numbers.py` | Python script that reproduces every number quoted in the comment (needs only NumPy) |
| `.github/workflows/lean.yml` | CI: builds the project and runs `PaperResults.lean` on every push |

## How to build (Windows)

Clone the repository (https://github.com/alexisakira/BBL-lean) into a folder outside Dropbox,
for example `C:\lean\BBL`: the build folder `.lake\` is several GB. In PowerShell:

```
# 1. Lean version manager elan (skip if `elan --version` works)
curl.exe -O --location https://elan.lean-lang.org/elan-init.ps1
powershell -ExecutionPolicy Bypass -f elan-init.ps1
del elan-init.ps1

# 2. Download compiled Mathlib, then build everything
cd C:\lean\BBL
lake exe cache get
lake build

# 3. Check every result, in paper order
lake env lean PaperResults.lean
```

## Numbers in the comment

`BBL_comment_numbers.py` reproduces every number quoted in the comment (Table 1, the footnotes
on rounding, annualization and the consumption floor, the growth factors, and the other
estimates) from inputs transcribed from Benhabib, Bisin, and Luo (2019) and its Online
Appendix. It needs only NumPy:

```
python BBL_comment_numbers.py
```

## Dependencies

* Lean proofs: Mathlib (tag v4.35.0).
* Python script: NumPy.

## Not formalized here

* The existence, uniqueness and positivity of the solution of the life-cycle problem, and the
  continuity of the bequest function, which the paper calls standard. They enter as the
  hypotheses `IsBequestFunction` and measurability of `g` (see `ROADMAP.md`).
* The numerical application in Section 3 (Table 1): those numbers are computed by
  `BBL_comment_numbers.py`, not proved in Lean.
* The remark after the proof of Theorem 2 (wealth at all ages).
