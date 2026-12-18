# Lean proofs for "The Estimated Benhabib–Bisin–Luo Model Has No Stationary Wealth Distribution"

[![Lean](https://github.com/alexisakira/BBL-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/alexisakira/BBL-lean/actions/workflows/lean.yml)

Machine-checked proofs, in [Lean 4](https://lean-lang.org/) and
[Mathlib](https://github.com/leanprover-community/mathlib4), of the results in

* Alexis Akira Toda, "[The Estimated Benhabib–Bisin–Luo Model Has No Stationary Wealth Distribution](https://arxiv.org/abs/2612.29086)",
  a comment on Jess Benhabib, Alberto Bisin, and Mi Luo, "[Wealth Distribution and Social Mobility in the
  US: A Quantitative Approach](https://doi.org/10.1257/aer.20151684)", *American Economic Review* (2019).

Lemma 2.1, Lemma 2.2, Theorem 1 and Theorem 2 are formalized. `BBL_comment_numbers.py` reproduces
every number quoted in the comment.

`PaperResults.lean` lists every formalized result, in paper order, with the Lean
theorems that prove it, and checks that none uses `sorry` (a missing proof) or an axiom beyond
the three standard ones of Mathlib (`propext`, `Classical.choice`, `Quot.sound`). CI runs this
check on every push. `ROADMAP.md` lists the status of every result, the hypotheses, and the modeling
choices.

## What Lean checks, and what it does not

Lean checks that each proof is correct, given the Lean statement. It cannot check that the
Lean statement says the same thing as the paper. To make this comparison easy, every
assumption is spelled out in the Lean files, with comments that follow the paper's notation.

## Folder structure

| Path | Content |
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
| `BBL_comment_numbers.py` | Python script that reproduces every number quoted in the comment (needs only NumPy) |
| `PaperResults.lean` | Lists each result, in paper order, with the Lean theorems that prove it, and checks their axioms |
| `.github/workflows/lean.yml` | CI: builds the project and runs `PaperResults.lean` on every push |
| `CITATION.cff` | How to cite (GitHub's "Cite this repository" button) |
| `LICENSE` | Apache License 2.0 |

## How to build

Build outside any synced folder (Dropbox, OneDrive): the build folder `.lake` grows to
several GB, mostly the precompiled Mathlib.

**Windows (PowerShell).**

```
# 1. Git (skip if `git --version` works)
winget install --id Git.Git -e

# 2. Lean version manager elan (skip if `elan --version` works); open a new PowerShell window afterwards
curl.exe -O --location https://elan.lean-lang.org/elan-init.ps1
powershell -ExecutionPolicy Bypass -f elan-init.ps1
del elan-init.ps1

# 3. Clone, download compiled Mathlib, then build everything
cd C:\lean
git clone https://github.com/alexisakira/BBL-lean BBL
cd C:\lean\BBL
lake exe cache get
lake build

# 4. Check every result, in paper order
lake env lean PaperResults.lean
```

**macOS and Linux.**

```
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
# then, in a new terminal:
git clone https://github.com/alexisakira/BBL-lean
cd BBL-lean
lake exe cache get
lake build
lake env lean PaperResults.lean
```

elan reads the file `lean-toolchain` and installs the right Lean version (v4.35.0) itself.
Without `lake exe cache get`, `lake build` compiles all of Mathlib, which takes hours.

The last command prints one line per result, for example

```
OK  lem:bounds (eq:bounds): LifeCycle.bequest_bounds, LifeCycle.bequest_bounds'
```

A missing proof or a nonstandard axiom gives an error instead.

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

## Citation

If you use these proofs, please cite the paper. GitHub's "Cite this repository" button
(from `CITATION.cff`) gives the reference in BibTeX and APA.

## License

Apache License 2.0; see [LICENSE](LICENSE). Copyright 2026 Alexis Akira Toda.
