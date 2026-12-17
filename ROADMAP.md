# Roadmap

Lean 4 (v4.35.0) + Mathlib (v4.35.0). "Done" means proved with no `sorry`, and
`PaperResults.lean` shows only the standard axioms.

## Status

| Result | Lean | Status |
|---|---|---|
| (2), formula for `K` | `LifeCycle.Assumptions.K_eq` | Done |
| Lemma 2.1, (3) | `LifeCycle.bequest_bounds`, `LifeCycle.bequest_bounds'` | Done (first-order inequality by a one-sided perturbation, `LifeCycle.foc`) |
| Lemma 2.1, `g(a)/a → R^T` | `LifeCycle.tendsto_bequest_div` | Done |
| (4), `h_z`, and `g ≥ h_z` | `LifeCycle.Assumptions.h_spec`, `le_bequest` | Done (`h_z` is the inverse of the order isomorphism `b ↦ b + K max(b, 0)^θ`) |
| (5), `a > M̄ ⇒ h_z(a) > a` | `LifeCycle.Assumptions.lt_h_of_Mbar_lt` | Done |
| (6), `Y > L ⇒ h_z(a) > a` for `a ≥ 0` | `LifeCycle.Assumptions.lt_h_of_Lc_lt_Y`, `young_bound` | Done (weighted AM–GM) |
| Lemma 2.2, first part | `Economy.Assumptions.explosive` | Done |
| Lemma 2.2, second part | `Economy.Assumptions.stationary_measure_U_eq_zero` | Done |
| Theorem 1, `a_n → ∞` a.s. | `Economy.Assumptions.tendsto_wealth_ae` | Done |
| Theorem 1, no stationary distribution | `Economy.Assumptions.not_isStationary` | Done |
| Theorem 1, (8) | `Economy.Assumptions.tendsto_log_wealth_div`, `rate_pos`, `Economy.rate_eq_of_common_T` | Done |
| Theorem 1 | `Economy.Assumptions.theorem_1` | Done (statement as in the paper, with a common `T`; `theorem_1_general` allows type-specific `T`) |
| Stationary distribution of `P`, ergodic theorem | `IsStochastic.exists_stationaryDist`, `IsStationaryDist.unique`, `tendsto_birkhoff` | Done (not in Mathlib) |
| Theorem 2, `log λ > ∑ ϖ log G` | `sum_log_lt_log_specRad` | Done |
| Theorem 2, `log W_n / n → log λ` | `Economy.Assumptions.meanWealth_bounds`, `tendsto_log_div_of_bounds` | Done |
| Theorem 2 | `Economy.Assumptions.theorem_2` | Done (statement as in the paper, with a common `T`: `D = diag(R^T)`, `R` nonconstant; `theorem_2_general` allows type-specific `T`) |

## Hypotheses that the paper calls standard

These are the only assumptions beyond the paper's stated ones. They are fields of
`Economy.Assumptions`, and they are not proved.

1. **`bequest`**: for each type `z`, `g(·, z)` is a bequest function
   (`LifeCycle.IsBequestFunction`): for every `a > 0`, `g(a, z)` is the bequest of a plan with
   `0 < c_t ≤ a_t` that is optimal among all such plans. The paper states that the problem has a
   unique solution with positive consumption. Optimality is required only against strictly
   positive plans, which is weaker than optimality in the paper's problem, so the results apply
   to the paper's bequest function. Uniqueness is not used.
2. **`measurable`**: `g(·, z)` is measurable. The paper states that `g(·, z)` is continuous.

## Modeling choices to confirm

1. **Notation** follows the paper: ages are `t = 0, …, T - 1`, the bequest is `a_T`, and `a_n`
   is the bequest of generation `n` (the initial wealth of generation `n + 1`), with
   `a_n = g(a_{n-1}, z_n)`.
2. **Timing**: any `d` with `0 < d ≤ R`, which includes the paper's `d = 1` and `d = R`.
3. **Types**: each type has its own life-cycle problem (`T`, `R`, `d`, `y`, `β`, `σ`, `μ`, `A`).
   `theorem_1` and `theorem_2` assume a common lifetime `T`, as the paper does, and are stated
   exactly as in the paper (`T ∑ ϖ log R`, `D = diag(R^T)`, `R` nonconstant). The `_general`
   versions allow type-specific `T`, with `G(z) = R(z)^{T(z)}` in place of `R(z)^T`.
4. **Probability space**: types `z_n` form a Markov chain with transition matrix `P` adapted to
   a filtration `ℱ` on a probability space (`IsMarkovChain`); `a_0 > 0` is
   `ℱ_0`-measurable. So `z_0` and `a_0` can have any joint distribution.
5. **Stationary distribution** of `(a_n, z_n)`: a probability measure on `ℝ × Z` with no mass on
   `a ≤ 0`, invariant under the transition operator `(T f)(a, z) = ∑_j P(z, j) f(g(a, j), j)`.
   Nonexistence is proved analytically: `π(U) = 0` (Lemma 2.2), and `T^M 1_U ≥ δ > 0` on
   `(0, ∞) × Z` (a run of draws of `z*`), which contradict invariance.
6. **Divergence**: `Pr(a_{kM} ≤ M̄)` decays geometrically by the same uniform bound `δ`, a formal
   version of the paper's argument with a run of `N` draws of `z*`.
7. **Ergodic theorem**: proved here through the Poisson equation and a strong law for bounded
   martingale differences (exponential moments, Chernoff bound, Borel–Cantelli).
8. **Theorem 2**: `W_n = E[a_n]` (Bochner integral), `x_n = a_n / W_n`, `E[a_0] < ∞`. The wealth
   share of the richest fraction `p` is `topShare μ x p`, the supremum of `E[x 1_B]` over events
   `B` with `Pr(B) ≤ p`; for an atomless distribution this is the paper's
   `1 - ∫_0^{1-p} F^{-1}(u) du`.
