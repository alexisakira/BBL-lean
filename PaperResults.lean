/-
# Check of all formalized results, in the order of the paper

Run from this folder (after `lake build`):

    lake env lean PaperResults.lean

Each line `#paper "label" name₁ name₂ …` names a result (by its LaTeX label in the comment
"The Estimated Benhabib–Bisin–Luo Model Has No Stationary Wealth Distribution") and the Lean
theorems that prove it. For each line, Lean checks that every theorem is fully proved and uses
only the three standard axioms of Mathlib (`propext`, `Classical.choice`, `Quot.sound`).
A `sorry` or any other axiom gives an error.
-/
import BBL

open Lean Elab Command BBL

/-- Standard axioms used by Mathlib. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `#paper "label" n₁ n₂ …`: check that the theorems `nᵢ` use only standard axioms. -/
elab "#paper " label:str names:ident* : command => do
  let mut shown : Array String := #[]
  for n in names do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
    let axs ← liftCoreM <| collectAxioms name
    let bad := axs.filter (fun a => a ∉ standardAxioms)
    unless bad.isEmpty do
      throwErrorAt n m!"{label.getString}: {name} depends on {bad.toList}"
    shown := shown.push (toString n.getId)
  logInfo m!"OK  {label.getString}: {", ".intercalate shown.toList}"

/-! Section 2: the life-cycle problem -/
#paper "eq:KY (formula for K)" LifeCycle.Assumptions.K_eq
#paper "lem:bounds (first-order inequality)" LifeCycle.foc LifeCycle.consumption_le
#paper "lem:bounds (eq:bounds)" LifeCycle.bequest_bounds LifeCycle.bequest_bounds'
#paper "lem:bounds (g(a)/a → R^T)" LifeCycle.tendsto_bequest_div

/-! Section 2: the explosive region -/
#paper "eq:h (h_z)" LifeCycle.Assumptions.h_spec LifeCycle.Assumptions.le_bequest
#paper "eq:Mbar (a > M̄ ⇒ h(a) > a)" LifeCycle.Assumptions.lt_h_of_Mbar_lt
#paper "eq:L (Y > L ⇒ h(a) > a)" LifeCycle.Assumptions.lt_h_of_Lc_lt_Y young_bound
#paper "lem:explosive (pathwise)" Economy.Assumptions.explosive
#paper "lem:explosive (support)" Economy.Assumptions.stationary_measure_U_eq_zero

/-! Finite Markov chains (used in the proofs of Theorems 1 and 2) -/
#paper "Stationary distribution ϖ" IsStochastic.exists_stationaryDist IsStationaryDist.unique IsStationaryDist.pos
#paper "Poisson equation" IsStationaryDist.exists_poisson
#paper "Ergodic theorem" tendsto_incSum_div tendsto_birkhoff

/-! Theorem 1 -/
#paper "thm:nonexistence (a_n → ∞ a.s.)" Economy.Assumptions.tendsto_wealth_ae
#paper "thm:nonexistence (no stationary distribution)" Economy.Assumptions.exists_uniform_lower Economy.Assumptions.not_isStationary
#paper "thm:nonexistence (eq:rate)" Economy.Assumptions.tendsto_log_wealth_div Economy.Assumptions.rate_pos Economy.rate_eq_of_common_T
#paper "thm:nonexistence" Economy.Assumptions.theorem_1 Economy.Assumptions.theorem_1_general

/-! Theorem 2 -/
#paper "Perron–Frobenius (bubble-necessity-lean)" exists_pos_left_eigenvector norm_le_of_pos_left_eigenvector specRad_eq_of_pos_left_eigenvector
#paper "thm:relative (PDv = λv)" exists_pos_eigenvector_mul_diagonal
#paper "thm:relative (log λ > Σ ϖ log G)" sum_log_lt_log_specRad Economy.Assumptions.G_ne_of_R_ne
#paper "thm:relative (bounds on W_n)" Economy.Assumptions.meanWealth_bounds tendsto_log_div_of_bounds
#paper "thm:relative (top shares)" tendsto_topShare
#paper "thm:relative" Economy.Assumptions.theorem_2 Economy.Assumptions.theorem_2_general
