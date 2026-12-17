import BBL.Markov
import BBL.FiniteChain

/-!
# The ergodic theorem for finite irreducible Markov chains

Mathlib has no ergodic theorem for Markov chains. We prove the strong law used in the proof of
Theorem 1: for an irreducible stochastic `P` with stationary distribution `ϖ` and any
`f : Z → ℝ`, `(1/n) ∑_{k<n} f(z_{k+1}) → ϖ · f` almost surely, whatever the initial
distribution.

The proof has two steps.

1. A strong law for the martingale `S_n = ∑_{k<n} D(z_k, z_{k+1})`, where `D` is bounded and
   `∑_j P(i, j) D(i, j) = 0`. The bound `e^x ≤ 1 + x + x²` for `|x| ≤ 1` gives
   `E[exp(t S_n)] ≤ exp(t² c² n)` for small `t > 0`, hence `Pr(S_n ≥ ε n) ≤ exp(-κ n)` with
   `κ > 0`, and the Borel–Cantelli lemma gives `S_n / n → 0` almost surely.
2. The Poisson equation `f - (ϖ·f) 1 = (I - P) φ` (`IsStationaryDist.exists_poisson`) writes
   `∑_{k<n} f(z_{k+1}) - n ϖ·f` as `S_n` with `D(i, j) = φ(j) - (Pφ)(i)` plus a telescoping sum
   that stays bounded.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Finset Real Matrix
open scoped ENNReal

namespace BBL

variable {Z : Type*} [Fintype Z] [DecidableEq Z] [MeasurableSpace Z] [DiscreteMeasurableSpace Z]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {P : Matrix Z Z ℝ} {z : ℕ → Ω → Z}

/-- The partial sums `S_n = ∑_{k<n} D(z_k, z_{k+1})`. -/
def incSum (D : Z → Z → ℝ) (z : ℕ → Ω → Z) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range n, D (z k ω) (z (k + 1) ω)

lemma incSum_succ (D : Z → Z → ℝ) (z : ℕ → Ω → Z) (n : ℕ) (ω : Ω) :
    incSum D z (n + 1) ω = incSum D z n ω + D (z n ω) (z (n + 1) ω) :=
  sum_range_succ _ _

lemma incSum_neg (D : Z → Z → ℝ) (z : ℕ → Ω → Z) (n : ℕ) (ω : Ω) :
    incSum (fun i j => -D i j) z n ω = -incSum D z n ω := by
  simp [incSum, sum_neg_distrib]

lemma measurable_incSum (hz : IsMarkovChain μ ℱ P z) (D : Z → Z → ℝ) (n : ℕ) :
    Measurable[ℱ n] (incSum D z n) := by
  induction n with
  | zero =>
    have : incSum D z 0 = fun _ => 0 := by funext ω; simp [incSum]
    rw [this]; exact measurable_const
  | succ n ih =>
    have h1 : Measurable[ℱ (n + 1)] (z n) := (hz.adapted n).mono (ℱ.mono n.le_succ) le_rfl
    have h2 : Measurable[ℱ (n + 1)] fun ω => D (z n ω) (z (n + 1) ω) :=
      (measurable_from_prod_countable_left (f := fun p : Z × Z => D p.1 p.2)
        fun _ => Measurable.of_discrete).comp (h1.prodMk (hz.adapted (n + 1)))
    have : incSum D z (n + 1) = fun ω => incSum D z n ω + D (z n ω) (z (n + 1) ω) := by
      funext ω; exact incSum_succ D z n ω
    rw [this]
    exact (ih.mono (ℱ.mono n.le_succ) le_rfl).add h2

/-- One row: if `∑ w = 1`, `∑ w x = 0`, `|x| ≤ c` and `|t| c ≤ 1`, then
`∑ w e^{t x} ≤ e^{t² c²}`. -/
lemma sum_mul_exp_le {w x : Z → ℝ} (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 1)
    (hmean : ∑ j, w j * x j = 0) {c t : ℝ} (hx : ∀ j, |x j| ≤ c) (ht : |t| * c ≤ 1) :
    ∑ j, w j * exp (t * x j) ≤ exp (t ^ 2 * c ^ 2) := by
  have hpt : ∀ j, exp (t * x j) ≤ 1 + t * x j + t ^ 2 * c ^ 2 := by
    intro j
    have h1 : |t * x j| ≤ 1 := by
      rw [abs_mul]
      exact le_trans (mul_le_mul_of_nonneg_left (hx j) (abs_nonneg t)) ht
    have h2 := abs_exp_sub_one_sub_id_le h1
    have h3 : (t * x j) ^ 2 ≤ t ^ 2 * c ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 (hx j)).1 (abs_le.1 (hx j)).2)
        (sq_nonneg t)
    linarith [(abs_le.1 h2).2]
  calc ∑ j, w j * exp (t * x j) ≤ ∑ j, w j * (1 + t * x j + t ^ 2 * c ^ 2) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hpt j) (hw j)
    _ = ∑ j, w j + t * ∑ j, w j * x j + t ^ 2 * c ^ 2 * ∑ j, w j := by
        rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring
    _ = 1 + t ^ 2 * c ^ 2 := by rw [hsum, hmean]; ring
    _ ≤ exp (t ^ 2 * c ^ 2) := by linarith [add_one_le_exp (t ^ 2 * c ^ 2)]

/-- The exponential moment bound `E[e^{t S_n}] ≤ e^{t² c² n}`. -/
lemma lintegral_exp_incSum_le [IsProbabilityMeasure μ] (hz : IsMarkovChain μ ℱ P z)
    (hP : IsStochastic P) {D : Z → Z → ℝ} (hmean : ∀ i, ∑ j, P i j * D i j = 0) {c t : ℝ}
    (hD : ∀ i j, |D i j| ≤ c) (ht : |t| * c ≤ 1) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (exp (t * incSum D z n ω)) ∂μ ≤
      ENNReal.ofReal (exp (t ^ 2 * c ^ 2)) ^ n := by
  induction n with
  | zero => simp [incSum]
  | succ n ih =>
    have hS := measurable_incSum hz D n
    have hF : ∀ j, Measurable[ℱ n] fun ω =>
        ENNReal.ofReal (exp (t * incSum D z n ω)) * ENNReal.ofReal (exp (t * D (z n ω) j)) :=
      fun j => (ENNReal.measurable_ofReal.comp (measurable_exp.comp (hS.const_mul t))).mul
        (ENNReal.measurable_ofReal.comp (measurable_exp.comp
          (((Measurable.of_discrete (f := fun i => D i j)).comp (hz.adapted n)).const_mul t)))
    have h1 : ∀ ω, ENNReal.ofReal (exp (t * incSum D z (n + 1) ω)) =
        ENNReal.ofReal (exp (t * incSum D z n ω)) *
          ENNReal.ofReal (exp (t * D (z n ω) (z (n + 1) ω))) := by
      intro ω
      rw [incSum_succ, mul_add, exp_add, ENNReal.ofReal_mul (exp_pos _).le]
    simp_rw [h1]
    rw [hz.lintegral_comp_succ n (F := fun ω j => ENNReal.ofReal (exp (t * incSum D z n ω)) *
      ENNReal.ofReal (exp (t * D (z n ω) j))) hF]
    have h2 : ∀ ω, ∑ j, ENNReal.ofReal (P (z n ω) j) *
        (ENNReal.ofReal (exp (t * incSum D z n ω)) * ENNReal.ofReal (exp (t * D (z n ω) j))) ≤
        ENNReal.ofReal (exp (t * incSum D z n ω)) * ENNReal.ofReal (exp (t ^ 2 * c ^ 2)) := by
      intro ω
      have : ∑ j, ENNReal.ofReal (P (z n ω) j) *
          (ENNReal.ofReal (exp (t * incSum D z n ω)) * ENNReal.ofReal (exp (t * D (z n ω) j))) =
          ENNReal.ofReal (exp (t * incSum D z n ω)) *
            ENNReal.ofReal (∑ j, P (z n ω) j * exp (t * D (z n ω) j)) := by
        rw [ENNReal.ofReal_sum_of_nonneg
          (fun j _ => mul_nonneg (hP.nonneg _ j) (exp_pos _).le), mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [ENNReal.ofReal_mul (hP.nonneg _ j)]
        ring
      rw [this]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (sum_mul_exp_le (hP.nonneg _)
        (hP.rowsum _) (hmean _) (hD _) ht)) _
    calc ∫⁻ ω, ∑ j, ENNReal.ofReal (P (z n ω) j) *
          (ENNReal.ofReal (exp (t * incSum D z n ω)) * ENNReal.ofReal (exp (t * D (z n ω) j))) ∂μ
        ≤ ∫⁻ ω, ENNReal.ofReal (exp (t * incSum D z n ω)) *
            ENNReal.ofReal (exp (t ^ 2 * c ^ 2)) ∂μ := lintegral_mono h2
      _ = (∫⁻ ω, ENNReal.ofReal (exp (t * incSum D z n ω)) ∂μ) *
            ENNReal.ofReal (exp (t ^ 2 * c ^ 2)) :=
          lintegral_mul_const _ (ENNReal.measurable_ofReal.comp (measurable_exp.comp
            ((hS.mono (ℱ.le n) le_rfl).const_mul t)))
      _ ≤ ENNReal.ofReal (exp (t ^ 2 * c ^ 2)) ^ n * ENNReal.ofReal (exp (t ^ 2 * c ^ 2)) :=
          mul_le_mul_left ih _
      _ = ENNReal.ofReal (exp (t ^ 2 * c ^ 2)) ^ (n + 1) := (pow_succ _ _).symm

/-- Almost surely, `S_n < ε n` for all large `n`. -/
lemma ae_eventually_incSum_lt [IsProbabilityMeasure μ] (hz : IsMarkovChain μ ℱ P z)
    (hP : IsStochastic P) {D : Z → Z → ℝ} (hmean : ∀ i, ∑ j, P i j * D i j = 0) {c : ℝ}
    (hc : 0 < c) (hD : ∀ i j, |D i j| ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, incSum D z n ω < ε * n := by
  set t := min (1 / c) (ε / (2 * c ^ 2)) with ht_def
  have ht0 : 0 < t := lt_min (by positivity) (by positivity)
  have htc : |t| * c ≤ 1 := by
    rw [abs_of_pos ht0]
    calc t * c ≤ 1 / c * c := mul_le_mul_of_nonneg_right (min_le_left _ _) hc.le
      _ = 1 := by field_simp
  set κ := t * ε / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  have hκle : κ ≤ t * ε - t ^ 2 * c ^ 2 := by
    have : t * c ^ 2 ≤ ε / 2 := by
      calc t * c ^ 2 ≤ ε / (2 * c ^ 2) * c ^ 2 :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg c)
        _ = ε / 2 := by field_simp
    have : t ^ 2 * c ^ 2 ≤ t * (ε / 2) := by
      rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left this ht0.le
    rw [hκ]; linarith
  -- Chernoff bound
  have hbound : ∀ n : ℕ, μ {ω | ε * n ≤ incSum D z n ω} ≤ ENNReal.ofReal (exp (-κ) ^ n) := by
    intro n
    have hmeas : Measurable fun ω => ENNReal.ofReal (exp (t * incSum D z n ω)) :=
      ENNReal.measurable_ofReal.comp (measurable_exp.comp
        (((measurable_incSum hz D n).mono (ℱ.le n) le_rfl).const_mul t))
    have hsub : {ω | ε * n ≤ incSum D z n ω} ⊆
        {ω | ENNReal.ofReal (exp (t * (ε * n))) ≤ ENNReal.ofReal (exp (t * incSum D z n ω))} :=
      fun ω hω => ENNReal.ofReal_le_ofReal (exp_le_exp.2 (mul_le_mul_of_nonneg_left hω ht0.le))
    have hM := mul_meas_ge_le_lintegral₀ (hmeas.aemeasurable (μ := μ)) (ENNReal.ofReal (exp (t * (ε * n))))
    have hmom := lintegral_exp_incSum_le hz hP hmean hD htc n
    have hone : ENNReal.ofReal (exp (-(t * (ε * n)))) * ENNReal.ofReal (exp (t * (ε * n))) = 1 := by
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, neg_add_cancel, exp_zero,
        ENNReal.ofReal_one]
    calc μ {ω | ε * n ≤ incSum D z n ω}
        ≤ μ {ω | ENNReal.ofReal (exp (t * (ε * n))) ≤
            ENNReal.ofReal (exp (t * incSum D z n ω))} := measure_mono hsub
      _ = ENNReal.ofReal (exp (-(t * (ε * n)))) * (ENNReal.ofReal (exp (t * (ε * n))) *
            μ {ω | ENNReal.ofReal (exp (t * (ε * n))) ≤
              ENNReal.ofReal (exp (t * incSum D z n ω))}) := by
          rw [← mul_assoc (ENNReal.ofReal (exp (-(t * (ε * n))))), hone, one_mul]
      _ ≤ ENNReal.ofReal (exp (-(t * (ε * n)))) * ENNReal.ofReal (exp (t ^ 2 * c ^ 2)) ^ n :=
          mul_le_mul_right (hM.trans hmom) _
      _ = ENNReal.ofReal (exp (-(t * (ε * n)) + n * (t ^ 2 * c ^ 2))) := by
          rw [← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le,
            ← exp_nat_mul, ← exp_add]
      _ ≤ ENNReal.ofReal (exp (-κ) ^ n) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← exp_nat_mul]
          refine exp_le_exp.2 ?_
          have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith
  -- Borel–Cantelli
  have hsum : ∑' n : ℕ, μ {ω | ε * n ≤ incSum D z n ω} ≠ ⊤ := by
    have hgeo : Summable fun n : ℕ => exp (-κ) ^ n :=
      summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.2 (by linarith))
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (pow_pos (exp_pos _) n).le) hgeo]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with n hn
  simpa using hn

/-- **Strong law for the martingale `S_n`**: `S_n / n → 0` almost surely. -/
theorem tendsto_incSum_div [IsProbabilityMeasure μ] (hz : IsMarkovChain μ ℱ P z)
    (hP : IsStochastic P) {D : Z → Z → ℝ} (hmean : ∀ i, ∑ j, P i j * D i j = 0) {c : ℝ}
    (hc : 0 < c) (hD : ∀ i j, |D i j| ≤ c) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => incSum D z n ω / n) atTop (𝓝 0) := by
  have hmean' : ∀ i, ∑ j, P i j * (fun i j => -D i j) i j = 0 := fun i => by
    simp only [mul_neg, sum_neg_distrib, hmean i, neg_zero]
  have hD' : ∀ i j, |(fun i j => -D i j) i j| ≤ c := fun i j => by simpa using hD i j
  have h1 : ∀ᵐ ω ∂μ, ∀ m : ℕ, ∀ᶠ n in atTop, incSum D z n ω < (1 / (m + 1)) * n := by
    rw [ae_all_iff]
    exact fun m => ae_eventually_incSum_lt hz hP hmean hc hD (by positivity)
  have h2 : ∀ᵐ ω ∂μ, ∀ m : ℕ, ∀ᶠ n in atTop,
      incSum (fun i j => -D i j) z n ω < (1 / (m + 1)) * n := by
    rw [ae_all_iff]
    exact fun m => ae_eventually_incSum_lt hz hP hmean' hc hD' (by positivity)
  filter_upwards [h1, h2] with ω h1 h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h1 m).and ((h2 m).and (eventually_gt_atTop 0)))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨ha, hb, hn0⟩ := hN n hn
  rw [incSum_neg] at hb
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor
  · rw [lt_div_iff₀ hnpos]
    have : (1 / ((m : ℝ) + 1)) * n < ε * n := mul_lt_mul_of_pos_right hm hnpos
    linarith
  · rw [div_lt_iff₀ hnpos]
    have : (1 / ((m : ℝ) + 1)) * n < ε * n := mul_lt_mul_of_pos_right hm hnpos
    linarith

/-- **Ergodic theorem** for a finite irreducible Markov chain:
`(1/n) ∑_{k<n} f(z_{k+1}) → ϖ · f` almost surely. -/
theorem tendsto_birkhoff [IsProbabilityMeasure μ] [Nonempty Z] (hz : IsMarkovChain μ ℱ P z)
    (hP : IsStochastic P) (hirr : P.IsIrreducible) {ϖ : Z → ℝ} (hϖ : IsStationaryDist P ϖ)
    (f : Z → ℝ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ k ∈ range n, f (z (k + 1) ω)) / n) atTop
      (𝓝 (ϖ ⬝ᵥ f)) := by
  obtain ⟨φ, hφ⟩ := hϖ.exists_poisson hP hirr f
  set D : Z → Z → ℝ := fun i j => φ j - (P *ᵥ φ) i
  set C := ∑ j, |φ j|
  have hPle : ∀ i j, P i j ≤ 1 := fun i j => by
    rw [← hP.rowsum i]
    exact single_le_sum (fun k _ => hP.nonneg i k) (mem_univ j)
  have hφC : ∀ j, |φ j| ≤ C := fun j =>
    single_le_sum (f := fun j => |φ j|) (fun k _ => abs_nonneg _) (mem_univ j)
  have hPφC : ∀ i, |(P *ᵥ φ) i| ≤ C := by
    intro i
    simp only [mulVec, dotProduct]
    calc |∑ j, P i j * φ j| ≤ ∑ j, |P i j * φ j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |φ j| := sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_nonneg (hP.nonneg i j)]
          exact mul_le_of_le_one_left (abs_nonneg _) (hPle i j)
  have hmean : ∀ i, ∑ j, P i j * D i j = 0 := by
    intro i
    simp only [D, mul_sub, sum_sub_distrib, ← sum_mul, hP.rowsum i, one_mul]
    simp [mulVec, dotProduct]
  have hD : ∀ i j, |D i j| ≤ 2 * C + 1 := fun i j => by
    have := abs_sub (φ j) ((P *ᵥ φ) i)
    linarith [hφC j, hPφC i]
  have hC : 0 < 2 * C + 1 := by positivity
  filter_upwards [tendsto_incSum_div hz hP hmean hC hD] with ω hω
  -- the decomposition
  have hdecomp : ∀ n : ℕ, ∑ k ∈ range n, f (z (k + 1) ω) =
      n * (ϖ ⬝ᵥ f) + incSum D z n ω + ((P *ᵥ φ) (z 0 ω) - (P *ᵥ φ) (z n ω)) := by
    intro n
    have h1 : ∀ k, f (z (k + 1) ω) = ϖ ⬝ᵥ f + D (z k ω) (z (k + 1) ω) +
        ((P *ᵥ φ) (z k ω) - (P *ᵥ φ) (z (k + 1) ω)) := by
      intro k; have := hφ (z (k + 1) ω); simp only [D]; linarith
    simp_rw [h1]
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    have h2 := sum_range_sub (fun k => (P *ᵥ φ) (z k ω)) n
    rw [incSum]
    linarith [show ∑ k ∈ range n, ((P *ᵥ φ) (z k ω) - (P *ᵥ φ) (z (k + 1) ω)) =
      -∑ k ∈ range n, ((P *ᵥ φ) (z (k + 1) ω) - (P *ᵥ φ) (z k ω)) by
        rw [← sum_neg_distrib]; exact sum_congr rfl fun k _ => by ring]
  have hbdd : Tendsto (fun n : ℕ => ((P *ᵥ φ) (z 0 ω) - (P *ᵥ φ) (z n ω)) / n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ => 2 * C / n) (fun n => ?_) ?_
    · rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
      gcongr
      calc |(P *ᵥ φ) (z 0 ω) - (P *ᵥ φ) (z n ω)| ≤ |(P *ᵥ φ) (z 0 ω)| + |(P *ᵥ φ) (z n ω)| :=
            abs_sub _ _
        _ ≤ 2 * C := by linarith [hPφC (z 0 ω), hPφC (z n ω)]
    · exact tendsto_const_div_atTop_nhds_zero_nat (2 * C)
  have hlim := (hω.add hbdd).const_add (ϖ ⬝ᵥ f)
  rw [add_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [hdecomp n]
  field_simp
  ring

end BBL
