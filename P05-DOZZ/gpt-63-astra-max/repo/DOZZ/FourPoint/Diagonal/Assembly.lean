/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.MomentReg
public import DOZZ.Hypergeom.ClassificationDiagonalConstraint

public section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace Topology
open scoped _root_.ENNReal _root_.NNReal

/-! Continuity at the colliding degenerate insertion. A fixed softened mass
dominates the real negative-insertion kernel near zero. -/

/-- In the half-unit disk, a fixed softened kernel dominates the unsoftened
negative insertion. Its reference point is separated from both fixed roots. -/
theorem diagonal_bpz_weight_bound
    (γ χ a b c : ℝ) (hγχ : 0 ≤ γ * χ) (z x : ℂ) (hz : ‖z‖ ≤ 1 / 2) :
    ENNReal.ofReal (bpzSoftWeight γ χ a b c 0 z x) ≤
      ENNReal.ofReal (4 ^ |γ * χ / 2|) *
        ENNReal.ofReal (bpzSoftWeight γ χ a b c 1 (1 / 2) x) := by
  have hzz : ‖(1 / 2 : ℂ) - z‖ ≤ 1 := by
    have h := norm_sub_le (1 / 2 : ℂ) z
    norm_num at h
    linarith
  have hplain : bpzSoftWeight γ χ a b c 0 z x ≤ bpzSoftWeight γ χ a b c 1 z x := by
    apply mul_le_mul_of_nonneg_right _ (bpzBaseWeight_nonneg x)
    simpa using Real.rpow_le_rpow (Complex.normSq_nonneg _) (by linarith) (div_nonneg hγχ (by norm_num))
  have hcmp := bpzSoft_rpow_le_of_norm_le_one (ε := 1) (by norm_num)
    (γ * χ / 2) hzz x
  have hcomp : bpzSoftWeight γ χ a b c 1 z x ≤
      4 ^ |γ * χ / 2| * bpzSoftWeight γ χ a b c 1 (1 / 2) x := by
    unfold bpzSoftWeight
    simpa only [one_pow, div_one, one_add_one_eq_two,
      show (2 : ℝ) * 2 = 4 by norm_num, mul_assoc] using mul_le_mul_of_nonneg_right hcmp (bpzBaseWeight_nonneg (γ := γ)
        (χ := χ) (α₁ := a) (α₂ := b) (α₃ := c) x)
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
  bound

/-- A finite softened reference mass gives continuity of the unsoftened mass at
zero, including the coincident insertion. -/
theorem diagonal_bpzMass_continuousAt_zero
    (γ χ a b c : ℝ) (hγχ : 0 ≤ γ * χ) (m : Measure ℂ)
    (hfinite : bpzMass γ χ a b c 1 m (1 / 2) < ⊤) :
    ContinuousAt (bpzMass γ χ a b c 0 m) 0 := by
  let bound : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (4 ^ |γ * χ / 2|) *
    ENNReal.ofReal (bpzSoftWeight γ χ a b c 1 (1 / 2) x)
  apply tendsto_lintegral_filter_of_dominated_convergence bound
  · exact Eventually.of_forall fun z => ENNReal.measurable_ofReal.comp
      (measurable_bpzSoftWeight 0 z)
  · filter_upwards [(by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)]
        with z hz
      exact (show ‖z‖ < 1 / 2 by simpa using hz).le)] with z hz
    exact ae_of_all m (diagonal_bpz_weight_bound γ χ a b c hγχ z · hz)
  · exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite.ne
  · apply ae_of_all
    intro x
    exact (ENNReal.continuous_ofReal.comp (by
      refine (Continuous.rpow_const ?_ (fun _ => Or.inr (div_nonneg hγχ (by norm_num)))).mul
        continuous_const
      fun_prop)).continuousAt.tendsto

/-! The physical reduced four-point function is continuous at zero. -/

/-- A negative insertion has a continuous reduced four-point expectation at the
coincident root. The fixed far-disk inverse moment supplies domination. -/
theorem fourPointT_continuousAt_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ μ χ a b c : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hχ : 0 < χ)
    (ha : a < Q γ) (hb : b < Q γ) (hc : c < Q γ)
    (hs : 2 * Q γ + χ < a + b + c)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    ContinuousAt (fun z : ℂ => fourPointT P M γ μ (-χ) a b c z) 0 := by
  let s := fourPointSExp γ (-χ) a b c
  have hsp : 0 < s := by
    apply div_pos _ hγ
    linarith
  have hmass : ∀ᵐ ω ∂P,
      ContinuousAt (bpzMass γ χ a b c 0 (M ω)) 0 := by
    filter_upwards [bpzMass_lt_top_ae (χ := χ) (α₁ := a) (α₂ := b) (α₃ := c)
      P X hX hγ hγ2 M hM hχ ha hb hc 1 (1 / 2) (by norm_num) (by norm_num)] with ω hω
    exact diagonal_bpzMass_continuousAt_zero γ χ a b c (mul_pos hγ hχ).le _ hω
  have hm (z : ℂ) : AEMeasurable (fun ω => bpzMass γ χ a b c 0 (M ω) z) P :=
    gmc_lintegral_aemeasurable P X hX γ hγ hγ2 M hM _
      (ENNReal.measurable_ofReal.comp (measurable_bpzSoftWeight 0 z))
  obtain ⟨k, hk, hlower⟩ := bpzMass_ge_farBall (γ := γ) (χ := χ) (α₁ := a)
    (α₂ := b) (α₃ := c) 1 zero_le_one
  let bound : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (k ^ (-s)) *
    ENNReal.rpow (M ω (bpzFarBall 1)) (-s)
  have hboundfin : ∫⁻ ω, bound ω ∂P < ⊤ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (bpz_farBall_negMoment_lt_top P X hX hγ hγ2 M hM 1 s hsp.le)
  have hbnd (z : ℂ) (hz : ‖z‖ ≤ 1) (ω : Ω) :
      ENNReal.rpow (bpzMass γ χ a b c 0 (M ω) z) (-s) ≤ bound ω := bpz_rpow_neg_le_of_le hk (by
      have _ := hM.1 ω
      exact measure_ne_top _ _)
      (hlower z hz 0 le_rfl zero_le_one _) s hsp.le
  have hmoment : Tendsto (fun z => ∫⁻ ω,
      ENNReal.rpow (bpzMass γ χ a b c 0 (M ω) z) (-s) ∂P) (𝓝 0)
      (𝓝 (∫⁻ ω, ENNReal.rpow (bpzMass γ χ a b c 0 (M ω) 0) (-s) ∂P)) := by
    apply tendsto_lintegral_filter_of_dominated_convergence' bound
    · exact Eventually.of_forall fun z => (hm z).pow_const (-s)
    · filter_upwards [Metric.ball_mem_nhds 0 zero_lt_one] with z hz
      exact ae_of_all P (hbnd z (show ‖z‖ < 1 by
        simpa using hz).le)
    · exact hboundfin.ne
    · filter_upwards [hmass] with ω hω
      exact (show Continuous (ENNReal.rpow · (-s)) from
        ENNReal.continuous_rpow_const).continuousAt.tendsto.comp hω.tendsto
  have hreal := (ENNReal.tendsto_toReal (lt_of_le_of_lt (lintegral_mono (hbnd 0 (by simp))) hboundfin).ne).comp hmoment
  apply (continuousAt_const.mul hreal).congr_of_eventuallyEq
  exact Eventually.of_forall fun z => fourPointT_eq_bpzMass P X hX hγ hγ2 M hM μ z

/-! Exact reduction of `DOZZ.degenerateFourPoint_diagonal_classification` to the BPZ conclusion.
Continuity at the puncture and the coincident-root value are proved physical inputs, rather
than extra hypotheses on the abstract Gauss PDE solution. -/

/-- The literal BPZ conclusion implies the literal diagonal classification.
The complete hypergeometric physical normalization, `real_gauss_solution_physical_normalization`,
supplies nonresonance, connection coefficients and their ratio. Physical continuity at zero and
root fusion identify its coefficient with the three-point constant. -/
theorem degenerateFourPoint_diagonal_classification_of_BPZ {Ω : Type*} [MeasurableSpace Ω]
    {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H)
    (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ) (γ μ χ α₁ α₂ α₃ : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hμ : 0 < μ)
    (hχ : χ = γ / 2 ∨ χ = 2 / γ)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 2 * Q γ + χ < α₁ + α₂ + α₃)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hBPZ : IsRealGaussSolution
      (gaussParameterA γ χ α₁ α₂ α₃)
      (gaussParameterB γ χ α₁ α₂ α₃)
      (gaussParameterC γ χ α₁)
      (fun z => fourPointT P M γ μ (-χ) α₁ α₂ α₃ z)) :
    let a := gaussParameterA γ χ α₁ α₂ α₃
    let b := gaussParameterB γ χ α₁ α₂ α₃
    let c := gaussParameterC γ χ α₁
    ∀ z ∈ gaussCutPlane,
      fourPointT P M γ μ (-χ) α₁ α₂ α₃ z =
        structureConstant P M γ μ (α₁ - χ) α₂ α₃ *
          (‖gaussFMinus H a b c z‖ ^ 2 +
            gaussCoefficientRatio a b c *
              ‖gaussFPlus H a b c z‖ ^ 2) := by
  have hχpos : 0 < χ := by
    rcases hχ with rfl | rfl
    · positivity
    · positivity
  have hnorm := real_gauss_solution_physical_normalization hH γ χ α₁ α₂ α₃
    hγ hγ₂ hχ hs hα₁ hα₂ hα₃
    (fun z => fourPointT P M γ μ (-χ) α₁ α₂ α₃ z) hBPZ (fourPointT_continuousAt_zero P X M γ μ χ α₁ α₂ α₃
      hγ hγ₂ hχpos hα₁ hα₂ hα₃ hs hX hM)
  rw [fourPointT_zero_eq_structureConstant P X M γ μ χ α₁ α₂ α₃ hγ hγ₂ hμ
    (by linarith) hα₂ hα₃ (by linarith) hX hM] at hnorm
  exact hnorm

/-! # Physical diagonal classification from the proved BPZ equation -/

/-- The normalized physical solution has the diagonal Gauss representation with its coefficient
fixed by `T(0) = C`. The physical charge domain supplies nonresonance and nonzero `K₂` (see
`DOZZ.gauss_physical_parameter_range` and `DOZZ.real_gauss_solution_physical_normalization`); the
general classification retains the guard `K₂ ≠ 0` (erratum K27, see
docs/ERRATA-AND-DEVIATIONS.md). -/
theorem _root_.DOZZ.degenerateFourPoint_diagonal_classification {Ω : Type*} [MeasurableSpace Ω]
    {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H)
    (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ) (γ μ χ α₁ α₂ α₃ : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hμ : 0 < μ)
    (hχ : χ = γ / 2 ∨ χ = 2 / γ)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 2 * Q γ + χ < α₁ + α₂ + α₃)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    let a := gaussParameterA γ χ α₁ α₂ α₃
    let b := gaussParameterB γ χ α₁ α₂ α₃
    let c := gaussParameterC γ χ α₁
    ∀ z ∈ gaussCutPlane,
      fourPointT P M γ μ (-χ) α₁ α₂ α₃ z =
        structureConstant P M γ μ (α₁ - χ) α₂ α₃ *
          (‖gaussFMinus H a b c z‖ ^ 2 +
            gaussCoefficientRatio a b c *
              ‖gaussFPlus H a b c z‖ ^ 2) := degenerateFourPoint_diagonal_classification_of_BPZ hH P X M γ μ χ α₁ α₂ α₃
    hγ hγ₂ hμ hχ hα₁ hα₂ hα₃ hs hX hM
    (degenerateFourPoint_BPZ P X M γ μ χ α₁ α₂ α₃
      hγ hγ₂ hμ hχ hα₁ hα₂ hα₃ hs hX hM)

end DOZZ.Proofs
