/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.SharpMoments.InverseUniform
public import DOZZ.GMC.SharpMoments.GluedFieldGaussian
public import DOZZ.GMC.SharpMoments.LaplaceProduct
public import DOZZ.GMC.FieldChaosNegativePower

/-! # The two-branch inequality and cutoff-uniform inverse moments -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- Every inverse moment of the cutoff mass of the reference disk is bounded uniformly in the
cutoff. -/
theorem regularizedGMC_reference_inverse_moment_uniform
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (q : ℝ) (hq : 0 < q) :
    ∃ K : ℝ, ∀ r : ℝ, 0 ≤ r →
      ∫⁻ ω, (regularizedGMC P Xc γ r ω (Metric.ball 0 (1 / 8))) ^ (-q) ∂P ≤ ENNReal.ofReal K := by
  classical
  let _ : IsProbabilityMeasure P := hX.1
  have : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
  let C : ℝ≥0 := ⟨Real.log 16 + (Real.log 3 + 2 * Real.log (1 + 1 / 8)), by
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16), Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3),
      Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 1 + 1 / 8)]⟩
  have hC : 0 < C := by
    rw [← NNReal.coe_pos]
    change 0 < Real.log 16 + (Real.log 3 + 2 * Real.log (1 + 1 / 8))
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 16), Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3),
      Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 1 + 1 / 8)]
  refine regularizedGMC_reference_inverse_moment_uniform_of_twoBranch P X hX Xc hXc γ hγ hγ2 C hC
    (fun r hr x => ?_) q hq
  have hr0 : 0 ≤ r := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  set D : Set ℂ := Metric.ball (0 : ℂ) (1 / 8)
  set D₁ : Set ℂ := Metric.ball invSubCenterLeft (1 / 4 * (1 / 8))
  set D₂ : Set ℂ := Metric.ball invSubCenterRight (1 / 4 * (1 / 8))
  set U : Set ℂ := D₁ ∪ D₂
  have hD : MeasurableSet D := Metric.isOpen_ball.measurableSet
  have hD₁ : MeasurableSet D₁ := Metric.isOpen_ball.measurableSet
  have hD₂ : MeasurableSet D₂ := Metric.isOpen_ball.measurableSet
  have hU : MeasurableSet U := hD₁.union hD₂
  have hlt {b z : ℂ} (hb : ‖b‖ = 1 / 16) (hz : z ∈ Metric.ball b (1 / 4 * (1 / 8))) : ‖z‖ < 1 / 8 := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h := norm_add_le b (z - b); rw [add_sub_cancel] at h; linarith
  have hsep {x y : ℂ} (hx : x ∈ D₁) (hy : y ∈ D₂) : 1 / 16 ≤ ‖x - y‖ := by
    rw [Metric.mem_ball, dist_eq_norm] at hx hy
    have hc : ‖invSubCenterLeft - invSubCenterRight‖ = 1 / 8 := by
      rw [invSubCenterLeft, invSubCenterRight, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; norm_num
    have h1 := norm_sub_le_norm_sub_add_norm_sub invSubCenterLeft x y
    have h2 := norm_sub_le_norm_sub_add_norm_sub invSubCenterLeft y invSubCenterRight
    rw [norm_sub_rev invSubCenterLeft x] at h1; linarith
  have hUD : U ⊆ D := fun z hz => by
    rw [Metric.mem_ball, dist_zero_right]
    exact hz.elim (hlt norm_invSubCenterLeft) (hlt norm_invSubCenterRight)
  have hcovSep {x y : ℂ} (hx : x ∈ D₁) (hy : y ∈ D₂) : ∫ ω, Xc ω x r * Xc ω y r ∂P ≤ (C : ℝ) := by
    have h := circleField_covariance_le_log P X hX Xc hXc (1 / 8) r (by norm_num) hr0 x y
      (hlt norm_invSubCenterLeft hx).le (hlt norm_invSubCenterRight hy).le
    have hs := hsep hx hy
    have hmax : 1 / 16 ≤ max ‖x - y‖ (Real.exp (-r)) := le_max_of_le_left hs
    have hlog : Real.log (1 / max ‖x - y‖ (Real.exp (-r))) ≤ Real.log 16 :=
      Real.log_le_log (by positivity) ((div_le_iff₀ (by linarith)).mpr (by linarith))
    change _ ≤ Real.log 16 + (Real.log 3 + 2 * Real.log (1 + 1 / 8)); linarith
  have hfin := regularizedGMC_finite_ae P X hX Xc hXc γ r
  have hstep1 : cutoffLaplace P Xc γ r D x ≤ cutoffLaplace P Xc γ r U x :=
    integral_mono_ae (integrable_cutoffLaplace_integrand P X hX Xc hXc γ r D hD _ (Real.exp_pos x).le)
      (integrable_cutoffLaplace_integrand P X hX Xc hXc γ r U hU _ (Real.exp_pos x).le)
      (hfin.mono fun ω _ => Real.exp_le_exp.mpr <| by
        nlinarith [ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hUD), Real.exp_pos x])
  set Φ : Ω → ℂ → ℝ := fun ω z => Xc ω z r
  have hΦ : IsCenteredGaussianField P Φ := circleAverage_isCenteredGaussianField P X hX Xc hXc r
  have hΨ := gluedField_isCenteredGaussianField P Φ hΦ D₁ hD₁ C
  set PY : Measure (Ω × Ω × ℝ) := P.prod (P.prod (gaussianReal 0 C))
  set νM : Measure ℂ := gmcReferenceMeasure.restrict U
  set ν : FiniteMeasure ℂ := ⟨νM, isFiniteMeasure_restrict.mpr
    (ne_top_of_le_ne_top gmcReferenceMeasure_univ_ne_top (measure_mono (Set.subset_univ _)))⟩
  have hν : ν ≠ 0 := fun h0 => by
    have hval : gmcReferenceMeasure U = 0 := by
      have := congrArg (fun μ : FiniteMeasure ℂ => (μ : Measure ℂ) Set.univ) h0
      simpa [ν, νM, Measure.restrict_apply_univ] using this
    have hzero : gmcReferenceMeasure D₁ = 0 := measure_mono_null Set.subset_union_left hval
    have hv1 : gmcReferenceMeasure D₁ = volume D₁ := by
      simpa [Measure.restrict_apply_univ] using congrArg (fun μ : Measure ℂ => μ Set.univ)
        (gmcReferenceMeasure_restrict_unit_chart D₁ hD₁ fun z hz => (hlt norm_invSubCenterLeft hz).le.trans (by norm_num))
    have hv0 : gmcReferenceMeasure (Metric.ball (0 : ℂ) (1 / 4 * (1 / 8))) = volume (Metric.ball (0 : ℂ) (1 / 4 * (1 / 8))) := by
      simpa [Measure.restrict_apply_univ] using congrArg (fun μ : Measure ℂ => μ Set.univ)
        (gmcReferenceMeasure_restrict_unit_chart _ Metric.isOpen_ball.measurableSet fun z hz => by
          rw [Metric.mem_ball, dist_zero_right] at hz; linarith)
    rw [hv1, Measure.addHaar_ball_center, ← hv0] at hzero
    exact (gmc_reference_ball_intensity_pos (by norm_num : (0 : ℝ) < 1 / 4 * (1 / 8)) (by norm_num)).ne' hzero
  have hcov : ∀ᵐ xy ∂(ν : Measure ℂ).prod ν,
      gaussianCovariance P (fun ω => Φ ω xy.1) (fun ω => Φ ω xy.2) ≤
        gaussianCovariance PY (fun ω => gluedField Φ D₁ ω xy.1) (fun ω => gluedField Φ D₁ ω xy.2) := by
    have hmemU : ∀ᵐ xy ∂(ν : Measure ℂ).prod ν, xy.1 ∈ U ∧ xy.2 ∈ U := by
      change ∀ᵐ xy ∂νM.prod νM, _; rw [Measure.prod_restrict]; exact ae_restrict_mem (hU.prod hU)
    filter_upwards [hmemU] with xy ⟨hx, hy⟩
    unfold gaussianCovariance
    by_cases hx1 : xy.1 ∈ D₁ <;> by_cases hy1 : xy.2 ∈ D₁
    · rw [gluedField_covariance_of_mem_of_mem P Φ hΦ D₁ C hx1 hy1]; linarith [C.2]
    · rw [gluedField_covariance_of_mem_of_notMem P Φ hΦ D₁ C hx1 hy1]; exact hcovSep hx1 (hy.resolve_left hy1)
    · rw [show ∫ q, gluedField Φ D₁ q xy.1 * gluedField Φ D₁ q xy.2 ∂PY =
          ∫ q, gluedField Φ D₁ q xy.2 * gluedField Φ D₁ q xy.1 ∂PY by congr 1; funext q; ring,
        gluedField_covariance_of_mem_of_notMem P Φ hΦ D₁ C hy1 hx1,
        show ∫ ω, Φ ω xy.1 * Φ ω xy.2 ∂P = ∫ ω, Φ ω xy.2 * Φ ω xy.1 ∂P by congr 1; funext ω; ring]
      exact hcovSep hy1 (hx.resolve_left hx1)
    · rw [gluedField_covariance_of_notMem_of_notMem P Φ hΦ D₁ C hx1 hy1]; linarith [C.2]
  have hdiag : ∀ᵐ z ∂(ν : Measure ℂ),
      gaussianVariance P (fun ω => Φ ω z) ≤ gaussianVariance PY (fun ω => gluedField Φ D₁ ω z) :=
    ae_of_all _ fun z => by
      unfold gaussianVariance gaussianCovariance
      by_cases hz : z ∈ D₁
      · rw [gluedField_covariance_of_mem_of_mem P Φ hΦ D₁ C hz hz]; linarith [C.2]
      · rw [gluedField_covariance_of_notMem_of_notMem P Φ hΦ D₁ C hz hz]; linarith [C.2]
  have hK := kahane_field_laplace_of_nonzero_finite_measure_eq P PY Φ (gluedField Φ D₁) hΦ hΨ
    ν hν (fun _ => 1) measurable_const ⟨1, fun _ => le_rfl⟩ γ (Real.exp x) (Real.exp_pos x).le hcov hdiag
  have hLeft : (∫⁻ ω, ENNReal.ofReal (Real.exp (-(Real.exp x) * (fieldChaosMass P Φ (ν : Measure ℂ) (fun _ => 1) γ ω).toReal)) ∂P) =
      ENNReal.ofReal (cutoffLaplace P Xc γ r U x) := by
    rw [cutoffLaplace, ofReal_integral_eq_lintegral_ofReal
      (integrable_cutoffLaplace_integrand P X hX Xc hXc γ r U hU _ (Real.exp_pos x).le)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact lintegral_congr fun ω => by rw [regularizedGMC_apply_eq_fieldChaosMass P X hX Xc hXc γ r U hU ω]; rfl
  set S : ℝ → ℝ := fun ξ => Real.exp (x + γ * ξ - γ ^ 2 * C / 2)
  set m₁ : Ω → ℝ := fun ω => (regularizedGMC P Xc γ r ω D₁).toReal
  set m₂ : Ω → ℝ := fun ω => (regularizedGMC P Xc γ r ω D₂).toReal
  have hm₁ : Measurable m₁ := measurable_regularizedGMC_apply_toReal P X hX Xc hXc γ r D₁ hD₁
  have hm₂ : Measurable m₂ := measurable_regularizedGMC_apply_toReal P X hX Xc hXc γ r D₂ hD₂
  have hSm : Measurable S := by dsimp [S]; fun_prop
  have hRight : (∫⁻ q, ENNReal.ofReal (Real.exp (-(Real.exp x) *
      (fieldChaosMass PY (gluedField Φ D₁) (ν : Measure ℂ) (fun _ => 1) γ q).toReal)) ∂PY) =
      ENNReal.ofReal (∫ ξ, cutoffLaplace P Xc γ r D₁ (x + γ * ξ - γ ^ 2 * C / 2) *
        cutoffLaplace P Xc γ r D₂ (x + γ * ξ - γ ^ 2 * C / 2) ∂gaussianReal 0 C) := by
    have hr1 : νM.restrict D₁ = gmcReferenceMeasure.restrict D₁ := by
      rw [Measure.restrict_restrict hD₁, Set.inter_eq_left.mpr Set.subset_union_left]
    have hr2 : νM.restrict D₁ᶜ = gmcReferenceMeasure.restrict D₂ := by
      rw [Measure.restrict_restrict hD₁.compl]; congr 1; ext z
      exact ⟨fun ⟨h1, h2⟩ => h2.resolve_left h1, fun hz => ⟨fun h1 => by linarith [hsep h1 hz, norm_zero, sub_self z], Or.inr hz⟩⟩
    have hRP : ∀ᵐ q ∂PY, ENNReal.ofReal (Real.exp (-(Real.exp x) *
        (fieldChaosMass PY (gluedField Φ D₁) (ν : Measure ℂ) (fun _ => 1) γ q).toReal)) =
        ENNReal.ofReal (Real.exp (-S q.2.2 * m₁ q.1) * Real.exp (-S q.2.2 * m₂ q.2.1)) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hfin,
        Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hfin)] with q hq1 hq2
      congr 1; change Real.exp (-(Real.exp x) * (fieldChaosMass PY (gluedField Φ D₁) νM (fun _ => 1) γ q).toReal) = _
      rw [gluedField_fieldChaosMass P Φ hΦ D₁ hD₁ C νM (fun _ => 1) γ q, hr1, hr2,
        ← regularizedGMC_apply_eq_fieldChaosMass P X hX Xc hXc γ r D₁ hD₁,
        ← regularizedGMC_apply_eq_fieldChaosMass P X hX Xc hXc γ r D₂ hD₂,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← Real.exp_add]
      congr 1; dsimp only [S, m₁, m₂]
      rw [show x + γ * q.2.2 - γ ^ 2 * (C : ℝ) / 2 = x + (γ * q.2.2 - γ ^ 2 / 2 * C) by ring, Real.exp_add]; ring
    have hint : Integrable (fun q : Ω × Ω × ℝ => Real.exp (-S q.2.2 * m₁ q.1) * Real.exp (-S q.2.2 * m₂ q.2.1)) PY :=
      Integrable.of_bound (C := 1)
        ((Real.measurable_exp.comp (((hSm.comp (measurable_snd.comp measurable_snd)).neg).mul (hm₁.comp measurable_fst))).mul
          (Real.measurable_exp.comp (((hSm.comp (measurable_snd.comp measurable_snd)).neg).mul (hm₂.comp (measurable_fst.comp measurable_snd))))).aestronglyMeasurable
        (Eventually.of_forall fun q => by
          rw [norm_mul]
          exact (mul_le_mul (laplaceProduct_integrand_bound _ _ (Real.exp_pos _).le ENNReal.toReal_nonneg)
            (laplaceProduct_integrand_bound _ _ (Real.exp_pos _).le ENNReal.toReal_nonneg) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    rw [lintegral_congr_ae hRP, ← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
      integral_prod_prod_exp_mul_exp P (gaussianReal 0 C) m₁ m₂ hm₁ hm₂ (fun _ => ENNReal.toReal_nonneg)
        (fun _ => ENNReal.toReal_nonneg) S hSm fun _ => (Real.exp_pos _).le]; rfl
  rw [hLeft, hRight] at hK
  exact hstep1.trans ((ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ =>
    mul_nonneg (cutoffLaplace_nonneg P Xc γ r D₁ _) (cutoffLaplace_nonneg P Xc γ r D₂ _))).mp hK)

end DOZZ.Proofs
