/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Construction.RootedCircleMassLimit
public import DOZZ.GMC.EquatorGFFChaosTransportLaw
public import DOZZ.GMC.SharpMoments.InverseUniform
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # The two-branch inequality and cutoff-uniform inverse moments

On the two separated subdisks `D₁, D₂` of the reference disk, the circle covariance is bounded by
the constant `invSepConst`. Kahane's Laplace comparison between the circle field on `D₁ ∪ D₂` and
the glued field (independent copies on `D₁` and `D₂` plus a common Gaussian scalar of variance
`invSepConst`) gives the two-branch inequality: the reference Laplace transform is at most the
Gaussian average of the product of the two subdisk transforms. With `InverseUniform` this proves
every inverse moment of the cutoff reference mass, uniformly in the cutoff. -/

/-- The covariance bound across the two subdisks. -/
def invSepConst : ℝ≥0 :=
  ⟨Real.log 16 + (Real.log 3 + 2 * Real.log (1 + 1 / 8)), by
    have h1 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h3 : 0 ≤ Real.log (1 + 1 / 8) := Real.log_nonneg (by norm_num)
    linarith⟩

theorem invSepConst_pos : 0 < invSepConst := by
  rw [← NNReal.coe_pos]
  change 0 < Real.log 16 + (Real.log 3 + 2 * Real.log (1 + 1 / 8))
  positivity

theorem norm_le_of_mem_invSub {b x : ℂ} (hb : ‖b‖ = 1 / 16)
    (hx : x ∈ Metric.ball b (1 / 4 * (1 / 8))) : ‖x‖ ≤ 1 / 8 := by
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have := norm_le_norm_add_norm_sub' x b
  linarith

theorem invSub_sep {x y : ℂ} (hx : x ∈ Metric.ball invSubCenterLeft (1 / 4 * (1 / 8)))
    (hy : y ∈ Metric.ball invSubCenterRight (1 / 4 * (1 / 8))) : 1 / 16 ≤ ‖x - y‖ := by
  rw [Metric.mem_ball, dist_eq_norm] at hx hy
  have hc : ‖invSubCenterLeft - invSubCenterRight‖ = 1 / 8 := by
    rw [invSubCenterLeft, invSubCenterRight, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    norm_num
  have h := norm_sub_le_norm_sub_add_norm_sub invSubCenterLeft x y
  have h' := norm_sub_le_norm_sub_add_norm_sub x y invSubCenterRight
  have hxl : ‖invSubCenterLeft - x‖ = ‖x - invSubCenterLeft‖ := norm_sub_rev _ _
  have hlr := norm_sub_le_norm_sub_add_norm_sub invSubCenterLeft y invSubCenterRight
  linarith

theorem invSub_disjoint :
    Disjoint (Metric.ball invSubCenterLeft (1 / 4 * (1 / 8)))
      (Metric.ball invSubCenterRight (1 / 4 * (1 / 8))) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have := invSub_sep hx hx'
  simp at this
  linarith

/-- The circle covariance between the two subdisks is at most `invSepConst`. -/
theorem circleField_covariance_le_invSepConst
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (r : ℝ) (hr : 0 ≤ r) {x y : ℂ}
    (hx : x ∈ Metric.ball invSubCenterLeft (1 / 4 * (1 / 8)))
    (hy : y ∈ Metric.ball invSubCenterRight (1 / 4 * (1 / 8))) :
    ∫ ω, Xc ω x r * Xc ω y r ∂P ≤ invSepConst := by
  have h := circleField_covariance_le_log P X hX Xc hXc (1 / 8) r (by norm_num) hr x y
    (norm_le_of_mem_invSub norm_invSubCenterLeft hx)
    (norm_le_of_mem_invSub norm_invSubCenterRight hy)
  have hmax : 1 / 16 ≤ max ‖x - y‖ (Real.exp (-r)) := le_max_of_le_left (invSub_sep hx hy)
  have hlog : Real.log (1 / max ‖x - y‖ (Real.exp (-r))) ≤ Real.log 16 := by
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ (by linarith)]
    linarith
  change _ ≤ Real.log 16 + (Real.log 3 + 2 * Real.log (1 + 1 / 8))
  linarith

theorem norm_lt_of_mem_invSub {b x : ℂ} (hb : ‖b‖ = 1 / 16)
    (hx : x ∈ Metric.ball b (1 / 4 * (1 / 8))) : ‖x‖ < 1 / 8 := by
  rw [Metric.mem_ball, dist_eq_norm] at hx
  refine lt_of_le_of_lt (b := ‖b‖ + ‖x - b‖) ?_ ?_
  · have h := norm_add_le b (x - b)
    rwa [add_sub_cancel] at h
  linarith

/-- The two-branch inequality at every cutoff: Kahane's Laplace comparison with two independent
copies of the circle field on the subdisks and a common scalar of variance `invSepConst`. -/
theorem cutoffLaplace_twoBranch
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ) (hr : 0 ≤ r) (x : ℝ) :
    cutoffLaplace P Xc γ r (Metric.ball 0 (1 / 8)) x ≤
      ∫ ξ, cutoffLaplace P Xc γ r (Metric.ball invSubCenterLeft (1 / 4 * (1 / 8)))
          (x + γ * ξ - γ ^ 2 * invSepConst / 2) *
        cutoffLaplace P Xc γ r (Metric.ball invSubCenterRight (1 / 4 * (1 / 8)))
          (x + γ * ξ - γ ^ 2 * invSepConst / 2) ∂gaussianReal 0 invSepConst := by
  classical
  let _ : IsProbabilityMeasure P := hX.1
  have : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
  set C : ℝ≥0 := invSepConst with hCdef
  set D : Set ℂ := Metric.ball 0 (1 / 8) with hDdef
  set D₁ : Set ℂ := Metric.ball invSubCenterLeft (1 / 4 * (1 / 8)) with hD₁def
  set D₂ : Set ℂ := Metric.ball invSubCenterRight (1 / 4 * (1 / 8)) with hD₂def
  set U : Set ℂ := D₁ ∪ D₂ with hUdef
  have hD : MeasurableSet D := Metric.isOpen_ball.measurableSet
  have hD₁ : MeasurableSet D₁ := Metric.isOpen_ball.measurableSet
  have hD₂ : MeasurableSet D₂ := Metric.isOpen_ball.measurableSet
  have hU := hD₁.union hD₂
  have hUD : U ⊆ D := by
    intro z hz
    rw [hDdef, Metric.mem_ball, dist_zero_right]
    rcases hz with hz | hz
    · exact norm_lt_of_mem_invSub norm_invSubCenterLeft hz
    · exact norm_lt_of_mem_invSub norm_invSubCenterRight hz
  have hfin := regularizedGMC_finite_ae P X hX Xc hXc γ r
  -- Step 1: shrinking the disk to the two subdisks increases the Laplace transform
  -- Step 2: Kahane's Laplace comparison with the glued field
  set Φ : Ω → ℂ → ℝ := fun ω z => Xc ω z r with hΦdef
  have hΦ := circleAverage_isCenteredGaussianField P X hX Xc hXc r
  set PY : Measure (Ω × Ω × ℝ) := P.prod (P.prod (gaussianReal 0 C)) with hPY
  let _ : IsProbabilityMeasure (gaussianReal 0 C) := inferInstance
  let _ : IsProbabilityMeasure PY := inferInstance
  set νM : Measure ℂ := gmcReferenceMeasure.restrict U with hνM
  set ν : FiniteMeasure ℂ := ⟨νM, (isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top gmcReferenceMeasure_univ_ne_top (measure_mono (Set.subset_univ _))))⟩ with hνdef
  have hσpos : gmcReferenceMeasure D₁ ≠ 0 := by
    have hpos := gmc_reference_ball_intensity_pos (by norm_num : (0 : ℝ) < 1 / 4 * (1 / 8))
      (by norm_num)
    intro hzero
    -- translate positivity: reference density is `1` on the unit disk, so mass is volume
    rw [show gmcReferenceMeasure D₁ = volume D₁ by
      have := congrArg (· Set.univ) (gmcReferenceMeasure_restrict_unit_chart D₁ hD₁ (fun z hz =>
        (norm_le_of_mem_invSub norm_invSubCenterLeft hz).trans (by norm_num)))
      simpa [Measure.restrict_apply_univ] using this,
      hD₁def, Measure.addHaar_ball_center] at hzero
    conv at hpos => rhs; equals volume (Metric.ball (0 : ℂ) (1 / 4 * (1 / 8))) =>
      have := congrArg (· Set.univ) (gmcReferenceMeasure_restrict_unit_chart (Metric.ball (0 : ℂ) (1 / 4 * (1 / 8)))
        Metric.isOpen_ball.measurableSet (fun z hz => by
          rw [Metric.mem_ball, dist_zero_right] at hz; linarith))
      simpa [Measure.restrict_apply_univ] using this
    exact hpos.ne' hzero
  have hcov : ∀ᵐ xy ∂(ν : Measure ℂ).prod ν,
      gaussianCovariance P (fun ω => Φ ω xy.1) (fun ω => Φ ω xy.2) ≤
        gaussianCovariance PY (fun ω => gluedField Φ D₁ ω xy.1)
          (fun ω => gluedField Φ D₁ ω xy.2) := by
    filter_upwards [(by
      conv_lhs => arg 1; equals (gmcReferenceMeasure.prod gmcReferenceMeasure).restrict (U ×ˢ U) =>
        change νM.prod νM = _
        rw [hνM, Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (hU.prod hU)] with xy hxy
      exact hxy)] with xy ⟨hx, hy⟩
    have hC0 := C.2
    unfold gaussianCovariance
    by_cases hx1 : xy.1 ∈ D₁ <;> by_cases hy1 : xy.2 ∈ D₁
    · rw [gluedField_covariance_of_mem_of_mem P Φ hΦ D₁ C hx1 hy1]
      linarith
    · exact gluedField_covariance_of_mem_of_notMem P Φ hΦ D₁ C hx1 hy1 ▸ circleField_covariance_le_invSepConst P X hX Xc hXc r hr hx1 (hy.resolve_left hy1)
    · rw [show ∫ q, gluedField Φ D₁ q xy.1 * gluedField Φ D₁ q xy.2 ∂PY =
        ∫ q, gluedField Φ D₁ q xy.2 * gluedField Φ D₁ q xy.1 ∂PY by
        congr 1
        funext q
        exact mul_comm _ _,
        gluedField_covariance_of_mem_of_notMem P Φ hΦ D₁ C hy1 hx1]
      have hcomm' : ∫ ω, Φ ω xy.1 * Φ ω xy.2 ∂P = ∫ ω, Φ ω xy.2 * Φ ω xy.1 ∂P := by
        congr 1
        funext ω
        exact mul_comm _ _
      exact hcomm' ▸ (circleField_covariance_le_invSepConst P X hX Xc hXc r hr hy1 (hx.resolve_left hx1))
    · rw [gluedField_covariance_of_notMem_of_notMem P Φ hΦ D₁ C hx1 hy1]
      linarith
  have hK := kahane_field_laplace_of_nonzero_finite_measure_eq P PY Φ (gluedField Φ D₁) hΦ (gluedField_isCenteredGaussianField P Φ hΦ D₁ hD₁ C)
    ν (by
      intro h0
      have hval : (ν : Measure ℂ) Set.univ = 0 := by rw [h0]; rfl
      change νM Set.univ = 0 at hval
      rw [hνM, Measure.restrict_apply_univ] at hval
      exact hσpos (measure_mono_null Set.subset_union_left hval)) (fun _ => 1) measurable_const ⟨1, fun _ => le_rfl⟩ γ (Real.exp x)
    (Real.exp_pos x).le hcov (by
      filter_upwards [] with z
      have hC0 := C.2
      unfold gaussianVariance gaussianCovariance
      by_cases hz : z ∈ D₁
      · rw [gluedField_covariance_of_mem_of_mem P Φ hΦ D₁ C hz hz]
        linarith
      · rw [gluedField_covariance_of_notMem_of_notMem P Φ hΦ D₁ C hz hz]
        linarith)
  -- Step 3: identify the left side with the Laplace transform on `U`
  have hLeft : (∫⁻ ω, ENNReal.ofReal (Real.exp (-(Real.exp x) *
      (fieldChaosMass P Φ (ν : Measure ℂ) (fun _ => 1) γ ω).toReal)) ∂P) =
      ENNReal.ofReal (cutoffLaplace P Xc γ r U x) := by
    rw [cutoffLaplace, ofReal_integral_eq_lintegral_ofReal
      (integrable_cutoffLaplace_integrand P X hX Xc hXc γ r U hU _ (Real.exp_pos x).le)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    apply lintegral_congr
    intro ω
    rw [regularizedGMC_apply_eq_fieldChaosMass P X hX Xc hXc γ r U hU ω]
    rfl
  -- Step 4: identify the right side with the product of the subdisk transforms
  set S : ℝ → ℝ := fun ξ => Real.exp (x + γ * ξ - γ ^ 2 * C / 2) with hS
  set m₁ : Ω → ℝ := fun ω => (regularizedGMC P Xc γ r ω D₁).toReal with hm₁
  set m₂ : Ω → ℝ := fun ω => (regularizedGMC P Xc γ r ω D₂).toReal with hm₂
  have hm₁meas := measurable_regularizedGMC_apply_toReal P X hX Xc hXc γ r D₁ hD₁
  have hm₂meas := measurable_regularizedGMC_apply_toReal P X hX Xc hXc γ r D₂ hD₂
  have hSmeas : Measurable S := by
    fun_prop
  have hrestr₁ : νM.restrict D₁ = gmcReferenceMeasure.restrict D₁ := by
    rw [hνM, Measure.restrict_restrict hD₁, Set.inter_eq_left.mpr Set.subset_union_left]
  have hrestr₂ : νM.restrict D₁ᶜ = gmcReferenceMeasure.restrict D₂ := by
    rw [hνM, Measure.restrict_restrict hD₁.compl]
    congr 1
    ext z
    constructor
    · grind
    · intro hz
      exact ⟨Set.disjoint_left.mp invSub_disjoint.symm hz, Or.inr hz⟩
  have hfinY : ∀ᵐ q ∂PY, IsFiniteMeasure (regularizedGMC P Xc γ r q.1) ∧
      IsFiniteMeasure (regularizedGMC P Xc γ r q.2.1) := by
    filter_upwards [((Measure.quasiMeasurePreserving_fst).ae hfin), ((Measure.quasiMeasurePreserving_snd).ae ((Measure.quasiMeasurePreserving_fst).ae hfin))] with q hq1 hq2
    exact ⟨hq1, hq2⟩
  have hRightPoint : ∀ᵐ q ∂PY,
      ENNReal.ofReal (Real.exp (-(Real.exp x) *
        (fieldChaosMass PY (gluedField Φ D₁) (ν : Measure ℂ) (fun _ => 1) γ q).toReal)) =
      ENNReal.ofReal (Real.exp (-S q.2.2 * m₁ q.1) * Real.exp (-S q.2.2 * m₂ q.2.1)) := by
    filter_upwards [hfinY] with q ⟨hq1, hq2⟩
    congr 1
    erw [gluedField_fieldChaosMass P Φ hΦ D₁ hD₁ C νM (fun _ => 1) γ q, hrestr₁, hrestr₂,
      ← regularizedGMC_apply_eq_fieldChaosMass P X hX Xc hXc γ r D₁ hD₁,
      ← regularizedGMC_apply_eq_fieldChaosMass P X hX Xc hXc γ r D₂ hD₂,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← Real.exp_add]
    congr 1
    rw [hS, hm₁, hm₂]
    simp only [show x + γ * q.2.2 - γ ^ 2 * C / 2 = x + (γ * q.2.2 - γ ^ 2 / 2 * C) by ring,
      Real.exp_add]
    ring
  rw [hLeft] at hK
  conv at hK => rhs; equals ENNReal.ofReal (∫ ξ, cutoffLaplace P Xc γ r D₁ (x + γ * ξ - γ ^ 2 * C / 2) *
    cutoffLaplace P Xc γ r D₂ (x + γ * ξ - γ ^ 2 * C / 2) ∂gaussianReal 0 C) =>
    rw [lintegral_congr_ae hRightPoint]
    have hSnn : ∀ ξ, 0 ≤ S ξ := fun ξ => (Real.exp_pos _).le
    rw [← ofReal_integral_eq_lintegral_ofReal (by
      refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun q => ?_)
      · fun_prop
      · simpa using le_of_le_of_eq (mul_le_mul (laplaceProduct_integrand_bound _ _ (hSnn _) ENNReal.toReal_nonneg)
          (laplaceProduct_integrand_bound _ _ (hSnn _) ENNReal.toReal_nonneg)
          (norm_nonneg _) zero_le_one) (one_mul 1))
      (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
      integral_prod_prod_exp_mul_exp P (gaussianReal 0 C) m₁ m₂ hm₁meas hm₂meas
        (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg) S hSmeas hSnn]
    rfl
  refine le_trans ?_ ((ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun ξ => mul_nonneg (cutoffLaplace_nonneg P Xc γ r D₁ _)
    (cutoffLaplace_nonneg P Xc γ r D₂ _))).mp hK)
  refine integral_mono_ae (integrable_cutoffLaplace_integrand P X hX Xc hXc γ r D hD _
    (Real.exp_pos x).le) (integrable_cutoffLaplace_integrand P X hX Xc hXc γ r U hU _
    (Real.exp_pos x).le) ?_
  filter_upwards [hfin] with ω hω
  apply Real.exp_le_exp.mpr
  have hmono : (regularizedGMC P Xc γ r ω U).toReal ≤ (regularizedGMC P Xc γ r ω D).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hUD)
  nlinarith [Real.exp_pos x]

/-- Every inverse moment of the cutoff mass of the reference disk is bounded uniformly in the
cutoff. -/
theorem regularizedGMC_reference_inverse_moment_uniform
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (q : ℝ) (hq : 0 < q) :
    ∃ K : ℝ, ∀ r : ℝ, 0 ≤ r →
      ∫⁻ ω, (regularizedGMC P Xc γ r ω (Metric.ball 0 (1 / 8))) ^ (-q) ∂P ≤ ENNReal.ofReal K :=
  regularizedGMC_reference_inverse_moment_uniform_of_twoBranch P X hX Xc hXc γ hγ hγ2
    invSepConst invSepConst_pos (fun r hr x => cutoffLaplace_twoBranch P X hX Xc hXc γ r
      (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]) x) q hq

/-! # Inverse moments of the limiting chaos on the logarithmic chart

Cutoff masses of bounded sets converge in `L¹`, hence in probability, to the limiting masses, so
Fatou transfers every cutoff-uniform extended moment bound to the limit. Applied to the
cutoff-uniform inverse moments of the reference disk and combined with exact scaling, this gives
every inverse moment of the limiting mass of every disk in the logarithmic chart; in particular
these masses are almost surely positive. -/

/-- Fatou: a cutoff-uniform bound on an extended moment of a bounded set mass passes to every
`IsGMCOf` limit, for every real order. -/
theorem gmcMassMoment_le_of_cutoff_uniform
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (A : Set ℂ) (hA : MeasurableSet A) (R : ℝ) (hAR : A ⊆ Metric.closedBall 0 R)
    (p : ℝ) (C : ℝ≥0∞)
    (hbound : ∀ r : ℝ, 0 ≤ r → gmcMassMoment P (regularizedGMC P Xc γ r) A p ≤ C) :
    gmcMassMoment P M A p ≤ C := by
  let _ : IsProbabilityMeasure P := hX.1
  -- convergence in measure of the real masses along the natural cutoffs
  let f : ℕ → Ω → ℝ := fun n ω => (regularizedGMC P Xc γ n ω A).toReal
  let g : Ω → ℝ := fun ω => (M ω A).toReal
  have hfmeas : ∀ n, Measurable (f n) := fun n =>
    measurable_regularizedGMC_apply_toReal P X hX Xc hXc γ n A hA
  have hgmeas :=
    ENNReal.measurable_toReal.comp_aemeasurable
      (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM A hA)
  have hL1nat :=
    (equatorGFF_GMC_bounded_mass_l1_of_uniform_L1 P X hX γ hγ hγ2 M hM Xc hXc A hA R hAR).comp tendsto_natCast_atTop_atTop
  have hconv : TendstoInMeasure P f atTop g := by
    intro ε hε
    by_cases hεtop : ε = ⊤
    · have hzero : ∀ n, P {ω | ε ≤ edist (f n ω) (g ω)} = 0 := by
        intro n
        rw [hεtop]
        conv_lhs => arg 2; equals ∅ =>
          ext ω
          simp [edist_ne_top]
        rw [measure_empty]
      simp [hzero]
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
        have := ENNReal.Tendsto.div_const hL1nat (Or.inr hε.ne')
        simpa using this)
        (fun _ => zero_le) ?_
      intro n
      refine le_trans (measure_mono ?_) (meas_ge_le_lintegral_div (ENNReal.measurable_ofReal.comp_aemeasurable (continuous_abs.measurable.comp_aemeasurable
        ((hfmeas n).aemeasurable.sub hgmeas))) hε.ne' hεtop)
      intro ω hω
      change ε ≤ _ at hω
      rwa [edist_dist, Real.dist_eq] at hω
  have hlim := lintegral_ennreal_rpow_le_of_tendstoInMeasure P f g p C hconv (fun n =>
    (ENNReal.continuous_rpow_const.measurable.comp
      (ENNReal.measurable_ofReal.comp ((hfmeas n).max measurable_const))).aemeasurable)
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) (by
      intro n
      refine le_trans (le_of_eq ?_) (hbound n (Nat.cast_nonneg n))
      apply lintegral_congr_ae
      filter_upwards [(fun n : ℕ => regularizedGMC_finite_ae P X hX Xc hXc γ (n : ℝ)) n] with ω hω
      rw [max_eq_left ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _)])
  refine le_trans (le_of_eq ?_) hlim
  apply lintegral_congr
  intro ω
  have : IsFiniteMeasure (M ω) := hM.1 ω
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Every inverse moment of the limiting mass of the reference disk is finite. -/
theorem gmc_reference_inverse_moment_lt_top
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (q : ℝ) (hq : 0 < q) :
    gmcMassMoment P M (Metric.ball 0 (1 / 8)) (-q) < ⊤ := by
  obtain ⟨Xc, hXc, -⟩ := hM.2
  obtain ⟨K, hK⟩ := regularizedGMC_reference_inverse_moment_uniform P X hX Xc hXc γ hγ hγ2 q hq
  exact (gmcMassMoment_le_of_cutoff_uniform P X hX γ hγ hγ2 M hM Xc hXc
    (Metric.ball 0 (1 / 8)) Metric.isOpen_ball.measurableSet (1 / 8) Metric.ball_subset_closedBall
    (-q) (ENNReal.ofReal K) hK).trans_lt ENNReal.ofReal_lt_top

/-! # Convergence of extended moments

Moments of order `p` of nonnegative extended random variables converge along a sequence converging
in measure, provided a moment of an order `p'` beyond `p` is uniformly bounded. For `p < 0` the
uniform bound also makes the variables and their limit almost surely positive, so that the power
function is continuous at the limit. -/

/-- A finite bound on a negative-order moment makes every negative-order power almost surely
finite, i.e. makes the variable almost surely nonzero. -/
theorem momentConv_ae_rpow_ne_top_of_neg
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ≥0∞) (hf : AEMeasurable f P)
    {r s : ℝ} (hr : r < 0) (hs : s < 0) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hbound : ∫⁻ ω, f ω ^ s ∂P ≤ C) : ∀ᵐ ω ∂P, f ω ^ r ≠ ⊤ := by
  filter_upwards [(ae_lt_top' (hf.pow_const s) (ne_top_of_le_ne_top hC hbound))] with ω hω
  /- For negative orders `r` and `s`, finiteness of `x ^ s` implies finiteness of `x ^ r`: both
just say that `x ≠ 0`. -/
  intro hx
  rcases ENNReal.rpow_eq_top_iff.mp hx with ⟨h0, -⟩ | ⟨-, hpos⟩
  · exact hω.ne (ENNReal.rpow_eq_top_iff.mpr (Or.inl ⟨h0, hs⟩))
  · grind

/-- Fatou for extended powers: a uniform bound on `∫⁻ (f n) ^ r` passes to a limit in measure of the
real parts, for every real order `r`. -/
theorem momentConv_lintegral_rpow_limit_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℕ → Ω → ℝ≥0∞) (g : Ω → ℝ≥0∞)
    (hf : ∀ n, AEMeasurable (f n) P)
    (hfin : ∀ n, ∀ᵐ ω ∂P, f n ω ≠ ⊤) (hgfin : ∀ᵐ ω ∂P, g ω ≠ ⊤)
    (hconv : TendstoInMeasure P (fun n ω => (f n ω).toReal) atTop (fun ω => (g ω).toReal))
    (r : ℝ) (C : ℝ≥0∞) (hbound : ∀ n, ∫⁻ ω, f n ω ^ r ∂P ≤ C) :
    ∫⁻ ω, g ω ^ r ∂P ≤ C := by
  have hae : ∀ n, (fun ω => ENNReal.rpow (ENNReal.ofReal (max (f n ω).toReal 0)) r) =ᵐ[P]
      (f n · ^ r) := by
    intro n
    filter_upwards [hfin n] with ω hω
    simp only [fun x => max_eq_left ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω, ENNReal.rpow_eq_pow]
  have hlim := lintegral_ennreal_rpow_le_of_tendstoInMeasure P (fun n ω => (f n ω).toReal)
    (fun ω => (g ω).toReal) r C hconv (fun n => ((hf n).pow_const r).congr (hae n).symm) (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    (fun n => (lintegral_congr_ae (hae n)).trans_le (hbound n))
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hlim
  filter_upwards [hgfin] with ω hω
  simp [ENNReal.ofReal_toReal hω, ENNReal.rpow_eq_pow]

/-- The real power function is continuous at the real part of any `x` such that `x` and `x ^ r`
are finite. -/
theorem momentConv_continuousAt_rpow {x : ℝ≥0∞} {r : ℝ} (hx : x ≠ ⊤) (hxr : x ^ r ≠ ⊤) :
    ContinuousAt (· ^ r) x.toReal := by
  refine Real.continuousAt_rpow_const _ _ ?_
  rcases le_or_gt 0 r with hr | hr
  · exact Or.inr hr
  · refine Or.inl fun h0 => hxr ?_
    rw [show x = 0 by
      rcases (ENNReal.toReal_eq_zero_iff x).mp h0 with h | h
      · exact h
      · exact absurd h hx,
      ENNReal.zero_rpow_of_neg hr]

/-- Pointwise, `x ≤ 1 + x ^ q` for every exponent `q ≥ 1`. -/
theorem momentConv_le_one_add_rpow (x : ℝ≥0∞) {q : ℝ} (hq : 1 ≤ q) : x ≤ 1 + x ^ q := by
  rcases le_total x 1 with hx | hx
  · exact hx.trans le_self_add
  · refine le_of_eq_of_le (ENNReal.rpow_one x).symm ?_
    exact le_trans (ENNReal.rpow_le_rpow_of_exponent_le hx hq) le_add_self

/-- On a probability space, a finite bound on a moment of order `q ≥ 1` gives integrability. -/
theorem momentConv_integrable_of_rpow_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Ω → ℝ) (hF : AEStronglyMeasurable F P) {q : ℝ} (hq : 1 ≤ q) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hbound : ∫⁻ ω, ‖F ω‖ₑ ^ q ∂P ≤ C) : Integrable F P := by
  refine ⟨hF, ?_⟩
  show ∫⁻ ω, ‖F ω‖ₑ ∂P < ⊤
  refine lt_of_le_of_lt (lintegral_mono fun ω => momentConv_le_one_add_rpow _ hq) ?_
  refine lt_of_eq_of_lt ?_ (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, lt_of_le_of_lt hbound hC.lt_top⟩)
  simp

/-- The extended moment of a variable with almost surely finite power is the lift of the Bochner
integral of the real part of that power, whenever the latter is integrable. -/
theorem momentConv_lintegral_eq_ofReal_integral
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ≥0∞) (r : ℝ)
    (hfr : ∀ᵐ ω ∂P, f ω ^ r ≠ ⊤) (hint : Integrable (fun ω => (f ω ^ r).toReal) P) :
    ∫⁻ ω, f ω ^ r ∂P = ENNReal.ofReal (∫ ω, (f ω ^ r).toReal ∂P) := by
  exact ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ▸ lintegral_congr_ae (hfr.mono fun ω h => (ENNReal.ofReal_toReal h).symm)

/-- Moment convergence once the powers of order `p` are known to be almost surely finite. -/
theorem momentConv_tendsto_of_rpow_ne_top
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : ℕ → Ω → ℝ≥0∞) (g : Ω → ℝ≥0∞)
    (hf : ∀ n, AEMeasurable (f n) P) (hgfin : ∀ᵐ ω ∂P, g ω ≠ ⊤)
    (hconv : TendstoInMeasure P (fun n ω => (f n ω).toReal) atTop (fun ω => (g ω).toReal))
    {p p' : ℝ} (hp : p ≠ 0) (hq : 1 < p' / p) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hbound : ∀ n, ∫⁻ ω, f n ω ^ p' ∂P ≤ C)
    (hfp : ∀ n, ∀ᵐ ω ∂P, f n ω ^ p ≠ ⊤) (hgp : ∀ᵐ ω ∂P, g ω ^ p ≠ ⊤) :
    Tendsto (fun n => ∫⁻ ω, f n ω ^ p ∂P) atTop (𝓝 (∫⁻ ω, g ω ^ p ∂P)) := by
  /- Real parts of extended powers converge in measure when the real parts converge in measure,
provided the limit has an almost surely finite power. -/
  have momentConv_tendstoInMeasure_rpow :
      TendstoInMeasure P (fun n ω => (f n ω ^ p).toReal) atTop (fun ω => (g ω ^ p).toReal) := by
    have hreal : ∀ n, AEStronglyMeasurable (fun ω => (f n ω).toReal) P := fun n =>
      (ENNReal.measurable_toReal.comp_aemeasurable (hf n)).aestronglyMeasurable
    have hpow : ∀ n, AEStronglyMeasurable (fun ω => (f n ω ^ p).toReal) P := fun n =>
      (ENNReal.measurable_toReal.comp_aemeasurable ((hf n).pow_const p)).aestronglyMeasurable
    rw [exists_seq_tendstoInMeasure_atTop_iff hpow]
    intro ns hns
    obtain ⟨ns', hns', hae⟩ := (exists_seq_tendstoInMeasure_atTop_iff hreal).mp hconv ns hns
    refine ⟨ns', hns', ?_⟩
    filter_upwards [hae, hgfin, hgp] with ω hω hω1 hω2
    have h : Tendsto (fun i => (f (ns (ns' i)) ω).toReal ^ p) atTop (𝓝 ((g ω).toReal ^ p)) :=
      (momentConv_continuousAt_rpow hω1 hω2).tendsto.comp hω
    simpa [← ENNReal.toReal_rpow] using h
  have hFm : ∀ n, AEMeasurable (fun ω => (f n ω ^ p).toReal) P := fun n =>
    ENNReal.measurable_toReal.comp_aemeasurable ((hf n).pow_const p)
  have hFq : ∀ n, ∫⁻ ω, ‖(f n ω ^ p).toReal‖ₑ ^ (p' / p) ∂P ≤ C := by
    intro n
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hbound n)
    filter_upwards [hfp n] with ω hω
    rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω,
      ← ENNReal.rpow_mul, mul_div_cancel₀ _ hp]
  obtain ⟨hGint, hlim⟩ := gmc_integral_limit_of_higher_moment P _
    _ (fun n => (hFm n).aestronglyMeasurable)
    (momentConv_tendstoInMeasure_rpow) _ hq C hC.lt_top hFq
  rw [funext fun n => momentConv_lintegral_eq_ofReal_integral P _ p (hfp n) ((fun n =>
    momentConv_integrable_of_rpow_bound P _ (hFm n).aestronglyMeasurable hq.le hC (hFq n)) n), momentConv_lintegral_eq_ofReal_integral P g p hgp hGint]
  exact (ENNReal.continuous_ofReal.tendsto _).comp hlim

/-- Moments of order `p` converge along a sequence converging in measure, provided a moment of an
order `p'` beyond `p` (larger if `p > 0`, smaller if `p < 0`) is uniformly bounded. -/
theorem lintegral_rpow_tendsto_of_uniform_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : ℕ → Ω → ℝ≥0∞) (g : Ω → ℝ≥0∞)
    (hf : ∀ n, AEMeasurable (f n) P) (hg : AEMeasurable g P)
    (hfin : ∀ n, ∀ᵐ ω ∂P, f n ω ≠ ⊤) (hgfin : ∀ᵐ ω ∂P, g ω ≠ ⊤)
    (hconv : TendstoInMeasure P (fun n ω => (f n ω).toReal) atTop (fun ω => (g ω).toReal))
    (p p' : ℝ) (hp : (0 < p ∧ p < p') ∨ (p' < p ∧ p < 0)) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hbound : ∀ n, ∫⁻ ω, f n ω ^ p' ∂P ≤ C) :
    Tendsto (fun n => ∫⁻ ω, f n ω ^ p ∂P) atTop (𝓝 (∫⁻ ω, g ω ^ p ∂P)) := by
  rcases hp with ⟨hp0, hpp'⟩ | ⟨hp'p, hp0⟩
  · refine momentConv_tendsto_of_rpow_ne_top P f g hf hgfin hconv hp0.ne'
      ((one_lt_div hp0).mpr hpp') hC hbound (fun n => ?_) ?_
    · filter_upwards [hfin n] with ω hω
      finiteness
    · filter_upwards [hgfin] with ω hω
      finiteness
  · have hp'0 := hp'p.trans hp0
    exact momentConv_tendsto_of_rpow_ne_top P f g hf hgfin hconv hp0.ne
      ((one_lt_div_of_neg hp0).mpr hp'p) hC hbound
      (fun n => momentConv_ae_rpow_ne_top_of_neg P (f n) (hf n) hp0 hp'0 hC (hbound n))
      (momentConv_ae_rpow_ne_top_of_neg P g hg hp0 hp'0 hC (momentConv_lintegral_rpow_limit_le P f g hf hfin hgfin hconv p' C hbound))

/-! # Transfer of cutoff moments between locations

On a bounded chart the circle covariance at two translated pairs of points differs by at most
twice the chart remainder, since both are `log (1 / max ‖x - y‖ e^{-r})` up to that remainder.
The continuum constant trick (convex and concave) therefore compares every real moment of a
weighted cutoff mass on `B(z, ρ)` with the same moment on `B(z₀, ρ)`, at the same cutoff, up to
the explicit factor `exp (γ² C |p² - p| / 2) (1 + R)^{4|p|}`; the last factor accounts for the
reference density `‖x‖₊^{-4}`. -/

/-- The circle field translated by `z` is a jointly measurable centered Gaussian field. -/
theorem circleAverage_translate_isCenteredGaussianField
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (r : ℝ) (z : ℂ) :
    IsCenteredGaussianField P (fun ω y => Xc ω (y + z) r) :=
  ⟨(hXc.1 r).comp (measurable_fst.prodMk (measurable_snd.add_const z)),
    fun _ y => circleAverage_finite_family_jointly_gaussian P X hX Xc hXc
      (fun i => (y i + z, r))⟩

/-- The translated weight: the bounded weight times the reference density at the translated
point. -/
def translatedWeight (w : ℂ → ℝ≥0) (z : ℂ) (y : ℂ) : ℝ≥0 :=
  w y * (normPlus (y + z) ^ (-4 : ℝ)).toNNReal

theorem measurable_normPlus : Measurable normPlus :=
  measurable_const.max measurable_norm

theorem one_le_normPlus (x : ℂ) : 1 ≤ normPlus x := le_max_left _ _

theorem normPlus_rpow_neg_four_le_one (x : ℂ) : normPlus x ^ (-4 : ℝ) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (one_le_normPlus x) (by norm_num)

theorem translatedWeight_le (w : ℂ → ℝ≥0) (c : ℝ≥0) (hc : ∀ y, w y ≤ c) (z y : ℂ) :
    translatedWeight w z y ≤ c := by
  unfold translatedWeight
  refine le_of_le_of_eq ?_ (mul_one c)
  gcongr
  · exact hc y
  · exact Real.toNNReal_le_one.mpr (normPlus_rpow_neg_four_le_one _)

/-- A translated weighted cutoff mass is the continuum Wick mass of the translated circle field. -/
theorem translated_cutoff_mass_eq_fieldChaosMass
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ)
    (z : ℂ) (ρ : ℝ) (w : ℂ → ℝ≥0) (hw : Measurable w) (ω : Ω) :
    (∫⁻ x in Metric.ball z ρ, (w (x - z) : ℝ≥0∞) ∂regularizedGMC P Xc γ r ω) =
      fieldChaosMass P (fun ω y => Xc ω (y + z) r) (volume.restrict (Metric.ball 0 ρ))
        (translatedWeight w z) γ ω := by
  let _ := hX.1
  set E : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal
    (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P) * normPlus x ^ (-4 : ℝ))
    with hE
  have hEm : Measurable E := by
    exact hE ▸ ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp
      ((((hXc.1 r).comp (measurable_const.prodMk measurable_id)).const_mul γ).sub ((((hXc.1 r).comp measurable_swap).pow_const 2).stronglyMeasurable.integral_prod_right.measurable.const_mul _))).mul (measurable_normPlus.pow_const _))
  have hball : MeasurableSet (Metric.ball z ρ) := Metric.isOpen_ball.measurableSet
  have hball0 : MeasurableSet (Metric.ball (0 : ℂ) ρ) := Metric.isOpen_ball.measurableSet
  have hwz : Measurable (fun x => (w (x - z) : ℝ≥0∞)) :=
    (hw.comp (measurable_id.sub_const z)).coe_nnreal_ennreal
  -- unfold the cutoff measure as a density against Lebesgue measure
  conv_lhs => rw [regularizedGMC, restrict_withDensity hball, lintegral_withDensity_eq_lintegral_mul _ hEm hwz,
    ← lintegral_indicator hball]; rw [show (E * fun x => (w (x - z) : ℝ≥0∞)) = fun x => w (x - z) * E x by
    funext x
    exact mul_comm (E x) _]
  rw [← lintegral_add_right_eq_self _ z, fieldChaosMass, ← lintegral_indicator hball0]
  apply lintegral_congr
  intro y
  have hmem : y + z ∈ Metric.ball z ρ ↔ y ∈ Metric.ball 0 ρ := by
    simp
  by_cases hy : y ∈ Metric.ball 0 ρ
  · simp only [Set.indicator_of_mem (hmem.mpr hy), Set.indicator_of_mem hy, hE,
      add_sub_cancel_right, translatedWeight, ENNReal.coe_mul]
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
      show ((normPlus (y + z) ^ (-4 : ℝ)).toNNReal : ℝ≥0∞) =
        ENNReal.ofReal (normPlus (y + z) ^ (-4 : ℝ)) from rfl]
    ring
  · rw [Set.indicator_of_notMem (fun h => hy (hmem.mp h)), Set.indicator_of_notMem hy]

/-- Multiplying by a positive finite constant commutes with every real power. -/
theorem ennreal_mul_rpow_of_ne_zero_ne_top (a y : ℝ≥0∞) (ha0 : a ≠ 0) (hat : a ≠ ⊤) (z : ℝ) :
    (a * y) ^ z = a ^ z * y ^ z := by
  simp [ENNReal.mul_rpow_eq_ite, ha0, hat]

/-- Real powers with nonpositive exponent are antitone on `ℝ≥0∞`. -/
theorem ennreal_rpow_antitone_of_nonpos {u v : ℝ≥0∞} (huv : u ≤ v) {z : ℝ} (hz : z ≤ 0) :
    v ^ z ≤ u ^ z := by
  rw [show v ^ z = (v ^ (-z))⁻¹ by rw [← ENNReal.rpow_neg, neg_neg],
    show u ^ z = (u ^ (-z))⁻¹ by rw [← ENNReal.rpow_neg, neg_neg]]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow huv (by linarith))

/-- Two-sided comparison up to a factor `a ≥ 1` transfers to every real power, with factor
`a ^ |p|`. -/
theorem ennreal_rpow_le_of_two_sided (a x y : ℝ≥0∞) (ha : 1 ≤ a) (hat : a ≠ ⊤)
    (h1 : x ≤ a * y) (h2 : y ≤ a * x) (p : ℝ) : x ^ p ≤ a ^ |p| * y ^ p := by
  have ha0 := (lt_of_lt_of_le zero_lt_one ha).ne'
  rcases le_or_gt 0 p with hp | hp
  · rw [abs_of_nonneg hp, ← ennreal_mul_rpow_of_ne_zero_ne_top a y ha0 hat p]
    gcongr
  · rw [abs_of_neg hp]
    have hax := ennreal_rpow_antitone_of_nonpos h2 hp.le
    rw [ennreal_mul_rpow_of_ne_zero_ne_top a x ha0 hat p] at hax
    refine le_of_eq_of_le (b := a ^ (-p) * (a ^ p * x ^ p)) ?_ ?_
    · rw [← mul_assoc, ← ENNReal.rpow_add _ _ ha0 hat, neg_add_cancel, ENNReal.rpow_zero,
        one_mul]
    gcongr

/-- The circle covariance at two pairs of points with the same difference differs by at most
twice the chart remainder. -/
theorem translated_covariance_abs_sub_le
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (R r : ℝ) (hR : 0 ≤ R) (hr : 0 ≤ r)
    (z z₀ y y' : ℂ) (hy : ‖y + z‖ ≤ R) (hy' : ‖y' + z‖ ≤ R) (hy₀ : ‖y + z₀‖ ≤ R)
    (hy₀' : ‖y' + z₀‖ ≤ R) :
    |(∫ ω, Xc ω (y + z) r * Xc ω (y' + z) r ∂P) -
        (∫ ω, Xc ω (y + z₀) r * Xc ω (y' + z₀) r ∂P)| ≤
      2 * (Real.log 3 + 2 * Real.log (1 + R)) := by
  have h1 := circleField_covariance_le_log P X hX Xc hXc R r hR hr _ _ hy hy'
  have h2 := circleField_covariance_ge_log P X hX Xc hXc R r hR hr _ _ hy hy'
  have h3 := circleField_covariance_le_log P X hX Xc hXc R r hR hr _ _ hy₀ hy₀'
  have h4 := circleField_covariance_ge_log P X hX Xc hXc R r hR hr _ _ hy₀ hy₀'
  have hd : (y + z) - (y' + z) = (y + z₀) - (y' + z₀) := by ring
  grind

/-- A pointwise weight comparison passes to continuum Wick masses. -/
theorem fieldChaosMass_le_const_mul_of_weight {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] (P : Measure Ω) (Φ : Ω → S → ℝ) (ν : Measure S) (h₁ h₂ : S → ℝ≥0)
    (γ : ℝ) (a : ℝ≥0∞) (ha : a ≠ ⊤) (h : ∀ᵐ x ∂ν, h₁ x ≤ a * h₂ x) (ω : Ω) :
    fieldChaosMass P Φ ν h₁ γ ω ≤ a * fieldChaosMass P Φ ν h₂ γ ω := by
  unfold fieldChaosMass
  rw [← lintegral_const_mul' _ _ ha]
  apply lintegral_mono_ae
  filter_upwards [h] with x hx
  rw [← mul_assoc]
  gcongr

theorem normPlus_le_one_add (x : ℂ) {R : ℝ} (hR : 0 ≤ R) (hx : ‖x‖ ≤ R) : normPlus x ≤ 1 + R :=
  max_le (by linarith) (by linarith)

/-- On a bounded chart the translated weights at two centers are comparable. -/
theorem translatedWeight_le_mul (w : ℂ → ℝ≥0) (z z₀ y : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hy : ‖y + z₀‖ ≤ R) :
    translatedWeight w z y ≤ ENNReal.ofReal ((1 + R) ^ 4) * translatedWeight w z₀ y := by
  unfold translatedWeight
  have hn : 1 ≤ normPlus (y + z₀) := one_le_normPlus _
  have hnR := normPlus_le_one_add _ hR hy
  have hpos := lt_of_lt_of_le zero_lt_one hn
  have hlow : 1 ≤ (1 + R) ^ 4 * normPlus (y + z₀) ^ (-4 : ℝ) := by
    rw [Real.rpow_neg hpos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_left₀ hpos.le hnR 4
  have hz : normPlus (y + z) ^ (-4 : ℝ) ≤ 1 := normPlus_rpow_neg_four_le_one _
  rw [ENNReal.coe_mul, ENNReal.coe_mul, ← mul_assoc, mul_comm (ENNReal.ofReal _) _,
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ zero_le
  rw [show (normPlus (y + z) ^ (-4 : ℝ)).toNNReal =
      ENNReal.ofReal (normPlus (y + z) ^ (-4 : ℝ)) from rfl,
    show (normPlus (y + z₀) ^ (-4 : ℝ)).toNNReal =
      ENNReal.ofReal (normPlus (y + z₀) ^ (-4 : ℝ)) from rfl,
    ← ENNReal.ofReal_mul (by positivity)]
  bound

/-- Location transfer of every real moment of a weighted cutoff mass at a fixed cutoff. -/
theorem cutoff_translate_moment_le
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ) (hr : 0 ≤ r)
    (z z₀ : ℂ) (ρ R : ℝ) (hR : 0 ≤ R) (hzR : ‖z‖ + ρ ≤ R) (hz₀R : ‖z₀‖ + ρ ≤ R)
    (w : ℂ → ℝ≥0) (hw : Measurable w) (c : ℝ≥0) (hwc : ∀ y, w y ≤ c) (p : ℝ) :
    ∫⁻ ω, (∫⁻ x in Metric.ball z ρ, (w (x - z) : ℝ≥0∞) ∂regularizedGMC P Xc γ r ω) ^ p ∂P ≤
      ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + R))) / 2 *
          |p ^ 2 - p|)) * ENNReal.ofReal ((1 + R) ^ 4) ^ |p| *
        ∫⁻ ω, (∫⁻ x in Metric.ball z₀ ρ, (w (x - z₀) : ℝ≥0∞)
          ∂regularizedGMC P Xc γ r ω) ^ p ∂P := by
  let _ := hX.1
  set C : ℝ := 2 * (Real.log 3 + 2 * Real.log (1 + R)) with hCdef
  have hC : 0 ≤ C := by
    have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hR1 : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
    positivity
  set ν : Measure ℂ := volume.restrict (Metric.ball 0 ρ) with hνdef
  have hνfin : IsFiniteMeasure ν := by
    exact isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  set Φ : Ω → ℂ → ℝ := fun ω y => Xc ω (y + z) r with hΦdef
  set Ψ : Ω → ℂ → ℝ := fun ω y => Xc ω (y + z₀) r with hΨdef
  have hΦ : IsCenteredGaussianField P Φ :=
    circleAverage_translate_isCenteredGaussianField P X hX Xc hXc r z
  have hΨ : IsCenteredGaussianField P Ψ :=
    circleAverage_translate_isCenteredGaussianField P X hX Xc hXc r z₀
  have hmz₀ : ∀ ω, (∫⁻ x in Metric.ball z₀ ρ, (w (x - z₀) : ℝ≥0∞) ∂regularizedGMC P Xc γ r ω) =
      fieldChaosMass P Ψ ν (translatedWeight w z₀) γ ω :=
    fun ω => translated_cutoff_mass_eq_fieldChaosMass P X hX Xc hXc γ r z₀ ρ w hw ω
  simp only [translated_cutoff_mass_eq_fieldChaosMass P X hX Xc hXc γ r z ρ w hw, hmz₀]
  have hh : Measurable (translatedWeight w z) := by
    unfold translatedWeight
    have h : Measurable (fun y => normPlus (y + z) ^ (-4 : ℝ)) :=
      (measurable_normPlus.comp (measurable_id.add_const z)).pow_const _
    fun_prop
  have hhb : ∃ c' : ℝ≥0, ∀ y, translatedWeight w z y ≤ c' :=
    ⟨c, (translatedWeight_le w c hwc z)⟩
  -- points of the reference ball stay in the chart after either translation
  have hin : ∀ y : ℂ, ‖y‖ < ρ → ‖y + z‖ ≤ R ∧ ‖y + z₀‖ ≤ R := by
    intro y hy
    exact ⟨(norm_add_le _ _).trans (by linarith), (norm_add_le _ _).trans (by linarith)⟩
  have hball : ∀ᵐ y ∂ν, ‖y‖ < ρ := by
    rw [hνdef]
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
    simpa using hy
  have hcov : ∀ᵐ q ∂ν.prod ν,
      |(∫ ω, Φ ω q.1 * Φ ω q.2 ∂P) - (∫ ω, Ψ ω q.1 * Ψ ω q.2 ∂P)| ≤ C := by
    conv_rhs => rhs; rw [hνdef, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet.prod
      Metric.isOpen_ball.measurableSet)] with q hq
    have h1 := hin _ (by simpa using hq.1)
    have h2 := hin _ (by simpa using hq.2)
    exact translated_covariance_abs_sub_le P X hX Xc hXc R r hR hr z z₀ _ _ h1.1 h2.1 h1.2 h2.2
  have hdiag : ∀ᵐ y ∂ν, |(∫ ω, Φ ω y ^ 2 ∂P) - (∫ ω, Ψ ω y ^ 2 ∂P)| ≤ C := by
    filter_upwards [hball] with y hy
    have h1 := hin y hy
    have := translated_covariance_abs_sub_le P X hX Xc hXc R r hR hr z z₀ y y h1.1 h1.1 h1.2 h1.2
    simpa [pow_two] using this
  -- Kahane constant trick with the common weight `translatedWeight w z`
  have hstep1 : (∫⁻ ω, fieldChaosMass P Φ ν (translatedWeight w z) γ ω ^ p ∂P) ≤
      ENNReal.ofReal (Real.exp (γ ^ 2 * C / 2 * |p ^ 2 - p|)) *
        ∫⁻ ω, fieldChaosMass P Ψ ν (translatedWeight w z) γ ω ^ p ∂P := by
    by_cases hp : p ≤ 0 ∨ 1 ≤ p
    · have hk := (kahane_field_constant_trick P P Φ Ψ hΦ hΨ ν (translatedWeight w z) hh hhb γ C
        p hC hp hcov hdiag).2
      have habs : |p ^ 2 - p| = p ^ 2 - p := by
        apply abs_of_nonneg
        rcases hp with hp | hp <;> nlinarith
      rw [habs]
      exact hk
    · push Not at hp
      have hk := (kahane_field_constant_trick_concave P P Φ Ψ hΦ hΨ ν (translatedWeight w z) hh
        hhb γ C p hC ⟨hp.1, hp.2⟩ hcov hdiag).2
      have habs : |p ^ 2 - p| = p - p ^ 2 := by
        rw [abs_of_neg (by nlinarith)]
        ring
      exact habs ▸ hk
  -- the weight change from `z` to `z₀`
  have hcmp1 : ∀ ω, fieldChaosMass P Ψ ν (translatedWeight w z) γ ω ≤
      ENNReal.ofReal ((1 + R) ^ 4) * fieldChaosMass P Ψ ν (translatedWeight w z₀) γ ω := by
    intro ω
    refine fieldChaosMass_le_const_mul_of_weight P Ψ ν _ _ γ _ ENNReal.ofReal_ne_top ?_ ω
    filter_upwards [hball] with y hy
    exact translatedWeight_le_mul w z z₀ y hR (hin y hy).2
  have hcmp2 : ∀ ω, fieldChaosMass P Ψ ν (translatedWeight w z₀) γ ω ≤
      ENNReal.ofReal ((1 + R) ^ 4) * fieldChaosMass P Ψ ν (translatedWeight w z) γ ω := by
    intro ω
    refine fieldChaosMass_le_const_mul_of_weight P Ψ ν _ _ γ _ ENNReal.ofReal_ne_top ?_ ω
    filter_upwards [hball] with y hy
    exact translatedWeight_le_mul w z₀ z y hR (hin y hy).1
  have hone : 1 ≤ ENNReal.ofReal ((1 + R) ^ 4) := by
    simpa using ENNReal.ofReal_le_ofReal (one_le_pow₀ (by linarith))
  have hstep2 : (∫⁻ ω, fieldChaosMass P Ψ ν (translatedWeight w z) γ ω ^ p ∂P) ≤
      ENNReal.ofReal ((1 + R) ^ 4) ^ |p| *
        ∫⁻ ω, fieldChaosMass P Ψ ν (translatedWeight w z₀) γ ω ^ p ∂P := by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (abs_nonneg p)
      ENNReal.ofReal_ne_top)]
    apply lintegral_mono
    intro ω
    exact ennreal_rpow_le_of_two_sided _ _ _ hone ENNReal.ofReal_ne_top (hcmp1 ω) (hcmp2 ω) p
  calc _ ≤ _ := hstep1
    _ ≤ ENNReal.ofReal (Real.exp (γ ^ 2 * C / 2 * |p ^ 2 - p|)) *
        (ENNReal.ofReal ((1 + R) ^ 4) ^ |p| *
          ∫⁻ ω, fieldChaosMass P Ψ ν (translatedWeight w z₀) γ ω ^ p ∂P) := by gcongr
    _ = _ := by ac_rfl

/-! # Inverse moments uniform in the coupling constant

Where the circle covariance is nonnegative, the field `γ X_r` has entrywise smaller covariance
than `g X_r` for `γ ≤ g`; writing the `γ`-chaos as the `g`-chaos of `(γ/g) X_r`, the convex Kahane
comparison bounds every inverse moment at `γ` by the one at `g`. With the coarse-cutoff Jensen
bound, exact scaling and the location transfer, this gives inverse moments of cutoff masses of
nonempty open sets, uniformly in the cutoff and in `γ` on compact subsets of `(0,2)`. -/

/-- A constant multiple of the circle field is a jointly measurable centered Gaussian field. -/
theorem circleAverage_smul_isCenteredGaussianField
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (r c : ℝ) :
    IsCenteredGaussianField P (fun ω x => c * Xc ω x r) :=
  ⟨(hXc.1 r).const_mul c, fun _ x => isCenteredJointlyGaussian_coord_mul P _
    (circleAverage_finite_family_jointly_gaussian P X hX Xc hXc (fun i => (x i, r)))
    (fun _ => c)⟩

/-- The `γ`-chaos is the `g`-chaos of the circle field scaled by `γ / g`. -/
theorem regularizedGMC_apply_eq_fieldChaosMass_scaled
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ g r : ℝ) (hg : g ≠ 0)
    (A : Set ℂ) (hA : MeasurableSet A) (ω : Ω) :
    regularizedGMC P Xc γ r ω A =
      fieldChaosMass P (fun ω x => γ / g * Xc ω x r) (gmcReferenceMeasure.restrict A)
        (fun _ => 1) g ω := by
  rw [regularizedGMC_apply_eq_fieldChaosMass P X hX Xc hXc γ r A hA ω]
  apply lintegral_congr
  intro x
  congr 3
  conv_rhs => rhs; rhs; rhs; equals ((γ / g) ^ 2 * Xc · x r ^ 2) =>
    funext ω'
    ring
  rw [integral_const_mul]
  field_simp

/-- Inverse moments are monotone in `γ` on a set where the circle covariance is nonnegative. -/
theorem regularizedGMC_inverse_moment_le_of_gamma_le
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ g r : ℝ) (hγ : 0 < γ)
    (hγg : γ ≤ g) (A : Set ℂ) (hA : MeasurableSet A) (hAtop : gmcReferenceMeasure A ≠ ⊤)
    (hnn : ∀ x ∈ A, ∀ y ∈ A, 0 ≤ ∫ ω, Xc ω x r * Xc ω y r ∂P) (q : ℝ) (hq : 0 ≤ q) :
    ∫⁻ ω, (regularizedGMC P Xc γ r ω A) ^ (-q) ∂P ≤
      ∫⁻ ω, (regularizedGMC P Xc g r ω A) ^ (-q) ∂P := by
  have hg : 0 < g := lt_of_lt_of_le hγ hγg
  set c : ℝ := γ / g with hc
  have hc0 : 0 ≤ c := div_nonneg hγ.le hg.le
  have hc1 : c ≤ 1 := (div_le_one hg).mpr hγg
  have hc2 : c ^ 2 ≤ 1 := pow_le_one₀ hc0 hc1
  set ν : Measure ℂ := gmcReferenceMeasure.restrict A with hν
  have hνfin : IsFiniteMeasure ν := by
    exact isFiniteMeasure_restrict.mpr hAtop
  have hΦ := circleAverage_smul_isCenteredGaussianField P X hX Xc hXc r c
  have hΨ := circleAverage_isCenteredGaussianField P X hX Xc hXc r
  have hmemA : ∀ᵐ x ∂ν, x ∈ A := by
    exact ae_restrict_mem hA
  have hcov : ∀ᵐ q ∂ν.prod ν,
      ∫ ω, c * Xc ω q.1 r * (c * Xc ω q.2 r) ∂P ≤ ∫ ω, Xc ω q.1 r * Xc ω q.2 r ∂P := by
    rw [show ν.prod ν = (gmcReferenceMeasure.prod gmcReferenceMeasure).restrict (A ×ˢ A) by
      have : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
      rw [hν, Measure.prod_restrict]]
    filter_upwards [ae_restrict_mem (hA.prod hA)] with q hq
    conv_lhs => rhs; equals fun ω => c ^ 2 * (Xc ω q.1 r * Xc ω q.2 r) =>
      funext ω
      ring
    rw [integral_const_mul]
    have h0 := hnn _ hq.1 _ hq.2
    exact mul_le_of_le_one_left h0 hc2
  have hdiag : ∀ᵐ x ∂ν, ∫ ω, (c * Xc ω x r) ^ 2 ∂P ≤ ∫ ω, Xc ω x r ^ 2 ∂P := by
    filter_upwards [] with x
    conv_lhs => rhs; ext ω; ring
    rw [integral_const_mul]
    have h0 : 0 ≤ ∫ ω, Xc ω x r ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
    exact mul_le_of_le_one_left h0 hc2
  have hk := kahane_field_power_convex P P (fun ω x => c * Xc ω x r) (fun ω x => Xc ω x r)
    hΦ hΨ ν (fun _ => 1) measurable_const ⟨1, fun _ => le_rfl⟩ g (-q) (Or.inl (by linarith))
    hcov hdiag
  have hleft : ∀ ω, regularizedGMC P Xc γ r ω A =
      fieldChaosMass P (fun ω x => c * Xc ω x r) ν (fun _ => 1) g ω :=
    fun ω => regularizedGMC_apply_eq_fieldChaosMass_scaled P X hX Xc hXc γ g r hg.ne' A hA ω
  have hright : ∀ ω, regularizedGMC P Xc g r ω A =
      fieldChaosMass P (fun ω x => Xc ω x r) ν (fun _ => 1) g ω :=
    fun ω => regularizedGMC_apply_eq_fieldChaosMass P X hX Xc hXc g r A hA ω
  grind

/-- The circle covariance is nonnegative on the reference disk at cutoffs `r ≥ 1`. -/
theorem circleField_covariance_nonneg_reference
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (r : ℝ) (hr : 1 ≤ r)
    (x : ℂ) (hx : x ∈ Metric.ball 0 (1 / 8)) (y : ℂ) (hy : y ∈ Metric.ball 0 (1 / 8)) :
    0 ≤ ∫ ω, Xc ω x r * Xc ω y r ∂P := by
  apply circleField_covariance_nonneg P X hX Xc hXc x y r
  rw [Metric.mem_ball, dist_zero_right] at hx hy
  have hxy := norm_sub_le x y
  have he : Real.exp (-r) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have he1 : Real.exp (-1) ≤ 3 / 8 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.exp_one_gt_d9
    linarith
  linarith

/-- Coarse cutoffs: Jensen's bound on inverse moments, uniformly in `γ ≤ 2`. -/
theorem regularizedGMC_inverse_moment_le_coarse_uniform
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (ρ T : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hT : 0 ≤ T) (q : ℝ) (hq : 0 < q) (r : ℝ) (hr : 0 ≤ r)
    (hrT : r ≤ T) :
    ∫⁻ ω, (regularizedGMC P Xc γ r ω (Metric.ball 0 ρ)) ^ (-q) ∂P ≤
      gmcReferenceMeasure (Metric.ball (0 : ℂ) ρ) ^ (-q) *
        ENNReal.ofReal (Real.exp (4 * (q ^ 2 + q) / 2 * (T + gmcCircleChartRemainder ρ))) := by
  have hA0 :=
    (gmc_reference_ball_intensity_pos hρ hρ1).ne'
  have h := regularizedGMC_inverse_moment_le_variance P X hX Xc hXc γ r q
    (T + gmcCircleChartRemainder ρ) hq (Metric.ball 0 ρ) Metric.isOpen_ball.measurableSet hA0
    (ne_top_of_le_ne_top gmcReferenceMeasure_univ_ne_top (measure_mono (Set.subset_univ _))) (by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      exact gmcCircle_variance_le_coarse_chart P X hX Xc hXc ρ r T hρ.le hr hrT x hx.le)
  have hVnn :=
    add_nonneg hT (gmcCircleChartRemainder_nonneg hρ.le)
  have hγsq : γ ^ 2 ≤ 4 := (pow_le_pow_left₀ hγ.le hγ2.le 2).trans (by norm_num)
  refine h.trans ?_
  gcongr

/-- Inverse moments of every small centered disk, uniformly in the cutoff and in `γ`. -/
theorem regularizedGMC_ball_inverse_moment_uniform_gamma
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (Γ : Set ℝ) (hΓ : IsCompact Γ) (hΓ2 : Γ ⊆ Set.Ioo 0 2) (q : ℝ) (hq : 0 < q)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ8 : ρ ≤ 1 / 8) :
    ∃ K : ℝ, ∀ γ ∈ Γ, ∀ t : ℝ, 0 ≤ t →
      ∫⁻ ω, (regularizedGMC P Xc γ t ω (Metric.ball 0 ρ)) ^ (-q) ∂P ≤ ENNReal.ofReal K := by
  /- Inverse moments of the reference disk mass, uniformly in the cutoff and in `γ` on a compact
subset of `(0,2)`. -/
  have regularizedGMC_reference_inverse_moment_uniform_gamma :
      ∃ K : ℝ, ∀ γ ∈ Γ, ∀ r : ℝ, 0 ≤ r →
        ∫⁻ ω, (regularizedGMC P Xc γ r ω (Metric.ball 0 (1 / 8))) ^ (-q) ∂P ≤
          ENNReal.ofReal K := by
    rcases Γ.eq_empty_or_nonempty with hempty | hne
    · exact ⟨0, fun γ hγ => by simp [hempty] at hγ⟩
    set g : ℝ := sSup Γ with hgdef
    have hg := hΓ2 (hΓ.sSup_mem hne)
    obtain ⟨K₁, hK₁⟩ := regularizedGMC_reference_inverse_moment_uniform P X hX Xc hXc g hg.1 hg.2
      q hq
    set B : ℝ≥0∞ := gmcReferenceMeasure (Metric.ball 0 (1 / 8)) ^ (-q) *
      ENNReal.ofReal (Real.exp (4 * (q ^ 2 + q) / 2 * (1 + gmcCircleChartRemainder (1 / 8))))
      with hB
    refine ⟨max K₁ B.toReal, fun γ hγ r hr => ?_⟩
    have hγ' := hΓ2 hγ
    by_cases hr1 : 1 ≤ r
    · exact (regularizedGMC_inverse_moment_le_of_gamma_le P X hX Xc hXc γ g r hγ'.1 (le_csSup hΓ.bddAbove hγ)
        (Metric.ball 0 (1 / 8)) Metric.isOpen_ball.measurableSet
        (ne_top_of_le_ne_top gmcReferenceMeasure_univ_ne_top (measure_mono (Set.subset_univ _)))
        (fun x hx y hy => circleField_covariance_nonneg_reference P X hX Xc hXc r hr1 x hx y hy)
        q hq.le).trans ((hK₁ r hr).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    · refine (regularizedGMC_inverse_moment_le_coarse_uniform P X hX Xc hXc γ hγ'.1 hγ'.2
        (1 / 8) 1 (by norm_num) (by norm_num) zero_le_one q hq r hr (le_of_lt (lt_of_not_ge hr1))).trans ?_
      exact le_of_eq_of_le (ENNReal.ofReal_toReal (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero (gmc_reference_ball_intensity_pos (by norm_num) (by norm_num)).ne' (ne_top_of_le_ne_top gmcReferenceMeasure_univ_ne_top (measure_mono (Set.subset_univ _)))) ENNReal.ofReal_ne_top)).symm (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  obtain ⟨K₀, hK₀⟩ := regularizedGMC_reference_inverse_moment_uniform_gamma
  set t₁ : ℝ := max 1 (Real.log (1 / (7 * ρ))) with ht₁
  set B : ℝ≥0∞ := gmcReferenceMeasure (Metric.ball 0 ρ) ^ (-q) *
    ENNReal.ofReal (Real.exp (4 * (q ^ 2 + q) / 2 * (t₁ + gmcCircleChartRemainder ρ))) with hB
  have hBtop : B ≠ ⊤ := by
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero (gmc_reference_ball_intensity_pos hρ (by linarith)).ne' (ne_top_of_le_ne_top gmcReferenceMeasure_univ_ne_top (measure_mono (Set.subset_univ _)))) ENNReal.ofReal_ne_top
  set F : ℝ := (8 * ρ) ^ (-(4 * q + 2 * q ^ 2)) with hF
  refine ⟨max (F * max K₀ 0) B.toReal, fun γ hγ t ht => ?_⟩
  have hγ' := hΓ2 hγ
  by_cases htbig : t₁ ≤ t
  · have ht1 := (le_max_left _ _).trans htbig
    have htlog := (le_max_right _ _).trans htbig
    have hexp7 : Real.exp (-t) ≤ 7 * ρ := by
      have h := Real.exp_le_exp.mpr (neg_le_neg htlog)
      rwa [Real.exp_neg (Real.log _), Real.exp_log (by positivity), one_div, inv_inv] at h
    have hscale := regularizedGMC_local_ball_moment_scale P X hX γ Xc hXc 0 (s := ρ) (R := 1 / 8)
      (t := t) hρ hρ8 (by norm_num) (by norm_num) (by simp; linarith)
      (by
        have : Real.exp (-t) * (1 / 8 / ρ) ≤ 7 / 8 := by
          refine le_of_le_of_eq (mul_le_mul_of_nonneg_right hexp7 (by positivity)) ?_
          field_simp
        linarith)
      (by simp; linarith) (-q)
    have hsrc : 0 ≤ t + Real.log (ρ / (1 / 8)) := by
      conv_rhs => rhs; equals Real.log (8 * ρ) => congr 1; field_simp
      have hlog : Real.log (1 / (7 * ρ)) + Real.log (8 * ρ) = Real.log (8 / 7) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1
        field_simp
      have h87 : 0 ≤ Real.log (8 / 7) := Real.log_nonneg (by norm_num)
      linarith
    change gmcMassMoment P _ _ _ ≤ _
    rw [hscale]
    have hfac : ENNReal.ofReal ((ρ / (1 / 8)) ^ (2 * -q + γ ^ 2 * -q / 2 - γ ^ 2 * (-q) ^ 2 / 2)) ≤
        ENNReal.ofReal F := by
      apply ENNReal.ofReal_le_ofReal
      rw [hF]
      conv_lhs => arg 1; equals 8 * ρ => field_simp
      apply Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith)
      have hγsq : γ ^ 2 ≤ 4 := (pow_le_pow_left₀ hγ'.1.le hγ'.2.le 2).trans (by norm_num)
      linarith only [mul_le_mul_of_nonneg_right hγsq hq.le,
        mul_le_mul_of_nonneg_right hγsq (sq_nonneg q)]
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    rw [ENNReal.ofReal_mul (by positivity)]
    gcongr
    exact (hK₀ γ hγ _ hsrc).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · refine (regularizedGMC_inverse_moment_le_coarse_uniform P X hX Xc hXc γ hγ'.1 hγ'.2
      ρ t₁ hρ (by linarith) (le_trans zero_le_one (le_max_left _ _)) q hq t ht
      (le_of_lt (lt_of_not_ge htbig))).trans ?_
    exact le_of_eq_of_le (ENNReal.ofReal_toReal hBtop).symm (ENNReal.ofReal_le_ofReal (le_max_right _ _))

/-- Every inverse moment of the circle-average cutoff mass of a nonempty open set is bounded
uniformly in the cutoff and in `γ` on compact subsets of `(0,2)`. -/
theorem equatorGFF_regularizedGMC_inverse_moment_uniform
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (Γ : Set ℝ) (hΓ : IsCompact Γ) (hΓ2 : Γ ⊆ Set.Ioo 0 2)
    (O : Set ℂ) (hO : IsOpen O) (hOne : O.Nonempty) (q : ℝ) (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ ∈ Γ, ∀ r : ℝ, 0 ≤ r →
      (∫⁻ ω, ENNReal.rpow (regularizedGMC P Xc γ r ω O) (-q) ∂P) ≤ ENNReal.ofReal C := by
  obtain ⟨z, hz⟩ := hOne
  obtain ⟨ρ₀, hρ₀, hballO⟩ := Metric.isOpen_iff.mp hO z hz
  set ρ : ℝ := min ρ₀ (1 / 8) with hρdef
  have hρ : 0 < ρ := lt_min hρ₀ (by norm_num)
  have hρ8 : ρ ≤ 1 / 8 := min_le_right _ _
  have hsub : Metric.ball z ρ ⊆ O := (Metric.ball_subset_ball (min_le_left _ _)).trans hballO
  obtain ⟨K, hK⟩ := regularizedGMC_ball_inverse_moment_uniform_gamma P X hX Xc hXc Γ hΓ hΓ2 q hq
    ρ hρ hρ8
  set R : ℝ := ‖z‖ + ρ with hRdef
  have hR : 0 ≤ R := by positivity
  set E : ℝ := Real.exp (4 * (2 * (Real.log 3 + 2 * Real.log (1 + R))) / 2 * (q ^ 2 + q)) *
    ((1 + R) ^ 4) ^ q with hEdef
  have hE : 0 < E := by
    exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨E * max K 1, mul_pos hE (lt_of_lt_of_le zero_lt_one (le_max_right _ _)),
    fun γ hγ r hr => ?_⟩
  have hγ' := hΓ2 hγ
  -- shrink `O` to the ball
  -- transfer the ball to the origin
  have htr := cutoff_translate_moment_le P X hX Xc hXc γ r hr z 0 ρ R hR le_rfl (by simp [hRdef])
    (fun _ => 1) measurable_const 1 (fun _ => le_rfl) (-q)
  have hone : ∀ (c : ℂ) (ω : Ω), (∫⁻ x in Metric.ball c ρ, ((fun _ : ℂ => (1 : ℝ≥0)) (x - c) :
      ℝ≥0∞) ∂regularizedGMC P Xc γ r ω) = regularizedGMC P Xc γ r ω (Metric.ball c ρ) := by
    intro c ω
    simp
  simp only [hone] at htr
  have habs1 : |(-q) ^ 2 - -q| = q ^ 2 + q := by
    conv_lhs => arg 1; equals q ^ 2 + q => ring
    exact abs_of_nonneg (by positivity)
  rw [habs1, abs_neg, abs_of_pos hq] at htr
  have hfactor : ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + R))) / 2 *
      (q ^ 2 + q))) * ENNReal.ofReal ((1 + R) ^ 4) ^ q ≤ ENNReal.ofReal E := by
    have hγsq : γ ^ 2 ≤ 4 := (pow_le_pow_left₀ hγ'.1.le hγ'.2.le 2).trans (by norm_num)
    rw [hEdef, ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le]
    gcongr ENNReal.ofReal (Real.exp ?_) * _
    have hlog : 0 ≤ 2 * (Real.log 3 + 2 * Real.log (1 + R)) := by
      have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have h1 : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
      positivity
    have hq2 : 0 ≤ q ^ 2 + q := by positivity
    have := mul_le_mul_of_nonneg_right hγsq hlog
    linarith only [mul_le_mul_of_nonneg_right this hq2]
  refine le_trans (by
    apply lintegral_mono
    intro ω
    exact ennreal_rpow_antitone_of_nonpos (measure_mono hsub) (by linarith)) ?_
  refine le_trans htr ?_
  refine le_of_le_of_eq ?_ (ENNReal.ofReal_mul hE.le).symm
  gcongr
  exact (hK γ hγ r hr).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))

end DOZZ.Proofs
