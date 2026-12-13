/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Construction.GMCGeneralTiltBasisProxy
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.Moments.WeightedDyadic

@[expose] public noncomputable section

namespace DOZZ.Proofs

open MeasureTheory _root_.ProbabilityTheory _root_.Set
open scoped Distributions _root_.ENNReal _root_.NNReal

/-!
# Weighted annulus comparisons

An annulus excludes its center, so its radial weight is bounded above and below at every
real insertion exponent. The same deterministic comparison must reverse when taking a
negative moment. The Gaussian scale exponent retains the actual moment order throughout.
-/

/-!
# Exact local ball scaling and its finite subunit bounds

The affine law on the logarithmic unit chart is an identity at every real order. The
reference moment is retained as an extended value; only actual moment estimates permit
replacing it by a finite constant. The proved subunit input already supplies sharp upper
bounds, with the true Gaussian exponent, uniformly in charge and moment order.
-/

/-- Exact scaling expressed using the radius itself, with the Gaussian exponent
`gmcScaleExponent`. -/
theorem gmc_local_ball_moment_scale
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (z : ℂ) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R)
    (hR1 : R < 1) (hzr : ‖z‖ + r < 1) (p : ℝ) :
    gmcMassMoment P M (Metric.ball z r) p =
      ENNReal.ofReal ((r / R) ^ gmcScaleExponent γ p) *
        gmcMassMoment P M (Metric.ball 0 R) p := by
  have he : r / R * R = r := div_mul_cancel₀ _ hR.ne'
  have h := gmc_affine_openBall_moment_scale P X hX γ hγ hγ2 M hM
    (a := z) (c := r / R) (R := R) (div_pos hr hR)
    ((div_le_one hR).mpr hrR) hR hR1 (by rw [he]; exact hzr) p
  rw [he] at h
  convert h using 4
  unfold gmcScaleExponent Q
  field_simp

/-- Local scaling preserves infinite moments as well as finite ones. -/
theorem gmc_local_ball_moment_finite_iff
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (z : ℂ) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R)
    (hR1 : R < 1) (hzr : ‖z‖ + r < 1) (p : ℝ) :
    gmcMassMoment P M (Metric.ball z r) p < ⊤ ↔
      gmcMassMoment P M (Metric.ball 0 R) p < ⊤ := by
  /- The exact scaling identity transports finiteness of every open-ball moment between an affine
subdisk and its reference disk, for positive, zero, or negative orders. -/
  have gmc_affine_openBall_moment_finite_iff (hc : 0 < (r / R)) (hc1 : (r / R) ≤ 1) (hR : 0 < R)
      (hRsmall : R < 1) (hTsmall : ‖z‖ + (r / R) * R < 1) (p : ℝ) :
      gmcMassMoment P M (Metric.ball z ((r / R) * R)) p < ⊤ ↔
        gmcMassMoment P M (Metric.ball 0 R) p < ⊤ := by
    have hscale := gmc_affine_openBall_moment_scale P X hX γ hγ hγ2 M hM
      (a := z) (c := (r / R)) (R := R) hc hc1 hR hRsmall hTsmall p
    let ξ := 2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2
    have hfactorPos :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hc ξ)
    have hfactorTop : ENNReal.ofReal ((r / R) ^ ξ) < ⊤ := ENNReal.ofReal_lt_top
    rw [hscale]
    conv_lhs => lhs; lhs; rhs; rhs; equals ξ => rfl
    constructor
    · intro h
      exact ENNReal.lt_top_of_mul_ne_top_right (ne_of_lt h) (ne_of_gt hfactorPos)
    · intro h
      finiteness
  have he : r / R * R = r := div_mul_cancel₀ _ hR.ne'
  simpa only [he] using gmc_affine_openBall_moment_finite_iff
    (div_pos hr hR)
    ((div_le_one hR).mpr hrR) hR hR1 (by rw [he]; exact hzr) p

/-- The exact local ball moment is independent of its center while its translated disk stays
inside the unit logarithmic chart. This is equality of actual GMC moments at every real order. -/
theorem gmc_local_ball_moment_center_eq
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (z w : ℂ) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R)
    (hR1 : R < 1) (hzr : ‖z‖ + r < 1) (hwr : ‖w‖ + r < 1) (p : ℝ) :
    gmcMassMoment P M (Metric.ball z r) p = gmcMassMoment P M (Metric.ball w r) p := by
  rw [gmc_local_ball_moment_scale P X hX γ hγ hγ2 M hM z hr hR hrR hR1 hzr p,
    gmc_local_ball_moment_scale P X hX γ hγ hγ2 M hM w hr hR hrR hR1 hwr p]

/-- On the exact local chart, a positive finite reference moment is equivalent to the full
two-sided scaling estimate at that order. Finiteness of the reference moment is one side of the
equivalence, not an assumption, at every order including the inverse ones. -/
theorem gmc_local_twoSided_ball_scaling_iff
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (R p : ℝ) (hR : 0 < R) (hR1 : R < 1) :
    (0 < gmcMassMoment P M (Metric.ball 0 R) p ∧
        gmcMassMoment P M (Metric.ball 0 R) p < ⊤) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ∀ r : ℝ, 0 < r → r ≤ R → ‖z‖ + r < 1 →
        ENNReal.ofReal (C⁻¹ * r ^ gmcScaleExponent γ p) ≤
            gmcMassMoment P M (Metric.ball z r) p ∧
          gmcMassMoment P M (Metric.ball z r) p ≤
            ENNReal.ofReal (C * r ^ gmcScaleExponent γ p) := by
  let B := gmcMassMoment P M (Metric.ball 0 R) p
  let ξ := gmcScaleExponent γ p
  constructor
  · rintro ⟨hBp, hBf⟩
    have hBreal : 0 < B.toReal := ENNReal.toReal_pos hBp.ne' hBf.ne
    let D : ℝ := R ^ (-ξ) * B.toReal
    have hD : 0 < D := mul_pos (Real.rpow_pos_of_pos hR _) hBreal
    let C : ℝ := max D D⁻¹
    have hC : 0 < C := hD.trans_le (le_max_left _ _)
    have hDC : D ≤ C := le_max_left _ _
    have hCD : C⁻¹ ≤ D := by
      have hi := (inv_le_inv₀ hC (inv_pos.mpr hD)).mpr
        (show D⁻¹ ≤ C from le_max_right _ _)
      simpa only [inv_inv] using hi
    refine ⟨C, hC, ?_⟩
    intro z r hr hrR hzr
    have he : gmcMassMoment P M (Metric.ball z r) p = ENNReal.ofReal (D * r ^ ξ) := by
      /- The ratio law keeps the true radius exponent and puts reference radius dependence in a
strictly positive finite scalar. -/
      conv_lhs => equals ENNReal.ofReal (R ^ (-gmcScaleExponent γ p)) *
        ENNReal.ofReal (r ^ gmcScaleExponent γ p) *
        gmcMassMoment P M (Metric.ball 0 R) p =>
        rw [gmc_local_ball_moment_scale P X hX γ hγ hγ2 M hM z hr hR hrR hR1 hzr p]
        conv_lhs => arg 1; arg 1; equals R ^ (-gmcScaleExponent γ p) * r ^ gmcScaleExponent γ p =>
          rw [div_eq_mul_inv, Real.mul_rpow hr.le (inv_pos.mpr hR).le,
            Real.inv_rpow hR.le, ← Real.rpow_neg hR.le]
          exact mul_comm _ _
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
      have hB : B = ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hBf.ne).symm
      change ENNReal.ofReal (R ^ (-ξ)) * ENNReal.ofReal (r ^ ξ) * B = _
      rw [hB, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hR.le _)
          (Real.rpow_nonneg hr.le _))]
      congr 1
      ring
    exact he ▸ ⟨ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCD
        (Real.rpow_nonneg hr.le ξ)),
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hDC
        (Real.rpow_nonneg hr.le ξ))⟩
  · rintro ⟨C, hC, hBound⟩
    have hb := hBound 0 R hR le_rfl (by simpa using hR1)
    exact ⟨(ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr hC) (Real.rpow_pos_of_pos hR ξ))).trans_le hb.1, hb.2.trans_lt ENNReal.ofReal_lt_top⟩

/-!
# Fixed-shape covers for GMC annuli

An outer annulus of scale epsilon can be covered by finitely many balls of that same
scale. A fixed cover is chosen once on the radius-two reference disk. Moving the centers
through a compact set and a bounded radius interval preserves compactness. Positive
moments use a finite-sum estimate, without independence of the covered masses.
-/

/-- Every nonnegative power of a finite sum is bounded by the sum of the corresponding
powers times a finite cardinality factor. No probabilistic independence enters this estimate. -/
theorem ennreal_finset_sum_rpow_le_card_rpow_sum
    {ι : Type*} (S : Finset ι) (hne : S.Nonempty) (f : ι → ℝ≥0∞)
    (p : ℝ) (hp : 0 ≤ p) :
    (∑ i ∈ S, f i) ^ p ≤ S.card ^ p * ∑ i ∈ S, f i ^ p := by
  classical
  obtain ⟨i₀, hi₀, hmax⟩ := S.exists_max_image f hne
  have hsum : (∑ i ∈ S, f i) ≤ S.card * f i₀ := by
    refine le_of_le_of_eq (Finset.sum_le_sum hmax) ?_
    simp
  have h := ENNReal.rpow_le_rpow hsum hp
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp] at h
  exact h.trans (mul_le_mul' le_rfl (Finset.single_le_sum (f := fun i => f i ^ p) (fun _ _ => zero_le) hi₀))

/-- The random full measure supplied by any `DOZZ.IsGMCOf` version is AE measurable. -/
theorem gmc_measure_aemeasurable_of_isGMCOf
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) :
    AEMeasurable M P := by
  obtain ⟨N, hN, _, he⟩ := equatorGFF_GMC_measurable_version P X hX γ hγ hγ2 M hM
  exact hN.aemeasurable.congr (he.mono (fun _ h => h.symm))

/-!
# Finite-cutoff positive moment rooting

The Gaussian tilt is applied before taking the GMC limit. At every cutoff, multiplying
by one copy of the mass turns the order-p moment into an integral of order-(p-1)
inserted masses. This is the root-positive identity used by the sharp moment induction;
no limiting rooted GMC identity or weighted moment-existence input is used.
-/

/-- The Wick density without the deterministic equator reference density. -/
def gmcCircleWickDensity
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ)
    (γ r : ℝ) (ω : Ω) (x : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P))

/-- The Wick density is jointly measurable in the sample and spatial coordinate. -/
theorem measurable_gmcCircleWickDensity
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P] (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ) :
    Measurable (fun q : Ω × ℂ => gmcCircleWickDensity P Xc γ r q.1 q.2) := by
  have hV : Measurable (fun x => ∫ ω', Xc ω' x r ^ 2 ∂P) := by
    exact (((hXc.1 r).comp measurable_swap).pow_const 2).stronglyMeasurable.integral_prod_right.measurable
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((measurable_const.mul (hXc.1 r)).sub (measurable_const.mul (hV.comp measurable_snd))))

/-- The actual cutoff measure `DOZZ.regularizedGMC` is the reference measure weighted by the Wick
density. -/
theorem regularizedGMC_eq_reference_withDensity_PositiveRoot
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P] (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ) (ω : Ω) :
    regularizedGMC P Xc γ r ω =
      gmcReferenceMeasure.withDensity (gmcCircleWickDensity P Xc γ r ω) := by
  have hW : Measurable (gmcCircleWickDensity P Xc γ r ω) :=
    (measurable_gmcCircleWickDensity P X Xc hXc γ r).comp (f := fun x : ℂ => (ω, x))
      (measurable_const.prodMk measurable_id)
  have hρ : Measurable (fun x => ENNReal.ofReal (normPlus x ^ (-4 : ℝ))) := by
    have hn : Measurable normPlus := measurable_const.max measurable_norm
    fun_prop
  rw [gmcReferenceMeasure, ← withDensity_mul volume hρ hW, regularizedGMC]
  congr 1
  funext x
  change ENNReal.ofReal (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P) *
      normPlus x ^ (-4 : ℝ)) = ENNReal.ofReal (normPlus x ^ (-4 : ℝ)) *
        gmcCircleWickDensity P Xc γ r ω x
  rw [gmcCircleWickDensity, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  ac_rfl

/-- Cutoff mass on a Borel set is the actual reference integral of its Wick density. -/
theorem regularizedGMC_mass_eq_wick_lintegral
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P] (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ)
    (O : Set ℂ) (hO : MeasurableSet O) (ω : Ω) :
    regularizedGMC P Xc γ r ω O = ∫⁻ x in O, gmcCircleWickDensity P Xc γ r ω x ∂gmcReferenceMeasure := by
  rw [regularizedGMC_eq_reference_withDensity_PositiveRoot P X Xc hXc γ r ω, withDensity_apply _ hO]

/-- The equator reference measure is ordinary planar volume on every Borel unit subchart. -/
theorem gmcReferenceMeasure_restrict_unit_chart (O : Set ℂ) (hO : MeasurableSet O)
    (hunit : ∀ x ∈ O, ‖x‖ ≤ 1) :
    gmcReferenceMeasure.restrict O = volume.restrict O := by
  rw [gmcReferenceMeasure, restrict_withDensity hO]
  have he : (fun x => ENNReal.ofReal (normPlus x ^ (-4 : ℝ))) =ᵐ[volume.restrict O]
      fun _ => 1 := by
    filter_upwards [ae_restrict_mem hO] with x hx
    have hn : normPlus x = 1 := max_eq_left (hunit x hx)
    simp only [hn, Real.one_rpow, ENNReal.ofReal_one]
  rw [withDensity_congr_ae he]
  simp

/-- Extracting the scalar in the Gaussian covariance gives the covariance factor `gamma²`. This is
an identity of the actual covariance `DOZZ.gaussianCovariance`, rather than a kernel assumption. -/
theorem gmcCircle_tilt_covariance_scalar
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ)
    (γ r : ℝ) (x u : ℂ) :
    γ * gaussianCovariance P (fun ω => Xc ω x r) (fun ω => γ * Xc ω u r) =
      γ ^ 2 * gaussianCovariance P (fun ω => Xc ω x r) (fun ω => Xc ω u r) := by
  conv_lhs => rhs; equals γ * gaussianCovariance P (fun ω => Xc ω x r) (fun ω => Xc ω u r) =>
    unfold gaussianCovariance
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all P (fun _ => by ring)
  ring

/-- The source's uniform bounded covariance remainder on a compact spatial chart. -/
def gmcCircleChartRemainder (R : ℝ) : ℝ := Real.log 3 + 2 * Real.log (1 + R)

/-- The remainder is nonnegative on the actual radius domain. -/
theorem gmcCircleChartRemainder_nonneg {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ gmcCircleChartRemainder R := add_nonneg (Real.log_nonneg (by norm_num))
    (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))

/-- The tilted cutoff covariance is bounded by the actual clipped singular kernel plus a
constant uniform in the cutoff. This includes same-center values at the clipped scale. -/
theorem gmcCircle_tilt_covariance_upper
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ R r : ℝ) (hR : 0 ≤ R) (hr : 0 ≤ r) (x u : ℂ)
    (hx : ‖x‖ ≤ R) (hu : ‖u‖ ≤ R) :
    γ * gaussianCovariance P (fun ω => Xc ω x r) (fun ω => γ * Xc ω u r) ≤
      γ ^ 2 * (Real.log (1 / max ‖x - u‖ (Real.exp (-r))) + gmcCircleChartRemainder R) := by
  rw [gmcCircle_tilt_covariance_scalar, isCircleAverage_covariance P X hX Xc hXc x u r r]
  have h := abs_circleKernel_sub_log_le R hR x u hx hu r r hr hr
  simp only [max_self] at h
  have hupp := (abs_le.mp h).2
  change _ ≤
    gmcCircleChartRemainder R at hupp
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg γ)
  change circleKernel x r u r ≤ _
  linarith

/-- The inserted cutoff mass is bounded by the clipped singular mass on the same chart.
The chart factor is independent of the cutoff, the root, and the sample. -/
theorem regularizedGMC_inserted_mass_le_clipped
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ R r : ℝ) (hR : 0 ≤ R) (hr : 0 ≤ r) (O : Set ℂ) (hO : MeasurableSet O)
    (hchart : ∀ x ∈ O, ‖x‖ ≤ R) (u : ℂ) (hu : ‖u‖ ≤ R) (ω : Ω) :
    (((regularizedGMC P Xc γ r ω).withDensity (fun x => ENNReal.ofReal
        (Real.exp (γ * gaussianCovariance P (fun ω' => Xc ω' x r)
          (fun ω' => γ * Xc ω' u r))))) O) ≤
      ENNReal.ofReal (Real.exp (γ ^ 2 * gmcCircleChartRemainder R)) *
        ∫⁻ x in O, ENNReal.ofReal ((max ‖x - u‖ (Real.exp (-r))) ^ (-γ ^ 2))
          ∂regularizedGMC P Xc γ r ω := by
  rw [withDensity_apply _ hO, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' hO
  intro x hx
  /- Exponentiating retains the exact singularity `gamma²`, with one finite deterministic
chart factor. The cutoff is clipped inside the spatial distance, as required by induction. -/
  have h :
      ENNReal.ofReal (Real.exp (γ * gaussianCovariance P (fun ω => Xc ω x r)
          (fun ω => γ * Xc ω u r))) ≤
        ENNReal.ofReal (Real.exp (γ ^ 2 * gmcCircleChartRemainder R) *
          (max ‖x - u‖ (Real.exp (-r))) ^ (-γ ^ 2)) := by
    exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (gmcCircle_tilt_covariance_upper P X hX Xc hXc γ R r hR hr x u (hchart x hx) hu))).trans_eq
        (congrArg ENNReal.ofReal (by
          rw [Real.rpow_def_of_pos ((Real.exp_pos _).trans_le (le_max_right _ _)), one_div, Real.log_inv, ← Real.exp_add]
          congr 1
          ring))
  rwa [ENNReal.ofReal_mul (Real.exp_nonneg _)] at h

/-- Rooting and the deterministic clipped-kernel bound give the actual cutoff induction
inequality, with order `p-1` on the right. It is valid even before either side is finite. -/
theorem regularizedGMC_positive_moment_le_clipped
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ R r p : ℝ) (hR : 0 ≤ R) (hr : 0 ≤ r) (hp : 1 < p)
    (O : Set ℂ) (hO : MeasurableSet O) (hchart : ∀ x ∈ O, ‖x‖ ≤ R) :
    (∫⁻ ω, (regularizedGMC P Xc γ r ω O) ^ p ∂P) ≤
      ENNReal.ofReal (Real.exp (γ ^ 2 * gmcCircleChartRemainder R * (p - 1))) *
        ∫⁻ u in O, ∫⁻ ω,
          (∫⁻ x in O, ENNReal.ofReal ((max ‖x - u‖ (Real.exp (-r))) ^ (-γ ^ 2))
            ∂regularizedGMC P Xc γ r ω) ^ (p - 1) ∂P ∂gmcReferenceMeasure := by
  /- The exact finite-cutoff root-positive identity, for every real order above one. The
inserted mass on the right is still at that same cutoff and source probability space. -/
  conv_lhs => equals ∫⁻ u in O, ∫⁻ ω,
    (((regularizedGMC P Xc γ r ω).withDensity (fun x => ENNReal.ofReal
      (Real.exp (γ * gaussianCovariance P (fun ω' => Xc ω' x r)
        (fun ω' => γ * Xc ω' u r))))) O) ^ (p - 1) ∂P ∂gmcReferenceMeasure =>
    let _ := hX.1
    let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
    let W := gmcCircleWickDensity P Xc γ r
    let T : Ω → ℝ≥0∞ := fun ω => regularizedGMC P Xc γ r ω O
    have hT : Measurable T :=
      (Measure.measurable_coe hO).comp (regularizedGMC_measurable P X hX Xc hXc γ r)
    have hF : Measurable (fun q : Ω × ℂ => W q.1 q.2 * (T q.1) ^ (p - 1)) := by
      exact (measurable_gmcCircleWickDensity P X Xc hXc γ r).mul
        (ENNReal.continuous_rpow_const.measurable.comp (hT.comp measurable_fst))
    have hpoint (ω : Ω) : T ω ^ p =
        ∫⁻ u in O, W ω u * T ω ^ (p - 1) ∂gmcReferenceMeasure := by
      have hW : Measurable (W ω) :=
        (measurable_gmcCircleWickDensity P X Xc hXc γ r).comp (f := fun x : ℂ => (ω, x))
          (measurable_const.prodMk measurable_id)
      rw [lintegral_mul_const'' _ hW.aemeasurable]
      rw [← regularizedGMC_mass_eq_wick_lintegral P X Xc hXc γ r O hO ω]
      change T ω ^ p = T ω * T ω ^ (p - 1)
      trans T ω ^ (1 + (p - 1))
      · ring
      refine Eq.trans (ENNReal.rpow_add_of_nonneg 1 _ (by norm_num) (by linarith)) ?_
      simp
    rw [lintegral_congr hpoint, lintegral_lintegral_swap hF.aemeasurable]
    apply lintegral_congr
    intro u
    exact regularizedGMC_joint_circle_tilt P X hX Xc hXc γ r u
      (fun _ μ => μ O ^ (p - 1)) (ENNReal.continuous_rpow_const.measurable.comp
        ((Measure.measurable_coe hO).comp measurable_snd))
  have hq : 0 ≤ p - 1 := by linarith
  calc
    _ ≤ ∫⁻ u in O, ∫⁻ ω,
        ENNReal.ofReal (Real.exp (γ ^ 2 * gmcCircleChartRemainder R * (p - 1))) *
          (∫⁻ x in O, ENNReal.ofReal ((max ‖x - u‖ (Real.exp (-r))) ^ (-γ ^ 2))
            ∂regularizedGMC P Xc γ r ω) ^ (p - 1) ∂P ∂gmcReferenceMeasure := by
      apply setLIntegral_mono' hO
      intro u hu
      apply lintegral_mono
      intro ω
      have h := ENNReal.rpow_le_rpow
        (regularizedGMC_inserted_mass_le_clipped P X hX Xc hXc γ R r hR hr O hO hchart
          u (hchart u hu) ω) hq
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq,
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul] at h
      exact h
    _ = _ := by
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- The actual circle variance obeys the diagonal clipped-kernel estimate. -/
theorem gmcCircle_variance_le_cutoff_chart
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (R r : ℝ) (hR : 0 ≤ R) (hr : 0 ≤ r) (x : ℂ) (hx : ‖x‖ ≤ R) :
    gaussianVariance P (fun ω => Xc ω x r) ≤ r + gmcCircleChartRemainder R := by
  simpa only [one_mul, one_pow, sub_self, norm_zero,
    max_eq_right (Real.exp_nonneg _), one_div, Real.log_inv, Real.log_exp,
    neg_neg, gaussianVariance] using gmcCircle_tilt_covariance_upper P X hX Xc hXc 1 R r hR hr x x hx hx

/-- A bounded cutoff range therefore has one uniform variance bound on the entire chart. -/
theorem gmcCircle_variance_le_coarse_chart
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (R r T : ℝ) (hR : 0 ≤ R) (hr : 0 ≤ r) (hrT : r ≤ T)
    (x : ℂ) (hx : ‖x‖ ≤ R) :
    gaussianVariance P (fun ω => Xc ω x r) ≤ T + gmcCircleChartRemainder R :=
  (gmcCircle_variance_le_cutoff_chart P X hX Xc hXc R r hR hr x hx).trans
    (add_le_add hrT le_rfl)

/-- Every real power of an actual circle Wick density has the exact Gaussian expectation.
This includes inverse powers, since a finite-cutoff exponential is strictly positive. -/
theorem gmcCircleWickDensity_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ r p : ℝ) (x : ℂ) :
    (∫⁻ ω, (gmcCircleWickDensity P Xc γ r ω x) ^ p ∂P) =
      ENNReal.ofReal (Real.exp (γ ^ 2 * (p ^ 2 - p) / 2 *
        gaussianVariance P (fun ω => Xc ω x r))) := by
  obtain ⟨hLaw, hv⟩ := circleAverage_gaussian_law_and_variance_nonneg P X hX Xc hXc x r
  let V := gaussianVariance P (fun ω => Xc ω x r)
  have heint : Integrable (fun ω => Real.exp ((p * γ) * Xc ω x r)) P := by
    have hm : Integrable (fun t : ℝ => Real.exp ((p * γ) * t))
        (P.map (fun ω => Xc ω x r)) := hLaw.map_eq ▸ integrable_exp_mul_gaussianReal _
    exact (integrable_map_measure hm.aestronglyMeasurable hLaw.aemeasurable).mp hm
  have hmgf := gaussian_exponential_moment_of_hasLaw hLaw (p * γ)
  rw [Real.coe_toNNReal _ hv] at hmgf
  trans ENNReal.ofReal (Real.exp (-γ ^ 2 / 2 * V * p) *
    ∫ ω, Real.exp ((p * γ) * Xc ω x r) ∂P)
  · trans ∫⁻ ω, ENNReal.ofReal (Real.exp ((γ * Xc ω x r - γ ^ 2 / 2 * V) * p)) ∂P
    · apply lintegral_congr
      intro ω
      rw [gmcCircleWickDensity]
      simp [V, gaussianVariance, gaussianCovariance, pow_two]
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    rw [(ofReal_integral_eq_lintegral_ofReal (by
      convert heint.const_mul (Real.exp (-γ ^ 2 / 2 * V * p)) using 1
      funext ω
      rw [← Real.exp_add]
      congr 1
      ring) (ae_of_all P (fun _ => Real.exp_nonneg _))).symm]
    congr 1
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all P (fun ω => by
      change Real.exp ((γ * Xc ω x r - γ ^ 2 / 2 * V) * p) =
        _ * _
      rw [← Real.exp_add]
      congr 1
      ring)
  rw [hmgf, ← Real.exp_add]
  congr 2
  ring

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped BoundedContinuousFunction Distributions _root_.ENNReal _root_.NNReal

/-! Exact affine scaling of actual finite-cutoff open-ball masses. -/

/-- For actual circle cutoff measures, affine scaling preserves the full ball-mass law,
including the independent scalar Gaussian and the corresponding change of cutoff. -/
theorem regularizedGMC_affine_openBall_mass_law_CutoffScale
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    {a : ℂ} {c R r : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hR : 0 < R) (hRsmall : R < 1) (hTsmall : ‖a‖ + c * R < 1)
    (hsourceCut : ∀ x : {z : ℂ // z ∈ Metric.closedBall 0 R},
      ‖x.1‖ + Real.exp (-r) ≤ 1)
    (htargetCut : ∀ x : {z : ℂ // z ∈ Metric.closedBall 0 R},
      ‖a + c • x.1‖ + Real.exp (-(r - Real.log c)) ≤ 1) :
    Measure.map (fun ω : Ω => fun _ : Fin 1 =>
      (regularizedGMC P Xc γ (r - Real.log c) ω (Metric.ball a (c * R))).toReal) P =
    Measure.map (fun p : Ω × ℝ => fun _ : Fin 1 =>
      c ^ 2 * Real.exp (γ * p.2 - γ ^ 2 / 2 * (-Real.log c)) *
        (regularizedGMC P Xc γ r p.1 (Metric.ball 0 R)).toReal)
      (P.prod (gaussianReal 0 ⟨-Real.log c,
        neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩)) := by
  classical
  let : IsProbabilityMeasure P := hX.1
  let σ : ℝ := -Real.log c
  let G : Measure ℝ := gaussianReal 0 ⟨σ,
    neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩
  have hG : IsProbabilityMeasure G := by
    simpa [G, σ] using (ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0
      ⟨-Real.log c, neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩)
  let : IsProbabilityMeasure G := hG
  let : IsProbabilityMeasure (P.prod G) := inferInstance
  let f := openBallAffineApprox a c R
  let g : ℕ → BoundedContinuousFunction ℂ ℝ := openBallApprox 0 R
  have hfSupport (n : ℕ) : tsupport (f n) ⊆ Metric.closedBall a (c * R) :=
    openBallAffineApprox_tsupport_subset hc n
  have hgSupport (n : ℕ) :=
    openBallApprox_tsupport_subset 0 R n
  have hfzero (n : ℕ) (x : ℂ) (hx : x ∉ Metric.closedBall a (c * R)) :=
    boundedContinuousFunction_eq_zero_off_tsupport_subset _
      _ (hfSupport n) x hx
  have hgzero (n : ℕ) (x : ℂ) (hx : x ∉ Metric.closedBall 0 R) :=
    boundedContinuousFunction_eq_zero_off_tsupport_subset _
      _ (hgSupport n) x hx
  have htargetUnit : ∀ x ∈ Metric.closedBall a (c * R), ‖x‖ ≤ 1 := by
    intro x hx
    have hx' : ‖x - a‖ ≤ c * R := by
      simpa [dist_eq_norm] using hx
    trans ‖x - a‖ + ‖a‖
    · refine le_of_eq_of_le ?_ (norm_add_le _ _)
      congr 1; abel
    trans c * R + ‖a‖
    · nlinarith
    linarith
  have hsourceUnit : ∀ x ∈ Metric.closedBall (0 : ℂ) R, ‖x‖ ≤ 1 := by
    intro x hx
    refine le_trans ?_ hRsmall.le
    change _ ≤ R at hx
    simpa using hx
  have hfNonneg (n : ℕ) : ∀ x, 0 ≤ f n x := by
    intro x
    exact (openBallApproxFun_bounds 0 R n _).1
  let scaleFactor : ℝ → ℝ := fun w => c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 * σ)
  have hscaleFactor : Measurable scaleFactor := by
    fun_prop
  let targetCutoff : ℕ → Ω → Fin 1 → ℝ := fun n ω _ => ∫ x, f n x ∂regularizedGMC P Xc γ (r - Real.log c) ω
  let sourceCutoff : ℕ → Ω × ℝ → Fin 1 → ℝ := fun n p _ =>
    scaleFactor p.2 * ∫ x, g n x ∂regularizedGMC P Xc γ r p.1
  let targetLimit : Ω → Fin 1 → ℝ := fun ω _ =>
    (regularizedGMC P Xc γ (r - Real.log c) ω (Metric.ball a (c * R))).toReal
  let sourceLimit : Ω × ℝ → Fin 1 → ℝ := fun p _ =>
    scaleFactor p.2 * (regularizedGMC P Xc γ r p.1 (Metric.ball 0 R)).toReal
  have htargetIntMeas (n : ℕ) := regularizedGMC_test_integral_aemeasurable P X hX Xc hXc γ (r - Real.log c)
      (Metric.closedBall a (c * R)) Metric.isClosed_closedBall.measurableSet
      htargetUnit (f n) (f n).continuous.measurable (hfzero n)
  have hsourceIntMeas (n : ℕ) := regularizedGMC_test_integral_aemeasurable P X hX Xc hXc γ r
      (Metric.closedBall 0 R) Metric.isClosed_closedBall.measurableSet
      hsourceUnit (g n) (g n).continuous.measurable (hgzero n)
  have htargetCutoffMeas (n : ℕ) : AEMeasurable (targetCutoff n) P := by
    apply aemeasurable_pi_iff.2
    intro j
    exact htargetIntMeas n
  have hsourceCutoffMeas (n : ℕ) : AEMeasurable (sourceCutoff n) (P.prod G) := by
    apply aemeasurable_pi_iff.2
    intro j
    have hfst : Measure.map (fun p : Ω × ℝ => p.1) (P.prod G) = P :=
      measurePreserving_fst.map_eq
    have hfactor : AEMeasurable (fun p : Ω × ℝ => scaleFactor p.2) (P.prod G) :=
      hscaleFactor.comp_aemeasurable measurable_snd.aemeasurable
    apply hfactor.mul
    have hbase' : AEMeasurable (fun ω => ∫ x, g n x ∂regularizedGMC P Xc γ r ω)
        (Measure.map (fun p : Ω × ℝ => p.1) (P.prod G)) := by
      simpa using hsourceIntMeas n
    exact hbase'.comp_aemeasurable measurable_fst.aemeasurable
  have htargetLimitMeas : AEMeasurable targetLimit P := by
    apply aemeasurable_pi_iff.2
    intro j
    exact ENNReal.measurable_toReal.comp_aemeasurable ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
      (regularizedGMC_measurable P X hX Xc hXc γ (r - Real.log c))).aemeasurable
  have hsourceLimitMeas : AEMeasurable sourceLimit (P.prod G) := by
    apply aemeasurable_pi_iff.2
    intro j
    exact (hscaleFactor.comp_aemeasurable measurable_snd.aemeasurable).mul ((ENNReal.measurable_toReal.comp_aemeasurable ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
        (regularizedGMC_measurable P X hX Xc hXc γ r)).aemeasurable).comp_aemeasurable measurable_fst.aemeasurable)
  have htargetCoordConv (j : Fin 1) :
      TendstoInMeasure P (fun n ω => targetCutoff n ω j) atTop
        (targetLimit · j) := by
    have hpoint (ω : Ω) (hfin : IsFiniteMeasure (regularizedGMC P Xc γ (r - Real.log c) ω)) : Tendsto (fun n : ℕ => ∫ x, f n x ∂regularizedGMC P Xc γ (r - Real.log c) ω) atTop
        (𝓝 ((regularizedGMC P Xc γ (r - Real.log c) ω (Metric.ball a (c * R))).toReal)) := by
      let := hfin
      simpa [Measure.real_def] using openBallAffineApprox_integral_tendsto hc _
    exact tendstoInMeasure_of_tendsto_ae
      (fun n => (htargetIntMeas n).aestronglyMeasurable)
      ((regularizedGMC_finite_ae P X hX Xc hXc γ _).mono hpoint)
  have hsourceProductCoordConv (j : Fin 1) :
      TendstoInMeasure (P.prod G) (fun n p => sourceCutoff n p j) atTop
      (fun p => sourceLimit p j) := by
    refine tendstoInMeasure_mul_snd_of_tendstoInMeasure
      (fun n ω => ∫ x, g n x ∂regularizedGMC P Xc γ r ω)
      (fun ω => (regularizedGMC P Xc γ r ω (Metric.ball 0 R)).toReal) scaleFactor hscaleFactor ?_
    have hpoint (ω : Ω) (hfin : IsFiniteMeasure (regularizedGMC P Xc γ r ω)) : Tendsto (fun n : ℕ => ∫ x, g n x ∂regularizedGMC P Xc γ r ω) atTop
        (𝓝 ((regularizedGMC P Xc γ r ω (Metric.ball 0 R)).toReal)) := by
      let := hfin
      simpa [Measure.real_def, g] using openBallApprox_integral_tendsto 0 R _
    exact tendstoInMeasure_of_tendsto_ae
      (fun n => (hsourceIntMeas n).aestronglyMeasurable)
      ((regularizedGMC_finite_ae P X hX Xc hXc γ r).mono hpoint)
  have hcutoffLaw (n : ℕ) : Measure.map (targetCutoff n) P =
      Measure.map (sourceCutoff n) (P.prod G) := by
    let fvec : Fin 1 → BoundedContinuousFunction ℂ ℝ := fun _ => f n
    have h := regularizedGMC_affine_cutoff_test_vector_law P X hX Xc hXc γ
      (a := a) (c := c) (R := R) (r := r) hc hc1 hR hsourceCut htargetCut hsourceUnit htargetUnit
      fvec (fun _ x => hfNonneg n x) (fun _ => hfSupport n)
    conv at h => rhs; lhs; equals sourceCutoff n =>
      funext p j
      have htest (x : ℂ) := openBallAffineApprox_comp_affine a c R hc.ne' n x
      conv_lhs => arg 2; equals ∫ x, g n x ∂regularizedGMC P Xc γ r p.1 =>
        apply integral_congr_ae
        exact ae_of_all _ htest
    simpa [targetCutoff, fvec, sourceCutoff, G, σ] using h
  exact gmc_limit_test_vector_law targetCutoff sourceCutoff targetLimit sourceLimit
    htargetCutoffMeas hsourceCutoffMeas
    htargetLimitMeas hsourceLimitMeas hcutoffLaw
    htargetCoordConv hsourceProductCoordConv

/-- Exact moment scaling at the actual finite cutoff, for every real order. -/
theorem regularizedGMC_affine_openBall_moment_scale_CutoffScale
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    {a : ℂ} {c R r : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hR : 0 < R) (hRsmall : R < 1) (hTsmall : ‖a‖ + c * R < 1)
    (hsourceCut : ∀ x : {z : ℂ // z ∈ Metric.closedBall 0 R},
      ‖x.1‖ + Real.exp (-r) ≤ 1)
    (htargetCut : ∀ x : {z : ℂ // z ∈ Metric.closedBall 0 R},
      ‖a + c • x.1‖ + Real.exp (-(r - Real.log c)) ≤ 1) (p : ℝ) :
    gmcMassMoment P (regularizedGMC P Xc γ (r - Real.log c)) (Metric.ball a (c * R)) p =
    ENNReal.ofReal (c ^ (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2)) *
      gmcMassMoment P (regularizedGMC P Xc γ r) (Metric.ball 0 R) p := by
  classical
  let G : Measure ℝ := gaussianReal 0 ⟨-Real.log c,
    neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩
  let : IsProbabilityMeasure P := hX.1
  have hG : IsProbabilityMeasure G := by
    simpa [G] using (ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0
      ⟨-Real.log c, neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩)
  let : IsProbabilityMeasure G := hG
  let : IsProbabilityMeasure (P.prod G) := inferInstance
  let scaleFactor : ℝ → ℝ := fun w =>
    c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 * (-Real.log c))
  let t : Ω → Fin 1 → ℝ := fun ω _ => (regularizedGMC P Xc γ (r - Real.log c) ω (Metric.ball a (c * R))).toReal
  let s : Ω × ℝ → Fin 1 → ℝ := fun q _ =>
    scaleFactor q.2 * (regularizedGMC P Xc γ r q.1 (Metric.ball 0 R)).toReal
  have hLaw := regularizedGMC_affine_openBall_mass_law_CutoffScale P X hX γ Xc hXc
    (a := a) (c := c) (R := R) hc hc1 hR hRsmall hTsmall hsourceCut htargetCut
  have htCoord : AEMeasurable
      (fun ω => (regularizedGMC P Xc γ (r - Real.log c) ω (Metric.ball a (c * R))).toReal) P := by
    exact ENNReal.measurable_toReal.comp_aemeasurable
      ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
        (regularizedGMC_measurable P X hX Xc hXc γ _)).aemeasurable
  have hsCoord : AEMeasurable
      (fun q : Ω × ℝ => scaleFactor q.2 * (regularizedGMC P Xc γ r q.1 (Metric.ball 0 R)).toReal)
      (P.prod G) := by
    have hbase : AEMeasurable (fun ω => (regularizedGMC P Xc γ r ω (Metric.ball 0 R)).toReal) P := by
      exact ENNReal.measurable_toReal.comp_aemeasurable
        ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
          (regularizedGMC_measurable P X hX Xc hXc γ r)).aemeasurable
    have hfst : Measure.map (fun q : Ω × ℝ => q.1) (P.prod G) = P :=
      measurePreserving_fst.map_eq
    have hbase' : AEMeasurable
        (fun q : Ω × ℝ => (regularizedGMC P Xc γ r q.1 (Metric.ball 0 R)).toReal) (P.prod G) := by
      have h' : AEMeasurable (fun ω => (regularizedGMC P Xc γ r ω (Metric.ball 0 R)).toReal)
          (Measure.map (fun q : Ω × ℝ => q.1) (P.prod G)) := by
        simpa using hbase
      exact h'.comp_aemeasurable measurable_fst.aemeasurable
    have hfactor : AEMeasurable (fun q : Ω × ℝ => scaleFactor q.2) (P.prod G) := by
      have hm : Measurable scaleFactor := by
        fun_prop
      exact hm.comp_aemeasurable measurable_snd.aemeasurable
    exact hfactor.mul hbase'
  let ψ : (Fin 1 → ℝ) → ℝ≥0∞ := fun v => ENNReal.rpow (ENNReal.ofReal (v 0)) p
  have hψ : Measurable ψ := by
    dsimp [ψ]
    fun_prop
  have hmapIntegral :
      (∫⁻ v, ψ v ∂Measure.map t P) =
        ∫⁻ v, ψ v ∂Measure.map s (P.prod G) := by rw [hLaw]
  have hleft : gmcMassMoment P (regularizedGMC P Xc γ (r - Real.log c)) (Metric.ball a (c * R)) p =
      ∫⁻ v, ψ v ∂Measure.map t P := by
    rw [gmcMassMoment, lintegral_map' hψ.aemeasurable (aemeasurable_pi_iff.2
      (fun j => by assumption))]
    apply lintegral_congr_ae
    filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ (r - Real.log c)] with ω hfin
    let _ := hfin
    simp [ψ, t, ENNReal.ofReal_toReal]
  have hfactorMom : AEMeasurable
      (fun w => ENNReal.rpow (ENNReal.ofReal (scaleFactor w)) p) G := by
    have hm : Measurable scaleFactor := by
      fun_prop
    have hfac : AEMeasurable (fun w => ENNReal.ofReal (scaleFactor w)) G :=
      ENNReal.measurable_ofReal.comp_aemeasurable hm.aemeasurable
    exact ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hfac
  have hbaseMom : AEMeasurable
      (fun ω => ENNReal.rpow (regularizedGMC P Xc γ r ω (Metric.ball 0 R)) p) P := by
    have hmass : AEMeasurable (fun ω => regularizedGMC P Xc γ r ω (Metric.ball 0 R)) P :=
      ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
        (regularizedGMC_measurable P X hX Xc hXc γ r)).aemeasurable
    exact ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hmass
  have hprod :
      (∫⁻ q, ENNReal.rpow
          (ENNReal.ofReal (scaleFactor q.2 * (regularizedGMC P Xc γ r q.1 (Metric.ball 0 R)).toReal)) p
          ∂P.prod G) =
        gmcMassMoment P (regularizedGMC P Xc γ r) (Metric.ball 0 R) p *
          ∫⁻ w, ENNReal.rpow (ENNReal.ofReal (scaleFactor w)) p ∂G := by
    trans ∫⁻ q : Ω × ℝ, ENNReal.rpow (regularizedGMC P Xc γ r q.1 (Metric.ball 0 R)) p *
      ENNReal.rpow (ENNReal.ofReal (scaleFactor q.2)) p ∂P.prod G
    · apply lintegral_congr_ae
      have hf : ∀ᵐ q : Ω × ℝ ∂P.prod G, IsFiniteMeasure (regularizedGMC P Xc γ r q.1) :=
        measurePreserving_fst.quasiMeasurePreserving.ae
          (regularizedGMC_finite_ae P X hX Xc hXc γ r)
      filter_upwards [hf] with q hfin
      let _ := hfin
      have hmassTop : regularizedGMC P Xc γ r q.1 (Metric.ball 0 R) ≠ ∞ :=
        measure_ne_top _ _
      rw [ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hmassTop]
      simpa [mul_comm] using
        (ENNReal.mul_rpow_of_ne_top
          ENNReal.ofReal_ne_top hmassTop p)
    rw [lintegral_prod_mul hbaseMom hfactorMom, gmcMassMoment]
  refine Eq.trans hleft ?_
  refine Eq.trans hmapIntegral ?_
  rw [lintegral_map' hψ.aemeasurable (aemeasurable_pi_iff.2
    (fun j => by assumption))]
  refine Eq.trans hprod ?_
  rw [gaussianScaleFactor_rpow_integral γ c p hc hc1]
  ac_rfl

/-- Radius-form finite-cutoff scaling. The reference cutoff is shifted by `log(s/R)`;
its circle radius is consequently the original circle radius multiplied by `R/s`.
The two explicit radius guards ensure all averaging circles stay in the exact chart. -/
theorem regularizedGMC_local_ball_moment_scale
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (z : ℂ) {s R t : ℝ} (hs : 0 < s) (hsR : s ≤ R) (hR : 0 < R)
    (hR1 : R < 1) (hz : ‖z‖ + s < 1)
    (hbase : R + Real.exp (-t) * (R / s) ≤ 1)
    (htarget : ‖z‖ + s + Real.exp (-t) ≤ 1) (p : ℝ) :
    gmcMassMoment P (regularizedGMC P Xc γ t) (Metric.ball z s) p =
      ENNReal.ofReal ((s / R) ^ (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2)) *
        gmcMassMoment P (regularizedGMC P Xc γ (t + Real.log (s / R)))
          (Metric.ball 0 R) p := by
  have hc := div_pos hs hR
  have he : Real.exp (-(t + Real.log (s / R))) = Real.exp (-t) * (R / s) := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log (s / R)), Real.exp_log hc, inv_div]
  have hsEq := div_mul_cancel₀ s hR.ne'
  have htar : ∀ x : {w : ℂ // w ∈ Metric.closedBall 0 R},
      ‖z + (s / R) • x.1‖ + Real.exp (-((t + Real.log (s / R)) - Real.log (s / R))) ≤ 1 := by
    intro x
    have hn : ‖z + (s / R) • x.1‖ ≤ ‖z‖ + s := by
      trans ‖z‖ + ‖(s / R) • x.1‖
      · exact norm_add_le _ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      refine le_of_le_of_eq (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by simpa only [Metric.mem_closedBall, dist_zero_right] using x.2) hc.le)) ?_
      rw [hsEq]
    simpa using (add_le_add hn le_rfl).trans htarget
  have h := regularizedGMC_affine_openBall_moment_scale_CutoffScale P X hX γ Xc hXc
    (a := z) (c := s / R) (R := R) (r := t + Real.log (s / R)) hc ((div_le_one hR).mpr hsR) hR hR1
    (by simpa [hsEq] using hz) (by
      intro x
      refine he ▸ (add_le_add ?_ le_rfl).trans hbase
      simpa only [Metric.mem_closedBall, dist_zero_right] using x.2) htar p
  grind

/-- Spatial Hölder in the extended positive reals, including zero and infinite integrals. -/
theorem ennreal_lintegral_rpow_le_mass_rpow_mul_lintegral_rpow
    {S : Type*} [MeasurableSpace S] (ν : Measure S) (f : S → ℝ≥0∞)
    (hf : AEMeasurable f ν) (p : ℝ) (hp : 1 ≤ p) :
    (∫⁻ x, f x ∂ν) ^ p ≤ ν univ ^ (p - 1) * ∫⁻ x, f x ^ p ∂ν := by
  rcases hp.eq_or_lt with hp | hp
  · subst p
    simp
  · let q := p / (p - 1)
    have hc : p.HolderConjugate q := by
      apply Real.holderConjugate_iff.mpr
      refine ⟨hp, ?_⟩
      dsimp [q]
      field_simp [ne_of_gt (by linarith : 0 < p), ne_of_gt (by linarith : 0 < p - 1)]
      ring
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hc hf
      (aemeasurable_const : AEMeasurable (fun _ : S => (1 : ℝ≥0∞)) ν)
    simp only [Pi.mul_apply, ENNReal.one_rpow, mul_one, lintegral_one] at h
    have hp0 : 0 ≤ p := by linarith
    have hpow := ENNReal.rpow_le_rpow h hp0
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel (by linarith), ENNReal.rpow_one, show (1 / q) * p = p - 1 by
      dsimp [q]
      field_simp [ne_of_gt (by linarith : 0 < p), ne_of_gt (by linarith : 0 < p - 1)],
      mul_comm] at hpow
    exact hpow

/-- The actual mass at a coarse cutoff has a uniform higher-moment estimate on every bounded
Borel chart. The reference measure and covariance remainder both appear explicitly. -/
theorem regularizedGMC_coarse_chart_moment_upper
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ R T p : ℝ) (hR : 0 ≤ R) (hp : 1 ≤ p)
    (O : Set ℂ) (hO : MeasurableSet O) (hchart : ∀ x ∈ O, ‖x‖ ≤ R)
    (r : ℝ) (hr : 0 ≤ r) (hrT : r ≤ T) :
    gmcMassMoment P (regularizedGMC P Xc γ r) O p ≤
      (gmcReferenceMeasure O) ^ p * ENNReal.ofReal
        (Real.exp (γ ^ 2 * (p ^ 2 - p) / 2 * (T + gmcCircleChartRemainder R))) := by
  let _ := hX.1
  let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
  have hW := measurable_gmcCircleWickDensity P X Xc hXc γ r
  have hWp : Measurable (fun q : Ω × ℂ => (gmcCircleWickDensity P Xc γ r q.1 q.2) ^ p) :=
    ENNReal.continuous_rpow_const.measurable.comp hW
  have hf (ω : Ω) : AEMeasurable (gmcCircleWickDensity P Xc γ r ω)
      (gmcReferenceMeasure.restrict O) :=
    (hW.comp (measurable_const.prodMk measurable_id)).aemeasurable
  trans ∫⁻ ω, (gmcReferenceMeasure O) ^ (p - 1) *
    ∫⁻ x in O, (gmcCircleWickDensity P Xc γ r ω x) ^ p ∂gmcReferenceMeasure ∂P
  · apply lintegral_mono
    intro ω
    change (regularizedGMC P Xc γ r ω O) ^ p ≤ _ *
      _
    rw [regularizedGMC_mass_eq_wick_lintegral P X Xc hXc γ r O hO ω]
    simpa using ennreal_lintegral_rpow_le_mass_rpow_mul_lintegral_rpow
      _ _ (hf ω) p hp
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
    (measure_ne_top _ _)), lintegral_lintegral_swap hWp.aemeasurable]
  refine le_of_le_of_eq (b := gmcReferenceMeasure O ^ (p - 1) * (gmcReferenceMeasure O *
    ENNReal.ofReal (Real.exp (γ ^ 2 * (p ^ 2 - p) / 2 * (T + gmcCircleChartRemainder R))))) ?_ ?_
  · apply mul_le_mul' le_rfl
    calc
      _ ≤ ∫⁻ _x in O, ENNReal.ofReal (Real.exp
          (γ ^ 2 * (p ^ 2 - p) / 2 * (T + gmcCircleChartRemainder R))) ∂gmcReferenceMeasure := by
        apply setLIntegral_mono' hO
        intro x hx
        /- Convex powers of the Wick density have one common bound over any coarse cutoff range.
The condition on the order is exactly the sign needed to use the upper variance estimate. -/
        have hp : p ≤ 0 ∨ 1 ≤ p := Or.inr hp
        rw [gmcCircleWickDensity_moment P X hX Xc hXc γ r p x]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left
            (gmcCircle_variance_le_coarse_chart P X hX Xc hXc R r T hR hr hrT x (hchart x hx)) (by
              refine div_nonneg (mul_nonneg (sq_nonneg γ) ?_) (by norm_num)
              rcases hp with hp | hp <;> nlinarith [sq_nonneg p])))
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
  rw [← mul_assoc, show gmcReferenceMeasure O ^ (p - 1) * gmcReferenceMeasure O =
      gmcReferenceMeasure O ^ p by
    calc
      _ = (gmcReferenceMeasure O) ^ (p - 1) * (gmcReferenceMeasure O) ^ (1 : ℝ) :=
        by simp
      _ = gmcReferenceMeasure O ^ ((p - 1) + 1) :=
        (ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num)).symm
      _ = _ := by ring]

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped Distributions _root_.ENNReal _root_.NNReal

/-!
# Dyadic decomposition of the finite-cutoff root kernel

The singular kernel is clipped at a strictly positive circle radius. The innermost piece
is retained as an actual disk, while only dyadic radii above the cutoff contribute to
the shell sum. No atomlessness or independence of spatial masses is used.
-/

/-- Dyadic reference radii for the rooted mass decomposition. -/
def gmcDyadicRadius (R : ℝ) (n : ℕ) : ℝ := R / (2 : ℝ) ^ n

/-- Only scales at least as large as the cutoff enter the dyadic sum. -/
def gmcClippedDyadicTerm
    (μ : Measure ℂ) (γ R δ : ℝ) (u : ℂ) (n : ℕ) : ℝ≥0∞ :=
  if δ ≤ gmcDyadicRadius R n then
    ENNReal.ofReal ((gmcDyadicRadius R (n + 1)) ^ (-γ ^ 2)) *
      μ (Metric.ball u (gmcDyadicRadius R n))
  else 0

/-- Spatial indicator for one active dyadic root scale. -/
def gmcClippedDyadicIndicator
    (γ R δ : ℝ) (u : ℂ) (n : ℕ) : ℂ → ℝ≥0∞ :=
  if δ ≤ gmcDyadicRadius R n then
    (Metric.ball u (gmcDyadicRadius R n)).indicator
      (fun _ => ENNReal.ofReal ((gmcDyadicRadius R (n + 1)) ^ (-γ ^ 2)))
  else fun _ => 0

/-- Each dyadic indicator is measurable, whether or not its scale is active. -/
theorem measurable_gmcClippedDyadicIndicator (γ R δ : ℝ) (u : ℂ) (n : ℕ) :
    Measurable (gmcClippedDyadicIndicator γ R δ u n) := by
  unfold gmcClippedDyadicIndicator
  measurability

/-- The clipped singular kernel is covered pointwise by the innermost disk, a bounded outer
piece, and the active dyadic indicators. The inner disk includes the cutoff boundary. -/
theorem gmc_clipped_kernel_le_dyadic
    (γ R δ : ℝ) (hR : 0 < R) (hδ : 0 < δ) (u x : ℂ) :
    ENNReal.ofReal (max ‖x - u‖ δ ^ (-γ ^ 2)) ≤
      (Metric.ball u (2 * δ)).indicator (fun _ => ENNReal.ofReal (δ ^ (-γ ^ 2))) x +
        ENNReal.ofReal (R ^ (-γ ^ 2)) +
          ∑' n : ℕ, gmcClippedDyadicIndicator γ R δ u n x := by
  have hpow := neg_nonpos.mpr (sq_nonneg γ)
  by_cases hdδ : ‖x - u‖ ≤ δ
  · have hx : x ∈ Metric.ball u (2 * δ) := by
      rw [Metric.mem_ball, dist_eq_norm]
      linarith
    rw [max_eq_right hdδ, Set.indicator_of_mem hx]
    exact (le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)
  · by_cases hdR : R ≤ ‖x - u‖
    · have he := ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hR (hdR.trans (le_max_left _ δ)) hpow)
      exact he.trans ((le_add_of_nonneg_left zero_le).trans
        (le_add_of_nonneg_right zero_le))
    · obtain ⟨n, hlo, hhi⟩ := exists_dyadic_shell_index (hδ.trans (lt_of_not_ge hdδ)) (lt_of_not_ge hdR)
      have hactive : δ ≤ gmcDyadicRadius R n :=
        (le_of_not_ge hdδ).trans hhi.le
      have hx : x ∈ Metric.ball u (gmcDyadicRadius R n) := by
        simpa [Metric.mem_ball, dist_eq_norm, gmcDyadicRadius] using hhi
      have hcoef := Real.rpow_le_rpow_of_nonpos
        (show 0 < R / 2 ^ (n + 1) by positivity)
        (hlo.trans (le_max_left _ δ)) hpow
      refine (le_trans ?_ (ENNReal.le_tsum (f := (gmcClippedDyadicIndicator γ R δ u · x)) n)).trans (le_add_of_nonneg_left zero_le)
      rw [gmcClippedDyadicIndicator, ite_eq_left hactive, Set.indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal hcoef

/-- Integrating one active indicator gives exactly its actual dyadic ball mass. -/
theorem lintegral_gmcClippedDyadicIndicator
    (μ : Measure ℂ) (γ R δ : ℝ) (u : ℂ) (n : ℕ) :
    (∫⁻ x, gmcClippedDyadicIndicator γ R δ u n x ∂μ) =
      gmcClippedDyadicTerm μ γ R δ u n := by
  unfold gmcClippedDyadicIndicator gmcClippedDyadicTerm
  split_ifs
  · exact lintegral_indicator_const Metric.isOpen_ball.measurableSet _
  · exact lintegral_zero

/-- Restricting a measure decreases every active dyadic term. -/
theorem gmcClippedDyadicTerm_restrict_le
    (μ : Measure ℂ) (O : Set ℂ) (γ R δ : ℝ) (u : ℂ) (n : ℕ) :
    gmcClippedDyadicTerm (μ.restrict O) γ R δ u n ≤ gmcClippedDyadicTerm μ γ R δ u n := by
  unfold gmcClippedDyadicTerm
  split_ifs
  · exact mul_le_mul' le_rfl (Measure.restrict_apply_le _ _)
  · exact le_rfl

/-- The actual clipped insertion mass is bounded by the inner disk, bounded outer piece,
and active dyadic ball masses. In particular, the cutoff is never silently discarded. -/
theorem gmc_clipped_mass_le_dyadic
    (μ : Measure ℂ) (γ R δ : ℝ) (hR : 0 < R) (hδ : 0 < δ)
    (u : ℂ) (O : Set ℂ) :
    (∫⁻ x in O, ENNReal.ofReal (max ‖x - u‖ δ ^ (-γ ^ 2)) ∂μ) ≤
      ENNReal.ofReal (δ ^ (-γ ^ 2)) * μ (Metric.ball u (2 * δ)) +
        ENNReal.ofReal (R ^ (-γ ^ 2)) * μ O +
          ∑' n : ℕ, gmcClippedDyadicTerm μ γ R δ u n := by
  have hinner : Measurable ((Metric.ball u (2 * δ)).indicator
      (fun _ => ENNReal.ofReal (δ ^ (-γ ^ 2)))) :=
    measurable_const.indicator Metric.isOpen_ball.measurableSet
  trans ENNReal.ofReal (δ ^ (-γ ^ 2)) * (μ.restrict O) (Metric.ball u (2 * δ)) +
    ENNReal.ofReal (R ^ (-γ ^ 2)) * μ O +
      ∑' n : ℕ, gmcClippedDyadicTerm (μ.restrict O) γ R δ u n
  · refine le_of_le_of_eq (lintegral_mono (gmc_clipped_kernel_le_dyadic γ R δ hR hδ u)) ?_
    let f := (Metric.ball u (2 * δ)).indicator
      (fun _ => ENNReal.ofReal (δ ^ (-γ ^ 2)))
    let g : ℂ → ℝ≥0∞ := fun _ => ENNReal.ofReal (R ^ (-γ ^ 2))
    change (∫⁻ x, ((f + g) + (fun x => ∑' n : ℕ, gmcClippedDyadicIndicator γ R δ u n x)) x ∂μ.restrict O) = _
    simp only [Pi.add_apply]
    have hfg : AEMeasurable (fun x => f x + g x) (μ.restrict O) :=
      (hinner.add measurable_const).aemeasurable
    rw [lintegral_add_left' hfg, lintegral_add_left' hinner.aemeasurable]
    rw [lintegral_indicator_const Metric.isOpen_ball.measurableSet, lintegral_const,
      Measure.restrict_apply_univ]
    change _ = _
    rw [lintegral_tsum (fun n => (measurable_gmcClippedDyadicIndicator γ R δ u n).aemeasurable)]
    simp_rw [lintegral_gmcClippedDyadicIndicator]
  exact add_le_add (add_le_add (mul_le_mul' le_rfl (Measure.restrict_apply_le _ _)) le_rfl)
    (ENNReal.tsum_le_tsum (gmcClippedDyadicTerm_restrict_le μ O γ R δ u))

/-- The finite-cutoff starting range needs only the exact first moment, at every cutoff. -/
theorem regularizedGMC_subunit_moment_uniform
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ r q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (O : Set ℂ) (hO : MeasurableSet O) :
    gmcMassMoment P (regularizedGMC P Xc γ r) O q ≤ 1 + gmcReferenceMeasure O := by
  let _ := hX.1
  have hp (v : ℝ≥0∞) : v ^ q ≤ 1 + v := by
    by_cases hv : v ≤ 1
    · have h := ENNReal.rpow_le_rpow hv hq
      rw [ENNReal.one_rpow] at h
      exact h.trans (le_add_of_nonneg_right zero_le)
    · have h := ENNReal.rpow_le_rpow_of_exponent_le (le_of_not_ge hv) hq1
      rw [ENNReal.rpow_one] at h
      exact h.trans (le_add_of_nonneg_left zero_le)
  refine le_of_le_of_eq (lintegral_mono (fun ω => hp _)) ?_
  rw [lintegral_add_left' aemeasurable_const,
    lintegral_const, measure_univ, mul_one,
    regularizedGMC_lintegral_eq_reference P X hX Xc hXc γ r O hO]

/-- Fine-cutoff ball moments in the starting subunit range carry the exact sharp scaling
exponent. The rescaled cutoff is allowed to be coarse and uses only its proved first moment. -/
theorem regularizedGMC_local_subunit_ball_moment_scale_upper
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    {R s t : ℝ} (hR : 0 < R) (hRsmall : R ≤ 1 / 8) (hs : 0 < s) (hsR : s ≤ R)
    (hcut : Real.exp (-t) ≤ s) (z : ℂ) (hz : ‖z‖ ≤ R) :
    gmcMassMoment P (regularizedGMC P Xc γ t) (Metric.ball z s) q ≤
      ENNReal.ofReal ((s / R) ^ (2 * q + γ ^ 2 * q / 2 - γ ^ 2 * q ^ 2 / 2)) *
        (1 + gmcReferenceMeasure (Metric.ball 0 R)) := by
  exact (regularizedGMC_local_ball_moment_scale P X hX γ Xc hXc z hs hsR hR
    (by linarith) (by linarith) (by
      have hm := mul_le_mul_of_nonneg_right hcut (div_nonneg hR.le hs.le)
      conv at hm => rhs; equals R => field_simp
      linarith) (by linarith) q) ▸ mul_le_mul' le_rfl (regularizedGMC_subunit_moment_uniform P X hX Xc hXc γ
    _ q hq hq1 _ Metric.isOpen_ball.measurableSet)

/-- The dyadic coefficient is an exact geometric progression with exponent `xi-gamma²q`.
This is the scalar cancellation giving the sharp positive-moment threshold. -/
theorem gmc_dyadic_weight_scale_eq_geometric
    (γ q ξ R : ℝ) (hR : 0 < R) (n : ℕ) :
    gmcDyadicRadius R (n + 1) ^ (-γ ^ 2 * q) *
        (gmcDyadicRadius R n / R) ^ ξ =
      (R ^ (-γ ^ 2 * q) * 2 ^ (γ ^ 2 * q)) *
        (2 ^ (-(ξ - γ ^ 2 * q))) ^ n := by
  have hn : 0 < gmcDyadicRadius R n := by unfold gmcDyadicRadius; positivity
  have hlog (k : ℕ) : Real.log (gmcDyadicRadius R k) = Real.log R - k * Real.log 2 := by
    rw [gmcDyadicRadius, Real.log_div hR.ne' (by positivity), Real.log_pow]
  rw [Real.rpow_def_of_pos (by unfold gmcDyadicRadius; positivity),
    Real.rpow_def_of_pos (div_pos hn hR), Real.rpow_def_of_pos hR,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_natCast (2 ^ (-(ξ - γ ^ 2 * q))) n,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), hlog]
  conv_lhs => rhs; rhs; lhs; equals -n * Real.log 2 =>
    rw [Real.log_div hn.ne' hR.ne', hlog]
    ring
  rw [Nat.cast_add, Nat.cast_one, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- The actual active dyadic term is measurable on every finite-cutoff source space. -/
theorem measurable_regularizedGMC_clipped_dyadic_term
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ R t : ℝ) (u : ℂ) (n : ℕ) :
    Measurable (fun ω => gmcClippedDyadicTerm (regularizedGMC P Xc γ t ω)
      γ R (Real.exp (-t)) u n) := by
  unfold gmcClippedDyadicTerm
  split_ifs
  · exact measurable_const.mul ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
      (regularizedGMC_measurable P X hX Xc hXc γ t))
  · exact measurable_const

/-- Every active dyadic term in the starting induction range has the sharp geometric moment
bound. Inactive terms are zero, with no residual contribution at positive order. -/
theorem regularizedGMC_clipped_dyadic_subunit_moment_bound
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1)
    {R t : ℝ} (hR : 0 < R) (hRsmall : R ≤ 1 / 8)
    (u : ℂ) (hu : ‖u‖ ≤ R) (n : ℕ) :
    (∫⁻ ω, (gmcClippedDyadicTerm (regularizedGMC P Xc γ t ω)
      γ R (Real.exp (-t)) u n) ^ q ∂P) ≤
      ENNReal.ofReal (R ^ (-γ ^ 2 * q) * 2 ^ (γ ^ 2 * q)) *
        ENNReal.ofReal (2 ^ (-((2 * q + γ ^ 2 * q / 2 - γ ^ 2 * q ^ 2 / 2) - γ ^ 2 * q))) ^ n *
          (1 + gmcReferenceMeasure (Metric.ball 0 R)) := by
  by_cases ha : Real.exp (-t) ≤ gmcDyadicRadius R n
  · have regularizedGMC_active_dyadic_ball_subunit_bound :
        gmcMassMoment P (regularizedGMC P Xc γ t) (Metric.ball u (gmcDyadicRadius R n)) q ≤
          ENNReal.ofReal (((gmcDyadicRadius R n) / R) ^
            (2 * q + γ ^ 2 * q / 2 - γ ^ 2 * q ^ 2 / 2)) *
              (1 + gmcReferenceMeasure (Metric.ball 0 R)) := by
      exact regularizedGMC_local_subunit_ball_moment_scale_upper P X hX Xc hXc γ q hq.le hq1
        hR hRsmall (by unfold gmcDyadicRadius; positivity) (by
          apply (div_le_iff₀ (by positivity)).mpr
          exact le_of_eq_of_le (mul_one R).symm (mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) hR.le)) ha u hu
    have hn1 : 0 < gmcDyadicRadius R (n + 1) := by unfold gmcDyadicRadius; positivity
    conv_lhs => equals ENNReal.ofReal ((gmcDyadicRadius R (n + 1)) ^ (-γ ^ 2 * q)) *
      gmcMassMoment P (regularizedGMC P Xc γ t) (Metric.ball u (gmcDyadicRadius R n)) q =>
      simp only [gmcClippedDyadicTerm, ite_eq_left ha, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hn1 _), ← Real.rpow_mul hn1.le,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rfl
    have h := mul_le_mul' (le_refl (ENNReal.ofReal ((gmcDyadicRadius R (n + 1)) ^ (-γ ^ 2 * q))))
      (regularizedGMC_active_dyadic_ball_subunit_bound)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hn1.le _), gmc_dyadic_weight_scale_eq_geometric γ q
      (2 * q + γ ^ 2 * q / 2 - γ ^ 2 * q ^ 2 / 2) R hR n,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)] at h
    exact h
  · simp only [gmcClippedDyadicTerm, ite_eq_right ha, ENNReal.zero_rpow_of_pos hq, lintegral_zero]
    exact zero_le

/-- The dyadic ratio is strictly below one at precisely the subcritical next order. -/
theorem gmc_clipped_dyadic_ratio_lt_one
    (γ q : ℝ) (hγ : 0 < γ) (hq : 0 < q) (hcrit : q + 1 < 4 / γ ^ 2) :
    ENNReal.ofReal (2 ^ (-((2 * q + γ ^ 2 * q / 2 - γ ^ 2 * q ^ 2 / 2) - γ ^ 2 * q))) < 1 := by
  have hc := (lt_div_iff₀ (sq_pos_of_pos hγ)).mp hcrit
  exact ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
    conv_lhs => arg 1; equals q * (2 - γ ^ 2 * (q + 1) / 2) => ring
    refine neg_neg_of_pos (mul_pos hq ?_)
    nlinarith))

/-- The innermost cutoff disk has the same sharp exponent as the dyadic shells. Its
rescaled cutoff is coarse, but its subunit reference moment is already uniformly bounded. -/
theorem regularizedGMC_inner_clipped_subunit_moment_bound
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1)
    {R t : ℝ} (hR : 0 < R) (hRsmall : R ≤ 1 / 8) (hcut : 2 * Real.exp (-t) ≤ R)
    (u : ℂ) (hu : ‖u‖ ≤ R) :
    (∫⁻ ω, (ENNReal.ofReal ((Real.exp (-t)) ^ (-γ ^ 2)) *
      regularizedGMC P Xc γ t ω (Metric.ball u (2 * Real.exp (-t)))) ^ q ∂P) ≤
      ENNReal.ofReal (2 ^ (2 * q + γ ^ 2 * q / 2 - γ ^ 2 * q ^ 2 / 2) *
        R ^ (-(2 * q + γ ^ 2 * q / 2 - γ ^ 2 * q ^ 2 / 2)) *
          Real.exp (-t) ^ ((2 * q + γ ^ 2 * q / 2 - γ ^ 2 * q ^ 2 / 2) - γ ^ 2 * q)) *
        (1 + gmcReferenceMeasure (Metric.ball 0 R)) := by
  let δ := Real.exp (-t)
  let ξ := 2 * q + γ ^ 2 * q / 2 - γ ^ 2 * q ^ 2 / 2
  have hδ : 0 < δ := Real.exp_pos _
  have he : (∫⁻ ω, (ENNReal.ofReal (δ ^ (-γ ^ 2)) *
      regularizedGMC P Xc γ t ω (Metric.ball u (2 * δ))) ^ q ∂P) =
      ENNReal.ofReal (δ ^ (-γ ^ 2 * q)) *
        gmcMassMoment P (regularizedGMC P Xc γ t) (Metric.ball u (2 * δ)) q := by
    simp only [ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hδ _), ← Real.rpow_mul hδ.le,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rfl
  rw [he]
  have h := mul_le_mul' (le_refl (ENNReal.ofReal (δ ^ (-γ ^ 2 * q)))) (regularizedGMC_local_subunit_ball_moment_scale_upper P X hX Xc hXc γ q hq.le hq1
    hR hRsmall (mul_pos (by norm_num) hδ) hcut (by linarith) u hu)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _), show δ ^ (-γ ^ 2 * q) * ((2 * δ) / R) ^ ξ =
      2 ^ ξ * R ^ (-ξ) * δ ^ (ξ - γ ^ 2 * q) by
    rw [Real.div_rpow (by positivity) hR.le, Real.mul_rpow (by norm_num) hδ.le,
      div_eq_mul_inv, ← Real.rpow_neg hR.le, sub_eq_add_neg, Real.rpow_add hδ]
    ring_nf] at h
  exact h

/-!
# The first sharp positive-moment induction step

The finite-cutoff root identity is assembled with the inner cutoff disk, the bounded
outer mass, and the geometric dyadic sum. All constants are independent of the root
and cutoff. The input at order `p-1` in this first step is the proved first moment.
-/

/-- The exact polynomial exponent at the order used inside the rooted mass. -/
def gmcRootOrderExponent (γ q : ℝ) : ℝ :=
  2 * q + γ ^ 2 * q / 2 - γ ^ 2 * q ^ 2 / 2

/-- The sharp exponent remaining after the singular covariance insertion. -/
def gmcRootAnnularExponent (γ q : ℝ) : ℝ := gmcRootOrderExponent γ q - γ ^ 2 * q

/-- The root annular exponent is strictly positive at the next subcritical order. -/
theorem gmcRootAnnularExponent_pos
    (γ q : ℝ) (hγ : 0 < γ) (hq : 0 < q) (hcrit : q + 1 < 4 / γ ^ 2) :
    0 < gmcRootAnnularExponent γ q := by
  have hc := (lt_div_iff₀ (sq_pos_of_pos hγ)).mp hcrit
  have hp : 0 < 2 - γ ^ 2 * (q + 1) / 2 := by nlinarith
  rw [show gmcRootAnnularExponent γ q = q * (2 - γ ^ 2 * (q + 1) / 2) by
    unfold gmcRootAnnularExponent gmcRootOrderExponent
    ring]
  positivity

/-- One finite reference first-moment constant for the entire dyadic calculation. -/
def gmcRootSubunitReference (R : ℝ) : ℝ≥0∞ :=
  1 + gmcReferenceMeasure (Metric.ball (0 : ℂ) R)

/-- Explicit innermost-disk comparison constant after discarding only a bounded positive
power of the cutoff radius. -/
def gmcRootInnerConstant (γ q R : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ (gmcRootOrderExponent γ q) * R ^ (-gmcRootOrderExponent γ q))

/-- Explicit geometric-series comparison constant for the active dyadic scales. -/
def gmcRootDyadicConstant (γ q R : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (R ^ (-γ ^ 2 * q) * (2 : ℝ) ^ (γ ^ 2 * q)) *
    (1 - ENNReal.ofReal ((2 : ℝ) ^ (-gmcRootAnnularExponent γ q)))⁻¹

/-- The complete clipped-mass moment constant includes all three source pieces. -/
def gmcRootClippedConstant (γ q R : ℝ) : ℝ≥0∞ :=
  (gmcRootInnerConstant γ q R + ENNReal.ofReal (R ^ (-γ ^ 2 * q)) +
    gmcRootDyadicConstant γ q R) * gmcRootSubunitReference R

/-- The reference factor is finite on every spatial radius. -/
theorem gmcRootSubunitReference_lt_top (R : ℝ) : gmcRootSubunitReference R < ∞ := by
  let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
  exact ENNReal.add_lt_top.mpr ⟨by simp, measure_lt_top _ _⟩

/-- Thus the complete clipped-mass constant is finite before applying the root identity. -/
theorem gmcRootClippedConstant_lt_top
    (γ q R : ℝ) (hγ : 0 < γ) (hq : 0 < q) (hcrit : q + 1 < 4 / γ ^ 2) :
    gmcRootClippedConstant γ q R < ∞ := by
  exact ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩,
      (by
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr (by
              intro h
              exact (not_le_of_gt (gmc_clipped_dyadic_ratio_lt_one γ q hγ hq hcrit)) (tsub_eq_zero_iff_le.mp h)))))⟩) (gmcRootSubunitReference_lt_top R)

/-- The active dyadic sum has a single moment constant independent of cutoff and root. -/
theorem regularizedGMC_root_dyadic_moment_uniform
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1)
    {R t : ℝ} (hR : 0 < R) (hRsmall : R ≤ 1 / 8) (u : ℂ) (hu : ‖u‖ ≤ R) :
    (∫⁻ ω, (∑' n : ℕ, gmcClippedDyadicTerm (regularizedGMC P Xc γ t ω)
      γ R (Real.exp (-t)) u n) ^ q ∂P) ≤
        gmcRootDyadicConstant γ q R * gmcRootSubunitReference R := by
  have hm (n : ℕ) : AEMeasurable (fun ω =>
      (gmcClippedDyadicTerm (regularizedGMC P Xc γ t ω) γ R (Real.exp (-t)) u n) ^ q) P :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
      (measurable_regularizedGMC_clipped_dyadic_term P X hX Xc hXc γ R t u n).aemeasurable
  calc
    _ ≤ ∫⁻ ω, ∑' n : ℕ, (gmcClippedDyadicTerm (regularizedGMC P Xc γ t ω)
        γ R (Real.exp (-t)) u n) ^ q ∂P := by
      apply lintegral_mono
      intro ω
      exact ennreal_rpow_tsum_le_tsum_rpow _ hq hq1
    _ = ∑' n : ℕ, ∫⁻ ω, (gmcClippedDyadicTerm (regularizedGMC P Xc γ t ω)
        γ R (Real.exp (-t)) u n) ^ q ∂P := lintegral_tsum hm
  /- The explicit common geometric bound for the sum of active moments. All dependence on
cutoff and root has disappeared, before any limiting GMC argument is used. -/
  have h := ENNReal.tsum_le_tsum (fun n =>
    regularizedGMC_clipped_dyadic_subunit_moment_bound P X hX Xc hXc γ q hq hq1
      (t := t) hR hRsmall u hu n)
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_geometric] at h
  exact h

/-- The complete clipped insertion has the common bound obtained from all three actual pieces. -/
theorem regularizedGMC_root_clipped_moment_uniform
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ q : ℝ) (hγ : 0 < γ) (hq : 0 < q) (hq1 : q ≤ 1) (hcrit : q + 1 < 4 / γ ^ 2)
    {R t : ℝ} (hR : 0 < R) (hRsmall : R ≤ 1 / 8) (hcut : 2 * Real.exp (-t) ≤ R)
    (u : ℂ) (hu : ‖u‖ ≤ R) :
    (∫⁻ ω, (∫⁻ x in Metric.ball (0 : ℂ) R,
      ENNReal.ofReal ((max ‖x - u‖ (Real.exp (-t))) ^ (-γ ^ 2))
        ∂regularizedGMC P Xc γ t ω) ^ q ∂P) ≤ gmcRootClippedConstant γ q R := by
  /- The inner cutoff disk has a single moment constant independent of cutoff and root. -/
  have regularizedGMC_root_inner_moment_uniform :
      (∫⁻ ω, (ENNReal.ofReal ((Real.exp (-t)) ^ (-γ ^ 2)) *
        regularizedGMC P Xc γ t ω (Metric.ball u (2 * Real.exp (-t)))) ^ q ∂P) ≤
          gmcRootInnerConstant γ q R * gmcRootSubunitReference R := by
    have h := regularizedGMC_inner_clipped_subunit_moment_bound P X hX Xc hXc γ q hq hq1
      hR hRsmall hcut u hu
    have hp :=
      Real.rpow_le_one (Real.exp_nonneg _) (by linarith)
        (gmcRootAnnularExponent_pos γ q hγ hq hcrit).le
    refine h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    bound
  let I : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal ((Real.exp (-t)) ^ (-γ ^ 2)) *
    regularizedGMC P Xc γ t ω (Metric.ball u (2 * Real.exp (-t)))
  let O : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (R ^ (-γ ^ 2)) *
    regularizedGMC P Xc γ t ω (Metric.ball 0 R)
  let S : Ω → ℝ≥0∞ := fun ω => ∑' n : ℕ,
    gmcClippedDyadicTerm (regularizedGMC P Xc γ t ω) γ R (Real.exp (-t)) u n
  have hI : Measurable (fun ω => (I ω) ^ q) :=
    ENNReal.continuous_rpow_const.measurable.comp (measurable_const.mul
      ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
        (regularizedGMC_measurable P X hX Xc hXc γ t)))
  have hO : Measurable (fun ω => (O ω) ^ q) :=
    ENNReal.continuous_rpow_const.measurable.comp (measurable_const.mul
      ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
        (regularizedGMC_measurable P X hX Xc hXc γ t)))
  have hb : (∫⁻ ω, O ω ^ q ∂P) ≤
      ENNReal.ofReal (R ^ (-γ ^ 2 * q)) * gmcRootSubunitReference R := by
    simp only [O, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hR _), ← Real.rpow_mul hR.le,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl (regularizedGMC_subunit_moment_uniform P X hX Xc hXc γ t q
      hq.le hq1 _ Metric.isOpen_ball.measurableSet)
  calc
    _ ≤ ∫⁻ ω, (I ω) ^ q + (O ω) ^ q + (S ω) ^ q ∂P := by
      apply lintegral_mono
      intro ω
      exact (ENNReal.rpow_le_rpow (gmc_clipped_mass_le_dyadic
        _ γ R _ hR (Real.exp_pos _) u
          _) hq.le).trans ((ENNReal.rpow_add_le_add_rpow _ _ hq.le hq1).trans
        (add_le_add (ENNReal.rpow_add_le_add_rpow _ _ hq.le hq1) le_rfl))
    _ = (∫⁻ ω, I ω ^ q ∂P) + (∫⁻ ω, O ω ^ q ∂P) + (∫⁻ ω, S ω ^ q ∂P) := by
      have hIO : AEMeasurable (fun ω => I ω ^ q + O ω ^ q) P := (hI.add hO).aemeasurable
      rw [lintegral_add_left' hIO, lintegral_add_left' hI.aemeasurable]
    _ ≤ (gmcRootInnerConstant γ q R * gmcRootSubunitReference R) +
        (ENNReal.ofReal (R ^ (-γ ^ 2 * q)) * gmcRootSubunitReference R) +
          (gmcRootDyadicConstant γ q R * gmcRootSubunitReference R) :=
      add_le_add (add_le_add (regularizedGMC_root_inner_moment_uniform) hb)
          (regularizedGMC_root_dyadic_moment_uniform P X hX Xc hXc γ q hq hq1 hR hRsmall u hu)
    _ = _ := by unfold gmcRootClippedConstant; ring

/-- Applying the proved finite-cutoff root identity closes the fine-cutoff reference moments
for every `1<p<=2` in the strict subcritical range. No higher-moment premise is supplied. -/
theorem regularizedGMC_reference_positive_moment_fine_upto_two
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ p : ℝ) (hγ : 0 < γ) (hp : 1 < p) (hp2 : p ≤ 2) (hcrit : p < 4 / γ ^ 2)
    {R t : ℝ} (hR : 0 < R) (hRsmall : R ≤ 1 / 8) (ht : 0 ≤ t)
    (hcut : 2 * Real.exp (-t) ≤ R) :
    gmcMassMoment P (regularizedGMC P Xc γ t) (Metric.ball 0 R) p ≤
      ENNReal.ofReal (Real.exp (γ ^ 2 * gmcCircleChartRemainder R * (p - 1))) *
        (gmcRootClippedConstant γ (p - 1) R * gmcReferenceMeasure (Metric.ball 0 R)) := by
  have hchart : ∀ x ∈ Metric.ball (0 : ℂ) R, ‖x‖ ≤ R := by
    intro x hx
    exact (show ‖x‖ < R by simpa using hx).le
  have h := regularizedGMC_positive_moment_le_clipped P X hX Xc hXc γ R t p hR.le ht hp
    (Metric.ball 0 R) Metric.isOpen_ball.measurableSet hchart
  change gmcMassMoment P _ _ p ≤ _ at h
  refine h.trans (mul_le_mul' le_rfl ?_)
  calc
    _ ≤ ∫⁻ _u in Metric.ball (0 : ℂ) R, gmcRootClippedConstant γ (p - 1) R ∂gmcReferenceMeasure := by
      apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
      intro u hu
      exact regularizedGMC_root_clipped_moment_uniform P X hX Xc hXc γ _ hγ (by linarith) (by linarith) (by linarith)
        hR hRsmall hcut u (hchart u hu)
    _ = _ := by simp

/-- The continuous ball approximants have integral no larger than the actual open-ball mass. -/
theorem gmc_ball_approx_ofReal_integral_le_mass
    (μ : Measure ℂ) [IsFiniteMeasure μ] (z : ℂ) (R : ℝ) (n : ℕ) :
    ENNReal.ofReal (∫ x, openBallApprox z R n x ∂μ) ≤ μ (Metric.ball z R) := by
  have hnonneg (x : ℂ) := (openBallApproxFun_bounds z R n x).1
  have hpoint (x : ℂ) : ENNReal.ofReal (openBallApprox z R n x) ≤
      (Metric.ball z R).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    by_cases hx : x ∈ Metric.ball z R
    · rw [Set.indicator_of_mem hx]
      exact ENNReal.ofReal_le_one.mpr (openBallApproxFun_bounds z R n x).2
    · change ENNReal.ofReal (max 0 _) ≤ _
      rw [max_eq_left ((min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (sub_nonpos.mpr (le_of_not_gt (by simpa [Metric.mem_ball, dist_eq_norm] using hx))))), ENNReal.ofReal_zero]
      exact zero_le
  rw [ofReal_integral_eq_lintegral_ofReal ((openBallApprox z R n).integrable (μ := μ)) (ae_of_all μ hnonneg)]
  have h := lintegral_mono (μ := μ) hpoint
  rwa [lintegral_indicator_const Metric.isOpen_ball.measurableSet, one_mul] at h

end DOZZ.Proofs
