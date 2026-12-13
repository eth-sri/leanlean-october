/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Moments.InversionReference
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped Distributions _root_.ENNReal _root_.NNReal

/-! Local test-integral representations needed to transfer exact scaling from circle fields to the
regularized GMC measures `DOZZ.regularizedGMC`. -/

/-- On a chart contained in the unit disk, compactly supported cutoff GMC test integrals are
exactly the corresponding Wick integrals against planar volume. -/
theorem regularizedGMC_test_integral_eq_local_wick
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ r : ℝ) (K : Set ℂ) (hK : MeasurableSet K)
    (hK_unit : ∀ x ∈ K, ‖x‖ ≤ 1) (f : ℂ → ℝ) (hf : Measurable f)
    (hf_zero : ∀ x, x ∉ K → f x = 0) (ω : Ω) :
    (∫ x, f x ∂regularizedGMC P Xc γ r ω) =
      ∫ x in K, f x * Real.exp (γ * Xc ω x r - γ ^ 2 / 2 *
        gaussianVariance P (fun ω' => Xc ω' x r)) ∂volume := by
  have _ := hf
  let : IsProbabilityMeasure P := hX.1
  let V : ℂ → ℝ := fun x => ∫ ω', Xc ω' x r ^ 2 ∂P
  let D : Ω × ℂ → ℝ≥0∞ := fun p => ENNReal.ofReal
    (Real.exp (γ * Xc p.1 p.2 r - γ ^ 2 / 2 * V p.2) * normPlus p.2 ^ (-4 : ℝ))
  have hVarEq (x : ℂ) : gaussianVariance P (fun ω' => Xc ω' x r) = V x := by
    simp [V, gaussianVariance, gaussianCovariance, pow_two]
  have hV : Measurable V := by
    convert circleAverage_variance_measurable (P := P) Xc hXc.1 r using 1
    funext x
    exact (hVarEq x).symm
  have hfield := hXc.1 r
  have hnorm : Measurable normPlus := by
    exact measurable_const.max measurable_norm
  have hD : Measurable D := by
    fun_prop
  have hDω : Measurable (fun x => D (ω, x)) := hD.comp
    (measurable_const.prodMk measurable_id)
  have hfactor : ∀ x, (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * V x) *
      normPlus x ^ (-4 : ℝ)) * f x =
        f x * Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * V x) := by
    intro x
    by_cases hx : x ∈ K
    · unfold normPlus
      rw [max_eq_left (hK_unit x hx)]
      ring
    · simp [hf_zero x hx]
  have hVarPoint (x : ℂ) : f x * Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * V x) =
      f x * Real.exp (γ * Xc ω x r - γ ^ 2 / 2 *
        gaussianVariance P (fun ω' => Xc ω' x r)) := by
    rw [← hVarEq x]
  conv_lhs => equals ∫ x, (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * V x) *
    normPlus x ^ (-4 : ℝ)) * f x ∂volume =>
    rw [regularizedGMC, integral_withDensity_eq_integral_toReal_smul hDω (by
      filter_upwards [] with x
      exact ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [] with x
    have hnormpos : 0 < normPlus x := by
      exact lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  trans ∫ x, f x * Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * V x) ∂volume
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall hfactor
  rw [← (integral_restrict_eq_integral_of_zero_on_compl volume K hK _ (by
    grind)).symm]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall hVarPoint

/-- Compactly supported cutoff tests are measurable random variables. This is needed to pass the
finite-cutoff scaling law to limits specified by `IsGMCOf`. -/
theorem regularizedGMC_test_integral_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ r : ℝ) (K : Set ℂ) (hK : MeasurableSet K)
    (hK_unit : ∀ x ∈ K, ‖x‖ ≤ 1) (f : ℂ → ℝ) (hf : Measurable f)
    (hf_zero : ∀ x, x ∉ K → f x = 0) :
    AEMeasurable (fun ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω) P := by
  classical
  let : IsProbabilityMeasure P := hX.1
  have hvar :=
    circleAverage_variance_measurable (P := P) Xc hXc.1 r
  let H : Ω × ℂ → ℝ := fun p => f p.2 * Real.exp
    (γ * Xc p.1 p.2 r - γ ^ 2 / 2 * gaussianVariance P (fun ω => Xc ω p.2 r))
  have hH : Measurable H := (hf.comp measurable_snd).mul <| Real.measurable_exp.comp
    ((measurable_const.mul (hXc.1 r)).sub (measurable_const.mul (hvar.comp measurable_snd)))
  let G : Ω × ℂ → ℝ := fun p => if p.2 ∈ K then H p else 0
  have hGsection (ω : Ω) : (fun x => G (ω, x)) =
      K.indicator (fun x => H (ω, x)) := by
    funext x
    by_cases hx : x ∈ K <;> simp [G, hx]
  have hfun : (fun ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω) =
      (fun ω => ∫ x, G (ω, x) ∂volume) := by
    funext ω
    rw [regularizedGMC_test_integral_eq_local_wick P X hX Xc hXc γ r K hK
          hK_unit f hf hf_zero ω,
      hGsection ω]
    exact (integral_indicator hK).symm
  exact hfun ▸ (Measurable.ite (hK.preimage measurable_snd) hH measurable_const).stronglyMeasurable.integral_prod_right'.measurable.aemeasurable

/-- A disk-normalized spatial average multiplied by the disk area is the unnormalized planar
integral. -/
theorem localBallProbability_integral_mul_area
    {R : ℝ} (hR : 0 < R)
    (f : ℂ → ℝ) :
    (∫ x in Metric.closedBall 0 R, f x ∂volume) =
      (ENNReal.ofReal R ^ 2 * NNReal.pi).toReal *
        ∫ x : {z : ℂ // z ∈ Metric.closedBall 0 R}, f x.1
          ∂localBallProbability R := by
  let S := {z : ℂ // z ∈ Metric.closedBall 0 R}
  let : MeasureSpace S := Measure.Subtype.measureSpace
  let m : ℝ≥0∞ := (volume : Measure S) Set.univ
  have hm : m = ENNReal.ofReal R ^ 2 * NNReal.pi := by
    dsimp [m, S]
    rw [Measure.Subtype.volume_univ
      Metric.isClosed_closedBall.measurableSet.nullMeasurableSet, Complex.volume_closedBall]
  have hcancel : m.toReal * (m⁻¹).toReal = 1 := by
    rw [← ENNReal.toReal_mul, ENNReal.mul_inv_cancel (by
      rw [hm]
      exact ne_of_gt (ENNReal.mul_pos (pow_ne_zero 2 (ENNReal.ofReal_ne_zero_iff.mpr hR)) (by
        simpa using ne_of_gt NNReal.pi_pos))) (by
      exact hm ▸ ENNReal.mul_ne_top (by simp) (by simp))]
    simp
  refine Eq.trans (integral_subtype Metric.isClosed_closedBall.measurableSet f).symm ?_
  rw [← hm, show (∫ x : S, f x.1 ∂localBallProbability R) =
    (m⁻¹).toReal * ∫ x : S, f x.1 ∂(volume : Measure S) by
    rw [localBallProbability, integral_smul_measure, smul_eq_mul]]
  grind

/-- The regularized measures `DOZZ.regularizedGMC` obey exact affine scaling on compactly supported
chart tests at matching cutoffs. The scalar is independent and has the Gaussian law dictated by the
kernel constant. -/
theorem regularizedGMC_affine_cutoff_test_vector_law
    {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ : ℝ) {a : ℂ} {c R r : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hR : 0 < R)
    (hsourceCut : ∀ x : {z : ℂ // z ∈ Metric.closedBall 0 R},
      ‖x.1‖ + Real.exp (-r) ≤ 1)
    (htargetCut : ∀ x : {z : ℂ // z ∈ Metric.closedBall 0 R},
      ‖a + c • x.1‖ + Real.exp (-(r - Real.log c)) ≤ 1)
    (hsourceUnit : ∀ x ∈ Metric.closedBall (0 : ℂ) R, ‖x‖ ≤ 1)
    (htargetUnit : ∀ x ∈ Metric.closedBall a (c * R), ‖x‖ ≤ 1)
    (f : Fin m → BoundedContinuousFunction ℂ ℝ)
    (hf_nonneg : ∀ j x, 0 ≤ f j x)
    (hf_support : ∀ j, tsupport (f j : ℂ → ℝ) ⊆ Metric.closedBall a (c * R)) :
    Measure.map (fun ω j => ∫ x, f j x ∂regularizedGMC P Xc γ (r - Real.log c) ω) P =
      Measure.map (fun p : Ω × ℝ => fun j => c ^ 2 *
        Real.exp (γ * p.2 - γ ^ 2 / 2 * (-Real.log c)) *
          ∫ x, f j (a + c • x) ∂regularizedGMC P Xc γ r p.1)
        (P.prod (gaussianReal 0 ⟨-Real.log c,
          neg_nonneg.mpr (Real.log_nonpos (le_of_lt hc) hc1)⟩)) := by
  classical
  let S := {z : ℂ // z ∈ Metric.closedBall (0 : ℂ) R}
  let : MeasureSpace S := Measure.Subtype.measureSpace
  let ν : Measure S := localBallProbability R
  have hν : IsProbabilityMeasure ν := by
    exact localBallProbability_isProbability hR
  let : IsProbabilityMeasure ν := hν
  let : IsProbabilityMeasure P := hX.1
  let σ := -Real.log c
  let G := gaussianReal 0 ⟨σ,
    neg_nonneg.mpr (Real.log_nonpos (le_of_lt hc) hc1)⟩
  let : IsProbabilityMeasure G := by
    simpa [G, σ] using (ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0
      ⟨-Real.log c, neg_nonneg.mpr (Real.log_nonpos (le_of_lt hc) hc1)⟩)
  let : IsProbabilityMeasure (P.prod G) := inferInstance
  let z : S → ℂ := (·.1)
  let weight : Fin m → S → ℝ := fun j x => f j (a + c • x.1)
  let varianceBase : S → ℝ≥0 := fun x =>
    (gaussianVariance P (fun ω => Xc ω x.1 r)).toNNReal
  let varianceTotal : S → ℝ≥0 := fun x =>
    (gaussianVariance P (fun ω => Xc ω (a + c • x.1) (r - Real.log c))).toNNReal
  let targetWick : Ω → Fin m → ℝ := fun ω j =>
    ∫ x, weight j x * Real.exp (γ * Xc ω (a + c • x.1) (r - Real.log c) -
      γ ^ 2 / 2 * varianceTotal x) ∂ν
  let baseWick : Ω → Fin m → ℝ := fun ω j =>
    ∫ x, weight j x * Real.exp (γ * Xc ω x.1 r -
      γ ^ 2 / 2 * varianceBase x) ∂ν
  let factor : Ω × ℝ → ℝ := fun p => Real.exp (γ * p.2 - γ ^ 2 / 2 * σ)
  let area := (ENNReal.ofReal R ^ 2 * NNReal.pi).toReal
  let k := c ^ 2 * area
  let A : (Fin m → ℝ) → Fin m → ℝ := fun v j => k * v j
  let targetVector : Ω → Fin m → ℝ := fun ω j =>
    ∫ x, f j x ∂regularizedGMC P Xc γ (r - Real.log c) ω
  let baseVector : Ω → Fin m → ℝ := fun ω j =>
    ∫ x, f j (a + c • x) ∂regularizedGMC P Xc γ r ω
  have himage : (a + c • ·) '' Metric.closedBall 0 R =
      Metric.closedBall a (c * R) := complex_affine_image_closedBall hc
  have hmapInj : Function.Injective (a + c • ·) := by
    intro x y hxy
    exact (smul_right_injective ℂ hc.ne') (add_left_cancel hxy)
  have hfzeroTarget (j : Fin m) :=
    boundedContinuousFunction_eq_zero_off_tsupport_subset _
      _ (hf_support j)
  have hfzeroBase (j : Fin m) : ∀ x, x ∉ Metric.closedBall 0 R →
      f j (a + c • x) = 0 := by
    intro x hx
    apply hfzeroTarget j
    intro hy
    have hy' : a + c • x ∈ (a + c • ·) ''
        Metric.closedBall 0 R := by exact himage ▸ hy
    obtain ⟨y, hyball, hyEq⟩ := hy'
    exact hx ((hmapInj (by exact hyEq.symm)) ▸ hyball)
  have hweightMeas : ∀ j, Measurable (weight j) := by
    intro j
    fun_prop
  have hvarBaseMeas : Measurable varianceBase := by
    exact (measurable_real_toNNReal.comp
      (circleAverage_variance_measurable Xc hXc.1 r)).comp
        measurable_subtype_coe
  have hvarTotalMeas := (measurable_real_toNNReal.comp
      (circleAverage_variance_measurable (P := P) Xc hXc.1 (r - Real.log c))).comp
        (by fun_prop : Measurable (fun x : S => a + c • x.1))
  have hfieldBase :=
    (hXc.1 r).comp (by
      dsimp [S]
      fun_prop : Measurable (fun p : Ω × S => (p.1, p.2.1)))
  have hfieldTotal : Measurable (fun p : Ω × S =>
      Xc p.1 (a + c • p.2.1) (r - Real.log c)) :=
    (hXc.1 (r - Real.log c)).comp (by
      dsimp [S]
      fun_prop : Measurable (fun p : Ω × S => (p.1, a + c • p.2.1)))
  have hvarianceBaseReal : Measurable (fun p : Ω × S =>
      (varianceBase p.2 : ℝ)) :=
    measurable_coe_nnreal_real.comp (hvarBaseMeas.comp measurable_snd)
  have hwickBaseMeas : Measurable (fun p : Ω × S => Real.exp
      (γ * Xc p.1 p.2.1 r - γ ^ 2 / 2 * (varianceBase p.2 : ℝ))) := by
    exact Real.measurable_exp.comp
      ((measurable_const.mul hfieldBase).sub (measurable_const.mul hvarianceBaseReal))
  have hwickTotalMeas : Measurable (fun p : Ω × S => Real.exp
      (γ * Xc p.1 (a + c • p.2.1) (r - Real.log c) -
        γ ^ 2 / 2 * (varianceTotal p.2 : ℝ))) := by
    exact Real.measurable_exp.comp
      ((measurable_const.mul hfieldTotal).sub (measurable_const.mul (measurable_coe_nnreal_real.comp (hvarTotalMeas.comp measurable_snd))))
  have htargetMeas : Measurable targetWick := by
    apply measurable_pi_iff.2
    intro j
    have hIntMeas : Measurable (fun p : Ω × S => weight j p.2 * Real.exp
        (γ * Xc p.1 (a + c • p.2.1) (r - Real.log c) -
          γ ^ 2 / 2 * (varianceTotal p.2 : ℝ))) := by
      fun_prop
    exact hIntMeas.stronglyMeasurable.integral_prod_right'.measurable
  have hbaseMeas : Measurable baseWick := by
    apply measurable_pi_iff.2
    intro j
    have hIntMeas : Measurable (fun p : Ω × S => weight j p.2 * Real.exp
        (γ * Xc p.1 p.2.1 r - γ ^ 2 / 2 * (varianceBase p.2 : ℝ))) := by
      fun_prop
    exact hIntMeas.stronglyMeasurable.integral_prod_right'.measurable
  have hAmeas : Measurable A := by
    fun_prop
  have hshiftMeas : Measurable (fun p : Ω × ℝ => fun j => factor p * baseWick p.1 j) := by
    fun_prop
  have hbaseVar (x : S) : (varianceBase x : ℝ) =
      gaussianVariance P (fun ω => Xc ω x.1 r) := Real.coe_toNNReal _
      (circleAverage_gaussian_law_and_variance_nonneg P X hX Xc hXc x.1 r).2
  have htotalVar (x : S) := Real.coe_toNNReal _ (circleAverage_gaussian_law_and_variance_nonneg
      P X hX Xc hXc (a + c • x.1) (r - Real.log c)).2
  have hwick := circleAverage_affine_scaled_wick_integral_law X Xc hX hXc ν
    (a := a) (c := c) (r := r) (γ := γ) hc hc1 z (by
      exact measurable_subtype_coe)
    hsourceCut htargetCut weight hweightMeas
    (by
      intro j x
      exact hf_nonneg j _) (by
      intro j
      have hbound : ∀ x, ‖weight j x‖ ≤ ‖f j‖ := by
        intro x
        exact (f j).norm_coe_le_norm _
      refine (integrable_const ‖f j‖).mono' (hweightMeas j).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall hbound)
  have htargetPoint (ω : Ω) (j : Fin m) : targetVector ω j = A (targetWick ω) j := by
    have hlocal := regularizedGMC_test_integral_eq_local_wick P X hX Xc hXc γ
      (r - Real.log c) (Metric.closedBall a (c * R))
      Metric.isClosed_closedBall.measurableSet (htargetUnit) (f j)
      (f j).continuous.measurable (hfzeroTarget j) ω
    let g : ℂ → ℝ := fun y => f j y * Real.exp
      (γ * Xc ω y (r - Real.log c) - γ ^ 2 / 2 *
        gaussianVariance P (fun ω' => Xc ω' y (r - Real.log c)))
    have hg : Measurable g := by
      exact (f j).continuous.measurable.mul <| Real.measurable_exp.comp
        ((measurable_const.mul ((hXc.1 (r - Real.log c)).comp (measurable_const.prodMk measurable_id))).sub (measurable_const.mul (circleAverage_variance_measurable (P := P) Xc hXc.1 (r - Real.log c))))
    have hnormed := localBallProbability_integral_mul_area hR
      (fun x => f j (a + c • x) * Real.exp
        (γ * Xc ω (a + c • x) (r - Real.log c) - γ ^ 2 / 2 *
          gaussianVariance P (fun ω' => Xc ω' (a + c • x) (r - Real.log c))))
    have hwickEq : (∫ x : S, weight j x * Real.exp
        (γ * Xc ω (a + c • x.1) (r - Real.log c) -
          γ ^ 2 / 2 * varianceTotal x) ∂ν) = targetWick ω j := by
      rfl
    have hrawWickEq : (∫ x : S, f j (a + c • x.1) * Real.exp
        (γ * Xc ω (a + c • x.1) (r - Real.log c) - γ ^ 2 / 2 *
          gaussianVariance P (fun ω' => Xc ω' (a + c • x.1) (r - Real.log c))) ∂ν) =
        targetWick ω j := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        dsimp [targetWick, weight]
        erw [← htotalVar x]
    have hjac : |(c ^ 2)⁻¹|⁻¹ = c ^ 2 := by
      rw [abs_of_pos (inv_pos.mpr (sq_pos_of_ne_zero hc.ne'))]
      field_simp
    conv_lhs => unfold targetVector
    rw [hlocal]
    exact (calc
      (∫ y in Metric.closedBall a (c * R), f j y * Real.exp
          (γ * Xc ω y (r - Real.log c) - γ ^ 2 / 2 *
            gaussianVariance P (fun ω' => Xc ω' y (r - Real.log c))) ∂volume) =
        c ^ 2 * (∫ x in Metric.closedBall (0 : ℂ) R, f j (a + c • x) * Real.exp
          (γ * Xc ω (a + c • x) (r - Real.log c) - γ ^ 2 / 2 *
            gaussianVariance P (fun ω' => Xc ω' (a + c • x) (r - Real.log c))) ∂volume) := by
              rw [← himage]
              simpa [hjac, g] using complex_integral_affine_restrict hc.ne' _
                (by exact himage ▸ Metric.isClosed_closedBall.measurableSet) g hg
      _ = c ^ 2 * (area * targetWick ω j) := by
            rw [hnormed, hrawWickEq]
      _ = A (targetWick ω) j := by
            ring
    )
  have hbasePoint (ω : Ω) (j : Fin m) : baseVector ω j = area * baseWick ω j := by
    conv_lhs => unfold baseVector
    rw [regularizedGMC_test_integral_eq_local_wick P X hX Xc hXc γ r
      (Metric.closedBall (0 : ℂ) R) Metric.isClosed_closedBall.measurableSet
      (hsourceUnit) (fun x => f j (a + c • x)) (by fun_prop) (hfzeroBase j) ω]
    exact (calc
      (∫ x in Metric.closedBall (0 : ℂ) R, f j (a + c • x) * Real.exp
          (γ * Xc ω x r - γ ^ 2 / 2 *
            gaussianVariance P (fun ω' => Xc ω' x r)) ∂volume) =
        area * baseWick ω j := by rw [localBallProbability_integral_mul_area hR
                                    _, show (∫ x : S, f j (a + c • x.1) * Real.exp
                                      (γ * Xc ω x.1 r - γ ^ 2 / 2 *
                                        gaussianVariance P (fun ω' => Xc ω' x.1 r)) ∂ν) = baseWick ω j by
                                    apply integral_congr_ae
                                    exact Filter.Eventually.of_forall fun x => by
                                      dsimp [baseWick, weight]
                                      rw [← hbaseVar x]]
    )
  have hshiftPoint : ∀ p : Ω × ℝ,
      A (factor p * baseWick p.1 ·) =
        (c ^ 2 * factor p * baseVector p.1 ·) := by
    intro p
    funext j
    rw [hbasePoint p.1 j]
    ring
  have hshift : (fun p => A (factor p * baseWick p.1 ·)) =
        (fun p => (c ^ 2 * Real.exp (γ * p.2 - γ ^ 2 / 2 * (-Real.log c)) *
          baseVector p.1 ·)) := by
    funext p j
    rw [hshiftPoint p]
  change Measure.map targetVector P =
    Measure.map (fun p => (c ^ 2 * Real.exp (γ * p.2 - γ ^ 2 / 2 * (-Real.log c)) * baseVector p.1 ·))
      (P.prod G)
  rw [show targetVector = fun ω => A (targetWick ω) by
    funext ω j
    exact htargetPoint ω j]
  erw [← (Measure.map_map hAmeas htargetMeas)]
  rw [show Measure.map targetWick P = Measure.map
    (fun p : Ω × ℝ => fun j => factor p * baseWick p.1 j) (P.prod G) by
    assumption]
  rw [(Measure.map_map hAmeas hshiftMeas)]
  unfold Function.comp
  rw [hshift]

/-! Exact affine scaling of arbitrary `IsGMCOf` limits on a compact logarithmic chart. -/

/-- The exact-scale identity for arbitrary `IsGMCOf` versions, expressed jointly on finite
families of nonnegative compactly supported tests. The independent Gaussian comes from the
constant shift in the logarithmic covariance, and the affine Jacobian is `c^2`. -/
theorem gmc_affine_test_vector_law
    {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    {a : ℂ} {c R : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hR : 0 < R)
    (hRsmall : R < 1) (hTsmall : ‖a‖ + c * R < 1)
    (f : Fin m → BoundedContinuousFunction ℂ ℝ)
    (hf_nonneg : ∀ j x, 0 ≤ f j x)
    (hf_support : ∀ j, tsupport (f j) ⊆ Metric.closedBall a (c * R)) :
    Measure.map (fun ω j => ∫ x, f j x ∂M ω) P =
      Measure.map (fun p => fun j =>
        c ^ 2 * Real.exp (γ * p.2 - γ ^ 2 / 2 * (-Real.log c)) *
          ∫ x, f j (a + c • x) ∂M p.1)
        (P.prod (gaussianReal 0 ⟨-Real.log c,
          neg_nonneg.mpr (Real.log_nonpos (le_of_lt hc) hc1)⟩)) := by
  classical
  obtain ⟨Xc, hXc, hMlim⟩ := hM.2
  let σ : ℝ := -Real.log c
  let G : Measure ℝ := gaussianReal 0 ⟨σ,
    neg_nonneg.mpr (Real.log_nonpos (le_of_lt hc) hc1)⟩
  have hG : IsProbabilityMeasure G := by
    simpa [G, σ] using (ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0
      ⟨-Real.log c, neg_nonneg.mpr (Real.log_nonpos (le_of_lt hc) hc1)⟩)
  let : IsProbabilityMeasure P := hX.1
  let : IsProbabilityMeasure G := hG
  let : IsProbabilityMeasure (P.prod G) := inferInstance
  let gap := min (1 - R) (1 - (‖a‖ + c * R))
  have hsmallEvent : ∀ᶠ n : ℕ in atTop, Real.exp (-n) < gap := by
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).eventually (isOpen_Iio.mem_nhds (by
      exact lt_min (by linarith) (by linarith)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmallEvent
  have hNgap := le_of_lt (hN N le_rfl)
  have hsourceUnit : ∀ x ∈ Metric.closedBall (0 : ℂ) R, ‖x‖ ≤ 1 := by
    intro x hx
    have hxR : ‖x‖ ≤ R := by
      have hxmem := hx
      change _ ≤ R at hxmem
      simpa only [dist_zero_right] using hxmem
    exact hxR.trans hRsmall.le
  have htargetUnit : ∀ x ∈ Metric.closedBall a (c * R), ‖x‖ ≤ 1 := by
    intro x hx
    have hxR : ‖x - a‖ ≤ c * R := by
      change _ ≤ _ at hx
      simpa only [dist_eq_norm] using hx
    trans ‖x - a‖ + ‖a‖
    · refine le_of_eq_of_le ?_ (norm_add_le _ _)
      congr 1; abel
    trans c * R + ‖a‖
    · linarith
    linarith
  have hsourceCut (n : ℕ) (x : {z : ℂ // z ∈ Metric.closedBall 0 R}) :
      ‖x.1‖ + Real.exp (-(N + n : ℕ)) ≤ 1 := by
    have hxR : ‖x.1‖ ≤ R := by
      have hxmem := x.2
      change _ ≤ R at hxmem
      simpa only [dist_zero_right] using hxmem
    have hn : N ≤ ((N + n : ℕ) : ℝ) := by norm_num
    have hexp :=
      Real.exp_le_exp.mpr (neg_le_neg hn)
    have hgapS : gap ≤ 1 - R := by exact min_le_left _ _
    linarith [hexp.trans hNgap]
  have htargetCut (n : ℕ) (x : {z : ℂ // z ∈ Metric.closedBall 0 R}) :
      ‖a + c • x.1‖ + Real.exp (-((N + n : ℕ) - Real.log c)) ≤ 1 := by
    have hxR : ‖x.1‖ ≤ R := by
      have hxmem := x.2
      change _ ≤ R at hxmem
      simpa only [dist_zero_right] using hxmem
    have hnorm : ‖a + c • x.1‖ ≤ ‖a‖ + c * R := by
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      gcongr
    have hexpScale (s : ℝ) : Real.exp (-(s - Real.log c)) ≤ Real.exp (-s) := by
      conv_lhs => arg 1; equals (-s) + Real.log c => ring
      rw [Real.exp_add, Real.exp_log hc]
      refine le_of_eq_of_le (b := c * Real.exp (-s)) ?_ ?_
      · ring
      calc
        c * Real.exp (-s) ≤ 1 * Real.exp (-s) :=
          mul_le_mul_of_nonneg_right hc1 (Real.exp_nonneg _)
        _ = Real.exp (-s) := one_mul _
    have hn : N ≤ ((N + n : ℕ) : ℝ) := by norm_num
    have hexp : Real.exp (-((N + n : ℕ) - Real.log c)) ≤
        Real.exp (-N) := (hexpScale _).trans <|
          Real.exp_le_exp.mpr (neg_le_neg hn)
    have hgapT : gap ≤ 1 - (‖a‖ + c * R) := by
      exact min_le_right _ _
    linarith [hexp.trans hNgap]
  let affine : ContinuousMap ℂ ℂ := ⟨(a + c • ·), by fun_prop⟩
  let g : Fin m → BoundedContinuousFunction ℂ ℝ := fun j => (f j).compContinuous affine
  have htargetZero (j : Fin m) :=
    boundedContinuousFunction_eq_zero_off_tsupport_subset _
      _ (hf_support j)
  have hinj : Function.Injective (a + c • ·) := by
    intro x y hxy
    exact (smul_right_injective ℂ hc.ne') (add_left_cancel hxy)
  have hbaseZero (j : Fin m) : ∀ x, x ∉ Metric.closedBall 0 R → g j x = 0 := by
    intro x hx
    apply htargetZero j
    intro hy
    have hy' : a + c • x ∈ (a + c • ·) '' Metric.closedBall 0 R := by
      exact complex_affine_image_closedBall hc ▸ hy
    obtain ⟨y, hyball, hyEq⟩ := hy'
    exact hx ((hinj (by exact hyEq.symm)) ▸ hyball)
  let scaleFactor : ℝ → ℝ := fun w => c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 * σ)
  have hscaleFactor : Measurable scaleFactor := by
    fun_prop
  let scaleSeq : ℕ → ℝ := fun n => (N + n : ℕ)
  have hscaleSeq : Tendsto scaleSeq atTop atTop := by
    dsimp [scaleSeq]
    simpa only [Nat.cast_add] using
      (tendsto_atTop_add_const_left atTop _ tendsto_natCast_atTop_atTop)
  let targetSeq : ℕ → ℝ := (scaleSeq · - Real.log c)
  let targetCutoff : ℕ → Ω → Fin m → ℝ := fun n ω j =>
    ∫ x, f j x ∂regularizedGMC P Xc γ (targetSeq n) ω
  let baseCutoff : ℕ → Ω → Fin m → ℝ := fun n ω j =>
    ∫ x, g j x ∂regularizedGMC P Xc γ (scaleSeq n) ω
  let limitTarget : Ω → Fin m → ℝ := fun ω j => ∫ x, f j x ∂M ω
  let limitBase : Ω → Fin m → ℝ := fun ω j => ∫ x, g j x ∂M ω
  let cutoffProduct : ℕ → Ω × ℝ → Fin m → ℝ := fun n p j =>
    scaleFactor p.2 * baseCutoff n p.1 j
  let limitProduct : Ω × ℝ → Fin m → ℝ := fun p j =>
    scaleFactor p.2 * limitBase p.1 j
  have hconvTarget (j : Fin m) :
      TendstoInMeasure P (fun n ω => targetCutoff n ω j) atTop
        (limitTarget · j) := by
    exact (hMlim (f j)).comp (by
      dsimp [targetSeq]
      simpa [sub_eq_add_neg] using
        (tendsto_atTop_add_const_right atTop _ hscaleSeq))
  have hconvBase (j : Fin m) :
      TendstoInMeasure P (fun n ω => baseCutoff n ω j) atTop
        (limitBase · j) := by
    exact (hMlim (g j)).comp hscaleSeq
  have hcutTarget (n : ℕ) (j : Fin m) : AEMeasurable
      (targetCutoff n · j) P := by
    apply regularizedGMC_test_integral_aemeasurable P X hX Xc hXc γ _
      _ Metric.isClosed_closedBall.measurableSet htargetUnit
      _ (f j).continuous.measurable (htargetZero j)
  have hcutBase (n : ℕ) (j : Fin m) : AEMeasurable
      (baseCutoff n · j) P := by
    apply regularizedGMC_test_integral_aemeasurable P X hX Xc hXc γ _
      _ Metric.isClosed_closedBall.measurableSet hsourceUnit
      _ (g j).continuous.measurable (hbaseZero j)
  have hcutTargetVec (n : ℕ) : AEMeasurable (targetCutoff n) P := by
    apply aemeasurable_pi_iff.2
    intro j
    exact hcutTarget n j
  have hcutProduct (n : ℕ) : AEMeasurable (cutoffProduct n) (P.prod G) := by
    apply aemeasurable_pi_iff.2
    intro j
    have hbase : AEMeasurable (fun p : Ω × ℝ => baseCutoff n p.1 j) (P.prod G) := by
      have hbase' : AEMeasurable (fun ω => baseCutoff n ω j)
          (Measure.map (fun p : Ω × ℝ => p.1) (P.prod G)) := by
        conv_rhs => equals P => exact measurePreserving_fst.map_eq
        exact hcutBase n j
      exact hbase'.comp_aemeasurable measurable_fst.aemeasurable
    have hfactor : AEMeasurable (fun p : Ω × ℝ => scaleFactor p.2) (P.prod G) :=
      hscaleFactor.comp_aemeasurable measurable_snd.aemeasurable
    exact hfactor.mul hbase
  have hlimitProduct : AEMeasurable limitProduct (P.prod G) := by
    apply aemeasurable_pi_iff.2
    intro j
    apply (hscaleFactor.comp_aemeasurable measurable_snd.aemeasurable).mul
    have hbase' : AEMeasurable (fun ω => limitBase ω j)
        (Measure.map (fun p : Ω × ℝ => p.1) (P.prod G)) := by
      simpa using (hconvBase j).aemeasurable (hcutBase · j)
    exact hbase'.comp_aemeasurable measurable_fst.aemeasurable
  have hcutLaw (n : ℕ) : Measure.map (targetCutoff n) P =
      Measure.map (cutoffProduct n) (P.prod G) := by
    simpa [targetCutoff, cutoffProduct, baseCutoff, scaleFactor, scaleSeq,
      targetSeq, σ, G, g, BoundedContinuousFunction.compContinuous_apply, affine] using regularizedGMC_affine_cutoff_test_vector_law P X hX Xc hXc γ
        hc hc1 hR
        (hsourceCut n) (htargetCut n) hsourceUnit htargetUnit f hf_nonneg hf_support
  have hconvProduct (j : Fin m) :
      TendstoInMeasure (P.prod G) (fun n p => cutoffProduct n p j) atTop
        (fun p => limitProduct p j) :=
    tendstoInMeasure_mul_snd_of_tendstoInMeasure
      (fun n ω => baseCutoff n ω j) (fun ω => limitBase ω j) scaleFactor
      hscaleFactor (hconvBase j)
  exact gmc_limit_test_vector_law targetCutoff cutoffProduct limitTarget limitProduct
    (fun n => hcutTargetVec n) hcutProduct (by
      apply aemeasurable_pi_iff.2
      intro j
      exact (hconvTarget j).aemeasurable (hcutTarget · j)) hlimitProduct hcutLaw
    hconvTarget hconvProduct

/-! Covariance comparison and admissibility for the pulled-back inversion cutoff. -/

def inversionChart : Set ℂ := {0}ᶜ

/-- The usual inversion map as an open partial homeomorphism of the punctured plane. -/
def complexInvOpenPartialHomeomorph : OpenPartialHomeomorph ℂ ℂ where
  toFun := fun z => z⁻¹
  invFun := fun z => z⁻¹
  source := inversionChart
  target := inversionChart
  map_source' := by
    intro z hz
    exact inv_ne_zero hz
  map_target' := by
    intro z hz
    exact inv_ne_zero hz
  left_inv' := by
    intro z hz
    exact inv_inv z
  right_inv' := by
    intro z hz
    exact inv_inv z
  continuousOn_toFun := by
    simpa [inversionChart] using (continuousOn_inv₀ : ContinuousOn (fun z : ℂ => z⁻¹) {0}ᶜ)
  continuousOn_invFun := by
    simpa [inversionChart] using (continuousOn_inv₀ : ContinuousOn (fun z : ℂ => z⁻¹) {0}ᶜ)
  open_source := by exact isOpen_compl_singleton
  open_target := by exact isOpen_compl_singleton

/-- Dividing the distance scale by a positive factor changes its clipped logarithm by at most
the absolute logarithm of that factor. -/
theorem inversion_logmax_div_scale_bound {q t c : ℝ} (hq : 0 ≤ q) (ht : 0 < t) (hc : 0 < c) :
    |Real.log (max (q / c) t) - Real.log (max q t)| ≤ |Real.log c| := by
  let A := max (q / c) t
  let B := max q t
  let C := max q (t * c)
  have hB := lt_of_lt_of_le ht (le_max_right q t)
  have hC := lt_of_lt_of_le (mul_pos ht hc) (le_max_right q _)
  have hAeq : A = C / c := by
    dsimp [A, B, C]
    by_cases h : q / c ≤ t
    · rw [max_eq_right h, max_eq_right ((div_le_iff₀ hc).mp h)]
      field_simp
    · have h' := le_of_not_ge h
      rw [max_eq_left h', max_eq_left ((le_div_iff₀ hc).mp h')]
  by_cases h1 : 1 ≤ c
  · have htc : t ≤ t * c := by bound
    have hBscale : B ≤ c * B := by nlinarith
    have hCB : C ≤ c * B := by
      apply max_le
      · grind
      · refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (le_max_right q t) hc.le)
        ring
    have hlogc := Real.log_le_log (by norm_num) h1
    have hlogB_C := Real.log_le_log hB (max_le_max le_rfl htc)
    have hlogC_cB := Real.log_le_log hC hCB
    rw [Real.log_mul hc.ne' hB.ne'] at hlogC_cB
    have hdiff : 0 ≤ Real.log C - Real.log B ∧ Real.log C - Real.log B ≤ Real.log c := by
      constructor
      · linarith
      · linarith
    change |Real.log A - Real.log B| ≤ _
    rw [hAeq, Real.log_div hC.ne' hc.ne']
    grind
  · have hc1 := le_of_not_ge h1
    have hlogc := Real.log_le_log hc hc1
    have hlogC_B := Real.log_le_log hC (max_le (le_max_left q t)
      (le_trans (mul_le_of_le_one_right ht.le hc1) (le_max_right q t)))
    have hlogcB_C : Real.log c + Real.log B ≤ Real.log C := by
      rw [← Real.log_mul hc.ne' hB.ne']
      apply Real.log_le_log (mul_pos hc hB)
      by_cases hqt : q ≤ t
      · rw [max_eq_right hqt]
        grind
      · have htq : t ≤ q := le_of_not_ge hqt
        rw [max_eq_left htq]
        trans q
        · nlinarith
        exact le_max_left _ _
    change |Real.log A - Real.log B| ≤ _
    rw [hAeq, Real.log_div hC.ne' hc.ne']
    grind

/-- The distance between inverted points has the exact product denominator, including the
coincident-point case. -/
theorem complexInv_distance_of_ne_zero {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖x⁻¹ - y⁻¹‖ = ‖x - y‖ / (‖x‖ * ‖y‖) := by
  conv_lhs => arg 1; equals (y - x) / (x * y) => field_simp
  rw [norm_div, norm_mul, norm_sub_rev]

private theorem exists_abs_log_norm_bound {K : Set ℂ} (hK : IsCompact K)
    (hKsub : K ⊆ inversionChart) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, |Real.log ‖x‖| ≤ B := by
  by_cases hne : K.Nonempty
  · let f : ℂ → ℝ := fun x => |Real.log ‖x‖|
    have hf : ContinuousOn f K := by
      apply ContinuousOn.abs
      apply Real.continuousOn_log.comp continuous_norm.continuousOn
      intro x hx
      exact norm_ne_zero_iff.mpr (hKsub hx)
    obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne hf
    refine ⟨f x, abs_nonneg _, ?_⟩
    assumption
  · refine ⟨0, le_rfl, ?_⟩
    intro x hx
    exact (hne ⟨x, hx⟩).elim

/-- Pulling an admissible logarithmic cutoff family through inversion preserves admissibility on
the punctured chart. The regular part changes by the two logarithms of the chart coordinates. -/
theorem isAdmissibleLogRegularization_complexInv
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (dens : ℂ → ℝ) (ε₀ : ℝ) (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P inversionChart dens ε₀ Y) :
    IsAdmissibleLogRegularization P inversionChart dens ε₀
      (fun ω ε x => Y ω ε x⁻¹) := by
  classical
  let U := inversionChart
  let Z : Ω → ℝ → ℂ → ℝ := fun ω ε x => Y ω ε x⁻¹
  refine ⟨?_, hY.openChart, hY.densityContinuous, hY.densityPositive, hY.cutoffPositive,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ε
    exact (hY.measurableAtScale ε).comp (measurable_fst.prodMk measurable_snd.inv)
  · intro n q hq
    have h := hY.gaussian n (fun i => ((q i).1, (q i).2⁻¹)) (by assumption)
    assumption
  · intro K hK hKU
    obtain ⟨B, hB, hBbound⟩ := exists_abs_log_norm_bound hK hKU
    let K' := (fun x => x⁻¹) '' K
    have hK' : IsCompact K' := by
      apply hK.image_of_continuousOn
      exact continuousOn_inv₀.mono hKU
    have hK'sub : K' ⊆ U := by
      rintro z ⟨x, hx, rfl⟩
      exact inv_ne_zero (hKU hx)
    obtain ⟨C, hC, hCov⟩ := hY.covarianceBound K' hK' hK'sub
    refine ⟨C + 4 * B, by positivity, ?_⟩
    intro ε δ hε hε₀ hδ hδ₀ x hx y hy
    have hx0 := hKU hx
    have hy0 := hKU hy
    have hc := mul_pos (norm_pos_iff.mpr hx0) (norm_pos_iff.mpr hy0)
    have hdist := complexInv_distance_of_ne_zero hx0 hy0
    have hsrc := hCov ε δ hε hε₀ hδ hδ₀ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    let t := max ε δ
    have ht : 0 < t := lt_of_lt_of_le hε (le_max_left _ _)
    have hlog := inversion_logmax_div_scale_bound (q := ‖x - y‖)
      (c := ‖x‖ * ‖y‖) (norm_nonneg _) ht hc
    have hlogc : |Real.log (‖x‖ * ‖y‖)| ≤ 2 * B := by
      rw [Real.log_mul (norm_ne_zero_iff.mpr hx0) (norm_ne_zero_iff.mpr hy0)]
      refine le_trans (abs_add_le _ _) ?_
      refine le_of_le_of_eq (add_le_add (hBbound x hx) (hBbound y hy)) ?_
      ring
    conv_lhs => rhs; equals (gaussianCovariance P (fun ω => Y ω ε x⁻¹) (fun ω => Y ω δ y⁻¹) -
      Real.log (1 / max ‖x⁻¹ - y⁻¹‖ t)) +
      (Real.log (1 / max ‖x⁻¹ - y⁻¹‖ t) - Real.log (1 / max ‖x - y‖ t)) =>
      ring
    refine le_trans (abs_add_le _ _) (add_le_add hsrc ?_)
    rw [hdist, one_div, one_div, Real.log_inv, Real.log_inv]
    have hcomp := inversion_logmax_div_scale_bound (q := ‖x - y‖)
      (c := ‖x‖ * ‖y‖) (norm_nonneg _) ht hc
    conv_lhs => rhs; equals -(Real.log (max (‖x - y‖ / (‖x‖ * ‖y‖)) t) -
      Real.log (max ‖x - y‖ t)) =>
      ring
    rw [abs_neg]
    exact le_trans hcomp (by linarith)
  · intro K hK hKU
    let K' := (fun x => x⁻¹) '' K
    have hK' := hK.image_of_continuousOn (continuousOn_inv₀.mono hKU)
    have hK'sub : K' ⊆ U := by
      rintro z ⟨x, hx, rfl⟩
      exact inv_ne_zero (hKU hx)
    obtain ⟨C, hC, hvar⟩ := hY.coarseVarianceBound K' hK' hK'sub
    refine ⟨C, hC, ?_⟩
    intro k hk x hx
    exact hvar k hk x⁻¹ ⟨x, hx, rfl⟩
  · intro K hK hKU
    let K' := (fun x => x⁻¹) '' K
    have hK' := hK.image_of_continuousOn (continuousOn_inv₀.mono hKU)
    have hK'sub : K' ⊆ U := by
      rintro z ⟨x, hx, rfl⟩
      exact inv_ne_zero (hKU hx)
    obtain ⟨C, hC, hvar⟩ := hY.coarseMixedBound K' hK' hK'sub
    refine ⟨C, hC, ?_⟩
    intro k hk ε hε hεk x hx
    exact hvar k hk ε hε hεk x⁻¹ ⟨x, hx, rfl⟩
  · obtain ⟨H, hHcont, hHlim⟩ := hY.offDiagonalLimit
    let H' : ℂ → ℂ → ℝ := fun x y => H x⁻¹ y⁻¹ + Real.log ‖x‖ + Real.log ‖y‖
    refine ⟨H', ?_, ?_⟩
    · have hlog : ContinuousOn (Real.log ‖·‖) U := by
        apply Real.continuousOn_log.comp continuous_norm.continuousOn
        intro x hx
        exact norm_ne_zero_iff.mpr hx
      have hinvCont : ContinuousOn (fun x => x⁻¹) U := continuousOn_inv₀
      have hpair : ContinuousOn (fun p => (p.1⁻¹, p.2⁻¹)) (U ×ˢ U) := by
        apply ContinuousOn.prodMk
        · exact hinvCont.comp continuous_fst.continuousOn (by intro p hp; exact hp.1)
        · exact hinvCont.comp continuous_snd.continuousOn (by intro p hp; exact hp.2)
      change ContinuousOn
        (fun p => H p.1⁻¹ p.2⁻¹ + Real.log ‖p.1‖ + Real.log ‖p.2‖)
        (U ×ˢ U)
      have hassoc :
          (fun p : ℂ × ℂ => H p.1⁻¹ p.2⁻¹ + Real.log ‖p.1‖ + Real.log ‖p.2‖) =
            (fun p => H p.1⁻¹ p.2⁻¹ + (Real.log ‖p.1‖ + Real.log ‖p.2‖)) := by
        funext p
        ring
      rw [hassoc]
      refine ContinuousOn.add ?_ ((hlog.comp continuous_fst.continuousOn (by intro p hp; exact hp.1)).add (hlog.comp continuous_snd.continuousOn (by intro p hp; exact hp.2)))
      apply hHcont.comp hpair
      intro p hp
      exact ⟨inv_ne_zero hp.1, inv_ne_zero hp.2⟩
    · intro K hK hKU s hs η hη
      have hMexists : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ K, ‖x‖ ≤ M := by
        by_cases hne : Set.Nonempty K
        · obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
          refine ⟨max 1 ‖x‖, by positivity, ?_⟩
          intro y hy
          bound
        · exact ⟨1, by norm_num, by intro y hy; exact (hne ⟨y, hy⟩).elim⟩
      obtain ⟨M, hMpos, hMbound⟩ := hMexists
      have hK'sub : ((fun x => x⁻¹) '' K) ⊆ U := by
        rintro z ⟨x, hx, rfl⟩
        exact inv_ne_zero (hKU hx)
      obtain ⟨δ, hδ, hlim⟩ := hHlim ((fun x : ℂ => x⁻¹) '' K) (hK.image_of_continuousOn (continuousOn_inv₀.mono hKU)) hK'sub (s / M ^ 2)
        (div_pos hs (by positivity)) η hη
      refine ⟨δ, hδ, ?_⟩
      intro ε ε' hε hεlim hε' hε'lim x hx y hy hsep
      have hx0 := hKU hx
      have hy0 := hKU hy
      have hdist := complexInv_distance_of_ne_zero hx0 hy0
      have hlogEq : Real.log (1 / ‖x⁻¹ - y⁻¹‖) + H (x⁻¹) (y⁻¹) =
          Real.log (1 / ‖x - y‖) + H' x y := by
        dsimp [H']
        rw [hdist, one_div, one_div, Real.log_inv, Real.log_inv, Real.log_div (ne_of_gt (norm_pos_iff.mpr (sub_ne_zero.mpr (by
          intro heq
          subst y
          exact (not_le_of_gt hs) (by simpa using hsep))))) (ne_of_gt
                  (mul_pos (norm_pos_iff.mpr hx0) (norm_pos_iff.mpr hy0))),
          Real.log_mul (norm_ne_zero_iff.mpr hx0) (norm_ne_zero_iff.mpr hy0)]
        ring
      refine hlogEq.symm ▸ hlim ε ε' hε hεlim hε' hε'lim
        _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ?_
      rw [hdist]
      have hxy := hsep
      have hden : ‖x‖ * ‖y‖ ≤ M ^ 2 := by
        refine le_trans (mul_le_mul_of_nonneg_right (hMbound x hx) (norm_nonneg y)) ?_
        refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (hMbound y hy) hMpos.le) ?_
        ring
      have hprod : 0 < ‖x‖ * ‖y‖ := by positivity
      exact (div_le_div_of_nonneg_left hs.le hprod hden).trans ((div_le_div_iff₀ hprod hprod).2
        (mul_le_mul_of_nonneg_right hxy (le_of_lt hprod)))
  · obtain ⟨coarseKernel, hcoarse⟩ := hY.fixedCoarseLimit
    refine ⟨fun k x y => coarseKernel k x⁻¹ y⁻¹, ?_⟩
    intro K hK hKU k hk η hη
    obtain ⟨δ, hδ, hlim⟩ := hcoarse ((fun x => x⁻¹) '' K) (by
      apply hK.image_of_continuousOn
      exact continuousOn_inv₀.mono hKU) (by
      rintro z ⟨x, hx, rfl⟩
      exact inv_ne_zero (hKU hx)) k hk η hη
    refine ⟨δ, hδ, ?_⟩
    intro ε hε hεlim x hx y hy
    exact hlim ε hε hεlim x⁻¹ ⟨x, hx, rfl⟩ y⁻¹ ⟨y, hy, rfl⟩

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter _root_.Metric _root_.Set Topology
open scoped Distributions

/-! Smooth compactly supported test transport through the punctured inversion chart. -/

/-- The planar Jacobian pullback of a real test function by complex inversion. -/
def inversionTestFunction (f : ℂ → ℝ) (x : ℂ) : ℝ :=
  f x⁻¹ * (‖x‖ ^ 2)⁻¹ ^ 2

/-- A test supported away from zero remains compactly supported after Jacobian pullback. -/
theorem inversionTestFunction_hasCompactSupport (f : TestFn)
    (hf : tsupport f ⊆ inversionChart) :
    HasCompactSupport (inversionTestFunction f) := by
  apply HasCompactSupport.of_support_subset_isCompact (f.hasCompactSupport.image_of_continuousOn (continuousOn_inv₀.mono hf))
  intro x hx
  exact ⟨x⁻¹, subset_tsupport _ (by
    intro h
    exact hx (by simp [inversionTestFunction, h])), inv_inv x⟩

/-- A Jacobian pullback of a smooth compact test is smooth at the omitted point as well:
it vanishes in a neighborhood of zero because the original test has bounded support. -/
theorem inversionTestFunction_contDiff (f : TestFn)
    (hf : tsupport f ⊆ inversionChart) :
    ContDiff ℝ (⊤ : ℕ∞) (inversionTestFunction f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
      f.hasCompactSupport.isBounded
    let B := max R 0 + 1
    have hB : 0 < B := by positivity
    have hR' : ∀ y ∈ tsupport f, ‖y‖ < B := by
      intro y hy
      have h := hR hy
      rw [mem_closedBall, dist_zero_right] at h
      exact h.trans_lt (by grind)
    have hf0 : f 0 = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      have := hf h
      simp [inversionChart] at this
    have heq : inversionTestFunction f =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds 0 (inv_pos.mpr hB)] with y hy
      by_cases hy0 : y = 0
      · simp [inversionTestFunction, hy0, hf0]
      · have hlarge : B < ‖y⁻¹‖ := by
          simpa using (lt_inv_comm₀ hB (norm_pos_iff.mpr hy0)).mpr (by simpa using hy)
        simp [inversionTestFunction, image_eq_zero_of_notMem_tsupport (by
          intro h
          exact (not_lt_of_gt hlarge) (hR' _ h))]
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · exact (f.contDiff.contDiffAt.comp x (contDiffAt_inv ℝ hx)).mul (((contDiff_norm_sq ℝ).contDiffAt.inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).pow 2)

/-- The actual compact test representing the inverted local field evaluation. -/
def inversionTest (f : TestFn)
    (hf : tsupport (f : ℂ → ℝ) ⊆ inversionChart) : TestFn where
  toFun := inversionTestFunction f
  contDiff' := inversionTestFunction_contDiff f hf
  hasCompactSupport' := inversionTestFunction_hasCompactSupport f hf
  tsupport_subset' := Set.subset_univ _

end DOZZ.Proofs

section

/-! Exact mixed circle potentials for the inverted local field. -/

open MeasureTheory
open _root_.Set _root_.Metric Real
namespace DOZZ.Proofs

open CirclePotential

/-- Multiplying the clipping radius changes the logarithm by at most the absolute logarithm
of the multiplier, including zero distance. -/
theorem inversion_logmax_mul_scale_bound {q t c : ℝ}
    (hq : 0 ≤ q) (ht : 0 < t) (hc : 0 < c) :
    |Real.log (max q (t * c)) - Real.log (max q t)| ≤ |Real.log c| := by
  by_cases hq0 : q = 0
  · simp [hq0, max_eq_right (mul_pos ht hc).le, max_eq_right ht.le, Real.log_mul ht.ne' hc.ne']
  · simpa [div_inv_eq_mul, max_comm, Real.log_inv, abs_neg] using inversion_logmax_div_scale_bound ht.le (lt_of_le_of_ne hq (Ne.symm hq0)) (inv_pos.mpr hc)

/-- Averaging the source field over an ordinary source circle, then evaluating at an inverted
point, gives a clipped target logarithm with scale `exp (-s) * ‖x‖ * ‖y‖`. The remainder is
exactly the pinning potential averaged on the source circle. -/
theorem inversion_innerPot_eq {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (s : ℝ) :
    innerPot y⁻¹ s x⁻¹ =
      -Real.log (max ‖x - y‖ (Real.exp (-s) * (‖x‖ * ‖y‖))) +
        Real.log (normPlus x) + Real.log (normPlus y) +
          (regAvg y⁻¹ s - Real.log (normPlus y⁻¹)) := by
  have hxN := norm_pos_iff.mpr hx
  have hyN := norm_pos_iff.mpr hy
  have hc := mul_pos hxN hyN
  have hxPlus : 0 < normPlus x := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hyPlus : 0 < normPlus y := lt_of_lt_of_le one_pos (le_max_left _ _)
  unfold innerPot
  rw [complexInv_distance_of_ne_zero hx hy]
  conv_lhs => lhs; lhs; rhs; rhs; equals max ‖x - y‖ (Real.exp (-s) * (‖x‖ * ‖y‖)) / (‖x‖ * ‖y‖) =>
    rw [← max_div_div_right hc.le]
    congr 1
    field_simp
  rw [Real.log_div (lt_of_lt_of_le (mul_pos (Real.exp_pos _) hc) (le_max_right _ _)).ne' hc.ne',
    Real.log_mul hxN.ne' hyN.ne', normPlus_inv_identity hx, normPlus_inv_identity hy,
    Real.log_div hxPlus.ne' hxN.ne', Real.log_div hyPlus.ne' hyN.ne']
  ring

/-- The inverted mixed point/circle potential is comparable to the ordinary one at all
distances, with an explicit logarithmic chart factor. -/
theorem inversion_innerPot_sub_innerPot_le {x y : ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (s : ℝ) :
    |innerPot y⁻¹ s x⁻¹ - innerPot y s x| ≤
      |Real.log (‖x‖ * ‖y‖)| + 2 * Real.exp (-s) := by
  rw [inversion_innerPot_eq hx hy s]
  unfold innerPot
  conv_lhs => rhs; equals -(Real.log (max ‖x - y‖ (Real.exp (-s) * (‖x‖ * ‖y‖))) -
      Real.log (max ‖x - y‖ (Real.exp (-s)))) +
    (regAvg y⁻¹ s - Real.log (normPlus y⁻¹)) -
      (regAvg y s - Real.log (normPlus y)) =>
    ring
  trans |-(Real.log (max ‖x - y‖ (Real.exp (-s) * (‖x‖ * ‖y‖))) -
    Real.log (max ‖x - y‖ (Real.exp (-s)))) +
    (regAvg y⁻¹ s - Real.log (normPlus y⁻¹))| +
    |regAvg y s - Real.log (normPlus y)|
  · grind
  trans |Real.log (max ‖x - y‖ (Real.exp (-s) * (‖x‖ * ‖y‖))) -
    Real.log (max ‖x - y‖ (Real.exp (-s)))| +
    |regAvg y⁻¹ s - Real.log (normPlus y⁻¹)| +
    |regAvg y s - Real.log (normPlus y)|
  · grind
  refine le_of_le_of_eq (add_le_add (add_le_add (inversion_logmax_mul_scale_bound (norm_nonneg _)
    (Real.exp_pos _) (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy))) (abs_circleAverage_log_normPlus_sub_le y⁻¹ (Real.exp_pos _))) (abs_circleAverage_log_normPlus_sub_le y (Real.exp_pos _))) ?_
  ring

/-- Away from the diagonal, the mixed inverted point/circle covariance differs from the
target equator kernel by at most the source circle radius. -/
theorem inversion_innerPot_sub_gffKernel_le {x y : ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (s : ℝ)
    (hsep : Real.exp (-s) * (‖x‖ * ‖y‖) ≤ ‖x - y‖) :
    |innerPot y⁻¹ s x⁻¹ - gffKernel x y| ≤ Real.exp (-s) := by
  /- The source pinning remainder is at most the source circle radius, uniformly in its center. -/
  have inversion_innerPot_remainder_le :
      |innerPot y⁻¹ s x⁻¹ -
        (-Real.log (max ‖x - y‖ (Real.exp (-s) * (‖x‖ * ‖y‖))) +
          Real.log (normPlus x) + Real.log (normPlus y))| ≤ Real.exp (-s) := by
    rw [inversion_innerPot_eq hx hy s]
    simpa only [add_sub_cancel_left, regAvg] using
      abs_circleAverage_log_normPlus_sub_le y⁻¹ (Real.exp_pos _)
  simpa [max_eq_left hsep, gffKernel] using inversion_innerPot_remainder_le

/-- A uniform pointwise error on a circle bounds the difference of its two averages. -/
theorem abs_circleAverage_sub_circleAverage_le {f g : ℂ → ℝ} {x : ℂ} {ε C : ℝ}
    (hf : CircleIntegrable f x ε) (hg : CircleIntegrable g x ε)
    (hbound : ∀ u ∈ sphere x |ε|, |f u - g u| ≤ C) :
    |circleAverage f x ε - circleAverage g x ε| ≤ C := by
  rw [← circleAverage_fun_sub hf hg, abs_le]
  constructor
  · have h := circleAverage_mono (circleIntegrable_const _ x ε) (hf.sub hg)
      (fun u hu => (abs_le.mp (hbound u hu)).1)
    rw [circleAverage_const] at h
    exact h
  · exact circleAverage_mono_on_of_le_circle (hf.sub hg)
      (fun u hu => (abs_le.mp (hbound u hu)).2)

/-- The separated mixed covariance estimate after averaging in the target variable. This is
the ordinary-target-circle versus pulled-source-circle estimate used in compatibility. -/
theorem inversion_circleAverage_mixed_offDiagonal_le {x y : ℂ} {ε : ℝ}
    (hy : y ≠ 0) (hε : 0 < ε) (hεx : ε < ‖x‖) (s : ℝ)
    (hsep : Real.exp (-s) * ((‖x‖ + ε) * ‖y‖) ≤ ‖x - y‖ - ε) :
    |circleAverage (innerPot y⁻¹ s ·⁻¹) x ε -
      circleAverage (gffKernel · y) x ε| ≤ Real.exp (-s) := by
  have hU : sphere x |ε| ⊆ ({0})ᶜ := by
    intro u hu
    have hux := hu
    simp [mem_sphere_iff_norm, abs_of_pos hε] at hux
    change u ≠ 0
    intro hu0
    have : ‖x‖ = ε := by simpa [hu0] using hux
    linarith
  apply abs_circleAverage_sub_circleAverage_le ((continuous_innerPot y⁻¹ s).comp_continuousOn
    (continuousOn_inv₀.mono hU)).circleIntegrable' (((circleIntegrable_log_norm_sub_const ε).neg.add continuous_log_normPlus.continuousOn.circleIntegrable').add
      (circleIntegrable_const _ x ε))
  intro u hu
  have hux := hu
  simp [mem_sphere_iff_norm, abs_of_pos hε] at hux
  apply inversion_innerPot_sub_gffKernel_le (hU hu) hy s
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by
    have h := norm_add_le x (u - x)
    simpa only [add_sub_cancel, hux] using h) (norm_nonneg _))
    (Real.exp_pos _).le) (hsep.trans (by
    have h := norm_sub_le_norm_sub_add_norm_sub x u y
    rw [norm_sub_rev x u, hux] at h
    linarith))

/-- Mixed ordinary-target/pulled-source circle potentials satisfy the same logarithmic bound,
including coincident centers. Bounds on the logarithmic norms encode a compact punctured chart.
-/
theorem inversion_circleAverage_mixed_log_bound
    {x y : ℂ} {R B r s : ℝ} (hR : 0 ≤ R) (hxR : ‖x‖ ≤ R) (hyR : ‖y‖ ≤ R)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hy : y ≠ 0) (hylog : |Real.log ‖y‖| ≤ B)
    (hcircle : ∀ u ∈ sphere x (Real.exp (-r)),
      u ≠ 0 ∧ |Real.log ‖u‖| ≤ B) :
    |circleAverage (innerPot y⁻¹ s ·⁻¹) x (Real.exp (-r)) -
      Real.log (1 / max ‖x - y‖ (max (Real.exp (-r)) (Real.exp (-s))))| ≤
      (2 * B + 2) + (Real.log 3 + 2 * Real.log (1 + R)) := by
  have hcomp : |circleAverage (innerPot y⁻¹ s ·⁻¹) x (Real.exp (-r)) -
      circleAverage (innerPot y s) x (Real.exp (-r))| ≤ 2 * B + 2 := by
    apply abs_circleAverage_sub_circleAverage_le ((continuous_innerPot y⁻¹ s).comp_continuousOn
      (continuousOn_inv₀.mono (by
        intro u hu
        exact (hcircle u (by simpa using hu)).1))).circleIntegrable'
      (continuous_innerPot y s).continuousOn.circleIntegrable'
    intro u hu
    obtain ⟨hu0, hulog⟩ := hcircle u (by
      simpa using hu)
    have hlog : |Real.log (‖u‖ * ‖y‖)| ≤ 2 * B := Real.log_mul (norm_ne_zero_iff.mpr hu0) (norm_ne_zero_iff.mpr hy) ▸ (abs_add_le _ _).trans (by linarith)
    have hexp : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact (inversion_innerPot_sub_innerPot_le hu0 hy s).trans (by linarith)
  have hstandard := abs_circleKernel_sub_log_le R hR x y hxR hyR r s hr hs
  rw [circleKernel_eq] at hstandard
  grind

end DOZZ.Proofs

end
