module

public import NearlyMinimax.CardinalSeparatedComposition

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

namespace NearlyMinimax

section
/-! Coefficient norm estimates for the actual polynomial frame. These are
algebraic bounds on polynomial coefficients and do not assume an envelope. -/

open MvPolynomial

variable {d D : ℕ} {P : MvPolynomial (Fin d) ℝ}

theorem frameCoefficientL1_mul {Q : MvPolynomial (Fin d) ℝ} :
    frameCoefficientL1 (P * Q) ≤ frameCoefficientL1 P * frameCoefficientL1 Q := by
  classical
  have hP : P = ∑ β : P.support, monomial β.val (P.coeff β.val) := P.as_sum.trans (Finset.sum_coe_sort P.support
      (fun β => monomial β (P.coeff β))).symm
  have hQ : Q = ∑ β : Q.support, monomial β.val (Q.coeff β.val) := Q.as_sum.trans (Finset.sum_coe_sort Q.support
      (fun β => monomial β (Q.coeff β))).symm
  have hprod : P * Q = ∑ β : P.support × Q.support,
      monomial (β.1.val + β.2.val) (P.coeff β.1.val * Q.coeff β.2.val) := by
    apply Eq.trans (congrArg₂ (· * ·) hP hQ)
    simp_rw [Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial]
    rw [Fintype.sum_prod_type]
  rw [hprod]
  apply (frameCoefficientL1_sum_monomial_le).trans_eq
  simp_rw [Fintype.sum_prod_type, abs_mul]
  trans ∑ β : P.support, |P.coeff β.val| * frameCoefficientL1 Q
  · apply Finset.sum_congr rfl
    intro β _
    rw [← Finset.mul_sum]
    rw [Finset.sum_coe_sort Q.support (fun γ => |Q.coeff γ|)]
    rfl
  rw [← Finset.sum_mul]
  rw [Finset.sum_coe_sort P.support (fun β => |P.coeff β|)]
  rfl

theorem frameCoefficientL1_one :
    frameCoefficientL1 (1 : MvPolynomial (Fin d) ℝ) = 1 := by
  classical
  simp [frameCoefficientL1, MvPolynomial.support_one]

theorem frameCoefficientL1_prod {I : Type*} (s : Finset I)
    (P : I → MvPolynomial (Fin d) ℝ) :
    frameCoefficientL1 (∏ i ∈ s, P i) ≤ ∏ i ∈ s, frameCoefficientL1 (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frameCoefficientL1_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (frameCoefficientL1_mul).trans
      (mul_le_mul_of_nonneg_left ih (frameCoefficientL1_nonneg _))

theorem frameCoefficientL1_coeff_sum_le
    {s : Finset (Fin d →₀ ℕ)} :
    (∑ β ∈ s, |P.coeff β|) ≤ frameCoefficientL1 P := by
  classical
  calc
    _ = ∑ β ∈ s ∩ P.support, |P.coeff β| := by
      symm
      apply Finset.sum_subset (Finset.inter_subset_left)
      grind
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun _ _ _ => abs_nonneg _)

theorem highFrameCoefficients_sum_abs_le :
    (∑ γ : HighFrameIndex d D, |highFrameCoefficients P γ|) ≤ frameCoefficientL1 P := by
  classical
  let e : HighFrameIndex d D → Fin d →₀ ℕ := fun γ => polynomialBoxExponent γ.val
  have he : Function.Injective e := fun γ δ h => Subtype.ext (polynomial_box_exponent_injective h)
  trans ∑ β ∈ Finset.univ.image e, |P.coeff β|
  · rw [Finset.sum_image]
    · rfl
    simp [*]
  exact frameCoefficientL1_coeff_sum_le
end

section
/-! Actual coefficient bounds for the division-free spatial cardinal
polynomials, including collisions. -/

open MvPolynomial

section
variable {d : ℕ} (x y : Covariate d) (hy : ∀ r, |y r| ≤ 2) (z : Fin d × Bool)

def spatialAffineExponent : Fin d →₀ ℕ :=
  if z.2 then 0 else Finsupp.single z.1 1

def spatialAffineCoefficient : ℝ :=
  if z.2 then (y z.1 - x z.1) * y z.1 else -8 * (y z.1 - x z.1)

theorem spatial_cardinal_affine_monomial_sum :
    spatialCardinalAffine x y =
      ∑ z : Fin d × Bool, MvPolynomial.monomial (spatialAffineExponent z) (spatialAffineCoefficient x y z) := by
  classical
  rw [Fintype.sum_prod_type]
  unfold spatialCardinalAffine
  apply Finset.sum_congr rfl
  intro r hr
  rw [Fintype.sum_bool]
  simp only [spatialAffineExponent, spatialAffineCoefficient, Bool.false_eq_true, ite_false, ite_true]
  rw [← MvPolynomial.C_apply, ← MvPolynomial.C_mul_X_eq_monomial]
  grind

include hy

theorem spatial_cardinal_affine_coefficient_l1_le :
    frameCoefficientL1 (spatialCardinalAffine x y) ≤ 10 * ∑ r, |y r - x r| := by
  rw [spatial_cardinal_affine_monomial_sum]
  apply (frameCoefficientL1_sum_monomial_le).trans
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  rw [Fintype.sum_bool]
  simp only [spatialAffineCoefficient, Bool.false_eq_true, ite_false, ite_true, abs_mul]
  norm_num only [abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 8 by norm_num)]
  have h := mul_le_mul_of_nonneg_left (hy r) (abs_nonneg (y r - x r))
  linarith

end

theorem spatial_cardinal_polynomial_coefficient_l1_square_le {d n : ℕ}
    {U : Fin n → Covariate d} (hU : ∀ l r, |U l r| ≤ 2) (i : Fin n) :
    (frameCoefficientL1 (spatialCardinalPolynomial U i)) ^ 2 ≤
      (100 * (d : ℝ)) ^ Fintype.card (SpatialScaleIndex i) *
        ∏ j : SpatialScaleIndex i, spatialSquaredDistance (U i) (U j.val) := by
  rw [spatial_cardinal_polynomial_scale_product]
  have hs := (sq_le_sq₀ (frameCoefficientL1_nonneg _) (Finset.prod_nonneg (fun _ _ => frameCoefficientL1_nonneg _))).mpr
    (frameCoefficientL1_prod Finset.univ (fun j : SpatialScaleIndex i => spatialCardinalAffine (U i)
      (U j.val)))
  apply le_trans hs
  calc
    _ = ∏ j : SpatialScaleIndex i, (frameCoefficientL1 (spatialCardinalAffine (U i) (U j.val))) ^ 2 :=
      by rw [Finset.prod_pow]
    _ ≤ ∏ j : SpatialScaleIndex i, 100 * (d : ℝ) * spatialSquaredDistance (U i) (U j.val) :=
      Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
        (fun j _ => by
          let x := U i
          let y := U j.1
          have hb := spatial_cardinal_affine_coefficient_l1_le x y (hU j.val)
          have hs := (sq_le_sq₀ (frameCoefficientL1_nonneg _) (by positivity)).mpr hb
          have hsum := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
            (f := fun r => |y r - x r|)
          simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at hsum
          change (∑ r, |y r - x r|) ^ 2 ≤ (d : ℝ) * spatialSquaredDistance x y at hsum
          nlinarith)
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

variable {d n D : ℕ} {i : Fin n} (lam : ℝ) {U : Fin n → Covariate d}
  (hU : ∀ l r, |U l r| ≤ 2) (t : SpatialScaleVector i) (ht : t ∈ Ici 0)
  (A : HighFrameIndex d D → HighFrameIndex d D → ℝ)

def spatialMatrixL1 : ℝ :=
  ∑ β, ∑ β', |A β β'|

variable {A}

theorem spatial_matrix_l1_nonnegative :
    0 ≤ spatialMatrixL1 A := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))

theorem spatial_centered_matrix_l1_eq :
    spatialMatrixL1 (spatialCenteredCardinalMatrix (D := D) lam U t) =
      |spatialCardinalScale lam (spatialScaleExtend i t) U i| *
        (∑ β : HighFrameIndex d D, |highFrameCoefficients (spatialCardinalPolynomial U i) β|) ^ 2 := by
  unfold spatialMatrixL1 spatialCenteredCardinalMatrix
  simp_rw [abs_mul]
  rw [show (∑ β : HighFrameIndex d D, ∑ β' : HighFrameIndex d D,
      |spatialCardinalScale lam (spatialScaleExtend i t) U i| *
        |highFrameCoefficients (spatialCardinalPolynomial U i) β| *
        |highFrameCoefficients (spatialCardinalPolynomial U i) β'|) =
      |spatialCardinalScale lam (spatialScaleExtend i t) U i| *
        (∑ β : HighFrameIndex d D, |highFrameCoefficients (spatialCardinalPolynomial U i) β|) *
        (∑ β : HighFrameIndex d D, |highFrameCoefficients (spatialCardinalPolynomial U i) β|) by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.mul_sum]]
  ring

include ht in
theorem spatial_cardinal_scale_nonnegative :
    0 ≤ spatialCardinalScale lam (spatialScaleExtend i t) U i := by
  rw [spatial_cardinal_scale_product]
  exact Finset.prod_nonneg (fun j _ =>
    mul_nonneg (mul_nonneg (ht j) (sq_nonneg _)) (Real.exp_pos _).le)

theorem spatial_cardinal_weight_eq_scale_distance_product :
    spatialCardinalWeight lam (spatialScaleExtend i t) U i =
      spatialCardinalScale lam (spatialScaleExtend i t) U i *
        (∏ j : SpatialScaleIndex i, spatialSquaredDistance (U i) (U j.val)) ^ 2 := by
  rw [spatial_cardinal_weight_scale_product, spatial_cardinal_scale_product, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  unfold spatialUnaryWeight
  ring

include hU ht

end

/-! Actual scale-band spatial integrals used in the interpolation matrix
squared-norm bound. -/

section
variable {d n : ℕ} (hd : 0 < d) {i : Fin n} (lam : ℝ) (x : Covariate d)
  (hx : x ∈ spatialPatchBox d) (t : SpatialScaleVector i) (ht : t ∈ Ici 0)
  (Y : SpatialScaleIndex i → Covariate d)

def anchoredCardinalScale : ℝ :=
  spatialCardinalScale lam (spatialScaleExtend i t) (anchoredPatchConfiguration i x Y) i

theorem anchored_cardinal_scale_product_actual :
    anchoredCardinalScale lam x t Y = ∏ j : SpatialScaleIndex i,
      t j * lam ^ 2 * Real.exp (-(t j * lam * spatialSquaredDistance x (Y j))) := by
  unfold anchoredCardinalScale
  rw [spatial_cardinal_scale_product]
  simp_rw [anchored_configuration_same, anchored_configuration_other]

variable (i)

theorem anchored_cardinal_scale_continuous_actual :
    Continuous (fun z : SpatialScaleVector i × (SpatialScaleIndex i → Covariate d) =>
      anchoredCardinalScale lam x z.1 z.2) := by
  simp_rw [anchored_cardinal_scale_product_actual]
  unfold spatialSquaredDistance
  fun_prop

include ht in
theorem anchored_cardinal_scale_nonnegative_actual :
    0 ≤ anchoredCardinalScale lam x t Y :=
  spatial_cardinal_scale_nonnegative lam t ht

theorem anchored_cardinal_band_scale_joint_integrable {lam T : ℝ}
    (hlam : 0 ≤ lam) (hT : 1 ≤ T) (L : ℝ) (x : Covariate d) :
    Integrable (fun z : SpatialScaleVector i × (SpatialScaleIndex i → Covariate d) =>
      anchoredCardinalScale lam x z.1 z.2)
      ((volume.restrict (spatialScaleDomain i T \ spatialScaleDomain i L)).prod (spatialPatchDesignMeasure i d)) := by
  letI := spatial_scale_measure_finite i T hT
  letI : IsFiniteMeasure (volume.restrict (spatialScaleDomain i T \ spatialScaleDomain i L)) :=
    isFiniteMeasure_of_le (spatialScaleMeasure i T) (Measure.restrict_mono_set volume Set.diff_subset)
  apply Integrable.of_bound (anchored_cardinal_scale_continuous_actual i lam x).aestronglyMeasurable
    ((T ^ 2 * lam ^ 2) ^ Fintype.card (SpatialScaleIndex i))
  filter_upwards [by
    apply (Measure.ae_prod_iff_ae_ae ((spatial_scale_domain_isClosed i T).measurableSet.preimage
      measurable_fst)).mpr
    filter_upwards [ae_restrict_mem ((spatial_scale_domain_isClosed i T).measurableSet.diff
      (spatial_scale_domain_isClosed i L).measurableSet)] with t ht
    exact ae_of_all _ (fun Y => ht.1)] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (anchored_cardinal_scale_nonnegative_actual i lam x z.1 hz.1 z.2),
    anchored_cardinal_scale_product_actual]
  trans ∏ _j : SpatialScaleIndex i, T ^ 2 * lam ^ 2
  · apply Finset.prod_le_prod₀
    · intro j hj
      exact mul_nonneg (mul_nonneg (hz.1 j) (sq_nonneg _)) (Real.exp_pos _).le
    · intro j hj
      have htj := hz.1 j
      have hdist : 0 ≤ spatialSquaredDistance x (z.2 j) := Finset.sum_nonneg (fun r _ => sq_nonneg _)
      have he :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg htj hlam) hdist))
      have hsmall := (spatial_scale_domain_subset_box i T hT hz).2 j
      exact (mul_le_mul_of_nonneg_left he (mul_nonneg htj (sq_nonneg _))).trans
        (by nlinarith)
  simp

def spatialScaleIntegralConstant (d : ℕ) : ℝ :=
  (spatialInterpolationLambda d) ^ 2 * Real.exp (1 / 2) *
    (Real.sqrt (2 * Real.pi / spatialInterpolationLambda d)) ^ d

theorem anchored_cardinal_scale_spatial_integral_product :
    (∫ Y, anchoredCardinalScale lam x t Y ∂spatialPatchDesignMeasure i d) =
      ∏ j : SpatialScaleIndex i, lam ^ 2 * ∫ y in spatialPatchBox d,
        t j * Real.exp (-(t j * lam * spatialSquaredDistance x y)) := by
  simp_rw [anchored_cardinal_scale_product_actual]
  unfold spatialPatchDesignMeasure
  rw [integral_fintype_prod_eq_prod
    (fun (j : SpatialScaleIndex i) (y : Covariate d) =>
      t j * lam ^ 2 * Real.exp (-(t j * lam * spatialSquaredDistance x y)))]
  apply Finset.prod_congr rfl
  intro j hj
  rw [← integral_const_mul]
  ring

include hd hx ht

end

section
variable {d n D : ℕ} (hd : 5 ≤ d) (hn : 2 ≤ n) (i : Fin n) (lam : ℝ) {x : Covariate d}
  {β β' : HighFrameIndex d D} (hx : x ∈ spatialPatchBox d) {L T : ℝ} (hL : 1 ≤ L)
  (hT : 1 ≤ T)
include hd hn hx hL hT in
/-- The actual squared-kernel spatial decay integrated over a true
truncated scale band, with every Fubini exchange justified. -/
theorem anchored_cardinal_band_scale_spatial_integral_bound :
    (∫ Y, (∫ t : SpatialScaleVector i in spatialScaleDomain i T \ spatialScaleDomain i L,
      anchoredCardinalScale (spatialInterpolationLambda d) x t Y) ∂spatialPatchDesignMeasure i d) ≤
      (16 * spatialScaleIntegralConstant d) ^ (n - 1) *
        L ^ (4 - (d : ℝ)) * (1 + Real.log L) ^ (n - 2) := by
  have hdR : (5 : ℝ) ≤ d := by exact_mod_cast hd
  let b : ℝ := ((d : ℝ) - 4) / 2
  have hb : (1 / 2 : ℝ) ≤ b := by bound
  have hpos : 0 < b := by linarith
  have hlam : 0 ≤ spatialInterpolationLambda d := by unfold spatialInterpolationLambda; positivity
  have hjoint := anchored_cardinal_band_scale_joint_integrable i hlam hT L x
  rw [(integral_prod_symm _ hjoint).symm.trans (integral_prod _ hjoint)]
  have hsub : spatialScaleDomain i T \ spatialScaleDomain i L ⊆ Ici 0 \ spatialScaleDomain i L :=
    fun t ht => ⟨ht.1.1, ht.2⟩
  have hμ := Measure.restrict_mono_set (volume : Measure (SpatialScaleVector i)) hsub
  have hpowint := spatial_scale_complement_power_integrable hn i hpos L
  have hpowint' : Integrable (fun t : SpatialScaleVector i => ∏ j, (1 + t j) ^ (-b - 1 : ℝ))
      (volume.restrict (Ici 0 \ spatialScaleDomain i L)) := hpowint
  have hdom : (fun t : SpatialScaleVector i =>
      ∫ Y, anchoredCardinalScale (spatialInterpolationLambda d) x t Y ∂spatialPatchDesignMeasure i d) ≤ᵐ[
        volume.restrict (spatialScaleDomain i T \ spatialScaleDomain i L)]
      (fun t => (spatialScaleIntegralConstant d) ^ Fintype.card (SpatialScaleIndex i) *
        ∏ j, (1 + t j) ^ (-b - 1 : ℝ)) := by
    filter_upwards [ae_restrict_mem ((spatial_scale_domain_isClosed i T).measurableSet.diff
      (spatial_scale_domain_isClosed i L).measurableSet)] with t ht
    have h :
        (∫ Y, anchoredCardinalScale (spatialInterpolationLambda d) x t Y ∂spatialPatchDesignMeasure i d) ≤
          (spatialScaleIntegralConstant d) ^ Fintype.card (SpatialScaleIndex i) *
            ∏ j, (1 + t j) ^ (1 - (d : ℝ) / 2) := by
      have ht := ht.1.1
      rw [anchored_cardinal_scale_spatial_integral_product]
      have h : (∏ j : SpatialScaleIndex i, (spatialInterpolationLambda d) ^ 2 *
          ∫ y in spatialPatchBox d, t j * Real.exp (-(t j * spatialInterpolationLambda d * spatialSquaredDistance x
            y))) ≤
          ∏ j : SpatialScaleIndex i, spatialScaleIntegralConstant d * (1 + t j) ^ (1 - (d : ℝ) / 2) := by
        apply Finset.prod_le_prod₀
        · intro j hj
          apply mul_nonneg (sq_nonneg _)
          apply integral_nonneg
          intro y
          exact mul_nonneg (ht j) (Real.exp_pos _).le
        · intro j hj
          have hdec := mul_le_mul_of_nonneg_left
            (spatial_scale_exponential_patch_integral_decay (by omega) (ht j) hx)
            (sq_nonneg (spatialInterpolationLambda d))
          simpa only [spatialScaleIntegralConstant, mul_assoc] using hdec
      simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] using h
    grind
  have hC : 0 ≤ (spatialScaleIntegralConstant d) ^ Fintype.card (SpatialScaleIndex i) := by
    unfold spatialScaleIntegralConstant
    positivity
  have hfirst := integral_mono_ae hjoint.integral_prod_left ((hpowint'.mono_measure hμ).const_mul _) hdom
  rw [integral_const_mul] at hfirst
  have hmiddle := integral_mono_measure hμ (by
    filter_upwards [ae_restrict_mem (measurableSet_Ici.diff (spatial_scale_domain_isClosed i L).measurableSet)]
      with t ht
    apply Finset.prod_nonneg
    intro j hj
    exact Real.rpow_nonneg (by have htj : (0 : ℝ) ≤ t j := ht.1 j; linarith) _) hpowint
  have hfull := hfirst.trans ((mul_le_mul_of_nonneg_left hmiddle hC).trans (mul_le_mul_of_nonneg_left
    (spatial_scale_complement_power_integral_le hn i hb hL) hC))
  rw [spatial_scale_index_card, show -2 * b = 4 - (d : ℝ) by dsimp [b]; ring] at hfull
  simpa only [mul_pow, mul_assoc, mul_comm, mul_left_comm] using hfull

/-! True squared coefficient norm of actual centered interpolation bands.
The estimates are derived from cardinal polynomial coefficients, Gamma
normalization, weighted Cauchy--Schwarz and Gaussian spatial decay. -/

def centeredCardinalBandMatrix (L T : ℝ)
    (U : Fin n → Covariate d) (β β' : HighFrameIndex d D) : ℝ :=
  ∫ t : SpatialScaleVector i in spatialScaleDomain i T \ spatialScaleDomain i L,
    spatialCenteredCardinalMatrix lam U t β β'

/-- The squared actual centered band matrix is bounded by its actual
scale kernel integral; no desired norm bound is a premise. -/
theorem centered_cardinal_band_matrix_l1_square_le {lam : ℝ}
    (hlam : 0 ≤ lam) {L : ℝ} {T : ℝ} (hT : 1 ≤ T)
    {U : Fin n → Covariate d} (hU : ∀ l r, |U l r| ≤ 2) :
    (spatialMatrixL1 (centeredCardinalBandMatrix (D := D) i lam L T U)) ^ 2 ≤
      (100 * (d : ℝ)) ^ (2 * Fintype.card (SpatialScaleIndex i)) *
        ∫ t : SpatialScaleVector i in spatialScaleDomain i T \ spatialScaleDomain i L,
          spatialCardinalScale lam (spatialScaleExtend i t) U i := by
  let s := spatialScaleDomain i T \ spatialScaleDomain i L
  let C := (100 * (d : ℝ)) ^ (2 * Fintype.card (SpatialScaleIndex i))
  have hs : s ⊆ Ici 0 := fun t ht => ht.1.1
  have hμ : volume.restrict s ≤ spatialScaleMeasure i T := Measure.restrict_mono_set volume Set.sdiff_subset
  have spatial_centered_matrix_cost_integrable :
      Integrable (fun t => spatialMatrixL1 (spatialCenteredCardinalMatrix (D := D) lam U t))
        (spatialScaleMeasure i T) := by
    unfold spatialMatrixL1
    exact integrable_finsetSum _ (fun β _ => integrable_finsetSum _
      (fun β' _ => (spatial_centered_cardinal_matrix_integrable i lam T hT U β β').abs))
  have hscale : Integrable (fun t => spatialCardinalScale lam (spatialScaleExtend i t) U i) (volume.restrict s) := by
    exact ((spatial_centered_cardinal_scale_continuous i lam U).continuousOn.integrableOn_compact
      (spatial_scale_domain_isCompact i T hT)).mono_set Set.sdiff_subset
  have hnn : ∀ᵐ t ∂volume.restrict s, 0 ≤ spatialCardinalScale lam (spatialScaleExtend i t) U i := by
    filter_upwards [ae_restrict_mem ((spatial_scale_domain_isClosed i T).measurableSet.diff
      (spatial_scale_domain_isClosed i L).measurableSet)] with t ht
    exact spatial_cardinal_scale_nonnegative lam t ht.1.1
  have hdom : ∀ᵐ t ∂volume.restrict s,
      (spatialMatrixL1 (spatialCenteredCardinalMatrix (D := D) lam U t)) ^ 2 ≤
        spatialCardinalWeight lam (spatialScaleExtend i t) U i *
          (C * spatialCardinalScale lam (spatialScaleExtend i t) U i) := by
    filter_upwards [ae_restrict_mem ((spatial_scale_domain_isClosed i T).measurableSet.diff
      (spatial_scale_domain_isClosed i L).measurableSet)] with t ht
    have hn := @spatial_cardinal_scale_nonnegative _ _ i lam U t ht.1.1
    have hb := ((sq_le_sq₀ (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
        (frameCoefficientL1_nonneg _)).mpr (highFrameCoefficients_sum_abs_le (D := D))).trans (spatial_cardinal_polynomial_coefficient_l1_square_le hU i)
    rw [spatial_centered_matrix_l1_eq, abs_of_nonneg hn]
    have hprod : 0 ≤ ∏ j : SpatialScaleIndex i, spatialSquaredDistance (U i) (U j.val) :=
      Finset.prod_nonneg (fun j _ => Finset.sum_nonneg (fun r _ => sq_nonneg _))
    apply
      ((sq_le_sq₀ (mul_nonneg hn (sq_nonneg _)) (mul_nonneg hn (mul_nonneg (by positivity) hprod))).mpr
        (mul_le_mul_of_nonneg_left hb hn)).trans_eq
    rw [spatial_cardinal_weight_eq_scale_distance_product]
    ring
  have hcs := integral_square_le_weight_mass_mul
    (spatial_centered_matrix_cost_integrable.mono_measure hμ)
    ((spatial_cardinal_weight_orthant_integrable i hlam U).mono_measure
      (Measure.restrict_mono_set volume hs)) (hscale.const_mul C)

      ((spatial_cardinal_weight_orthant_nonnegative i U).filter_mono
        (ae_mono (Measure.restrict_mono_set volume hs))) (hnn.mono (fun t ht => mul_nonneg (by positivity) ht)) hdom
  have hmass :=
    (integral_mono_measure (Measure.restrict_mono_set volume hs)
      (spatial_cardinal_weight_orthant_nonnegative i U)
      (spatial_cardinal_weight_orthant_integrable i hlam U)).trans
        (spatial_cardinal_weight_orthant_integral_le_one i hlam)
  have hnonneg : 0 ≤ ∫ t in s, C * spatialCardinalScale lam (spatialScaleExtend i t) U i :=
    integral_nonneg_of_ae (hnn.mono (fun t ht => mul_nonneg (by positivity) ht))
  have hbound := hcs.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hmass hnonneg)
  have spatial_centered_band_cost_le_integral_cost :
      spatialMatrixL1 (centeredCardinalBandMatrix (D := D) i lam L T U) ≤
        ∫ t : SpatialScaleVector i in spatialScaleDomain i T \ spatialScaleDomain i L,
          spatialMatrixL1 (spatialCenteredCardinalMatrix (D := D) lam U t) := by
    have hμ : volume.restrict (spatialScaleDomain i T \ spatialScaleDomain i L) ≤ spatialScaleMeasure i T :=
      Measure.restrict_mono_set volume Set.sdiff_subset
    have hi (β β' : HighFrameIndex d D) :=
      (spatial_centered_cardinal_matrix_integrable i lam T hT U β β').mono_measure hμ
    unfold spatialMatrixL1 centeredCardinalBandMatrix
    rw [integral_finsetSum _ (fun β _ => integrable_finsetSum _ (fun β' _ => (hi β β').abs))]
    apply Finset.sum_le_sum
    intro β hβ
    rw [integral_finsetSum _ (fun β' _ => (hi β β').abs)]
    exact Finset.sum_le_sum (fun β' _ => by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun t => spatialCenteredCardinalMatrix lam U t β β'))
  have htriangle := (sq_le_sq₀ (spatial_matrix_l1_nonnegative)
    (integral_nonneg (fun _ => spatial_matrix_l1_nonnegative))).mpr
    spatial_centered_band_cost_le_integral_cost
  exact htriangle.trans (by simpa only [integral_const_mul] using hbound)

theorem anchored_patch_configuration_continuous :
    Continuous (anchoredPatchConfiguration i x) := by
  apply continuous_pi
  intro l
  unfold anchoredPatchConfiguration
  split_ifs <;> fun_prop

def anchoredCenteredCardinalBandMatrix (L T : ℝ) (x : Covariate d)
    (Y : SpatialScaleIndex i → Covariate d) : HighFrameIndex d D → HighFrameIndex d D → ℝ :=
  centeredCardinalBandMatrix i lam L T (anchoredPatchConfiguration i x Y)

theorem anchored_centered_band_matrix_entry_measurable (L T : ℝ)
    (x : Covariate d) (β β' : HighFrameIndex d D) :
    Measurable (fun Y => anchoredCenteredCardinalBandMatrix i lam L T x Y β β') := by
  have anchored_centered_matrix_entry_joint_continuous :
      Continuous (fun z : SpatialScaleVector i × (SpatialScaleIndex i → Covariate d) =>
        spatialCenteredCardinalMatrix lam (anchoredPatchConfiguration i x z.2) z.1 β β') := by
    have hc (γ : HighFrameIndex d D) :
        Continuous (fun z : SpatialScaleVector i × (SpatialScaleIndex i → Covariate d) =>
          highFrameCoefficients (spatialCardinalPolynomial (anchoredPatchConfiguration i x z.2) i) γ) :=
      (spatial_cardinal_polynomial_coefficients_continuous i (polynomialBoxExponent γ.val)).comp
        ((anchored_patch_configuration_continuous i).comp continuous_snd)
    exact ((anchored_cardinal_scale_continuous_actual i lam x).mul (hc β)).mul (hc β')
  exact
    (anchored_centered_matrix_entry_joint_continuous.stronglyMeasurable.integral_prod_left'
      (μ := volume.restrict (spatialScaleDomain i T \ spatialScaleDomain i L))).measurable

include hx in
theorem anchored_patch_configuration_in_box_ae :
    ∀ᵐ Y ∂spatialPatchDesignMeasure i d, ∀ l r, |anchoredPatchConfiguration i x Y l r| ≤ 2 := by
  have hae : ∀ᵐ Y ∂spatialPatchDesignMeasure i d, ∀ j : SpatialScaleIndex i, Y j ∈ spatialPatchBox d := by
    apply ae_all_iff.mpr
    intro j
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : SpatialScaleIndex i => volume.restrict (spatialPatchBox d))
      (i := j)).eventually (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hae] with Y hY
  intro l r
  by_cases hl : l ≠ i
  · have hh := hY ⟨l, hl⟩
    simp only [anchoredPatchConfiguration, dite_eq_left hl]
    apply (abs_le.mpr ⟨hh.1 r, hh.2 r⟩).trans
    norm_num
  · have hli := not_ne_iff.mp hl
    subst l
    rw [anchored_configuration_same]
    exact (abs_le.mpr ⟨hx.1 r, hx.2 r⟩).trans (by norm_num)

theorem anchored_centered_band_matrix_l1_square_integrable
    {lam T : ℝ} (hlam : 0 ≤ lam) (hT : 1 ≤ T) {L : ℝ} {x : Covariate d} (hx : x ∈ spatialPatchBox d) :
    Integrable (fun Y => (spatialMatrixL1 (anchoredCenteredCardinalBandMatrix (D := D) i lam L T x Y)) ^ 2)
      (spatialPatchDesignMeasure i d) := by
  have anchored_centered_band_matrix_l1_square_measurable :
      Measurable (fun Y => (spatialMatrixL1 (anchoredCenteredCardinalBandMatrix (D := D) i lam L T x Y)) ^ 2) := by
    unfold spatialMatrixL1
    exact (Finset.measurable_fun_sum _ (fun β _ => Finset.measurable_fun_sum _
      (fun β' _ => (anchored_centered_band_matrix_entry_measurable i lam L T x β β').abs))).pow_const 2
  apply ((anchored_cardinal_band_scale_joint_integrable i hlam hT L x).integral_prod_right.const_mul
    ((100 * (d : ℝ)) ^ (2 * Fintype.card (SpatialScaleIndex i)))).mono' anchored_centered_band_matrix_l1_square_measurable.aestronglyMeasurable
  filter_upwards [anchored_patch_configuration_in_box_ae i hx] with Y hY
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact centered_cardinal_band_matrix_l1_square_le i hlam hT hY

include hd hn hx hL hT in
/-- Actual fixed-head spatial L² bound for the centered cardinal band.
The constant is explicit and depends only on dimension. -/
theorem anchored_centered_band_matrix_l1_square_integral_le :
    (∫ Y, (spatialMatrixL1 (anchoredCenteredCardinalBandMatrix (D := D) i (spatialInterpolationLambda d) L T x Y)) ^ 2
      ∂spatialPatchDesignMeasure i d) ≤
      ((100 * (d : ℝ)) ^ 2 * 16 * spatialScaleIntegralConstant d) ^ (n - 1) *
        L ^ (4 - (d : ℝ)) * (1 + Real.log L) ^ (n - 2) := by
  have hlam : 0 ≤ spatialInterpolationLambda d := by unfold spatialInterpolationLambda; positivity
  have hdom : (fun Y => (spatialMatrixL1 (anchoredCenteredCardinalBandMatrix (D := D) i (spatialInterpolationLambda d) L T x Y)) ^ 2)
      ≤ᵐ[spatialPatchDesignMeasure i d]
      (fun Y => (100 * (d : ℝ)) ^ (2 * Fintype.card (SpatialScaleIndex i)) *
        ∫ t in spatialScaleDomain i T \ spatialScaleDomain i L,
          anchoredCardinalScale (spatialInterpolationLambda d) x t Y) := by
    filter_upwards [anchored_patch_configuration_in_box_ae i hx] with Y hY
    exact centered_cardinal_band_matrix_l1_square_le i hlam hT hY
  have hfirst := integral_mono_ae (anchored_centered_band_matrix_l1_square_integrable i hlam hT hx)
    ((anchored_cardinal_band_scale_joint_integrable i hlam hT L x).integral_prod_right.const_mul
      ((100 * (d : ℝ)) ^ (2 * Fintype.card (SpatialScaleIndex i)))) hdom
  rw [integral_const_mul, spatial_scale_index_card] at hfirst
  have hfull := hfirst.trans
    (mul_le_mul_of_nonneg_left (anchored_cardinal_band_scale_spatial_integral_bound hd hn i hx hL hT)
      (by positivity : 0 ≤ (100 * (d : ℝ)) ^ (2 * (n - 1))))
  rw [show 2 * (n - 1) = (n - 1) * 2 by omega, pow_mul] at hfull
  simpa only [mul_pow, ← pow_mul, Nat.mul_comm, mul_assoc, mul_comm, mul_left_comm] using hfull

/-! Continuity of the actual integrated cardinal matrices and weights,
including every collision configuration. -/

theorem spatial_centered_cardinal_matrix_joint_continuous :
    Continuous (fun z : (Fin n → Covariate d) × SpatialScaleVector i =>
      spatialCenteredCardinalMatrix lam z.1 z.2 β β') := by
  have hc (γ : HighFrameIndex d D) : Continuous (fun z : (Fin n → Covariate d) × SpatialScaleVector i =>
      highFrameCoefficients (spatialCardinalPolynomial z.1 i) γ) :=
    (spatial_cardinal_polynomial_coefficients_continuous i (polynomialBoxExponent γ.val)).comp continuous_fst
  have spatial_centered_cardinal_scale_joint_continuous :
      Continuous (fun z : (Fin n → Covariate d) × SpatialScaleVector i =>
        spatialCardinalScale lam (spatialScaleExtend i z.2) z.1 i) := by
    simp_rw [spatial_cardinal_scale_product]
    unfold spatialSquaredDistance
    fun_prop
  exact (spatial_centered_cardinal_scale_joint_continuous.mul (hc β)).mul (hc β')

include hT in
theorem integrated_cardinal_matrix_continuous
    (β β' : HighFrameIndex d D) :
    Continuous (fun U : Fin n → Covariate d => integratedCardinalMatrix lam T U β β') := by
  unfold integratedCardinalMatrix spatialScaleMeasure
  apply continuous_finsetSum
  intro i hi
  exact continuous_parametric_integral_of_continuous
    (spatial_centered_cardinal_matrix_joint_continuous i lam)
    (spatial_scale_domain_isCompact i T hT)

include hT

theorem integrated_cardinal_weight_continuous :
    Continuous (fun U : Fin n → Covariate d => integratedCardinalWeight lam T U i) := by
  unfold integratedCardinalWeight spatialScaleMeasure
  exact continuous_parametric_integral_of_continuous
    (by
      simp_rw [spatial_cardinal_weight_scale_product]
      unfold spatialUnaryWeight spatialSquaredDistance
      fun_prop) (spatial_scale_domain_isCompact i T hT)

include hL

theorem integrated_cardinal_band_continuous
    (β β' : HighFrameIndex d D) :
    Continuous (fun U : Fin n → Covariate d =>
      integratedCardinalMatrix lam T U β β' - integratedCardinalMatrix lam L U β β') :=
  (integrated_cardinal_matrix_continuous lam hT β β').sub
    (integrated_cardinal_matrix_continuous lam hL β β')

end

/-! Genuine head splitting of finite product designs. -/

def cardinalHeadSplit {d n : ℕ} (i : Fin n) :
    (Fin n → Covariate d) ≃ᵐ Covariate d × (SpatialScaleIndex i → Covariate d) where
  toFun U := (U i, fun j => U j.val)
  invFun z := anchoredPatchConfiguration i z.1 z.2
  left_inv U := by
    funext j
    change (if h : j ≠ i then U j else U i) = U j
    split_ifs with h
    · rfl
    · exact congrArg U (not_ne_iff.mp h).symm
  right_inv z := by
    apply Prod.ext
    · exact anchored_configuration_same z.1 z.2
    · funext j
      exact anchored_configuration_other z.1 z.2
  measurable_toFun := (measurable_pi_apply i).prodMk
    (Measurable.of_eval (fun j => measurable_pi_apply j.val))
  measurable_invFun := by
    apply Measurable.of_eval
    intro j
    change Measurable (fun z : Covariate d × (SpatialScaleIndex i → Covariate d) =>
      if h : j ≠ i then z.2 ⟨j, h⟩ else z.1)
    split_ifs <;> fun_prop

theorem cardinalHeadSplit_measurePreserving {d n : ℕ} (i : Fin n)
    (μ : Measure (Covariate d)) [SigmaFinite μ] :
    MeasurePreserving (cardinalHeadSplit i) (Measure.pi (fun _ : Fin n => μ))
      (μ.prod (Measure.pi (fun _ : SpatialScaleIndex i => μ))) := by
  letI : Unique {j : Fin n // j = i} :=
    ⟨⟨⟨i, rfl⟩⟩, fun j => Subtype.ext j.property⟩
  have hs := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => μ) (fun j => j = i)
  have heq : (@Measure.pi {j : Fin n // j = i} (fun _ => Covariate d)
      (Subtype.fintype (fun j => j = i)) (fun _ => inferInstance) (fun _ => μ)) =
      Measure.pi (fun _ : {j : Fin n // j = i} => μ) := by
    congr 1
    exact Subsingleton.elim _ _
  rw [heq] at hs
  exact ((measurePreserving_funUnique μ {j : Fin n // j = i}).prod
    (MeasurePreserving.id (Measure.pi (fun _ : SpatialScaleIndex i => μ)))).comp hs

def fullSpatialPatchDesign (d n : ℕ) : Measure (Fin n → Covariate d) :=
  Measure.pi (fun _ : Fin n => volume.restrict (spatialPatchBox d))

instance fullSpatialPatchDesign_finite (d n : ℕ) : IsFiniteMeasure (fullSpatialPatchDesign d n) := by
  unfold fullSpatialPatchDesign
  infer_instance

theorem fullSpatialPatchDesign_split {d n : ℕ} {i : Fin n}
    {f : (Fin n → Covariate d) → ℝ} :
    (∫ U, f U ∂fullSpatialPatchDesign d n) =
      ∫ z : Covariate d × (SpatialScaleIndex i → Covariate d),
        f (anchoredPatchConfiguration i z.1 z.2)
        ∂(volume.restrict (spatialPatchBox d)).prod (spatialPatchDesignMeasure i d) := (((cardinalHeadSplit_measurePreserving i (volume.restrict (spatialPatchBox d))).symm).integral_comp' f).symm

/-! Exact finite-product marginalization and subset kernel lifting on Q^k. -/

section
variable {I E : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace E] {μ : Measure E}

theorem pi_finset_subtype_instance_eq
    {s : Finset I} :
    (@Measure.pi s (fun _ => E) (Subtype.fintype (fun i => i ∈ s))
      (fun _ => inferInstance) (fun _ => μ)) = Measure.pi (fun _ : s => μ) := by
  congr 1
  exact Subsingleton.elim _ _

theorem finite_pi_subset_integral
    [IsFiniteMeasure μ]
    {s : Finset I} (f : (s → E) → ℝ) :
    (∫ U : I → E, f (fun j : s => U j.val) ∂Measure.pi (fun _ : I => μ)) =
      μ.real univ ^ (Fintype.card I - s.card) * ∫ V, f V ∂Measure.pi (fun _ : s => μ) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => E) (fun i => i ∈ s)
  have hp := measurePreserving_piEquivPiSubtypeProd (fun _ : I => μ) (fun i => i ∈ s)
  rw [pi_finset_subtype_instance_eq] at hp
  have he : (∫ U : I → E, f (fun j : s => U j.val) ∂Measure.pi (fun _ : I => μ)) =
      ∫ z : (s → E) × ({i : I // i ∉ s} → E), f z.1
        ∂(Measure.pi (fun _ : s => μ)).prod (Measure.pi (fun _ : {i : I // i ∉ s} => μ)) := by
    have h := hp.symm.integral_comp' (fun U : I → E => f (fun j : s => U j.val))
    have hf (z : (s → E) × ({i : I // i ∉ s} → E)) :
        (fun j : s => e.symm z j.val) = z.1 := by
      funext j
      change (if h : j.val ∈ s then z.1 ⟨j.val, h⟩ else z.2 ⟨j.val, h⟩) = z.1 j
      simp [j.property]
    change (∫ z : (s → E) × ({i : I // i ∉ s} → E), f (fun j : s => e.symm z j.val)
      ∂(Measure.pi (fun _ : s => μ)).prod (Measure.pi (fun _ : {i : I // i ∉ s} => μ))) = _ at h
    simp_rw [hf] at h
    exact h.symm
  rw [he, integral_fun_fst]
  have hc : (Measure.pi (fun _ : {i : I // i ∉ s} => μ)).real univ =
      μ.real univ ^ (Fintype.card I - s.card) := by
    simp only [measureReal_def, Measure.pi_univ, Finset.prod_const, Finset.card_univ,
      ENNReal.toReal_pow]
    rw [Fintype.card_subtype_compl]
    simp
  simp [*]

end

section
variable {I J E : Type*} [Fintype I] [Fintype J] [MeasurableSpace E] {μ : Measure E}
  [SigmaFinite μ] (e : I ≃ J) {d k : ℕ} (s : Finset (Fin k))

def spatialSubsetConfiguration (U : Fin k → Covariate d) : Fin s.card → Covariate d :=
  fun j => U ((Fintype.equivFin s).symm (Fin.cast (Fintype.card_coe s).symm j)).val

variable {s}

theorem spatialSubsetConfiguration_measurable :
    Measurable (spatialSubsetConfiguration (d := d) s) := by
  apply Measurable.of_eval
  intro j
  exact measurable_pi_apply _

theorem finite_pi_reindex_integral
    {f : (J → E) → ℝ} :
    (∫ U : I → E, f (fun j => U (e.symm j)) ∂Measure.pi (fun _ : I => μ)) =
      ∫ V, f V ∂Measure.pi (fun _ : J => μ) := by
  have h := (measurePreserving_piCongrLeft (fun _ : J => μ) e).integral_comp' f
  have he (U : I → E) : (Equiv.piCongrLeft (fun _ : J => E) e) U =
      fun j => U (e.symm j) := by
    funext j
    simp only [Equiv.piCongrLeft_apply_eq_cast, cast_eq]
  simp only [MeasurableEquiv.coe_piCongrLeft] at h
  grind

theorem spatial_subset_square_integral_enumerated
    (f : (Fin s.card → Covariate d) → ℝ) :
    (∫ U : Fin k → Covariate d, f (spatialSubsetConfiguration s U) ^ 2
      ∂fullSpatialPatchDesign d k) = (2 : ℝ) ^ (d * (k - s.card)) *
        ∫ V, f V ^ 2 ∂fullSpatialPatchDesign d s.card := by
  let e := (Fintype.equivFin s).trans (finCongr (Fintype.card_coe s))
  have he (U : Fin k → Covariate d) : spatialSubsetConfiguration s U =
      fun j => (fun l : s => U l.val) (e.symm j) := rfl
  simp_rw [he]
  let f' : (s → Covariate d) → ℝ := fun V => f (fun j => V (e.symm j))
  have spatial_subset_square_integral :
      (∫ U : Fin k → Covariate d, f' (fun j : s => U j.val) ^ 2 ∂fullSpatialPatchDesign d k) =
        (2 : ℝ) ^ (d * (k - s.card)) *
          ∫ V, f' V ^ 2 ∂Measure.pi (fun _ : s => volume.restrict (spatialPatchBox d)) := by
    rw [fullSpatialPatchDesign, finite_pi_subset_integral (fun V => f' V ^ 2)]
    simp only [measureReal_def, Measure.restrict_apply_univ, Fintype.card_fin]
    change (volume.real (spatialPatchBox d)) ^ (k - s.card) * _ = _
    rw [spatialPatchBox_real_volume, ← pow_mul]
  rw [spatial_subset_square_integral,
      finite_pi_reindex_integral e (f := fun V => f V ^ 2)]
  rfl

/-! Actual square-integrability and finite subset-sum energy bounds on Q^k. -/

theorem finite_pi_reindex_integrable
    {f : (J → E) → ℝ}
    (hf : Integrable f (Measure.pi (fun _ : J => μ))) :
    Integrable (fun U : I → E => f (fun j => U (e.symm j))) (Measure.pi (fun _ : I => μ)) := by
  have hp := measurePreserving_piCongrLeft (fun _ : J => μ) e
  have he (U : I → E) : (Equiv.piCongrLeft (fun _ : J => E) e) U =
      fun j => U (e.symm j) := by
    funext j
    simp only [Equiv.piCongrLeft_apply_eq_cast, cast_eq]
  simpa only [Function.comp_def, MeasurableEquiv.coe_piCongrLeft, he] using hp.integrable_comp_of_integrable hf

theorem spatial_subset_square_integrable_enumerated
    {f : (Fin s.card → Covariate d) → ℝ}
    (hf : Integrable (fun V => f V ^ 2) (fullSpatialPatchDesign d s.card)) :
    Integrable (fun U : Fin k → Covariate d => f (spatialSubsetConfiguration s U) ^ 2)
      (fullSpatialPatchDesign d k) := by
  let e := (Fintype.equivFin s).trans (finCongr (Fintype.card_coe s))
  have hi := finite_pi_reindex_integrable e hf
  let I' := Fin k
  let E' := Covariate d
  let μ' := volume.restrict (spatialPatchBox d)
  let f' := (fun V : s → Covariate d => f (fun j => V (e.symm j)) ^ 2)
  have h :
      Integrable (fun U : I' → E' => f' (fun j : s => U j.val)) (Measure.pi (fun _ : I' => μ')) := by
    have hp := measurePreserving_piEquivPiSubtypeProd (fun _ : I' => μ') (fun i => i ∈ s)
    rw [pi_finset_subtype_instance_eq] at hp
    exact hp.integrable_comp_of_integrable (hi.comp_fst _)
  exact h

theorem finite_sum_square_integral_le {I X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : Finset I} {f : I → X → ℝ} {K : ℝ}
    (hm : ∀ i ∈ s, Measurable (f i))
    (hi : ∀ i ∈ s, Integrable (fun x => f i x ^ 2) μ)
    (hK : ∀ i ∈ s, (∫ x, f i x ^ 2 ∂μ) ≤ K) :
    (∫ x, (∑ i ∈ s, f i x) ^ 2 ∂μ) ≤ (s.card : ℝ) ^ 2 * K := by
  classical
  have hb (x : X) : (∑ i ∈ s, f i x) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i x ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq s (fun _ : I => (1 : ℝ)) (fun i => f i x)
  have hu : Integrable (fun x => (s.card : ℝ) * ∑ i ∈ s, f i x ^ 2) μ :=
    (integrable_finsetSum s hi).const_mul _
  have h := integral_mono (by
      apply hu.mono' ((Finset.measurable_fun_sum s hm).pow_const 2).aestronglyMeasurable
      simp [*]) hu hb
  rw [integral_const_mul, integral_finsetSum _ hi] at h
  apply h.trans
  simpa only [Finset.sum_const, nsmul_eq_mul, sq, ← mul_assoc] using mul_le_mul_of_nonneg_left (Finset.sum_le_sum hK) (Nat.cast_nonneg s.card)

/-- This is the exact binomial and unused-coordinate factor in the paper's
subset lift; each selected kernel is integrated over its genuine Q^r law. -/
theorem spatial_subset_sum_square_integral_le {r : ℕ}
    (f : (s : Finset (Fin k)) → (Fin s.card → Covariate d) → ℝ) {K : ℝ}
    (hm : ∀ s ∈ (Finset.univ : Finset (Fin k)).powersetCard r, Measurable (f s))
    (hi : ∀ s ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
      Integrable (fun V => f s V ^ 2) (fullSpatialPatchDesign d s.card))
    (hK : ∀ s ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
      (∫ V, f s V ^ 2 ∂fullSpatialPatchDesign d s.card) ≤ K) :
    (∫ U, (∑ s ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
      f s (spatialSubsetConfiguration s U)) ^ 2 ∂fullSpatialPatchDesign d k) ≤
      (k.choose r : ℝ) ^ 2 * (2 : ℝ) ^ (d * (k - r)) * K := by
  classical
  have h := finite_sum_square_integral_le
    (f := fun s U => f s (spatialSubsetConfiguration s U)) (K := (2 : ℝ) ^ (d * (k - r)) * K)
    (fun s hs => (hm s hs).comp (spatialSubsetConfiguration_measurable))
    (fun s hs => spatial_subset_square_integrable_enumerated (hi s hs))
    (fun s hs => by
      rw [spatial_subset_square_integral_enumerated]
      have hc := (Finset.mem_powersetCard.mp hs).2
      simp [*])
  simpa only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, ← mul_assoc] using h

end

/-! The actual full-design interpolation-weight deficit and its L² bound. -/

section
variable {d n : ℕ} (i : Fin n) (lam : ℝ)

def cardinalWeightDefect (T : ℝ)
    (U : Fin n → Covariate d) : ℝ := 1 - integratedCardinalWeight lam T U i

def cardinalDefectSquareBudget (d n : ℕ) (T : ℝ) : ℝ :=
  (16 * spatialUnaryIntegralConstant d) ^ (n - 1) *
    T ^ (-(d : ℝ)) * (1 + Real.log T) ^ (n - 2)

theorem cardinalWeightDefect_measurable {T : ℝ} (hT : 1 ≤ T) : Measurable (cardinalWeightDefect (d := d) i lam T) :=
  measurable_const.sub (integrated_cardinal_weight_continuous i lam hT).measurable

theorem cardinalWeightDefect_mem_unit {lam : ℝ}
    (hlam : 0 ≤ lam) (T : ℝ) (U : Fin n → Covariate d) :
    cardinalWeightDefect i lam T U ∈ Icc (0 : ℝ) 1 := by
  have h := integrated_cardinal_weight_mem_unit i T hlam U
  unfold cardinalWeightDefect
  grind

end

section
variable {d n : ℕ} (hd : 0 < d) (hn : 2 ≤ n) {i : Fin n} {lam : ℝ} (hlam : 0 ≤ lam)
  {T : ℝ} (hT : 1 ≤ T)
include hlam hT

theorem cardinalWeightDefect_square_integrable :
    Integrable (fun U => cardinalWeightDefect i lam T U ^ 2) (fullSpatialPatchDesign d n) := by
  apply Integrable.of_bound ((cardinalWeightDefect_measurable i lam hT).pow_const 2).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall (fun U => by
    rw [Real.norm_eq_abs, abs_sq]
    have h := cardinalWeightDefect_mem_unit i hlam T U
    nlinarith only [h.1, h.2])

omit hlam
include hd hn

theorem cardinalWeightDefect_full_square_integral_le :
    (∫ U, cardinalWeightDefect i (spatialInterpolationLambda d) T U ^ 2
      ∂fullSpatialPatchDesign d n) ≤ (2 : ℝ) ^ d * cardinalDefectSquareBudget d n T := by
  have hlam : 0 ≤ spatialInterpolationLambda d := by unfold spatialInterpolationLambda; positivity
  have hj :
      Integrable (fun z : Covariate d × (SpatialScaleIndex i → Covariate d) =>
        anchoredCardinalDefect i (spatialInterpolationLambda d) T z.1 z.2 ^ 2)
        ((volume.restrict (spatialPatchBox d)).prod (spatialPatchDesignMeasure i d)) := by
    exact (cardinalHeadSplit_measurePreserving i (volume.restrict
      (spatialPatchBox d))).symm.integrable_comp_of_integrable (cardinalWeightDefect_square_integrable hlam hT)
  rw [fullSpatialPatchDesign_split]
  change (∫ z : Covariate d × (SpatialScaleIndex i → Covariate d),
    anchoredCardinalDefect i (spatialInterpolationLambda d) T z.1 z.2 ^ 2
      ∂(volume.restrict (spatialPatchBox d)).prod (spatialPatchDesignMeasure i d)) ≤ _
  rw [integral_prod _ hj]
  have hb : (fun x => ∫ Y, anchoredCardinalDefect i (spatialInterpolationLambda d) T x Y ^ 2
      ∂spatialPatchDesignMeasure i d) ≤ᵐ[volume.restrict (spatialPatchBox d)]
      (fun _ => cardinalDefectSquareBudget d n T) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hlam : 0 < spatialInterpolationLambda d := by unfold spatialInterpolationLambda; positivity
    apply le_trans (integral_mono_ae (anchored_cardinal_defect_square_integrable hd i hlam)
      (anchored_cardinal_defect_integrable hd i hlam T x) (Filter.Eventually.of_forall fun Y => by
        have hr := anchored_cardinal_defect_mem_unit i hlam.le T x Y
        nlinarith [hr.1, hr.2]))
    apply Eq.trans_le (integral_congr_ae (anchored_cardinal_defect_ae_eq_tail hd i hlam T x))
    exact anchored_cardinal_tail_spatial_integral_bound hd hn i x hx hT
  apply (integral_mono_ae hj.integral_prod_left (integrable_const _) hb).trans_eq
  simp only [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ]
  change volume.real (spatialPatchBox d) * cardinalDefectSquareBudget d n T = _
  rw [spatialPatchBox_real_volume]

end

/-! True full-product spatial L2 bounds for the actual interpolation bands. -/

variable {d n D : ℕ} (hd : 5 ≤ d) (hn : 2 ≤ n) (i : Fin n) (lam : ℝ) {L T : ℝ}
  (hL : 1 ≤ L) (hT : 1 ≤ T) (hLT : L ≤ T) (U : Fin n → Covariate d)
  (β β' : HighFrameIndex d D)
include hL hT hLT

theorem centeredCardinalBandMatrix_eq_difference :
    centeredCardinalBandMatrix i lam L T U β β' =
      (∫ t, spatialCenteredCardinalMatrix lam U t β β' ∂spatialScaleMeasure i T) -
      (∫ t, spatialCenteredCardinalMatrix lam U t β β' ∂spatialScaleMeasure i L) := setIntegral_sdiff (spatial_scale_domain_isClosed i L).measurableSet
    (spatial_centered_cardinal_matrix_integrable i lam T hT U β β')
    (by
      intro t ht
      refine ⟨ht.1, ?_⟩
      exact (show spatialScaleLogSum t ≤ 2 * Real.log L from ht.2).trans
        (mul_le_mul_of_nonneg_left (Real.log_le_log (lt_of_lt_of_le (by norm_num) hL) hLT) (by norm_num)))

theorem centeredCardinalBandMatrix_continuous :
    Continuous (fun U => centeredCardinalBandMatrix i lam L T U β β') := by
  simp_rw [centeredCardinalBandMatrix_eq_difference i lam hL hT hLT]
  exact (continuous_parametric_integral_of_continuous
    (spatial_centered_cardinal_matrix_joint_continuous i lam)
    (spatial_scale_domain_isCompact i T hT)).sub
      (continuous_parametric_integral_of_continuous
        (spatial_centered_cardinal_matrix_joint_continuous i lam)
        (spatial_scale_domain_isCompact i L hL))

def cardinalBandSquareBudget (d n : ℕ) (L : ℝ) : ℝ :=
  ((100 * (d : ℝ)) ^ 2 * 16 * spatialScaleIntegralConstant d) ^ (n - 1) *
    L ^ (4 - (d : ℝ)) * (1 + Real.log L) ^ (n - 2)

include hd hn

theorem centeredCardinalBandMatrix_joint_integrable :
    Integrable (fun z : Covariate d × (SpatialScaleIndex i → Covariate d) =>
      spatialMatrixL1 (anchoredCenteredCardinalBandMatrix (D := D) i
        (spatialInterpolationLambda d) L T z.1 z.2) ^ 2)
      ((volume.restrict (spatialPatchBox d)).prod (spatialPatchDesignMeasure i d)) := by
  let f : Covariate d × (SpatialScaleIndex i → Covariate d) → ℝ := fun z =>
    spatialMatrixL1 (anchoredCenteredCardinalBandMatrix (D := D) i
      (spatialInterpolationLambda d) L T z.1 z.2) ^ 2
  let lam' := spatialInterpolationLambda d
  have centeredCardinalBandMatrix_l1_square_measurable :
      Measurable (fun U : Fin n → Covariate d => spatialMatrixL1 (centeredCardinalBandMatrix
        (D := D) i lam' L T U) ^ 2) := by
    unfold spatialMatrixL1
    exact (Finset.measurable_fun_sum _ (fun β _ => Finset.measurable_fun_sum _
      (fun β' _ => (centeredCardinalBandMatrix_continuous i lam' hL hT hLT β β').measurable.abs))).pow_const 2
  have hm : Measurable f := centeredCardinalBandMatrix_l1_square_measurable.comp (cardinalHeadSplit i).symm.measurable
  have hx : ∀ᵐ x ∂volume.restrict (spatialPatchBox d), x ∈ spatialPatchBox d :=
    ae_restrict_mem measurableSet_Icc
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨hx.mono (fun x hx => anchored_centered_band_matrix_l1_square_integrable i
    (by unfold spatialInterpolationLambda; positivity) hT hx), ?_⟩
  apply (integrable_const (cardinalBandSquareBudget d n L)).mono'
    hm.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  filter_upwards [hx] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  simp only [f, Real.norm_eq_abs, abs_sq]
  exact anchored_centered_band_matrix_l1_square_integral_le hd hn i hx hL hT

theorem centeredCardinalBandMatrix_full_integrable :
    Integrable (fun U => spatialMatrixL1 (centeredCardinalBandMatrix (D := D) i
      (spatialInterpolationLambda d) L T U) ^ 2) (fullSpatialPatchDesign d n) := by
  exact ((cardinalHeadSplit_measurePreserving i (volume.restrict (spatialPatchBox d))).symm.integrable_comp_emb (cardinalHeadSplit i).symm.measurableEmbedding).mp
      (centeredCardinalBandMatrix_joint_integrable hd hn i hL hT hLT)

def globalCardinalBandMatrix (L T : ℝ) (U : Fin n → Covariate d)
    (β β' : HighFrameIndex d D) : ℝ :=
  integratedCardinalMatrix lam T U β β' - integratedCardinalMatrix lam L U β β'

omit hd hn

variable {lam}

theorem globalCardinalBandMatrix_square_le_sum :
    spatialMatrixL1 (globalCardinalBandMatrix (D := D) lam L T U) ^ 2 ≤
      (n : ℝ) * ∑ i, spatialMatrixL1 (centeredCardinalBandMatrix (D := D) i lam L T U) ^ 2 := by
  have he : globalCardinalBandMatrix (D := D) lam L T U =
      fun β β' => ∑ i, centeredCardinalBandMatrix i lam L T U β β' := by
    funext β β'
    simp only [globalCardinalBandMatrix, integratedCardinalMatrix, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ =>
      (centeredCardinalBandMatrix_eq_difference i lam hL hT hLT U β β').symm)
  rw [he]
  let A := (fun i : Fin n => centeredCardinalBandMatrix (D := D) i lam L T U)
  have hsum : spatialMatrixL1 (fun β β' => ∑ i, A i β β') ≤ ∑ i, spatialMatrixL1 (A i) := by
    unfold spatialMatrixL1
    refine LE.le.trans_eq
      (Finset.sum_le_sum (fun β _ => Finset.sum_le_sum (fun β' _ => Finset.abs_sum_le_sum_abs _ _)))
      <| Eq.trans ?_ Finset.sum_comm
    apply Finset.sum_congr rfl
    intro β _
    rw [Finset.sum_comm]
  apply ((sq_le_sq₀ (spatial_matrix_l1_nonnegative)
    (Finset.sum_nonneg (fun i _ => spatial_matrix_l1_nonnegative))).mpr hsum).trans
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin n => (1 : ℝ)) (fun i => spatialMatrixL1 (centeredCardinalBandMatrix (D := D) i lam L T U))

include hd hn

theorem globalCardinalBandMatrix_square_integrable :
    Integrable (fun U : Fin n → Covariate d =>
      spatialMatrixL1 (globalCardinalBandMatrix (D := D) (spatialInterpolationLambda d) L T U) ^ 2)
      (fullSpatialPatchDesign d n) := by
  have hm : Measurable (fun U : Fin n → Covariate d =>
      spatialMatrixL1 (globalCardinalBandMatrix (D := D) (spatialInterpolationLambda d) L T U) ^ 2) := by
    unfold spatialMatrixL1 globalCardinalBandMatrix
    exact (Finset.measurable_fun_sum _ (fun β _ => Finset.measurable_fun_sum _
      (fun β' _ => (integrated_cardinal_band_continuous (spatialInterpolationLambda d) hL hT β β').measurable.abs))).pow_const 2
  apply ((integrable_finsetSum Finset.univ (fun i _ =>
    centeredCardinalBandMatrix_full_integrable (D := D) hd hn i hL hT hLT)).const_mul (n : ℝ)).mono' hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun U => by
    rw [Real.norm_eq_abs, abs_sq]
    exact globalCardinalBandMatrix_square_le_sum hL hT hLT U)

theorem globalCardinalBandMatrix_square_integral_le :
    (∫ U, spatialMatrixL1 (globalCardinalBandMatrix (D := D) (spatialInterpolationLambda d) L T U) ^ 2
      ∂fullSpatialPatchDesign d n) ≤ (n : ℝ) ^ 2 * (2 : ℝ) ^ d * cardinalBandSquareBudget d n L := by
  have hi := (integrable_finsetSum Finset.univ (fun i _ =>
    centeredCardinalBandMatrix_full_integrable (D := D) hd hn i hL hT hLT)).const_mul (n : ℝ)
  have hh := integral_mono (globalCardinalBandMatrix_square_integrable (D := D) hd hn hL hT hLT)
    hi (globalCardinalBandMatrix_square_le_sum hL hT hLT)
  rw [integral_const_mul, integral_finsetSum _ (fun i _ =>
    centeredCardinalBandMatrix_full_integrable (D := D) hd hn i hL hT hLT)] at hh
  apply hh.trans
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ =>
    show (∫ U, spatialMatrixL1 (centeredCardinalBandMatrix (D := D) i
      (spatialInterpolationLambda d) L T U) ^ 2 ∂fullSpatialPatchDesign d n) ≤
      (2 : ℝ) ^ d * cardinalBandSquareBudget d n L by
      rw [fullSpatialPatchDesign_split]
      change (∫ z : Covariate d × (SpatialScaleIndex i → Covariate d),
        spatialMatrixL1 (anchoredCenteredCardinalBandMatrix (D := D) i
          (spatialInterpolationLambda d) L T z.1 z.2) ^ 2
          ∂(volume.restrict (spatialPatchBox d)).prod (spatialPatchDesignMeasure i d)) ≤ _
      rw [integral_prod _ (centeredCardinalBandMatrix_joint_integrable hd hn i hL hT hLT)]
      apply (integral_mono_ae
        (centeredCardinalBandMatrix_joint_integrable (D := D) hd hn i hL hT hLT).integral_prod_left (integrable_const _) (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        exact anchored_centered_band_matrix_l1_square_integral_le hd hn i hx hL hT)).trans_eq
      simp only [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ]
      change volume.real (spatialPatchBox d) * cardinalBandSquareBudget d n L = _
      rw [spatialPatchBox_real_volume])
  convert mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n) using 1 <;> simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] <;> ring

omit hL hLT

end NearlyMinimax
