/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Coupling.CountableLimit
public import DOZZ.Brownian.LastExitAvoidanceStateLimit
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.UniformSpace.UniformEmbedding

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped Classical _root_.ENNReal _root_.NNReal

/-!
# Gaussian radial entrance law

Apply the cylindrical weighted radial identity to the explicit three-coordinate Gaussian density.
The resulting measure is the literal entrance density `DOZZ.conditionedPositiveEntranceDensity`,
including the zero-drift endpoint.
-/

/-- Independent scalar Gaussians have the product of their scalar Lebesgue densities. -/
theorem pi_gaussianReal_withDensity {n : ℕ} (m : Fin n → ℝ) (t : ℝ≥0) (ht : t ≠ 0) :
    Measure.pi (fun i => gaussianReal (m i) t) =
      volume.withDensity (fun z => ∏ i, gaussianPDF (m i) t (z i)) := by
  apply Measure.pi_eq
  intro S hS
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS),
    ← lintegral_indicator (MeasurableSet.univ_pi hS)]
  let f : Fin n → ℝ → ℝ≥0∞ := fun i => (S i).indicator (gaussianPDF (m i) t)
  have hf (i : Fin n) : Measurable (f i) := (measurable_gaussianPDF _ _).indicator (hS i)
  have hpoint (z : Fin n → ℝ) :
      (univ.pi S).indicator (fun z => ∏ i, gaussianPDF (m i) t (z i)) z = ∏ i, f i (z i) := by
    by_cases hz : ∀ i, z i ∈ S i
    · simp [f, Set.mem_univ_pi.mpr, hz]
    · obtain ⟨i, hi⟩ := not_forall.mp hz
      have hz' : z ∉ univ.pi S := fun h => hi (Set.mem_univ_pi.mp h i)
      have hzero : ∏ j, f j (z j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, hi])
      simp [hz', hzero]
  simp_rw [hpoint]
  rw [volume_pi, lintegral_pi_prod_fin n ℝ volume f hf]
  apply Finset.prod_congr rfl
  intro i hi
  rw [gaussianReal_of_var_ne_zero _ ht, withDensity_apply _ (hS i)]
  exact lintegral_indicator (hS i) _

/-- Normalizing constant of the three-dimensional Gaussian heat density. -/
def radialGaussianConstant (t : ℝ) : ℝ := (Real.sqrt (2 * Real.pi * t))⁻¹ ^ 3

/-- Product Gaussian density with a longitudinal mean, written using the Euclidean radius. -/
theorem three_gaussianPDF_product (a : ℝ) (t : ℝ≥0) (ht : t ≠ 0) (z : Fin 3 → ℝ) :
    (∏ i, gaussianPDF (if i = 0 then a * t else 0) t (z i)) =
      ENNReal.ofReal (radialGaussianConstant t) *
        ENNReal.ofReal (Real.exp (-‖WithLp.toLp 2 z‖ ^ 2 / (2 * t) -
          a ^ 2 * t / 2)) * ENNReal.ofReal (Real.exp (a * z 0)) := by
  have hnorm := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 z)
  simp [Fin.sum_univ_succ] at hnorm
  simp only [Fin.prod_univ_three, Fin.isValue, Fin.reduceEq, ite_true, ite_false,
    gaussianPDF, gaussianPDFReal, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by first | positivity | (unfold radialGaussianConstant; positivity)), ← ENNReal.ofReal_mul (by first | positivity | (unfold radialGaussianConstant; positivity))]
  congr 1
  simp only [radialGaussianConstant]
  trans (Real.sqrt (2 * Real.pi * t))⁻¹ ^ 3 *
    Real.exp (-(z 0 - a * t) ^ 2 / (2 * t) +
      (-z 1 ^ 2 / (2 * t) + -z 2 ^ 2 / (2 * t)))
  · rw [Real.exp_add, Real.exp_add]
    ring
  conv_lhs => arg 2; arg 1; equals -‖WithLp.toLp 2 z‖ ^ 2 / (2 * t) - a ^ 2 * t / 2 + a * z 0 =>
    rw [hnorm]
    field_simp
    ring
  rw [Real.exp_add]; ring

/-- The radial angular factor changes the cubic Gaussian constant into `2/(t sqrt(2πt))`. -/
theorem radialGaussianConstant_angular {t : ℝ} (ht : 0 < t) :
    (4 * Real.pi) * radialGaussianConstant t = 2 / (t * Real.sqrt (2 * Real.pi * t)) := by
  unfold radialGaussianConstant
  grind

/-- The explicit entrance-density coefficient equals the Gaussian angular normalizer. -/
theorem radialGaussianConstant_eq_entranceCoefficient {t : ℝ} (ht : 0 < t) :
    (4 * Real.pi) * radialGaussianConstant t = Real.sqrt (2 / Real.pi) * t ^ (-(3 / 2 : ℝ)) := by
  rw [radialGaussianConstant_angular ht]
  conv_rhs => lhs; equals 2 / Real.sqrt (2 * Real.pi) =>
    apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2
    field_simp [Real.sqrt_ne_zero'.mpr (by positivity)]
    rw [Real.sq_sqrt (by positivity)]
  rw [Real.rpow_neg ht.le]
  conv_rhs => rhs; rhs; equals t * Real.sqrt t =>
    conv_lhs => arg 2; equals 1 + 1 / 2 => norm_num
    rw [Real.rpow_add ht, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
  field_simp

/-- Entrance weight extracted from the Gaussian radial integral at positive drift. -/
theorem entranceDensity_eq_radialGaussian {a t y : ℝ} (ha : 0 < a) (ht : 0 < t) (hy : 0 < y) :
    conditionedPositiveEntranceDensity a t y =
      ((4 * Real.pi) * radialGaussianConstant t) *
        Real.exp (-y ^ 2 / (2 * t) - a ^ 2 * t / 2) * (y * Real.sinh (a * y) / a) := by
  rw [radialGaussianConstant_eq_entranceCoefficient ht, conditionedPositiveEntranceDensity]
  grind

/-- The same angular normalizer identifies the Maxwell endpoint. -/
theorem entranceDensity_zero_eq_radialGaussian {t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    conditionedPositiveEntranceDensity 0 t y =
      ((4 * Real.pi) * radialGaussianConstant t) * Real.exp (-y ^ 2 / (2 * t)) * y ^ 2 := by
  rw [conditionedPositiveEntranceDensity_zero_eq_heat ht hy, radialGaussianConstant_angular ht]
  simp only [brownianHeatDensity, ht, ite_true]
  ring

/-- Radial tests of the actual product Gaussian have the explicit entrance density at positive drift. -/
theorem lintegral_three_gaussian_radial_pos (F : ℝ → ℝ≥0∞) (hF : Measurable F)
    (a : ℝ) (ha : 0 < a) (t : ℝ≥0) (ht : 0 < t) :
    (∫⁻ z, F ‖WithLp.toLp 2 z‖ ∂Measure.pi (fun i : Fin 3 =>
      gaussianReal (if i = 0 then a * t else 0) t)) =
      ∫⁻ y in Ioi 0, F y * ENNReal.ofReal (conditionedPositiveEntranceDensity a t y) := by
  have htr : 0 < (t : ℝ) := ht
  have hnorm : Measurable (fun z : Fin 3 → ℝ => F ‖WithLp.toLp 2 z‖) :=
    hF.comp (PiLp.continuous_toLp 2 _).norm.measurable
  let G := fun y => F y * ENNReal.ofReal (Real.exp (-y ^ 2 / (2 * (t : ℝ)) - a ^ 2 * (t : ℝ) / 2))
  have hG : Measurable G := hF.mul (by fun_prop)
  rw [pi_gaussianReal_withDensity _ t ht.ne',
    lintegral_withDensity_eq_lintegral_mul volume (by fun_prop) hnorm]
  simp_rw [Pi.mul_apply, three_gaussianPDF_product a t ht.ne']
  trans ENNReal.ofReal (radialGaussianConstant t) *
    ∫⁻ z : Fin 3 → ℝ, G ‖WithLp.toLp 2 z‖ * ENNReal.ofReal (Real.exp (a * z 0))
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    grind
  rw [lintegral_three_radial_exp G hG a ha.ne', ← mul_assoc,
    ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only [G]
  conv_rhs => rw [entranceDensity_eq_radialGaussian ha htr hy]
  conv_rhs => rw [ENNReal.ofReal_mul (by first | positivity | (unfold radialGaussianConstant; positivity)),
    ENNReal.ofReal_mul (by first | positivity | (unfold radialGaussianConstant; positivity)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.pi)]
  ring

/-- Maxwell endpoint of the same product-Gaussian radial identity. -/
theorem lintegral_three_gaussian_radial_zero (F : ℝ → ℝ≥0∞) (hF : Measurable F)
    (t : ℝ≥0) (ht : 0 < t) :
    (∫⁻ z, F ‖WithLp.toLp 2 z‖ ∂Measure.pi (fun _ : Fin 3 => gaussianReal 0 t)) =
      ∫⁻ y in Ioi 0, F y * ENNReal.ofReal (conditionedPositiveEntranceDensity 0 t y) := by
  have hpdf : Measurable (fun z : Fin 3 → ℝ => ∏ i, gaussianPDF 0 t (z i)) := by
    fun_prop
  have hnorm : Measurable (fun z : Fin 3 → ℝ => F ‖WithLp.toLp 2 z‖) :=
    hF.comp (PiLp.continuous_toLp 2 _).norm.measurable
  let G := fun y => F y * ENNReal.ofReal (Real.exp (-y ^ 2 / (2 * t)))
  have hG : Measurable G := hF.mul (by fun_prop)
  have hproduct (z : Fin 3 → ℝ) : (∏ i, gaussianPDF 0 t (z i)) =
      ENNReal.ofReal (radialGaussianConstant t) * ENNReal.ofReal (Real.exp (-‖WithLp.toLp 2 z‖ ^ 2 / (2 * t))) := by
    simpa using three_gaussianPDF_product 0 t ht.ne' z
  rw [pi_gaussianReal_withDensity _ t ht.ne',
    lintegral_withDensity_eq_lintegral_mul volume hpdf hnorm]
  simp_rw [Pi.mul_apply, hproduct]
  trans ENNReal.ofReal (radialGaussianConstant t) * ∫⁻ z : Fin 3 → ℝ, G ‖WithLp.toLp 2 z‖
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    grind
  rw [lintegral_three_radial_zero G hG, ← mul_assoc,
    ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only [G]
  conv_rhs => rw [entranceDensity_zero_eq_radialGaussian (t := (t : ℝ)) (show 0 < (t : ℝ) from ht) hy]
  conv_rhs => rw [ENNReal.ofReal_mul (by first | positivity | (unfold radialGaussianConstant; positivity)),
    ENNReal.ofReal_mul (by first | positivity | (unfold radialGaussianConstant; positivity)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.pi)]
  ring

/-- The entrance density has no mass at nonpositive radii. -/
theorem entranceDensity_eq_zero_of_nonpositive (a t y : ℝ) (hy : y ≤ 0) :
    conditionedPositiveEntranceDensity a t y = 0 := by
  simp [conditionedPositiveEntranceDensity, not_lt.mpr hy]

/-- The restricted radial integral equals the full literal entrance-density integral. -/
theorem lintegral_entranceDensity_Ioi (F : ℝ → ℝ≥0∞) (a t : ℝ) :
    (∫⁻ y in Ioi 0, F y * ENNReal.ofReal (conditionedPositiveEntranceDensity a t y)) =
      ∫⁻ y, F y * ENNReal.ofReal (conditionedPositiveEntranceDensity a t y) := by
  apply setLIntegral_eq_of_support_subset
  intro y hy
  by_contra hpos
  exact hy (by simp [entranceDensity_eq_zero_of_nonpositive a t y (le_of_not_gt hpos)])

/-- Gaussian norm pushforward equals the actual entrance-density measure. -/
theorem three_gaussian_norm_map_eq_entrance (a : ℝ) (ha : 0 ≤ a) (t : ℝ≥0) (ht : 0 < t) :
    (Measure.pi (fun i : Fin 3 => gaussianReal (if i = 0 then a * t else 0) t)).map
      (‖WithLp.toLp 2 ·‖) = conditionedPositiveEntranceMeasure a t := by
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF (PiLp.continuous_toLp 2 _).norm.measurable]
  conv_lhs => equals ∫⁻ y in Ioi 0, F y * ENNReal.ofReal (conditionedPositiveEntranceDensity a t y) =>
    rcases ha.eq_or_lt with rfl | hapos
    · simpa using lintegral_three_gaussian_radial_zero F hF t ht
    · exact lintegral_three_gaussian_radial_pos F hF a hapos t ht
  rw [lintegral_entranceDensity_Ioi, conditionedPositiveEntranceMeasure, lintegral_withDensity_eq_lintegral_mul volume
    (measurable_conditionedPositiveEntranceDensity_arg a t).ennreal_ofReal hF]
  apply lintegral_congr
  intro y
  exact mul_comm _ _

/-- Nonnegative tests for the axis-centered Gaussian BES(3) transition. -/
theorem lintegral_three_gaussian_axis_transition (x : ℝ) (hx : 0 < x)
    (t : ℝ≥0) (ht : 0 < t) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F ‖WithLp.toLp 2 z‖ ∂Measure.pi (fun i : Fin 3 =>
      gaussianReal (if i = 0 then x else 0) t)) =
      ∫⁻ y, F y * ENNReal.ofReal (conditionedPositiveTransitionDensity 0 t x y) := by
  /- An axis-centered Gaussian norm has the zero-drift BES(3) transition law from its positive mean. -/
  rw [← lintegral_map hF (PiLp.continuous_toLp 2 _).norm.measurable]
  conv_lhs => lhs; equals conditionedPositiveTransitionMeasure 0 t x =>
    have htr : 0 < (t : ℝ) := ht
    have ha : 0 < x / (t : ℝ) := div_pos hx htr
    have hmean : x / (t : ℝ) * (t : ℝ) = x := div_mul_cancel₀ _ htr.ne'
    have h := three_gaussian_norm_map_eq_entrance (x / (t : ℝ)) ha.le t ht
    rw [hmean] at h
    rw [h, conditionedPositiveEntranceMeasure, conditionedPositiveTransitionMeasure]
    apply withDensity_congr_ae
    filter_upwards [] with y
    by_cases hy : 0 < y
    · rw [conditionedPositiveEntranceDensity_eq_zeroDriftTransition ha htr hy, hmean]
    · simp [entranceDensity_eq_zero_of_nonpositive _ _ _ (le_of_not_gt hy),
        conditionedPositiveTransitionDensity, hy]
  rw [conditionedPositiveTransitionMeasure, lintegral_withDensity_eq_lintegral_mul volume
    (show Measurable (fun y : ℝ => ENNReal.ofReal (conditionedPositiveTransitionDensity 0 t x y)) from
      ((measurable_conditionedPositiveTransitionDensity_pair 0 t).comp
        (measurable_const.prodMk measurable_id)).ennreal_ofReal) hF]
  apply lintegral_congr
  intro y
  exact mul_comm _ _

/-- The reflected path's entrance tests retain the literal signed state. -/
theorem negativeRogersPitmanWienerMeasure_lintegral_eval (a : ℝ) (ha : 0 ≤ a)
    (t : ℝ≥0) (ht : 0 < t) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F (p t) ∂negativeRogersPitmanWienerMeasure a) =
      ∫⁻ y, F (-y) * ENNReal.ofReal (conditionedPositiveEntranceDensity a t y) := by
  /- Reflection gives the negative conditioned entrance marginal on the original path carrier. -/
  have negativeRogersPitmanWienerMeasure_eval_eq_entrance :
      (negativeRogersPitmanWienerMeasure a).map (· t) =
        (conditionedPositiveEntranceMeasure a t).map Neg.neg := by
    rw [← three_gaussian_norm_map_eq_entrance a ha t ht, ← rogersPitmanWienerMeasure_eval_map,
      rogersPitmanWienerMeasure, negativeRogersPitmanWienerMeasure,
      rogersPitmanEntranceMeasure, negativeRogersPitmanEntranceMeasure,
      Measure.map_map (ContinuousMap.measurable_eval t) (measurable_negativeRogersPitmanPath a),
      Measure.map_map (ContinuousMap.measurable_eval t) (measurable_rogersPitmanPath a),
      Measure.map_map measurable_neg ((ContinuousMap.measurable_eval t).comp (measurable_rogersPitmanPath a))]
    rfl
  rw [← lintegral_map hF (ContinuousMap.measurable_eval t),
    negativeRogersPitmanWienerMeasure_eval_eq_entrance,
    lintegral_map hF measurable_neg, conditionedPositiveEntranceMeasure,
    lintegral_withDensity_eq_lintegral_mul volume
      (measurable_conditionedPositiveEntranceDensity_arg a t).ennreal_ofReal
      (show Measurable (fun y : ℝ => F (-y)) from hF.comp measurable_neg)]
  apply lintegral_congr
  intro y
  exact mul_comm _ _

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped Classical _root_.ENNReal _root_.NNReal RealInnerProductSpace

/-!
# Rotation and the radial Gaussian transition

The Cartesian Gaussian heat law is invariant under every real linear isometry. Reflecting a
positive starting vector onto the first axis reduces its norm transition to cylindrical integration.
-/

/-- The actual centered three-dimensional Gaussian increment law on Euclidean space. -/
def radialGaussianVectorMeasure (t : ℝ≥0) : Measure (EuclideanSpace ℝ (Fin 3)) :=
  (Measure.pi (fun _ : Fin 3 => gaussianReal 0 t)).map (WithLp.toLp 2)

instance isProbabilityMeasure_radialGaussianVectorMeasure (t : ℝ≥0) :
    IsProbabilityMeasure (radialGaussianVectorMeasure t) :=
by
  exact (Measure.isProbabilityMeasure_map_iff (PiLp.continuous_toLp 2 _).measurable.aemeasurable).mpr inferInstance

/-- Cartesian density of the centered vector law in its Euclidean carrier. -/
theorem lintegral_radialGaussianVectorMeasure (t : ℝ≥0) (ht : 0 < t)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ w, f w ∂radialGaussianVectorMeasure t) =
      ∫⁻ w, (ENNReal.ofReal (radialGaussianConstant t) *
        ENNReal.ofReal (Real.exp (-‖w‖ ^ 2 / (2 * t)))) * f w := by
  rw [radialGaussianVectorMeasure, lintegral_map hf (PiLp.continuous_toLp 2 _).measurable,
    pi_gaussianReal_withDensity _ t ht.ne',
    lintegral_withDensity_eq_lintegral_mul volume (by fun_prop) (show Measurable (fun z : Fin 3 → ℝ => f (WithLp.toLp 2 z)) from hf.comp (PiLp.continuous_toLp 2 _).measurable)]
  have hproduct (z : Fin 3 → ℝ) : (∏ i, gaussianPDF 0 t (z i)) =
      ENNReal.ofReal (radialGaussianConstant t) * ENNReal.ofReal (Real.exp (-‖WithLp.toLp 2 z‖ ^ 2 / (2 * t))) := by
    simpa using three_gaussianPDF_product 0 t ht.ne' z
  simp_rw [Pi.mul_apply, hproduct]
  exact (PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp
    (show Measurable (fun w =>
      (ENNReal.ofReal (radialGaussianConstant t) *
        ENNReal.ofReal (Real.exp (-‖w‖ ^ 2 / (2 * t)))) * f w) from
      (measurable_const.mul (by fun_prop)).mul hf)

/-- Rotations and reflections preserve the actual centered Gaussian law. -/
theorem radialGaussianVectorMeasure_map_isometry (t : ℝ≥0) (ht : 0 < t)
    (L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    (radialGaussianVectorMeasure t).map L = radialGaussianVectorMeasure t := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf L.continuous.measurable,
    lintegral_radialGaussianVectorMeasure t ht _ (show Measurable (fun w => f (L w)) from hf.comp L.continuous.measurable),
    lintegral_radialGaussianVectorMeasure t ht f hf]
  have hm : Measurable (fun w =>
      (ENNReal.ofReal (radialGaussianConstant t) *
        ENNReal.ofReal (Real.exp (-‖w‖ ^ 2 / (2 * t)))) * f w) :=
    (measurable_const.mul (by fun_prop)).mul hf
  simpa using L.measurePreserving.lintegral_comp hm

/-- The nonnegative first-axis vector of a given radius. -/
def radialAxisVector (x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i => if i = 0 then x else 0)

/-- Its Euclidean norm is exactly the absolute radius. -/
theorem norm_radialAxisVector (x : ℝ) : ‖radialAxisVector x‖ = |x| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  simp [EuclideanSpace.real_norm_sq_eq, sq_abs, radialAxisVector]

/-- A Householder reflection sends every vector to the positive longitudinal axis. -/
theorem exists_radialAxisIsometry (z : EuclideanSpace ℝ (Fin 3)) :
    ∃ L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      L z = radialAxisVector ‖z‖ := by
  refine ⟨Submodule.reflection (ℝ ∙ (z - radialAxisVector ‖z‖))ᗮ, ?_⟩
  apply Submodule.reflection_sub
  rw [norm_radialAxisVector, abs_of_nonneg (norm_nonneg _)]

/-- Rotating the mean preserves every norm test, as an identity of actual Gaussian integrals. -/
theorem lintegral_radialGaussian_rotate_mean (z : EuclideanSpace ℝ (Fin 3))
    (t : ℝ≥0) (ht : 0 < t) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ w, F ‖z + w‖ ∂radialGaussianVectorMeasure t) =
      ∫⁻ w, F ‖radialAxisVector ‖z‖ + w‖ ∂radialGaussianVectorMeasure t := by
  obtain ⟨L, hL⟩ := exists_radialAxisIsometry z
  trans ∫⁻ w, F ‖radialAxisVector ‖z‖ + L w‖ ∂radialGaussianVectorMeasure t
  · apply lintegral_congr
    intro w
    rw [← hL, ← map_add, L.norm_map]
  rw [← lintegral_map (show Measurable (F ‖radialAxisVector ‖z‖ + ·‖) from
    hF.comp (continuous_const.add continuous_id).norm.measurable) L.continuous.measurable,
    radialGaussianVectorMeasure_map_isometry t ht L]

/-- Axis translation of the centered Cartesian Gaussian gives the actual independent shifted law. -/
theorem radialGaussianVectorMeasure_axis_add_map (x : ℝ) (t : ℝ≥0) :
    (radialGaussianVectorMeasure t).map (radialAxisVector x + ·) =
      (Measure.pi (fun i : Fin 3 => gaussianReal (if i = 0 then x else 0) t)).map (WithLp.toLp 2) := by
  conv_rhs => rhs; equals (Measure.pi (fun _ => gaussianReal 0 t)).map (fun z : Fin 3 → ℝ => fun i => z i + (if i = 0 then x else 0)) =>
    symm
    rw [Measure.pi_map_pi (f := fun i u => u + (if i = 0 then x else 0))
      (fun _ => (measurable_id.add_const _).aemeasurable)]
    congr 1
    funext i
    simpa using gaussianReal_map_add_const (μ := 0) (if i = 0 then x else 0)
  rw [radialGaussianVectorMeasure,
    Measure.map_map (PiLp.continuous_toLp 2 _).measurable (measurable_pi_iff.mpr fun i => (measurable_pi_apply i).add_const _), Measure.map_map (show Measurable (fun w : EuclideanSpace ℝ (Fin 3) => radialAxisVector x + w) from
    (continuous_const.add continuous_id).measurable) (PiLp.continuous_toLp 2 _).measurable]
  ac_rfl

/-- The ordinary Brownian Gaussian increment has the exact BES(3) norm kernel from every nonzero vector. -/
theorem lintegral_radialGaussian_transition (z : EuclideanSpace ℝ (Fin 3)) (hz : z ≠ 0)
    (t : ℝ≥0) (ht : 0 < t) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ w, F ‖z + w‖ ∂radialGaussianVectorMeasure t) =
      ∫⁻ y, F y * ENNReal.ofReal (conditionedPositiveTransitionDensity 0 t ‖z‖ y) := by
  rw [lintegral_radialGaussian_rotate_mean z t ht F hF, ← lintegral_map (show Measurable (fun w : EuclideanSpace ℝ (Fin 3) => F ‖w‖) from hF.comp continuous_norm.measurable) (show Measurable (fun w : EuclideanSpace ℝ (Fin 3) => radialAxisVector ‖z‖ + w) from
        (continuous_const.add continuous_id).measurable),
    radialGaussianVectorMeasure_axis_add_map, lintegral_map (show Measurable (fun w : EuclideanSpace ℝ (Fin 3) => F ‖w‖) from hF.comp continuous_norm.measurable)
        (PiLp.continuous_toLp 2 _).measurable]
  exact lintegral_three_gaussian_axis_transition _ (norm_pos_iff.mpr hz) t ht F hF

/-- Isotropic Gaussian heat density on the actual Euclidean carrier. -/
def radialGaussianVectorDensity (t : ℝ≥0) (w : EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞ :=
  ENNReal.ofReal (radialGaussianConstant t) *
    ENNReal.ofReal (Real.exp (-‖w‖ ^ 2 / (2 * (t : ℝ))))

/-- The heat density is measurable, including external spatial parameters. -/
theorem measurable_radialGaussianVectorDensity (t : ℝ≥0) :
    Measurable (radialGaussianVectorDensity t) := by
  unfold radialGaussianVectorDensity
  fun_prop

/-- The isotropic heat density is even. -/
theorem radialGaussianVectorDensity_neg (t : ℝ≥0) (w : EuclideanSpace ℝ (Fin 3)) :
    radialGaussianVectorDensity t (-w) = radialGaussianVectorDensity t w := by
  simp [radialGaussianVectorDensity, norm_neg]

/-- Translating the actual Gaussian increment gives the literal heat kernel from the chosen start. -/
theorem radialGaussianVectorMeasure_add_map_eq_density (z : EuclideanSpace ℝ (Fin 3))
    (t : ℝ≥0) (ht : 0 < t) :
    (radialGaussianVectorMeasure t).map (z + ·) =
      volume.withDensity
        (fun w => radialGaussianVectorDensity t (w - z)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (show Measurable (z + ·) from (continuous_const.add continuous_id).measurable),
    lintegral_radialGaussianVectorMeasure t ht _ (show Measurable (fun w => f (z + w)) from
      hf.comp (continuous_const.add continuous_id).measurable),
    lintegral_withDensity_eq_lintegral_mul volume
      (show Measurable (fun w => radialGaussianVectorDensity t (w - z)) from
        (measurable_radialGaussianVectorDensity t).comp (measurable_id.sub_const z)) hf]
  simpa [add_sub_cancel_left, radialGaussianVectorDensity, Pi.mul_apply] using (measurePreserving_add_left volume z).lintegral_comp (((measurable_radialGaussianVectorDensity t).comp (measurable_id.sub_const z)).mul hf)

/-- Radial heat convolution depends only on the radius of the starting vector. -/
def radialHeatConvolution (t : ℝ≥0) (F : ℝ → ℝ≥0∞)
    (z : EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞ :=
  ∫⁻ w, F ‖z + w‖ ∂radialGaussianVectorMeasure t

/-- The actual convolution is measurable in the starting vector. -/
theorem measurable_radialHeatConvolution (t : ℝ≥0) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    Measurable (radialHeatConvolution t F) := Measurable.lintegral_prod_right (hF.comp (continuous_fst.add continuous_snd).norm.measurable)

/-- Equal starting radii give exactly the same radial heat convolution. -/
theorem radialHeatConvolution_eq_of_norm_eq (t : ℝ≥0) (ht : 0 < t)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) (z w : EuclideanSpace ℝ (Fin 3)) (hzw : ‖z‖ = ‖w‖) :
    radialHeatConvolution t F z = radialHeatConvolution t F w := by
  unfold radialHeatConvolution
  rw [lintegral_radialGaussian_rotate_mean z t ht F hF,
    lintegral_radialGaussian_rotate_mean w t ht F hF, hzw]

/-- The same convolution uses the reversed heat density pointwise. -/
theorem lintegral_radial_heat_density_reverse (t : ℝ≥0) (ht : 0 < t)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) (z : EuclideanSpace ℝ (Fin 3)) :
    (∫⁻ w, radialGaussianVectorDensity t (z - w) * F ‖w‖) = radialHeatConvolution t F z := by
  /- Cartesian heat convolution of a radial profile is its actual Gaussian radial convolution. -/
  have lintegral_radial_heat_density :
      (∫⁻ w, radialGaussianVectorDensity t (w - z) * F ‖w‖) = radialHeatConvolution t F z := by
    erw [← lintegral_withDensity_eq_lintegral_mul volume
      (show Measurable (fun w => radialGaussianVectorDensity t (w - z)) from
        (measurable_radialGaussianVectorDensity t).comp (measurable_id.sub_const z))
      (show Measurable (F ‖·‖) from hF.comp continuous_norm.measurable),
      ← radialGaussianVectorMeasure_add_map_eq_density z t ht,
      lintegral_map (show Measurable (fun w : EuclideanSpace ℝ (Fin 3) => F ‖w‖) from hF.comp continuous_norm.measurable)
        (show Measurable (fun w => z + w) from (continuous_const.add continuous_id).measurable)]
    rfl
  refine Eq.trans ?_ (lintegral_radial_heat_density)
  apply lintegral_congr
  intro w
  rw [← neg_sub, radialGaussianVectorDensity_neg]

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace Topology
open scoped Classical _root_.ENNReal _root_.NNReal Uniformity

/-!
# Extension of an ordered rational-drift family

The drift-gap bounds give uniform continuity into the complete compact-open path carrier.
Extend the clipped rational family through its dense embedding into real drifts. Monotone
rational floor approximations transfer both order bounds and provide a jointly measurable
real-parameter family, with the zero family used outside the measurable order event.
-/

/-- A monotone rational approximation from below, at mesh `1/(n+1)`. -/
def couplingRationalApprox (n : ℕ) (a : ℝ) : ℚ :=
  (⌊((n : ℝ) + 1) * a⌋ : ℚ) / ((n : ℚ) + 1)

theorem couplingRationalApprox_cast (n : ℕ) (a : ℝ) :
    couplingRationalApprox n a =
      (⌊(n + 1) * a⌋ : ℝ) / (n + 1) := by
  simp [couplingRationalApprox, Rat.cast_div, Rat.cast_intCast, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]

/-- The deterministic mesh error is bounded independently of the drift. -/
theorem couplingRationalApprox_error (n : ℕ) (a : ℝ) :
    0 ≤ a - couplingRationalApprox n a ∧
      a - couplingRationalApprox n a < 1 / (n + 1) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  rw [couplingRationalApprox_cast]
  have hhi := Int.lt_floor_add_one (((n : ℝ) + 1) * a)
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hn).mpr (by simpa [mul_comm] using Int.floor_le (((n : ℝ) + 1) * a)))
  · apply (lt_div_iff₀ hn).mpr
    have he : (a - (⌊(n + 1) * a⌋) / (n + 1)) *
        (n + 1) = (n + 1) * a - (⌊(n + 1) * a⌋) := by
      field_simp
    linarith

theorem couplingRationalApprox_mono (n : ℕ) : Monotone (couplingRationalApprox n) := by
  intro a b hab
  unfold couplingRationalApprox
  gcongr

/-- The floor approximation converges at every real drift. -/
theorem couplingRationalApprox_tendsto (a : ℝ) :
    Tendsto (fun n => (couplingRationalApprox n a : ℝ)) atTop (𝓝 a) := by
  simpa using (tendsto_const_nhds (x := a)).sub (squeeze_zero (fun n => (couplingRationalApprox_error n a).1)
    (fun n => (couplingRationalApprox_error n a).2.le)
    tendsto_one_div_add_atTop_nhds_zero_nat)

/-- Every mesh selector is measurable; its countable range is essential below. -/
theorem measurable_couplingRationalApprox (n : ℕ) : Measurable (couplingRationalApprox n) := by
  exact (measurable_of_countable (fun k : ℤ => k / ((n : ℚ) + 1))).comp (Int.measurable_floor.comp (measurable_const.mul measurable_id))

/-- The uniform extension through the dense rational embedding. -/
def rationalPathExtension (F : ℚ → BrownianPath) : ℝ → BrownianPath :=
  Rat.isDenseEmbedding_coe_real.isDenseInducing.extend F

theorem rationalPathExtension_rat
    {F : ℚ → BrownianPath} (hF : UniformContinuous F) (q : ℚ) :
    rationalPathExtension F q = F q :=
  uniformly_extend_of_ind Rat.isUniformEmbedding_coe_real.isUniformInducing
    Rat.denseRange_cast hF q

/-- The extension is the compact-time limit along the explicit monotone mesh selectors. -/
theorem rationalPathExtension_approx_tendsto
    {F : ℚ → BrownianPath} (hF : UniformContinuous F) (a : ℝ) :
    Tendsto (fun n => F (couplingRationalApprox n a)) atTop
      (𝓝 (rationalPathExtension F a)) := by
  have uniformContinuous_rationalPathExtension : UniformContinuous (rationalPathExtension F) := uniformContinuous_uniformly_extend Rat.isUniformEmbedding_coe_real.isUniformInducing
    Rat.denseRange_cast hF
  simpa [Function.comp_def, rationalPathExtension_rat hF] using (uniformContinuous_rationalPathExtension).continuous.continuousAt.tendsto.comp
    (couplingRationalApprox_tendsto a)

/-- Global rational order and drift-gap estimates persist under the extension. -/
theorem rationalPathExtension_order
    {F : ℚ → BrownianPath} (hF : UniformContinuous F)
    (horder : ∀ q r : ℚ, q ≤ r → ∀ t : ℝ≥0,
      F r t ≤ F q t ∧ F q t ≤ F r t + (r - q) * t) :
    ∀ a b : ℝ, a ≤ b → ∀ t : ℝ≥0,
      rationalPathExtension F b t ≤ rationalPathExtension F a t ∧
        rationalPathExtension F a t ≤
          rationalPathExtension F b t + (b - a) * t := by
  intro a b hab t
  have ha := (continuous_eval_const t).continuousAt.tendsto.comp
    (rationalPathExtension_approx_tendsto hF a)
  have hb := (continuous_eval_const t).continuousAt.tendsto.comp
    (rationalPathExtension_approx_tendsto hF b)
  constructor
  · exact le_of_tendsto_of_tendsto hb ha (Eventually.of_forall fun n =>
      (horder _ _ (couplingRationalApprox_mono n hab) t).1)
  · exact le_of_tendsto_of_tendsto ha (hb.add (((couplingRationalApprox_tendsto b).sub
    (couplingRationalApprox_tendsto a)).mul_const (t : ℝ))) (Eventually.of_forall fun n =>
      (horder _ _ (couplingRationalApprox_mono n hab) t).2)

/-- Extend a rational family constantly below zero before extending its parameter carrier. -/
def clippedRationalPathFamily (F : ℚ → BrownianPath) (q : ℚ) : BrownianPath := F (max q 0)

/-- The constant negative-drift part satisfies the same global drift-gap bounds. -/
theorem clippedRationalPathFamily_order
    {F : ℚ → BrownianPath}
    (hF : F ∈ negativeEntranceOrderSet ((↑))) :
    ∀ q r : ℚ, q ≤ r → ∀ t : ℝ≥0,
      clippedRationalPathFamily F r t ≤ clippedRationalPathFamily F q t ∧
        clippedRationalPathFamily F q t ≤ clippedRationalPathFamily F r t +
          (r - q) * t := by
  intro q r hqr t
  have hqrR : (q : ℝ) ≤ r := by exact_mod_cast hqr
  by_cases hr : r ≤ 0
  · have hq := hqr.trans hr
    simp only [clippedRationalPathFamily, max_eq_right hr, max_eq_right hq]
    exact ⟨le_rfl, le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hqrR) t.2)⟩
  · have hr0 := (lt_of_not_ge hr).le
    by_cases hq : q ≤ 0
    · have hqR : (q : ℝ) ≤ 0 := by exact_mod_cast hq
      have hrR : 0 ≤ (r : ℝ) := by exact_mod_cast hr0
      have h := hF 0 r (by norm_num) (by simpa using hrR) t
      simp only [clippedRationalPathFamily, max_eq_left hr0, max_eq_right hq]
      constructor
      · exact h.1
      · have hgap := h.2
        simp only [Rat.cast_zero, sub_zero] at hgap
        nlinarith
    · have hq0 := (lt_of_not_ge hq).le
      simpa only [clippedRationalPathFamily, max_eq_left hr0, max_eq_left hq0]
        using hF q r (by exact_mod_cast hq0) hqrR t

/-- The clipped rational family's drift difference bounds its path difference. -/
theorem clippedRationalPathFamily_abs_sub_le
    {F : ℚ → BrownianPath}
    (hF : F ∈ negativeEntranceOrderSet ((↑))) (q r : ℚ) (t : ℝ≥0) :
    |clippedRationalPathFamily F q t - clippedRationalPathFamily F r t| ≤
      |(q : ℝ) - r| * t := by
  rcases le_total q r with hqr | hrq
  · have h := clippedRationalPathFamily_order hF q r hqr t
    rw [abs_of_nonneg (sub_nonneg.mpr h.1), abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hqr))]
    linarith
  · have h := clippedRationalPathFamily_order hF r q hrq t
    rw [abs_of_nonpos (sub_nonpos.mpr h.1), abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hrq))]
    linarith

theorem uniformContinuous_clippedRationalPathFamily
    {F : ℚ → BrownianPath}
    (hF : F ∈ negativeEntranceOrderSet ((↑))) :
    UniformContinuous (clippedRationalPathFamily F) :=
  by
  /- Compact-time pointwise Lipschitz bounds suffice for uniform continuity into paths. -/
  intro U hU
  obtain ⟨K, V, hK, hV, hVU⟩ :=
    (ContinuousMap.mem_compactConvergence_entourage_iff U).mp hU
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.mp hV
  obtain ⟨T, hTpos, hT⟩ := compact_nonnegative_times_bounded K hK
  change {p : ℚ × ℚ | ((clippedRationalPathFamily F) p.1, (clippedRationalPathFamily F) p.2) ∈ U} ∈ 𝓤 ℚ
  filter_upwards [Metric.dist_mem_uniformity (div_pos hε hTpos)] with p hp
  apply hVU
  intro t ht
  apply hεV
  exact (((clippedRationalPathFamily_abs_sub_le hF) _ _ t).trans
    (mul_le_mul_of_nonneg_left (hT t ht) (abs_nonneg _))).trans_lt ((lt_div_iff₀ hTpos).mp (by assumption))

/-- A real-parameter family defined on every sample. Off the closed order set use the zero path;
this choice permits a measurable extension without assuming order on exceptional samples. -/
def orderedRationalPathExtension (F : ℚ → BrownianPath) (a : ℝ) : BrownianPath :=
  if F ∈ negativeEntranceOrderSet ((↑) : ℚ → ℝ) then
    rationalPathExtension (clippedRationalPathFamily F) a else 0

/-- Both all-real order bounds hold samplewise in the completed family. -/
theorem orderedRationalPathExtension_order (F : ℚ → BrownianPath) :
    NegativeEntranceFamilyOrder (orderedRationalPathExtension F) := by
  classical
  by_cases hF : F ∈ negativeEntranceOrderSet ((↑))
  · intro a b _ hab t
    simpa only [orderedRationalPathExtension, ite_eq_left hF] using
      rationalPathExtension_order (uniformContinuous_clippedRationalPathFamily hF)
        (clippedRationalPathFamily_order hF) a b hab t
  · intro a b _ hab t
    simp only [orderedRationalPathExtension, ite_eq_right hF, ContinuousMap.zero_apply, zero_add]
    exact ⟨le_rfl, mul_nonneg (sub_nonneg.mpr hab) t.2⟩

/-- The explicit selector sequence converges for all samples, including exceptional ones. -/
theorem orderedRationalPathExtension_approx_tendsto (F : ℚ → BrownianPath) (a : ℝ) :
    Tendsto (fun n => if F ∈ negativeEntranceOrderSet ((↑)) then
      clippedRationalPathFamily F (couplingRationalApprox n a) else 0) atTop
      (𝓝 (orderedRationalPathExtension F a)) := by
  classical
  by_cases hF : F ∈ negativeEntranceOrderSet ((↑))
  · simpa only [orderedRationalPathExtension, ite_eq_left hF] using
      rationalPathExtension_approx_tendsto (uniformContinuous_clippedRationalPathFamily hF) a
  · simp only [orderedRationalPathExtension, ite_eq_right hF]
    exact tendsto_const_nhds

/-- Joint measurability of one clipped mesh selector. Countability of the rational parameter
allows arbitrary dependence among the path coordinates. -/
theorem measurable_clipped_rational_selector (n : ℕ) :
    Measurable (fun p : ℝ × (ℚ → BrownianPath) =>
      clippedRationalPathFamily p.2 (couplingRationalApprox n p.1)) := by
  have hm : Measurable (fun p : ℚ × (ℚ → BrownianPath) => p.2 (max p.1 0)) :=
    measurable_from_prod_countable_right (fun q => measurable_pi_apply (max q 0))
  exact hm.comp (((measurable_couplingRationalApprox n).comp measurable_fst).prodMk measurable_snd)

/-- The completed family is jointly measurable in drift and sample, not only separately
measurable at fixed drifts. -/
theorem measurable_orderedRationalPathExtension :
    Measurable (fun p : ℝ × (ℚ → BrownianPath) => orderedRationalPathExtension p.2 p.1) := by
  classical
  apply measurable_of_tendsto_metrizable
    (f := fun n p => if p.2 ∈ negativeEntranceOrderSet ((↑)) then
      clippedRationalPathFamily p.2 (couplingRationalApprox n p.1) else 0)
  · intro n
    exact (measurable_clipped_rational_selector n).ite ((isClosed_negativeEntranceOrderSet ((↑) : ℚ → ℝ)).measurableSet.preimage measurable_snd) measurable_const
  · apply tendsto_pi_nhds.mpr
    intro p
    exact orderedRationalPathExtension_approx_tendsto _ _

/-- Every fixed-drift evaluation is a measurable whole random path. -/
theorem measurable_orderedRationalPathExtension_at (a : ℝ) :
    Measurable (orderedRationalPathExtension · a) :=
  measurable_orderedRationalPathExtension.comp
    ((show Measurable (fun _ => a) from measurable_const).prodMk measurable_id)

/-- The completed family has the exact compact-time zero-drift limit for every sample. -/
theorem orderedRationalPathExtension_tendsto_zero (F : ℚ → BrownianPath) :
    Tendsto (orderedRationalPathExtension F) (𝓝[>] 0)
      (𝓝 (orderedRationalPathExtension F 0)) :=
  by
  /- The right limit at zero follows directly from the order estimate. -/
  apply negativeEntranceFamilyOrder_tendsto (orderedRationalPathExtension_order F) le_rfl
  · have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioi 0 := self_mem_nhdsWithin
    exact hpos.mono fun _ h => h.le
  · exact tendsto_id.mono_left nhdsWithin_le_nhds

/-- The real-drift family on two independent copies of the rational-path carrier. -/
def realDriftCouplingOfRationalPaths
    (a : ℝ) (F : (ℚ → BrownianPath) × (ℚ → BrownianPath)) :
    BrownianPath × BrownianPath :=
  (orderedRationalPathExtension F.1 a, orderedRationalPathExtension F.2 a)

/-- The quantitative order and zero-drift limit hold samplewise for the completed pair. -/
theorem realDriftCouplingOfRationalPaths_order_and_limit
    (F : (ℚ → BrownianPath) × (ℚ → BrownianPath)) :
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → ∀ t : ℝ≥0,
      (realDriftCouplingOfRationalPaths b F).1 t ≤
        (realDriftCouplingOfRationalPaths a F).1 t ∧
      (realDriftCouplingOfRationalPaths a F).1 t ≤
        (realDriftCouplingOfRationalPaths b F).1 t + (b - a) * t ∧
      (realDriftCouplingOfRationalPaths b F).2 t ≤
        (realDriftCouplingOfRationalPaths a F).2 t ∧
      (realDriftCouplingOfRationalPaths a F).2 t ≤
        (realDriftCouplingOfRationalPaths b F).2 t + (b - a) * t) ∧
      Tendsto (realDriftCouplingOfRationalPaths · F) (𝓝[>] 0)
        (𝓝 (realDriftCouplingOfRationalPaths 0 F)) := by
  refine ⟨?_, (orderedRationalPathExtension_tendsto_zero F.1).prodMk_nhds
    (orderedRationalPathExtension_tendsto_zero _)⟩
  intro a b ha hab t
  have hfirst := orderedRationalPathExtension_order F.1 a b ha hab t
  have hsecond := orderedRationalPathExtension_order F.2 a b ha hab t
  exact ⟨hfirst.1, hfirst.2, hsecond.1, hsecond.2⟩

/-- Fix an enumeration of all rational drifts for the countable-product compactness argument. -/
def couplingRationalEnumeration : ℚ ≃ ℕ := Denumerable.eqv ℚ

/-- Reindex the extracted countable path family by actual rational drifts. -/
def couplingRationalReindex (x : ℕ → BrownianPath) : ℚ → BrownianPath :=
  fun q => x (couplingRationalEnumeration q)

theorem measurable_couplingRationalReindex : Measurable couplingRationalReindex :=
  measurable_pi_iff.mpr fun q => measurable_pi_apply (couplingRationalEnumeration q)

/-- Clipping negative drifts before enumeration provides nonnegative entrance marginals. -/
def couplingEnumeratedDrift (n : ℕ) : ℝ :=
  max (couplingRationalEnumeration.symm n : ℝ) 0

/-- The reindexed limit retains the simultaneous rational order event. -/
theorem couplingRationalReindex_mem_orderSet (x : ℕ → BrownianPath)
    (hx : x ∈ negativeEntranceOrderSet couplingEnumeratedDrift) :
    couplingRationalReindex x ∈ negativeEntranceOrderSet ((↑)) := by
  intro q r hq hqr t
  have hq' : couplingEnumeratedDrift (couplingRationalEnumeration q) = q := by
    simp [couplingEnumeratedDrift, max_eq_left hq]
  have hr' : couplingEnumeratedDrift (couplingRationalEnumeration r) = r := by
    simp [couplingEnumeratedDrift, max_eq_left (hq.trans hqr)]
  simpa [couplingRationalReindex, hq', hr'] using hx (couplingRationalEnumeration q) (couplingRationalEnumeration r)
    (hq' ▸ hq) (by rw [hq', hr']; exact hqr) t

/-- Almost-sure convergence of measurable random paths gives convergence of their full path laws. -/
theorem coupling_probabilityMap_tendsto_of_ae
    {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] (Q : ProbabilityMeasure Ω) (f : ℕ → Ω → E) (g : Ω → E)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hlim : ∀ᵐ ω ∂(Q : Measure Ω), Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Tendsto (fun n => Q.map (f n)) atTop (𝓝 (Q.map g)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro test
  have hmap (n : ℕ) : (∫ x, test x ∂(Q.map (f n) : Measure E)) =
      ∫ ω, test (f n ω) ∂(Q : Measure Ω) := by
    exact integral_map (hf n).aemeasurable test.continuous.measurable.aestronglyMeasurable
  have hmapg : (∫ x, test x ∂(Q.map g : Measure E)) =
      ∫ ω, test (g ω) ∂(Q : Measure Ω) := integral_map hg.aemeasurable test.continuous.measurable.aestronglyMeasurable
  simp_rw [hmap, hmapg]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖test‖)
  · intro n
    exact (test.continuous.measurable.comp (hf n)).aestronglyMeasurable
  · fun_prop
  · intro n
    exact ae_of_all _ fun ω => test.norm_coe_le_norm _
  · exact hlim.mono fun ω => test.continuous.continuousAt.tendsto.comp

/-- The unconditional radial paths vary continuously with their drift in the compact-open topology. -/
theorem continuous_rogersPitmanPath_parameter (V : BrownianTriple) :
    Continuous (rogersPitmanPath · V) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ℝ × ℝ≥0 => ‖rogersPitmanVectorAt p.1 V p.2‖)
  apply Continuous.norm
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  split_ifs <;> fun_prop

/-- A probability-measure version of the unconditional negative radial path candidate. -/
def negativeRogersPitmanWienerProbability (a : ℝ) :
    ProbabilityMeasure BrownianPath :=
  ProbabilityMeasure.map
    (⟨wienerTripleMeasure, inferInstance⟩ : ProbabilityMeasure BrownianTriple)
    (negativeRogersPitmanPath a)

/-- Whole-path convergence of radial candidates supplies parameter continuity without kernel
limits. -/
theorem negativeRogersPitmanWienerProbability_tendsto
    {a : ℕ → ℝ} {b : ℝ} (hab : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun n => negativeRogersPitmanWienerProbability (a n)) atTop
      (𝓝 (negativeRogersPitmanWienerProbability b)) := by
  apply coupling_probabilityMap_tendsto_of_ae
  · intro n
    exact measurable_negativeRogersPitmanPath _
  · exact measurable_negativeRogersPitmanPath b
  · exact ae_of_all _ fun V =>
      ((continuous_rogersPitmanPath_parameter V).neg).continuousAt.tendsto.comp hab

/-- The completed real family is the weak limit of its measurable rational selectors. -/
theorem orderedRationalPathExtension_probability_tendsto
    (Q : ProbabilityMeasure (ℚ → BrownianPath)) (a : ℝ) :
    Tendsto (fun n => Q.map (fun F => if F ∈ negativeEntranceOrderSet ((↑))
      then clippedRationalPathFamily F (couplingRationalApprox n a) else 0)) atTop
      (𝓝 (Q.map (orderedRationalPathExtension · a))) := by
  apply coupling_probabilityMap_tendsto_of_ae
  · intro n
    exact ((measurable_clipped_rational_selector n).comp
      (measurable_const.prodMk measurable_id)).ite
        (isClosed_negativeEntranceOrderSet ((↑) : ℚ → ℝ)).measurableSet measurable_const
  · exact measurable_orderedRationalPathExtension_at a
  · exact ae_of_all _ (orderedRationalPathExtension_approx_tendsto · a)

/-- Once the actual radial candidate is characterized, every real marginal of the completed
family has the literal conditioned law. -/
theorem orderedRationalPathExtension_real_law_of_radial
    (Q : ProbabilityMeasure (ℚ → BrownianPath))
    (hgood : ∀ᵐ F ∂(Q : Measure (ℚ → BrownianPath)),
      F ∈ negativeEntranceOrderSet ((↑)))
    (hrational : ∀ q : ℚ, 0 ≤ q →
      Q.map (· q) = negativeRogersPitmanWienerProbability q)
    (hradial : ∀ a : ℝ, 0 ≤ a → IsNegativeConditionedBrownianLaw a
      (negativeRogersPitmanWienerProbability a))
    (a : ℝ) (ha : 0 ≤ a) :
    IsNegativeConditionedBrownianLaw a
      ((Q : Measure (ℚ → BrownianPath)).map (fun F => orderedRationalPathExtension F a)) := by
  /- Uniqueness of weak limits identifies the real-drift extension from its rational path marginals.
The norm candidate supplies parameter continuity, so no density limit interchange is required. -/
  have orderedRationalPathExtension_map_eq_radial :
      Q.map (orderedRationalPathExtension · a) =
        negativeRogersPitmanWienerProbability a := by
    have hmap (n : ℕ) : Q.map (fun F =>
        if F ∈ negativeEntranceOrderSet ((↑)) then
          clippedRationalPathFamily F (couplingRationalApprox n a) else 0) =
        negativeRogersPitmanWienerProbability (max (couplingRationalApprox n a) 0 : ℚ) := by
      rw [← hrational _ (le_max_right _ _)]
      apply Subtype.ext
      apply Measure.map_congr
      exact hgood.mono fun F hF => by
        simp [ite_eq_left hF]
        rfl
    have hparameter : Tendsto (fun n => ((max (couplingRationalApprox n a) 0 : ℚ) : ℝ)) atTop
        (𝓝 a) := by
      simp only [Rat.cast_max, Rat.cast_zero]
      simpa only [max_eq_left ha] using
        (couplingRationalApprox_tendsto a).max (tendsto_const_nhds (x := 0))
    have hradial := negativeRogersPitmanWienerProbability_tendsto hparameter
    simp_rw [← hmap] at hradial
    exact tendsto_nhds_unique (orderedRationalPathExtension_probability_tendsto Q a) hradial
  have h := congrArg (fun R : ProbabilityMeasure BrownianPath => (R : Measure BrownianPath))
    (orderedRationalPathExtension_map_eq_radial)
  change (Q : Measure (ℚ → BrownianPath)).map (fun F => orderedRationalPathExtension F a) =
    (negativeRogersPitmanWienerProbability a : Measure BrownianPath) at h
  exact h ▸ hradial a ha

end DOZZ.Proofs

section

/-!
# Joint entrance chains on a shared finite uniform grid

All drift coordinates use the same fresh uniform at each step. The resulting joint probability
law has exactly the previously constructed entrance/transition chain as each marginal; no
independence of the drift coordinates is introduced. The common-uniform inequalities hold on one
event for all the countably many drift coordinates and all grid times.
-/

open MeasureTheory _root_.ProbabilityTheory Filter Topology TopologicalSpace _root_.Set
open scoped _root_.ENNReal _root_.NNReal Topology Classical
attribute [local instance] Measure.Subtype.measureSpace

namespace DOZZ.Proofs

abbrev CoupledEntranceGridPath (J : Type*) (n : ℕ) := J → ConditionedEntranceGridPath n

/-- The shared scalar driving input is uniform on the open unit interval. -/
theorem coupling_unitInput_isProbabilityMeasure :
    IsProbabilityMeasure (volume : Measure ConditionedUnitInput) := by
  constructor
  trans ((volume : Measure ConditionedUnitInput).map Subtype.val) univ
  · simp [Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
  trans uniformOpenUnit univ
  · rw [MeasurableSet.map_coe_volume measurableSet_Ioo, uniformOpenUnit]
  simp

/-- The first states at all drifts, sampled with one common uniform variable. -/
def coupledEntranceGridInitial {J : Type*}
    (v : J → ℝ≥0) (t₀ : ℝ) (ht₀ : 0 < t₀) (u : ConditionedUnitInput) :
    CoupledEntranceGridPath J 0 :=
  fun j _ => conditionedPositiveEntranceQuantileOnSubtype (v j) t₀ (NNReal.coe_nonneg (v j)) ht₀ u

theorem measurable_coupledEntranceGridInitial {J : Type*}
    (v : J → ℝ≥0) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    Measurable (coupledEntranceGridInitial v t₀ ht₀) := by
  apply measurable_pi_iff.mpr
  intro j
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_conditionedPositiveEntranceQuantileWalkOn
    (v j) t₀ (fun _ => 1) (NNReal.coe_nonneg (v j)) ht₀ (fun _ => by norm_num) 0).comp (measurable_pi_iff.mpr fun _ => measurable_id)

/-- Append each coordinate's explicit transition quantile using the same new uniform. -/
def coupledEntranceGridAppend {J : Type*}
    (v : J → ℝ≥0) (dt : ℕ → ℝ) (hdt : ∀ n, 0 < dt n) (n : ℕ)
    (z : CoupledEntranceGridPath J n × ConditionedUnitInput) :
    CoupledEntranceGridPath J (n + 1) :=
  fun j => conditionedPositiveEntranceGridAppend (v j) dt (NNReal.coe_nonneg (v j)) hdt n (z.1 j, z.2)

/-- Scalar append measurability, isolated before composing with the drift-family projections. -/
theorem coupling_measurable_scalarAppend (ν : ℝ) (hν : 0 ≤ ν)
    (dt : ℕ → ℝ) (hdt : ∀ n, 0 < dt n) (n : ℕ) :
    Measurable (conditionedPositiveEntranceGridAppend ν dt hν hdt n) := by
  have hsampler := (measurable_conditionedTransitionQuantileOn ν (dt n) hν (hdt n)).subtype_mk (h := fun z =>
      conditionedPositiveTransitionQuantile_pos hν (hdt n) z.1.2 z.2.2.1 z.2.2.2)
  apply measurable_pi_iff.mpr
  intro i
  induction i using Fin.lastCases with
  | last =>
      have heq : (conditionedPositiveEntranceGridAppend ν dt hν hdt n · (Fin.last (n + 1))) =
          (fun z => conditionedPositiveEntranceGridStep ν dt hν hdt n z.1 z.2) := by
        funext z
        exact conditionedPositiveEntranceGridAppend_last ν dt hν hdt n z
      exact heq ▸ (hsampler.comp (((measurable_pi_apply (Fin.last n)).comp measurable_fst).prodMk
        measurable_snd))
  | cast i =>
      have heq : (conditionedPositiveEntranceGridAppend ν dt hν hdt n · i.castSucc) =
          (·.1 i) := by
        funext z
        exact conditionedPositiveEntranceGridAppend_castSucc ν dt hν hdt n z i
      measurability

theorem measurable_coupledEntranceGridAppend {J : Type*}
    (v : J → ℝ≥0) (dt : ℕ → ℝ) (hdt : ∀ n, 0 < dt n) (n : ℕ) :
    Measurable (coupledEntranceGridAppend v dt hdt n) := by
  apply measurable_pi_iff.mpr
  intro j
  exact (coupling_measurable_scalarAppend _ _ dt hdt n).comp (((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd)

/-- The actual joint finite-grid law, built by ordinary finite product extensions. -/
def coupledEntranceGridMeasure {J : Type*}
    (v : J → ℝ≥0) (t₀ : ℝ) (dt : ℕ → ℝ) (ht₀ : 0 < t₀) (hdt : ∀ n, 0 < dt n) :
    (n : ℕ) → Measure (CoupledEntranceGridPath J n)
  | 0 => (volume : Measure ConditionedUnitInput).map (coupledEntranceGridInitial v t₀ ht₀)
  | n + 1 => ((coupledEntranceGridMeasure v t₀ dt ht₀ hdt n).prod
      (volume : Measure ConditionedUnitInput)).map (coupledEntranceGridAppend v dt hdt n)

/-- Every joint grid stage is a probability law, with no path-law existence premise. -/
theorem coupledEntranceGridMeasure_isProbabilityMeasure {J : Type*}
    (v : J → ℝ≥0) (t₀ : ℝ) (dt : ℕ → ℝ) (ht₀ : 0 < t₀) (hdt : ∀ n, 0 < dt n)
    (n : ℕ) : IsProbabilityMeasure (coupledEntranceGridMeasure v t₀ dt ht₀ hdt n) := by
  let _ := coupling_unitInput_isProbabilityMeasure
  induction n with
  | zero =>
      exact (Measure.isProbabilityMeasure_map_iff
        (measurable_coupledEntranceGridInitial v t₀ ht₀).aemeasurable).mpr inferInstance
  | succ n ih =>
      let _ := ih
      exact (Measure.isProbabilityMeasure_map_iff
        (measurable_coupledEntranceGridAppend v dt hdt n).aemeasurable).mpr inferInstance

/-- A coordinate marginal is exactly the previously constructed entrance/transition chain. -/
theorem coupledEntranceGridMeasure_coordinate_map {J : Type*}
    (v : J → ℝ≥0) (t₀ : ℝ) (dt : ℕ → ℝ) (ht₀ : 0 < t₀) (hdt : ∀ n, 0 < dt n)
    (j : J) (n : ℕ) :
    (coupledEntranceGridMeasure v t₀ dt ht₀ hdt n).map (· j) =
      conditionedPositiveEntranceGridMeasure (v j) t₀ dt (NNReal.coe_nonneg (v j)) ht₀ hdt n := by
  let _ := coupling_unitInput_isProbabilityMeasure
  induction n with
  | zero =>
      rw [coupledEntranceGridMeasure,
        Measure.map_map (measurable_pi_apply j) (measurable_coupledEntranceGridInitial v t₀ ht₀)]
      rfl
  | succ n ih =>
      let μ := coupledEntranceGridMeasure v t₀ dt ht₀ hdt n
      let U : Measure ConditionedUnitInput := volume
      let _ : IsProbabilityMeasure μ :=
        coupledEntranceGridMeasure_isProbabilityMeasure v t₀ dt ht₀ hdt n
      have happend : Measurable
          (conditionedPositiveEntranceGridAppend _ dt (NNReal.coe_nonneg (v j)) hdt n) := by
        exact (measurable_pi_apply ()).comp ((measurable_coupledEntranceGridAppend (fun _ => v j) dt hdt n).comp ((measurable_pi_iff.mpr fun _ => measurable_fst).prodMk measurable_snd))
      have hprod : (μ.prod U).map (fun z => (z.1 j, z.2)) =
          (μ.map (· j)).prod U := by
        erw [← Measure.map_prod_map μ U (measurable_pi_apply j) measurable_id, Measure.map_id]
      rw [coupledEntranceGridMeasure,
        Measure.map_map (measurable_pi_apply j) (measurable_coupledEntranceGridAppend v dt hdt n)]
      change (μ.prod U).map
        (conditionedPositiveEntranceGridAppend (v j) dt (NNReal.coe_nonneg (v j)) hdt n ∘
          (fun z => (z.1 j, z.2))) = _
      rw [← Measure.map_map happend (((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd), hprod]
      rw [ih]
      rfl

/-- Elapsed time at a grid coordinate, including the first entrance sampling time. -/
def coupledEntranceGridTime (t₀ : ℝ) (dt : ℕ → ℝ) (n : ℕ) : ℝ :=
  t₀ + ∑ k ∈ Finset.range n, dt k

theorem coupledEntranceGridTime_succ (t₀ : ℝ) (dt : ℕ → ℝ) (n : ℕ) :
    coupledEntranceGridTime t₀ dt (n + 1) = coupledEntranceGridTime t₀ dt n + dt n := by
  simp only [coupledEntranceGridTime, Finset.sum_range_succ]
  ring

/-- The joint order set on the sampled positive paths. -/
def coupledEntranceGridOrderSet {J : Type*} (v : J → ℝ≥0) (t₀ : ℝ) (dt : ℕ → ℝ)
    (n : ℕ) : Set (CoupledEntranceGridPath J n) :=
  {x | ∀ j k, v j ≤ v k → ∀ i : Fin (n + 1),
    (x j i).1 ≤ (x k i).1 ∧ (x k i).1 ≤
      (x j i).1 + ((v k : ℝ) - (v j : ℝ)) * coupledEntranceGridTime t₀ dt i.1}

/-- The finite-grid constraints are closed in the countable product of finite path carriers. -/
theorem isClosed_coupledEntranceGridOrderSet {J : Type*}
    (v : J → ℝ≥0) (t₀ : ℝ) (dt : ℕ → ℝ) (n : ℕ) :
    IsClosed (coupledEntranceGridOrderSet v t₀ dt n) := by
  simp only [coupledEntranceGridOrderSet, ofPred_forall]
  apply isClosed_iInter
  intro j
  apply isClosed_iInter
  intro k
  apply isClosed_iInter
  intro _
  apply isClosed_iInter
  intro i
  have hj : Continuous (fun x : CoupledEntranceGridPath J n => (x j i).1) :=
    continuous_subtype_val.comp ((continuous_apply i).comp (continuous_apply j))
  have hk : Continuous (fun x : CoupledEntranceGridPath J n => (x k i).1) :=
    continuous_subtype_val.comp ((continuous_apply i).comp (continuous_apply k))
  exact (isClosed_le hj hk).inter (isClosed_le hk (hj.add continuous_const))

/-- A shared transition preserves the drift order and adds only drift gap times elapsed time. -/
theorem coupledEntranceGridAppend_mem_orderSet {J : Type*}
    (v : J → ℝ≥0) (t₀ : ℝ) (dt : ℕ → ℝ) (hdt : ∀ n, 0 < dt n) (n : ℕ)
    (x : CoupledEntranceGridPath J n) (u : ConditionedUnitInput)
    (hx : x ∈ coupledEntranceGridOrderSet v t₀ dt n) :
    coupledEntranceGridAppend v dt hdt n (x, u) ∈ coupledEntranceGridOrderSet v t₀ dt (n + 1) := by
  intro j k hjk i
  induction i using Fin.lastCases with
  | cast i =>
      dsimp only [coupledEntranceGridAppend]
      rw [conditionedPositiveEntranceGridAppend_castSucc,
        conditionedPositiveEntranceGridAppend_castSucc]
      exact hx j k hjk i
  | last =>
      have hprev := hx j k hjk (Fin.last n)
      have hij : v j ≤ (v k : ℝ) := hjk
      /- Increasing the drift raises the common-uniform transition quantile. -/
      have hloDrift := conditionedPositiveTransitionQuantile_drift_le (NNReal.coe_nonneg (v j)) hij (hdt n) (x j (Fin.last n)).2 u.2.1 u.2.2
      /- Increasing a positive start raises the common-uniform transition quantile. -/
      have hloStart := conditionedPositiveTransitionQuantile_start_le (NNReal.coe_nonneg (v k)) (hdt n) (x j (Fin.last n)).2 hprev.1 u.2.1 u.2.2
      have hhiStart := conditionedTransitionQuantile_start_add (NNReal.coe_nonneg (v k)) (hdt n)
        (x j (Fin.last n)).2 hprev.1 u.2.1 u.2.2
      have hhiDrift := conditionedTransitionQuantile_drift_add (NNReal.coe_nonneg _) hij (hdt n)
        (x j (Fin.last n)).2 u.2.1 u.2.2
      dsimp only [coupledEntranceGridAppend]
      rw [conditionedPositiveEntranceGridAppend_last, conditionedPositiveEntranceGridAppend_last]
      change conditionedTransitionQuantile (v j) (dt n) (x j (Fin.last n)).1 u.1 ≤
          conditionedTransitionQuantile (v k) (dt n) (x k (Fin.last n)).1 u.1 ∧
        conditionedTransitionQuantile (v k) (dt n) (x k (Fin.last n)).1 u.1 ≤
          conditionedTransitionQuantile (v j) (dt n) (x j (Fin.last n)).1 u.1 +
            (v k - v j) * coupledEntranceGridTime t₀ dt (n + 1)
      rw [coupledEntranceGridTime_succ]
      refine ⟨hloDrift.trans hloStart, ?_⟩
      simp only [Fin.val_last] at hprev
      linarith

/-- One common full-probability event carries every drift pair and every finite grid coordinate. -/
theorem coupledEntranceGridMeasure_order_ae {J : Type*} [Countable J]
    (v : J → ℝ≥0) (t₀ : ℝ) (dt : ℕ → ℝ) (ht₀ : 0 < t₀) (hdt : ∀ n, 0 < dt n)
    (n : ℕ) :
    ∀ᵐ x ∂coupledEntranceGridMeasure v t₀ dt ht₀ hdt n,
      x ∈ coupledEntranceGridOrderSet v t₀ dt n := by
  let _ := coupling_unitInput_isProbabilityMeasure
  induction n with
  | zero =>
      /- A shared entrance quantile satisfies both parameter inequalities at the first time. -/
      have coupledEntranceGridInitial_mem_orderSet (u : ConditionedUnitInput) :
          coupledEntranceGridInitial v t₀ ht₀ u ∈ coupledEntranceGridOrderSet v t₀ dt 0 := by
        intro j k hjk i
        have hij := hjk
        conv_rhs => rhs; rhs; rhs; simp [coupledEntranceGridTime]
        exact ⟨conditionedPositiveEntranceQuantile_drift_le (NNReal.coe_nonneg _) hij ht₀ u.2.1 u.2.2, conditionedPositiveEntranceQuantile_drift_add (NNReal.coe_nonneg _) hij ht₀ u.2.1 u.2.2⟩
      apply (ae_map_iff (measurable_coupledEntranceGridInitial v t₀ ht₀).aemeasurable
        (isClosed_coupledEntranceGridOrderSet v t₀ dt 0).measurableSet).mpr
      exact ae_of_all _ (coupledEntranceGridInitial_mem_orderSet)
  | succ n ih =>
      apply (ae_map_iff (measurable_coupledEntranceGridAppend v dt hdt n).aemeasurable
        (isClosed_coupledEntranceGridOrderSet v t₀ dt _).measurableSet).mpr
      exact ((measurePreserving_fst
        (μ := coupledEntranceGridMeasure v t₀ dt ht₀ hdt n)
        (ν := (volume : Measure ConditionedUnitInput))).quasiMeasurePreserving.ae ih).mono fun z hz => coupledEntranceGridAppend_mem_orderSet v t₀ dt hdt n z.1 z.2 hz

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace Topology
open scoped Classical _root_.ENNReal _root_.NNReal

/-!
# Continuous interpolation of the shared entrance grids

Join the zero entrance point to the first sampled value, interpolate consecutive grid values,
and extend constantly beyond the last grid time. The construction uses continuous clipped ramps,
so measurability on the compact-open path carrier follows directly from evaluation measurability.
-/

/-- A clipped affine ramp joining zero at `a` to one at `a + δ`. -/
def couplingRamp (a δ t : ℝ) : ℝ := min 1 (max 0 ((t - a) / δ))

theorem continuous_couplingRamp (a δ : ℝ) : Continuous (couplingRamp a δ) := by
  unfold couplingRamp
  fun_prop

theorem couplingRamp_nonneg (a δ t : ℝ) : 0 ≤ couplingRamp a δ t :=
  le_min zero_le_one (le_max_left _ _)

theorem couplingRamp_le_one (a δ t : ℝ) : couplingRamp a δ t ≤ 1 := min_le_left _ _

theorem couplingRamp_eq_one {a δ t : ℝ} (hδ : 0 < δ) (ht : a + δ ≤ t) :
    couplingRamp a δ t = 1 := by
  exact min_eq_left (((le_div_iff₀ hδ).mpr (by linarith)).trans (le_max_right _ _))

/-- The ramp's contribution to elapsed time never exceeds the elapsed time itself. -/
theorem couplingRamp_time_budget {a δ t : ℝ} (hδ : 0 < δ) (hat : a ≤ t) :
    couplingRamp a δ t * δ ≤ t - a := by
  rw [couplingRamp, max_eq_right (div_nonneg (sub_nonneg.mpr hat) hδ.le)]
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hδ.le).trans_eq (div_mul_cancel₀ _ hδ.ne')

/-- Regard the ramp as an actual continuous path on nonnegative time. -/
def couplingRampPath (a δ : ℝ) : BrownianPath :=
  ⟨fun t => couplingRamp a δ t, (continuous_couplingRamp a δ).comp NNReal.continuous_coe⟩

/-- Linearly interpolate positive finite entrance samples at times `(i+1)δ`. -/
def couplingGridInterpolant (δ : ℝ) :
    (n : ℕ) → ConditionedEntranceGridPath n → BrownianPath
  | 0, x => (ContinuousMap.const _ (x 0).1) * couplingRampPath 0 δ
  | n + 1, x => couplingGridInterpolant δ n (Fin.init x) +
      (ContinuousMap.const _ ((x (Fin.last (n + 1))).1 - (x (Fin.last n).castSucc).1)) *
        couplingRampPath (((n : ℝ) + 1) * δ) δ

/-- The interpolated path depends measurably on every finite vector of sampled values. -/
theorem measurable_couplingGridInterpolant (δ : ℝ) (n : ℕ) :
    Measurable (couplingGridInterpolant δ n) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  induction n with
  | zero =>
      change Measurable (fun x : ConditionedEntranceGridPath 0 =>
        (x 0).1 * couplingRamp 0 δ t)
      fun_prop
  | succ n ih =>
      change Measurable (fun x : ConditionedEntranceGridPath (n + 1) =>
        couplingGridInterpolant δ n (Fin.init x) t +
          ((x (Fin.last (n + 1))).1 - (x (Fin.last n).castSucc).1) *
            couplingRamp ((n + 1) * δ) δ t)
      fun_prop

/-- Beyond the terminal grid time, the interpolant is exactly its last sampled value. -/
theorem couplingGridInterpolant_terminal {δ : ℝ} (hδ : 0 < δ) (n : ℕ)
    (x : ConditionedEntranceGridPath n) (t : ℝ≥0)
    (ht : (n + 1) * δ ≤ t) :
    couplingGridInterpolant δ n x t = (x (Fin.last n)).1 := by
  induction n with
  | zero =>
      change (x 0).1 * couplingRamp 0 δ t = _
      rw [couplingRamp_eq_one hδ (by simpa using ht), mul_one]
      rfl
  | succ n ih =>
      change couplingGridInterpolant δ n (Fin.init x) t +
        ((x (Fin.last (n + 1))).1 - (x (Fin.last n).castSucc).1) *
          couplingRamp (((n : ℝ) + 1) * δ) δ (t : ℝ) = _
      rw [ih (Fin.init x) (by
        push_cast at ht
        nlinarith), couplingRamp_eq_one hδ (by push_cast at ht; nlinarith), mul_one]
      unfold Fin.init
      ring

/-- Before a new segment begins, appending it leaves the old interpolation unchanged. -/
theorem couplingGridInterpolant_before_append {δ : ℝ} (hδ : 0 < δ) (n : ℕ)
    (x : ConditionedEntranceGridPath (n + 1)) (t : ℝ≥0)
    (ht : t ≤ (n + 1) * δ) :
    couplingGridInterpolant δ (n + 1) x t = couplingGridInterpolant δ n (Fin.init x) t := by
  change couplingGridInterpolant δ n (Fin.init x) t + _ *
    couplingRamp ((n + 1) * δ) δ t = _
  rw [show couplingRamp ((↑n + 1) * δ) δ (↑t) = 0 by
      rw [couplingRamp, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hδ.le)]
      norm_num, mul_zero, add_zero]

/-- On the new segment the interpolant is a convex combination of its two endpoint values. -/
theorem couplingGridInterpolant_after_append {δ : ℝ} (hδ : 0 < δ) (n : ℕ)
    (x : ConditionedEntranceGridPath (n + 1)) (t : ℝ≥0)
    (ht : (n + 1) * δ ≤ t) :
    couplingGridInterpolant δ (n + 1) x t =
      (1 - couplingRamp ((n + 1) * δ) δ t) * (x (Fin.last n).castSucc).1 +
        couplingRamp ((n + 1) * δ) δ t * (x (Fin.last (n + 1))).1 := by
  change couplingGridInterpolant δ n (Fin.init x) t + _ *
    couplingRamp ((n + 1) * δ) δ t = _
  simp [couplingGridInterpolant_terminal hδ n (Fin.init x) t ht, ContinuousMap.const_apply]
  unfold Fin.init
  ring

/-- Grid interpolation preserves the two quantitative drift inequalities at every real time. -/
theorem couplingGridInterpolant_order {δ d : ℝ} (hδ : 0 < δ) (hd : 0 ≤ d)
    (n : ℕ) (x y : ConditionedEntranceGridPath n)
    (hxy : ∀ i : Fin (n + 1), (x i).1 ≤ (y i).1 ∧
      (y i).1 ≤ (x i).1 + d * ((i.val + 1) * δ))
    (t : ℝ≥0) : couplingGridInterpolant δ n x t ≤ couplingGridInterpolant δ n y t ∧
      couplingGridInterpolant δ n y t ≤ couplingGridInterpolant δ n x t + d * t := by
  induction n with
  | zero =>
      have hx0 := hxy 0
      have hramp0 := couplingRamp_nonneg 0 δ t
      have hbudget := couplingRamp_time_budget hδ t.2
      have hupper := mul_le_mul_of_nonneg_right hx0.2 hramp0
      have hbudget' := mul_le_mul_of_nonneg_left hbudget hd
      simp only [Fin.val_zero, Nat.cast_zero, zero_add, one_mul, sub_zero] at hupper hbudget'
      constructor
      · exact mul_le_mul_of_nonneg_right hx0.1 hramp0
      · trans (x 0).1 * couplingRamp 0 δ t +
          d * (couplingRamp 0 δ t * δ)
        · refine le_of_le_of_eq hupper ?_
          ring
        exact add_le_add_right hbudget' _
  | succ n ih =>
      by_cases ht : t ≤ (n + 1) * δ
      · rw [couplingGridInterpolant_before_append hδ n x t ht,
          couplingGridInterpolant_before_append hδ n y t ht]
        exact ih (Fin.init x) (Fin.init y) (hxy ·.castSucc)
      · have ht' := le_of_not_ge ht
        rw [couplingGridInterpolant_after_append hδ n x t ht',
          couplingGridInterpolant_after_append hδ n y t ht']
        have hold := hxy (Fin.last n).castSucc
        have hnew := hxy (Fin.last (n + 1))
        simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one] at hold hnew
        have hramp0 := couplingRamp_nonneg (((n : ℝ) + 1) * δ) δ (t : ℝ)
        have hramp1 := couplingRamp_le_one (((n : ℝ) + 1) * δ) δ (t : ℝ)
        have hbudget := couplingRamp_time_budget hδ ht'
        constructor <;> nlinarith

/-- Uniform-grid elapsed times match the affine interpolation endpoints exactly. -/
theorem coupledEntranceGridTime_uniform (δ : ℝ) (n : ℕ) :
    coupledEntranceGridTime δ (fun _ => δ) n = (n + 1) * δ := by
  simp only [coupledEntranceGridTime, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Reflect all finite-grid interpolants into the negative path convention. -/
def couplingInterpolatedFamily {J : Type*} (δ : ℝ) (n : ℕ)
    (x : CoupledEntranceGridPath J n) : J → BrownianPath :=
  fun j => -(couplingGridInterpolant δ n (x j))

theorem measurable_couplingInterpolatedFamily {J : Type*} (δ : ℝ) (n : ℕ) :
    Measurable (couplingInterpolatedFamily (J := J) δ n) :=
  measurable_pi_iff.mpr fun j =>
    ((measurable_couplingGridInterpolant δ n).comp (measurable_pi_apply j)).neg

/-- The actual continuous-path joint grid law. -/
def couplingInterpolatedGridMeasure {J : Type*}
    (v : J → ℝ≥0) (δ : ℝ) (hδ : 0 < δ) (n : ℕ) : Measure (J → BrownianPath) :=
  (coupledEntranceGridMeasure v δ (fun _ => δ) hδ (fun _ => hδ) n).map
    (couplingInterpolatedFamily δ n)

theorem couplingInterpolatedGridMeasure_isProbabilityMeasure {J : Type*}
    (v : J → ℝ≥0) (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    IsProbabilityMeasure (couplingInterpolatedGridMeasure v δ hδ n) := by
  let _ := coupledEntranceGridMeasure_isProbabilityMeasure v δ (fun _ => δ) hδ (fun _ => hδ) n
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_couplingInterpolatedFamily δ n).aemeasurable).mpr inferInstance

/-- Continuous interpolation introduces no error into the full marginal finite-grid law. -/
theorem couplingInterpolatedGridMeasure_coordinate_map {J : Type*}
    (v : J → ℝ≥0) (δ : ℝ) (hδ : 0 < δ) (n : ℕ) (j : J) :
    (couplingInterpolatedGridMeasure v δ hδ n).map (· j) =
    (conditionedPositiveEntranceGridMeasure (v j) δ (fun _ => δ) (NNReal.coe_nonneg (v j))
      hδ (fun _ => hδ) n).map (fun x => -couplingGridInterpolant δ n x) := by
  rw [couplingInterpolatedGridMeasure, Measure.map_map (measurable_pi_apply j)
    (measurable_couplingInterpolatedFamily δ n)]
  change (coupledEntranceGridMeasure v δ (fun _ => δ) hδ (fun _ => hδ) n).map
    ((fun x => -(couplingGridInterpolant δ n x)) ∘ (fun x => x j)) = _
  have hnegative : Measurable (fun x =>
      -couplingGridInterpolant δ n x) := (measurable_couplingGridInterpolant δ n).neg
  rw [← Measure.map_map hnegative (measurable_pi_apply j),
    coupledEntranceGridMeasure_coordinate_map]

/-- The common all-time order event is preserved by the actual interpolation pushforward. -/
theorem couplingInterpolatedGridMeasure_order_ae {J : Type*} [Countable J]
    (v : J → ℝ≥0) (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    ∀ᵐ F ∂couplingInterpolatedGridMeasure v δ hδ n,
      F ∈ negativeEntranceOrderSet (fun j => v j) := by
  /- Simultaneous grid order yields simultaneous continuous-path order, at every time. -/
  have couplingInterpolatedFamily_mem_orderSet (x : CoupledEntranceGridPath J n)
      (hx : x ∈ coupledEntranceGridOrderSet v δ (fun _ => δ) n) :
      couplingInterpolatedFamily δ n x ∈ negativeEntranceOrderSet (fun j => v j) := by
    intro j k _ hjk t
    obtain ⟨hlo, hhi⟩ := couplingGridInterpolant_order hδ (sub_nonneg.mpr hjk) n
      _ _ (by
        intro i
        simpa only [coupledEntranceGridTime_uniform] using hx j k hjk i) t
    change -couplingGridInterpolant δ n (x k) t ≤ -couplingGridInterpolant δ n (x j) t ∧
      -couplingGridInterpolant δ n (x j) t ≤
        -couplingGridInterpolant δ n (x k) t + (v k - v j) * t
    constructor <;> linarith
  apply (ae_map_iff (measurable_couplingInterpolatedFamily δ n).aemeasurable
    (isClosed_negativeEntranceOrderSet (fun j => v j)).measurableSet).mpr
  exact (coupledEntranceGridMeasure_order_ae v δ _ hδ _ n).mono
    (couplingInterpolatedFamily_mem_orderSet)

/-- The joint interpolation law in the probability-measure carrier used by Prokhorov. -/
def couplingInterpolatedGridProbability {J : Type*}
    (v : J → ℝ≥0) (δ : ℝ) (hδ : 0 < δ) (n : ℕ) : ProbabilityMeasure (J → BrownianPath) :=
  ⟨couplingInterpolatedGridMeasure v δ hδ n,
    couplingInterpolatedGridMeasure_isProbabilityMeasure v δ hδ n⟩

end DOZZ.Proofs
