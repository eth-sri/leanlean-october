module

public import DOZZ.Brownian.Coupling.GaussianRadius
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import DOZZ.Brownian.ConditionedEntranceProbability
import DOZZ.Brownian.ConditionedFDDMeasure
import DOZZ.Brownian.LateralUnitBlock.LateralInverse
import DOZZ.GMC.FiniteGaussianTilt
public import DOZZ.Brownian.ConditionedKernelProbability
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Classical RealInnerProductSpace

namespace DOZZ.Proofs

/-- The actual centered three-dimensional Gaussian increment law on Euclidean space. -/
def radialGaussianVectorMeasure (t : ℝ≥0) : Measure (EuclideanSpace ℝ (Fin 3)) :=
  (Measure.pi (fun _ : Fin 3 => gaussianReal 0 t)).map (WithLp.toLp 2)

instance isProbabilityMeasure_radialGaussianVectorMeasure (t : ℝ≥0) :
    IsProbabilityMeasure (radialGaussianVectorMeasure t) :=
by
  unfold radialGaussianVectorMeasure
  exact (Measure.isProbabilityMeasure_map_iff (PiLp.continuous_toLp 2 _).measurable.aemeasurable).mpr inferInstance

variable (x : ℝ) (t : ℝ≥0) (z : EuclideanSpace ℝ (Fin 3)) (ht : 0 < t) {F : ℝ → ℝ≥0∞}
  (hF : Measurable F)

include ht in
/-- Cartesian density of the centered vector law in its Euclidean carrier. -/
theorem lintegral_radialGaussianVectorMeasure {f : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞} (hf : Measurable f) :
     ∫⁻ w, f w ∂radialGaussianVectorMeasure t  =
      ∫⁻ w,  ENNReal.ofReal (radialGaussianConstant t) *
        ENNReal.ofReal (Real.exp (-‖w‖ ^ 2 / (2 * t)))  * f w := by
  rw [radialGaussianVectorMeasure, lintegral_map hf (by fun_prop),
    pi_gaussianReal_withDensity ht.ne',
    lintegral_withDensity_eq_lintegral_mul volume (by fun_prop) (by fun_prop)]
  have hproduct (z : Fin 3 → ℝ) :  ∏ i, gaussianPDF 0 t (z i)  =
      ENNReal.ofReal (radialGaussianConstant t) * ENNReal.ofReal (Real.exp (-‖WithLp.toLp 2 z‖ ^ 2 / (2 * t))) := by
    simpa using three_gaussianPDF_product 0 ht.ne' z
  simp_rw [Pi.mul_apply, hproduct]
  exact (PiLp.volume_preserving_toLp _).lintegral_comp
    (show Measurable  fun w  =>
       _ *
        ENNReal.ofReal (Real.exp (-_ ^ 2 / _))  * _  from
      (measurable_const.mul (by fun_prop)).mul hf)

/-- The nonnegative first-axis vector of a given radius. -/
def radialAxisVector (x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i => if i = 0 then x else 0)

/-- Its Euclidean norm is exactly the absolute radius. -/
theorem norm_radialAxisVector : ‖radialAxisVector x‖ = |x| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  simp [EuclideanSpace.real_norm_sq_eq, radialAxisVector]

include ht hF in
/-- Rotating the mean preserves every norm test, as an identity of actual Gaussian integrals. -/
theorem lintegral_radialGaussian_rotate_mean :
     ∫⁻ w, F ‖z + w‖ ∂radialGaussianVectorMeasure t  =
      ∫⁻ w, F ‖radialAxisVector ‖z‖ + w‖ ∂radialGaussianVectorMeasure t := by
  obtain ⟨L, hL⟩ :=  show ∃ L : EuclideanSpace ℝ _ ≃ₗᵢ[ℝ] EuclideanSpace ℝ _, L z = radialAxisVector _ by
      refine ⟨Submodule.reflection (ℝ ∙ (z - radialAxisVector ‖z‖))ᗮ, ?_⟩
      apply Submodule.reflection_sub
      simp [norm_radialAxisVector] 
  calc
    _ = ∫⁻ w, F ‖radialAxisVector ‖z‖ + L w‖ ∂radialGaussianVectorMeasure t := by
      simp [← hL, ← map_add]
    _ = _ := by
      rw [← lintegral_map (show Measurable  fun w => F ‖radialAxisVector ‖z‖ + w‖  from
        hF.comp (continuous_const.add continuous_id).norm.measurable) L.continuous.measurable,
        show (radialGaussianVectorMeasure t).map L = radialGaussianVectorMeasure t by
          apply Measure.ext_of_lintegral
          intro f hf
          rw [lintegral_map hf L.continuous.measurable,
            lintegral_radialGaussianVectorMeasure t ht (by fun_prop),
            lintegral_radialGaussianVectorMeasure t ht hf]
          have hm : Measurable  fun w : _ =>
               ENNReal.ofReal (radialGaussianConstant t) *
                ENNReal.ofReal (Real.exp (-‖w‖ ^ 2 / (2 * (t : ℝ))))  * _  :=
            (measurable_const.mul (by fun_prop)).mul hf
          have h := L.measurePreserving.lintegral_comp hm
          simp_all]

/-- Axis translation of the centered Cartesian Gaussian gives the actual independent shifted law. -/
theorem radialGaussianVectorMeasure_axis_add_map :
    (radialGaussianVectorMeasure t).map (fun w => radialAxisVector x + w) =
      (Measure.pi  fun i  => gaussianReal (if i = 0 then x else 0) t ).map (WithLp.toLp 2) := by
  rw [← show (Measure.pi fun _  => gaussianReal ..).map _ =
      Measure.pi _ by
      rw [Measure.pi_map_pi (f := fun i u => u +  if i = 0 then x else 0 )
        fun _ => (measurable_id.add_const _).aemeasurable]
      congr 1
      funext i
      simpa using gaussianReal_map_add_const (μ := 0) (v := t) _, radialGaussianVectorMeasure,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  apply WithLp.ofLp_injective
  funext i
  exact add_comm ..

include ht hF in
/-- The ordinary Brownian Gaussian increment has the exact BES(3) norm kernel from every nonzero vector. -/
theorem lintegral_radialGaussian_transition (hz : z ≠ 0) :
     ∫⁻ w, F ‖z + w‖ ∂radialGaussianVectorMeasure t  =
      ∫⁻ y, F y * ENNReal.ofReal (conditionedPositiveTransitionDensity 0 t ‖z‖ y) := by
  rw [lintegral_radialGaussian_rotate_mean t z ht hF, ← lintegral_map (show Measurable  fun w  => F _  from hF.comp continuous_norm.measurable) (show Measurable  fun w  => _ + w  from
      (continuous_const.add continuous_id).measurable),
    radialGaussianVectorMeasure_axis_add_map, lintegral_map (by fun_prop)
      (by fun_prop), ← lintegral_map hF (by fun_prop),
    show (Measure.pi _).map _ = conditionedPositiveTransitionMeasure 0 t ( ‖z‖  : ℝ) by
      have htr : 0 < (t : ℝ) := ht
      have ha : 0 < ( ‖z‖  : ℝ) / _ := div_pos (norm_pos_iff.mpr hz) htr
      have hmean : ( ‖z‖  : ℝ) / _ * _ = ( ‖z‖  : ℝ) := div_mul_cancel₀ _ htr.ne'
      have h := three_gaussian_norm_map_eq_entrance _ ha.le ht
      rw [hmean] at h
      rw [h, conditionedPositiveEntranceMeasure, conditionedPositiveTransitionMeasure]
      grind [conditionedPositiveTransitionDensity, conditionedPositiveEntranceDensity_eq_zeroDriftTransition, entranceDensity_eq_zero_of_nonpositive], conditionedPositiveTransitionMeasure,
    lintegral_withDensity_eq_lintegral_mul volume
      (show Measurable  fun y  => ENNReal.ofReal (conditionedPositiveTransitionDensity 0 t  ‖z‖  y)  from
        ((measurable_conditionedPositiveTransitionDensity_pair  t).comp
          (measurable_const.prodMk measurable_id)).ennreal_ofReal) hF]
  apply lintegral_congr
  intro y
  exact mul_comm ..

/-- Isotropic Gaussian heat density on the actual Euclidean carrier. -/
def radialGaussianVectorDensity (t : ℝ≥0) (w : EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞ :=
  ENNReal.ofReal (radialGaussianConstant t) *
    ENNReal.ofReal (Real.exp (-‖w‖ ^ 2 / (2 * (t : ℝ))))

/-- The heat density is measurable, including external spatial parameters. -/
theorem measurable_radialGaussianVectorDensity :
    Measurable (radialGaussianVectorDensity t) := by
  unfold radialGaussianVectorDensity
  fun_prop

/-- The isotropic heat density is even. -/
theorem radialGaussianVectorDensity_neg (w : EuclideanSpace ℝ (Fin 3)) :
    radialGaussianVectorDensity t (-w) = radialGaussianVectorDensity t w := by
  simp [radialGaussianVectorDensity]

include ht in
/-- Translating the actual Gaussian increment gives the literal heat kernel from the chosen start. -/
theorem radialGaussianVectorMeasure_add_map_eq_density :
    (radialGaussianVectorMeasure t).map (fun w => z + w) =
      volume.withDensity
         fun w => radialGaussianVectorDensity t (w - z)  := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (by fun_prop),
    lintegral_radialGaussianVectorMeasure t ht (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul volume
      (show Measurable  fun w => radialGaussianVectorDensity t (w - z)  from
        (measurable_radialGaussianVectorDensity t).comp (measurable_id.sub_const z)) hf]
  have hm : Measurable  fun w => radialGaussianVectorDensity t (w - z) * _  :=
    ((measurable_radialGaussianVectorDensity t).comp (measurable_id.sub_const z)).mul hf
  have h := (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin 3))) z).lintegral_comp hm
  simpa only [add_sub_cancel_left, radialGaussianVectorDensity, Pi.mul_apply] using h

/-- Radial heat convolution depends only on the radius of the starting vector. -/
def radialHeatConvolution (t : ℝ≥0) (F : ℝ → ℝ≥0∞)
    (z : EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞ :=
  ∫⁻ w, F ‖z + w‖ ∂radialGaussianVectorMeasure t

include ht hF

/-- The same convolution uses the reversed heat density pointwise. -/
theorem lintegral_radial_heat_density_reverse :
     ∫⁻ w, radialGaussianVectorDensity t (z - w) * F ‖w‖  = radialHeatConvolution t F z := Eq.trans (by
                                                                                             apply lintegral_congr
                                                                                             intro w
                                                                                             rw [show radialGaussianVectorDensity t (z - w) = radialGaussianVectorDensity t (w - z) by rw [← neg_sub w z, radialGaussianVectorDensity_neg]]) (by
      change  ∫⁻ w, ((fun w => radialGaussianVectorDensity t (w - z)) *
         fun w : EuclideanSpace ℝ (Fin 3) => F _ ) w  = _
      rw [← lintegral_withDensity_eq_lintegral_mul volume
        (show Measurable  fun w => radialGaussianVectorDensity t (w - z)  from
          (measurable_radialGaussianVectorDensity t).comp (measurable_id.sub_const z))
        (by fun_prop),
        ← radialGaussianVectorMeasure_add_map_eq_density t z ht,
        lintegral_map (by fun_prop)
          (by fun_prop)]
      rfl)

end DOZZ.Proofs
