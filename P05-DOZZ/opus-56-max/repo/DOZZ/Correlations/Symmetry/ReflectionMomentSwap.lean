module

public import DOZZ.GFF.LogPairing
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import DOZZ.Statements.Complex.ComplexPolydisc
public import Mathlib.Analysis.Distribution.TestFunction
public import DOZZ.GMC.Moments.InversionMixedCovariance
public import DOZZ.GFFStructure.CirclePotential
public import Mathlib.MeasureTheory.Group.Integral
public import DOZZ.GFFStructure.AnnularCircleEnergy
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GFF.EnergyPositivity
public import DOZZ.GFF.Potential
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.Interval.Set.Disjoint
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLawExists
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.GFFStructure.GaussianClosure
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import DOZZ.GMC.Construction.CircleAverageJointVersion
public import DOZZ.GFFStructure.CircleVersion
public import DOZZ.GFFStructure.AnnularWeakLimit
public import DOZZ.GMC.FieldGaussianCommonScalar
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
public import DOZZ.GMC.Moments.InversionCutoff
public import Mathlib.Topology.UniformSpace.HeineCantor
public import DOZZ.Correlations.Symmetry.CorrelatedScalarLimit
public import DOZZ.GMC.Construction.GMCVaryingWeightedTotalMassLimit
public import DOZZ.GMC.SharpMoments.PaleyZygmund
import DOZZ.ShiftEquations.Mobius.RepinGMC
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.Correlations.Symmetry.InversionSwap
public import DOZZ.GMC.Construction.GMCGeneralTiltLimit
public import DOZZ.GMC.SharpMoments.ReverseJensen

@[expose] public noncomputable section

open Set TopologicalSpace MeasureTheory Filter ProbabilityTheory
open scoped Distributions Topology ENNReal

namespace DOZZ.Proofs

/-- The change in the equator pinning potential under the swap of zero and one. -/
def symmetryReflectionPotential (x : ℂ) : ℝ :=
  Real.log (normPlus (1 - x)) - Real.log (normPlus x)

/-- Reflection is involutive. -/
theorem symmetryReflection_involutive : Function.Involutive  fun x : ℂ => 1 - x  := by
  simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure ℂ} (γ : ℝ) {P : Measure Ω} {f : TestFn}
  (t : ℝ) (x : ℂ) {X : Ω → Distr} {w : BoundedContinuousFunction ℂ ℝ} {M : Ω → Measure ℂ}
  {g : TestFn} (r : ℝ) {Xc : Ω → ℂ → ℝ → ℝ} (c : ℝ)

/-- The potential reverses sign under reflection. -/
theorem symmetryReflectionPotential_reflect :
    symmetryReflectionPotential (1 - x) = -symmetryReflectionPotential x := by
  unfold symmetryReflectionPotential
  simp

/-- The affine re-pinning potential is continuous on the plane. -/
theorem symmetryReflectionPotential_continuous : Continuous symmetryReflectionPotential := by
  have hn : Continuous  fun x : ℂ => normPlus x  := continuous_const.max continuous_norm
  have hp (x : ℂ)  :=
    (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖x‖)).ne'
  exact ((hn.comp (continuous_const.sub continuous_id)).log fun x => hp _).sub
    (hn.log hp)

/-- The change of pinning is uniformly bounded, including at infinity. -/
theorem symmetryReflectionPotential_bound (x : ℂ) :
    |symmetryReflectionPotential x| ≤ Real.log 2 := by
  have hu y : symmetryReflectionPotential y ≤ Real.log 2 := by
    have hp : 0 < normPlus y := lt_of_lt_of_le zero_lt_one (le_max_left ..)
    have hq : 0 < normPlus _ := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖1 - y‖)
    unfold symmetryReflectionPotential
    rw [← Real.log_div hq.ne' hp.ne']
    apply Real.log_le_log (by positivity)
    exact (div_le_iff₀ hp).mpr (by
        grind [normPlus, norm_sub_le, norm_one])
  apply abs_le.mpr
  constructor
  · have h := hu (1 - x)
    grind [symmetryReflectionPotential_reflect]
  grind

/-- A bounded continuous representative of the affine pinning potential for Gaussian tilt. -/
def symmetryReflectionPotentialBCF : BoundedContinuousFunction ℂ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup symmetryReflectionPotential
    symmetryReflectionPotential_continuous (Real.log 2) (fun x => by
      simpa only [Real.norm_eq_abs] using symmetryReflectionPotential_bound x)

/-- The affine interchange of the two finite insertions as a homeomorphism. -/
def symmetryReflectionHomeomorph : ℂ ≃ₜ ℂ where
  toFun x := 1 - x
  invFun x := 1 - x
  left_inv := symmetryReflection_involutive
  right_inv := symmetryReflection_involutive
  continuous_toFun := continuous_const.sub continuous_id
  continuous_invFun := continuous_const.sub continuous_id

/-- Pullback of a test density through the unit-Jacobian reflection. -/
def symmetryReflectionTest (f : TestFn) : TestFn :=
  ⟨fun x => f (1 - x), f.contDiff.comp (contDiff_const.sub contDiff_id),
    f.hasCompactSupport.comp_homeomorph symmetryReflectionHomeomorph, subset_univ _⟩

/-- Reflection preserves every uniform derivative norm. -/
theorem norm_iteratedFDeriv_symmetryReflection (f : ℂ → ℝ) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun y => f (1 - y)) x‖ = ‖iteratedFDeriv ℝ i f (1 - x)‖ := by
  have hn := (LinearIsometryEquiv.neg ℝ).norm_iteratedFDeriv_comp_right (fun y => f (1 + y)) x i
  simp at hn
  rw [show iteratedFDeriv ℝ i _ (-x) =
      iteratedFDeriv ℝ i f (1 - x) by
      simp only [← iteratedFDerivWithin_univ]
      simpa only [vadd_set_univ, sub_eq_add_neg] using
        iteratedFDerivWithin_comp_add_left (𝕜 := ℝ) (f := f) (s := univ) ..] at hn
  assumption

/-- Pullback on a fixed compact support, with its derivative seminorm bounds. -/
def symmetryReflectionSupportedCLM (K : Compacts ℂ) :
    𝓓_{K}(ℂ, ℝ) →L[ℝ] 𝓓_{K.map symmetryReflectionHomeomorph symmetryReflectionHomeomorph.continuous}(ℂ, ℝ) := by
  apply ContDiffMapSupportedIn.mkCLM ℝ (fun f x => f (1 - x))
  · intro f g x; rfl
  · intro c f x; rfl
  · intro f; exact f.contDiff.comp (contDiff_const.sub contDiff_id)
  · intro f x hx
    apply f.zero_on_compl
    intro h
    apply hx
    exact ⟨1 - x, h, symmetryReflection_involutive x⟩
  · intro i _hi
    refine ⟨{i}, 1, zero_le_one, fun f x _hx => ?_⟩
    rw [norm_iteratedFDeriv_symmetryReflection]
    simpa only [Finset.sup_singleton, one_mul] using
      ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top (𝕜 := ℝ)
        (f := f) (x := 1 - x)

/-- The test pullback is continuous for the actual test-function topology. -/
def symmetryReflectionTestCLM : TestFn →L[ℝ] TestFn := by
  apply TestFunction.mkCLM ℝ symmetryReflectionTest
  · intro f g; ext x; rfl
  · intro c f; ext x; rfl
  · intro K hK
    have he : symmetryReflectionTest ∘ TestFunction.ofSupportedIn hK =
        TestFunction.ofSupportedIn (subset_univ _) ∘ symmetryReflectionSupportedCLM K := by
      funext f
      ext x
      rfl
    rw [he]
    exact (TestFunction.continuous_ofSupportedIn (subset_univ _)).comp
      (symmetryReflectionSupportedCLM K).continuous

/-- The finite-energy scalar normalization of reflection. -/
def symmetryReflectionKappa : ℝ :=
  ∫ w, Real.log (normPlus w) ∂circleMeasure 1 0

/-- The mixed point/circle potential contains both the pinning change and its circle average. -/
theorem reflection_source_circle_potential :
     ∫ w, gffKernel (1 - x) w ∂circleMeasure 1 0  =
      symmetryReflectionPotential x + symmetryReflectionKappa := by
  rw [integral_gffKernel_circleMeasure]
  simp
  unfold symmetryReflectionPotential symmetryReflectionKappa normPlus
  ring

/-- Actual cross covariance of a reflected test with the source normalization circle. -/
theorem reflection_test_circle_cross :
    circleCross 1 0 (symmetryReflectionTest f) =
      ∫ x, f x * (symmetryReflectionPotential x + symmetryReflectionKappa) := by
  unfold circleCross
  rw [show (fun y : ℂ => symmetryReflectionTest f y *
      ∫ w, gffKernel y w ∂circleMeasure 1 0) =
      fun y => (fun x : ℂ => f x * (symmetryReflectionPotential x + symmetryReflectionKappa))
        _ by
      funext y
      have hp := reflection_source_circle_potential (1 - y)
      rw [show (1 : ℂ) - (1 - y) = y by ring] at hp
      rw [hp]
      rfl]
  exact MeasureTheory.integral_sub_left_eq_self (fun x => f x * (symmetryReflectionPotential x + symmetryReflectionKappa)) MeasureTheory.volume 1

/-- The normalization circle has variance twice the pinning constant. -/
theorem reflection_normalization_variance (hX : IsEquatorGFF P X) (hXc : IsCircleAverage P X Xc) :
    gaussianVariance P (fun ω => Xc ω 1 0) = 2 * symmetryReflectionKappa := by
  unfold gaussianVariance
  rw [ fun x y r => isCircleAverage_covariance hX x hXc r y ]
  change circleSelfEnergy .. = _
  simp [circleSelfEnergy_eq, symmetryReflectionKappa]

/-- Reflection sends each uniform circle to the reflected uniform circle. -/
theorem symmetryReflection_circle_integral {f : ℂ → ℝ} (hf : Measurable f) :
     ∫ z, f (1 - z) ∂circleMeasure x r  = ∫ z, f z ∂circleMeasure (1 - x) r := by
  have hφ : Measurable (fun z : ℂ => 1 - z) := measurable_const.sub measurable_id
  have hφf : Measurable (fun z : ℂ => f _) := hf.comp hφ
  rw [integral_circleMeasure_eq_circleAverage x r hφf,
    integral_circleMeasure_eq_circleAverage _ r hf]
  calc
    _ =
        Real.circleAverage (fun z => f (-Real.exp (-r) * z + (1 - x))) 0 1 := by
      rw [Real.circleAverage_eq_circleAverage_zero_one]
      ring_nf
    _ = _ := Eq.trans (by
          simpa using (Real.circleAverage_eq_circleAverage_zero_one (f := f) (c := 1 - x)
                        (R := -Real.exp (-r))).symm) Real.circleAverage_neg_radius

/-- The reflection potential's circle mean is the difference of the two pinning means. -/
theorem symmetryReflection_circle_potential :
     ∫ z, symmetryReflectionPotential z ∂circleMeasure x r  =
       ∫ z, Real.log (normPlus z) ∂circleMeasure (1 - x) r  -
         ∫ z, Real.log (normPlus z) ∂circleMeasure x r  := by
  have hcont : Continuous  fun z : ℂ => Real.log (normPlus (1 - z))  :=
    continuous_log_normPlus.comp (continuous_const.sub continuous_id)
  change  ∫ z, _ - _
    ∂_  = _
  rw [integral_sub (integrable_circleMeasure_of_circleIntegrable x r hcont.measurable
                hcont.continuousOn.circleIntegrable') (integrable_log_normPlus_circleMeasure ..),
     fun x r => symmetryReflection_circle_integral x r continuous_log_normPlus.measurable ]

/-- The mixed reflected circle potential has exactly the two pinning corrections. -/
theorem symmetryReflection_circle_kernel (z : ℂ) :
     ∫ w, gffKernel (1 - z) w ∂circleMeasure (1 - x) r  =
       ∫ w, gffKernel z w ∂circleMeasure x r  + symmetryReflectionPotential z +
         ∫ w, symmetryReflectionPotential w ∂circleMeasure x r  := by
  rw [integral_gffKernel_circleMeasure, integral_gffKernel_circleMeasure,
    symmetryReflection_circle_potential, show ‖ 1 - x  - (1 - z)‖ = ‖x - z‖ by rw [show  1 - x  - (1 - z) = -(x - z) by ring, norm_neg]]
  unfold symmetryReflectionPotential
  ring

/-- The reflection pullback preserves test mass. -/
theorem symmetryReflection_testMass :
    testMass (symmetryReflectionTest f) = testMass f :=
  MeasureTheory.integral_sub_left_eq_self f MeasureTheory.volume 1

/-- Translation and negation preserve the logarithmic part of the test pairing. -/
theorem symmetryReflection_logPairing :
    testFnLogPairing (symmetryReflectionTest f) (symmetryReflectionTest g) =
      testFnLogPairing f g := by
  unfold testFnLogPairing
  convert  ((Measure.measurePreserving_sub_left volume 1).prod
  (Measure.measurePreserving_sub_left volume 1)).integral_comp
   (symmetryReflectionHomeomorph.prodCongr symmetryReflectionHomeomorph).measurableEmbedding _  using 1
  · congr 1
    funext p
    change f _ * g _ *  _  =
      f (1 - p.1) * g (1 - p.2) *  -Real.log ‖ 1 - p.1  - (1 - p.2)‖ 
    rw [show  1 - p.1  - (1 - p.2) = -(p.1 - p.2) by ring, norm_neg]

/-- Replacing the pinning potential adds exactly its bounded difference. -/
theorem symmetryReflection_testPotential :
    testFnPotential (symmetryReflectionTest f) = testFnPotential f +
      ∫ x, f x * symmetryReflectionPotential x := by
  unfold testFnPotential
  have h := MeasureTheory.integral_sub_left_eq_self (fun x => f x * Real.log (normPlus (1 - x))) MeasureTheory.volume 1
  rw [show (fun x : ℂ => f _ * Real.log _) =
      fun x => f (1 - x) * Real.log (normPlus x) by simp] at h
  change (∫ x, f _ * Real.log (normPlus x)) =
    (∫ x, _ * Real.log (normPlus x)) + _
  rw [h]
  have hi : Integrable (fun x : ℂ => f x * Real.log (normPlus x)) volume := (f.continuous.mul ((continuous_const.max continuous_norm).log
                                                                                                 fun x => (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)).ne')).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  have hd : Integrable (fun x : ℂ => f x * _) volume :=
    (f.continuous.mul symmetryReflectionPotential_continuous).integrable_of_hasCompactSupport
      f.hasCompactSupport.mul_right
  rw [← integral_add hi hd]
  congr 1
  funext x
  unfold symmetryReflectionPotential
  ring

/-- The covariance form carries the two correlated pinning corrections. -/
theorem gffCov_symmetryReflectionTest :
    gffCov (symmetryReflectionTest f) (symmetryReflectionTest g) = gffCov f g +
      (∫ x, f x * symmetryReflectionPotential x) * testMass g +
      testMass f *  ∫ x, g x * symmetryReflectionPotential x  := by
  grind [gffCov_eq_integral_gffKernel, symmetryReflection_testMass, symmetryReflection_testPotential, symmetryReflection_logPairing]

/-- The mixed energy transforms with both pinning corrections. -/
theorem reflection_circle_cross :
    circleCross (1 - x) r (symmetryReflectionTest f) = circleCross x r f +
      (∫ z, f z * symmetryReflectionPotential z) +
      testMass f *  ∫ z, symmetryReflectionPotential z ∂circleMeasure x r  := by
  have hi : Integrable (fun z => f z * ∫ w, gffKernel z w ∂circleMeasure x r) :=
    (f.continuous.mul (by
      simp_rw [integral_gffKernel_circleMeasure]
      exact (((continuous_const.max (by fun_prop)).log
                fun z => (lt_of_lt_of_le (Real.exp_pos _) (le_max_left ..)).ne').neg.add continuous_log_normPlus).add continuous_const)).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  have hd : Integrable (fun z => f z * _) :=
    (f.continuous.mul symmetryReflectionPotential_continuous).integrable_of_hasCompactSupport
      f.hasCompactSupport.mul_right
  unfold circleCross
  rw [← MeasureTheory.integral_sub_left_eq_self (fun z => symmetryReflectionTest f z *
    ∫ w, gffKernel .. ∂circleMeasure ..) MeasureTheory.volume 1]
  change (∫ z, f (1 - (1 - z)) *
    ∫ w, gffKernel (1 - z) w ∂circleMeasure ..) = _
  simp
  simp_rw [symmetryReflection_circle_kernel, mul_add]
  have ho := integral_add (hi.add hd)
    ((f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).mul_const (∫ w, symmetryReflectionPotential w ∂circleMeasure x r))
  have hin := integral_add hi hd
  simp at ho hin
  rw [ho, hin, integral_mul_const]
  rfl

/-- Circle self-energy transforms by twice the mean pinning correction. -/
theorem reflection_circle_self :
    circleSelfEnergy (1 - x) r = circleSelfEnergy x r +
      2 *  ∫ z, symmetryReflectionPotential z ∂circleMeasure x r  := by
  grind [circleSelfEnergy_eq, symmetryReflection_circle_potential]

/-- Reflection preserves the zero-gap limit for normalized weak circle approximations. -/
theorem reflection_circle_energy_gap :
    circleEnergyGap (1 - x) r (symmetryReflectionTest f) = circleEnergyGap x r f +
      2 * (testMass f - 1) * ((∫ z, f z * symmetryReflectionPotential z) -
         ∫ z, symmetryReflectionPotential z ∂circleMeasure x r ) := by
  unfold circleEnergyGap
  grind [gffCov_symmetryReflectionTest, reflection_circle_cross, reflection_circle_self]

/-- The Lebesgue mass of a test density, as a continuous distribution. -/
def symmetryTestIntegralCLM : TestFn →L[ℝ] ℝ :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℝ ℝ)
    volume (fun _ : ℂ => (1 : ℝ))

/-- The continuous mass functional has its intended integral value. -/
theorem symmetryTestIntegralCLM_apply :
    symmetryTestIntegralCLM f = ∫ x, f x := by
  rw [symmetryTestIntegralCLM,
    TestFunction.integralAgainstBilinCLM_eq_integral
      ((locallyIntegrable_const _).locallyIntegrableOn univ)]
  simp

/-- Actual correlated affine re-pinning on the original probability space. -/
def symmetryRepinnedField
    {Ω : Type*} (X : Ω → Distr) (L : Ω → ℝ) (ω : Ω) : Distr :=
  { toFun := fun f => X ω (symmetryReflectionTestCLM f) - L ω * symmetryTestIntegralCLM f
    map_add' := by
      intro f g
      rw [map_add, map_add, map_add]
      ring
    map_smul' := by
      intro c f
      rw [map_smul, map_smul, map_smul]
      simp only [smul_eq_mul, RingHom.id_apply]
      ring
    cont := ((X ω).continuous.comp symmetryReflectionTestCLM.continuous).sub
      (continuous_const.mul symmetryTestIntegralCLM.continuous) }

/-- Every re-pinned evaluation retains the correlated scalar subtraction. -/
theorem symmetryRepinnedField_apply
    {Ω : Type*} (X : Ω → Distr) (L : Ω → ℝ) (ω : Ω) (f : TestFn) :
    symmetryRepinnedField X L ω f = X ω (symmetryReflectionTest f) - L ω * ∫ x, f x := by
  change X ω (symmetryReflectionTestCLM f) - _ * symmetryTestIntegralCLM f = _
  rw [symmetryTestIntegralCLM_apply]
  rfl

/-- Correlated affine re-pinning produces a genuine equator GFF on the same probability space. -/
theorem isEquatorGFF_symmetryRepinnedField (hX : IsEquatorGFF P X) (hXc : IsCircleAverage P X Xc) :
    IsEquatorGFF P (symmetryRepinnedField X (fun ω => Xc ω 1 0)) := by
  refine ⟨hX.1, fun f => ?_⟩
  have hmeas : Measurable (fun ω => symmetryRepinnedField X ((fun ω => Xc ω 1 0) : Ω → ℝ) ω f) := by
      simp only [symmetryRepinnedField_apply]
      exact ((hX.2 (symmetryReflectionTest f)).1).sub (((hXc.1 0).comp (measurable_id.prodMk measurable_const)).mul_const _)
  refine ⟨hmeas, ?_⟩
  let a : Option (Fin 1) → ℝ := fun i => match i with
    | none => -(∫ x, f x)
    | some _ => 1
  obtain ⟨_hmem, v, hv⟩ := (equatorGFF_finite_evaluations_with_L_jointly_gaussian hX (fun _ : Fin 1 => symmetryReflectionTest f) (isCircleAverage_isGaussianL2Limit hX hXc 1 0)).2.2 a
  change P.map (fun ω => ∑ i, a i * (match i with
    | none => Xc ω 1 0
    | some _ => X ω (symmetryReflectionTest f))) = _ at hv
  rw [show (fun ω => ∑ i, a i * (match i with
      | none => Xc ω 1 0
      | some _ => X ω (symmetryReflectionTest f))) =
      fun ω => symmetryRepinnedField X (fun ω' => Xc ω' 1 0) ω f by
      funext ω
      simp only [Fintype.sum_option, a, Fin.sum_univ_one, one_mul, neg_mul,
        symmetryRepinnedField_apply]
      ring] at hv
  have hlaw : HasLaw _
      _ P := ⟨hmeas.aemeasurable, hv⟩
  refine ⟨v, ?_, hv⟩
  have hh := hlaw.variance_eq
  rw [variance_id_gaussianReal, show variance (fun ω => symmetryRepinnedField X (fun ω' => Xc ω' 1 0) ω f) P = gffCov f f by
      let  := hX.1
      let L := fun ω => Xc ω 1 0
      let A := fun ω => X ω (symmetryReflectionTest f)
      let m := testMass f
      have hL  := hXc.2.1 1 0
      have hAmean : ∫ ω, A ω ∂P = 0 := equatorGFF_test_integral X hX _
      have hLmean : ∫ ω, L ω ∂P = 0 := (circleAverage_isGaussianProcess P X Xc hX hXc).2 1 0
      have hi : Integrable (fun x : ℂ => f x) volume :=
        f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
      have hd : Integrable (fun x : ℂ => f x * _) volume :=
        (f.continuous.mul symmetryReflectionPotential_continuous).integrable_of_hasCompactSupport
          f.hasCompactSupport.mul_right
      rw [show (fun ω => symmetryRepinnedField X L ω f) = fun ω => A ω - m * L ω by
          funext ω
          rw [symmetryRepinnedField_apply]
          dsimp [A, L, m, testMass]
          ring, variance_fun_sub (equatorGFF_test_memLp X hX _) (hL.const_mul m), equatorGFF_test_variance X hX,
        covariance_const_mul_right, variance_const_mul, show variance L P = 2 * symmetryReflectionKappa by
          rw [variance_eq_integral hL.aemeasurable, hLmean]
          simp only [sub_zero, pow_two]
          exact reflection_normalization_variance hX hXc, show covariance A L P =
          ∫ x, f x * (symmetryReflectionPotential x + symmetryReflectionKappa) by
          rw [show covariance A L P = gaussianCovariance P A L by simp only [covariance, hAmean, hLmean, sub_zero, gaussianCovariance]]
          rw [(fun x r f => isCircleAverage_cross_covariance hX f hXc x r),
            reflection_test_circle_cross], show (∫ x, f x * (symmetryReflectionPotential x + symmetryReflectionKappa)) =
          (∫ x, f x * symmetryReflectionPotential x) + symmetryReflectionKappa * m by
          simp_rw [mul_add]
          rw [integral_add hd (hi.mul_const symmetryReflectionKappa), integral_mul_const]
          dsimp [m, testMass]
          ring,
        gffCov_symmetryReflectionTest]
      ring] at hh
  grind

/-- The ordinary circles of the correlated re-pinning are the reflected source circles
minus their equator normalization. -/
theorem isCircleAverage_symmetryRepinned (hX : IsEquatorGFF P X) (hXc : IsCircleAverage P X Xc) :
    IsCircleAverage P (symmetryRepinnedField X  fun ω => Xc ω 1 0 )
       fun ω x r => Xc ω (1 - x) r - Xc ω 1 0  := by
  let L ω := Xc ω 1 0
  let Y := symmetryRepinnedField X L
  let Z ω x r := Xc ω (1 - x) r - L ω
  obtain ⟨Yc, hYc⟩ := exists_equatorGFF_circle_average_witness (isEquatorGFF_symmetryRepinnedField hX hXc)
  apply isCircleAverage_of_ae_eq hYc
  · intro r
    exact ((hXc.1 r).comp (measurable_fst.prodMk
      (measurable_const.sub measurable_snd))).sub (((hXc.1 0).comp (measurable_id.prodMk measurable_const)).comp measurable_fst)
  intro x r
  obtain ⟨f, hgap, hint⟩ := exists_testFn_circleEnergyGap_and_integral_tendsto x r
  let D := ∫ z, symmetryReflectionPotential z ∂circleMeasure x r
  have hm : Tendsto (fun n => testMass (f n)) atTop (𝓝 1) := by
    let := circleMeasure_isProbability x r
    simpa [testMass] using hint (fun _ => (1 : ℝ)) continuous_const
  have ha := hXc.2.2 (1 - x) r (fun n => symmetryReflectionTest (f n)) (by
      simp_rw [reflection_circle_energy_gap]
      have h := hgap.add (((hm.sub_const 1).const_mul 2).mul ((hint _ symmetryReflectionPotential_continuous).sub_const D))
      grind)
  have hb : Tendsto (fun n => eLpNorm (fun ω => (1 - testMass (f n)) * L ω) 2 P)
      atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.mul_const (by
        have h : Tendsto (fun n => 1 - testMass (f n)) atTop (𝓝 (0 : ℝ)) := by
          simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop _).sub hm
        exact (continuous_enorm.tendsto _).comp h) (Or.inr (hXc.2.1 1 0).eLpNorm_ne_top)
    simp at h
    have he n : eLpNorm (fun ω => _ * L ω) 2 P =
        ‖1 - testMass _‖ₑ * eLpNorm L 2 P := eLpNorm_const_smul (1 - testMass (f n)) L ..
    grind
  have he n : (fun ω => Y ω (f n) - Z ω x r) =
      (fun ω => X ω (symmetryReflectionTest (f n)) - Xc ω (1 - x) r) +
        (fun ω => (1 - testMass (f n)) * L ω) := by
    funext ω
    dsimp [Y, Z]
    rw [symmetryRepinnedField_apply]
    dsimp [testMass]
    ring
  have hz : Tendsto (fun n => eLpNorm (fun ω => Y ω (f n) - Z ω x r) 2 P)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simp)
      (by simpa using ha.add hb) fun _ => bot_le
    intro n
    change eLpNorm _ 2 P ≤ _
    rw [he]
    exact eLpNorm_add_le (by norm_num)
  have hcanon := hYc.2.2 x r f hgap
  exact tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
                                      (by assumption) : TendstoInMeasure P (fun n ω => Y ω (f n)) ..) (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
                                          (by assumption))

/-- Reflection's circle pinning error is uniformly at most twice its radius. -/
theorem symmetryReflection_circle_potential_error :
    |(∫ z, symmetryReflectionPotential z ∂circleMeasure x r) -
      symmetryReflectionPotential x| ≤ 2 * Real.exp (-r) := by
  rw [symmetryReflection_circle_potential]
  unfold symmetryReflectionPotential
  have h z : |(∫ w, Real.log (normPlus w) ∂circleMeasure z r) -
      Real.log (normPlus z)| ≤ Real.exp (-r) := by
    grind [integral_circleMeasure_eq_circleAverage, continuous_log_normPlus.measurable, CirclePotential.abs_circleAverage_log_normPlus_sub_le, Real.exp_pos]
  grind

/-- Circle integration can be expressed on a fixed origin circle. -/
theorem symmetryReflection_circle_translate {f : ℂ → ℝ} (hf : Measurable f) :
     ∫ z, f z ∂circleMeasure x r  = ∫ z, f (z + x) ∂circleMeasure 0 r := by
  have hfx : Measurable  fun z => f (z + x)  := hf.comp (measurable_id.add_const x)
  rw [integral_circleMeasure_eq_circleAverage x r hf,
    integral_circleMeasure_eq_circleAverage 0 r hfx,
    Real.circleAverage_eq_circleAverage_zero_one (f := f) (c := x) (R := Real.exp _),
    Real.circleAverage_eq_circleAverage_zero_one 
      (c := 0) (R := Real.exp _)]
  simp

/-- The bounded continuous circle mean of reflection's pinning potential. -/
def symmetryCirclePotentialMean (r : ℝ) : BoundedContinuousFunction ℂ ℝ := by
  let F : ℂ → ℝ := fun x => ∫ z, symmetryReflectionPotential z ∂circleMeasure x r
  have hF : Continuous F := by
    have he : F = fun x => ∫ z, symmetryReflectionPotential (z + x) ∂circleMeasure 0 r := by
      funext x
      exact symmetryReflection_circle_translate x r symmetryReflectionPotential_continuous.measurable
    rw [he]
    let := circleMeasure_isProbability (0 : ℂ) r
    rw [continuous_iff_continuousAt]
    intro x
    apply continuousAt_of_dominated (bound := fun _ => Real.log 2)
    · exact .of_forall (fun y =>
        (symmetryReflectionPotential_continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    · exact .of_forall (fun y => ae_of_all _ (fun z => by
        rw [Real.norm_eq_abs]
        exact symmetryReflectionPotential_bound (z + y)))
    · exact integrable_const _
    · exact ae_of_all _ (fun z =>
        (symmetryReflectionPotential_continuous.comp (continuous_const.add continuous_id)).continuousAt)
  have hbound (x : ℂ) : |F x| ≤ Real.log 2 := by
    let := circleMeasure_isProbability x r
    have hi : Integrable (fun z => symmetryReflectionPotential z) (circleMeasure x r) :=
      integrable_circleMeasure_of_circleIntegrable x r symmetryReflectionPotential_continuous.measurable
        symmetryReflectionPotential_continuous.continuousOn.circleIntegrable'
    calc
      _ ≤ ∫ z, |symmetryReflectionPotential z| ∂circleMeasure x r := abs_integral_le_integral_abs
      _ ≤ ∫ _ : ℂ, Real.log 2 ∂circleMeasure x r :=
        integral_mono hi.norm (integrable_const _) (symmetryReflectionPotential_bound)
      _ = _ := by rw [integral_const, probReal_univ, one_smul]
  exact BoundedContinuousFunction.mkOfBound ⟨F, hF⟩ (2 * Real.log 2) (fun x y => by
    change dist (F x) (F y) ≤ _
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith only [hbound x, hbound y]))

theorem symmetryCirclePotentialMean_apply :
    symmetryCirclePotentialMean r x = ∫ z, symmetryReflectionPotential z ∂circleMeasure x r := rfl

/-- The raw second moment used by Wick normalization is the exact circle self-energy. -/
theorem reflection_circle_square_energy (hX : IsEquatorGFF P X) (hXc : IsCircleAverage P X Xc) :  ∫ ω, Xc ω x r ^ 2 ∂P  = circleSelfEnergy x r := by
  have hc := circleAverage_covariance_self X Xc hX hXc x r
  simp only [ProbabilityTheory.covariance, (circleAverage_isGaussianProcess P X Xc hX hXc).2 x r, sub_zero] at hc
  grind

/-- Exponentiation of a bounded continuous real potential. -/
def symmetryExponentialBCF (f : BoundedContinuousFunction ℂ ℝ) :
    BoundedContinuousFunction ℂ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => Real.exp (f x), Real.continuous_exp.comp f.continuous⟩
    (2 * Real.exp ‖f‖) (fun x y => by
      change dist (Real.exp (f x)) (Real.exp (f y)) ≤ _
      rw [Real.dist_eq]
      have hx : |Real.exp (f x)| ≤ Real.exp ‖f‖ := by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (f.norm_coe_le_norm x))
      have hy : |Real.exp (f y)| ≤ Real.exp ‖f‖ := by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (f.norm_coe_le_norm y))
      exact (abs_sub _ _).trans (by linarith only [hx, hy]))

/-- The deterministic finite-cutoff density after reflection and re-pinning. -/
def symmetryReflectionCutoffWeight (γ r : ℝ) : BoundedContinuousFunction ℂ ℝ :=
  symmetryExponentialBCF (γ ^ 2 • symmetryCirclePotentialMean r + (4 : ℝ) • symmetryReflectionPotentialBCF)

/-- The limiting deterministic density after reflection and re-pinning. -/
def symmetryReflectionLimitWeight (γ : ℝ) : BoundedContinuousFunction ℂ ℝ :=
  symmetryExponentialBCF ((γ ^ 2 + 4) • symmetryReflectionPotentialBCF)

theorem symmetryReflectionCutoffWeight_apply :
    symmetryReflectionCutoffWeight γ r x = Real.exp (γ ^ 2 * symmetryCirclePotentialMean r x +
      4 * symmetryReflectionPotential x) := by
  rfl

theorem symmetryReflectionLimitWeight_apply :
    symmetryReflectionLimitWeight γ x = Real.exp ((γ ^ 2 + 4) * symmetryReflectionPotential x) := rfl

/-- The real total mass of a nonnegative bounded density is its Bochner integral. -/
theorem symmetry_weighted_total_eq_integral [IsFiniteMeasure μ] (hw : ∀ z, 0 ≤ w z) :
    ((μ.withDensity  fun z => ENNReal.ofReal (w z) ) univ).toReal = ∫ z, w z ∂μ := by
  have hm   :=
    ENNReal.measurable_ofReal.comp w.continuous.measurable
  have hf : ∀ᵐ z ∂μ, ENNReal.ofReal (w z) < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have h := integral_withDensity_eq_integral_toReal_smul hm hf fun _  => (1 : ℝ)
  simp_all [Measure.real_def]

variable (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hXc : IsCircleAverage P X Xc) (hγ2 : γ < 2)
  (hM : IsGMCOf P X γ M)

include hX hXc hM in
/-- Uniformly convergent nonnegative weights give convergence of actual real integrals. -/
theorem regularizedGMC_varying_bcf_integral {u : ℝ → BoundedContinuousFunction ℂ ℝ} (hu : ∀ r x, 0 ≤ u r x) {v : BoundedContinuousFunction ℂ ℝ} (hv : ∀ x, 0 ≤ v x) (hconv : TendstoUniformly (fun r x => u r x) v atTop) :
    TendstoInMeasure P (fun r ω => ∫ x, u r x ∂regularizedGMC P Xc γ r ω) atTop
      (fun ω => ∫ x, v x ∂M ω) := by
  apply TendstoInMeasure.congr _ _ (regularizedGMC_varyingWithDensity_univ_mass_tendstoInMeasure P hX hXc hM hu hv hconv)
  · intro r
    filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ r] with ω hω
    grind [symmetry_weighted_total_eq_integral]
  · exact ae_of_all _ fun ω => by
     let := hM.1 ω
     exact symmetry_weighted_total_eq_integral hv

/-- The coupled chaos measure obtained by reflection and correlated equator re-pinning. -/
def symmetryRepinnedChaos {Ω : Type*} (γ : ℝ) (M : Ω → Measure ℂ)
    (L : Ω → ℝ) (ω : Ω) : Measure ℂ :=
  ENNReal.ofReal (Real.exp (-γ * L ω)) •
    ((M ω).map (fun x : ℂ => 1 - x)).withDensity
      (fun x => ENNReal.ofReal (symmetryReflectionLimitWeight γ x))

/-- Real test integrals of a reflected weighted measure use the literal affine pullback. -/
theorem symmetry_reflection_weighted_integral (f : BoundedContinuousFunction ℂ ℝ) (hw : ∀ x, 0 ≤ w x) :
     ∫ x, f x ∂(μ.map  fun x  => 1 - x ).withDensity
      (fun x => ENNReal.ofReal (w x))  = ∫ x, f (1 - x) * w (1 - x) ∂μ := by
  have hW : Measurable  fun x => ENNReal.ofReal _  :=
    ENNReal.measurable_ofReal.comp w.continuous.measurable
  rw [integral_withDensity_eq_integral_toReal_smul hW (by simp), show (fun x => (ENNReal.ofReal _).toReal • f x) = fun x => f x * w x by
      grind [ENNReal.toReal_ofReal, smul_eq_mul]]
  apply integral_map <;> fun_prop

theorem symmetryRepinnedChaos_integral {Ω : Type*} (γ : ℝ) (M : Ω → Measure ℂ)
    (L : Ω → ℝ) (ω : Ω) (f : BoundedContinuousFunction ℂ ℝ) :
     ∫ x, f x ∂symmetryRepinnedChaos γ M L ω  = Real.exp (-γ * L ω) *
      ∫ x, f (1 - x) * symmetryReflectionLimitWeight γ (1 - x) ∂M ω := by
  rw [symmetryRepinnedChaos, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    symmetry_reflection_weighted_integral f fun x => by rw [symmetryReflectionLimitWeight_apply]; positivity]

/-- A constant shift cancels after integration against a bounded continuous weight. -/
theorem symmetry_integral_shift_cancel [IsFiniteMeasure μ] {g : BoundedContinuousFunction ℂ ℝ} :
     ∫ x, (g x + c) * w x ∂μ  -  ∫ x, c * w x ∂μ  = ∫ x, g x * w x ∂μ := by
  have hi : Integrable (fun x => _ * w x) μ := (g * w).integrable μ
  have hc : Integrable (fun x => c * w x) μ := (w.integrable μ).const_mul c
  rw [show (fun x => (g x + c) * w x) = fun x => g x * w x + c * w x by grind, integral_add hi hc, add_sub_cancel_right]

include hX hXc hM in
/-- Reflection and correlated re-pinning identify the ordinary limiting chaos on the same
probability space, rather than just identifying its marginal law. -/
theorem isGMCOf_symmetryRepinnedChaos :
    IsGMCOf P (symmetryRepinnedField X (fun ω => Xc ω 1 0)) γ
      (symmetryRepinnedChaos γ M (fun ω => Xc ω 1 0)) := by
  let  := hX.1
  refine ⟨by
      intro ω
      let := hM.1 ω
      let  : IsFiniteMeasure (((M ω).map fun x  => 1 - x).withDensity (fun z => ENNReal.ofReal ((symmetryReflectionLimitWeight γ) z))) := by
          apply isFiniteMeasure_withDensity
          apply ne_of_lt
          exact (lintegral_mono fun z => ENNReal.ofReal_le_ofReal
                 ((le_abs_self _).trans ((symmetryReflectionLimitWeight γ).norm_coe_le_norm z))).trans_lt (by
                  rw [lintegral_const]
                  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ((M ω).map fun x  => 1 - x) Set.univ))
      exact Measure.smul_finite _ ENNReal.ofReal_ne_top,
    (fun ω x r => Xc ω _ r - Xc ω 1 0),
    isCircleAverage_symmetryRepinned hX hXc, ?_⟩
  intro f
  let φ : ContinuousMap ℂ ℂ := ⟨fun x => 1 - x, continuous_const.sub continuous_id⟩
  let g := f.compContinuous φ
  let C  := BoundedContinuousFunction.const ℂ ‖f‖
  let w : ℝ → BoundedContinuousFunction ℂ ℝ := fun r =>
    (symmetryReflectionCutoffWeight γ r).compContinuous φ
  let v := (symmetryReflectionLimitWeight γ).compContinuous φ
  have hw r x : 0 ≤ w r x := by
    change 0 ≤ symmetryReflectionCutoffWeight γ r (1 - x)
    rw [symmetryReflectionCutoffWeight_apply]
    positivity
  have hv x : 0 ≤ v x := by
    change 0 ≤ symmetryReflectionLimitWeight γ (1 - x)
    rw [symmetryReflectionLimitWeight_apply]
    positivity
  have hg x : 0 ≤ (g + C) x := by
    change 0 ≤ f (1 - x) + ‖f‖
    have h := f.norm_coe_le_norm (1 - x)
    rw [Real.norm_eq_abs] at h
    grind
  have hwconv : Tendsto w atTop (𝓝 v) :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
      ((show TendstoUniformly (fun r x => symmetryReflectionCutoffWeight γ r x) (symmetryReflectionLimitWeight γ) atTop by
      let B := (γ ^ 2 + 4) * Real.log 2
      have hb r x : |γ ^ 2 * symmetryCirclePotentialMean r x +
          4 * symmetryReflectionPotential x| ≤ B := by
        calc
          _ ≤ γ ^ 2 * Real.log 2 + 4 * Real.log 2 := (abs_add_le _ _).trans (by
                rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg γ), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
                exact add_le_add (mul_le_mul_of_nonneg_left (by
                    let := circleMeasure_isProbability x r
                    rw [symmetryCirclePotentialMean_apply]
                    exact (abs_integral_le_integral_abs.trans (integral_mono (integrable_circleMeasure_of_circleIntegrable x r symmetryReflectionPotential_continuous.measurable
                                                                                symmetryReflectionPotential_continuous.continuousOn.circleIntegrable').norm (integrable_const _) symmetryReflectionPotential_bound)).trans_eq (by simp)) (sq_nonneg _))
                  (mul_le_mul_of_nonneg_left (symmetryReflectionPotential_bound x) (by norm_num)))
          _ = B := by ring
      have hv x : |(γ ^ 2 + 4) * symmetryReflectionPotential x| ≤ B := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ γ ^ 2 + 4)]
        exact mul_le_mul_of_nonneg_left (symmetryReflectionPotential_bound x) (by positivity)
      have he := UniformContinuousOn.comp_tendstoUniformly  (g := Real.exp)
        (fun r x => abs_le.mp (hb r x)) (fun x => abs_le.mp (hv x))
        (isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_exp.continuousOn) (by
          rw [Metric.tendstoUniformly_iff]
          intro ε hε
          filter_upwards [(show Tendsto (fun r : ℝ => γ ^ 2 * (2 * Real.exp (-r))) atTop _ by
              simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 2 |>.const_mul (γ ^ 2)).eventually (gt_mem_nhds hε)] with r hr x
          rw [Real.dist_eq, show |(γ ^ 2 + 4) * symmetryReflectionPotential x -
              (γ ^ 2 * symmetryCirclePotentialMean r x + 4 * symmetryReflectionPotential x)| =
              γ ^ 2 * |symmetryCirclePotentialMean r x - symmetryReflectionPotential x| by
              rw [show (γ ^ 2 + 4) * symmetryReflectionPotential x -
                (γ ^ 2 * symmetryCirclePotentialMean r x + 4 * symmetryReflectionPotential x) =
                -(γ ^ 2 * (symmetryCirclePotentialMean r x - symmetryReflectionPotential x)) by ring,
                abs_neg, abs_mul, abs_of_nonneg (sq_nonneg γ)], symmetryCirclePotentialMean_apply]
          exact (mul_le_mul_of_nonneg_left (symmetryReflection_circle_potential_error x r)
            (sq_nonneg γ)).trans_lt hr)
      assumption).comp _)
  have hA := regularizedGMC_varying_bcf_integral γ hX hXc hM (fun r x => by
      change 0 ≤ (g + C) x * w r x
      bound) (fun x => by
      change 0 ≤ (g + C) x * v x
      exact mul_nonneg (hg x) (hv x)) (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
      (tendsto_const_nhds.mul hwconv))
  have hB := regularizedGMC_varying_bcf_integral γ hX hXc hM (u := fun r => C * w r) (v := C * v) (fun r x => by
      change 0 ≤ ‖f‖ * w r x
      bound) (fun x => by
      change 0 ≤ ‖f‖ * v x
      exact mul_nonneg (norm_nonneg _) (hv x)) (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
      (tendsto_const_nhds.mul hwconv))
  have hsub := tendstoInMeasure_sub_same_space hA hB
  have hsigned : TendstoInMeasure P
      (fun r ω => ∫ x, f (1 - x) * symmetryReflectionCutoffWeight γ r (1 - x)
        ∂regularizedGMC P Xc γ r ω) atTop
      (fun ω => ∫ x, f (1 - x) * symmetryReflectionLimitWeight γ (1 - x) ∂M ω) := by
    apply TendstoInMeasure.congr _ _ hsub
    · intro r
      filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ r] with ω hω
      let := hω
      exact symmetry_integral_shift_cancel _
    · exact ae_of_all _ fun ω => by
       let := hM.1 ω
       exact symmetry_integral_shift_cancel _
  have hLmeas : Measurable (fun ω => Real.exp (-γ * Xc ω 1 0)) :=
    Real.measurable_exp.comp (((hXc.1 0).comp
      (measurable_id.prodMk measurable_const)).const_mul _)
  have hscaled := DOZZ.Proofs.tendstoInMeasure_const_mul hLmeas hsigned
  simpa only [show ∀ (γ r : ℝ) (ω : Ω) (f : BoundedContinuousFunction ℂ ℝ), (∫ x, f x ∂regularizedGMC P (fun ω x r => Xc ω (1 - x) r - Xc ω 1 0) γ r ω) = Real.exp (-γ * Xc ω 1 0) * ∫ x, f (1 - x) * symmetryReflectionCutoffWeight γ r (1 - x) ∂regularizedGMC P Xc γ r ω by
      intro γ r ω f
      rw [show ∀ (γ r : ℝ) (ω : Ω), regularizedGMC P (fun ω x r => Xc ω (1 - x) r - Xc ω 1 0) γ r ω = ((regularizedGMC P Xc γ r ω).map (fun x : ℂ => 1 - x)).withDensity (fun x => ENNReal.ofReal (Real.exp (-γ * Xc ω 1 0 + γ ^ 2 * symmetryCirclePotentialMean r x + 4 * symmetryReflectionPotential x))) by
          intro γ r ω
          let  := hX.1
          have hd : Measurable  fun x : ℂ => ENNReal.ofReal
              (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P) *
                normPlus x ^ (-4 : ℝ))  :=
            ENNReal.measurable_ofReal.comp  ((Real.measurable_exp.comp
              (((hXc.1 r).comp (measurable_const.prodMk measurable_id)).const_mul γ |>.sub
                ((((hXc.1 r).comp measurable_swap).pow_const 2).stronglyMeasurable.integral_prod_right.measurable.const_mul _))).mul ((continuous_const.max continuous_norm).measurable.pow_const _)) 
          have hw : Measurable  fun x => ENNReal.ofReal (Real.exp (-γ * Xc ω 1 0 +
              γ ^ 2 * _ + 4 * _))  :=
            ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
              ((measurable_const.add ((symmetryCirclePotentialMean r).continuous.measurable.const_mul _)).add
                (symmetryReflectionPotential_continuous.measurable.const_mul _)))
          have hdφ : Measurable  fun x : ℂ => ENNReal.ofReal
              (_ *
                normPlus (1 - x) ^ (_ : ℝ))  := hd.comp (measurable_const.sub measurable_id)
          unfold regularizedGMC
          rw [measurePreserving_involutive_map_withDensity _ _ (Measure.measurePreserving_sub_left (volume : Measure ℂ) 1) symmetryReflection_involutive hd, ← withDensity_mul _ hdφ hw]
          congr 1
          funext x
          simp only [Pi.mul_apply]
          have hψ : 0 < normPlus (1 - x) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          rw [(fun x r => reflection_circle_square_energy x r (isEquatorGFF_symmetryRepinnedField hX hXc) (isCircleAverage_symmetryRepinned hX hXc)),
            (fun x r => reflection_circle_square_energy x r hX hXc), reflection_circle_self,
            ← symmetryCirclePotentialMean_apply, ← ENNReal.ofReal_mul
              (mul_nonneg (Real.exp_pos _).le
                (Real.rpow_nonneg hψ.le _))]
          congr 1
          rw [Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _) : 0 < normPlus x), Real.rpow_def_of_pos hψ, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1
          unfold symmetryReflectionPotential
          ring]
      have hW : Measurable  fun x => ENNReal.ofReal _  :=
        ENNReal.measurable_ofReal.comp (symmetryReflectionCutoffWeight γ r).continuous.measurable
      rw [show (fun x => ENNReal.ofReal _) =
          ENNReal.ofReal (Real.exp (-γ * Xc ω 1 0)) •
             fun x => ENNReal.ofReal (symmetryReflectionCutoffWeight γ r x)  by
          funext x
          simp only [Pi.smul_apply]
          rw [symmetryReflectionCutoffWeight_apply, smul_eq_mul,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          ring_nf, withDensity_smul _ hW, integral_smul_measure,
        ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul,
        symmetry_reflection_weighted_integral f fun x => by rw [symmetryReflectionCutoffWeight_apply]; positivity],
    symmetryRepinnedChaos_integral] using hscaled

/-- Scalar multiplication preserves the Gaussian closure on the same field. -/
theorem IsGaussianL2Limit_const_mul_symmetry (L : Ω → ℝ) (hL : IsGaussianL2Limit P X L) :
    IsGaussianL2Limit P X  fun ω => t * L ω  := by
  obtain ⟨hmem, f, hf⟩ := hL
  refine ⟨hmem.const_mul t, (fun n => t • f n), ?_⟩
  have he n : (fun ω => t * L ω - X ω (t • f n)) =
      t • (fun ω => L ω - X ω (f n)) := by
    funext ω
    rw [map_smul]
    simp
    ring
  have hnorm n : eLpNorm (fun ω => t * L ω - X ω (t • f n)) 2 P =
      ‖t‖ₑ * eLpNorm (fun ω => L ω - X ω (f n)) 2 P := by
    rw [he, eLpNorm_const_smul]
  simp only [hnorm]
  simpa using ENNReal.Tendsto.const_mul hf (Or.inr enorm_ne_top)

/-- The bounded correlation potential for the scaled normalization. -/
def symmetryTiltPotential (t : ℝ) : BoundedContinuousFunction ℂ ℝ :=
  t • (symmetryReflectionPotentialBCF - BoundedContinuousFunction.const ℂ symmetryReflectionKappa)

theorem symmetryTiltPotential_apply :
    symmetryTiltPotential t x = t * (symmetryReflectionPotential x - symmetryReflectionKappa) := rfl

/-- The canonical density picks up precisely the charge times the pinning change. -/
theorem rho_reflection_density (α₁ α₂ α₃ : ℝ) :
    normPlus (1 - x) ^ (γ * (α₁ + α₂ + α₃)) /
      (‖1 - x‖ ^ (γ * α₁) * ‖ 1 - x  - 1‖ ^ (γ * α₂)) =
    Real.exp (γ * (α₁ + α₂ + α₃) * symmetryReflectionPotential x) *
      (normPlus x ^ (γ * (α₂ + α₁ + α₃)) /
        (‖x‖ ^ (γ * α₂) * ‖x - 1‖ ^ (γ * α₁))) := by
  have hn y : 0 < normPlus y := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have he t : normPlus (1 - x) ^ t =
      Real.exp (t * symmetryReflectionPotential x) * normPlus x ^ t := by
    rw [Real.rpow_def_of_pos (hn _), Real.rpow_def_of_pos (hn x), ← Real.exp_add]
    congr 1
    unfold symmetryReflectionPotential
    ring
  rw [norm_sub_rev .., show  1 - x  - 1 = -x by ring, norm_neg, he]
  ring_nf

/-- The reflected canonical mass before correlated Gaussian tilt removes its pinning weight. -/
def symmetryCorrectedRho (γ a b c : ℝ) (μ : Measure ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (γ ^ 2 * sExp γ a b c * symmetryReflectionPotential x) *
    (normPlus x ^ (γ * (b + a + c)) / (‖x‖ ^ (γ * b) * ‖x - 1‖ ^ (γ * a)))) ∂μ

theorem symmetryCorrectedRho_density_measurable (a b : ℝ) :
    Measurable  fun x  => ENNReal.ofReal
      (Real.exp (γ ^ 2 * sExp γ a b c * symmetryReflectionPotential x) *
        (normPlus x ^ (γ * (b + a + c)) / (‖x‖ ^ (γ * b) * ‖x - 1‖ ^ (γ * a))))  := by
  unfold symmetryReflectionPotential normPlus
  fun_prop

/-- Finite positive exponential factors commute with every extended real power. -/
theorem symmetry_exp_mul_rpow (p : ℝ) (A : ℝ≥0∞) :
    (ENNReal.ofReal (Real.exp t) * A) ^ p = ENNReal.ofReal (Real.exp (t * p)) * A ^ p := by
  rw [ENNReal.mul_rpow_eq_ite]
  simp only [(ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne', ENNReal.ofReal_ne_top, false_and, false_or, ite_false]
  simp [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), Real.rpow_def_of_pos (Real.exp_pos _)]

/-- Spatial Cameron--Martin cancellation leaves only the scalar normalization. -/
theorem symmetryCorrectedRho_tilt (a b : ℝ) :
    symmetryCorrectedRho γ a b c
      (μ.withDensity  fun x => ENNReal.ofReal
        (Real.exp (γ * symmetryTiltPotential (-γ * sExp γ a b c) x)) ) =
      ENNReal.ofReal (Real.exp (γ ^ 2 * sExp γ a b c * symmetryReflectionKappa)) *
        rho γ μ b a c := by
  have hW : Measurable  fun x => ENNReal.ofReal
      (Real.exp (γ * symmetryTiltPotential (-γ * sExp γ a b c) x))  :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  unfold symmetryCorrectedRho rho
  rw [lintegral_withDensity_eq_lintegral_mul _ hW
    (symmetryCorrectedRho_density_measurable ..), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [Pi.mul_def]
  apply lintegral_congr_ae
  exact ae_of_all _ fun x => by
   dsimp only
   rw [← ENNReal.ofReal_mul (by positivity), symmetryTiltPotential_apply, ← ENNReal.ofReal_mul (by positivity)]
   congr 1
   rw [← mul_assoc, ← Real.exp_add]
   ring_nf

include hX hM hγ hγ2

/-- Reflection exchanges the first two charges through correlated re-pinning and Gaussian tilt.
The identity holds for extended nonnegative moments, without a finiteness premise. -/
theorem rho_moment_swap12 (a b : ℝ) :
     ∫⁻ ω, rho γ (M ω) a b c ^ (-sExp γ a b c) ∂P  =
      ∫⁻ ω, rho γ (M ω) b a c ^ (-sExp γ a b c) ∂P := by
  obtain ⟨Xc, hXc, _⟩ := hM.2
  let L ω := Xc ω 1 0
  let Y := symmetryRepinnedField X L
  let N := symmetryRepinnedChaos γ M L
  let s := sExp γ a b c
  let t := -γ * s
  let A := γ ^ 2 * s ^ 2 * symmetryReflectionKappa
  let E := ENNReal.ofReal (Real.exp (-A))
  have hY : IsEquatorGFF P Y := isEquatorGFF_symmetryRepinnedField hX hXc
  have hN : IsGMCOf P Y γ N := isGMCOf_symmetryRepinnedChaos γ hX hXc hM
  have hV : gaussianVariance P (fun ω => t * L ω) / 2 = A := by
    rw [show ∀ (P : Measure Ω) (L : Ω → ℝ) (t : ℝ), gaussianVariance P (fun ω => t * L ω) = t ^ 2 * gaussianVariance P L by
        grind [gaussianVariance, gaussianCovariance, integral_const_mul], reflection_normalization_variance hX hXc]
    ring
  let H := fun (_ : TestFn → ℝ) (μ : Measure ℂ) => symmetryCorrectedRho γ a b c μ ^ (-s)
  have htilt := equatorGFF_GMC_tilt (H := H) hY (isCircleAverage_symmetryRepinned hX hXc) hN (IsGaussianL2Limit_const_mul_symmetry (P := P) (X := Y) t L (by
      let L ω := Xc ω 1 0
      have hL  := hXc.2.1 1 0
      obtain ⟨f, hgap, hint⟩ := exists_testFn_circleEnergyGap_and_integral_tendsto 0 0
      have hmass : Tendsto (fun n => testMass (f n)) atTop (𝓝 1) := by
        let := circleMeasure_isProbability (0 : ℂ) 0
        simpa [testMass] using (hint (fun _ => (1 : ℝ)) continuous_const)
      have hsource : Tendsto (fun n => eLpNorm (fun ω => X ω (f n)) 2 P) atTop (𝓝 0) := by
        have h := hXc.2.2 0 0 f hgap
        have he n : eLpNorm (fun ω => X ω (f n) - Xc ω 0 0) 2 P =
            eLpNorm (fun ω => X ω (f n)) 2 P := by
          apply eLpNorm_congr_ae
          filter_upwards [circleAverage_equator_ae_eq_zero X Xc hXc] with ω hω
          simp_all
        simp_all
      have hscalar : Tendsto (fun n => eLpNorm (fun ω =>
          (1 - testMass (f n)) * L ω) 2 P) atTop (𝓝 0) := by
        have h := ENNReal.Tendsto.mul_const (by simpa only [enorm_zero, Function.comp_def] using (continuous_enorm.tendsto (0 : ℝ)).comp (by simpa only [sub_self] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hmass)) (Or.inr hL.eLpNorm_ne_top)
        have he n : eLpNorm (fun ω => (1 - testMass (f n)) * L ω) 2 P =
            ‖1 - testMass (f n)‖ₑ * eLpNorm L 2 P := by
          simpa only [Pi.smul_def, smul_eq_mul] using
            eLpNorm_const_smul (1 - testMass (f n)) L ..
        grind
      let g n := -(symmetryReflectionTest (f n))
      refine ⟨hL, g, ?_⟩
      have he n : (fun ω => L ω - symmetryRepinnedField X L ω (g n)) =
          fun ω => X ω (f n) + (1 - testMass (f n)) * L ω := by
        funext ω
        rw [symmetryRepinnedField_apply, show symmetryReflectionTest _ = -(f n) by
            ext x
            change -(f n _) = -(f n x)
            simp, show (∫ x, g n x) = -testMass _ by
            change (∫ x, -(symmetryReflectionTest _ x)) = _
            rw [integral_neg]
            exact congrArg Neg.neg (symmetryReflection_testMass), map_neg]
        ring
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simp)
        (by simpa using hsource.add hscalar)
        fun _ => bot_le
      intro n
      change eLpNorm (fun ω => L ω - symmetryRepinnedField X L ω _) 2 P ≤ _
      rw [he]
      have h := eLpNorm_add_le (μ := P) (p := (2 : ℝ≥0∞))
        (f := fun ω => X ω (f n)) (g := fun ω => (1 - testMass (f n)) * L ω) (by norm_num)
      assumption)) hγ hγ2 (by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      filter_upwards [(show Tendsto (fun r  => |t| * (2 * Real.exp (-r))) atTop _ by
          simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 2 |>.const_mul |t|).eventually (gt_mem_nhds hε)] with r hr x
      rw [show ∀ (P : Measure Ω) (A L : Ω → ℝ) (t : ℝ), gaussianCovariance P A (fun ω => t * L ω) = t * gaussianCovariance P A L by
          grind [gaussianCovariance, integral_const_mul], show ∀ (x : ℂ) (r : ℝ), gaussianCovariance P (fun ω => Xc ω (1 - x) r - Xc ω 1 0) _ = (∫ z, symmetryReflectionPotential z ∂circleMeasure ..) - symmetryReflectionKappa by
          intro x r
          let := circleMeasure_isProbability (1 - x) r
          let L ω := Xc ω 1 0
          rw [show gaussianCovariance .. =
              gaussianCovariance .. - gaussianVariance .. by
              unfold gaussianCovariance gaussianVariance
              simp_rw [sub_mul]
              exact integral_sub ((hXc.2.1 _ r).integrable_mul (hXc.2.1 1 0)) ((hXc.2.1 1 0).integrable_mul (hXc.2.1 1 0)), reflection_normalization_variance hX hXc,
            (fun x y r => isCircleAverage_covariance hX x hXc r y)]
          have he z : (∫ w, gffKernel z w ∂circleMeasure 1 0) =
              symmetryReflectionPotential (1 - z) + symmetryReflectionKappa := by
            simpa using reflection_source_circle_potential (1 - z)
          simp_rw [he]
          rw [integral_add (integrable_circleMeasure_of_circleIntegrable _ r (symmetryReflectionPotential_continuous.comp (continuous_const.sub continuous_id)).measurable (symmetryReflectionPotential_continuous.comp
                                (continuous_const.sub continuous_id)).continuousOn.circleIntegrable' : Integrable (fun z => symmetryReflectionPotential (1 - z))
              _) (integrable_const _), integral_const, probReal_univ, one_smul,
            (fun x r => symmetryReflection_circle_integral x r symmetryReflectionPotential_continuous.measurable)]
          ring_nf,
        symmetryTiltPotential_apply, Real.dist_eq, ← mul_sub, abs_mul]
      exact (mul_le_mul_of_nonneg_left (by
          grind [sub_sub_sub_cancel_right, abs_sub_comm, symmetryReflection_circle_potential_error]) (abs_nonneg t)).trans_lt hr) ((ENNReal.continuous_rpow_const.measurable.comp
                                                                                                                                     ((Measure.measurable_lintegral (symmetryCorrectedRho_density_measurable γ c a b)).comp measurable_snd)))
  have hleft ω : ENNReal.ofReal
      (Real.exp (t * L ω - gaussianVariance P (fun ω => t * L ω) / 2)) *
        H (Y ω) (N ω) = E * rho γ (M ω) a b c ^ (-s) := by
    change _ *
      symmetryCorrectedRho γ a b c (symmetryRepinnedChaos ..) ^ _ = _
    rw [hV, show ∀ (M : Ω → Measure ℂ) (L : Ω → ℝ) (ω : Ω), symmetryCorrectedRho γ a b c _ = ENNReal.ofReal _ * rho γ _ a b c by
        intro M L ω
        unfold symmetryCorrectedRho symmetryRepinnedChaos
        rw [lintegral_smul_measure, smul_eq_mul]
        congr 1
        have hW : Measurable  fun x => ENNReal.ofReal _  :=
          ENNReal.measurable_ofReal.comp (symmetryReflectionLimitWeight γ).continuous.measurable
        rw [lintegral_withDensity_eq_lintegral_mul _ hW
          (symmetryCorrectedRho_density_measurable ..)]
        have hF : Measurable  fun x : ℂ => _ *
            ENNReal.ofReal _  :=
          hW.mul (symmetryCorrectedRho_density_measurable γ c a b)
        simp
        have hφ : Measurable  fun x : ℂ => 1 - x  := measurable_const.sub measurable_id
        rw [lintegral_map hF hφ]
        unfold rho
        apply lintegral_congr_ae
        exact ae_of_all _ fun x => by
         dsimp only
         rw [symmetryReflectionLimitWeight_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
         congr 1
         rw [← mul_assoc, ← Real.exp_add, show (γ ^ 2 + 4) * symmetryReflectionPotential _ +
             γ ^ 2 * sExp .. * symmetryReflectionPotential _ =
             γ * (a + b + c) * symmetryReflectionPotential _ by rw [← add_mul, add_comm _, show γ ^ 2 * sExp .. + (γ ^ 2 + 4) = γ * (a + b + c) by
                                                                    have h1 : γ * (a + b + c) - 2 * γ * Q γ = γ ^ 2 * sExp γ a b c := by
                                                                        unfold sExp
                                                                        field_simp
                                                                    have h2 : γ ^ 2 + 4 = 2 * γ * Q γ := by
                                                                        unfold Q
                                                                        field_simp
                                                                        ring
                                                                    grind], ← rho_reflection_density ..]
         simp, symmetry_exp_mul_rpow,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
    grind
  have hright ω :
      H (fun f => Y ω f + gaussianCovariance P (fun ω => Y ω f) fun ω => t * L ω)
        ((N ω).withDensity fun x => ENNReal.ofReal (Real.exp (γ * symmetryTiltPotential t x))) =
      E * rho γ (N ω) b a c ^ (-s) := by
    grind [symmetryCorrectedRho_tilt, symmetry_exp_mul_rpow]
  have ht : (∫⁻ ω, E * rho γ (M ω) a b c ^ (-s) ∂P) =
      ∫⁻ ω, E * rho γ (N ω) b a c ^ (-s) ∂P := by
    grind
  have hcancel := congrArg (fun v  => E⁻¹ * v) ht
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_mul, one_mul] at hcancel
  exact hcancel.trans (equatorGFF_GMC_law_transport hY hX hN hM hγ hγ2 (fun _ μ => rho γ μ b .. ^ (-s)) ((show Measurable (fun μ  => rho γ μ b .. ^ (-s)) by
      exact ENNReal.continuous_rpow_const.measurable.comp (rho_measure_measurable ..)).comp measurable_snd))

theorem unitVolumeStructureConstant_swap12 (a b : ℝ) :
    unitVolumeStructureConstant P M γ a b c = unitVolumeStructureConstant P M γ b a c := by
  unfold unitVolumeStructureConstant
  rw [show sExp γ b .. = sExp γ a b c by unfold sExp; ring, rho_moment_swap12 γ c hX hγ hγ2 hM ..]

end DOZZ.Proofs
