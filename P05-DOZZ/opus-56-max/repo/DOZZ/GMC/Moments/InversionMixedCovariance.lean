module

public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GFFStructure.AnnularCircleEnergy
public import DOZZ.GFFStructure.CircleCovariance
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.GMC.Moments.InversionCircleJointLaw
public import DOZZ.GMC.Construction.RootedContinuousCutoff
public import DOZZ.GMC.FieldGaussianCommonScalar
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.Moments.InversionKernelLaw
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.GMC.GmcRootedMeasure

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Distributions ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  (f : TestFn) {Xc : Ω → ℂ → ℝ → ℝ} (hf : tsupport (f : ℂ → ℝ) ⊆ inversionChart)
  (hXc : IsCircleAverage P X Xc) (x : ℂ) (r : ℝ)

include hX hXc

/-- Every circle-average variable is the Gaussian `L²` limit of test evaluations. -/
theorem isCircleAverage_isGaussianL2Limit :
    IsGaussianL2Limit P X  fun ω => Xc ω x r  := by
  obtain ⟨f, _, _, hf⟩ := exists_testFn_circleEnergyGap_tendsto_zero x r
  have hcomm n :
      eLpNorm (fun ω => _ - Xc ω x r) 2 P =
        eLpNorm (fun ω => _ - X ω (f n)) 2 P :=
    eLpNorm_sub_comm ..
  exact ⟨hXc.2.1 x r, ⟨f, by simpa only [hcomm] using hXc.2.2 x r f hf⟩⟩

/-- Cross covariance between a test evaluation and a circle average. -/
theorem isCircleAverage_cross_covariance :
    gaussianCovariance P (fun ω => X ω f) (fun ω => Xc ω x r) = circleCross x r f := by
  obtain ⟨_, hMean⟩ := circleAverage_isGaussianProcess P X Xc hX hXc
  have hCovariance :
      gaussianCovariance P (fun ω => X ω f) (fun ω => Xc ω x r) =
        covariance (fun ω => X ω f) (fun ω => Xc ω x r) P := by
    simp [gaussianCovariance, ProbabilityTheory.covariance, equatorGFF_test_integral X hX f, hMean ..]
  grind [covariance_comm, circleAverage_test_covariance]

omit hX hXc

/-- The Jacobian-pulled test integrates an arbitrary potential against its inverted argument. -/
theorem integral_inversionTest_mul (p : ℂ → ℝ) :
     ∫ x, inversionTest f hf x * p x  = ∫ x, f x * p x⁻¹ := by
  rw [integral_volume_eq_integral_gmcReferenceMeasure,
    integral_volume_eq_integral_gmcReferenceMeasure]
  calc
    _ = ∫ x, f x⁻¹ * (normPlus x⁻¹ ^ (-4 : ℝ))⁻¹ * p x ∂gmcReferenceMeasure := by
      apply integral_congr_ae
      filter_upwards [gmcReferenceMeasure_ae_ne 0] with x hx
      change _ * (inversionTestFunction .. * _) = _
      grind [inversionTestFunction_reference_weight]
    _ = _ := by
      have h := complexInvMeasurableEquiv_measurePreserving.integral_comp'
        fun x => (normPlus x ^ (-4 : ℝ))⁻¹ * (f x * p x⁻¹)
      simp_all [complexInvMeasurableEquiv, mul_comm, mul_left_comm]

/-- The deterministic mixed circle/test energy is the inverse point/source-circle potential. -/
theorem circleCross_inversionTest (y : ℂ) (s : ℝ) :
    circleCross y s (inversionTest f hf) =
      ∫ x, f x * CirclePotential.innerPot y s x⁻¹ := by
  change  ∫ x, _ * ∫ w, gffKernel x w ∂_  = _
  simp [integral_inversionTest_mul, CirclePotential.integral_gffKernel_circleMeasure]

end DOZZ.Proofs
