module

public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.GMC.Moments.ExactScaleBallMoment
public import DOZZ.GMC.Construction.GMCMeasurableVersion
public import DOZZ.GMC.FieldChaosMultiNegativePower
public import DOZZ.GMC.Construction.RootedPairLawBridge
public import DOZZ.GMC.Construction.GMCVertexTiltInputs
public import DOZZ.GMC.Construction.RootedContinuousCutoff
public import DOZZ.GMC.SharpMoments.PaleyZygmund
import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GMC.FiniteGaussianTilt
public import DOZZ.GMC.FieldChaosConstantTrick
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.GMC.Moments.InversionMixedCovariance
import DOZZ.GFFStructure.AnnularWeakLimit
public import DOZZ.GFFStructure.CircleCovariance
public import DOZZ.GMC.FieldGaussianCommonScalar
public import DOZZ.GMC.Construction.GMCIntensityAdapter
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import DOZZ.GMC.Moments.WeightedDyadic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Distributions NNReal

namespace DOZZ.Proofs

/-- The exact-scale moment exponent `ξγ(p)`. -/
def gmcScaleExponent (γ p : ℝ) : ℝ :=
  γ * Q γ * p - γ ^ 2 * p ^ 2 / 2

/-- The `Lᵖ` size of a finite sum of nonnegative extended-valued functions is bounded by the
sum of the individual `Lᵖ` sizes, for every `p ≥ 1`. -/
theorem ennreal_lintegral_rpow_finset_sum_root_le {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Finset ι) (f : ι → Ω → ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    (∫⁻ ω, (∑ i ∈ s, f i ω) ^ p ∂μ) ^ (1 / p) ≤
      ∑ i ∈ s, (∫⁻ ω, f i ω ^ p ∂μ) ^ (1 / p) := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty =>
      intro hf
      have hp0  := lt_of_lt_of_le zero_lt_one hp
      simp_all [lintegral_const, ENNReal.zero_rpow_of_pos]
  | @insert i s his ih =>
      intro hf
      simp_rw [Finset.sum_insert his]
      exact (ENNReal.lintegral_Lp_add_le
  (hf i (by simp)) (Finset.aemeasurable_fun_sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)) hp).trans (add_le_add le_rfl
                    (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- The point-root covariance against a smooth test is a continuous function of the root. -/
theorem gffRootCovariance_continuous (f : TestFn) :
    Continuous  fun u  => gffRootCovariance u f  := by
  exact continuous_testKernelPotential f

end DOZZ.Proofs
