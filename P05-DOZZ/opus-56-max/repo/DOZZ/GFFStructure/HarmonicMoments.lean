module

public import DOZZ.GFFStructure.MarkovCommonEvents
public import DOZZ.GFFStructure.CircleVersion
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
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import DOZZ.GFF.EnergyPositivity
public import DOZZ.GFFStructure.AnnularCircleEnergy
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import Mathlib.Analysis.Complex.JensenFormula
public import DOZZ.GFFStructure.HolderVersions
public import DOZZ.GFFStructure.OffCenterDecomposition
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import DOZZ.GFFStructure.AnnularWeakLimit
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import DOZZ.GFF.RadialEnergy
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import DOZZ.GFFStructure.CircleCovariance
public import DOZZ.GFFStructure.CirclePotential
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped Topology ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ} {u : ℝ} {v : ℝ} (l : ℝ)

/-- The two signed exponentials dominate the exponential of an absolute value. -/
theorem exp_mul_abs_le_exp_add (x : ℝ) :
    Real.exp (l*|x|) ≤ Real.exp (l*x)+Real.exp (-l*x) := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    apply le_add_of_nonneg_right <;> positivity
  · rw [abs_of_neg (lt_of_not_ge hx), show l* -x  = -l*x by ring]
    apply le_add_of_nonneg_left <;> positivity

/-- Centered scalar Gaussian exponential moments with their actual variance. -/
theorem gaussian_centered_mgf (hU : HasGaussianLaw U P) (hmean :  ∫ ω, U ω ∂P  = 0) :
     ∫ ω, Real.exp (l*U ω) ∂P  = Real.exp (variance U P*l^2/2) := by
  have hm := mgf_gaussianReal ⟨hU.aemeasurable,hU.map_eq_gaussianReal⟩ l
  rw [hmean,zero_mul,zero_add,Real.coe_toNNReal _ (by simp)] at hm
  assumption

/-- Both signed scalar Gaussian exponential moments are integrable. -/
theorem gaussian_integrable_exp_mul (hU : HasGaussianLaw U P) :
    Integrable (fun ω => Real.exp (l*U ω)) P := by
  let _ := hU.isProbabilityMeasure
  apply mgf_pos_iff.mp
  rw [mgf_gaussianReal ⟨hU.aemeasurable,hU.map_eq_gaussianReal⟩]
  positivity

/-- A deterministic variance upper bound gives a realization-independent absolute moment bound. -/
theorem gaussian_lintegral_exp_abs_le_of_variance_le (hU : HasGaussianLaw U P) (hmean :  ∫ ω, U ω ∂P  = 0) (hv : variance U P ≤ v) :
     ∫⁻ ω, ENNReal.ofReal (Real.exp (l*|U ω|)) ∂P  ≤ ENNReal.ofReal (2*Real.exp (v*l^2/2)) := by
  apply (show  ∫⁻ ω, ENNReal.ofReal _ ∂P  ≤ ENNReal.ofReal (2*Real.exp (variance ..*l^2/2)) by
      calc
        _ ≤ ENNReal.ofReal (∫ ω, Real.exp (l*U ω)+Real.exp (-l*U ω) ∂P) := (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (exp_mul_abs_le_exp_add ..)).trans_eq (ofReal_integral_eq_lintegral_ofReal ((gaussian_integrable_exp_mul l hU).add (gaussian_integrable_exp_mul _ hU)) (ae_of_all _ fun ω => add_nonneg (by positivity) (by positivity))).symm
        _ = _ := by
          rw [integral_add (gaussian_integrable_exp_mul l hU) (gaussian_integrable_exp_mul (-l) hU),
            gaussian_centered_mgf l hU hmean,gaussian_centered_mgf (-l) hU hmean,neg_sq]
          ring_nf).trans
  gcongr

/-- Two centered Gaussian marginal laws suffice to bound their correlated absolute exponential product. -/
theorem gaussian_product_lintegral_exp_abs_le {V : Ω → ℝ} (hU : HasGaussianLaw U P) (hV : HasGaussianLaw V P) (hmeanU :  ∫ ω, U ω ∂P  = 0) (hmeanV :  ∫ ω, V ω ∂P  = 0) (hu : variance U P ≤ u) (hv : variance V P ≤ v) :
     ∫⁻ ω, ENNReal.ofReal (Real.exp (l*|U ω|))*ENNReal.ofReal (Real.exp (l*|V ω|)) ∂P  ≤
      ENNReal.ofReal (2*(Real.exp (u*(2*l)^2/2)+Real.exp (v*(2*l)^2/2))) := LE.le.trans (by
                                                                              apply lintegral_mono
                                                                              intro ω
                                                                              dsimp only
                                                                              rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
                                                                              apply ENNReal.ofReal_le_ofReal
                                                                              simpa only [mul_assoc] using  by
                                                                                  have he t : Real.exp (2*t) =  Real.exp t ^2 := by
                                                                                    grind [two_mul, Real.exp_add]
                                                                                  rw [he,he]
                                                                                  nlinarith ) (((lintegral_add_left' (by fun_prop) _).trans_le (add_le_add (gaussian_lintegral_exp_abs_le_of_variance_le (2*l) hU hmeanU hu)
                                                                    (gaussian_lintegral_exp_abs_le_of_variance_le (2*l) hV hmeanV hv))).trans_eq (by
                                                                         rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
                                                                         ring_nf))

end DOZZ.Proofs
