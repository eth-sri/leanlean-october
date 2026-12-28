module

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
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import DOZZ.GFF.EnergyPositivity
public import DOZZ.GFFStructure.AnnularCircleEnergy
public import DOZZ.GFFStructure.CircleCovariance
public import DOZZ.GFFStructure.CirclePotential
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import Mathlib.Analysis.Complex.JensenFormula
public import DOZZ.GFFStructure.HolderVersions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import DOZZ.GFFStructure.AnnularWeakLimit
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Extend
public import DOZZ.GFF.AnnularEnergyConvergence
public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.GFFStructure.OffCenterDecomposition
public import DOZZ.GFF.RadialEnergy
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Metric TopologicalSpace
open scoped Topology ENNReal NNReal InnerProductSpace lp Distributions BoundedContinuousFunction

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {f : TestFn} {D : Fin n → Ω → Distr}

/-- Integration of a smooth compactly supported test against area measure. -/
def testAreaIntegralCLM : TestFn →L[ℝ] ℝ :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) volume (fun _ : ℂ => (1 : ℝ))

/-- The continuous mass functional is the literal area integral. -/
theorem testAreaIntegralCLM_apply : testAreaIntegralCLM f = ∫ z , f z := by
  rw [testAreaIntegralCLM,TestFunction.integralAgainstBilinCLM_eq_integral
    (continuous_const.continuousOn.locallyIntegrableOn MeasurableSet.univ)]
  simp

/-- View a distribution as its continuous linear test functional. -/
def distributionToTestCLM (D : Distr) : TestFn →L[ℝ] ℝ :=
  (UniformConvergenceCLM.ofFun (F := ℝ) (σ := RingHom.id ℝ) {S : Set TestFn | IsCompact S}).symm D

/-- Reinterpretation preserves every distribution evaluation. -/
theorem distributionToTestCLM_apply (D : Distr) : distributionToTestCLM D f = D f := rfl

end DOZZ.Proofs
