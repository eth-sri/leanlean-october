module

public import DOZZ.GFF.Field
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Upsilon.ZeroStructure
public import DOZZ.GFF.AnnularEnergyConvergence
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
public import DOZZ.GFF.EnergyPositivity
public import DOZZ.GFF.Potential
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import DOZZ.GFF.RadialEnergy
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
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
import DOZZ.GMC.Moments.ExactScaleBallMass
public import DOZZ.GMC.Assembly.AdmissibleGMC
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set
open scoped Distributions ENNReal NNReal

namespace DOZZ.Proofs

variable {γ : ℝ} (hγ : 0 < γ)

include hγ

/-- Upsilon and a probability space carrying an equator GFF with its circle GMC exist for every
`0 < γ < 2`: proof of `DOZZ.dozz_existence`. -/
theorem dozz_existence (hγ2 : γ < 2) :
    (∃ U : ℂ → ℂ, IsUpsilon γ U) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ),
        IsEquatorGFF P X ∧ IsGMCOf P X γ M := by
  refine ⟨exists_IsUpsilon hγ hγ2, ?_⟩
  obtain ⟨Ω, _, P, X, hX⟩ := exists_equatorGFF
  obtain ⟨_, M, _, hM⟩ := equatorGFF_circle_average_GMC_exists _ X hX γ hγ hγ2
  exact ⟨Ω, _, P, X, M, hX, hM⟩

/-- The extended moment bounds imply the three strict triangle inequalities. -/
theorem roots_extended_triangle {a b c : ℝ} (h : ExtendedSeiberg3 γ a b c) : a < b + c ∧ b < a + c ∧ c < a + b := by
  have h1 := lt_of_lt_of_le h.2.2.2 ((min_le_right ..).trans (min_le_left ..))
  have h2 := lt_of_lt_of_le h.2.2.2 ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have h3 := lt_of_lt_of_le h.2.2.2 ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
  rw [show -sExp .. = (2 * Q γ - (a + b + c)) / γ by unfold sExp; ring] at h1 h2 h3
  have e x : 2 / γ * (Q γ - x) =  2 * (Q γ - x)  / γ := by ring
  rw [e] at h1 h2 h3
  have h1' := (div_lt_div_iff_of_pos_right hγ).mp h1
  have h2' := (div_lt_div_iff_of_pos_right hγ).mp h2
  have h3' := (div_lt_div_iff_of_pos_right hγ).mp h3
  grind

end DOZZ.Proofs
