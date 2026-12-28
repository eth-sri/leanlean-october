module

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
public import DOZZ.GFF.RadialEnergy
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DOZZ

/-- The mixed raw-log energy of the `n`th and `k`th annular probability densities. -/
def annularMixedEnergy (n k : ℕ) : ℝ :=
  ∫ q : ℂ × ℂ,
    annularProbabilityDensity n q.1 * annularProbabilityDensity k q.2 *
      (-Real.log ‖q.1 - q.2‖)
    ∂((volume : Measure ℂ).prod (volume : Measure ℂ))

theorem abs_annularMixedEnergy_le (n k : ℕ) :
    |annularMixedEnergy n k| ≤
      1 / (n + 2) + 2 / (k + 2) := by
  let ρ  := annularProbabilityDensity n
  let V  := annularLogPotential k
  let c  := 1 / (n + 2) + 2 / ((k : ℝ) + 2)
  have hPair := integral_logKernel_annular k (continuous_annularProbabilityDensity n) (hasCompactSupport_annularProbabilityDensity n)
  have hVInt : Integrable (fun z : ℂ => ρ z * V z) volume := by
    measurability
  have hD : annularMixedEnergy .. = -(∫ z , ρ z * V z ∂volume) := hPair.2
  have hPointwise z : |ρ z * V z| ≤ c * ρ z := by
    by_cases hzero : ρ z = 0
    · simp [hzero]
    · have hρnonneg : 0 ≤ ρ z := annularProbabilityDensity_nonneg ..
      have hlog := abs_logPlus_of_annularDensity_ne_zero n z (by assumption)
      have hpotential := abs_annularLogPotential_sub_logPlus k z
      have hV : |V z| ≤ c := by
        grind
      rw [abs_mul, abs_of_nonneg hρnonneg]
      nlinarith
  calc
    _ = |∫ z , ρ z * V z ∂volume| := by grind
    _ ≤ _ := (abs_integral_le_integral_abs.trans (by
apply integral_mono_ae hVInt.norm ((show Integrable ρ volume by exact integrable_annularProbabilityDensity n).const_mul c)
filter_upwards with z
exact hPointwise z)).trans_eq (Eq.trans (by rw [integral_const_mul, show ∫ z , ρ z ∂volume = 1 by exact integral_annularProbabilityDensity n]; ring) rfl)

end DOZZ
