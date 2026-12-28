module

public import DOZZ.Statements.GMC.GmcRootedMeasure
import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.Statements.Complex.ComplexPolydisc
import DOZZ.Roots.Assembly
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
import DOZZ.Upsilon.ZeroStructure

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric TopologicalSpace Complex
open scoped ENNReal NNReal Distributions
universe u

namespace DOZZ

/-- Joint Gaussianity and centering of every witness, see [KRV, (hatGformula)] and
[KRV, (circleav)]. -/
theorem circleAverage_isGaussianProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ} (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) :
    IsGaussianProcess (fun p : ℂ × ℝ => fun ω => Xc ω p.1 p.2) P ∧
      ∀ x r,  ∫ ω, Xc ω x r ∂P  = 0 := by apply DOZZ.Proofs.circleAverage_isGaussianProcess <;> assumption

/-- Uniqueness of `Υ_{γ/2}` (identity theorem on the strip). -/
theorem IsUpsilon.unique {γ : ℝ} {U V : ℂ → ℂ} (hγ : 0 < γ) (hU : IsUpsilon γ U) (hV : IsUpsilon γ V) :
    U = V := DOZZ.Proofs.IsUpsilon.unique hγ hU hV

end DOZZ
