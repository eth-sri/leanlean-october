module

public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Complex.ComplexPolydisc

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set
open scoped ENNReal NNReal

namespace DOZZ

/-- A lateral chaos is the stationary, locally finite Radon-measure law obtained after removing
the radial Wick factor. This output predicate is intentionally measure-valued: no angular density
is asserted. The radial witness is tied to the circle average: for each fixed `s`,
`A ω s = Xc ω 0 s` almost surely. The polar decomposition `equatorGFF_lateral_GMC_decomposition`
ties it to `IsGMCOf`. -/
def IsSourceLateralProjection {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (γ : ℝ) (M : Ω → Measure ℂ)
    (Z : Ω → Measure ℝ) : Prop :=
  IsEquatorGFF P X ∧ IsGMCOf P X γ M ∧
    ∃ A : Ω → TwoSidedPath,
      (∃ Xc : Ω → ℂ → ℝ → ℝ, IsCircleAverage P X Xc ∧
        ∀ s : ℝ, ∀ᵐ ω ∂P, A ω s = Xc ω 0 s) ∧
      AEMeasurable A P ∧ (∀ᵐ ω ∂P, A ω 0 = 0) ∧
        ProbabilityTheory.IsBrownianReal (fun t ω => A ω (t : ℝ)) P ∧
        ProbabilityTheory.IsBrownianReal (fun t ω => A ω (-(t : ℝ))) P ∧
        IndepFun (fun ω => fun t : ℝ≥0 => A ω (t : ℝ))
          (fun ω => fun t : ℝ≥0 => A ω (-(t : ℝ))) P ∧
        AEMeasurable
          (fun ω => lateralProjectedGMC γ (A ω) (M ω)) P ∧
        IndepFun (fun ω => A ω)
          (fun ω => lateralProjectedGMC γ (A ω) (M ω)) P ∧
        (∀ᵐ ω ∂P, Z ω = lateralProjectedGMC γ (A ω) (M ω))

end DOZZ
