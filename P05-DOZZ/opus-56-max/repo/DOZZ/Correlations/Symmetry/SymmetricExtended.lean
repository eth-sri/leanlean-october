module

public import DOZZ.Correlations.Tails.WilliamsAuxiliaryLaw
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.GFFStructure.OffCenterDecomposition
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Correlations.Tails.ActualPinTestLimit
public import DOZZ.Correlations.Tails.ParameterMassMeasurability
public import DOZZ.Correlations.Tails.TranslatedField
public import DOZZ.Correlations.Tails.UnpinnedMeasureIdentification
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.Brownian.Lateral.GlobalIndependence
public import DOZZ.Correlations.Symmetry.ReflectionMomentSwap
public import DOZZ.Correlations.Symmetry.InversionSwap
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory ProbabilityTheory

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)

include hX

theorem offCenter_pin_law {Xc : Ω → ℂ → ℝ → ℝ} (hc : IsCircleAverage P X Xc) {z : ℂ} (hz : 2 ≤ ‖z‖) :
    HasLaw (fun ω => Xc ω z 0) (gaussianReal 0 (2*Real.log ‖z‖).toNNReal) P := by
  obtain ⟨hG,hm⟩ := circleAverage_isGaussianProcess P X Xc hX hc
  have hg := hG.hasGaussianLaw_eval (z,(0 : ℝ))
  refine ⟨hg.aemeasurable,?_⟩
  rw [hg.map_eq_gaussianReal, hm, ← covariance_self hg.aemeasurable,
    offCenter_origin_variance X Xc hX hc z hz]

/-- Extended-domain permutation symmetry, with affine re-pinning and correlated Gaussian tilt
for the first--second swap, and the inversion law `DOZZ.equatorGFF_GMC_inversion_law` for the
first--third swap. -/
theorem unitVolumeStructureConstant_symmetric_extended {M : Ω → Measure ℂ} {γ α₁ : ℝ} (α₂ α₃ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hM : IsGMCOf P X γ M) (hα : ExtendedSeiberg3 γ α₁ α₂ α₃) :
    unitVolumeStructureConstant P M γ α₁ α₂ α₃ = unitVolumeStructureConstant P M γ α₂ α₁ α₃ ∧
      unitVolumeStructureConstant P M γ α₁ α₂ α₃ = unitVolumeStructureConstant P M γ α₁ α₃ α₂ ∧
      unitVolumeStructureConstant P M γ α₁ α₂ α₃ = unitVolumeStructureConstant P M γ α₃ α₂ α₁ := by
  have h13 := unitVolumeStructureConstant_swap13 hX α₁ α₂ α₃ hγ hγ2 hM
  exact ⟨unitVolumeStructureConstant_swap12 γ α₃ hX hγ hγ2 hM α₁ α₂, h13.trans ((unitVolumeStructureConstant_swap12 γ α₁ hX hγ hγ2 hM α₃ α₂).trans
                                                                  (unitVolumeStructureConstant_swap13 hX α₂ α₃ α₁ hγ hγ2 hM)), h13⟩

end DOZZ.Proofs
