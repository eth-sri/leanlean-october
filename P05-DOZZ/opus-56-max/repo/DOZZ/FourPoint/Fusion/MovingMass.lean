module

public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
import DOZZ.GMC.Construction.RootedMeasureKernel
import DOZZ.GMC.SharpMoments.SeibergMoment
import DOZZ.FourPoint.TaylorKernelMass
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The real density in the scaled one-rooted fusion integrals. -/
def fusionMovingKernel (γ α₁ α₂ α₃ : ℝ) (y z x : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x * Real.exp (γ ^ 2 * gffKernel (y * z) x))

/-- The moving rooted mass, including both colliding insertion points. -/
def fusionMovingMass (γ α₁ α₂ α₃ : ℝ) (y z : ℂ) (μ : Measure ℂ) : ℝ≥0∞ :=
  ∫⁻ x, fusionMovingKernel γ α₁ α₂ α₃ y z x ∂μ

/-- The part of the moving mass in the disk about zero. -/
def fusionMovingBadMass (γ α₁ α₂ α₃ : ℝ) (y z : ℂ) (δ : ℝ)
    (μ : Measure ℂ) : ℝ≥0∞ :=
  ∫⁻ x in Metric.ball (0 : ℂ) δ, fusionMovingKernel γ α₁ α₂ α₃ y z x ∂μ

/-- The part of the moving mass outside the disk about zero. -/
def fusionMovingGoodMass (γ α₁ α₂ α₃ : ℝ) (y z : ℂ) (δ : ℝ)
    (μ : Measure ℂ) : ℝ≥0∞ :=
  ∫⁻ x in {x : ℂ | δ ≤ ‖x‖}, fusionMovingKernel γ α₁ α₂ α₃ y z x ∂μ

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {γ : ℝ} {X : Ω → Distr}
  (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M)

theorem fusionMovingKernel_measurable (α₁ α₂ α₃ : ℝ) (y z : ℂ) :
    Measurable (fusionMovingKernel γ α₁ α₂ α₃ y z) := by
  apply ENNReal.measurable_ofReal.comp
  exact Measurable.mul ((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp 
       (measurable_const.prodMk measurable_id)) (measurable_const.mul (measurable_pointRootPotential.comp
      (measurable_const.prodMk measurable_id))).exp

theorem fusionMovingMass_split {α₁ α₂ α₃ : ℝ} {y z : ℂ} {δ : ℝ} {μ : Measure ℂ} :
    fusionMovingMass γ α₁ α₂ α₃ y z μ =
      fusionMovingBadMass γ α₁ α₂ α₃ y z δ μ + fusionMovingGoodMass γ α₁ α₂ α₃ y z δ μ := (lintegral_add_compl _ Metric.isOpen_ball.measurableSet).symm.trans
                                                                                      (by rw [show (Metric.ball (0 : ℂ) δ)ᶜ = {x  | δ ≤ ‖x‖} by
                                                                                              ext x
                                                                                              simp]; rfl)

include hX hγ hγ2 hM

theorem fusionMovingMass_eq_rooted_ae (α₁ α₂ α₃ : ℝ) (y z : ℂ) :
    ∀ᵐ ω ∂P, fusionMovingMass γ α₁ α₂ α₃ y z (M ω) =
      coulombMass γ (gmcRootedMeasure γ (y * z) (M ω)) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ := by
  filter_upwards [gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω hz h0 h1
  have hrz : gmcRootedMeasure γ (y * z) ((M ω) : Measure ℂ) _ = 0 := withDensity_absolutelyContinuous _ _ hz
  have hr0 : gmcRootedMeasure γ (y * z) ((M ω) : Measure ℂ) _ = 0 := withDensity_absolutelyContinuous _ _ h0
  have hr1 : gmcRootedMeasure γ (y * z) ((M ω) : Measure ℂ) _ = 0 := withDensity_absolutelyContinuous _ _ h1
  rw [Eq.symm (DOZZ.Proofs.gammaHalfMass_eq_coulombMass γ α₁ α₂ α₃ z hrz hr0 hr1), gmcRootedMeasure]
  have hd : Measurable  fun x : ℂ => ENNReal.ofReal (Real.exp (γ ^ 2 * gffKernel (y * z) x))  :=
    ENNReal.measurable_ofReal.comp  (measurable_const.mul (measurable_pointRootPotential.comp
      (measurable_const.prodMk measurable_id))).exp 
  have hk : Measurable  fun x : ℂ => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)  :=
    ENNReal.measurable_ofReal.comp ((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp
      (f := fun x : ℂ => (z, x)) (measurable_const.prodMk measurable_id))
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hk]
  apply lintegral_congr
  intro x
  dsimp [fusionMovingKernel]
  rw [mul_comm, ENNReal.ofReal_mul (Real.exp_nonneg _)]

theorem fusionMovingMass_aemeasurable (α₁ α₂ α₃ : ℝ) (y z : ℂ) :
    AEMeasurable (fun ω => fusionMovingMass γ α₁ α₂ α₃ y z (M ω)) P :=
  gmc_lintegral_aemeasurable hX hγ hγ2 hM (fusionMovingKernel_measurable _ _ _ _ _)

end DOZZ.Proofs
