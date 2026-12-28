module

public import DOZZ.FourPoint.Fusion.MovingMass
public import DOZZ.FourPoint.Fusion.MovingRootExterior
public import DOZZ.FourPoint.Fusion.MovingRootSmallBall
import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.FourPoint.RetainedAnnuliGeometry
public import DOZZ.FourPoint.TaylorExterior
public import DOZZ.FourPoint.TwoRootedDomination
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.GMC.SharpMoments.SeibergMoment
public import DOZZ.GMC.SharpMoments.CutoffConvergence
import Mathlib.Tactic
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.RealUpperTail

public section

open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] (γ : ℝ) {P : Measure Ω} {X : Ω → Distr}
  (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ₂ : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M)
  (y z : ℂ) (μ : Measure ℂ)

include hX hγ hM in
theorem fusionMovingBadMass_aemeasurable (hγ2 : γ < 2) (α₁ α₂ α₃ δ : ℝ) :
    AEMeasurable (fun ω => fusionMovingBadMass γ α₁ α₂ α₃ y z δ (M ω)) P :=
  gmc_setLIntegral_aemeasurable hX hγ hγ2 hM (fusionMovingKernel_measurable _ _ _ _ _) Metric.isOpen_ball.measurableSet

/-- Exterior domination holds before taking expectations. -/
theorem fusionMovingGoodMass_le (α₁ α₂ α₃ : ℝ) {δ : ℝ} (hδ : 0 < δ) (hz : ‖z‖ ≤ δ) (hu : ‖y * z‖ ≤ δ / 2) (hu1 : ‖y * z‖ ≤ 1) :
    fusionMovingGoodMass γ α₁ α₂ α₃ y z δ μ ≤
      ENNReal.ofReal (2 ^ (3 * (γ ^ 2 / 2))) *
        fusionMovingGoodMass γ α₁ α₂ α₃ y 0 δ μ := by
  unfold fusionMovingGoodMass
  rw [← lintegral_const_mul _ (fusionMovingKernel_measurable (γ := γ) ..)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (by measurability)] with x hx
  have h := ENNReal.ofReal_le_ofReal
    (fusion_rootedKernel_exterior_bound γ α₁ α₂ α₃ z (norm_ne_zero_iff.mp (ne_of_gt (by linarith))) (hz.trans hx) (by linarith) hu1)
  grind [fusionMovingKernel, ENNReal.ofReal_mul, Real.rpow_nonneg]

/-- A finite positive moment implies almost-sure finiteness of an extended mass. -/
theorem fusion_mass_finite_of_moment {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) {p : ℝ} (hp : 0 < p) (hfin :  ∫⁻ ω, f ω ^ p ∂P  < ⊤) : ∀ᵐ ω ∂P, f ω ≠ ⊤ := by
  filter_upwards [ae_lt_top' (hf.pow_const p) hfin.ne] with ω hω
  intro he
  simp_all

/-- Measurability includes the prescribed values at all the finite roots. -/
theorem gammaHalfKernel_measurable (α₁ α₂ α₃ : ℝ) :
    Measurable (gammaHalfKernel γ α₁ α₂ α₃ z) := (((measurable_id.sub_const z).norm.pow_const _).mul ((measurable_const.max measurable_norm).pow_const _)).div
                                             (by fun_prop)

/-- The exact absolute numerator and its squared denominator satisfy weighted Jensen. -/
theorem gammaHalf_annular_jensen_bound (α₁ α₂ α₃ : ℝ) (B : Set ℂ) :
    (∫⁻ x in B, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖) ∂μ) ^ 2 ≤
      (∫⁻ x in B, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖ ^ 2) ∂μ) *
        ∫⁻ x in B, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂μ := by
  let k (x : ℂ) := ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)
  let f (x : ℂ) := ENNReal.ofReal  ‖x - z‖⁻¹ 
  have hprod x : k x * f x = ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖) := by
    grind [ENNReal.ofReal_mul, gammaHalfKernel_nonneg]
  have hprod₂ x : k x * f x ^ 2 =
      ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖ ^ 2) := by
    rw [← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (gammaHalfKernel_nonneg ..)]
    ring_nf
  have h : (∫⁻ x, k x * f x ∂ μ.restrict B ) ^ 2 ≤ (∫⁻ x, k x * f x ^ 2 ∂ μ.restrict B ) * ∫⁻ x, k x ∂ μ.restrict B  := by
      have hk : Measurable k :=  ENNReal.measurable_ofReal.comp (gammaHalfKernel_measurable ..) 
      have hf : Measurable f :=  ENNReal.measurable_ofReal.comp  (by fun_prop) 
      have h : (∫⁻ x, f x ∂ (μ.restrict B).withDensity k ) ^ 2 ≤ (∫⁻ x, f x ^ 2 ∂ (μ.restrict B).withDensity k ) * ((μ.restrict B).withDensity k) Set.univ := by
          have h := ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
            hf.aemeasurable (aemeasurable_const : AEMeasurable (fun _ : ℂ => (1 : ℝ≥0∞)) ((μ.restrict B).withDensity k))
          simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h
          have hh := pow_le_pow_left' h 2
          rw [mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
            ← ENNReal.rpow_two, ← ENNReal.rpow_mul] at hh
          simp_all
      rw [lintegral_withDensity_eq_lintegral_mul _ hk hf,
        lintegral_withDensity_eq_lintegral_mul _ hk (hf.pow_const 2),
        withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h
      assumption
  grind

include hX hγ hM hγ₂

/-- Small positive GMC moments imply finiteness for every subcritical root configuration. -/
theorem reflected_coulombMass_ae_finite {N : ℕ} (z : Fin N → ℂ) (hz : Function.Injective z) (α : Fin N → ℝ) {αinf : ℝ} (hα : ∀ k, α k < Q γ) (hαinf : αinf < Q γ) :
    ∀ᵐ ω ∂P, coulombMass γ (M ω) α z αinf < ⊤ := by
  have hk k : 0 < 2 / γ * (_ - _) := mul_pos (div_pos (by norm_num) hγ) (sub_pos.mpr (hα k))
  have e1 : ∀ᶠ t in nhdsWithin _ (Ioi 0), t ∈ Ioo 0 (4 / γ ^ 2) := Ioo_mem_nhdsGT (by positivity)
  have e2 : ∀ᶠ t in nhdsWithin _ (Ioi 0), t ∈ Ioo 0 (2 / γ * (_ - αinf)) :=
    Ioo_mem_nhdsGT (mul_pos (div_pos (by norm_num) hγ) (sub_pos.mpr hαinf))
  obtain ⟨t, ht⟩ := (e1.and (e2.and (eventually_all.mpr fun k => Ioo_mem_nhdsGT (hk k)))).exists
  filter_upwards [ae_lt_top' ((gmc_coulombMass_aemeasurable hX hγ hγ₂ hM z α αinf).pow_const t) (coulombMass_moment_lt_top_of_pos hX hγ hγ₂ hM z hz α αinf ht.1.1 ht.1.2 (fun k => (ht.2.2 k).2) ht.2.1.2).ne] with ω hω
  by_contra hn
  simp_all

/-- The literal rho mass is almost surely finite whenever its three charges are below `Q`. -/
theorem reflected_rho_ae_finite {α₁ α₂ α₃ : ℝ} (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) :
    ∀ᵐ ω ∂P, rho γ (M ω) α₁ α₂ α₃ < ⊤ := by
  filter_upwards [reflected_coulombMass_ae_finite γ hX hγ hγ₂ hM ![0, 1] (by simp) ![α₁, α₂] (by simp_all) hα₃,
    gmc_rho_eq_coulombMass_ae γ hX hγ hγ₂ hM α₁ α₂ α₃] with ω hf he
  grind

end DOZZ.Proofs
