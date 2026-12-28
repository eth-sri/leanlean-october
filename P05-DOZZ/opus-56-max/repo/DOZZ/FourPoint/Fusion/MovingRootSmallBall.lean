module

public import DOZZ.FourPoint.Fusion.RootedKernelBound
public import DOZZ.FourPoint.Reflected.MaximumParetoLaw
import DOZZ.GMC.SharpMoments.SeibergPieces
import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency
import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
import DOZZ.GMC.Construction.RootedMeasureKernel
import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
import DOZZ.FourPoint.TaylorTimeIntegration
import DOZZ.GMC.SharpMoments.SeibergWeight
import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.GammaHalfMoment

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The small-ball error of the moving rooted kernel has a uniformly vanishing positive moment. -/
theorem fusion_rootedKernel_smallBall_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {α₁ : ℝ} (α₂ α₃ : ℝ) {p : ℝ} (hα : γ / 2 ≤ α₁) (hp : 0 < p) (hp1 : p ≤ 1) (hpRange : p < min (4 / γ ^ 2) (2 / γ * (Q γ - (α₁ + γ / 2)))) (y : ℂ) (hy : y ≠ 0) :
    let ξ := γ * (Q γ - (α₁ + γ / 2)) * p - γ ^ 2 * p ^ 2 / 2
    0 < ξ ∧ ∃ C , C < ⊤ ∧ ∀ δ, 0 < δ → δ ≤ 1 / 16 →
      ∀ z , ‖y * z‖ ≤ δ →
       ∫⁻ ω, (∫⁻ x in Metric.ball 0 δ,
        ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x *
          Real.exp (γ ^ 2 * gffKernel (y * z) x)) ∂M ω) ^ p ∂P  ≤
        C * ENNReal.ofReal (δ ^ ξ) := by
  obtain ⟨hξ, D, hD, hbound⟩ := fusion_weightedMoment_small_uniform hγ hX hγ2 hM hp hpRange
  let ξ := γ * (Q γ - (α₁ + γ / 2)) * p - γ ^ 2 * p ^ 2 / 2
  let A  := ENNReal.ofReal
    ((2 : ℝ) ^ |γ * α₂| * (1 + 2 / ‖y‖) ^ (γ ^ 2 / 2))
  refine ⟨hξ, A ^ p * (D + D * ENNReal.ofReal ((2 : ℝ) ^ ξ)), ENNReal.mul_lt_top
                                                          (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top).lt_top
                                                          (ENNReal.add_lt_top.mpr ⟨hD, ENNReal.mul_lt_top hD ENNReal.ofReal_lt_top⟩), ?_⟩
  · intro δ hδ hδ16 z hz
    have hw0 := gmc_weighted_mass_aemeasurable hX hγ hγ2 hM (α₁ + γ / 2) 0 δ
    have hwu := gmc_weighted_mass_aemeasurable hX hγ hγ2 hM (α₁ + γ / 2) (y * z) (2 * δ)
    have hae : ∀ᵐ ω ∂P, (∫⁻ x in Metric.ball (0 : ℂ) δ,
        ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x *
          Real.exp (γ ^ 2 * gffKernel (y * z) x)) ∂M ω) ^ p ≤
        A ^ p * (weightedGmcBallMass γ (M ω) (α₁ + γ / 2) 0 δ ^ p +
          weightedGmcBallMass γ (M ω) (α₁ + γ / 2) (y * z) (2 * δ) ^ p) := by
      filter_upwards [gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
        gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM (y * z)] with ω h0 hu
      have h := ENNReal.rpow_le_rpow
        (show  ∫⁻ x in Metric.ball (0 : ℂ) δ, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x * Real.exp (γ ^ 2 * gffKernel (y * z) x)) ∂( M ω  : Measure ℂ)  ≤ ENNReal.ofReal ((2 : ℝ) ^ |γ * α₂| * (1 + 2 / ‖y‖) ^ (γ ^ 2 / 2)) * (weightedGmcBallMass γ ( M ω  : Measure ℂ) (α₁ + γ / 2) 0 δ + weightedGmcBallMass γ ( M ω  : Measure ℂ) (α₁ + γ / 2) (y * z) ..) by
          let C  := (2 : ℝ) ^ |γ * α₂| * (1 + 2 / ‖y‖) ^ (γ ^ 2 / 2)
          let w (x : ℂ) := ENNReal.rpow (ENNReal.ofReal ‖x‖) (-γ * (α₁ + γ / 2))
          let v (x : ℂ) := ENNReal.rpow (ENNReal.ofReal ‖x - y * z‖) (-γ * (α₁ + γ / 2))
          have hw : Measurable w := by
            measurability
          have ha0 : ∀ᵐ x ∂( M ω  : Measure ℂ).restrict (Metric.ball (0 : ℂ) δ), x ≠ 0 := by
            apply ae_restrict_of_ae
            rw [ae_iff]
            simpa using h0
          have hau : ∀ᵐ x ∂( M ω  : Measure ℂ).restrict (Metric.ball (0 : ℂ) δ), x ≠ y * z := by
            apply ae_restrict_of_ae
            rw [ae_iff]
            simpa using hu
          have hsub : Metric.ball (0 : ℂ) δ ⊆ Metric.ball (y * z) (2 * δ) := by
            intro x hx
            have hxδ : ‖x‖ < δ := by simp_all
            grind [norm_sub_le, Metric.mem_ball, dist_eq_norm]
          calc
            _ ≤ ENNReal.ofReal C * ( ∫⁻ x in Metric.ball (0 : ℂ) δ, w x ∂( M ω  : Measure ℂ)  +
                ∫⁻ x in Metric.ball (0 : ℂ) δ, v x ∂( M ω  : Measure ℂ)) := (show  ∫⁻ x in Metric.ball (0 : ℂ) δ,
              ENNReal.ofReal (gammaHalfKernel .. *
                Real.exp (γ ^ 2 * gffKernel ..)) ∂( M ω  : Measure ℂ)  ≤
              ∫⁻ x in Metric.ball (0 : ℂ) δ, ENNReal.ofReal C * (w x + v x) ∂( M ω  : Measure ℂ) by
              apply lintegral_mono_ae
              filter_upwards [ha0, hau, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx0 hxu hx
              have hxδ : ‖x‖ < δ := by simp_all
              have h := ENNReal.ofReal_le_ofReal
                (fusion_rootedKernel_local_bound α₂ α₃ hγ hα hy hx0 hxu (by linarith) (by linarith))
              have he : ENNReal.ofReal (C * (‖x‖ ^ (-γ * (α₁ + γ / 2)) +
                  ‖x - y * z‖ ^ (-γ * (α₁ + γ / 2)))) = ENNReal.ofReal C * (w x + v x) := by
                rw [ENNReal.ofReal_mul (by positivity),
                  ENNReal.ofReal_add (by positivity) (by positivity)]
                dsimp [w, v]
                rw [ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hx0),
                  ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxu))]
              grind).trans_eq (by
                  have hsum : Measurable  fun x => _ + v x  := hw.add (by measurability)
                  simp_all)
            _ ≤ _ := by
              apply mul_le_mul' le_rfl
              simp only [weightedGmcBallMass, sub_zero]
              gcongr) hp.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le] at h
      exact h.trans (mul_le_mul' le_rfl (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1))
    have hb0 := hbound 0 (by simp) δ hδ (by linarith)
    have hbu := hbound _ (by linarith) (2 * δ) (by positivity) (by linarith)
    have hr : ENNReal.ofReal ((2 * δ) ^ ξ) =
        ENNReal.ofReal ((2 : ℝ) ^ ξ) * ENNReal.ofReal (δ ^ ξ) := by
      grind [Real.mul_rpow, ENNReal.ofReal_mul, Real.rpow_nonneg]
    exact ((lintegral_mono_ae hae).trans_eq (by
have hm : AEMeasurable (fun ω =>
_ +
weightedGmcBallMass .. ^ p) P :=
(hw0.pow_const p).add (hwu.pow_const p)
rw [lintegral_const_mul'' _ hm,
lintegral_add_left' (hw0.pow_const p)]
rfl)).trans ((mul_le_mul' le_rfl (add_le_add hb0 hbu)).trans_eq (by rw [hr]; ring))

end DOZZ.Proofs
