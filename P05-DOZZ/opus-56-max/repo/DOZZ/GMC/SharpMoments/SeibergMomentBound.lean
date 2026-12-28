module

public import DOZZ.GMC.SharpMoments.SeibergMoment
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import DOZZ.GMC.Moments.ExactScaleBallMass
public import DOZZ.GMC.SharpMoments.ArbitraryCenter
public import DOZZ.GMC.SharpMoments.ExteriorScale
public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Complex.RealUpperTail

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {N : ℕ} {Rr : ℝ}
  (hRr1 : 1 ≤ Rr)

include hX hγ hγ2 hM hRr1

/-- Positive moments of the Coulomb mass are bounded by explicit multiples of the moments of its
pieces. -/
theorem coulombMass_moment_le_pieces {z : Fin N → ℂ} (α : Fin N → ℝ) (αinf : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsep : ∀ j k, j ≠ k → 2 * δ ≤ ‖z j - z k‖) (hzRr : ∀ j, 2 * ‖z j‖ ≤ Rr) {t : ℝ} (ht : 0 < t) :
    ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α z αinf) t ∂P ≤
      2 ^ t * (2 ^ t * (N ^ t *
          ∑ k, ENNReal.ofReal (((2 + 2 * ∑ j, ‖z j‖) / δ) ^
            (∑ j, |γ * α j| + |γ * αinf|)) ^ t * weightedGmcBallMoment P M γ (α k) (z k) δ t +
        ENNReal.ofReal (((1 + Rr + ∑ j, ‖z j‖) / δ) ^ (∑ j, |γ * α j| + |γ * αinf|)) ^ t *
          gmcMassMoment P M (Metric.closedBall 0 Rr) t) +
        ENNReal.ofReal (2 ^  ∑ j, |γ * α j| ) ^ t *
          weightedGmcBallMoment P M γ αinf 0 (1 / Rr) t) := by
  set cR : ℝ≥0∞ := ENNReal.ofReal _ with hcR
  set cB : ℝ≥0∞ := ENNReal.ofReal _ with hcB
  set cE : ℝ≥0∞ := ENNReal.ofReal _ with hcE
  set W : Fin N → Ω → ℝ≥0∞ := fun k ω => weightedGmcBallMass γ (M ω) (α k) (z k) δ with hW
  set MB : Ω → ℝ≥0∞ := fun ω => M ω (Metric.closedBall 0 Rr) with hMB
  set V : Ω → ℝ≥0∞ := fun ω => ∫⁻ x in {x  | Rr < ‖x‖},
    ENNReal.rpow (ENNReal.ofReal ‖x‖) (γ * αinf) ∂M ω with hV
  have hWm k : AEMeasurable (W k) P := gmc_weighted_mass_aemeasurable hX hγ hγ2 hM ..
  have hMBm : AEMeasurable MB P :=
    gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _
      Metric.isClosed_closedBall.measurableSet
  have hVm : AEMeasurable V P :=
    gmc_setLIntegral_aemeasurable hX hγ hγ2 hM ((ENNReal.continuous_rpow_const (y := γ * αinf)).measurable.comp
                                                            (ENNReal.measurable_ofReal.comp measurable_norm)) (measurableSet_lt measurable_const measurable_norm)
  have hpt : ∀ᵐ ω ∂P, ENNReal.rpow (coulombMass γ (M ω) α z αinf) t ≤
      2 ^ t * (2 ^ t * ((N : ℝ≥0∞) ^ t * ∑ k, cR ^ t * W k ω ^ t + cB ^ t * MB ω ^ t) +
        cE ^ t * V ω ^ t) := by
    filter_upwards [ ae_all_iff.mpr fun k => gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM (z k) ] with ω hω
    calc _ ≤ 2 ^ t * (2 ^ t * ((∑ k, cR * W k ω) ^ t + (cB * MB ω) ^ t) + (cE * V ω) ^ t) := (ENNReal.rpow_le_rpow (coulombMass_le_pieces (M ω) α γ z αinf hRr1 hzRr hδ hδ1 hsep hω) ht.le).trans ((ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ ht.le).trans (by
gcongr
exact ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ ht.le))
      _ ≤ 2 ^ t * (2 ^ t * ((N : ℝ≥0∞) ^ t * ∑ k, (cR * W k ω) ^ t + (cB * MB ω) ^ t) +
            (cE * V ω) ^ t) := by
          gcongr
          rw [← show ((Finset.univ : Finset (Fin N)).card : ℝ≥0∞) = N by simp]
          exact ennreal_finset_sum_rpow_le_card_rpow_sum_of_pos ht
      _ = _ := by
          simp [ENNReal.mul_rpow_of_nonneg _ _ ht.le]
  -- integrate the bound
  have hS : AEMeasurable (fun ω => ∑ k, cR ^ t * _) P :=
    Finset.aemeasurable_fun_sum _ fun k _ => aemeasurable_const.mul ((hWm k).pow_const t)
  have hA : AEMeasurable (fun ω => (N : _) ^ t * ∑ k, _ * W .. ^ t) P :=
    aemeasurable_const.mul hS
  have hAB : AEMeasurable (fun ω => _ +
      cB ^ t * _) P := hA.add (aemeasurable_const.mul (hMBm.pow_const t))
  have hLAB : AEMeasurable (fun ω => 2 ^ t * (_ +
      _ * MB ω ^ t)) P := aemeasurable_const.mul hAB
  have hall : AEMeasurable (fun ω => _ + cE ^ t * _) P :=
    hLAB.add (aemeasurable_const.mul (hVm.pow_const t))
  have hWk : ∀ k ∈ Finset.univ,
      AEMeasurable (fun ω => cR ^ t * _) P := fun k _ =>
    aemeasurable_const.mul ((hWm k).pow_const t)
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul'' _ hall, lintegral_add_left' hLAB, lintegral_const_mul'' _ hAB,
    lintegral_add_left' hA, lintegral_const_mul'' _ hS, lintegral_finsetSum' _ hWk,
    lintegral_const_mul'' _ (hMBm.pow_const t), lintegral_const_mul'' _ (hVm.pow_const t)]
  gcongr with k hk
  · rw [lintegral_const_mul'' _ (by fun_prop)]
    rfl
  · rfl
  grind [gmc_exterior_moment_le_weighted]

/-- Nonpositive moments of the Coulomb mass, uniformly over exterior radii, charges and orders in
compact ranges. -/
theorem coulombMass_moment_uniform_nonpos (A : ℝ) {tmin : ℝ} (htmin : tmin ≤ 0) :
    ∃ K , K < ⊤ ∧ ∀ (z : Fin N → ℂ) α αinf t,
      (∀ j, 2 * ‖z j‖ ≤ Rr) → (∀ j, |α j| ≤ A) → |αinf| ≤ A → tmin ≤ t → t ≤ 0 →
      ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α z αinf) t ∂P ≤ K := by
  let _  := hX.1
  set cmin : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-(N * (γ * A)))) *
    ENNReal.ofReal ((Rr + 2) ^ (-(γ * A))) with hcmin
  set B : Set ℂ := Metric.ball ( (Rr + 1 : ℝ)  : ℂ) (1 / 8) with hB
  have hc0 : cmin ≠ 0 := mul_ne_zero
    (by positivity)
    (by positivity)
  have hctop : cmin ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ⟨cmin ^ tmin * (1 + gmcMassMoment P M B tmin),
    ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_ne_zero hc0 hctop).lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
        gmc_ball_moment_lt_top_any_center hX hγ hγ2 hM tmin _ _ (by norm_num) le_rfl (lt_of_le_of_lt htmin (by positivity))⟩), ?_⟩
  intro z α αinf t hzRr hαA hαinfA htt ht0
  -- the uniform lower constant
  by_cases hNA : 0 ≤ A
  · have hsum : ∑ j, |γ * α j| ≤ N * (γ * A) := by
      calc _ ≤ ∑ _j : Fin N, γ * A := Finset.sum_le_sum fun j _ => by
            rw [abs_mul, abs_of_pos hγ]
            simp_all
        _ = N * (γ * A) := by simp
    have hinf : |γ * αinf| ≤ γ * A := by
      rw [abs_mul, abs_of_pos hγ]
      gcongr
    calc _
        ≤ ∫⁻ ω, cmin ^ tmin * (1 + M ω B ^ tmin) ∂P := by
          apply lintegral_mono
          intro ω
          exact (ennreal_rpow_antitone_of_nonpos ((fun ω =>
(mul_le_mul' (by bound) le_rfl).trans (coulombMass_ge_exterior_ball _ α γ z αinf hRr1 hzRr)) ω) ht0).trans ((ennreal_mul_rpow_of_ne_zero_ne_top hc0 hctop t).trans_le (by
refine mul_le_mul' (ENNReal.rpow_le_rpow_of_exponent_ge (by
    rw [hcmin, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_one.mpr ?_
    have h1 : (2 : ℝ) ^ (-(N * (γ * A))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (neg_nonpos.mpr (by positivity))
    have h2 : (Rr + 2) ^ (-(γ * A)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
        (neg_nonpos.mpr (by positivity))
    bound) htt) ?_
rcases le_total 1 (M ω B) with h1 | h1
· exact ((ennreal_rpow_antitone_of_nonpos h1 ht0).trans_eq
(ENNReal.one_rpow t)).trans le_self_add
· exact (ENNReal.rpow_le_rpow_of_exponent_ge h1 htt).trans le_add_self))
      _ = _ := by
          have h1m : AEMeasurable (fun ω => 1 + M ω B ^ tmin) P :=
            aemeasurable_const.add ((gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM B Metric.isOpen_ball.measurableSet).pow_const tmin)
          rw [lintegral_const_mul'' _ h1m, lintegral_add_left' aemeasurable_const, lintegral_const,
            measure_univ, mul_one]
          rfl
  grind

end DOZZ.Proofs
