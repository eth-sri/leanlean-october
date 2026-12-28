module

public import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency
public import DOZZ.GMC.Construction.RootedAllRootFinite
public import DOZZ.GMC.Moments.WeightedCutoffSubunit
public import DOZZ.GMC.Moments.ExactScaleBallMass
public import DOZZ.GMC.SharpMoments.BallScaling
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Complex.RealUpperTail

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- Every `IsGMCOf` version almost surely has no atom at a given point. -/
theorem gmc_singleton_mass_eq_zero_ae
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (z : ℂ) :
    ∀ᵐ ω ∂P, M ω {z} = 0 := by
  have hγsq : γ ^ 2 < 4 := by nlinarith
  obtain ⟨C, -, hCb⟩ := gmc_ball_moment_sharp_upper_center (p := 1 / 2) hX hγ z hγ2 hM (by
      rw [lt_div_iff₀ (by positivity)]
      linarith)
  set ξ : ℝ := 2 * (1 / 2) + γ ^ 2 * (1 / 2) / 2 - γ ^ 2 * (1 / 2) ^ 2 / 2 with hξ
  have hξpos : 0 < ξ := by
    rw [hξ]
    nlinarith
  have hle ρ : 0 < ρ → ρ ≤ 1 / 8 →
      ∫⁻ ω, M ω {z} ^ (1 / 2 : ℝ) ∂P ≤ ENNReal.ofReal (C * ρ ^ ξ) := by
    intro hρ hρ8
    refine le_trans ?_ (hCb ρ hρ hρ8)
    apply lintegral_mono
    intro ω
    exact ENNReal.rpow_le_rpow
      (measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hρ))) (by norm_num)
  have hzero : ∫⁻ ω, M ω {z} ^ (1 / 2 : ℝ) ∂P = 0 := by
    refine le_antisymm (ge_of_tendsto (by
        have h1 : Tendsto (fun ρ  => C * ρ ^ ξ) (𝓝[>] 0) _ :=
          (((Real.continuousAt_rpow_const 0 ξ (Or.inr hξpos.le)).tendsto).const_mul C).mono_left
            nhdsWithin_le_nhds
        rw [Real.zero_rpow hξpos.ne', mul_zero] at h1
        simpa using ENNReal.tendsto_ofReal h1) ?_) zero_le
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with ρ hρ
    grind
  have hae := (lintegral_eq_zero_iff' ((gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _ (measurableSet_singleton z)).pow_const _)).mp hzero
  filter_upwards [hae] with ω hω
  rcases ENNReal.rpow_eq_zero_iff.mp hω with h | h
  · grind
  grind

/-- Every positive power of a finite sum is bounded by the sum of the powers times a power of the
cardinality. -/
theorem ennreal_finset_sum_rpow_le_card_rpow_sum_of_pos {ι : Type*} {S : Finset ι} {f : ι → ℝ≥0∞} {p : ℝ} (hp : 0 < p) :
    (∑ i ∈ S, f i) ^ p ≤ S.card ^ p * ∑ i ∈ S,  f i  ^ p := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp_all
  grind [ennreal_finset_sum_rpow_le_card_rpow_sum]

/-- Positive moments of the exterior power-weight integral are bounded by the weighted local
moment at the origin with the charge at infinity. -/
theorem gmc_exterior_moment_le_weighted {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) (αinf : ℝ) {Rr : ℝ} (hRr : 0 < Rr) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ ω, (∫⁻ x in {x  | Rr < ‖x‖}, ENNReal.rpow (ENNReal.ofReal ‖x‖) (γ * αinf) ∂M ω) ^ t
        ∂P ≤ weightedGmcBallMoment P M γ αinf 0 (1 / Rr) t := by
  set H : Measure ℂ → ℝ≥0∞ := fun μ =>
    ENNReal.rpow (weightedGmcBallMass γ μ αinf 0 (1 / Rr)) t with hH
  have hB : MeasurableSet (Metric.ball (0 : ℂ) (1 / Rr)) := Metric.isOpen_ball.measurableSet
  exact LE.le.trans_eq (by
          apply lintegral_mono
          intro ω
          exact ENNReal.rpow_le_rpow (by
              set g : ℂ → ℝ≥0∞ := (Metric.ball (0 : ℂ) (1 / Rr)).indicator
                 fun u => ENNReal.rpow (ENNReal.ofReal ‖u - 0‖) (-γ * αinf)  with hg
              have hgm : Measurable g :=
                ((ENNReal.continuous_rpow_const (y := -γ * αinf)).measurable.comp
                  (ENNReal.measurable_ofReal.comp (measurable_id.sub_const 0).norm)).indicator Metric.isOpen_ball.measurableSet
              unfold weightedGmcBallMass
              rw [← lintegral_indicator Metric.isOpen_ball.measurableSet, lintegral_map hgm measurable_inv, ← lintegral_indicator (by measurability)]
              apply lintegral_mono
              intro x
              by_cases hx : Rr < ‖x‖
              · dsimp only
                rw [Set.indicator_of_mem (show x ∈ _ from hx), hg,
                  Set.indicator_of_mem (by
                    rw [Metric.mem_ball, dist_zero_right, norm_inv, one_div]
                    gcongr), sub_zero, norm_inv, ENNReal.ofReal_inv_of_pos (hRr.trans hx), show -γ * αinf = -(γ * αinf) by ring, ENNReal.rpow_eq_pow, ENNReal.rpow_eq_pow, ENNReal.rpow_neg, ENNReal.inv_rpow, inv_inv]
              simp_all) ht) (equatorGFF_GMC_inversion_law hX hγ hγ2 hM H ((ENNReal.continuous_rpow_const ).measurable.comp (by
                                                                                                                                                         have hf : Measurable ((Metric.ball (0 : ℂ) _).indicator
                                                                                                                                                             fun u => ENNReal.rpow (ENNReal.ofReal ‖u - 0‖) _) :=
                                                                                                                                                           ((ENNReal.continuous_rpow_const (y := -γ * αinf)).measurable.comp
                                                                                                                                                             (ENNReal.measurable_ofReal.comp (measurable_id.sub_const 0).norm)).indicator hB
                                                                                                                                                         rw [show (fun μ  => weightedGmcBallMass γ μ αinf 0 _) = fun μ =>
                                                                                                                                                             ∫⁻ u, (Metric.ball _ _).indicator
                                                                                                                                                               _ u ∂μ by
                                                                                                                                                             funext μ
                                                                                                                                                             exact (lintegral_indicator hB _).symm]
                                                                                                                                                         fun_prop)))

end DOZZ.Proofs
