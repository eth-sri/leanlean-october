/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.ShiftEquations.PoleSubtracted.CutoffMoments

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

theorem exists_lintegral_cutoffIncrement_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) {η δ : ℝ} (hW : TwoPoleWindow γ η δ)
    {a₁ a₂ : ℝ} (ha₁ : -2 * η - δ < a₁) (ha₂ : a₂ < 1 / γ) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∀ a ∈ Icc a₁ a₂, ∀ n : ℕ,
      ∫⁻ ω, (cutoffTiltedMass γ η a (n + 1) (M ω) - cutoffTiltedMass γ η a n (M ω)) *
        (cutoffTiltedMass γ η a (n + 1) (M ω) ^ (-a / γ) +
          cutoffTiltedMass γ η a n (M ω) ^ (-a / γ)) ∂P ≤
        ENNReal.ofReal (C * Real.exp (-κ * n)) := by
  have _ := hX.1
  have hη := (window_eta_pos hW).le
  have hηγ := window_eta_le_two_div hγ hγ2 hW
  have hp := window_threshold_pos hγ hW
  have hroom := window_holder_room hγ hγ2 hW
  have hκ4 : 1 < 4 / γ ^ 2 := (lt_div_iff₀ (by positivity)).2 (by linarith only [mul_lt_mul'' hγ2 hγ2 hγ.le hγ.le])
  have hγQ : γ * Q γ = 2 + γ ^ 2 / 2 := by rw [Q]; field_simp
  set c₁ : ℝ := max (-a₁ / γ) 0 with hc₁
  set b₂ : ℝ := max a₂ 0 with hb₂
  have hc₁0 : 0 ≤ c₁ := le_max_right _ _
  have hb₂0 : 0 ≤ b₂ := le_max_right _ _
  have hγb₂ : γ * b₂ < 1 := by
    rcases le_or_gt a₂ 0 with h | h
    · rw [hb₂, max_eq_right h, mul_zero]; norm_num
    · rw [hb₂, max_eq_left h.le, mul_comm]; exact (lt_div_iff₀ hγ).1 ha₂
  have hc₁p : c₁ < (1 - 2 * η / γ) * (1 - 1 / (4 / γ ^ 2)) := by
    have hγ4 : 1 / (4 / γ ^ 2) = γ ^ 2 / 4 := by field_simp
    rcases le_or_gt (-a₁ / γ) 0 with h | h
    · rw [hc₁, max_eq_right h]; exact mul_pos hp (by have : 1 / (4 / γ ^ 2) < 1 := (div_lt_one (by linarith)).2 hκ4; linarith)
    · rw [hc₁, max_eq_left h.le, hγ4]; exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) hγ.le) hroom
  have hB (n : ℕ) : AEMeasurable (fun ω => M ω (Metric.ball 0 (Real.exp (-(n : ℝ))))) P :=
    aemeasurable_measure_functional P X hX γ hγ hγ2 M hM (Measure.measurable_coe Metric.isOpen_ball.measurableSet)
  have hV1 : AEMeasurable (fun ω => 1 + poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) (M ω) ^ c₁) P :=
    aemeasurable_const.add ((aemeasurable_measure_functional P X hX γ hγ hγ2 M hM (measurable_poleTotalMass γ η 0)).pow_const _)
  have hV2 : AEMeasurable (fun ω => 1 + poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω) ^ (-(b₂ / γ))) P :=
    aemeasurable_const.add ((aemeasurable_measure_functional P X hX γ hγ hγ2 M hM (measurable_poleLocalMass γ η)).pow_const _)
  have hone : ∀ {Y : Ω → ℝ≥0∞} {c q : ℝ}, 1 ≤ q → ∫⁻ ω, Y ω ^ (c * q) ∂P < ⊤ → ∫⁻ ω, (1 + Y ω ^ c) ^ q ∂P < ⊤ :=
    fun {Y c q} hq hY => calc
      ∫⁻ ω, (1 + Y ω ^ c) ^ q ∂P ≤ ∫⁻ ω, 2 ^ q * (1 + Y ω ^ (c * q)) ∂P :=
        lintegral_mono fun ω => by rw [ENNReal.rpow_mul]; exact one_add_rpow_le hq
      _ = 2 ^ q * (1 + ∫⁻ ω, Y ω ^ (c * q) ∂P) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)),
          lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) (by simp)) (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hY⟩)
  obtain ⟨r₁, hr₁1, hr₁4, hr₁c⟩ := exists_holder_exponent hc₁0 hκ4 hc₁p
  obtain ⟨Cb₁, -, hCb₁⟩ := exists_lintegral_ball_rpow_le P X hX γ hγ hγ2 M hM hr₁4
  obtain ⟨K₁, hK₁0, hK₁⟩ := holder_decay hB hV1 hr₁1 hCb₁ <| hone ((le_div_iff₀ (by linarith)).2 (by linarith)) <| by
    rcases eq_or_lt_of_le hc₁0 with h0 | h0
    · rw [← h0, zero_mul]; simp
    · exact lintegral_totalMass_rpow_lt_top P X hX γ hγ hγ2 M hM hη (mul_pos h0 (by linarith)) hr₁c
  set r₂ : ℝ := min ((1 + 4 / γ ^ 2) / 2) (1 + (1 - γ * b₂) / γ ^ 2) with hr₂
  have hr₂1 : 1 < r₂ := lt_min (by linarith) (by have : 0 < (1 - γ * b₂) / γ ^ 2 := div_pos (by linarith) (by positivity); linarith)
  have hr₂4 : r₂ < 4 / γ ^ 2 := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨Cb₂, -, hCb₂⟩ := exists_lintegral_ball_rpow_le P X hX γ hγ hγ2 M hM hr₂4
  obtain ⟨K₂, hK₂0, hK₂⟩ := holder_decay hB hV2 hr₂1 hCb₂ <| hone ((le_div_iff₀ (by linarith)).2 (by linarith)) <| by
    rcases eq_or_lt_of_le (div_nonneg hb₂0 hγ.le) with h0 | h0
    · rw [← h0, neg_zero, zero_mul]; simp
    · rw [neg_mul]; exact lintegral_localMass_rpow_neg_lt_top P X hX γ hγ hγ2 M hM hη hηγ (mul_pos h0 (by linarith))
  set κ₁ : ℝ := (γ * Q γ * r₁ - γ ^ 2 * r₁ ^ 2 / 2) / r₁ with hκ₁
  set κ₂ : ℝ := (γ * Q γ * r₂ - γ ^ 2 * r₂ ^ 2 / 2) / r₂ - γ * b₂ with hκ₂
  have hκ₁0 : 0 < κ₁ := by
    rw [hκ₁, show (γ * Q γ * r₁ - γ ^ 2 * r₁ ^ 2 / 2) / r₁ = γ * Q γ - γ ^ 2 * r₁ / 2 by field_simp, hγQ]
    linarith only [(lt_div_iff₀ (by positivity : (0 : ℝ) < γ ^ 2)).1 hr₁4, sq_nonneg γ]
  have hκ₂0 : 0 < κ₂ := by
    rw [hκ₂, show (γ * Q γ * r₂ - γ ^ 2 * r₂ ^ 2 / 2) / r₂ = γ * Q γ - γ ^ 2 * r₂ / 2 by field_simp, hγQ]
    have h2 : γ ^ 2 * r₂ ≤ γ ^ 2 + (1 - γ * b₂) := by
      have := mul_le_mul_of_nonneg_left (min_le_right _ _ : r₂ ≤ 1 + (1 - γ * b₂) / γ ^ 2) (by positivity : (0 : ℝ) ≤ γ ^ 2)
      rwa [mul_add, mul_one, mul_div_cancel₀ _ (by positivity)] at this
    linarith only [h2, hγb₂]
  refine ⟨2 * K₁ + 2 * K₂ * Real.exp (γ * b₂), min κ₁ κ₂, by positivity, lt_min hκ₁0 hκ₂0, fun a ha n => ?_⟩
  have hpt (ω : Ω) : (cutoffTiltedMass γ η a (n + 1) (M ω) - cutoffTiltedMass γ η a n (M ω)) *
        (cutoffTiltedMass γ η a (n + 1) (M ω) ^ (-a / γ) + cutoffTiltedMass γ η a n (M ω) ^ (-a / γ)) ≤
      2 * (M ω (Metric.ball 0 (Real.exp (-(n : ℝ)))) * (1 + poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) (M ω) ^ c₁)) +
        2 * ENNReal.ofReal (Real.exp (γ * b₂ * (n + 1))) *
          (M ω (Metric.ball 0 (Real.exp (-(n : ℝ)))) * (1 + poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω) ^ (-(b₂ / γ)))) := by
    set T' := cutoffTiltedMass γ η a (n + 1) (M ω); set T := cutoffTiltedMass γ η a n (M ω)
    set T0 := poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) (M ω); set L := poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω)
    set B := M ω (Metric.ball 0 (Real.exp (-(n : ℝ))))
    have hann : T' - T ≤ ENNReal.ofReal (Real.exp (γ * max a 0 * (n + 1))) * B :=
      tsub_le_iff_left.2 ((cutoffTiltedMass_succ γ η a n (M ω)).trans_le (add_le_add le_rfl (annulusMass_le a hγ hη hηγ n (M ω))))
    rcases le_or_gt a 0 with ha0 | ha0
    · have hs0 : 0 ≤ -a / γ := div_nonneg (by linarith) hγ.le
      have hsc : -a / γ ≤ c₁ := le_max_of_le_left (div_le_div_of_nonneg_right (by linarith [ha.1]) hγ.le)
      have hann' : T' - T ≤ B := by simpa [max_eq_right ha0] using hann
      refine (mul_le_mul' hann' (add_le_add
        ((ENNReal.rpow_le_rpow (cutoffTiltedMass_le_totalMass_zero hγ ha0 (n + 1) (M ω)) hs0).trans (ennrpow_le_one_add_rpow hs0 hsc))
        ((ENNReal.rpow_le_rpow (cutoffTiltedMass_le_totalMass_zero hγ ha0 n (M ω)) hs0).trans (ennrpow_le_one_add_rpow hs0 hsc)))).trans ?_
      rw [← two_mul]; exact (by ring : _ = 2 * (B * (1 + T0 ^ c₁))).trans_le le_self_add
    · have hs0 : -a / γ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le
      have hsc : -(b₂ / γ) ≤ -a / γ := by rw [neg_div, neg_le_neg_iff]; exact div_le_div_of_nonneg_right (le_max_of_le_left ha.2) hγ.le
      have hexp : ENNReal.ofReal (Real.exp (γ * max a 0 * (n + 1))) ≤ ENNReal.ofReal (Real.exp (γ * b₂ * (n + 1))) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (max_le_max ha.2 le_rfl) hγ.le) (by positivity)))
      refine (mul_le_mul' (hann.trans (mul_le_mul_left hexp _)) (add_le_add
        ((ennrpow_le_of_le_of_nonpos (localMass_le_cutoffTiltedMass γ η a (n + 1) (M ω)) hs0).trans (ennrpow_le_one_add_rpow_neg hs0 hsc))
        ((ennrpow_le_of_le_of_nonpos (localMass_le_cutoffTiltedMass γ η a n (M ω)) hs0).trans (ennrpow_le_one_add_rpow_neg hs0 hsc)))).trans ?_
      rw [← two_mul]; exact (by ring : _ = 2 * ENNReal.ofReal (Real.exp (γ * b₂ * (n + 1))) * (B * (1 + L ^ (-(b₂ / γ))))).trans_le le_add_self
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left' (((hB n).mul hV1).const_mul _),
    lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)]
  refine (add_le_add (mul_le_mul_right (hK₁ n) _) (mul_le_mul_right (hK₂ n) _)).trans ?_
  have hcomb : 2 * ENNReal.ofReal (K₁ * Real.exp (-κ₁ * n)) +
      2 * ENNReal.ofReal (Real.exp (γ * b₂ * (n + 1))) * ENNReal.ofReal (K₂ * Real.exp (-((γ * Q γ * r₂ - γ ^ 2 * r₂ ^ 2 / 2) / r₂) * n)) =
      ENNReal.ofReal (2 * K₁ * Real.exp (-κ₁ * n)) + ENNReal.ofReal (2 * K₂ * Real.exp (γ * b₂) * Real.exp (-κ₂ * n)) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    · ring
    · rw [hκ₂, mul_assoc (2 * K₂), ← Real.exp_add,
        show 2 * Real.exp (γ * b₂ * (n + 1)) * (K₂ * Real.exp (-((γ * Q γ * r₂ - γ ^ 2 * r₂ ^ 2 / 2) / r₂) * n)) =
          2 * K₂ * (Real.exp (γ * b₂ * (n + 1)) * Real.exp (-((γ * Q γ * r₂ - γ ^ 2 * r₂ ^ 2 / 2) / r₂) * n)) by ring,
        ← Real.exp_add]; congr 2; ring
  rw [hcomb, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Real.exp (-κ₁ * n) ≤ Real.exp (-min κ₁ κ₂ * n) :=
    Real.exp_le_exp.2 (by linarith only [mul_le_mul_of_nonneg_right (min_le_left κ₁ κ₂) (Nat.cast_nonneg n)])
  have h2 : Real.exp (-κ₂ * n) ≤ Real.exp (-min κ₁ κ₂ * n) :=
    Real.exp_le_exp.2 (by linarith only [mul_le_mul_of_nonneg_right (min_le_right κ₁ κ₂) (Nat.cast_nonneg n)])
  linarith only [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * K₁),
    mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * K₂ * Real.exp (γ * b₂))]

end DOZZ.Proofs

end
