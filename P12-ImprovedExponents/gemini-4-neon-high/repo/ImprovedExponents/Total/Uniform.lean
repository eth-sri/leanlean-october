module

public import ImprovedExponents.Pipeline.HostBound

@[expose] public section

namespace ImprovedExponents

open ThreeSumApsp

noncomputable abbrev uniformShape (δ : ℝ) (e : ℕ) (p : SizeBound) : ℝ :=
  (p.s : ℝ) ^ (3 - δ) * (Real.log p.s + 1) ^ e * (1 + logU p.u) ^ 2

theorem exactTriangleUniform_of_explicitFrom (M : DetTimeModel) {δ : ℝ} (e : ℕ) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hex : ExplicitFrom M δ e) (hbf : Claim.BruteForce M)
    (hch : Closure.ChooseBySize M) (hmono : Closure.MonoExactTriangle M) :
    Claim.ExactTriangleUniform M δ e := by
  obtain ⟨n₀, K, T, hT, hb⟩ := hex
  obtain ⟨C, hbf⟩ := hbf
  obtain ⟨C₀, hch⟩ := hch (max n₀ 3)
  have hshape (p : SizeBound) (hp : 1 ≤ p.s ∧ 1 ≤ p.u) : 1 ≤ uniformShape δ e p :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (Nat.one_le_cast.2 hp.1) (by linarith)) (one_le_log_add_one_pow p.s e))
      (one_le_pow₀ (one_le_one_add_logU p.u))
  have hbfD : Dominated (fun p : SizeBound => (1 ≤ p.s ∧ 1 ≤ p.u) ∧ p.s < max n₀ 3)
      (fun p => (p.s : ℝ) ^ 3 * (1 + logU p.u)) (uniformShape δ e) := by
    refine .of_le_const_mul (C := ((max n₀ 3 : ℕ) : ℝ) ^ δ) (by positivity) fun p hp => ?_
    have hlog := one_le_log_add_one_pow p.s e
    have hwords := one_le_one_add_logU p.u
    have hs0 : (0 : ℝ) < p.s := Nat.cast_pos.2 hp.1.1
    have hsplit : (p.s : ℝ) ^ 3 = (p.s : ℝ) ^ δ * (p.s : ℝ) ^ (3 - δ) := by
      rw [← Real.rpow_add hs0, ← Real.rpow_natCast]; congr 1; push_cast; ring
    have hsmall : (p.s : ℝ) ^ δ ≤ ((max n₀ 3 : ℕ) : ℝ) ^ δ :=
      Real.rpow_le_rpow hs0.le (Nat.cast_le.2 hp.2.le) hδ0
    calc (p.s : ℝ) ^ 3 * (1 + logU p.u)
        = (p.s : ℝ) ^ δ * ((p.s : ℝ) ^ (3 - δ) * 1 * (1 + logU p.u) ^ 1) := by rw [hsplit]; ring
      _ ≤ _ := by unfold uniformShape; gcongr; norm_num
  have hexD : Dominated (fun p : SizeBound => (1 ≤ p.s ∧ 1 ≤ p.u) ∧ ¬ p.s < max n₀ 3)
      (fun p => T p.s p.u) (uniformShape δ e) := by
    have h3' (p : SizeBound) (hp : ¬ p.s < max n₀ 3) : 3 ≤ p.s := (le_max_right _ _).trans (not_lt.1 hp)
    refine (Dominated.of_exists_const (g := fun p => max 1 (Real.log p.u / Real.log p.s) *
      ((p.s : ℝ) ^ (3 - δ) * Real.log p.s ^ e)) ⟨K, fun p hp => ?_⟩ fun _ _ => by positivity).trans
      (.of_le fun p hp => ?_)
    · have hs3 := h3' p hp.2
      have hlogs := Real.one_le_log_natCast_of_three_le hs3
      refine hb p.s _ p.u ((le_max_left _ _).trans (not_lt.1 hp.2)) (le_max_left _ _) ?_
      calc p.u = (p.s : ℝ) ^ (Real.log p.u / Real.log p.s) := by
            rw [Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < p.s)),
              mul_div_cancel₀ _ (by linarith), Real.exp_log (zero_lt_one.trans_le hp.1.2)]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ p.s))
            (le_max_right _ _)
    · have hκ : max 1 (Real.log p.u / Real.log p.s) ≤ 1 + logU p.u :=
        max_le (one_le_one_add_logU p.u) <| by
          linarith [div_le_self (Real.log_nonneg hp.1.2)
            (Real.one_le_log_natCast_of_three_le (h3' p hp.2)),
            log_le_logU (zero_lt_one.trans_le hp.1.2)]
      have hlog := Real.log_natCast_nonneg p.s
      have hwords := le_self_pow₀ (one_le_one_add_logU p.u) two_ne_zero
      calc _ ≤ (1 + logU p.u) ^ 2 * ((p.s : ℝ) ^ (3 - δ) * (Real.log p.s + 1) ^ e) := by
            gcongr <;> [exact hκ.trans hwords; linarith]
        _ = uniformShape δ e p := by ring
  obtain ⟨K', hK'0, hK'⟩ := (Dominated.ite (hbfD.const_mul_of_nonneg C fun p _ =>
    mul_nonneg (by positivity) (zero_le_one.trans (one_le_one_add_logU p.u))) hexD fun p hp =>
    zero_le_one.trans (hshape p hp)).add (.const C₀ hshape)
  refine ⟨1 + K', le_add_of_nonneg_right hK'0,
    hmono _ _ (fun s u hs hu => (hK' ⟨s, u⟩ ⟨hs, hu⟩).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (zero_le_one.trans (hshape ⟨s, u⟩ ⟨hs, hu⟩)))) (hch _ T hbf hT)⟩

end ImprovedExponents
