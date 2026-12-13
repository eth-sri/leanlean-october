module

public import ImprovedExponents.Pipeline.RegimeRS
public import ImprovedExponents.Optimum.PerCBasic

@[expose] public section

namespace ImprovedExponents

open ThreeSumApsp Light Light.Sec4 Real

theorem K_le_exp {L m : ℕ} (hm : 1 ≤ m) (hmL : m ≤ L) :
    (K L m : ℝ) ≤ exp ((m : ℝ) * cEntropy ((L : ℝ) / m)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hexp : (m : ℝ) * cEntropy ((L : ℝ) / m) =
      negMulLog ((L - m : ℕ) : ℝ) - negMulLog (L : ℝ) + negMulLog (m : ℝ) := by
    have e1 : (L : ℝ) / m - 1 = ((L - m : ℕ) : ℝ) / m := by rw [Nat.cast_sub hmL]; field_simp
    rw [cEntropy, e1, mul_sub, mul_negMulLog_div hm0, mul_negMulLog_div hm0, Nat.cast_sub hmL]
    simp only [negMulLog]; ring
  have hval : exp ((m : ℝ) * cEntropy ((L : ℝ) / m)) =
      (L : ℝ) ^ L / (((L - m : ℕ) : ℝ) ^ (L - m) * (m : ℝ) ^ m) := by
    rw [hexp, ← exp_neg_negMulLog_natCast (L - m), ← exp_neg_negMulLog_natCast L,
      ← exp_neg_negMulLog_natCast m, ← exp_add, ← exp_sub]
    congr 1; ring
  have hpos : (0 : ℝ) < ((L - m : ℕ) : ℝ) ^ (L - m) * (m : ℝ) ^ m := by
    exact_mod_cast Nat.mul_pos Nat.pow_self_pos (Nat.pow_pos (by omega))
  rw [hval, le_div_iff₀ hpos]
  have hnat := Nat.choose_mul_pow_mul_pow_le m (L - m) L m
  rw [Nat.add_sub_cancel' hmL] at hnat
  have hcast : (L.choose m : ℝ) * (m : ℝ) ^ m * ((L - m : ℕ) : ℝ) ^ (L - m) ≤ (L : ℝ) ^ L := by
    exact_mod_cast hnat
  unfold K; linarith

theorem sqrtKN0_le_exp {L m : ℕ} (hm : 1 ≤ m) (hmL : m < L) :
    sqrtKN0 L m ≤ exp ((m : ℝ) * basePruned ((L : ℝ) / m)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hLm : (1 : ℝ) < (L : ℝ) / m := (one_lt_div hm0).2 (by exact_mod_cast hmL)
  have hsqrt : √(K L m : ℝ) ≤ exp ((m : ℝ) * cEntropy ((L : ℝ) / m) / 2) := by
    have : √(exp ((m : ℝ) * cEntropy ((L : ℝ) / m))) =
        exp ((m : ℝ) * cEntropy ((L : ℝ) / m) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
    exact this ▸ Real.sqrt_le_sqrt (K_le_exp hm hmL.le)
  have hN0 : (N0 L m : ℝ) = exp (((L : ℝ) - m) * log 3) := by
    rw [N0, Nat.cast_pow, ← Nat.cast_sub hmL.le, exp_nat_mul, exp_log (by norm_num)]; norm_num
  rw [sqrtKN0, basePruned_eq hLm, hN0]
  refine (mul_le_mul_of_nonneg_right hsqrt (exp_pos _).le).trans_eq ?_
  rw [← exp_add]; congr 1; field_simp

theorem exists_fitsRS {a b p q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) (hc : 10 * b < a) (hp : 1 ≤ p)
    (hθ : 10 * p < 9 * q) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (h : basePruned ((a : ℝ) / b) < ((r : ℝ) / s) * log 4) :
    ∃ m₂ : ℕ, ∀ (m₀ : ℕ) (hm₀ : 1 ≤ m₀), m₂ ≤ m₀ →
      FitsRS ⟨a, b, p, q, m₀, hb, hq, hc, hp, hθ, hm₀⟩ r s := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hcR : (10 : ℝ) < (a : ℝ) / b := (lt_div_iff₀ hbR).2 (by exact_mod_cast hc)
  set c : ℝ := (a : ℝ) / b
  set B : ℝ := (basePruned c + ((r : ℝ) / s) * log 4) / 2 with hB
  have hB1 : basePruned c < B := by rw [hB]; linarith
  have hB2 : B < ((r : ℝ) / s) * log 4 := by rw [hB]; linarith
  have hsB : (s : ℝ) * B < r * log 4 := by
    have := (lt_div_iff₀ hsR).1 (by rwa [div_mul_eq_mul_div] at hB2)
    linarith
  obtain ⟨δ₀, hδ₀, hnear⟩ := Metric.eventually_nhds_iff.1
    ((basePruned_continuousOn.continuousAt (Ioi_mem_nhds hcR)).eventually (gt_mem_nhds hB1))
  have hgap : 0 < r * log 4 - s * B := by linarith
  refine ⟨max ⌈1 / δ₀⌉₊ ⌈r * log 4 / (r * log 4 - s * B)⌉₊, fun m₀ hm₀ hm₂ N D₀ hN hm => ?_⟩
  set m := logFour D₀
  have hm1 : 1 ≤ m := le_trans hm₀ hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hmδ : 1 / δ₀ ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (hm₂.trans hm))
  have hmB : r * log 4 / (r * log 4 - s * B) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (hm₂.trans hm))
  have hLdef : (parOf ⟨a, b, p, q, m₀, hb, hq, hc, hp, hθ, hm₀⟩ N D₀).L = levelsOf c m := by
    rw [levelsOf_div a _ hb]; rfl
  have hLge : c * m ≤ (levelsOf c m : ℝ) := Nat.le_ceil _
  have hLlt : (levelsOf c m : ℝ) < c * m + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmL : m < levelsOf c m := by exact_mod_cast (by nlinarith : (m : ℝ) < levelsOf c m)
  have hbase : basePruned ((levelsOf c m : ℝ) / m) < B := by
    refine hnear (by rw [Real.dist_eq, abs_lt]; constructor <;>
      [skip; rw [sub_lt_iff_lt_add, div_lt_iff₀ hm0]] <;>
      nlinarith [(div_le_iff₀ hδ₀).1 hmδ, (le_div_iff₀ hm0).2 hLge])
  have hexp : (s : ℝ) * ((m : ℝ) * B) ≤ ((r * (m - 1) : ℕ) : ℝ) * log 4 := by
    push_cast [Nat.cast_sub hm1]; nlinarith [(div_le_iff₀ hgap).1 hmB]
  have hpow : 4 ^ (m - 1) < D₀ :=
    Nat.pow_pred_clog_lt_self (by norm_num) (by have := two_le_of_clog hm1; omega)
  have hNge : (4 : ℝ) ^ (r * (m - 1)) ≤ (N : ℝ) ^ s := by
    have h' : (4 ^ (m - 1)) ^ r ≤ N ^ s := (Nat.pow_le_pow_left hpow.le r).trans hN
    rw [← pow_mul, mul_comm] at h'; exact_mod_cast h'
  have hmain : exp ((m : ℝ) * B) ≤ (N : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by omega : s ≠ 0) (by positivity) ?_
    rw [← exp_nat_mul]
    exact (exp_le_exp.2 hexp).trans <|
      (by rw [exp_nat_mul, exp_log (by norm_num)] : exp (((r * (m - 1) : ℕ) : ℝ) * log 4) = _) ▸ hNge
  refine ⟨hm1, RatParams.ten_le_L _ _, RatParams.t_le _ _, ?_⟩
  change sqrtKN0 (parOf ⟨a, b, p, q, m₀, hb, hq, hc, hp, hθ, hm₀⟩ N D₀).L m ≤ (N : ℝ)
  rw [hLdef]
  exact (sqrtKN0_le_exp hm1 hmL).trans <|
    (exp_le_exp.2 (mul_le_mul_of_nonneg_left hbase.le hm0.le)).trans hmain

end ImprovedExponents
