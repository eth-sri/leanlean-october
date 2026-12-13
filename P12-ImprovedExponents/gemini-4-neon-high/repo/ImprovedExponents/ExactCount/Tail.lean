module

public import ThreeSumApsp.Sec4.Corollary31
public import ImprovedExponents.ExactCount.G2

@[expose] public section

namespace ImprovedExponents

open ThreeSumApsp Real Finset

noncomputable def gammaX (c θ : ℝ) : ℝ := -g2 c θ / log 4

theorem sum_beta_le_rpow {c θ : ℝ} (hc : 10 < c) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {m : ℕ}
    (hm : 1 ≤ m) :
    ∑ d ∈ Finset.Icc (switchOf θ m) m, (beta (levelsOf c m) m d : ℝ)
      ≤ ((m : ℝ) + 1) * (((levelsOf c m : ℝ) + 1) * (M (levelsOf c m) m : ℝ)
        * (D m : ℝ) ^ (-gammaX c θ)) := by
  have hL10 := ten_mul_le_levelsOf hc m
  set L := levelsOf c m; set t := switchOf θ m
  have hstep (j j₀ : ℕ) (hj : j ≤ j₀) (h10 : 10 * j₀ ≤ L) :
      L.choose j * 9 ^ (j₀ - j) ≤ L.choose j₀ := by
    induction hj using Nat.decreasingInduction with
    | self => simp
    | of_succ k hk ih =>
      have h9 : L.choose k * 9 ≤ L.choose (k + 1) :=
        Nat.le_of_mul_le_mul_right (by rw [Nat.choose_succ_right_eq]; nlinarith [Nat.mul_le_mul_left (L.choose k) (by omega : 9 * (k + 1) ≤ L - k)]) (Nat.succ_pos k)
      calc L.choose k * 9 ^ (j₀ - k) = L.choose k * 9 * 9 ^ (j₀ - (k + 1)) := by
            rw [show j₀ - k = j₀ - (k + 1) + 1 by omega, pow_succ]; ring
        _ ≤ L.choose (k + 1) * 9 ^ (j₀ - (k + 1)) := Nat.mul_le_mul_right _ h9
        _ ≤ _ := ih
  have hbeta (d : ℕ) (htd : t ≤ d) (hdm : d ≤ m) :
      (beta L m d : ℝ) ≤ ((L : ℝ) + 1) * (M L m : ℝ) * exp ((m : ℝ) * g2 (L / m) (t / m)) := by
    have h1 : L.choose (m - d) * 9 ^ (d - t) ≤ L.choose (m - t) := by
      simpa [show m - t - (m - d) = d - t by omega] using hstep (m - d) (m - t) (by omega) (by omega)
    have h2 : L.choose (m - t) * (m - t) ^ (m - t) * (L - m + t) ^ (L - m + t) ≤ L ^ L := by
      simpa [show L - (m - t) = L - m + t by omega, show m - t + (L - m + t) = L by omega] using
        Nat.choose_mul_pow_mul_pow_le (m - t) (L - m + t) L (m - t)
    have h3 := Nat.pow_self_le_mul_choose_mul_pow_mul_pow (by omega : m ≤ L)
    have hM : M L m = L.choose m * 9 ^ (L - m) := by rw [← beta_zero_eq_M, beta_zero]
    have hb : beta L m d = L.choose (m - d) * 9 ^ (d - t) * (9 ^ t * 9 ^ (L - m)) := by
      rw [beta, mul_assoc, ← pow_add, ← pow_add]; congr 2; omega
    have hnat : beta L m d * ((m - t) ^ (m - t) * (L - m + t) ^ (L - m + t)) ≤
        (L + 1) * (M L m * (9 ^ t * (m ^ m * (L - m) ^ (L - m)))) :=
      calc _ = L.choose (m - d) * 9 ^ (d - t) * ((m - t) ^ (m - t) * (L - m + t) ^ (L - m + t) *
              (9 ^ t * 9 ^ (L - m))) := by rw [hb]; ring
        _ ≤ L.choose (m - t) * ((m - t) ^ (m - t) * (L - m + t) ^ (L - m + t) *
              (9 ^ t * 9 ^ (L - m))) := Nat.mul_le_mul_right _ h1
        _ = L.choose (m - t) * (m - t) ^ (m - t) * (L - m + t) ^ (L - m + t) *
              (9 ^ t * 9 ^ (L - m)) := by ring
        _ ≤ L ^ L * (9 ^ t * 9 ^ (L - m)) := Nat.mul_le_mul_right _ h2
        _ ≤ (L + 1) * (L.choose m * m ^ m * (L - m) ^ (L - m)) * (9 ^ t * 9 ^ (L - m)) :=
            Nat.mul_le_mul_right _ h3
        _ = _ := by rw [hM]; ring
    have hX : (0 : ℝ) < ((m - t : ℕ) : ℝ) ^ (m - t) * ((L - m + t : ℕ) : ℝ) ^ (L - m + t) := by
      exact_mod_cast Nat.mul_pos Nat.pow_self_pos (Nat.pow_pos (by omega))
    have hcast : (beta L m d : ℝ) *
        (((m - t : ℕ) : ℝ) ^ (m - t) * ((L - m + t : ℕ) : ℝ) ^ (L - m + t)) ≤
        ((L : ℝ) + 1) * ((M L m : ℝ) * ((9 : ℝ) ^ t * ((m : ℝ) ^ m * ((L - m : ℕ) : ℝ) ^ (L - m)))) := by
      exact_mod_cast hnat
    rw [exp_mul_g2_div hm (by omega) (htd.trans hdm), mul_div_assoc', le_div_iff₀ hX]
    linarith
  have hsum : ∑ d ∈ Finset.Icc t m, (beta L m d : ℝ) ≤
      ((m : ℝ) + 1) * (((L : ℝ) + 1) * (M L m : ℝ) * exp ((m : ℝ) * g2 (L / m) (t / m))) :=
    (sum_le_sum fun d hd => hbeta d (mem_Icc.1 hd).1 (mem_Icc.1 hd).2).trans <| by
      rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (m + 1) t) (by positivity)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hL : c ≤ (L : ℝ) / m := (le_div_iff₀ hm0).2 (Nat.le_ceil _)
  have ht : θ ≤ (t : ℝ) / m := (le_div_iff₀ hm0).2 (Nat.le_ceil _)
  have ht1 : (t : ℝ) / m ≤ 1 := (div_le_one hm0).2 (by exact_mod_cast switchOf_le hθ1 m)
  have hexp : exp ((m : ℝ) * g2 (L / m) (t / m)) ≤ (D m : ℝ) ^ (-gammaX c θ) := by
    rw [cast_D_rpow, show -gammaX c θ * ((m : ℝ) * log 4) = (m : ℝ) * g2 c θ by
      have := log_four_pos.ne'; unfold gammaX; field_simp]
    exact exp_le_exp.2 <| mul_le_mul_of_nonneg_left
      ((g2_antitoneOn_left (by positivity) (by show 1 ≤ c; linarith)
        (by show 1 ≤ (L : ℝ) / m; linarith) hL).trans
        (g2_antitoneOn_right hc.le ⟨hθ0, hθ1⟩ ⟨by positivity, ht1⟩ ht)) hm0.le
  exact hsum.trans (by gcongr)

end ImprovedExponents
