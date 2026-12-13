module

public import ThreeSumApsp.Programs.Sec4.Theorem30.TimeOfBlock
public import ImprovedExponents.Cost8X.Defs
public import ImprovedExponents.PrunedEncoding.Costs
public import ImprovedExponents.PrunedProgram.Pre.Defs
import all ThreeSumApsp.Programs.Sec4.Theorem30.Time

@[expose] public section

namespace ImprovedExponents

open ThreeSumApsp ThreeSumApsp.Spec Light Light.Sec4 Finset

open private exists_tTile_le from ThreeSumApsp.Programs.Sec4.Theorem30.Time

theorem pow_le_pow_sub_of_ten_mul_le {a b L m : ℕ} (hb : 0 < b) (hab : a ^ 10 ≤ b ^ 9)
    (hL : 10 * m ≤ L) : a ^ L ≤ b ^ (L - m) := by
  rw [← Nat.pow_le_pow_iff_left (by norm_num : (10 : ℕ) ≠ 0)]
  calc (a ^ L) ^ 10 = (a ^ 10) ^ L := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (b ^ 9) ^ L := Nat.pow_le_pow_left hab L
    _ = b ^ (9 * L) := by rw [← pow_mul]
    _ ≤ b ^ (10 * (L - m)) := Nat.pow_le_pow_right hb (by omega)
    _ = (b ^ (L - m)) ^ 10 := by rw [← pow_mul, mul_comm]

theorem K_le_N0 {L m : ℕ} (hL : 10 * m ≤ L) : K L m ≤ N0 L m :=
  (Nat.choose_le_two_pow L m).trans (pow_le_pow_sub_of_ten_mul_le (by norm_num) (by norm_num) hL)

theorem D_le_N0 {L m : ℕ} (hL : 10 * m ≤ L) : D m ≤ N0 L m :=
  ((Nat.pow_le_pow_left (by norm_num : 4 ≤ 3 ^ 9) m).trans_eq (pow_mul 3 9 m).symm).trans
    (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem seven_pow_le_M {L m : ℕ} (hL : 10 * m ≤ L) : 7 ^ L ≤ M L m := by
  refine (pow_le_pow_sub_of_ten_mul_le (b := 9) (by norm_num) (by norm_num) hL).trans ?_
  rw [show 9 ^ (L - m) = N0 L m ^ 2 by
    change (3 ^ 2) ^ (L - m) = (3 ^ (L - m)) ^ 2; rw [← pow_mul, ← pow_mul, mul_comm]]
  exact Nat.le_mul_of_pos_left _ (Nat.choose_pos (by omega))

theorem one_le_sqrtKN0 {L m : ℕ} (hmL : m ≤ L) : 1 ≤ sqrtKN0 L m :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.2 (by exact_mod_cast Nat.choose_pos hmL))
    (by exact_mod_cast N0_pos L m)

theorem N0_le_sqrtKN0 {L m : ℕ} (hmL : m ≤ L) : (N0 L m : ℝ) ≤ sqrtKN0 L m :=
  le_mul_of_one_le_left (Nat.cast_nonneg _)
    (Real.one_le_sqrt.2 (by exact_mod_cast Nat.choose_pos hmL))

theorem base_le_cost8P {L m : ℕ} (hL : 10 * m ≤ L) (t N : ℕ) :
    27 / 2 * ((N : ℝ) * (L : ℝ) * sqrtKN0 L m) ≤ cost8P L m t N := by
  have hfirst := cost8X_first_term_nonneg L m t N
  have hρ0 := rho_nonneg hL
  have hρ1 := sec4_rho_lt_one L m hL
  have hB : 0 ≤ (N : ℝ) * ((L : ℝ) * sqrtKN0 L m) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (sqrtKN0_pos (by omega)).le)
  have h2 : 27 / 2 * ((N : ℝ) * (L : ℝ) * sqrtKN0 L m) ≤
      (N : ℝ) * (L : ℝ) * (27 / 2 * (M L m : ℝ) / (1 - rho L m)) / sqrtKN0 L m := by
    rw [encodingP_eq (by omega), le_div_iff₀ (sub_pos.2 hρ1)]; nlinarith
  unfold cost8P; linarith

theorem N_mul_le_cost8P {p : Sec2.Par} {t : ℕ} (h : Hyp30 p t) :
    (p.N : ℝ) * ((p.L : ℝ) + 1) ≤ cost8P p.L p.m t p.N := by
  have hbase := base_le_cost8P h.L_ge t p.N
  have hs1 := one_le_sqrtKN0 h.m_le
  have hL1 : (1 : ℝ) ≤ p.L := by exact_mod_cast h.L_pos
  have hNL : 0 ≤ (p.N : ℝ) * p.L := by positivity
  nlinarith [le_mul_of_one_le_right hNL hs1]

theorem N_mul_pow_le_cost8P {p : Sec2.Par} {t : ℕ} (h : Hyp30 p t) :
    (p.N : ℝ) * (4 : ℝ) ^ p.m ≤ cost8P p.L p.m t p.N := by
  have hbase := base_le_cost8P h.L_ge t p.N
  have hD : (4 : ℝ) ^ p.m ≤ (N0 p.L p.m : ℝ) := by exact_mod_cast D_le_N0 h.L_ge
  have hN0 := N0_le_sqrtKN0 h.m_le
  have hL1 : (1 : ℝ) ≤ p.L := by exact_mod_cast h.L_pos
  have hs := (sqrtKN0_pos h.m_le).le
  have hN : (0 : ℝ) ≤ p.N := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left (hD.trans hN0) hN,
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hs hL1) hN]

theorem exists_tPreCore_leP (c : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Sec2.Par) (t : ℕ), Hyp30 p t →
    (tPreCoreP c p t : ℝ) ≤ C * cost8P p.L p.m t p.N := by
  obtain ⟨ct, hct⟩ := exists_tTile_le
  refine ⟨c * (52 * (2 / 27) + 2) + (ct * 8 + 30) + 300, by positivity, fun p t h => ?_⟩
  have hL := h.L_ge; have hm := h.m_pos
  have hbase := base_le_cost8P hL t p.N
  have hs1 := one_le_sqrtKN0 h.m_le
  have hN0s := N0_le_sqrtKN0 h.m_le
  have hN1R : (1 : ℝ) ≤ p.N := hs1.trans h.N_ge
  have hN1 : 1 ≤ p.N := by exact_mod_cast hN1R
  have hL1R : (1 : ℝ) ≤ p.L := by exact_mod_cast h.L_pos
  have hc1 : 1 ≤ cost8P p.L p.m t p.N := by
    have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1R hL1R) hs1; linarith
  have htab : (((p.L + 1) ^ 2 + (Nat.sqrt p.K + 1) + (p.KK + 1) * (p.L + 1)
      + (p.N + 1) * (p.Lo + 1) + (p.D + 1) * (p.m + 1) : ℕ) : ℝ)
      ≤ 52 * (2 / 27) * cost8P p.L p.m t p.N := by
    have hKn : p.K ≤ N0 p.L p.m := K_le_N0 hL
    have hsqrt := Nat.sqrt_le_self p.K; have hKK : p.KK ≤ p.K := Nat.sqrt_le p.K
    have hDn : p.D ≤ N0 p.L p.m := D_le_N0 hL
    have hLn : p.L ≤ 10 * N0 p.L p.m :=
      (by omega : p.L ≤ 10 * (p.L - p.m)).trans
        (Nat.mul_le_mul_left _ (Nat.lt_pow_self (by norm_num)).le)
    have hLo : p.Lo ≤ p.L := Nat.sub_le _ _
    have hn1 : 1 ≤ N0 p.L p.m := N0_pos p.L p.m
    have hnat : (p.L + 1) ^ 2 + (Nat.sqrt p.K + 1) + (p.KK + 1) * (p.L + 1)
        + (p.N + 1) * (p.Lo + 1) + (p.D + 1) * (p.m + 1) ≤ 52 * (p.N * p.L * N0 p.L p.m) := by
      generalize N0 p.L p.m = n at hKn hDn hLn hn1 ⊢
      generalize p.K = K at hKn hsqrt hKK ⊢; generalize p.KK = KK at hKK ⊢
      generalize p.D = D at hDn ⊢; generalize p.Lo = Lo at hLo ⊢
      generalize p.N = N at hN1 ⊢; generalize p.L = L at hL hLn hLo ⊢; generalize p.m = m at hL hm ⊢
      have hLN : L * n ≤ N * L * n := by
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (L * n) hN1
      have hNL : N * L ≤ N * L * n := Nat.le_mul_of_pos_right _ hn1
      nlinarith
    refine (Nat.cast_le (α := ℝ).2 hnat).trans ?_
    push_cast
    have : 52 * ((p.N : ℝ) * p.L * (N0 p.L p.m : ℝ)) ≤ 52 * ((p.N : ℝ) * p.L * sqrtKN0 p.L p.m) :=
      by gcongr
    linarith
  have hbands : ((p.nB * (encWorkP p.L p.m + Sec2.bandArrayShape p) : ℕ) : ℝ) ≤
      2 * cost8P p.L p.m t p.N := by
    have hρ := sec4_rho_lt_one p.L p.m hL; have hρ0 := rho_nonneg hL
    have hMρ : (M p.L p.m : ℝ) ≤ (M p.L p.m : ℝ) / (1 - rho p.L p.m) :=
      le_div_self (Nat.cast_nonneg _) (sub_pos.2 hρ) (by linarith)
    have hMρ0 : 0 ≤ (M p.L p.m : ℝ) / (1 - rho p.L p.m) := (Nat.cast_nonneg _).trans hMρ
    have henc : (encWorkP p.L p.m : ℝ) ≤ 9 / 2 * ((M p.L p.m : ℝ) / (1 - rho p.L p.m)) := by
      have := encWorkP_le_M_div hL; rwa [mul_div_assoc] at this
    have hba : Sec2.bandArrayShape p ≤ 5 * (p.L * 7 ^ p.L) := by
      have h1 : p.KK * p.N0 * p.D ≤ 7 ^ p.L :=
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sqrt_le _))).trans
          (Theorem30.K_mul_N0_mul_D_le p.L p.m)
      have hS1 : 1 ≤ 7 ^ p.L := Nat.one_le_pow _ _ (by norm_num)
      change 7 ^ p.L + (p.KK * p.N0 * p.D + 1) * (p.L + 1) ≤ _
      have := h.L_pos; nlinarith
    have hseven : (7 : ℝ) ^ p.L ≤ (M p.L p.m : ℝ) := by exact_mod_cast seven_pow_le_M hL
    have hwork : ((encWorkP p.L p.m + Sec2.bandArrayShape p : ℕ) : ℝ) ≤
        10 * ((p.L : ℝ) * ((M p.L p.m : ℝ) / (1 - rho p.L p.m))) := by
      push_cast
      have hbaR : (Sec2.bandArrayShape p : ℝ) ≤ 5 * ((p.L : ℝ) * (7 : ℝ) ^ p.L) := by
        exact_mod_cast hba
      nlinarith [mul_le_mul_of_nonneg_left (hseven.trans hMρ) (Nat.cast_nonneg p.L),
        le_mul_of_one_le_left hMρ0 hL1R]
    have hnB : (p.nB : ℝ) ≤ 2 * (p.N : ℝ) / sqrtKN0 p.L p.m := by
      have := Theorem30.bands h.m_pos hL h.N_ge
      change (2 * (p.nB : ℝ)) ≤ _ at this
      linarith [show 4 * (p.N : ℝ) / sqrtKN0 p.L p.m = 2 * (2 * (p.N : ℝ) / sqrtKN0 p.L p.m) by ring]
    have hprod := mul_le_mul hnB hwork (Nat.cast_nonneg _) (div_nonneg (by positivity)
      (sqrtKN0_pos h.m_le).le)
    have hfirst := cost8X_first_term_nonneg p.L p.m t p.N
    have hx : 0 ≤ (p.N : ℝ) * p.L * ((M p.L p.m : ℝ) / (1 - rho p.L p.m)) / sqrtKN0 p.L p.m :=
      div_nonneg (by positivity) (sqrtKN0_pos h.m_le).le
    rw [Nat.cast_mul]; unfold cost8P
    linarith [show 2 * (p.N : ℝ) / sqrtKN0 p.L p.m *
        (10 * ((p.L : ℝ) * ((M p.L p.m : ℝ) / (1 - rho p.L p.m)))) =
        20 * ((p.N : ℝ) * p.L * ((M p.L p.m : ℝ) / (1 - rho p.L p.m)) / sqrtKN0 p.L p.m) by ring,
      show 2 * ((p.N : ℝ) * p.L * (27 / 2 * (M p.L p.m : ℝ) / (1 - rho p.L p.m)) / sqrtKN0 p.L p.m) =
        27 * ((p.N : ℝ) * p.L * ((M p.L p.m : ℝ) / (1 - rho p.L p.m)) / sqrtKN0 p.L p.m) by ring]
  have htiles : (tAllTiles p.L p.m t p.nB : ℝ) ≤ (ct * 8 + 30) * cost8P p.L p.m t p.N := by
    have htile := hct p.L p.m t h.L_pos h.m_le
    have hn : p.nB ≤ p.nB ^ 2 := Nat.le_self_pow (by norm_num) _
    have hnat : tAllTiles p.L p.m t p.nB ≤ ct * (p.L * (p.nB ^ 2 * (boxes p.L p.m t).card)) + 30 := by
      unfold tAllTiles; nlinarith
    have hboxes := boxes_costX hm hL h.t_le h.N_ge
    have hsec : 0 ≤ (p.N : ℝ) * p.L * (27 / 2 * (M p.L p.m : ℝ) / (1 - rho p.L p.m))
        / sqrtKN0 p.L p.m := div_nonneg (mul_nonneg (by positivity)
          (div_nonneg (by positivity) (sub_pos.2 (sec4_rho_lt_one p.L p.m hL)).le))
          (sqrtKN0_pos h.m_le).le
    have hnatR : (tAllTiles p.L p.m t p.nB : ℝ) ≤
        ct * ((p.L : ℝ) * ((p.nB : ℝ) ^ 2 * ((boxes p.L p.m t).card : ℝ))) + 30 := by
      exact_mod_cast hnat
    have hct0 : (0 : ℝ) ≤ ct := Nat.cast_nonneg _
    change (p.L : ℝ) * ((p.nB : ℝ) ^ 2 * _) ≤ _ at hboxes
    unfold cost8P at *; nlinarith
  have hsh : (Sec2.sharedShapeP p : ℝ) ≤ (52 * (2 / 27) + 2) * cost8P p.L p.m t p.N := by
    unfold Sec2.sharedShapeP; push_cast at htab hbands ⊢; linarith
  unfold tPreCoreP; push_cast
  have : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  nlinarith

end ImprovedExponents
