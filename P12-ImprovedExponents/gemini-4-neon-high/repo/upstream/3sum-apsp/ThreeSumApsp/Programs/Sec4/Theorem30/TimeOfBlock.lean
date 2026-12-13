module

public import ThreeSumApsp.Programs.Sec4.Theorem30.Time

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec Finset

theorem succ_sq_le_ten_pow (L : ℕ) : (L + 1) ^ 2 ≤ 10 ^ L := by
  refine (show (L + 1) ^ 2 ≤ 4 ^ L by
    induction L with
    | zero => simp
    | succ L ih =>
      calc (L + 1 + 1) ^ 2 ≤ 4 * (L + 1) ^ 2 := by have : 4 * (L + 1) ^ 2 = (L + 1 + 1) ^ 2 + 3 * L ^ 2 + 4 * L := (by ring); omega
        _ ≤ 4 * 4 ^ L := Nat.mul_le_mul_left _ ih
        _ = 4 ^ (L + 1) := by ring).trans (Nat.pow_le_pow_left (by norm_num) L)

theorem sharedEnd_sub_le (p : Sec2.Par) (b0 : ℕ) (hL1 : 1 ≤ p.L) (hmL : p.m ≤ p.L) :
    p.sharedEnd b0 - b0 ≤ 190 * 10 ^ p.L + 2 * (p.N * (p.L + 1)) + 2 * (p.nB * 10 ^ p.L) := by
  have sq : (p.L + 1) ^ 2 ≤ p.T := succ_sq_le_ten_pow p.L
  have KL : p.K * p.L ≤ p.T := Theorem30.subsets p.L p.m
  have KND : p.K * p.N0 * p.D ≤ p.S7 := Theorem30.K_mul_N0_mul_D_le p.L p.m
  have LS : p.L * p.S7 ≤ 2 * p.T := Theorem30.form_array p.L
  have ST : p.S7 ≤ p.T := Nat.pow_le_pow_left (by norm_num) p.L
  have KKle : p.KK ≤ p.K := Nat.sqrt_le _
  have K1 : 1 ≤ p.K := Nat.choose_pos hmL
  have N1 : 1 ≤ p.N0 := Nat.one_le_pow _ _ (by norm_num)
  have hLo : p.Lo ≤ p.L := Nat.sub_le _ _
  simp only [Sec2.Par.sharedEnd, Sec2.Par.aZS, Sec2.Par.aARR, Sec2.Par.aENCB, Sec2.Par.aENCA,
    Sec2.Par.aDIG4, Sec2.Par.aDIG3, Sec2.Par.aBLOCK, Sec2.Par.aBAND, Sec2.Par.aMASK, Sec2.Par.aPSI,
    Sec2.Par.aPHI, Sec2.Par.aPAS, Sec2.Par.aP10, Sec2.Par.aP7, Sec2.Par.aP4, Sec2.Par.aP3]
  change _ ≤ 190 * p.T + 2 * (p.N * (p.L + 1)) + 2 * (p.nB * p.T)
  have hLT : p.L + 1 ≤ p.T := (Nat.le_self_pow (by norm_num) _).trans sq
  have hDS : p.D ≤ p.S7 := le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos K1 N1)) KND
  have hmask : p.KK * p.L ≤ p.K * p.L := Nat.mul_le_mul_right _ KKle
  have hdig3 : p.N * p.Lo ≤ p.N * p.L := Nat.mul_le_mul_left _ hLo
  have hdig4 : p.D * p.m ≤ p.L * p.S7 := (Nat.mul_le_mul hDS hmL).trans_eq (Nat.mul_comm _ _)
  rw [Nat.mul_add_one p.N p.L]; omega

theorem top_sub_eq (p : Sec2.Par) (t b0 : ℕ) :
    top p t b0 - b0 = (p.sharedEnd b0 - b0) + (3 * p.L + p.m + 2)
      + (1 + p.nB * p.nB * (11 * (1 + p.L * (boxes p.L p.m t).card)) + p.nB * p.nB) := by
  have := base_le_sharedEnd p b0; simp only [top, aTR, aROOTS, aFP, aSS, aBOX, aCUR, aWD, trieCap]; omega

theorem exists_tQueryAt_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Sec2.Par) (t : ℕ), Hyp30 p t →
    (tQueryAt p.L p.m t : ℝ) ≤ C * costQuery p.L p.m t := by
  obtain ⟨C, hC, hcore⟩ := exists_tQueryCore_le
  refine ⟨C + 510, by positivity, fun p t h => ?_⟩
  have := hcore p.L p.m t h.L_pos h.m_le h.t_le; have := cast_L_le_costQuery p.L p.m t
  have : (1 : ℝ) ≤ p.L := by exact_mod_cast h.L_pos
  unfold tQueryAt tOutDigits; push_cast; linarith

end Light.Sec4
