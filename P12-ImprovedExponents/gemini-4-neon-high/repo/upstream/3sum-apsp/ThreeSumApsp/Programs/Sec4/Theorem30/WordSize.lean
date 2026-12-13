module

public import ThreeSumApsp.Lang.ToMachine
public import ThreeSumApsp.Programs.Sec4.Theorem30.TimeOfBlock

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec Finset

theorem card_boxes_le (L m t : ℕ) : (boxes L m t).card ≤ 11 ^ L :=
  (card_filter_le _ _).trans_eq <| by rw [card_univ, Fintype.card_fun, show Fintype.card CubeSymbol = 11 from rfl, Fintype.card_fin]

theorem numBands_le (L m N : ℕ) (hmL : m ≤ L) : numBands L m N ≤ N + 1 := by
  have hN : N ≤ bandSize L m * N := Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.sqrt_pos.2 (Nat.choose_pos hmL)) (Nat.one_le_pow _ _ (by norm_num)))
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_add_one]; omega)

theorem N0_le_N {p : Sec2.Par} {t : ℕ} (h : Hyp30 p t) : N0 p.L p.m ≤ p.N := by
  have hmL := h.m_le
  exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg _) (Real.one_le_sqrt.2 (by exact_mod_cast Nat.choose_pos hmL))).trans h.N_ge

structure Below (p : Sec2.Par) (t B : ℕ) : Prop where
  one : 1 ≤ B
  T : 10 ^ p.L ≤ B
  S7 : 7 ^ p.L ≤ B
  L1 : p.L + 1 ≤ B
  tenm : 10 ^ p.m ≤ B
  bx : (boxes p.L p.m t).card ≤ B
  nB : p.nB ≤ B
  N : p.N ≤ B

theorem below {p : Sec2.Par} {t : ℕ} (h : Hyp30 p t) : Below p t ((p.N + 1) ^ 5) := by
  have hmL := h.m_le; have hsq := Theorem30.ten_pow_le p.L p.m p.N h.L_ge (N0_le_N h)
  have hN5 : p.N ^ 5 ≤ (p.N + 1) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have hten : 10 ^ p.L ≤ (10 ^ p.L) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hT : 10 ^ p.L ≤ (p.N + 1) ^ 5 := by omega
  have hN1 : p.N + 1 ≤ (p.N + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
  have h11 : 11 ^ p.L ≤ (10 ^ p.L) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
  exact ⟨by omega, hT, (Nat.pow_le_pow_left (by norm_num) _).trans hT,
    ((Nat.le_self_pow (by norm_num) _).trans (succ_sq_le_ten_pow p.L)).trans hT,
    (Nat.pow_le_pow_right (by norm_num) hmL).trans hT, (card_boxes_le _ _ _).trans (by omega),
    (numBands_le p.L p.m p.N hmL).trans hN1, by omega⟩

theorem top_sub_le_pow {p : Sec2.Par} {t B : ℕ} (h : Hyp30 p t) (hB : Below p t B) (b0 : ℕ) :
    top p t b0 - b0 ≤ 222 * B ^ 4 := by
  obtain ⟨hone, hT, -, hL, -, hbx, hnB, hN⟩ := hB; have hmL := h.m_le
  have hshared := sharedEnd_sub_le p b0 h.L_pos h.m_le; rw [top_sub_eq]
  generalize p.sharedEnd b0 - b0 = E at *; generalize (boxes p.L p.m t).card = bx at *
  generalize p.nB = nB at *; generalize 10 ^ p.L = T at *
  have hNL : p.N * (p.L + 1) ≤ B * B := Nat.mul_le_mul hN hL
  have hnT : nB * T ≤ B * B := Nat.mul_le_mul hnB hT
  have hnn : nB * nB ≤ B * B := Nat.mul_le_mul hnB hnB
  have hLb : p.L * bx ≤ B * B := Nat.mul_le_mul (by omega) hbx
  have htries : nB * nB * (11 * (1 + p.L * bx)) ≤ 11 * (B * B * B) + 11 * B ^ 4 :=
    (Nat.mul_le_mul hnn (by omega : 11 * (1 + p.L * bx) ≤ 11 * (B + B * B))).trans_eq (by ring)
  have hB1 : B ≤ B ^ 4 := by simpa using Nat.pow_le_pow_right hone (show 1 ≤ 4 by omega)
  have hB2 : B * B ≤ B ^ 4 := by rw [show B * B = B ^ 2 by ring]; exact Nat.pow_le_pow_right hone (by omega)
  have hB3 : B * B * B ≤ B ^ 4 := by rw [show B * B * B = B ^ 3 by ring]; exact Nat.pow_le_pow_right hone (by omega)
  omega

end Light.Sec4
