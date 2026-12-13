module

public import PaperStatements

@[expose] public section

namespace ImprovedExponents

open Finset ThreeSumApsp

def prefCount (k m : ℕ) : ℕ := ∑ j ∈ range (m + 1), k.choose j * 9 ^ (k - j)

theorem nine_mul_prefCount_le (k m : ℕ) : 9 * prefCount k m ≤ prefCount (k + 1) m := by
  rw [prefCount, prefCount, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rcases Nat.lt_or_ge k j with hj | hj
  · simp [Nat.choose_eq_zero_of_lt hj]
  · rw [show k + 1 - j = k - j + 1 by omega, pow_succ]
    nlinarith [Nat.mul_le_mul_right (9 ^ (k - j)) (Nat.choose_le_succ k j)]

theorem pow_mul_prefCount_le (k d m : ℕ) : 9 ^ d * prefCount k m ≤ prefCount (k + d) m := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc 9 ^ (d + 1) * prefCount k m = 9 * (9 ^ d * prefCount k m) := by ring
      _ ≤ 9 * prefCount (k + d) m := by gcongr
      _ ≤ prefCount (k + d + 1) m := nine_mul_prefCount_le _ _

theorem prefCount_le_M_div {L m : ℕ} (h : 10 * m ≤ L) :
    (prefCount L m : ℝ) ≤ (M L m : ℝ) / (1 - rho L m) := by
  have haux : ∀ j ≤ m, (L - m + 1 - 9 * m) * prefCount L j ≤
      (L - m + 1) * (L.choose j * 9 ^ (L - j)) := by
    intro j; induction j with
    | zero => intro _; simp only [prefCount, zero_add, range_one, sum_singleton]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    | succ j ih =>
      intro hj
      have hrat : (L - j) * (L.choose j * 9 ^ (L - j)) =
          9 * (j + 1) * (L.choose (j + 1) * 9 ^ (L - (j + 1))) := by
        have h1 : L - j = L - (j + 1) + 1 := by omega
        have h2 := Nat.choose_succ_right_eq L j
        rw [h1, pow_succ, ← h1]
        calc (L - j) * (L.choose j * (9 ^ (L - (j + 1)) * 9))
            = 9 * (L.choose j * (L - j)) * 9 ^ (L - (j + 1)) := by ring
          _ = 9 * (L.choose (j + 1) * (j + 1)) * 9 ^ (L - (j + 1)) := by rw [h2]
          _ = _ := by ring
      have hstep : (L - m + 1) * (L.choose j * 9 ^ (L - j)) ≤
          9 * m * (L.choose (j + 1) * 9 ^ (L - (j + 1))) :=
        (Nat.mul_le_mul_right _ (by omega : L - m + 1 ≤ L - j)).trans <|
          hrat.trans_le (Nat.mul_le_mul_right _ (by omega : 9 * (j + 1) ≤ 9 * m))
      rw [show prefCount L (j + 1) = prefCount L j + L.choose (j + 1) * 9 ^ (L - (j + 1)) from
        sum_range_succ _ _, mul_add]
      exact (Nat.add_le_add_right ((ih (by omega)).trans hstep) _).trans_eq
        (by rw [← add_mul, Nat.add_sub_cancel' (by omega)])
  have hM : M L m = L.choose m * 9 ^ (L - m) := by
    unfold M K N0; rw [← pow_mul, mul_comm (L - m) 2, pow_mul]; norm_num
  have hnat : (L - m + 1 - 9 * m) * prefCount L m ≤ (L - m + 1) * M L m := hM ▸ haux m le_rfl
  have hcast : ((L : ℝ) - m + 1 - 9 * m) * prefCount L m ≤ ((L : ℝ) - m + 1) * M L m := by
    have := (Nat.cast_le (α := ℝ)).mpr hnat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega)] at this
    simpa using this
  have h' : (10 : ℝ) * m ≤ L := by exact_mod_cast h
  have hpos : (0 : ℝ) < (L : ℝ) - m + 1 := by linarith
  rw [show 1 - rho L m = ((L : ℝ) - m + 1 - 9 * m) / ((L : ℝ) - m + 1) by unfold rho; field_simp,
    div_div_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

end ImprovedExponents
