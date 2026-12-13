module

public import ImprovedExponents.PrunedEncoding.Counts

@[expose] public section

namespace ImprovedExponents

open Finset ThreeSumApsp

def encWorkP (L m : ℕ) : ℕ := ∑ k ∈ range (L + 1), prefCount k m * 7 ^ (L - k)

theorem encWorkP_le_M_div {L m : ℕ} (h : 10 * m ≤ L) :
    (encWorkP L m : ℝ) ≤ 9 / 2 * (M L m : ℝ) / (1 - rho L m) := by
  have hgeom : ∀ n, ∑ d ∈ range n, ((7 : ℝ) / 9) ^ d = 9 / 2 * (1 - (7 / 9) ^ n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; ring
  have hsum : ∑ k ∈ range (L + 1), ((7 : ℝ) / 9) ^ (L - k) ≤ 9 / 2 := by
    rw [show ∑ k ∈ range (L + 1), ((7 : ℝ) / 9) ^ (L - k) = ∑ d ∈ range (L + 1), ((7 : ℝ) / 9) ^ d by
      rw [← sum_range_reflect (fun d => ((7 : ℝ) / 9) ^ d) (L + 1)]
      exact sum_congr rfl fun _ _ => by simp only [Nat.add_sub_cancel], hgeom]
    have : (0 : ℝ) ≤ (7 / 9) ^ (L + 1) := by positivity
    linarith
  have hle : (encWorkP L m : ℝ) ≤ 9 / 2 * prefCount L m := by
    calc (encWorkP L m : ℝ) = ∑ k ∈ range (L + 1), ((prefCount k m * 7 ^ (L - k) : ℕ) : ℝ) := by
          unfold encWorkP; push_cast; rfl
      _ ≤ ∑ k ∈ range (L + 1), (prefCount L m : ℝ) * ((7 : ℝ) / 9) ^ (L - k) := sum_le_sum fun k hk => by
          have hk' : k ≤ L := Nat.lt_succ_iff.mp (mem_range.mp hk)
          have h' := pow_mul_prefCount_le k (L - k) m; rw [Nat.add_sub_cancel' hk'] at h'
          have h'' : (9 : ℝ) ^ (L - k) * prefCount k m ≤ prefCount L m := by exact_mod_cast h'
          push_cast; rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
          nlinarith [show (0 : ℝ) < 7 ^ (L - k) by positivity]
      _ = prefCount L m * ∑ k ∈ range (L + 1), ((7 : ℝ) / 9) ^ (L - k) := by rw [mul_sum]
      _ ≤ prefCount L m * (9 / 2) := by gcongr
      _ = 9 / 2 * prefCount L m := by ring
  have := prefCount_le_M_div h; rw [mul_div_assoc]; linarith

theorem pow_seven_le_encWorkP (L m : ℕ) : 7 ^ L ≤ encWorkP L m := by
  calc 7 ^ L = prefCount 0 m * 7 ^ (L - 0) := by simp [prefCount, sum_range_succ', Nat.choose_zero_succ]
    _ ≤ encWorkP L m := single_le_sum (f := fun k => prefCount k m * 7 ^ (L - k))
        (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.succ_pos L))

end ImprovedExponents
