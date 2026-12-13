module

public import QPBT.Test.SoundnessDefs

@[expose] public section

namespace MIPStarRE.QPBT

theorem sqrt_deltaQld_le {P : AdmissibleParams} {a b epsilon : ℝ}
    (ha : 1 ≤ a) (hepsilon : 0 ≤ epsilon) :
    Real.sqrt (deltaQld a b epsilon P.m P.d P.q) ≤
      deltaQld a (b / 2) epsilon P.m P.d P.q := by
  let N : ℝ := ((P.m * P.d : ℕ) : ℝ)
  have hN : 1 ≤ N := Nat.one_le_cast.mpr (Nat.mul_pos P.one_le_m P.hd)
  have hpre : 1 ≤ a * N ^ a := one_le_mul_of_one_le_of_one_le ha (Real.one_le_rpow hN (by linarith))
  have hrate : (epsilon ^ b + (P.q : ℝ) ^ (-b) + (2 : ℝ) ^ (-(b * N))) ^ (1 / 2 : ℝ) ≤
      epsilon ^ (b / 2) + (P.q : ℝ) ^ (-(b / 2)) + (2 : ℝ) ^ (-((b / 2) * N)) := by
    have h := (Real.rpow_add_le_add_rpow (add_nonneg (Real.rpow_nonneg hepsilon b)
        (Real.rpow_nonneg (Nat.cast_nonneg P.q) (-b)))
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(b * N)))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans
      (add_le_add (Real.rpow_add_le_add_rpow (Real.rpow_nonneg hepsilon b)
        (Real.rpow_nonneg (Nat.cast_nonneg P.q) (-b))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)) le_rfl)
    rw [← Real.rpow_mul hepsilon, ← Real.rpow_mul (Nat.cast_nonneg P.q), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
    simpa only [div_eq_mul_inv, one_mul, neg_mul, mul_assoc, mul_comm, mul_left_comm] using h
  unfold deltaQld; simp only [Real.rpow_eq_pow, Real.sqrt_eq_rpow]
  change (a * N ^ a * (epsilon ^ b + (P.q : ℝ) ^ (-b) + (2 : ℝ) ^ (-(b * N)))) ^ (1 / 2 : ℝ) ≤ _
  rw [Real.mul_rpow (by linarith) (by positivity)]
  exact mul_le_mul (Real.rpow_le_self_of_one_le hpre (by norm_num)) hrate (by positivity) (by linarith)

end MIPStarRE.QPBT
