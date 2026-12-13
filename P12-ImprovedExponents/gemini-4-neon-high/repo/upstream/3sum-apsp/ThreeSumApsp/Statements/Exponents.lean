module

public import PaperStatements
public import ThreeSumApsp.Machine.Steps

public section

namespace ThreeSumApsp.WordRam

theorem SolvedInTime.endStatement {Q : EndStatement.Problem} {a : ℝ} (h : SolvedInTime Q a 0)
    {r : ℚ} (hr : (r : ℝ) = a) (hr0 : 0 ≤ r) : Q.SolvedInTime r := by
  subst hr; intro κ
  obtain ⟨P, b, C, hsolves⟩ := h κ
  let sb (n : ℕ) : ℕ := ⌈C * ((n : ℝ) ^ (r : ℝ) + 1)⌉₊
  refine ⟨P, b, sb, ⟨⌈(2 * |C| + 1) ^ r.den⌉₊, fun n hn => ?_⟩, fun n x hx W hW => ?_⟩
  · have hrpow : (0 : ℝ) ≤ (n : ℝ) ^ (r : ℝ) := by positivity
    have hone : (1 : ℝ) ≤ (n : ℝ) ^ (r : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by exact_mod_cast hr0)
    have hceil : (sb n : ℝ) < |C| * ((n : ℝ) ^ (r : ℝ) + 1) + 1 :=
      (Nat.cast_le.2 (Nat.ceil_le_ceil (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))).trans_lt
        (Nat.ceil_lt_add_one (by positivity))
    have hle : (sb n : ℝ) ≤ (2 * |C| + 1) * (n : ℝ) ^ (r : ℝ) := by
      nlinarith [mul_nonneg (abs_nonneg C) (sub_nonneg.2 hone)]
    have hnum : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg (Rat.num_nonneg.2 hr0))
    have hden : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
    have hpow : ((n : ℝ) ^ (r : ℝ)) ^ r.den = (n : ℝ) ^ r.num.toNat := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n),
        show (r : ℝ) * (r.den : ℝ) = ((r.num.toNat : ℕ) : ℝ) by rw [Rat.cast_def, hnum]; field_simp,
        Real.rpow_natCast]
    have hreal : (sb n : ℝ) ^ r.den ≤ (⌈(2 * |C| + 1) ^ r.den⌉₊ : ℝ) * (n : ℝ) ^ r.num.toNat :=
      calc (sb n : ℝ) ^ r.den
          ≤ ((2 * |C| + 1) * (n : ℝ) ^ (r : ℝ)) ^ r.den := pow_le_pow_left₀ (by positivity) hle _
        _ = (2 * |C| + 1) ^ r.den * (n : ℝ) ^ r.num.toNat := by rw [mul_pow, hpow]
        _ ≤ (⌈(2 * |C| + 1) ^ r.den⌉₊ : ℝ) * (n : ℝ) ^ r.num.toNat :=
            mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
    exact_mod_cast hreal
  · obtain ⟨t, ht, v, c, hrun, hans⟩ := hsolves n x hx W hW
    simp only [pow_zero, mul_one] at ht
    exact ⟨v, c, WordRam.exec_mono (c := ⟨0, _⟩) hrun (by exact_mod_cast ht.trans (Nat.le_ceil _)), hans⟩

end ThreeSumApsp.WordRam
