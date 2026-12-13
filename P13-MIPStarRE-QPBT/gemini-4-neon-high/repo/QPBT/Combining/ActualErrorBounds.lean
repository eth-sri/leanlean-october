module

public import QPBT.Combining.DirectPassingErrorBounds
public import QPBT.Combining.ExplicitScalarBounds
public import QPBT.Combining.RootErrorBounds

@[expose] public section

namespace MIPStarRE.QPBT

theorem actual_rounding_error_le_root {delta point ratio t : ℝ}
    (hd : 0 ≤ delta) (hp : 0 ≤ point)
    (hdt : delta ≤ t) (hpt : Real.sqrt point ≤ t) (hrt : ratio ≤ t) :
    min 1 (32 * delta + 32 * Real.sqrt (220 * delta ^ (1 / 4 : ℝ)) +
      64 * Real.sqrt (2 * delta) + 64 * point + 30 * ratio) ≤
      1024 * Real.sqrt (Real.sqrt (Real.sqrt (min 1 t))) := by
  have ht : 0 ≤ t := hd.trans hdt
  by_cases ht1 : t ≤ 1
  · rw [min_eq_right ht1]
    have hsq : Real.sqrt (t ^ (1 / 4 : ℝ)) = t ^ (1 / 8 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht]; norm_num
    have hroot : Real.sqrt (Real.sqrt (Real.sqrt t)) = t ^ (1 / 8 : ℝ) := by
      simp only [Real.sqrt_eq_rpow]; rw [← Real.rpow_mul ht, ← Real.rpow_mul ht]; norm_num
    have h18 : t ≤ t ^ (1 / 8 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' ht ht1 (by norm_num) (by norm_num : (1 / 8 : ℝ) ≤ 1)
    have h14 : t ≤ t ^ (1 / 4 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' ht ht1 (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 1)
    have hr1 : Real.sqrt (220 * delta ^ (1 / 4 : ℝ)) ≤ 15 * t ^ (1 / 8 : ℝ) :=
      calc _ ≤ Real.sqrt (225 * t ^ (1 / 4 : ℝ)) := Real.sqrt_le_sqrt
            (mul_le_mul (by norm_num) (Real.rpow_le_rpow hd hdt (by norm_num)) (Real.rpow_nonneg hd _) (by norm_num))
        _ = _ := by rw [Real.sqrt_mul (by norm_num), hsq]; norm_num
    have hr2 : Real.sqrt (2 * delta) ≤ 2 * t ^ (1 / 8 : ℝ) :=
      calc _ ≤ Real.sqrt (4 * t ^ (1 / 4 : ℝ)) := Real.sqrt_le_sqrt (by nlinarith [Real.rpow_nonneg ht (1 / 4 : ℝ)])
        _ = _ := by rw [Real.sqrt_mul (by norm_num), hsq]; norm_num
    have hpt' : point ≤ t := by nlinarith [Real.sq_sqrt hp, Real.sqrt_nonneg point]
    rw [hroot]; exact (min_le_right _ _).trans (by nlinarith [Real.rpow_nonneg ht (1 / 8 : ℝ)])
  · rw [min_eq_left (le_of_not_ge ht1)]; norm_num

theorem scale_deltaQld_le {P : AdmissibleParams} {a b epsilon K : ℝ}
    (ha : 1 ≤ a) (he : 0 ≤ epsilon) (hK : 1 ≤ K) :
    K * deltaQld a b epsilon P.m P.d P.q ≤ deltaQld (K * a) b epsilon P.m P.d P.q := by
  have hmd : (1 : ℝ) ≤ ((P.m * P.d : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.mul_pos P.one_le_m P.hd)
  unfold deltaQld; simp only [Real.rpow_eq_pow]; rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hmd (le_mul_of_one_le_left (by linarith) hK)) (by positivity)) (by positivity)

theorem exists_actual_rounded_global_pair_error_bound (pointError : ℝ → ℝ)
    (hpoint : IsPolyErr pointError) (lineError : ℝ → ℝ → ℝ)
    (hline : IsPolyErr₂ lineError) (C a b : ℝ) (hC : 0 ≤ C)
    (ha : 1 ≤ a) (hb : 0 < b) (hb1 : b ≤ 1) :
    ∃ A B : ℝ, 1 < A ∧ 0 < B ∧ B < 1 ∧
      ∀ (P : AdmissibleParams) (epsilon : ℝ), 0 ≤ epsilon →
        let delta := deltaLd a b
          (directPassingErrorEnvelope
            (pointError epsilon + C * (P.m : ℝ) *
              lineError epsilon ((P.m * P.d : ℕ) / (P.q : ℝ)))
            ((P.m * P.d : ℕ) / (P.q : ℝ))) P.q (2 * P.m + 2) P.d 1
        let eta := delta + Real.sqrt (220 * delta ^ (1 / 4 : ℝ)) +
          2 * Real.sqrt (2 * delta)
        min 1 (8 * (4 * eta + 8 * pointError epsilon) +
          (((12 * P.m * P.d + 4 * P.d + 14 : ℕ) : ℝ) / P.q)) ≤
          deltaQld A B epsilon P.m P.d P.q := by
  obtain ⟨A, B, hA, hB, hB1, hbound⟩ :=
    exists_direct_global_pair_error_bound pointError hpoint lineError hline C a b 1 hC ha hb hb1 (by norm_num)
  refine ⟨1024 * A, B / 2 / 2 / 2, by linarith, by positivity, by linarith, ?_⟩
  intro P e he delta eta
  let r : ℝ := ((P.m * P.d : ℕ) : ℝ) / P.q
  let p := directPassingErrorEnvelope (pointError e + C * (P.m : ℝ) * lineError e r) r
  let t := deltaLd a b (p + e) P.q (2 * P.m + 2) P.d 1 + Real.sqrt (pointError e) + r
  have hp : 0 ≤ pointError e := by obtain ⟨_, _, _, _, h⟩ := hpoint; exact (h e he).1
  have hp0 : 0 ≤ p := by dsimp [p, directPassingErrorEnvelope]; positivity
  have hds : delta ≤ deltaLd a b (p + e) P.q (2 * P.m + 2) P.d 1 := by
    change deltaLd a b p P.q (2 * P.m + 2) P.d 1 ≤ _
    unfold deltaLd; simp only [Real.rpow_eq_pow]
    refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (Real.rpow_le_rpow hp0 (by linarith) hb.le) le_rfl) le_rfl) (by positivity)
  have hrat : (((12 * P.m * P.d + 4 * P.d + 14 : ℕ) : ℝ) / P.q) ≤ 30 * r := by
    have hm : (1 : ℝ) ≤ P.m := by exact_mod_cast P.one_le_m
    have hd : (1 : ℝ) ≤ P.d := by exact_mod_cast P.hd
    dsimp [r]; rw [← mul_div_assoc]; apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _); push_cast; nlinarith
  have hroot := (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt
      (show min 1 t ≤ deltaQld A B e P.m P.d P.q by simpa only [one_mul] using hbound P e he)))).trans
    ((Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (sqrt_deltaQld_le (P := P) hA.le he))).trans
      ((Real.sqrt_le_sqrt (sqrt_deltaQld_le (P := P) (b := B / 2) hA.le he)).trans
        (sqrt_deltaQld_le (P := P) (b := B / 2 / 2) hA.le he)))
  have hs0 : 0 ≤ deltaLd a b (p + e) P.q (2 * P.m + 2) P.d 1 := by
    unfold deltaLd; simp only [Real.rpow_eq_pow]; positivity
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hd0 : 0 ≤ delta := by
    change 0 ≤ deltaLd a b p P.q (2 * P.m + 2) P.d 1; unfold deltaLd; simp only [Real.rpow_eq_pow]; positivity
  refine (min_le_min_left 1 (show 8 * (4 * eta + 8 * pointError e) + _ ≤
      32 * delta + 32 * Real.sqrt (220 * delta ^ (1 / 4 : ℝ)) + 64 * Real.sqrt (2 * delta) +
      64 * pointError e + 30 * r by dsimp [eta]; linarith)).trans
    ((actual_rounding_error_le_root hd0 hp (by dsimp only [t]; linarith [Real.sqrt_nonneg (pointError e)])
      (by dsimp only [t]; linarith) (by dsimp only [t]; linarith [Real.sqrt_nonneg (pointError e)])).trans
      ((mul_le_mul_of_nonneg_left hroot (by norm_num)).trans
        (scale_deltaQld_le hA.le he (by norm_num : (1 : ℝ) ≤ 1024))))

end MIPStarRE.QPBT
