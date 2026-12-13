module

public import QPBT.Combining.ErrorBounds
public import QPBT.Combining.PassingError
public import QPBT.Combining.DirectLowDegree.Transport.Error

@[expose] public section

namespace MIPStarRE.QPBT

theorem exists_direct_passing_polynomial_bound (pointError : ℝ → ℝ)
    (hpoint : IsPolyErr pointError) (lineError : ℝ → ℝ → ℝ)
    (hline : IsPolyErr₂ lineError) (C : ℝ) (hC : 0 ≤ C) :
    ∃ passingError : ℝ → ℝ → ℝ, IsPolyErr₂ passingError ∧
      ∀ error ratio dimension : ℝ, 0 ≤ error → 0 ≤ ratio → 1 ≤ dimension →
        min 1 (directPassingErrorEnvelope
          (pointError error + C * dimension * lineError error ratio) ratio) ≤
            dimension * passingError error ratio := by
  obtain ⟨A, p, hA, hp, hpoint⟩ := hpoint
  obtain ⟨B, r, s, hB, hr, hs, hline⟩ := hline
  let t := min p r; let u := min s 2; let K := A + C * B; let D := 3 * (Real.sqrt K + 1) + 1
  have ht : 0 < t := lt_min hp hr
  have hu : 0 < u := lt_min hs (by norm_num)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hD : 1 ≤ D := by dsimp [D]; nlinarith [Real.sqrt_nonneg K]
  refine ⟨fun e y => D * (e ^ (t / 2) + y ^ (u / 2)),
    ⟨D, t / 2, u / 2, hD, by positivity, by positivity, fun _ _ _ _ => ⟨by positivity, le_rfl⟩⟩,
    fun e y d he hy hd => ?_⟩
  have he2 : 0 ≤ e ^ (t / 2) := Real.rpow_nonneg he _
  have hy2 : 0 ≤ y ^ (u / 2) := Real.rpow_nonneg hy _
  by_cases h1 : e ≤ 1 ∧ y ≤ 1
  · rcases h1 with ⟨he1, hy1⟩
    have hpb : pointError e ≤ A * e ^ t := (hpoint e he).2.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge' he he1 ht.le (min_le_left _ _)) (by linarith))
    have hlb : lineError e y ≤ B * (e ^ t + y ^ u) := (hline e y he hy).2.trans
      (mul_le_mul_of_nonneg_left (add_le_add
        (Real.rpow_le_rpow_of_exponent_ge' he he1 ht.le (min_le_right _ _))
        (Real.rpow_le_rpow_of_exponent_ge' hy hy1 hu.le (min_le_left _ _))) (by linarith))
    have hsum : pointError e + C * d * lineError e y ≤ d * K * (e ^ t + y ^ u) := by
      have := le_mul_of_one_le_left (show 0 ≤ A * e ^ t by positivity) hd
      have := mul_le_mul_of_nonneg_left hlb (mul_nonneg hC (by linarith : 0 ≤ d))
      dsimp [K]; nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ d) (by linarith : 0 ≤ A)) (Real.rpow_nonneg hy u)]
    have hrt : Real.sqrt (e ^ t + y ^ u) ≤ e ^ (t / 2) + y ^ (u / 2) :=
      (Real.sqrt_le_left (add_nonneg he2 hy2)).mpr (by
        have e1 : (e ^ (t / 2)) ^ 2 = e ^ t := by rw [← Real.rpow_natCast, ← Real.rpow_mul he]; congr 1; ring
        have e2 : (y ^ (u / 2)) ^ 2 = y ^ u := by rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; congr 1; ring
        nlinarith [mul_nonneg he2 hy2])
    have hrootDim : Real.sqrt d ≤ d := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
    have hroot : Real.sqrt (pointError e + C * d * lineError e y) ≤ d * Real.sqrt K * (e ^ (t / 2) + y ^ (u / 2)) :=
      calc _ ≤ Real.sqrt (d * K * (e ^ t + y ^ u)) := Real.sqrt_le_sqrt hsum
        _ = Real.sqrt d * Real.sqrt K * Real.sqrt (e ^ t + y ^ u) := by
            rw [Real.sqrt_mul (mul_nonneg (by linarith) hK), Real.sqrt_mul (by linarith)]
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hrootDim (Real.sqrt_nonneg K)) hrt
            (Real.sqrt_nonneg _) (mul_nonneg (by linarith) (Real.sqrt_nonneg K))
    have hyd : y ≤ d * y ^ (u / 2) := (show y ≤ y ^ (u / 2) by
      simpa using Real.rpow_le_rpow_of_exponent_ge' hy hy1 (by positivity) (show u / 2 ≤ 1 by have := min_le_right s 2; linarith)).trans
      (le_mul_of_one_le_left hy2 hd)
    refine (min_le_right _ _).trans ?_
    dsimp [directPassingErrorEnvelope, D]; nlinarith [mul_nonneg (by linarith : 0 ≤ d) he2, mul_nonneg (by linarith : 0 ≤ d) hy2]
  · refine (min_le_left _ _).trans (one_le_mul_of_one_le_of_one_le hd (one_le_mul_of_one_le_of_one_le hD ?_))
    rcases not_and_or.mp h1 with h | h
    · linarith [Real.one_le_rpow (le_of_not_ge h) (by positivity : 0 ≤ t / 2)]
    · linarith [Real.one_le_rpow (le_of_not_ge h) (by positivity : 0 ≤ u / 2)]

theorem exists_direct_global_pair_error_bound (pointError : ℝ → ℝ)
    (hpoint : IsPolyErr pointError) (lineError : ℝ → ℝ → ℝ)
    (hline : IsPolyErr₂ lineError)
    (C a b scale : ℝ) (hC : 0 ≤ C) (ha : 1 ≤ a)
    (hb : 0 < b) (hbOne : b ≤ 1) (hscale : 0 ≤ scale) :
    ∃ A B : ℝ, 1 < A ∧ 0 < B ∧ B < 1 ∧
      ∀ (P : AdmissibleParams) (error : ℝ), 0 ≤ error →
        min 1 (scale *
          (deltaLd a b
            (directPassingErrorEnvelope
              (pointError error + C * (P.m : ℝ) *
                lineError error ((P.m * P.d : ℕ) / (P.q : ℝ)))
              ((P.m * P.d : ℕ) / (P.q : ℝ)) + error)
            P.q (2 * P.m + 2) P.d 1 + Real.sqrt (pointError error) +
              ((P.m * P.d : ℕ) / (P.q : ℝ)))) ≤
          deltaQld A B error P.m P.d P.q := by
  obtain ⟨passingError, hpassing, hpass⟩ :=
    exists_direct_passing_polynomial_bound pointError hpoint lineError hline C hC
  obtain ⟨A, B, hA, hB, hBOne, habs⟩ :=
    exists_global_pair_error_bound pointError hpoint passingError hpassing
      1 a b (scale + 1) (by norm_num) ha hb hbOne (by linarith)
  refine ⟨A, B, hA, hB, hBOne, fun P e he => ?_⟩
  let r : ℝ := ((P.m * P.d : ℕ) : ℝ) / P.q
  let p := directPassingErrorEnvelope (pointError e + C * (P.m : ℝ) * lineError e r) r
  have hp0 : 0 ≤ p := by dsimp [p, directPassingErrorEnvelope]; positivity
  have hcap : min 1 ((scale + 1) * (deltaLd a b (min 1 p + e) P.q (2 * P.m + 2) P.d 1 +
      Real.sqrt (pointError e) + r)) ≤ deltaQld A B e P.m P.d P.q := by
    refine le_trans ?_ (habs P e he)
    refine min_le_min_left 1 (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ le_rfl) le_rfl) (by linarith))
    unfold deltaLd; simp only [Real.rpow_eq_pow]
    refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ le_rfl) le_rfl) (by positivity)
    refine Real.rpow_le_rpow (add_nonneg (le_min zero_le_one hp0) he) ?_ hb.le
    simpa only [one_mul] using add_le_add (hpass e r P.m he (by dsimp [r]; positivity) (by exact_mod_cast P.one_le_m)) le_rfl
  change min 1 (scale * (deltaLd a b (p + e) P.q (2 * P.m + 2) P.d 1 + Real.sqrt (pointError e) + r)) ≤ _
  by_cases hs : p ≤ 1
  · rw [min_eq_right hs] at hcap
    refine (min_le_min_left 1 (mul_le_mul_of_nonneg_right (by linarith) ?_)).trans hcap
    unfold deltaLd
    exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (add_nonneg (add_nonneg (Real.rpow_nonneg (add_nonneg hp0 he) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (Real.rpow_nonneg (by norm_num) _))) (Real.sqrt_nonneg _)) (by dsimp [r]; positivity)
  · rw [min_eq_left (le_of_not_ge hs)] at hcap
    have hld := one_le_deltaLd_of_one_le_error (q := P.q) ha hb.le (show 1 ≤ 1 + e by linarith) (by omega : 1 ≤ 2 * P.m + 2) P.hd le_rfl
    have hsum : 1 ≤ deltaLd a b (1 + e) P.q (2 * P.m + 2) P.d 1 + Real.sqrt (pointError e) + r := by
      dsimp [r]; linarith [Real.sqrt_nonneg (pointError e), show (0 : ℝ) ≤ ((P.m * P.d : ℕ) : ℝ) / P.q by positivity]
    rw [min_eq_left (one_le_mul_of_one_le_of_one_le (by linarith) hsum)] at hcap
    exact (min_le_left _ _).trans hcap

end MIPStarRE.QPBT
