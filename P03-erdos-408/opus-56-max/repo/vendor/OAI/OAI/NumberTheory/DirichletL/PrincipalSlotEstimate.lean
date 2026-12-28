module

public import OAI.NumberTheory.DirichletL.Detector.EulerRegion

@[expose] public noncomputable section

namespace OAI

open Complex

open scoped Classical

namespace SevenEighths.PrincipalSlotEstimate

open ProbeEuler ProbeLocal

section
variable (Q : ℝ) (A η s : ℂ)

def principalMarked  :=
  markedFactor (coordR Q A s (1 / 6)) (coordV Q (1 / 6)) Q ⁻¹
    (coordK Q η s 1) (-coordD Q η 1 s + coordW Q 1 1 * coordR Q A s (1 / 6)) 1

def principalReplacement  :=
  compensatedReplacement (coordV Q (1 / 6)) (coordW Q 1 1) (coordD Q η 1 s)
    (principalMarked Q A η s) (star η * Q ^ s) (Q ^ (-1 : ℂ))

def principalSlot  :=
  principalReplacement Q A η s / unramifiedClosed Q A η 1 s 1 (1 / 6)

end

section
variable {Q : ℝ} {A η s : ℂ} (hQ : 480 ≤ Q) (hA : ‖A‖ ≤ 1) (hη : ‖η‖ ≤ 1) (hs : 7 / 8 ≤ s.re)
include hQ hA hη hs

theorem principal_correction_lower_bound :
    1 / 2 ≤ ‖unramifiedClosed Q A η 1 s 1 (1 / 6)‖ := by
  have hn := norm_sub_norm_le 1 (unramifiedClosed Q A η 1 s 1 (1 / 6))
  rw [norm_one, norm_sub_rev] at hn
  linarith [show ‖unramifiedClosed Q A η 1 s 1 (1 / 6) - 1‖ ≤ 1 / 2 by
      have hQ1 : 1 ≤ Q := by linarith
      calc
        _ ≤ _ := unramifiedClosed_second_region_bound Q A η 1 s 1 (1 / 6)
              (by linarith) hA hη (by simp) hs (by norm_num) (by norm_num)
        _ ≤ 240 * Q ^ (-1) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)) (by norm_num)
        _ ≤ _ := by
          rw [Real.rpow_neg_one, ← div_eq_mul_inv]
          exact (div_le_iff₀ (by linarith)).mpr (by linarith)]

theorem principal_correction_ne_zero :
    unramifiedClosed Q A η 1 s 1 (1 / 6) ≠ 0 := by
  apply norm_pos_iff.mp
  grind [principal_correction_lower_bound]

end

theorem unit_phase_inverse (η : ℂ) (hη : ‖η‖ = 1) : star η * η = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hη]
  norm_num

section
variable {Q : ℝ}

theorem principal_coord_cancellation (hQ : 0 < Q) (η s) (hη : ‖η‖ = 1) :
    star η * Q ^ s * coordD Q η 1 s = 1 := by
  unfold coordD
  simp only [star_one, mul_one]
  calc
    _ = star η * η * (Q ^ s * Q ^ (-s)) := by ring
    _ = 1 := by rw [unit_phase_inverse η hη, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hQ.ne')]; simp

theorem principal_V : coordV Q (1 / 6) = (Q : ℂ)⁻¹ := by
  norm_num [coordV, Complex.cpow_neg_one]

theorem principal_B_norm (hQ : 0 < Q) (η s : ℂ) (hη : ‖η‖ = 1) :
    ‖star η * (Q : ℂ) ^ s‖ = Q ^ s.re := by
  rw [norm_mul, norm_star, hη, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hQ]

end

theorem compensated_unit_error_bound (V W D P B q) (T)
    (_hT : 0 ≤ T) (hV : ‖V‖ ≤ 1 / 2) (hW : ‖W‖ ≤ 1)
    (hD : ‖D‖ ≤ 1 / 2) (hq : ‖q‖ ≤ 1)
    (hVT : ‖V‖ ≤ T) (hDT : ‖D‖ ≤ T)
    (hE : ‖P + D‖ ≤ 28 * T) (hBE : ‖B‖ * ‖P + D‖ ≤ 28 * T)
    (hBD : B * D = 1) (hWq : W = q) :
    ‖compensatedReplacement V W D P B q + continuedCorrection V W D P‖ ≤ 720 * T := by
  have h1V : ‖1 - V‖ ≤ 2 := by
    have := norm_sub_le 1 V
    simp only [norm_one] at this
    linarith
  have h1W : ‖1 - W‖ ≤ 2 := by
    have := norm_sub_le 1 W
    simp only [norm_one] at this
    linarith
  have h1q : ‖1 - q‖ ≤ 2 := by
    grind
  have hiV := inv_one_sub_norm_le_two V hV
  have hiD := inv_one_sub_norm_le_two D hD
  have hfac : ‖(1 - V) * (1 - W) / (1 - D)‖ ≤ 8 := by
    rw [div_eq_mul_inv, norm_mul, norm_mul]
    calc
      _ ≤ (2 : ℝ) * 2 * 2 := by gcongr
      _ = 8 := by norm_num
  have hleft : ‖(1 - q) * (V / (1 - V) - D)‖ ≤ 6 * T := by
    calc
      _ = _ := norm_mul _ _
      _ ≤ 2 * (‖V‖ * 2 + ‖D‖) := by
        gcongr
        calc
          _ ≤ _ := norm_sub_le _ _
          _ ≤ _ := by rw [div_eq_mul_inv, norm_mul]; gcongr
      _ ≤ 6 * T := by linarith
  have hright : ‖(B + 1 - q) * (P + D)‖ ≤ 84 * T := by
    calc
      _ = _ := norm_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (show ‖B + 1 - q‖ ≤ ‖B‖ + 2 by
          calc
            _ = ‖B + (1 - q)‖ := by ring
            _ ≤ ‖B‖ + ‖1 - q‖ := norm_add_le _ _
            _ ≤ _ := by linarith) (norm_nonneg _)
      _ ≤ 84 * T := by nlinarith
  have hid := continued_normalized_cancellation V W D P B q 1
    (one_sub_ne_zero_of_norm_le_half V hV) (one_sub_ne_zero_of_norm_le_half D hD)
    hBD (by simpa using hWq)
  simp only [mul_one] at hid
  rw [hid, norm_mul]
  calc
    _ ≤ 8 * (‖(1 - q) * (V / (1 - V) - D)‖ + ‖(B + 1 - q) * (P + D)‖) := by
      gcongr
      exact norm_add_le _ _
    _ ≤ _ := by linarith

theorem principal_slot_error {Q } {A η s }
    (hQ : 480 ≤ Q) (hA : ‖A‖ ≤ 1) (hη : ‖η‖ = 1) (hs : 7 / 8 ≤ s.re) :
    ‖principalSlot Q A η s + 1‖ ≤ 1440 * Q ^ (-(7 / 8 : ℝ)) := by
  have hn := principal_correction_ne_zero hQ hA hη.le hs
  rw [show principalSlot Q A η s + 1 = (principalReplacement Q A η s + unramifiedClosed Q A η 1 s 1 (1 / 6)) * (unramifiedClosed Q A η 1 s 1 (1 / 6))⁻¹ by
      unfold principalSlot
      field_simp, norm_mul]
  calc
    _ ≤ _ := mul_le_mul (by
        have hQ0 : 0 < Q := by linarith
        have hQ1 : 1 ≤ Q := by linarith
        have hQ4 : 4 ≤ Q := by linarith
        have hV : ‖coordV Q (1 / 6)‖ = Q ^ (-1 : ℝ) := by
          rw [coordV_norm Q hQ0]; norm_num
        have hVhalf : ‖coordV Q (1 / 6)‖ ≤ 1 / 2 := by
          rw [hV]; exact rpow_le_half Q (-1) hQ4 (by norm_num)
        have hD := coordD_norm_le Q hQ0 η 1 s hη.le (by simp)
        have hDhalf := hD.trans (rpow_le_half Q (-s.re) hQ4 (by linarith))
        have hWq : coordW Q 1 1 = (Q : ℂ) ^ (-1 : ℂ) := by simp [coordW]
        have hq : ‖(Q : ℂ) ^ (-1 : ℂ)‖ ≤ 1 := by
          rw [Complex.cpow_neg_one, ← principal_V]; linarith
        have hW : ‖coordW Q 1 1‖ ≤ 1 := by grind
        have hE := show ‖principalMarked Q A η s + coordD Q η 1 s‖ ≤ 28 * Q ^ (-(7 / 8 : ℝ)) ∧ ‖star η * (Q : ℂ) ^ s‖ * ‖principalMarked Q A η s + coordD Q η 1 s‖ ≤ 28 * Q ^ (-(7 / 8 : ℝ)) by
            have hQ0 : 0 < Q := by linarith
            have hQ1 : 1 ≤ Q := by linarith
            have hQ4 : 4 ≤ Q := by linarith
            have hpow (x y : ℝ) (h : x ≤ y) : Q ^ x ≤ Q ^ y :=
              Real.rpow_le_rpow_of_exponent_le hQ1 h
            have hV : ‖coordV Q (1 / 6)‖ = Q ^ (-1 : ℝ) := by
              rw [coordV_norm Q hQ0]; norm_num
            have hR : ‖coordR Q A s (1 / 6)‖ ≤ Q ^ (3 - 6 * s.re) := by
              convert coordR_norm_le Q hQ0 A s (1 / 6) hA using 1
              norm_num
              congr 1
              ring
            have hD : ‖coordD Q η 1 s‖ ≤ Q ^ (-s.re) :=
              coordD_norm_le Q hQ0 η 1 s hη.le (by simp)
            have hK : ‖coordK Q η s 1‖ ≤ Q ^ (-s.re) := by
              convert coordK_norm_le Q hQ1 η s 1 hη.le using 1
              norm_num
            have hB := principal_B_norm hQ0 η s hη
            have hVhalf : ‖coordV Q (1 / 6)‖ ≤ 1 / 2 := by
              rw [hV]; exact rpow_le_half Q (-1) hQ4 (by norm_num)
            have hq : ‖(Q : ℂ)⁻¹‖ ≤ 1 := by
              rw [← principal_V]; linarith
            have hE := unramified_marked_error_bound (coordR Q A s (1 / 6))
              (coordV Q (1 / 6)) Q⁻¹ (coordK Q η s 1) (coordW Q 1 1)
              (coordD Q η 1 s) (hR.trans (rpow_le_half Q (3 - 6 * s.re) hQ4 (by linarith))) hVhalf hq (hD.trans (rpow_le_half Q (-s.re) hQ4 (by linarith)))
            change ‖principalMarked Q A η s + coordD Q η 1 s‖ ≤ _ at hE
            have hRT : ‖coordR Q A s (1 / 6)‖ ≤ Q ^ (-(7 / 8 : ℝ)) :=
              hR.trans (hpow _ _ (by linarith))
            have hKV : ‖coordK Q η s 1‖ * ‖coordV Q (1 / 6)‖ ≤ Q ^ (-(7 / 8 : ℝ)) := by
              calc
                _ ≤ Q ^ (-s.re) * Q ^ (-1 : ℝ) := by rw [hV]; gcongr
                _ = Q ^ (-s.re - 1) := by rw [← Real.rpow_add hQ0]; congr 1
                _ ≤ _ := hpow _ _ (by linarith)
            have hBR : ‖star η * (Q : ℂ) ^ s‖ * ‖coordR Q A s (1 / 6)‖ ≤
                Q ^ (-(7 / 8 : ℝ)) := by
              calc
                _ ≤ Q ^ s.re * Q ^ (3 - 6 * s.re) := by rw [hB]; gcongr
                _ = Q ^ (3 - 5 * s.re) := by rw [← Real.rpow_add hQ0]; ring
                _ ≤ _ := hpow _ _ (by linarith)
            have hBKV : ‖star η * (Q : ℂ) ^ s‖ *
                (‖coordK Q η s 1‖ * ‖coordV Q (1 / 6)‖) ≤ Q ^ (-(7 / 8 : ℝ)) := by
              calc
                _ ≤ Q ^ s.re * (Q ^ (-s.re) * Q ^ (-1 : ℝ)) := by rw [hB, hV]; gcongr
                _ = Q ^ (-1 : ℝ) := by rw [← mul_assoc, ← Real.rpow_add hQ0]; simp
                _ ≤ _ := hpow _ _ (by norm_num)
            have hE' : ‖principalMarked Q A η s + coordD Q η 1 s‖ ≤
                24 * ‖coordR Q A s (1 / 6)‖ + 4 * (‖coordK Q η s 1‖ * ‖coordV Q (1 / 6)‖) := by
              apply hE.trans
              nlinarith [mul_le_mul_of_nonneg_left (by
                  have h := coordW_norm_le Q hQ0 (1 : ℂ) 1 (by simp)
                  norm_num at h
                  exact h.trans (by simpa using hpow _ 0 (by norm_num))) (norm_nonneg (coordR Q A s (1 / 6)))]
            constructor
            · linarith
            · nlinarith [mul_le_mul_of_nonneg_left hE' (norm_nonneg (star η * (Q : ℂ) ^ s))]
        exact compensated_unit_error_bound _ _ _ _ _ _ _ (Real.rpow_nonneg hQ0.le _)
          hVhalf hW hDhalf hq (show ‖coordV Q (1 / 6)‖ ≤ Q ^ (-(7 / 8 : ℝ)) by
              rw [hV]
              exact Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)) (hD.trans (Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith))) hE.1 hE.2
          (principal_coord_cancellation hQ0 η s hη) hWq) (show ‖(unramifiedClosed Q A η 1 s 1 (1 / 6))⁻¹‖ ≤ 2 by
        have hl := principal_correction_lower_bound hQ hA hη.le hs
        rw [norm_inv, inv_eq_one_div]
        apply (div_le_iff₀ (by linarith : 0 < ‖unramifiedClosed Q A η 1 s 1 (1 / 6)‖)).mpr
        linarith) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem weighted_slot_error {ι } (S) (w : ι → ℝ) (B : ι → ℂ)
    (δ) (hw : ∀ i ∈ S, 0 ≤ w i) (hB : ∀ i ∈ S, ‖B i + 1‖ ≤ δ) :
    ‖ ∑ i ∈ S, w i * B i + (∑ i ∈ S, w i)‖ ≤
      δ * ∑ i ∈ S, w i := by
  rw [show ∑ i ∈ S, w i * B i + ∑ i ∈ S, w i = ∑ i ∈ S, w i * (B i + 1) by simp only [mul_add, mul_one, Finset.sum_add_distrib, Complex.ofReal_sum]]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ i ∈ S, δ * w i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left (hB i hi) (hw i hi)
    _ = _ := by rw [Finset.mul_sum]

theorem product_error {κ } (S : Finset κ) (F : κ → ℂ)
    (δ) (hδ : 0 ≤ δ) (hF : ∀ i ∈ S, ‖F i - 1‖ ≤ δ) :
    ‖ ∏ i ∈ S, F i - 1‖ ≤ (1 + δ) ^ S.card - 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have haF := hF a (Finset.mem_insert_self a S)
    have hprod := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have haN : ‖F a‖ ≤ 1 + δ := by
      have h := norm_sub_norm_le (F a) 1
      simp only [norm_one] at h
      linarith
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    calc
      _ = ‖F a * (∏ i ∈ S, F i - 1) + (F a - 1)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ (1 + δ) * ((1 + δ) ^ S.card - 1) + δ := by
        rw [norm_mul]
        gcongr
      _ = _ := by ring

theorem product_error_linear (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (1 + δ) ^ n - 1 ≤ n * 2 ^ n * δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hbase : 0 ≤ (1 + δ) ^ n - 1 := by
      exact sub_nonneg.mpr (one_le_pow₀ (by linarith))
    calc
      _ = (1 + δ) * ((1 + δ) ^ n - 1) + δ := by ring
      _ ≤ 2 * (n * 2 ^ n * δ) + δ := by
        gcongr
        linarith
      _ ≤ _ := by rw [Nat.cast_succ, pow_succ]; nlinarith

section
variable {κ : Type*} (S : Finset κ) (M : κ → ℝ)

def principalScalar  :=
  (-1 : ℂ) ^ S.card * ∏ i ∈ S, M i

theorem principalScalar_eq :
    principalScalar S M = ∏ i ∈ S, -(M i : ℂ) := by
  unfold principalScalar
  rw [Complex.ofReal_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  simp

theorem fixed_product_relative_error (W : κ → ℂ) (δ) (hδ : 0 ≤ δ)
    (hM : ∀ i ∈ S, 0 < M i)
    (hW : ∀ i ∈ S, ‖W i + (M i : ℂ)‖ ≤ δ * M i) :
    ‖(∏ i ∈ S, W i) / principalScalar S M - 1‖ ≤ (1 + δ) ^ S.card - 1 := by
  rw [principalScalar_eq, ← Finset.prod_div_distrib]
  apply product_error S _ δ hδ
  intro i hi
  have hMi : (M i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hM i hi).ne'
  rw [show W i / - M i - 1 = -(W i + M i) / M i by
      field_simp
      ring, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (hM i hi)]
  exact (div_le_iff₀ (hM i hi)).mpr (hW i hi)

end

theorem weighted_principal_product_error_linear {κ ι } (S)
    (T : κ → Finset ι) (w Q : κ → ι → ℝ) (A η : κ → ι → ℂ)
    (s) (P) (hP : 480 ≤ P) (hs : 7 / 8 ≤ s.re)
    (hsmall : 1440 * P ^ (-(7 / 8 : ℝ)) ≤ 1)
    (hw : ∀ j ∈ S, ∀ i ∈ T j, 0 ≤ w j i)
    (hQ : ∀ j ∈ S, ∀ i ∈ T j, P ≤ Q j i)
    (hA : ∀ j ∈ S, ∀ i ∈ T j, ‖A j i‖ ≤ 1)
    (hη : ∀ j ∈ S, ∀ i ∈ T j, ‖η j i‖ = 1)
    (hM : ∀ j ∈ S, 0 < ∑ i ∈ T j, w j i) :
    ‖(∏ j ∈ S, ∑ i ∈ T j, w j i * principalSlot (Q j i) (A j i) (η j i) s) /
        principalScalar S (fun j => ∑ i ∈ T j, w j i) - 1‖ ≤
      S.card * 2 ^ S.card * (1440 * P ^ (-(7 / 8 : ℝ))) :=
  (show ‖(∏ j ∈ S, ∑ i ∈ T j, (w j i : ℂ) * principalSlot (Q j i) (A j i) (η j i) s) / principalScalar S (fun j => ∑ i ∈ T j, w j i) - 1‖ ≤ (1 + 1440 * P ^ (-(7 / 8 : ℝ))) ^ S.card - 1 by
      apply fixed_product_relative_error S _ _ _ (by positivity) hM
      intro j hj
      have hQ := (hQ j hj)
      apply weighted_slot_error (T j) (w j) _ _ (hw j hj)
      intro i hi
      apply (principal_slot_error (hP.trans (hQ i hi)) ((hA j hj) i hi) ((hη j hj) i hi) hs).trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (hQ i hi) (by norm_num)).trans
    (product_error_linear S.card (by positivity) hsmall)

section
variable (Q : ℝ) (A η s w z : ℂ)

def regionMarked  :=
  markedFactor (coordR Q A s z) (coordV Q z) Q ⁻¹ (coordK Q η s w)
    (-coordD Q η 1 s + coordW Q 1 w * coordR Q A s z) 1

def regionReplacement  :=
  compensatedReplacement (coordV Q z) (coordW Q 1 w) (coordD Q η 1 s)
    (regionMarked Q A η s w z) (star η * Q ^ s) (Q ^ (-w))

def regionSlot  :=
  regionReplacement Q A η s w z / unramifiedClosed Q A η 1 s w z

end

section
variable {Q : ℝ}

theorem region_correction_lower_bound {A η s w z }
    (hQ : 480 ≤ Q) (hA : ‖A‖ ≤ 1) (hη : ‖η‖ ≤ 1) (hs : 7 / 8 ≤ s.re)
    (hw : 19 / 20 ≤ w.re) (hz : 33 / 200 ≤ z.re) :
    1 / 2 ≤ ‖unramifiedClosed Q A η 1 s w z‖ := by
  have hn := norm_sub_norm_le 1 (unramifiedClosed Q A η 1 s w z)
  rw [norm_one, norm_sub_rev] at hn
  linarith [show ‖unramifiedClosed Q A η 1 s w z - 1‖ ≤ 1 / 2 by
      have hQ1 : 1 ≤ Q := by linarith
      calc
        _ ≤ _ :=
          unramifiedClosed_second_region_bound Q A η 1 s w z (by linarith) hA hη (by simp) hs hw hz
        _ ≤ 240 * Q ^ (-1) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)) (by norm_num)
        _ ≤ _ := by
          rw [Real.rpow_neg_one, ← div_eq_mul_inv]
          exact (div_le_iff₀ (by linarith)).mpr (by linarith)]

theorem region_geometric_bounds {η s w z }
    (hQ : 480 ≤ Q) (hη : ‖η‖ ≤ 1) (hs : 7 / 8 ≤ s.re)
    (hw : 19 / 20 ≤ w.re) (hz : 33 / 200 ≤ z.re) :
    ‖coordV Q z‖ ≤ 1 / 2 ∧ ‖coordW Q 1 w‖ ≤ 1 / 2 ∧ ‖coordD Q η 1 s‖ ≤ 1 / 2 := by
  have hQ0 : 0 < Q := by linarith
  have hQ4 : 4 ≤ Q := by linarith
  refine ⟨?_, (coordW_norm_le Q hQ0 1 w (by simp)).trans (rpow_le_half Q _ hQ4 (by linarith)), (coordD_norm_le Q hQ0 η 1 s hη (by simp)).trans (rpow_le_half Q _ hQ4 (by linarith))⟩
  · rw [coordV_norm Q hQ0]; exact rpow_le_half Q _ hQ4 (by linarith)

end

@[simp] theorem region_slot_at_residue (Q : ℝ) (A η s : ℂ) :
    regionSlot Q A η s 1 (1 / 6) = principalSlot Q A η s := rfl

theorem region_slot_norm_le {Q } {A η s w z }
    (hQ : 480 ≤ Q) (hA : ‖A‖ ≤ 1) (hη : ‖η‖ = 1) (hs : 7 / 8 ≤ s.re)
    (hw : 19 / 20 ≤ w.re) (hz : 33 / 200 ≤ z.re) :
    ‖regionSlot Q A η s w z‖ ≤ 1 + 1440 * Q ^ (-(7 / 8 : ℝ)) := by
  have he := show ‖regionSlot Q A η s w z + 1‖ ≤ 1440 * Q ^ (-(7 / 8 : ℝ)) by
      have hn := show unramifiedClosed Q A η 1 s w z ≠ 0 by
          apply norm_pos_iff.mp
          grind [region_correction_lower_bound]
      rw [show regionSlot Q A η s w z + 1 = (regionReplacement Q A η s w z + unramifiedClosed Q A η 1 s w z) * (unramifiedClosed Q A η 1 s w z)⁻¹ by
          unfold regionSlot
          field_simp, norm_mul]
      calc
        _ ≤ _ := mul_le_mul (by
            have hQ0 : 0 < Q := by linarith
            have hQ1 : 1 ≤ Q := by linarith
            have hg := region_geometric_bounds hQ hη.le hs hw hz
            have hWq : coordW Q 1 w = (Q : ℂ) ^ (-w) := by simp [coordW]
            have hq : ‖(Q : ℂ) ^ (-w)‖ ≤ 1 := by grind
            have hE := show ‖regionMarked Q A η s w z + coordD Q η 1 s‖ ≤ 28 * Q ^ (-(7 / 8 : ℝ)) ∧ ‖star η * (Q : ℂ) ^ s‖ * ‖regionMarked Q A η s w z + coordD Q η 1 s‖ ≤ 28 * Q ^ (-(7 / 8 : ℝ)) by
                have hQ0 : 0 < Q := by linarith
                have hQ1 : 1 ≤ Q := by linarith
                have hpow (x y : ℝ) (h : x ≤ y) : Q ^ x ≤ Q ^ y :=
                  Real.rpow_le_rpow_of_exponent_le hQ1 h
                have hV := coordV_norm Q hQ0 z
                have hR := coordR_norm_le Q hQ0 A s z hA
                have hK := coordK_norm_le Q hQ1 η s w hη.le
                have hB := principal_B_norm hQ0 η s hη
                have hg := region_geometric_bounds hQ hη.le hs hw hz
                have hq : ‖(Q : ℂ)⁻¹‖ ≤ 1 := by
                  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQ0]
                  exact inv_le_one_of_one_le₀ hQ1
                have hE := unramified_marked_error_bound (coordR Q A s z) (coordV Q z)
                  (Q : ℂ)⁻¹ (coordK Q η s w) (coordW Q 1 w) (coordD Q η 1 s)
                  (hR.trans (rpow_le_half Q _ (by linarith) (by linarith))) hg.1 hq hg.2.2
                change ‖regionMarked Q A η s w z + coordD Q η 1 s‖ ≤ _ at hE
                have hRT : ‖coordR Q A s z‖ ≤ Q ^ (-(7 / 8 : ℝ)) := hR.trans (hpow _ _ (by linarith))
                have hKV : ‖coordK Q η s w‖ * ‖coordV Q z‖ ≤ Q ^ (-(7 / 8 : ℝ)) := by
                  calc
                    _ ≤ Q ^ (1 - s.re - w.re) * Q ^ (-6 * z.re) := by rw [hV]; gcongr
                    _ = Q ^ (1 - s.re - w.re - 6 * z.re) := by rw [← Real.rpow_add hQ0]; ring
                    _ ≤ _ := hpow _ _ (by linarith)
                have hBR : ‖star η * (Q : ℂ) ^ s‖ * ‖coordR Q A s z‖ ≤ Q ^ (-(7 / 8 : ℝ)) := by
                  calc
                    _ ≤ Q ^ s.re * Q ^ (4 - 6 * s.re - 6 * z.re) := by rw [hB]; gcongr
                    _ = Q ^ (4 - 5 * s.re - 6 * z.re) := by rw [← Real.rpow_add hQ0]; ring
                    _ ≤ _ := hpow _ _ (by linarith)
                have hBKV : ‖star η * (Q : ℂ) ^ s‖ * (‖coordK Q η s w‖ * ‖coordV Q z‖) ≤
                    Q ^ (-(7 / 8 : ℝ)) := by
                  calc
                    _ ≤ Q ^ s.re * (Q ^ (1 - s.re - w.re) * Q ^ (-6 * z.re)) := by rw [hB, hV]; gcongr
                    _ = Q ^ (1 - w.re - 6 * z.re) := by
                      rw [← Real.rpow_add hQ0, ← Real.rpow_add hQ0]; ring
                    _ ≤ _ := hpow _ _ (by linarith)
                have hE' : ‖regionMarked Q A η s w z + coordD Q η 1 s‖ ≤
                    24 * ‖coordR Q A s z‖ + 4 * (‖coordK Q η s w‖ * ‖coordV Q z‖) := by
                  apply hE.trans
                  nlinarith [mul_le_mul_of_nonneg_left (show ‖coordW Q 1 w‖ ≤ 1 by linarith) (norm_nonneg (coordR Q A s z))]
                constructor
                · linarith
                · nlinarith [mul_le_mul_of_nonneg_left hE' (norm_nonneg (star η * (Q : ℂ) ^ s))]
            exact compensated_unit_error_bound _ _ _ _ _ _ _ (Real.rpow_nonneg hQ0.le _)
              hg.1 (by linarith) hg.2.2 hq (by
                  rw [coordV_norm Q hQ0]
                  exact Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)) ((coordD_norm_le Q hQ0 η 1 s hη.le (by simp)).trans
                    (Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith))) hE.1 hE.2
              (principal_coord_cancellation hQ0 η s hη) hWq) (show ‖(unramifiedClosed Q A η 1 s w z)⁻¹‖ ≤ 2 by
            have hl := region_correction_lower_bound hQ hA hη.le hs hw hz
            rw [norm_inv, inv_eq_one_div]
            apply (div_le_iff₀ (by linarith : 0 < ‖unramifiedClosed Q A η 1 s w z‖)).mpr
            linarith) (norm_nonneg _) (by positivity)
        _ = _ := by ring
  have hn := norm_sub_norm_le (regionSlot Q A η s w z) (-1)
  simp only [norm_neg, norm_one, sub_neg_eq_add] at hn
  linarith

theorem weighted_region_slot_norm {ι } (S) (b Q : ι → ℝ)
    (A η : ι → ℂ) (s w z) (P) (hP : 480 ≤ P)
    (hb : ∀ i ∈ S, 0 ≤ b i) (hQ : ∀ i ∈ S, P ≤ Q i)
    (hA : ∀ i ∈ S, ‖A i‖ ≤ 1) (hη : ∀ i ∈ S, ‖η i‖ = 1)
    (hs : 7 / 8 ≤ s.re) (hw : 19 / 20 ≤ w.re) (hz : 33 / 200 ≤ z.re) :
    ‖∑ i ∈ S, b i * Q i ^ (z - 1) * regionSlot (Q i) (A i) (η i) s w z‖ ≤
      (1 + 1440 * P ^ (-(7 / 8 : ℝ))) * ∑ i ∈ S, b i * Q i ^ (z.re - 1) := by
  calc
    _ ≤ _ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ S, (1 + 1440 * P ^ (-(7 / 8 : ℝ))) * (b i * Q i ^ (z.re - 1)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hQi : 0 < Q i := by grind
      have he := region_slot_norm_le (hP.trans (hQ i hi)) (hA i hi) (hη i hi) hs hw hz
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb i hi),
        Complex.norm_cpow_eq_rpow_re_of_pos hQi]
      exact (mul_le_mul_of_nonneg_left (by
          apply he.trans
          apply add_le_add le_rfl
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Real.rpow_le_rpow_of_nonpos (by linarith) (hQ i hi) (by norm_num))
        (mul_nonneg (hb i hi) (Real.rpow_nonneg hQi.le _))).trans_eq (mul_comm _ _)
    _ = _ := by rw [Finset.mul_sum]
