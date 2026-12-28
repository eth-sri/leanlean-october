module

public import OAI.NumberTheory.DirichletL.CubicSieve.FullNorm

public section

namespace OAI.SevenEighths.CubicSieve

lemma cube_scale_power (M T a : ℝ) (hT : 0 < T) (hTM : T ≤ M) (ha : (1/3 : ℝ) ≤ a) :
    (M/T)^(1/3 : ℝ) * T^a ≤ M^a := by
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le ((one_le_div hT).mpr hTM) ha) (Real.rpow_nonneg hT.le _)
    _ = _ := by
      rw [Real.div_rpow (hT.trans_le hTM).le hT.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hT a).ne']

lemma extracted_monomial_le (W U T a : ℝ) (hW : 1 ≤ W) (hU : 0 ≤ U)
    (hWT : W^2*U ≤ T) (ha : (1/2 : ℝ) ≤ a) : W*U^a ≤ T^a := by
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
        rw [← Real.rpow_natCast_mul (by linarith)]
        conv_lhs => rw [← Real.rpow_one W]
        exact Real.rpow_le_rpow_of_exponent_le hW (by norm_num; linarith)) (Real.rpow_nonneg hU _)
    _ = _ := (Real.mul_rpow (sq_nonneg _) hU).symm
    _ ≤ _ := Real.rpow_le_rpow (mul_nonneg (sq_nonneg _) hU) hWT (by linarith)

lemma extraction_selected_shape (M N W U T ξ : ℝ) (hN : 0 ≤ N)
    (hW : 1 ≤ W) (hU : 0 ≤ U) (hT : 0 < T) (hTM : T ≤ M)
    (hWT : W^2*U ≤ T) (hWcube : W^3 ≤ T) (hξ : 1 ≤ ξ) :
    (M/T)^(1/3 : ℝ) * W * (U^ξ + N + (U*N)^(2/3 : ℝ)) ≤
      M^ξ + M^(1/3 : ℝ)*N + (M*N)^(2/3 : ℝ) := by
  have hM0 : 0 < M := hT.trans_le hTM
  have hH : 0 ≤ (M/T)^(1/3 : ℝ) := by positivity
  have hp : (M/T)^(1/3 : ℝ)*W*U^ξ ≤ M^ξ := by
    calc
      _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (extracted_monomial_le W U T ξ hW hU hWT (by linarith)) hH
      _ ≤ _ := cube_scale_power M T ξ hT hTM (by linarith)
  have hn : (M/T)^(1/3 : ℝ)*W*N ≤ M^(1/3 : ℝ)*N := by
    apply mul_le_mul_of_nonneg_right _ hN
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by
            have hW : 0 ≤ W := (by linarith)
            have hh := Real.rpow_le_rpow (pow_nonneg hW 3) hWcube (by norm_num : (0 : ℝ) ≤ 1/3)
            rw [← Real.rpow_natCast_mul hW] at hh
            norm_num at hh
            exact hh) hH
      _ ≤ _ := cube_scale_power M T _ hT hTM le_rfl
  have hc : (M/T)^(1/3 : ℝ)*W*(U*N)^(2/3 : ℝ) ≤ (M*N)^(2/3 : ℝ) := by
    rw [Real.mul_rpow hU hN, Real.mul_rpow (hT.le.trans hTM) hN]
    calc
      _ = _ := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (extracted_monomial_le W U T _ hW hU hWT (by norm_num)) hH)
          (Real.rpow_nonneg hN _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (cube_scale_power M T _ hT hTM (by norm_num))
        (Real.rpow_nonneg hN _)
  nlinarith

theorem extraction_min_two_power (M N X Y ξ : ℝ) (hM : 1 ≤ M) (hN : 0 ≤ N)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hXY : X*Y^2 ≤ M) (hξ : (4/3 : ℝ) ≤ ξ) :
    (M/(X*Y^2))^(1/3 : ℝ) *
      min (Y*(X^ξ + N + (X*N)^(2/3 : ℝ))) (X*(Y^ξ + N + (Y*N)^(2/3 : ℝ))) ≤
      2*(M^(1/3 : ℝ)*N + M^ξ) := by
  have hh := show (M/(X*Y^2))^(1/3 : ℝ) * min (Y*(X^ξ + N + (X*N)^(2/3 : ℝ))) (X*(Y^ξ + N + (Y*N)^(2/3 : ℝ))) ≤ M^ξ + M^(1/3 : ℝ)*N + (M*N)^(2/3 : ℝ) by
      have hξ : 1 ≤ ξ := (by linarith)
      have hX0 : 0 < X := by linarith
      have hY0 : 0 < Y := by linarith
      have hT : 0 < X*Y^2 := by positivity
      have hM0 : 0 < M := hT.trans_le hXY
      have hH : 0 ≤ (M/(X*Y^2))^(1/3 : ℝ) := by positivity
      by_cases hyx : Y ≤ X
      · apply (mul_le_mul_of_nonneg_left (min_le_left _ _) hH).trans
        rw [← mul_assoc]
        exact extraction_selected_shape M N Y X _ ξ hN hY hX0.le hT hXY
          (by nlinarith) (by nlinarith) hξ
      · apply (mul_le_mul_of_nonneg_left (min_le_right _ _) hH).trans
        rw [← mul_assoc]
        exact extraction_selected_shape M N X Y _ ξ hN hX hY0.le hT hXY
          (by nlinarith)
          (by nlinarith [sq_le_sq₀ hX0.le hY0.le |>.mpr (show X ≤ Y by linarith)]) hξ
  have hc := show (M*N)^(2/3 : ℝ) ≤ M^(1/3 : ℝ)*N + M^ξ by
      have hM0 : 0 < M := by linarith
      by_cases hMN : M ≤ N
      · have hn : N^(1/3 : ℝ)*N^(2/3 : ℝ) = N := by
          rw [← Real.rpow_add (hM0.trans_le hMN)]
          norm_num
        apply le_trans _ (le_add_of_nonneg_right (Real.rpow_nonneg hM0.le _))
        rw [Real.mul_rpow hM0.le hN, show M^(2/3 : ℝ) = M^(1/3 : ℝ)*M^(1/3 : ℝ) by
            rw [← Real.rpow_add hM0]
            congr 1
            ring]
        calc
          _ ≤ _ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM0.le hMN (by norm_num : (0 : ℝ) ≤ 1/3)) (Real.rpow_nonneg hM0.le _))
              (Real.rpow_nonneg hN _)
          _ = _ := by grind
      · apply le_trans _ (le_add_of_nonneg_left (by positivity))
        calc
          _ ≤ _ := Real.rpow_le_rpow (mul_nonneg hM0.le hN)
            (mul_le_mul_of_nonneg_left (show N ≤ M by linarith) hM0.le) (by norm_num)
          _ = _ := by
            rw [Real.mul_rpow hM0.le hM0.le, ← Real.rpow_add hM0]
            congr 1
            ring
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hM hξ
  linarith
