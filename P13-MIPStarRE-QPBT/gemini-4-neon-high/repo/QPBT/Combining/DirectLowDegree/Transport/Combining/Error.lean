module

public import QPBT.Combining.DirectLowDegree.Transport.Combining.Parameters
public import QPBT.Combining.DirectLowDegree.Transport.Error

@[expose] public section

open scoped BigOperators

namespace MIPStarRE.QPBT

open MIPStarRE.LDT MIPStarRE.Quantum

theorem exists_directCombinedTransportConstants :
    ∃ a b : ℝ, 1 ≤ a ∧ 0 < b ∧ b ≤ 1 ∧
      ∀ (D : DirectLdParams) (ε : ℝ), 0 < ε → ε ≤ 1 →
        Test.mainFormalError D.combined.toLDTParameters
              (directLdAuxParameter D.combined) (3 * (10 * ε)) +
            ((D.combined.m * D.d : ℕ) : ℝ) / (D.q : ℝ) ≤
          deltaLd a b ε D.q D.m D.d D.k := by
  refine ⟨100000000000000000000000, 1 / 80000, by norm_num, by norm_num, by norm_num, fun D ε hε0 hε1 => ?_⟩
  have hm1 : (1 : ℝ) ≤ D.m := by exact_mod_cast D.hm
  have hd1 : (1 : ℝ) ≤ D.d := by exact_mod_cast D.hd
  have hk1 : (1 : ℝ) ≤ D.k := by exact_mod_cast D.hk
  have hq1 : (1 : ℝ) ≤ D.q := by exact_mod_cast D.toLDTParameters.hq
  have hM1 : (1 : ℝ) ≤ ((D.m + D.k : ℕ) : ℝ) := by exact_mod_cast le_trans D.hm (Nat.le_add_right D.m D.k)
  have hN1 : (1 : ℝ) ≤ ((D.d * D.m * D.k : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (Nat.mul_pos D.hd D.hm) D.hk
  have hT := transportEnvelope_nonneg D hε0.le
  have haux : (directLdAuxParameter D.combined : ℝ) = 2560000 * ((D.m + D.k : ℕ) : ℝ) ^ 3 * D.d := by
    unfold directLdAuxParameter; simp only [DirectLdParams.combined_m, DirectLdParams.combined_d]; push_cast; ring
  have hexp_arg : (directLdAuxParameter D.combined : ℝ) / (2560000 * ((D.m + D.k : ℕ) : ℝ) ^ 2) =
      ((D.m + D.k : ℕ) : ℝ) * D.d := by rw [haux, div_eq_iff (by positivity)]; ring
  have ht1 : Real.rpow (3 * (10 * ε)) (1 / 40000) ≤ 30 * ε ^ (1 / 80000 : ℝ) := by
    rw [show 3 * (10 * ε) = 30 * ε by ring, Real.rpow_eq_pow, Real.mul_rpow (by norm_num) hε0.le]
    exact mul_le_mul ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 30))
      (Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by norm_num)) (Real.rpow_nonneg hε0.le _) (by norm_num)
  have ht2 : Real.rpow ((D.d : ℝ) / D.q) (1 / 40000) ≤ (D.d : ℝ) * (D.q : ℝ) ^ (-(1 / 80000 : ℝ)) := by
    rw [Real.rpow_eq_pow, Real.div_rpow (by linarith) (by linarith), div_eq_mul_inv,
      ← Real.rpow_neg (by linarith : (0 : ℝ) ≤ D.q)]
    exact mul_le_mul ((Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)).trans_eq (Real.rpow_one _))
      (Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)) (Real.rpow_nonneg (by linarith) _) (by linarith)
  have ht3 : Real.exp (-(((D.m + D.k : ℕ) : ℝ) * D.d)) ≤ (2 : ℝ) ^ (-((1 / 80000 : ℝ) * ((D.m * D.d : ℕ) : ℝ))) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; push_cast
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ D.m * D.d)])
  have hE : Test.mainFormalError D.combined.toLDTParameters (directLdAuxParameter D.combined) (3 * (10 * ε)) ≤
      19660800000000000000 * ((D.m + D.k : ℕ) : ℝ) ^ 10 * (D.d : ℝ) ^ 3 * transportEnvelope D ε := by
    change 100000 * (directLdAuxParameter D.combined : ℝ) ^ 2 * ((D.m + D.k : ℕ) : ℝ) ^ 4 * _ ≤ _
    rw [hexp_arg, haux]
    have hsum : Real.rpow (3 * (10 * ε)) (1 / 40000) + Real.rpow ((D.d : ℝ) / D.q) (1 / 40000) +
        Real.exp (-(((D.m + D.k : ℕ) : ℝ) * D.d)) ≤ 30 * (D.d : ℝ) * transportEnvelope D ε := by
      unfold transportEnvelope; simp only [Real.rpow_eq_pow] at ht1 ht2 ⊢
      have hx := Real.rpow_nonneg hε0.le (1 / 80000 : ℝ)
      have hy := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ D.q) (-(1 / 80000 : ℝ))
      have hz := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-((1 / 80000 : ℝ) * ((D.m * D.d : ℕ) : ℝ)))
      nlinarith [mul_nonneg (sub_nonneg.mpr hd1) hx, mul_nonneg (sub_nonneg.mpr hd1) hy,
        mul_nonneg (sub_nonneg.mpr hd1) hz]
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
  have hL : ((D.combined.m * D.d : ℕ) : ℝ) / D.q ≤ ((D.m + D.k : ℕ) : ℝ) * D.d * transportEnvelope D ε := by
    rw [DirectLdParams.combined_m, Nat.cast_mul, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hinv : (D.q : ℝ)⁻¹ ≤ (D.q : ℝ) ^ (-(1 / 80000 : ℝ)) := by
      rw [Real.rpow_neg (by linarith)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
        ((Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)).trans_eq (Real.rpow_one _))
    unfold transportEnvelope; simp only [Real.rpow_eq_pow]
    linarith [Real.rpow_nonneg hε0.le (1 / 80000 : ℝ),
      Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-((1 / 80000 : ℝ) * ((D.m * D.d : ℕ) : ℝ)))]
  have hMN : ((D.m + D.k : ℕ) : ℝ) ≤ 2 * ((D.d * D.m * D.k : ℕ) : ℝ) := by
    push_cast; nlinarith [mul_nonneg (sub_nonneg.mpr hm1) (sub_nonneg.mpr hk1),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hd1) (by linarith : (0 : ℝ) ≤ D.m)) (by linarith : (0 : ℝ) ≤ D.k)]
  have hdN : (D.d : ℝ) ≤ ((D.d * D.m * D.k : ℕ) : ℝ) := by
    push_cast; exact (le_mul_of_one_le_right (by linarith) hm1).trans (le_mul_of_one_le_right (by positivity) hk1)
  have hpoly : ((D.m + D.k : ℕ) : ℝ) ^ 10 * (D.d : ℝ) ^ 3 ≤ 1024 * ((D.d * D.m * D.k : ℕ) : ℝ) ^ 13 :=
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hMN 10) (pow_le_pow_left₀ (by positivity) hdN 3)
      (by positivity) (by positivity)).trans_eq (by ring)
  have hMd : ((D.m + D.k : ℕ) : ℝ) * D.d ≤ ((D.m + D.k : ℕ) : ℝ) ^ 10 * (D.d : ℝ) ^ 3 :=
    mul_le_mul (by simpa using pow_le_pow_right₀ hM1 (by norm_num : 1 ≤ 10))
      (by simpa using pow_le_pow_right₀ hd1 (by norm_num : 1 ≤ 3)) (by linarith) (by positivity)
  have hN13 : ((D.d * D.m * D.k : ℕ) : ℝ) ^ 13 ≤
      ((D.d * D.m * D.k : ℕ) : ℝ) ^ (100000000000000000000000 : ℝ) := by
    rw [← Real.rpow_natCast _ 13]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; norm_num)
  change _ ≤ 100000000000000000000000 *
    ((D.d * D.m * D.k : ℕ) : ℝ) ^ (100000000000000000000000 : ℝ) * transportEnvelope D ε
  have s1 := mul_le_mul_of_nonneg_right hMd hT
  have s2 := mul_le_mul_of_nonneg_right hpoly hT
  have s3 := mul_le_mul_of_nonneg_right hN13 hT
  have s4 := mul_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ ((D.d * D.m * D.k : ℕ) : ℝ)) 100000000000000000000000) hT
  linarith [hE, hL, s1, s2, s3, s4]

end MIPStarRE.QPBT
