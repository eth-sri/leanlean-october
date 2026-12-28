module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic
public import Mathlib.Data.Nat.Dist

public section

namespace OAI.TwoPointCorrelations

open Finset

lemma mrt_log_gap {x y N } (hx : 0 < x) (hxy : x ≤ y) (hyN : y ≤ N) :
    (y - x) / N ≤ Real.log y - Real.log x := by
  have hy := hx.trans_le hxy
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne', inv_div] at hlog
  calc
    _ ≤ _ :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hy hyN
    _ = _ := by field_simp
    _ ≤ _ := hlog

lemma mrt_quadratic_gap_sum {R } (hR : 0 < R) (N : ℕ) :
    ∑ k ∈ Ioc 0 N, (1 + ((k : ℝ) / R) ^ 2)⁻¹ ≤ 2 * R + 1 := by
  let K := Nat.ceil R
  let M := max K N
  have hK := Nat.ceil_pos.mpr hR
  have hRK : R ≤ K := Nat.le_ceil R
  have hKR : K < R + 1 := Nat.ceil_lt_add_one hR.le
  have hKM : K ≤ M := le_max_left _ _
  calc
    _ ≤ ∑ k ∈ Ioc 0 M, (1 + (k / R) ^ 2)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg
      · grind
      · intro k _ _
        positivity
    _ = _ := by rw [show Ioc 0 M = Ioc 0 K ∪ Ioc K M by grind, sum_union (by simp)]
    _ ≤ _ := add_le_add (show ∑ k ∈ Ioc 0 K, (1 + (k / R) ^ 2)⁻¹ ≤ (K : ℝ) by
        calc
          _ ≤ _ := by
            apply sum_le_sum
            intro k _
            exact inv_le_one_of_one_le₀ (by nlinarith)
          _ = _ := by simp) (by
              calc
                _ ≤ _ := by
                  apply sum_le_sum
                  intro k hk
                  calc
                    _ ≤ _ := by
                      apply inv_anti₀ (sq_pos_of_pos (div_pos (show (0 : ℝ) < k by exact_mod_cast hK.trans (mem_Ioc.mp hk).1) hR))
                      linarith
                    _ = _ := by field_simp
                _ = _ := (mul_sum _ _ _).symm
                _ ≤ R ^ 2 * ((K : ℝ)⁻¹ - (M : ℝ)⁻¹) :=
                  mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub (α := ℝ) hK.ne' hKM)
                    (sq_nonneg R)
                _ ≤ R ^ 2 * (K : ℝ)⁻¹ := by
                  apply mul_le_mul_of_nonneg_left _ (sq_nonneg R)
                  simp
                _ ≤ R := by
                  rw [← div_eq_mul_inv, div_le_iff₀ (by exact_mod_cast hK)]
                  nlinarith)
    _ ≤ _ := by linarith

lemma mrt_nat_distance_sum (φ : ℕ → ℝ) (hφ : ∀ k, 0 ≤ φ k)
    {m N } (hm : m ∈ Ioc 0 N) :
    ∑ n ∈ Ioc 0 N, φ (Nat.dist n m) ≤
      φ 0 + 2 * ∑ k ∈ Ioc 0 N, φ k := by
  conv_lhs => rw [show Ioc 0 N = Ioc 0 m ∪ Ioc m N by grind, sum_union (by simp), show ∑ n ∈ Ioc 0 m, φ _ = ∑ k ∈ range m, φ k by
      apply sum_bij (fun n _ => m - n)
      · grind
      · grind
      · intro k hk
        have hk' := mem_range.mp hk
        refine ⟨m - k, mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
        omega
      · intro n hn
        rw [Nat.dist_eq_sub_of_le (mem_Ioc.mp hn).2], show ∑ n ∈ Ioc m N, φ _ = ∑ k ∈ Ioc 0 (N - m), φ k by
      apply sum_bij (fun n _ => n - m)
      · grind
      · grind
      · intro k hk
        have hk' := mem_Ioc.mp hk
        refine ⟨m + k, mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
        omega
      · intro n hn
        rw [Nat.dist_eq_sub_of_le_right (mem_Ioc.mp hn).1.le], show range m = insert 0 (Ioc 0 (m - 1)) by grind, sum_insert (by simp)]
  have hL : ∑ k ∈ Ioc 0 (m - 1), φ k ≤ ∑ k ∈ Ioc 0 N, φ k := by
    apply sum_le_sum_of_subset_of_nonneg
    · grind
    grind
  have hR : ∑ k ∈ Ioc 0 (N - m), φ k ≤ ∑ k ∈ Ioc 0 N, φ k := by
    apply sum_le_sum_of_subset_of_nonneg
    · grind
    grind
  linarith [mem_Ioc.mp hm]
