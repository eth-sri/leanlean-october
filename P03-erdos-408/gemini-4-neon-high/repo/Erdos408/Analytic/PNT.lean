module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import OAI.NumberTheory.PrimeGaps.Main

/-!
# Siegel–Walfisz theorem

Wrapper around `OAI.LargePrimeGaps.primeCharacterError_log_bound` and
`OAI.LargePrimeGaps.primeCharacterError_le_primitive`, providing the uniform
`∑_{n ≤ y} Λ(n) χ(n) = [χ = 1] y + O_{A,B}(y (log y)^{-A})` for `2 ≤ y` and `k ≤ (log y)^B`.
-/

@[expose] public section

namespace Erdos408

open Filter Complex

/-- Siegel–Walfisz theorem: for any `A B : ℝ`, there exists `C ≥ 0` such that for all `2 ≤ y`
and `k ≤ (log y)^B`, `∑_{n ≤ y} Λ(n) χ(n) = [χ = 1] y + O_{A,B}(y (log y)^{-A})`. -/
theorem sum_vonMangoldt_mul_char_sub_le (A B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) [NeZero k] (χ : DirichletCharacter ℂ k) (y : ℝ),
      2 ≤ y → (k : ℝ) ≤ Real.log y ^ B →
      ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n -
          (if χ = 1 then (y : ℂ) else 0)‖ ≤ C * y * Real.log y ^ (-A) := by
  set A' := max A 1
  set B' := max B 1
  have hA'1 : 1 ≤ A' := le_max_right _ _
  have hB'1 : 1 ≤ B' := le_max_right _ _
  obtain ⟨M, hM, hSW⟩ := OAI.LargePrimeGaps.primeCharacterError_log_bound A' B'
    (by linarith) (by linarith)
  have hev : ∀ᶠ y : ℝ in atTop,
      20 ≤ y ∧ 1 ≤ Real.log y ∧
      Real.log y ^ (2 * A' + 2) ≤ y ∧
      2 * B' * Real.log y ^ (A' + 2) ≤ y := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (2 * A' + 2) one_pos).bound one_pos
    have h2 := (isLittleO_log_rpow_rpow_atTop (A' + 2) one_pos).bound
      (c := 1 / (2 * B')) (by positivity)
    filter_upwards [eventually_ge_atTop (20 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
      h1, h2] with y hy20 hL1 h1 h2
    simp only [Real.norm_eq_abs, Real.rpow_one] at h1 h2
    have hL0 : 0 < Real.log y := by linarith
    rw [abs_of_nonneg (Real.rpow_nonneg hL0.le _), abs_of_pos (by linarith)] at h1 h2
    refine ⟨hy20, hL1, by linarith, ?_⟩
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * B')
    have hcancel : 2 * B' * (1 / (2 * B') * y) = y := by field_simp
    linarith
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hev
  set Y₁ := max Y₀ 20
  have hY₁_ge : 20 ≤ Y₁ := le_max_right _ _
  set C_big := M + 1
  set C_small := (Real.log Y₁ + 1) * max (Real.log Y₁ ^ A) (Real.log 2 ^ A)
  refine ⟨max C_big C_small, le_max_of_le_left (by linarith), fun k _ χ y hy hkB ↦ ?_⟩
  have hy₀ : 0 < y := by linarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  by_cases hy_big : Y₁ ≤ y
  · obtain ⟨hy20, hL1, hpow2, hpow1⟩ := hY₀ y ((le_max_left _ _).trans hy_big)
    have hsum_eq : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n -
        (if χ = 1 then (y : ℂ) else 0) = OAI.LargePrimeGaps.primeCharacterError y χ := by
      simp only [OAI.LargePrimeGaps.primeCharacterError, OAI.LargePrimeGaps.primeCharacterPrefix]
      congr 1
      · have hI : Finset.Icc 1 ⌊y⌋₊ = Finset.Ioc 0 ⌊y⌋₊ := by ext n; simp; omega
        rw [hI]
        exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
      · split_ifs <;> rfl
    rw [hsum_eq]
    have hk_pos : 0 < k := NeZero.pos k
    have hkB' : (k : ℝ) ≤ Real.log y ^ B' :=
      hkB.trans (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _))
    have hcond : (χ.conductor : ℝ) ≤ Real.log y ^ B' :=
      le_trans (by exact_mod_cast Nat.le_of_dvd hk_pos χ.conductor_dvd_level) hkB'
    haveI : NeZero χ.conductor := ⟨(Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hk_pos).ne'⟩
    have hprim := OAI.LargePrimeGaps.primeCharacterError_le_primitive y hk_pos χ
    have hmain := hSW χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
      y hy hL1 hpow2 hcond
    -- Bound `(Nat.log 2 ⌊y⌋₊ : ℝ) * Real.log k ≤ y * Real.log y ^ (-A')`
    have hlog2_nat : (Nat.log 2 ⌊y⌋₊ : ℝ) ≤ 2 * Real.log y := by
      have h2pow : (2 : ℝ) ^ (Nat.log 2 ⌊y⌋₊) ≤ y := by
        have h1 : 2 ^ Nat.log 2 ⌊y⌋₊ ≤ ⌊y⌋₊ :=
          Nat.pow_log_le_self 2 (Nat.floor_pos.mpr (by linarith)).ne'
        exact le_trans (by exact_mod_cast h1) (Nat.floor_le hy₀.le)
      have hlog_le : (Nat.log 2 ⌊y⌋₊ : ℝ) * Real.log 2 ≤ Real.log y := by
        calc (Nat.log 2 ⌊y⌋₊ : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ Nat.log 2 ⌊y⌋₊) := by
              rw [Real.log_pow]
          _ ≤ Real.log y := Real.log_le_log (by positivity) h2pow
      have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 ⌊y⌋₊)]
    have hlogk : Real.log k ≤ B' * Real.log y := by
      calc Real.log k ≤ Real.log (Real.log y ^ B') :=
            Real.log_le_log (by exact_mod_cast hk_pos) hkB'
        _ = B' * Real.log (Real.log y) := Real.log_rpow hlogy_pos B'
        _ ≤ B' * Real.log y :=
            mul_le_mul_of_nonneg_left (Real.log_le_self hlogy_pos.le) (by linarith)
    have herr : (Nat.log 2 ⌊y⌋₊ : ℝ) * Real.log k ≤ y * Real.log y ^ (-A') := by
      have h1 : (Nat.log 2 ⌊y⌋₊ : ℝ) * Real.log k ≤ 2 * B' * Real.log y ^ 2 := by
        calc (Nat.log 2 ⌊y⌋₊ : ℝ) * Real.log k ≤ (2 * Real.log y) * (B' * Real.log y) :=
              mul_le_mul hlog2_nat hlogk (Real.log_nonneg (by exact_mod_cast hk_pos)) (by positivity)
          _ = 2 * B' * Real.log y ^ 2 := by ring
      refine h1.trans ?_
      rw [Real.rpow_neg hlogy_pos.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc 2 * B' * Real.log y ^ 2 * Real.log y ^ A'
          = 2 * B' * (Real.log y ^ A' * Real.log y ^ (2 : ℝ)) := by rw [Real.rpow_two]; ring
        _ = 2 * B' * Real.log y ^ (A' + 2) := by rw [← Real.rpow_add hlogy_pos]
        _ ≤ y := hpow1
    have hLA : Real.log y ^ (-A') ≤ Real.log y ^ (-A) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg (le_max_left _ _))
    calc ‖OAI.LargePrimeGaps.primeCharacterError y χ‖
        ≤ M * y * Real.log y ^ (-A') + y * Real.log y ^ (-A') := hprim.trans (add_le_add hmain herr)
      _ = C_big * y * Real.log y ^ (-A') := by simp only [C_big]; ring
      _ ≤ max C_big C_small * y * Real.log y ^ (-A) := by
          have : C_big ≤ max C_big C_small := le_max_left _ _
          gcongr
  · push Not at hy_big
    have hsum_le : ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n‖ ≤
        y * Real.log Y₁ := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ n ∈ Finset.Icc 1 ⌊y⌋₊,
          ‖(ArithmeticFunction.vonMangoldt n : ℂ) * χ n‖ ≤ Real.log Y₁ := fun n hn ↦ by
        obtain ⟨hn1, hny⟩ := Finset.mem_Icc.mp hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
        have hny' : (n : ℝ) ≤ y := (Nat.le_floor_iff hy₀.le).mp hny
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact ((mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
          (DirichletCharacter.norm_le_one χ n)).trans ArithmeticFunction.vonMangoldt_le_log).trans
          (Real.log_le_log hn0 (by linarith))
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le hy₀.le) (Real.log_nonneg (by linarith))
    have hP_le : ‖if χ = 1 then (y : ℂ) else 0‖ ≤ y := by
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy₀]
      · simp [hy₀.le]
    have hlogA : 1 ≤ max (Real.log Y₁ ^ A) (Real.log 2 ^ A) * Real.log y ^ (-A) := by
      rw [Real.rpow_neg hlogy_pos.le, ← div_eq_mul_inv, one_le_div (by positivity)]
      rcases le_or_gt 0 A with hA | hA
      · exact (Real.rpow_le_rpow hlogy_pos.le (Real.log_le_log hy₀ hy_big.le) hA).trans
          (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (Real.log_pos one_lt_two)
          (Real.log_le_log (by norm_num) hy) hA.le).trans (le_max_right _ _)
    calc ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n -
            (if χ = 1 then (y : ℂ) else 0)‖
        ≤ y * Real.log Y₁ + y := (norm_sub_le _ _).trans (add_le_add hsum_le hP_le)
      _ = (Real.log Y₁ + 1) * y * 1 := by ring
      _ ≤ (Real.log Y₁ + 1) * y * (max (Real.log Y₁ ^ A) (Real.log 2 ^ A) * Real.log y ^ (-A)) :=
          mul_le_mul_of_nonneg_left hlogA (by have := Real.log_pos (by linarith : (1 : ℝ) < Y₁); positivity)
      _ = C_small * y * Real.log y ^ (-A) := by simp only [C_small]; ring
      _ ≤ max C_big C_small * y * Real.log y ^ (-A) := by gcongr; exact le_max_right _ _

end Erdos408
