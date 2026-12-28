module

public import Chazelle.Auto
public import Chazelle.Core.UpPhase20
public import Chazelle.Cost.UpPhase

/-!
# WP-J up phase: the cost of one chain

Every part of the cost of one chain of grade `g` is at most a constant times
`Y g = 2^g 2^(-g/76)`: Lemma 4.1 (`lemma41Nat_le`, via `slack76_cubic`), the coarsening
(`FB`, via Lemma 2.3 and `slack76_linear`), the preprocessing (`NB`), brute force (`g < 7`).
Hence `stepB g + 19 ≤ K₁ · Y g` (`stepB_le`).
-/

namespace Chazelle.Core.Up

open Chazelle.Cost

@[expose] public section

/-- The per-chain scale `2^g 2^(-g/76)`. -/
noncomputable def Yg (g : ℕ) : ℝ := 2 ^ g * 2 ^ (-(g : ℝ) / 76)

/-- **The per-chain constant.** -/
noncomputable def K1 (κB κL : ℕ) (κG : ℕ → ℕ) (κO : ℕ) : ℝ :=
  κB * 129 ^ 3 + κL * (2 * 34200 ^ 3 + 2) +
    κG 4 * (18 * l23c 4 * (Nat.clog 2 (l23c 4) + 17) + 1) + κO * (130 * l23c 4 + 1) + 2000

section proofs

section
variable (g : ℕ)

theorem Yg_pos : 0 < Yg g := by unfold Yg; positivity

theorem one_le_Yg : 1 ≤ Yg g := by
  unfold Yg
  rw [← Real.rpow_natCast, two_rpow_mul_two_rpow]
  apply Real.one_le_rpow (by norm_num)
  grind

theorem Yg_le : Yg g ≤ 2 ^ g := by
  unfold Yg
  have h1 : (2 : ℝ) ^ (-(g : ℝ) / 76) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    grind
  have h2 : 0 ≤ (2 : ℝ) ^ g := by positivity
  nlinarith

/-- `2^(-g/5) ≤ 2^(-g/76)`, times `2^g`. -/
theorem pow_mul_div5_le : 2 ^ g * 2 ^ (-(g : ℝ) / 5) ≤ Yg g := by
  exact mul_le_mul_of_nonneg_left (two_rpow_neg_div5_le g) (by positivity)

/-- `2^g · g 2^(-g/5) ≤ 12 Y g`. -/
theorem pow_mul_lin_le :
    2 ^ g * (g * 2 ^ (-(g : ℝ) / 5)) ≤ 12 * Yg g := by
  unfold Yg
  have := mul_le_mul_of_nonneg_left (slack76_linear g) (show 0 ≤ 2 ^ g by positivity)
  linarith

/-- **Lemma 4.1's bound** is at most a constant times `Y g`. -/
theorem lemma41Nat_le : (lemma41Nat g) ≤ (2 * 34200 ^ 3 + 1) * Yg g := by
  unfold lemma41Nat
  set x := g ^ 2 * ((Nat.clog 2 g) + 1) * (2 : ℝ) ^ ((74 : ℝ) / 75 * g) with hx
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hcl : (Nat.clog 2 g : ℝ) ≤ g := by exact_mod_cast clog_two_le_self g
  have hcl0 : (0 : ℝ) ≤ Nat.clog 2 g := Nat.cast_nonneg _
  have hsplit : 2 ^ ((74 : ℝ) / 75 * g) = 2 ^ g * (2 : ℝ) ^ (-(g : ℝ) / 75) := by
    rw [← Real.rpow_natCast, two_rpow_mul_two_rpow]; grind
  have hxle : x ≤ 2 * 34200 ^ 3 * Yg g := by
    calc x ≤ 2 * (g : ℝ) ^ 3 * (2 : ℝ) ^ ((74 : ℝ) / 75 * g) := by
          exact mul_le_mul_of_nonneg_right (by
              rcases Nat.eq_zero_or_pos g with h | h
              · subst h; simp
              · have : (1 : ℝ) ≤ g := by exact_mod_cast h
                nlinarith) (two_rpow_pos _).le
      _ = 2 * (2 : ℝ) ^ g * ((g : ℝ) ^ 3 * (2 : ℝ) ^ (-(g : ℝ) / 75)) := by grind
      _ ≤ 2 * (2 : ℝ) ^ g * (34200 ^ 3 * (2 : ℝ) ^ (-(g : ℝ) / 76)) :=
          mul_le_mul_of_nonneg_left (slack76_cubic g) (by positivity)
      _ = 2 * 34200 ^ 3 * ((2 : ℝ) ^ g * (2 : ℝ) ^ (-(g : ℝ) / 76)) := by ring
  have hce := Nat.ceil_lt_add_one (show 0 ≤ x by positivity)
  have := one_le_Yg g
  linarith

/-- `1 / (γ'_g + 1) ≤ 2^(-g/5)`. -/
theorem inv_gradeGran_le : 1 / ((gradeGran g) + 1) ≤ (2 : ℝ) ^ (-(g : ℝ) / 5) := by
  refine le_trans ?_ (inv_two_pow_ceilBeta_le g)
  exact one_div_le_one_div_of_le (by positivity) (by
      have : ((2 ^ ceilBeta g : ℕ) : ℝ) ≤ gradeGran g := by exact_mod_cast (by grind)
      grind)

end

set_option hygiene false

local macro "refine_le_trans" : tactic => `(tactic| (
    refine le_trans Nat.cast_div_le ?_
    have hl : (0 : ℝ) ≤ l23c 4 := Nat.cast_nonneg _
    have h2 : 1 ≤ (2 : ℝ) ^ g := auto one_le_pow₀))

section
variable (g : ℕ)

/-- **The chord bound of a normal form of grade `g`** is `O(2^g 2^(-g/5))`. -/
theorem NB_le : (NB g) ≤ 10 * l23c 4 * (2 ^ g * (2 : ℝ) ^ (-(g : ℝ) / 5)) := by
  refine_le_trans
  push_cast
  rw [div_eq_mul_one_div]
  calc (l23c 4 : ℝ) * ((2 : ℝ) ^ (g + 1) + 8) * (1 / ((gradeGran g : ℝ) + 1))
      ≤ (l23c 4 : ℝ) * ((2 : ℝ) ^ (g + 1) + 8) * (2 : ℝ) ^ (-(g : ℝ) / 5) :=
        mul_le_mul_of_nonneg_left (inv_gradeGran_le g) (by positivity)
    _ ≤ (l23c 4 : ℝ) * (10 * (2 : ℝ) ^ g) * (2 : ℝ) ^ (-(g : ℝ) / 5) := by
        rw [pow_succ]
        apply mul_le_mul_of_nonneg_right _ (two_rpow_pos _).le
        apply mul_le_mul_of_nonneg_left _ hl
        linarith
    _ = 10 * l23c 4 * ((2 : ℝ) ^ g * (2 : ℝ) ^ (-(g : ℝ) / 5)) := by ring

/-- **The preprocessing term.** -/
theorem NB_term_le :
    ((NB g * (g + 1) + 1 : ℕ)) ≤ (130 * l23c 4 + 1) * Yg g := by
  have h := NB_le g
  have hY := one_le_Yg g
  have hA := pow_mul_div5_le g
  have hB := pow_mul_lin_le g
  push_cast
  nlinarith

/-- **The chord bound of the coarsened child** is `O(2^g 2^(-g/5))`. -/
theorem FB_le : (FB g) ≤ 18 * l23c 4 * (2 ^ g * (2 : ℝ) ^ (-(g : ℝ) / 5)) := by
  refine_le_trans
  have hg1 : g ≤ ((g - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : g ≤ g - 1 + 1)
  push_cast
  rw [div_eq_mul_one_div]
  calc (l23c 4 : ℝ) * ((2 : ℝ) ^ g + 8) * (1 / ((gradeGran (g - 1) : ℝ) + 1))
      ≤ (l23c 4 : ℝ) * ((2 : ℝ) ^ g + 8) * (2 * (2 : ℝ) ^ (-(g : ℝ) / 5)) :=
        mul_le_mul_of_nonneg_left ((inv_gradeGran_le (g - 1)).trans (by
      have : 2 ^ (-((g - 1 : ℕ) : ℝ) / 5) ≤ (2 : ℝ) ^ (1 + -(g : ℝ) / 5) :=
        two_rpow_le_two_rpow (by linarith)
      rwa [← two_rpow_mul_two_rpow, Real.rpow_one] at this)) (by positivity)
    _ ≤ (l23c 4 : ℝ) * (9 * (2 : ℝ) ^ g) * (2 * (2 : ℝ) ^ (-(g : ℝ) / 5)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hl
        linarith
    _ = 18 * l23c 4 * ((2 : ℝ) ^ g * (2 : ℝ) ^ (-(g : ℝ) / 5)) := by ring

theorem FB_clog : Nat.clog 2 (FB g) ≤ Nat.clog 2 (l23c 4) + g + 4 := by
  have h1 : FB g ≤ l23c 4 * (2 ^ g + 8) := Nat.div_le_self _ _
  have h2 := Nat.clog_mono_right 2 h1
  have h3 := MergeAsm.clog_mul_le (l23c 4) (2 ^ g + 8)
  have h4 : Nat.clog 2 (2 ^ g + 8) ≤ g + 4 := by
    apply Nat.clog_le_of_le_pow
    grind
  omega

/-- **The coarsening term.** -/
theorem FB_term_le : ((FB g * (Nat.clog 2 (FB g) + 1) + 1 : ℕ)) ≤
    (18 * l23c 4 * (Nat.clog 2 (l23c 4) + 17) + 1) * Yg g := by
  have hY := one_le_Yg g
  have hB := pow_mul_lin_le g
  set a := (Nat.clog 2 (l23c 4) : ℝ) with ha
  push_cast
  have e1 : (FB g) * ((Nat.clog 2 (FB g)) + 1) ≤ (FB g) * (a + g + 5) :=
    mul_le_mul_of_nonneg_left (by
      have : ((Nat.clog 2 (FB g) : ℕ)) ≤ ((Nat.clog 2 (l23c 4) + g + 4 : ℕ) : ℝ) := by
        exact_mod_cast (FB_clog g)
      grind) (Nat.cast_nonneg _)
  have e2 : (FB g) * (a + g + 5) ≤
      18 * l23c 4 * (2 ^ g * 2 ^ (-(g : ℝ) / 5)) * (a + g + 5) :=
    mul_le_mul_of_nonneg_right (FB_le g) (by linarith)
  have e4 : 2 ^ g * (g * 2 ^ (-(g : ℝ) / 5)) +
      (a + 5) * (2 ^ g * 2 ^ (-(g : ℝ) / 5)) ≤ (a + 17) * Yg g := by
    have := mul_le_mul_of_nonneg_left (pow_mul_div5_le g) (show 0 ≤ a + 5 by linarith)
    linarith
  nlinarith

end

section
variable (κB κL : ℕ) (κG : ℕ → ℕ) (κO g : ℕ)

/-- The cost of one chain, in natural numbers. -/
theorem stepB_le_nat :
    stepB κB κL κG κO g + 19 ≤ κB * 129 ^ 3 + κL * (lemma41Nat g + 1) +
      κG 4 * (FB g * (Nat.clog 2 (FB g) + 1) + 1) + κO * (NB g * (g + 1) + 1) + 1993 := by
  unfold stepB nfB
  split_ifs with h
  · have h1 : 2 ^ g ≤ 2 ^ 6 := auto Nat.pow_le_pow_right
    have h2 : (2 ^ g + 1) ^ 3 ≤ 129 ^ 3 := auto Nat.pow_le_pow_left _ 3
    have h3 := Nat.mul_le_mul_left κB h2
    omega
  omega

/-- **The cost of one chain of grade `g` is at most `K₁ · 2^g 2^(-g/76)`.** -/
theorem stepB_le :
    ((stepB κB κL κG κO g + 19 : ℕ)) ≤ K1 κB κL κG κO * Yg g := by
  have h' : ((stepB κB κL κG κO g + 19 : ℕ)) ≤ ((κB * 129 ^ 3 + κL * (lemma41Nat g + 1) +
      κG 4 * (FB g * (Nat.clog 2 (FB g) + 1) + 1) + κO * (NB g * (g + 1) + 1) + 1993 : ℕ) : ℝ) := by
    exact_mod_cast (stepB_le_nat κB κL κG κO g)
  have hY := one_le_Yg g
  have hL := lemma41Nat_le g
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℝ, 34200 ^ 3 = Cc := by grind
  rw [hCc] at hL
  have i1 : κB * 129 ^ 3 ≤ κB * 129 ^ 3 * Yg g :=
    le_mul_of_one_le_right (by positivity) hY
  have i2 : κL * ((lemma41Nat g) + 1) ≤ κL * (2 * Cc + 2) * Yg g := by
    have : (lemma41Nat g) + 1 ≤ (2 * Cc + 2) * Yg g := by linarith
    exact (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)).trans_eq (by ring)
  have i3 : (κG 4) * ((FB g * (Nat.clog 2 (FB g) + 1) + 1 : ℕ)) ≤
      κG 4 * (18 * l23c 4 * (Nat.clog 2 (l23c 4) + 17) + 1) * Yg g := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (FB_term_le g) (Nat.cast_nonneg _)
  have i4 : κO * ((NB g * (g + 1) + 1 : ℕ)) ≤ κO * (130 * l23c 4 + 1) * Yg g := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (NB_term_le g) (Nat.cast_nonneg _)
  have hK : K1 κB κL κG κO * Yg g = κB * 129 ^ 3 * Yg g + κL * (2 * Cc + 2) * Yg g +
      κG 4 * (18 * l23c 4 * (Nat.clog 2 (l23c 4) + 17) + 1) * Yg g +
      κO * (130 * l23c 4 + 1) * Yg g + 2000 * Yg g := by grind [K1]
  grind
