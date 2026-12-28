module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvPMath

/-!
# Down-phase pieces (D4), part 8: arithmetic of the cost

* `lemma41Nat_mono`: Lemma 4.1's bound is monotone in the grade;
* `le_lemma41Nat`: `g ≤ lemma41Nat g`;
* `kcost_le`: a normal form of a grade-`g` leaf (`K · 2^⌈βg⌉ ≤ 2520 · 2^g`, from Lemma 2.3)
  has `K (⌈log₂ K⌉ + 1) ≤ 35280 · lemma41Nat g` (the build and the granularity enforcement on it
  stay within Lemma 4.1's bound);
* `kcost_mono`: `K (⌈log₂ K⌉ + 1)` is monotone.
-/

namespace Chazelle.Core.DrvP

@[expose] public section

variable {g g' K K' : ℕ}

theorem lemma41Nat_mono (h : g ≤ g') : lemma41Nat g ≤ lemma41Nat g' := by
  apply Nat.ceil_mono
  have h1 : (g : ℝ) ≤ g' := by exact_mod_cast h
  have h2 : ((Nat.clog 2 g : ℕ) : ℝ) ≤ (Nat.clog 2 g') := by
    exact_mod_cast Nat.clog_mono_right 2 h
  calc g ^ 2 * ((Nat.clog 2 g) + 1) * 2 ^ ((74 : ℝ) / 75 * g)
      ≤ g' ^ 2 * ((Nat.clog 2 g') + 1) * (2 : ℝ) ^ ((74 : ℝ) / 75 * g) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos (by norm_num) _).le
        exact mul_le_mul (by nlinarith) (by linarith) (by linarith) (by positivity)
    _ ≤ g' ^ 2 * ((Nat.clog 2 g') + 1) * (2 : ℝ) ^ ((74 : ℝ) / 75 * g') :=
        mul_le_mul_of_nonneg_left (auto Real.rpow_le_rpow_of_exponent_le _ (by nlinarith)) (by positivity)

/-- The real bound below `lemma41Nat`. -/
theorem real_le_lemma41Nat (g : ℕ) :
    g ^ 2 * ((Nat.clog 2 g) + 1) * (2 : ℝ) ^ ((74 : ℝ) / 75 * g) ≤ lemma41Nat g :=
  Nat.le_ceil _

theorem le_lemma41Nat (g : ℕ) : g ≤ lemma41Nat g := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · omega
  have h1 : 1 ≤ (g : ℝ) := by exact_mod_cast hg
  have : g ≤ (lemma41Nat g : ℝ) := by
    calc g ≤ g ^ 2 * ((Nat.clog 2 g : ℝ) + 1) * 1 := by nlinarith
      _ ≤ _ := by
        apply le_trans _ (real_le_lemma41Nat g)
        exact mul_le_mul_of_nonneg_left (auto Real.one_le_rpow _ (by positivity)) (by positivity)
  exact_mod_cast this

theorem kcost_mono (h : K ≤ K') :
    K * (Nat.clog 2 K + 1) ≤ K' * (Nat.clog 2 K' + 1) :=
  Nat.mul_le_mul h (Nat.add_le_add_right (Nat.clog_mono_right 2 h) 1)

/-- **The size of a grade-`g` normal form against Lemma 4.1's bound.** -/
theorem kcost_le (hg : 1 ≤ g) (hK : K * 2 ^ Cost.ceilBeta g ≤ 2520 * 2 ^ g) :
    K * (Nat.clog 2 K + 1) ≤ 35280 * lemma41Nat g := by
  set cb := Cost.ceilBeta g with hcb
  have hcbg : cb ≤ g := Cost.ceilBeta_le g
  set e := g - cb with he
  have hKe : K ≤ 2520 * 2 ^ e := by
    rw [show 2 ^ g = 2 ^ e * 2 ^ cb by rw [← pow_add]; grind, ← Nat.mul_assoc] at hK
    exact Nat.le_of_mul_le_mul_right hK (Nat.two_pow_pos _)
  have hlog : Nat.clog 2 K ≤ 12 + e := by
    apply Nat.clog_le_of_le_pow
    grind
  have h1 : K * (Nat.clog 2 K + 1) ≤ 2520 * 2 ^ e * (13 + e) :=
    auto Nat.mul_le_mul
  -- the real comparison
  have hcbr : g / 5 ≤ (cb : ℝ) := by
    have := Nat.le_ceil (Cost.beta * g)
    rw [Cost.beta_eq] at this
    grind [Cost.beta]
  have her : e ≤ (74 : ℝ) / 75 * g := by
    rw [he, Nat.cast_sub hcbg]
    grind
  have h2e : ((2 ^ e : ℕ)) ≤ (2 : ℝ) ^ ((74 : ℝ) / 75 * g) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact auto Real.rpow_le_rpow_of_exponent_le
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hreal := real_le_lemma41Nat g
  have := (Nat.cast_le).1 (show ((2520 * 2 ^ e * (13 + e) : ℕ) : ℝ) ≤ ((35280 * lemma41Nat g : ℕ) : ℝ) by
      push_cast
      calc 2520 * 2 ^ e * (13 + e)
          = 2520 * ((2 ^ e : ℕ)) * ((13 + e : ℕ) : ℝ) := by grind
        _ ≤ 2520 * 2 ^ ((74 : ℝ) / 75 * g) *
            (14 * g ^ 2 * ((Nat.clog 2 g) + 1)) := by
          apply mul_le_mul (by linarith) (by
              push_cast
              nlinarith) (by positivity) (by positivity)
        _ = 35280 * (g ^ 2 * ((Nat.clog 2 g) + 1) *
            2 ^ ((74 : ℝ) / 75 * g)) := by ring
        _ ≤ 35280 * (lemma41Nat g) := by linarith)
  omega
