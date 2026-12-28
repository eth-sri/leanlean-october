module

public import Erdos408.Extraction.Sieve.Basic
public import Mathlib.Data.Int.CardIntervalMod

/-!
# Smooth sums in progressions

The input to the progression lemma (PD (7.9)): a sum of `f` over a residue
class modulo `q` in `[1, N]` is `1/q` of the full sum, up to the total
variation `∑ |f(m) - f(m-1)|`, uniformly in `q`. By the Chinese remainder
theorem this applies to the conditions `r ∣ u + 1`, `d ∣ u` with `(r, d) = 1`.
For a cutoff, `f(u) = Φ(u/x)` has total variation `≤ κ M₁ T^{C_Φ}`.
-/

public section

namespace Erdos408

open Filter Finset

namespace Sieve

noncomputable section

/-- The number of `x ∈ [m, N]` with `x ≡ v (mod q)` is `(N + 1 - m) / q + O(1)`. -/
lemma abs_card_modEq_sub_le {q } (hq : 0 < q) (v) {m N } (hm : 1 ≤ m)
    (hmN : m ≤ N + 1) :
    |(#((Icc m N).filter (· ≡ v [MOD q]))) - ((N + 1 - m : ℕ) : ℝ) / q| ≤ 1 := by
  rw [show Icc m N = Ioc (m - 1) N by
      ext x
      simp only [mem_Icc, mem_Ioc]
      omega]
  have h := Nat.Ioc_filter_modEq_card (m - 1) N hq v
  set A : ℚ := (N - v) / q
  set B : ℚ := ((m - 1 : ℕ) - v) / q
  have hAB : A - B = (N + 1 - m : ℕ) / q := by
    simp only [A, B]
    rw [Nat.cast_sub hm, Nat.cast_sub hmN]
    field_simp
    push_cast
    ring
  have hAB0 : 0 ≤ A - B := by rw [hAB]; positivity
  have h1 := Int.floor_le A
  have h2 := Int.lt_floor_add_one A
  have h3 := Int.floor_le B
  have h4 := Int.lt_floor_add_one B
  rw [max_eq_left (by
      have : -1 < (⌊A⌋ - ⌊B⌋ : ℚ) := by push_cast; linarith
      have : (-1 : ℤ) < ⌊A⌋ - ⌊B⌋ := by exact_mod_cast this
      omega)] at h
  have hR := (Rat.cast_le (K := ℝ)).2 (show |(#((Ioc (m - 1) N).filter (· ≡ v [MOD q])) : ℚ) - (N + 1 - m : ℕ) / q| ≤ 1 by
      have hc : (#((Ioc (m - 1) N).filter (· ≡ v [MOD q])) : ℚ) = ((⌊A⌋ - ⌊B⌋ : ℤ) : ℚ) := by
        exact_mod_cast h
      grind)
  push_cast at hR
  exact hR

section
variable {f : ℕ → ℝ} (hf0 : f 0 = 0)
include hf0

/-- `f(u) = ∑_{1 ≤ m ≤ u} (f(m) - f(m-1))` when `f(0) = 0`. -/
lemma eq_sum_Icc_sub (u) :
    f u = ∑ m ∈ Icc 1 u, (f m - f (m - 1)) := by
  induction u with
  | zero => simp [hf0]
  | succ u ih => rw [sum_Icc_succ_top (by omega), ← ih, Nat.add_sub_cancel]; ring

/-- A sum over `[1, N]` restricted by a condition, through the increments of `f`. -/
lemma sum_filter_eq_sum_sub (N) (p)
    [DecidablePred p] :
    ∑ u ∈ (Icc 1 N).filter p, f u =
      ∑ m ∈ Icc 1 N, (f m - f (m - 1)) * #((Icc m N).filter p) := by
  rw [sum_congr rfl fun u _ => eq_sum_Icc_sub hf0 u, sum_comm' (t' := Icc 1 N) (s' := fun m => (Icc m N).filter p)]
  · refine sum_congr rfl fun m _ => ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
  grind

end

/-- A sum over a residue class modulo `q` in `[1, N]` is `1/q` of the full sum, up to the
total variation. -/
lemma abs_sum_modEq_sub_le {q } (hq : 0 < q) (v N : ℕ) {f : ℕ → ℝ} (hf0 : f 0 = 0) :
    |∑ u ∈ (Icc 1 N).filter (· ≡ v [MOD q]), f u - 1 / q * ∑ u ∈ Icc 1 N, f u| ≤
      ∑ m ∈ Icc 1 N, |f m - f (m - 1)| := by
  have hfull : ∑ u ∈ Icc 1 N, f u = ∑ m ∈ Icc 1 N, (f m - f (m - 1)) * ((N + 1 - m : ℕ) : ℝ) := by
    have := sum_filter_eq_sum_sub hf0 N (fun _ => True)
    rw [filter_true_of_mem fun _ _ => trivial] at this
    rw [this]
    simp
  rw [sum_filter_eq_sum_sub hf0, hfull, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  obtain ⟨hm1, hmN⟩ := mem_Icc.1 hm
  rw [show (f m - f (m - 1)) * (#((Icc m N).filter (· ≡ v [MOD q])) : ℝ) -
      1 / q * ((f m - f (m - 1)) * (N + 1 - m : ℕ)) =
      (f m - f (m - 1)) * ((#((Icc m N).filter (· ≡ v [MOD q])) : ℝ) -
        (N + 1 - m : ℕ) / q) by ring, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_card_modEq_sub_le hq v hm1 (by omega : m ≤ N + 1))

/-- By the Chinese remainder theorem, `r ∣ u + 1 ∧ d ∣ u` is a residue class modulo `r d`. -/
lemma exists_modEq_iff {r d } (hr : 0 < r) (hrd : Nat.Coprime r d) :
    ∃ v, ∀ u, r ∣ u + 1 ∧ d ∣ u ↔ u ≡ v [MOD r * d] := by
  obtain ⟨k, hk₁, hk₂⟩ := Nat.chineseRemainder hrd (r - 1) 0
  refine ⟨k, fun u => ?_⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hrd]
  have h1 : r ∣ u + 1 ↔ u ≡ k [MOD r] := by
    rw [← Nat.modEq_zero_iff_dvd]
    constructor
    · intro h
      refine (Nat.ModEq.add_right_cancel' 1 ?_).trans hk₁.symm
      rw [Nat.sub_add_cancel hr]
      exact h.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl).symm
    · intro h
      have := (h.trans hk₁).add_right 1
      rw [Nat.sub_add_cancel hr] at this
      exact this.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl)
  have h2 : d ∣ u ↔ u ≡ k [MOD d] := by
    rw [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => h.trans hk₂.symm, fun h => h.trans hk₂⟩
  grind
