module

public import Erdos408.Extraction.Sieve.Tail
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The error budget (E11)

With `h = 2 ⌈200 s⌉`, `J_c = ⌈1001 s⌉` and `N = ⌈30000 s⌉` bands per cluster
(`C_N = 30000 K`), every error of the extraction is at most `T⁻³⁰⁰`:

* `e^{-h} ≤ T⁻⁴⁰⁰`, `2^{-J_c} ≤ T^{-1001 log 2} ≤ T⁻⁶⁰⁰`, and
  `exp(-N / (12 e)) ≤ T⁻⁶⁰⁰`;
* `1 / L`, `L / z` and `L^{-c'}` are at most `T⁻⁴⁰⁰`, and `J_c ≤ T`.

Each error term is a fixed constant times a power of `T` times one of these
savings (`le_inv_pow_of_le`).
-/

public section

namespace Erdos408

open Real

namespace Sieve

noncomputable section

/-- A term `C T^a A` with saving `A ≤ T^{-b}` and `|C| ≤ T`, `a + 301 ≤ b`, is at
most `T⁻³⁰⁰`. -/
lemma le_inv_pow_of_le {T C A : ℝ} {a b } (hT : 1 ≤ T) (hC : |C| ≤ T) (hA0 : 0 ≤ A)
    (hA : A ≤ (T ^ b)⁻¹) (hab : a + 301 ≤ b) : C * T ^ a * A ≤ (T ^ 300)⁻¹ := by
  refine (show C * T ^ a * A ≤ T * T ^ a * (T ^ b)⁻¹ by
      have : C * T ^ a ≤ T * T ^ a :=
        mul_le_mul_of_nonneg_right ((le_abs_self C).trans hC) (by positivity)
      calc C * T ^ a * A ≤ T * T ^ a * A := mul_le_mul_of_nonneg_right this hA0
        _ ≤ T * T ^ a * (T ^ b)⁻¹ := mul_le_mul_of_nonneg_left hA (by positivity)).trans ?_
  rw [← pow_succ', mul_inv_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity),
    ← pow_add]
  gcongr

/-- `T^{-a} ≤ T^{-b}` as an inverse natural power, for `b ≤ a`. -/
lemma rpow_neg_le_inv_pow {T a : ℝ} {b : ℕ} (hT : 1 ≤ T) (hab : b ≤ a) :
    T ^ (-a) ≤ (T ^ b)⁻¹ := by
  rw [rpow_neg (by linarith), ← rpow_natCast]
  gcongr

/-- E11: the seven error terms of the extraction add up to at most `7 T⁻³⁰⁰`. -/
lemma final_budget {T eh iL Lz j2 e1 Lc J C₂ C₃ C₁₂ C₁₀ : ℝ} (hT : 1 ≤ T)
    (heh0 : 0 ≤ eh) (heh : eh ≤ (T ^ 400)⁻¹) (hiL0 : 0 ≤ iL) (hiL : iL ≤ (T ^ 400)⁻¹)
    (hLz0 : 0 ≤ Lz) (hLz : Lz ≤ (T ^ 400)⁻¹) (hj20 : 0 ≤ j2) (hj2 : j2 ≤ (T ^ 600)⁻¹)
    (he10 : 0 ≤ e1) (he1 : e1 ≤ (T ^ 600)⁻¹) (hLc0 : 0 ≤ Lc) (hLc : Lc ≤ (T ^ 400)⁻¹)
    (hJ : J ≤ T) (hC₂ : |C₂| ≤ T) (hC₃ : |C₃| ≤ T) (hC₁₂ : |C₁₂| ≤ T)
    (hC₁₂0 : 0 ≤ C₁₂) (hC₁₀ : |C₁₀| ≤ T) :
    C₂ * (T ^ 4 * T ^ 22 * eh + T ^ 4 * iL) + C₃ * (T ^ 62 * Lz + T ^ 62 * T ^ 44 * j2) +
        J * (C₁₂ * Lc) + T ^ 62 * (C₁₀ * (T ^ 22 * e1 + iL)) ≤ 7 * (T ^ 300)⁻¹ := by
  have h1 := le_inv_pow_of_le (a := 26) hT hC₂ heh0 heh (by norm_num)
  have h2 := le_inv_pow_of_le (a := 4) hT hC₂ hiL0 hiL (by norm_num)
  have h3 := le_inv_pow_of_le (a := 62) hT hC₃ hLz0 hLz (by norm_num)
  have h4 := le_inv_pow_of_le (a := 106) hT hC₃ hj20 hj2 (by norm_num)
  have h5 := le_inv_pow_of_le (a := 1) hT hC₁₂ hLc0 hLc (by norm_num)
  have h6 := le_inv_pow_of_le (a := 84) hT hC₁₀ he10 he1 (by norm_num)
  have h7 := le_inv_pow_of_le (a := 62) hT hC₁₀ hiL0 hiL (by norm_num)
  have h5' : J * (C₁₂ * Lc) ≤ C₁₂ * T ^ 1 * Lc := by
    rw [pow_one, mul_comm C₁₂ T, mul_assoc]
    gcongr
  grind
