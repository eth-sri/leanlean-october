module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Erdos408.OneSided.Moment.RootReplacement.Grid
public import Erdos408.OneSided.Moment.RootReplacement.BoundaryCount
public import Erdos408.OneSided.Moment.RootReplacement.Mass

/-!
# The final budget

The totals of `blueprint/one_sided_type_ii.md` §5.4, as a statement about real numbers. With
`L = log x`, `T = ⌈L^{0.76}⌉`, the coefficient mass `exp(L^{0.74})`, and the per-configuration
error of `norm_sum_positions_sub_le`:

* **gap**: `60 σ^T / T!` with `σ ≤ K (L^{1/2} + 3)`, at most `exp(-0.25 L^{0.76} log L)`;
* **discrepancy**: `15 n³ (n_P + 1)^T C₀ p_max^{6(a + T)} m^{-1/5}`, at most
  `exp(C_K L^{0.96}) m^{-1/8}`, where `log m ≥ L^{0.99}`;
* **boundary**: `b (4 n⁻³ + C₀ m^{-1/5})` with `b ≤ n² exp(L^{1/2})` bad cubes, at most
  `exp(2 L^{1/2}) m^{-1/40}`;
* **upper faces**: `(16U + 2V + 2)/(UV) ≤ 20/m`.

The total, times `exp(L^{0.74})`, is eventually below `exp(-L^{0.76})`. The gap is the binding
term. The proofs write every power of `L` as a power of `ℓ = L^{1/100}` (`budget_gap`,
`budget_discrepancy`, `budget_boundary`, `budget_faces` bound each term by `exp(-ℓ^76) / 4`), and
all exponent comparisons follow from `ℓ` exceeding a constant depending on `K` and `C₀`.
-/

@[expose] public noncomputable section

namespace Erdos408.OneSided

section
open Filter

/-- A nonnegative multiple of an exponential is at most a quarter of `exp (-τ)` once the
exponent, shifted by `τ` and by `log (4c + 1)`, is nonpositive. -/
theorem mul_exp_le_exp_neg_div_four {c y τ : ℝ} (hc : 0 ≤ c)
    (h : y + τ + Real.log (4 * c + 1) ≤ 0) : c * Real.exp y ≤ Real.exp (-τ) / 4 := by
  have h1 : (4 * c + 1) * Real.exp y ≤ Real.exp (-τ) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 4 * c + 1), ← Real.exp_add]
    exact Real.exp_le_exp.2 <| by linarith
  have h2 := Real.exp_pos y
  nlinarith

/-- **Domination by `ℓ^99`**: once `ℓ ≥ 1` exceeds `40 (A + B)`, the quantity `A + B ℓ^96` is at
most `ℓ^99 / 40`. -/
theorem add_mul_pow_le_pow_div {ℓ A B : ℝ} (hA : 0 ≤ A) (hℓ : 1 ≤ ℓ)
    (h : 40 * (A + B) ≤ ℓ) : A + B * ℓ ^ 96 ≤ ℓ ^ 99 / 40 := by
  have h96 : 1 ≤ ℓ ^ 96 := one_le_pow₀ hℓ
  have h1 : 40 * (A + B) * ℓ ^ 96 ≤ ℓ ^ 3 * ℓ ^ 96 :=
    mul_le_mul_of_nonneg_right (h.trans <| le_self_pow₀ hℓ <| by norm_num) <| by positivity
  nlinarith

/-- **The gap term**: with `T = ⌈ℓ^76⌉`, `σ ≤ K (ℓ^50 + 3)` and `ℓ ≥ max(241, 4e⁴K)`, the
coefficient mass times `60 σ^T / T!` is at most `exp(-ℓ^76) / 4`. Here `ℓ = L^{1/100}`. -/
theorem budget_gap (K : ℕ) {ℓ σ : ℝ} (hℓK : 4 * Real.exp 4 * K ≤ ℓ) (hℓ241 : 241 ≤ ℓ)
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ K * (ℓ ^ 50 + 3)) :
    Real.exp (ℓ ^ 74) * (15 * (4 * σ ^ ⌈ℓ ^ 76⌉₊ / ((⌈ℓ ^ 76⌉₊).factorial : ℝ))) ≤
      Real.exp (-ℓ ^ 76) / 4 := by
  have hℓ : 1 ≤ ℓ := by linarith
  set τ := ℓ ^ 76 with hτ
  set T := ⌈τ⌉₊ with hT
  have hτT := Nat.le_ceil τ
  have hℓτ : ℓ ≤ τ := le_self_pow₀ hℓ <| by norm_num
  have h74 : ℓ ^ 74 ≤ τ := pow_le_pow_right₀ hℓ <| by norm_num
  have hT0 : (0 : ℝ) < T := by linarith
  -- step: `T! ≥ (T / e)^T`, so `σ^T / T! ≤ (e σ / T)^T`
  have h1 : σ ^ T / (T.factorial : ℝ) ≤ (Real.exp 1 * σ / T) ^ T := by
    exact le_of_eq_of_le
      (by
          rw [div_pow]; field_simp)
      <| le_of_le_of_eq
        (mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (x := (T : ℝ)) hT0.le T) <| pow_nonneg (div_nonneg hσ0 hT0.le) T)
        <| by
          rw [← Real.exp_one_pow, ← mul_pow]; congr 1; ring
  -- step: `e σ / T ≤ e⁻³`
  have h2 : Real.exp 1 * σ / T ≤ Real.exp (-3) := by
    rw [div_le_iff₀ hT0]
    have hσ4 : σ ≤ K * (4 * ℓ ^ 50) := by
      have : (1 : ℝ) ≤ ℓ ^ 50 := one_le_pow₀ hℓ
      exact le_trans hσ <| by gcongr; linarith
    have h51 : ℓ * ℓ ^ 50 ≤ τ := by
      rw [← pow_succ']; exact pow_le_pow_right₀ hℓ <| by norm_num
    have he : Real.exp 1 = Real.exp (-3) * Real.exp 4 := by
      rw [← Real.exp_add]; norm_num
    calc _ ≤ Real.exp 1 * (K * (4 * ℓ ^ 50)) := by gcongr
      _ = Real.exp (-3) * (4 * Real.exp 4 * K * ℓ ^ 50) := by rw [he]; ring
      _ ≤ Real.exp (-3) * (ℓ * ℓ ^ 50) := by gcongr
      _ ≤ Real.exp (-3) * τ := by gcongr
    gcongr
  -- step: hence `σ^T / T! ≤ e^{-3T}`
  have h3 : σ ^ T / (T.factorial : ℝ) ≤ Real.exp (T * (-3)) := by
    rw [Real.exp_nat_mul]
    exact h1.trans <| pow_le_pow_left₀ (by positivity) h2 T
  have hlog : Real.log (4 * 60 + 1) ≤ 240 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 * 60 + 1)
    linarith
  calc _ =
        60 * (Real.exp (ℓ ^ 74) * (σ ^ T / (T.factorial : ℝ))) := by ring
    _ ≤ 60 * (Real.exp (ℓ ^ 74) * Real.exp (T * (-3))) := by gcongr
    _ ≤ Real.exp (-τ) / 4 := le_of_eq_of_le (by rw [Real.exp_add]) <| mul_exp_le_exp_neg_div_four (by norm_num) <| by linarith

/-- **The upper faces**: for `m ≥ exp(ℓ^99)` and `U, V ≥ m`, the coefficient mass times
`(16U + 2V + 2)/(UV) ≤ 20/m` is at most `exp(-ℓ^76) / 4`. -/
theorem budget_faces {ℓ m U V : ℝ} (hℓ : 1 ≤ ℓ) (hm : Real.exp (ℓ ^ 99) ≤ m) (hU : m ≤ U)
    (hV : m ≤ V) (h : 2 * ℓ ^ 96 + Real.log 81 ≤ ℓ ^ 99) :
    Real.exp (ℓ ^ 74) * ((16 * U + 2 * V + 2) / (U * V)) ≤ Real.exp (-ℓ ^ 76) / 4 := by
  have hm1 := Real.one_le_exp (by positivity) |>.trans hm
  have hU1 := hm1.trans hU
  have hV1 := hm1.trans hV
  -- step: the faces are at most `20 / m ≤ 20 exp(-ℓ^99)`
  have hmexp : 1 / m ≤ Real.exp (-ℓ ^ 99) := by
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos _) hm
  have h1 : (16 * U + 2 * V + 2) / (U * V) ≤ 20 * (1 / m) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) <| by positivity]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ U) (by linarith : (0 : ℝ) ≤ V - m),
      mul_nonneg (by linarith : (0 : ℝ) ≤ V) (by linarith : (0 : ℝ) ≤ U - m),
      mul_nonneg (by linarith : (0 : ℝ) ≤ V) (by linarith : (0 : ℝ) ≤ U - 1)]
  have h74 : ℓ ^ 74 ≤ ℓ ^ 96 := pow_le_pow_right₀ hℓ <| by norm_num
  have h76 : ℓ ^ 76 ≤ ℓ ^ 96 := pow_le_pow_right₀ hℓ <| by norm_num
  calc _ ≤
        Real.exp (ℓ ^ 74) * (20 * Real.exp (-ℓ ^ 99)) := by gcongr; exact h1.trans <| by gcongr
    _ = 20 * Real.exp (ℓ ^ 74 + -ℓ ^ 99) := by rw [Real.exp_add]; ring
    _ ≤ _ :=
        mul_exp_le_exp_neg_div_four (by norm_num) <| by norm_num; linarith

/-- **The discrepancy term**: with `s = m^{1/40} ≥ exp(ℓ^99/40)`, `s ≤ n ≤ 2s`, `μ ≤ s⁻⁸`
(standing for `min(U, V)^{-1/5}`), `n_P ≤ K exp(2ℓ^20)`, `p_max ≤ exp(2ℓ^20)`,
`a ≤ (ℓ^50 + 3) K (ℓ + 1)` and `T ≤ ℓ^76 + 1`, the coefficient mass times
`15 n³ (n_P + 1)^T C₀ p_max^{6(a + T)} μ ≤ 120 C₀ exp((98K + 28) ℓ^96) / s` is at most
`exp(-ℓ^76) / 4`. -/
theorem budget_discrepancy (K : ℕ) {ℓ s n μ C₀ nP pmax : ℝ} (a T : ℕ) (hℓ : 1 ≤ ℓ)
    (hC₀ : 0 ≤ C₀) (hs : Real.exp (ℓ ^ 99 / 40) ≤ s) (hns : n ≤ 2 * s) (hn0 : 0 ≤ n)
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / s ^ 8) (hnP0 : 0 ≤ nP) (hnP : nP ≤ K * Real.exp (2 * ℓ ^ 20))
    (hp1 : 1 ≤ pmax) (hp : pmax ≤ Real.exp (2 * ℓ ^ 20))
    (ha : (a : ℝ) ≤ (ℓ ^ 50 + 3) * (K * (ℓ + 1))) (hT : (T : ℝ) ≤ ℓ ^ 76 + 1)
    (h : (98 * K + 30) * ℓ ^ 96 + Real.log (480 * C₀ + 1) ≤ ℓ ^ 99 / 40) :
    Real.exp (ℓ ^ 74) * (15 * (n ^ 3 * (nP + 1) ^ T * C₀ * pmax ^ (6 * (a + T)) * μ)) ≤
      Real.exp (-ℓ ^ 76) / 4 := by
  have hs1 : 1 ≤ s := Real.one_le_exp (by positivity) |>.trans hs
  have hs0 : 0 < s := by linarith
  have hsexp : 1 / s ≤ Real.exp (-(ℓ ^ 99 / 40)) := by
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos _) hs
  -- step: `n³ μ ≤ 8 / s⁵ ≤ 8 exp(-ℓ^99/40)`
  have h1 : n ^ 3 * μ ≤ 8 * Real.exp (-(ℓ ^ 99 / 40)) := by
    have e1 : (2 * s) ^ 3 * (1 / s ^ 8) = 8 / s ^ 5 := by field_simp; ring
    calc n ^ 3 * μ ≤ (2 * s) ^ 3 * (1 / s ^ 8) :=
          mul_le_mul (pow_le_pow_left₀ hn0 hns 3) hμ hμ0 <| by positivity
      _ = 8 / s ^ 5 := e1
      _ ≤ 8 / s := div_le_div_of_nonneg_left (by norm_num) hs0 <| le_self_pow₀ hs1 <| by norm_num
      _ = 8 * (1 / s) := by ring
      _ ≤ 8 * Real.exp (-(ℓ ^ 99 / 40)) := by gcongr
  -- step: `n_P + 1 ≤ (K + 1) exp(2ℓ^20) ≤ exp(K + 2ℓ^20)`
  have h2 : nP + 1 ≤ Real.exp (K + 2 * ℓ ^ 20) := by
    have : 1 ≤ Real.exp (2 * ℓ ^ 20) := Real.one_le_exp <| by positivity
    calc nP + 1 ≤ (K + 1) * Real.exp (2 * ℓ ^ 20) := by linarith
      _ ≤ Real.exp K * Real.exp (2 * ℓ ^ 20) := by gcongr; exact Real.add_one_le_exp _
      _ = Real.exp (K + 2 * ℓ ^ 20) := Real.exp_add _ _ |>.symm
  -- step: the term is at most `120 C₀ exp(ℓ^74 - ℓ^99/40 + T (K + 2ℓ^20) + 12 (a + T) ℓ^20)`
  have h3 : Real.exp (ℓ ^ 74) *
        (15 * (n ^ 3 * (nP + 1) ^ T * C₀ * pmax ^ (6 * (a + T)) * μ)) ≤
      120 * C₀ * Real.exp (ℓ ^ 74 + -(ℓ ^ 99 / 40) + T * (K + 2 * ℓ ^ 20) +
        ((6 * (a + T) : ℕ) : ℝ) * (2 * ℓ ^ 20)) := by
    calc Real.exp (ℓ ^ 74) *
          (15 * (n ^ 3 * (nP + 1) ^ T * C₀ * pmax ^ (6 * (a + T)) * μ)) =
          15 * C₀ * Real.exp (ℓ ^ 74) * (n ^ 3 * μ * ((nP + 1) ^ T * pmax ^ (6 * (a + T)))) := by
          ring
      _ ≤ 15 * C₀ * Real.exp (ℓ ^ 74) * (8 * Real.exp (-(ℓ ^ 99 / 40)) *
          (Real.exp (K + 2 * ℓ ^ 20) ^ T * Real.exp (2 * ℓ ^ 20) ^ (6 * (a + T)))) := by
          gcongr
      _ = 120 * C₀ * Real.exp (ℓ ^ 74 + -(ℓ ^ 99 / 40) + T * (K + 2 * ℓ ^ 20) +
          ((6 * (a + T) : ℕ) : ℝ) * (2 * ℓ ^ 20)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_add, Real.exp_add, Real.exp_add]
          ring
  -- step: the exponent is at most `(98K + 28) ℓ^96 + ℓ^74 - ℓ^99/40`
  have h96 : 1 ≤ ℓ ^ 96 := one_le_pow₀ hℓ
  have h74 : ℓ ^ 74 ≤ ℓ ^ 96 := pow_le_pow_right₀ hℓ <| by norm_num
  have h76 : ℓ ^ 76 ≤ ℓ ^ 96 := pow_le_pow_right₀ hℓ <| by norm_num
  have h761 : 1 ≤ ℓ ^ 76 := one_le_pow₀ hℓ
  have hT2 : (T : ℝ) ≤ 2 * ℓ ^ 76 := by linarith
  have ha8 : (a : ℝ) ≤ 8 * K * ℓ ^ 76 := by
    have h50 : 1 ≤ ℓ ^ 50 := one_le_pow₀ hℓ
    have h51 : ℓ ^ 50 * ℓ ≤ ℓ ^ 76 := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hℓ <| by norm_num
    calc (a : ℝ) ≤ (ℓ ^ 50 + 3) * (K * (ℓ + 1)) := ha
      _ ≤ 4 * ℓ ^ 50 * (K * (2 * ℓ)) := by gcongr <;> linarith
      _ = 8 * K * (ℓ ^ 50 * ℓ) := by ring
      _ ≤ 8 * K * ℓ ^ 76 := by gcongr
  have e96 : ℓ ^ 76 * ℓ ^ 20 = ℓ ^ 96 := by ring
  have hTK : (T : ℝ) * K ≤ 2 * K * ℓ ^ 96 := by
    calc (T : ℝ) * K ≤ 2 * ℓ ^ 76 * K := by gcongr
      _ ≤ 2 * ℓ ^ 96 * K := by gcongr
      _ = 2 * K * ℓ ^ 96 := by ring
  have hTl : (T : ℝ) * ℓ ^ 20 ≤ 2 * ℓ ^ 96 := by
    calc (T : ℝ) * ℓ ^ 20 ≤ 2 * ℓ ^ 76 * ℓ ^ 20 := by gcongr
      _ = 2 * ℓ ^ 96 := by rw [mul_assoc, e96]
  have hal : (a : ℝ) * ℓ ^ 20 ≤ 8 * K * ℓ ^ 96 := by
    calc (a : ℝ) * ℓ ^ 20 ≤ 8 * K * ℓ ^ 76 * ℓ ^ 20 := by gcongr
      _ = 8 * K * ℓ ^ 96 := by rw [mul_assoc, e96]
  have hlog : 4 * (120 * C₀) + 1 = 480 * C₀ + 1 := by ring
  refine h3.trans <| mul_exp_le_exp_neg_div_four (by positivity) ?_
  rw [hlog]
  push_cast
  linarith

/-- **The boundary term**: with `s = m^{1/40} ≥ exp(ℓ^99/40)`, `s ≤ n ≤ 2s`,
`μ ≤ s⁻⁸` (standing for `min(U, V)^{-1/5}`) and `b ≤ n² exp(ℓ^50)` bad cubes, the coefficient mass
times `b (4 n⁻³ + C₀ μ) ≤ (4 + 4C₀) exp(ℓ^50) / s` is at most `exp(-ℓ^76) / 4`. -/
theorem budget_boundary {ℓ s n b μ C₀ : ℝ} (hℓ : 1 ≤ ℓ) (hC₀ : 0 ≤ C₀)
    (hs : Real.exp (ℓ ^ 99 / 40) ≤ s) (hsn : s ≤ n) (hns : n ≤ 2 * s) (hμ0 : 0 ≤ μ)
    (hμ : μ ≤ 1 / s ^ 8) (hb : b ≤ n ^ 2 * Real.exp (ℓ ^ 50))
    (h : 3 * ℓ ^ 96 + Real.log (16 * C₀ + 17) ≤ ℓ ^ 99 / 40) :
    Real.exp (ℓ ^ 74) * (b * (4 / n ^ 3 + C₀ * μ)) ≤ Real.exp (-ℓ ^ 76) / 4 := by
  have hs1 := Real.one_le_exp (by positivity) |>.trans hs
  have hs0 : 0 < s := by linarith
  have hn0 : 0 < n := by linarith
  have hsexp : 1 / s ≤ Real.exp (-(ℓ ^ 99 / 40)) := by
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos _) hs
  -- step: `n² (4 n⁻³ + C₀ s⁻⁸) ≤ (4 + 4 C₀) / s`
  have h1 : n ^ 2 * (4 / n ^ 3 + C₀ * (1 / s ^ 8)) ≤ (4 + 4 * C₀) * (1 / s) := by
    have e1 : n ^ 2 * (4 / n ^ 3 + C₀ * (1 / s ^ 8)) = 4 / n + C₀ * (n ^ 2 / s ^ 8) := by
      field_simp
    have h4 : 4 / n ≤ 4 / s := div_le_div_of_nonneg_left (by norm_num) hs0 hsn
    have hn2 : n ^ 2 / s ^ 8 ≤ 4 / s := by
      rw [div_le_div_iff₀ (by positivity) hs0]
      have : n ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ hn0.le hns 2
      have : s ^ 3 ≤ s ^ 8 := pow_le_pow_right₀ hs1 <| by norm_num
      nlinarith
    rw [e1]
    calc _ ≤ 4 / s + C₀ * (4 / s) := by gcongr
      _ = _ := by ring
  have h2 : b * (4 / n ^ 3 + C₀ * μ) ≤
      Real.exp (ℓ ^ 50) * ((4 + 4 * C₀) * Real.exp (-(ℓ ^ 99 / 40))) := by
    calc b * (4 / n ^ 3 + C₀ * μ) ≤
          n ^ 2 * Real.exp (ℓ ^ 50) * (4 / n ^ 3 + C₀ * (1 / s ^ 8)) := by
          apply mul_le_mul hb _ (by positivity) <| by positivity
          gcongr
      _ = Real.exp (ℓ ^ 50) * (n ^ 2 * (4 / n ^ 3 + C₀ * (1 / s ^ 8))) := by ring
    exact mul_le_mul_of_nonneg_left (h1.trans <| by gcongr) <| by positivity
  have h74 : ℓ ^ 74 ≤ ℓ ^ 96 := pow_le_pow_right₀ hℓ <| by norm_num
  have h76 : ℓ ^ 76 ≤ ℓ ^ 96 := pow_le_pow_right₀ hℓ <| by norm_num
  have h50 : ℓ ^ 50 ≤ ℓ ^ 96 := pow_le_pow_right₀ hℓ <| by norm_num
  have hlog : 4 * (4 + 4 * C₀) + 1 = 16 * C₀ + 17 := by ring
  calc _ ≤
        Real.exp (ℓ ^ 74) * (Real.exp (ℓ ^ 50) * ((4 + 4 * C₀) * Real.exp (-(ℓ ^ 99 / 40)))) := by
        gcongr
    _ = (4 + 4 * C₀) * Real.exp (ℓ ^ 74 + ℓ ^ 50 + -(ℓ ^ 99 / 40)) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ _ :=
        mul_exp_le_exp_neg_div_four (by positivity) <| by rw [hlog]; linarith

/-- **The budget of root replacement**: eventually in `x`, for all parameters in the ranges
of §5.4, the coefficient mass times the per-configuration error is below `exp(-L^{0.76})`. -/
theorem eventually_budget (K : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∀ᶠ x : ℝ in atTop, ∀ (n a : ℕ) (m U V σ nP pmax b : ℝ), 1 ≤ n →
      (n : ℝ) ≤ 2 * m ^ᵣ (1 / 40) → m ^ᵣ (1 / 40) ≤ n →
      Real.exp (Real.log x ^ᵣ (99 / 100)) ≤ m → m ≤ U → m ≤ V →
      0 ≤ σ → σ ≤ K * (Real.log x ^ᵣ (1 / 2) + 3) →
      0 ≤ nP → nP ≤ K * Real.exp (2 * Real.log x ^ᵣ (1 / 5)) →
      1 ≤ pmax → pmax ≤ Real.exp (2 * Real.log x ^ᵣ (1 / 5)) →
      (a : ℝ) ≤ (Real.log x ^ᵣ (1 / 2) + 3) * (K * (Real.log x ^ᵣ (1 / 100) + 1)) →
      0 ≤ b → b ≤ (n : ℝ) ^ 2 * Real.exp (Real.log x ^ᵣ (1 / 2)) →
      Real.exp (Real.log x ^ᵣ (74 / 100)) *
          (15 * (4 * σ ^ ⌈Real.log x ^ᵣ (76 / 100)⌉₊ /
                (⌈Real.log x ^ᵣ (76 / 100)⌉₊).factorial +
              (n : ℝ) ^ 3 * (nP + 1) ^ ⌈Real.log x ^ᵣ (76 / 100)⌉₊ * C₀ *
                pmax ^ (6 * (a + ⌈Real.log x ^ᵣ (76 / 100)⌉₊)) * min U V ^ (-(1 / 5 : ℝ))) +
            b * (4 / (n : ℝ) ^ 3 + C₀ * min U V ^ (-(1 / 5 : ℝ))) +
            (16 * U + 2 * V + 2) / (U * V)) ≤
        Real.exp (-Real.log x ^ᵣ (76 / 100)) := by
  -- step: the threshold for `ℓ = L^{1/100}`
  set A : ℝ := Real.log 81 + Real.log (16 * C₀ + 17) + Real.log (480 * C₀ + 1) with hA
  set M : ℝ := 241 + 4 * Real.exp 4 * K + 40 * (A + (98 * K + 30)) with hM
  have hlog81 : 0 ≤ Real.log 81 := Real.log_nonneg <| by norm_num
  have hlog16 : 0 ≤ Real.log (16 * C₀ + 17) := Real.log_nonneg <| by linarith
  have hlog480 : 0 ≤ Real.log (480 * C₀ + 1) := Real.log_nonneg <| by linarith
  have hA0 : 0 ≤ A := by positivity
  have hlim : Tendsto (Real.log · ^ᵣ (1 / 100)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num) |>.comp Real.tendsto_log_atTop
  filter_upwards [hlim.eventually_ge_atTop M, eventually_ge_atTop 1] with x hxM hx1
  intro n a m U V σ nP pmax b hn1 hn2 hn3 hm hmU hmV hσ0 hσ hnP0 hnP hp1 hp ha hb0 hb
  -- step: rewrite every power of `L` as a power of `ℓ = L^{1/100}`
  set ℓ := Real.log x ^ᵣ (1 / 100) with hℓ
  have hpow : ∀ k : ℕ, Real.log x ^ ((k : ℝ) / 100) = ℓ ^ k := fun k => by
    rw [hℓ, ← Real.rpow_mul_natCast <| Real.log_nonneg hx1]; congr 1; ring
  have h20 : Real.log x ^ᵣ (1 / 5) = ℓ ^ 20 := by
    rw [show (1 / 5 : ℝ) = ((20 : ℕ) : ℝ) / 100 by norm_num, hpow]
  have h50 : Real.log x ^ᵣ (1 / 2) = ℓ ^ 50 := by
    rw [show (1 / 2 : ℝ) = ((50 : ℕ) : ℝ) / 100 by norm_num, hpow]
  have h74 : Real.log x ^ᵣ (74 / 100) = ℓ ^ 74 := by
    rw [show (74 / 100 : ℝ) = ((74 : ℕ) : ℝ) / 100 by norm_num, hpow]
  have h76 : Real.log x ^ᵣ (76 / 100) = ℓ ^ 76 := by
    rw [show (76 / 100 : ℝ) = ((76 : ℕ) : ℝ) / 100 by norm_num, hpow]
  have h99 : Real.log x ^ᵣ (99 / 100) = ℓ ^ 99 := by
    rw [show (99 / 100 : ℝ) = ((99 : ℕ) : ℝ) / 100 by norm_num, hpow]
  rw [h74, h76]
  rw [h99] at hm
  rw [h50] at hσ hb ha
  rw [h20] at hnP hp
  -- step: the consequences of `ℓ ≥ M`
  have hexp4 : 0 ≤ 4 * Real.exp 4 * K := by positivity
  have hℓ241 : 241 ≤ ℓ := by linarith
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hℓK : 4 * Real.exp 4 * K ≤ ℓ := by linarith
  have hdom := add_mul_pow_le_pow_div (B := 98 * K + 30) hA0 hℓ1 <| by linarith
  have hKℓ : 0 ≤ (K : ℝ) * ℓ ^ 96 := by positivity
  have hℓ96 : 0 ≤ ℓ ^ 96 := by positivity
  -- step: `s = m^{1/40}` and `min(U, V)^{-1/5} ≤ s⁻⁸`
  have hm0 := Real.exp_pos _ |>.trans_le hm
  have hs : Real.exp (ℓ ^ 99 / 40) ≤ m ^ᵣ (1 / 40) := by
    rw [div_eq_mul_one_div, Real.exp_mul]
    exact Real.rpow_le_rpow (Real.exp_pos _).le hm <| by norm_num
  have hμ0 : 0 ≤ min U V ^ (-(1 / 5 : ℝ)) :=
    Real.rpow_nonneg (le_min (hm0.le.trans hmU) <| hm0.le.trans hmV) _
  have hμ : min U V ^ (-(1 / 5 : ℝ)) ≤ 1 / (m ^ᵣ (1 / 40)) ^ 8 := le_of_le_of_eq (Real.rpow_le_rpow_of_nonpos hm0 (le_min hmU hmV) <| by norm_num) <| by
          rw [Real.rpow_neg hm0.le, ← Real.rpow_mul_natCast hm0.le, one_div]; norm_num
  -- step: the four terms
  have hgap := budget_gap K hℓK hℓ241 hσ0 hσ
  have hdisc := budget_discrepancy K a ⌈ℓ ^ 76⌉₊ hℓ1 hC₀ hs hn2 (by positivity) hμ0 hμ hnP0
    hnP hp1 hp ha (Nat.ceil_lt_add_one <| by positivity).le <| by linarith
  have hbd := budget_boundary hℓ1 hC₀ hs hn3 hn2 hμ0 hμ hb <| by linarith
  have hfaces := budget_faces hℓ1 hm hmU hmV <| by linarith
  linarith

end

/-!
# Boundary cubes

RR6 of `blueprint/one_sided_type_ii.md` §15. For a live configuration with `c(ω) ≠ 0`, the
archimedean indicator `A(ω, ·)` is constant on the roots of every cube except at most
`n² exp(L^{1/2})` of them (`badCubes`). A cube on which `A` is not constant meets

* a face of the box condition of some visit: `u τ(z_j) ∈ {U, 16U}` or
  `v τ(z_j) + z_{j,2}/u ∈ {V, 2V}`. On the box `τ(z_j) ∈ [1/16, 16]`, and the slope argument
  of `det:tube` gives `|z_{j,2}| ≤ 2560 N H`, so each face meets `O(n² (1 + |z_{j,2}|))` cubes;
* or a breakpoint of the good-state tests of some visit in `r`. The transported ratio
  `r ↦ τ(w)/τ(z)` is monotone with derivative `τ(z)^{-2} ≤ 256`, and the tests depend only on
  finitely many comparisons `‖m ρ‖ ≶ θ` with `|m| ≤ exp(C_K L^{0.21})`, each changing at most
  `256 |m| + 1` times.

PD (3.31)–(3.32) and the boundary cubes in the proof of Lemma 3.4; the counts are those of
the budget table of §5.4. The classification of the bad cubes of one visit and the counts are
in `BoundaryCount.lean`; here a bad cube is traced to one visit (`badCubes_subset`) and the
counts are summed over the `N + 1` visits, with the sizes of `det:tube` (`tube_of_live`,
`confCoeff_ne_zero_imp`).
-/

section
open Filter Finset
variable {K : ℕ}

open scoped Classical in
/-- The cubes on whose roots the indicator of `ω` is not constant, equal to its value at the
lower corner. -/
def badCubes (x : ℝ) (d : Data K) (Y d₀ : ℝ) (n : ℕ) (ω : Conf x d Y d₀) :
    Finset (ℕ × ℕ × ℕ) :=
  cubeIndices n |>.filter fun i => ∃ P₀ ∈ cubeRoots (d₀ * Y * d.Hm) d.Hn n i,
    confInd x d Y d₀ ω P₀.1 P₀.2 ((rootC P₀.1 P₀.2 : ℝ) / P₀.1) ≠
      confInd x d Y d₀ ω (d₀ * Y * d.Hm * (1 + i.1 / n)) (d.Hn * (1 + i.2.1 / n)) (i.2.2 / n)

/-- The integer roots of a cube lie in the real cube. -/
theorem inCube_of_mem_cubeRoots {U V : ℝ} {n : ℕ} {i : ℕ × ℕ × ℕ} {P₀ : ℕ × ℕ}
    (hP₀ : P₀ ∈ cubeRoots U V n i) :
    InCube U V n i P₀.1 P₀.2 <| (rootC P₀.1 P₀.2 : ℝ) / P₀.1 := by
  obtain ⟨hmem, -, h₂, h₄, h₅, h₆⟩ := mem_filter.1 hP₀
  obtain ⟨h₁, h₃⟩ := mem_product.1 hmem
  exact ⟨Nat.ceil_le.1 (mem_Icc.1 h₁).1, h₂, Nat.ceil_le.1 (mem_Icc.1 h₃).1, h₄, h₅, h₆⟩

/-- The lower corner of a cube lies in the real cube. -/
theorem inCube_corner {U V : ℝ} (hU : 0 < U) (hV : 0 < V) {n : ℕ} (hn : 1 ≤ n)
    (i : ℕ × ℕ × ℕ) :
    InCube U V n i (U * (1 + i.1 / n)) (V * (1 + i.2.1 / n)) <| i.2.2 / n := by
  have h : ∀ a : ℝ, a / n < (a + 1) / n := fun a => div_lt_div_of_pos_right (by linarith) <| by exact_mod_cast hn
  refine ⟨by rw [mul_comm], ?_, by rw [mul_comm], ?_, le_rfl, h _⟩
  · rw [mul_comm]
    bound
  · rw [mul_comm]
    bound

open scoped Classical in
/-- A bad cube is made bad by some visit: the indicator of one visit differs between a root
of the cube and its corner, so `visitBad_of_ne` applies. -/
theorem badCubes_subset (x : ℝ) (d : Data K) {Y d₀ : ℝ} (hU : 0 < d₀ * Y * d.Hm)
    (hV : 0 < d.Hn) {n : ℕ} (hn : 1 ≤ n) (ω : Conf x d Y d₀) :
    badCubes x d Y d₀ n ω ⊆ univ.biUnion fun j => cubeIndices n |>.filter
      <| VisitBad x d Y (d₀ * Y * d.Hm) d.Hn (ω j).1.2 n (ω j).1.1.1 := by
  intro i hi
  unfold badCubes at hi
  obtain ⟨hi, P₀, hP₀, hne⟩ := mem_filter.1 hi
  -- step: some visit indicator differs
  obtain ⟨j, hj⟩ : ∃ j, visitInd x d Y d₀ P₀.1 P₀.2 ((rootC P₀.1 P₀.2 : ℝ) / P₀.1) (ω j) ≠
      visitInd x d Y d₀ (d₀ * Y * d.Hm * (1 + i.1 / n)) (d.Hn * (1 + i.2.1 / n)) (i.2.2 / n)
        (ω j) := by
    by_contra h
    push Not at h
    exact hne <| prod_congr rfl fun j _ => h j
  have hiff := fun h => hj <| by exact if_congr h rfl rfl
  obtain ⟨hi₁, hi₂, hi₃⟩ : i.1 < 15 * n ∧ i.2.1 < n ∧ i.2.2 < n := by
    simp only [cubeIndices, mem_product, mem_range] at hi
    exact hi
  exact mem_biUnion.2 ⟨j, mem_univ _, mem_filter.2 ⟨hi, visitBad_of_ne hU hV hn hi₁ hi₂ hi₃ _
    (inCube_of_mem_cubeRoots hP₀) (inCube_corner hU hV hn i) hiff⟩⟩

/-- **RR6 (boundary cubes)**: eventually, a live configuration with `c(ω) ≠ 0` has at most
`n² exp(L^{1/2})` bad cubes, for every `n ≥ 1`. -/
theorem eventually_card_badCubes_le {C CX alo ahi g : ℝ} (hahi : ahi < 1 / 5) (A₀ : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j k : ℕ,
      ∀ n : ℕ, 1 ≤ n → ∀ ω : Conf x d (2 ^ j) <| 2 ^ k, ConfLive ω →
        confCoeff A₀ x d (2 ^ j) (2 ^ k) ω ≠ 0 →
        (badCubes x d (2 ^ j) (2 ^ k) n ω |>.card : ℝ) ≤
          (n : ℝ) ^ 2 * Real.exp (Real.log x ^ᵣ (1 / 2)) := by
  classical
  filter_upwards [eventually_visits_le K, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with x hvis hL hx d hd j k n hn ω hω hc
  -- step: the scales
  have hY₁ : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ <| by norm_num
  have hd₁ : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ <| by norm_num
  have hγ := Real.rpow_pos_of_pos (by linarith) _ |>.le.trans hd.γ_ge
  have hHm := Real.one_le_rpow hx hγ |>.trans hd.Hm_ge
  have hHn := Real.one_le_rpow hx hγ |>.trans hd.Hn_ge
  have hU₁ : 1 ≤ 2 ^ k * 2 ^ j * d.Hm := by
    have := mul_le_mul hd₁ hY₁ zero_le_one <| by positivity
    nlinarith
  have hU : 0 < (2 : ℝ) ^ k * 2 ^ j * d.Hm := by linarith
  have hV : 0 < d.Hn := by linarith
  have hUV : 1 ≤ 2 ^ k * 2 ^ j * d.Hm * d.Hn := by nlinarith
  have hR : 0 < momentPower x := Nat.ceil_pos.2 <| by positivity
  -- step: the labels, band primes and band sizes are at most `Λ = exp(2 L^{1/5})`
  set Λ := Real.exp <| 2 * Real.log x ^ᵣ (1 / 5) with hΛ_def
  have hL5 : 1 ≤ Real.log x ^ᵣ (1 / 5) := Real.one_le_rpow hL <| by norm_num
  have hΛ : 2 ≤ Λ := by linarith [Real.add_one_le_exp (2 * Real.log x ^ᵣ (1 / 5))]
  have hexp := fun i =>
    Real.exp_le_exp.2 <| mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL
      (hd.window i |>.2.trans hahi.le)) zero_le_two
  have hband : ∀ i, ∀ q ∈ band x <| d.a i, (q : ℝ) ≤ Λ := fun i q hq =>
    le_exp_of_mem_band hq |>.trans <| hexp i
  have hcard := fun i =>
    card_band_le x (d.a i) |>.trans <| hexp i
  have hJ : (padCount x : ℝ) + 1 ≤ Λ := by
    have hJL : (padCount x : ℝ) ≤ Real.log x ^ᵣ (1 / 5) :=
      Nat.floor_le (by positivity) |>.trans <| Real.rpow_le_rpow_of_exponent_le hL <| by norm_num
    linarith [Real.add_one_le_exp (2 * Real.log x ^ᵣ (1 / 5))]
  have hlab : ∀ (s : squareModel d (2 ^ j) (2 ^ k) |>.State x d) i h,
      (s.1.2 i h : ℝ) ≤ Λ := fun s i h => by
    exact hband i _ <| Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 (mem_filter.1 (mem_product.1 (mem_filter.1 s.2).1).2).1 i) h
  -- step: the tube, with `d₀, Y ≤ ∏ labels ≤ Λ^{K(J+1)}`
  obtain ⟨-, -, hd₀le, hYle⟩ := confCoeff_ne_zero_imp (by positivity) (by positivity) hR hc
  have hM := listProd_le_pow <| hlab <| ω 0
  have hY := hYle.le.trans hM
  have hd₀ := hd₀le.trans hM
  have hMS : Λ ^ (K * (padCount x + 1)) ≤ Λ ^ (K * (padCount x + 2)) :=
    pow_le_pow_right₀ (by linarith) <| by gcongr; omega
  have hN : (1 : ℝ) ≤ ((2 * momentPower x : ℕ) : ℝ) := by
    have : 1 ≤ 2 * momentPower x := by omega
    exact_mod_cast this
  have hz : ∀ j', |(ω j' |>.1.1.1.2 : ℝ)| ≤
      2560 * ((2 * momentPower x : ℕ) : ℝ) * (Λ ^ (K * (padCount x + 2))) ^ 2 := by
    intro j'
    have ht := tube_of_live (by positivity) (by positivity) (by linarith) hR hc hω j' |>.1
    have hdY : (2 : ℝ) ^ k * 2 ^ j ≤ (Λ ^ (K * (padCount x + 2))) ^ 2 := by
      rw [sq]
      exact mul_le_mul (hd₀.trans hMS) (hY.trans hMS) (by positivity) <| by positivity
    push_cast
    exact le_trans ht <| by gcongr
  -- step: sum over the visits
  have hvisit := fun j' =>
    card_filter_visitBad_le_pow hU hV hUV hΛ (hlab <| ω j') hband hcard hJ hY₁ hY hn hN <| hz j'
  exact le_trans
    (le_trans (Nat.cast_le.2 <| card_le_card <| badCubes_subset x d hU hV hn ω) <| by
        exact_mod_cast card_biUnion_le)
    <| le_trans
      (sum_le_sum fun j' _ => hvisit j')
      <| le_of_eq_of_le (by
        simp <;> ring) <| mul_le_mul_of_nonneg_left hvis <| by positivity

end

/-!
# Assembly of the root replacement

Steps 1 and 5 of the assembly in `blueprint/one_sided_type_ii.md` §15. By RR1
(`detMoment_eq_sum_rootMoment`) and RR2 over configurations (`rootMoment_eq_sum_conf`), the
normalized moment minus the Riemann sum is `∑_ω c(ω) D(ω)`, where `D(ω)` is the
per-configuration difference of `norm_sum_positions_sub_le`. Only live configurations have
`D(ω) ≠ 0`, since the roots and the cube corners lie in the root box. So the difference is at
most the live coefficient mass times the largest per-configuration error.
-/

open Finset
variable {K : ℕ}

section
variable (x : ℝ) (d : Data K)

/-- The line average is additive over finite sums. -/
theorem lineAverage_sum {ι : Type*} (s : Finset ι)
    (F : ι → (ℕ → ℕ) → ℂ) :
    lineAverage x d (∑ i ∈ s, F i ·) = ∑ i ∈ s, lineAverage x d (F i) := by
  simp only [lineAverage, mul_sum]
  rw [sum_comm]

/-- The line average commutes with constant factors. -/
theorem lineAverage_const_mul (c : ℂ) (F : (ℕ → ℕ) → ℂ) :
    lineAverage x d (c * F ·) = c * lineAverage x d F := by
  simp only [lineAverage, ← mul_sum]
  ring

end

/-- The per-configuration difference `D(ω)`: the normalized root sum of `A(ω, ·) F_ω` over
the positions, minus `c₂` times its Riemann sum at the cube corners. -/
def confDiff (q x : ℝ) (d : Data K) (Y d₀ : ℝ) (n : ℕ) (ω : Conf x d Y d₀) : ℂ :=
  ((d₀ * Y * d.Hm * d.Hn : ℝ) : ℂ)⁻¹ * ∑ P₀ ∈ positions d Y d₀,
      (confInd x d Y d₀ ω P₀.1 P₀.2 <| (rootC P₀.1 P₀.2 : ℝ) / P₀.1 : ℂ) *
        ∏ p ∈ bandPrimes x d, (confLineFactor q p ω <| rootLines P₀ p : ℂ) -
    (primitiveDensity : ℂ) * (((n : ℂ) ^ 3)⁻¹ * ∑ i ∈ cubeIndices n,
      (confInd x d Y d₀ ω (d₀ * Y * d.Hm * (1 + i.1 / n)) (d.Hn * (1 + i.2.1 / n))
        <| i.2.2 / n : ℂ) *
        lineAverage x d (fun ℓ => ∏ p ∈ bandPrimes x d, (confLineFactor q p ω <| ℓ p : ℂ)))

/-- The normalized moment minus the Riemann sum is `∑_ω c(ω) D(ω)`. -/
theorem sub_eq_sum_confDiff {q A₀ x : ℝ} (hq : 0 < q) {d : Data K} {Y d₀ : ℝ}
    (hU : 0 < d₀ * Y * d.Hm) (hV : 0 ≤ d.Hn) (hR : 0 < momentPower x)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x <| d.a i) (band x <| d.a j)) (n : ℕ) :
    ((d₀ * Y * d.Hm * d.Hn : ℝ) : ℂ)⁻¹ * detMoment q A₀ x d Y d₀ -
        (primitiveDensity : ℂ) * (((n : ℂ) ^ 3)⁻¹ * ∑ i ∈ cubeIndices n,
          lineAverage x d fun ℓ => rootMoment q A₀ x d Y d₀ (d₀ * Y * d.Hm * (1 + i.1 / n))
            (d.Hn * (1 + i.2.1 / n)) (i.2.2 / n) ℓ) =
      ∑ ω : Conf x d Y d₀, confCoeff A₀ x d Y d₀ ω * confDiff q x d Y d₀ n ω := by
  -- step: expand every root moment over the configurations
  rw [detMoment_eq_sum_rootMoment q A₀ x hU hV]
  simp only [rootMoment_eq_sum_conf hq hR hdisj, lineAverage_sum, lineAverage_const_mul]
  -- step: swap the sums over the configurations outside
  simp only [confDiff, mul_sub, sum_sub_distrib, mul_sum]
  congr 1
  · rw [sum_comm]
    ring
  · rw [sum_comm]
    grind

/-- A configuration that is not live has `D(ω) = 0`: the roots of the positions and the cube
corners lie in the root box. -/
theorem confDiff_eq_zero_of_not_live (q x : ℝ) (d : Data K) {Y d₀ : ℝ}
    (hU : 0 < d₀ * Y * d.Hm) (hV : 0 < d.Hn) {n : ℕ} (hn : 1 ≤ n) (ω : Conf x d Y d₀)
    (hω : ¬ ConfLive ω) : confDiff q x d Y d₀ n ω = 0 := by
  simp only [ConfLive, not_exists, not_and, not_not] at hω
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  -- step: the integer roots of the positions lie in the root box
  have hpos : ∀ P₀ ∈ positions d Y d₀,
      (confInd x d Y d₀ ω P₀.1 P₀.2 <| (rootC P₀.1 P₀.2 : ℝ) / P₀.1 : ℂ) *
        ∏ p ∈ bandPrimes x d, (confLineFactor q p ω <| rootLines P₀ p : ℂ) = 0 := by
    intro P₀ hP₀
    obtain ⟨-, hP₁, hP₁', hP₂, hP₂'⟩ := Reindex.mem_positions_iff hU hV.le |>.1 hP₀
    have hc : (rootC P₀.1 P₀.2 : ℝ) < P₀.1 := by
      exact_mod_cast RootResidue.rootC_lt (Reindex.pos_of_mem hU hV.le hP₀) P₀.2
    rw [hω _ _ _ hP₁ hP₁' hP₂ hP₂' (by positivity) <| div_le_one (by exact_mod_cast Reindex.pos_of_mem hU hV.le hP₀) |>.2 hc.le,
      Complex.ofReal_zero, zero_mul]
  -- step: the cube corners lie in the root box
  have hcube : ∀ i ∈ cubeIndices n,
      (confInd x d Y d₀ ω (d₀ * Y * d.Hm * (1 + i.1 / n)) (d.Hn * (1 + i.2.1 / n))
        <| i.2.2 / n : ℂ) *
        lineAverage x d (fun ℓ => ∏ p ∈ bandPrimes x d, (confLineFactor q p ω <| ℓ p : ℂ)) =
        0 := by
    intro i hi
    obtain ⟨hi₁, hi₂, hi₃⟩ : i.1 < 15 * n ∧ i.2.1 < n ∧ i.2.2 < n := by
      simpa [cubeIndices] using hi
    have h₁ : (i.1 : ℝ) / n ≤ 15 := div_le_iff₀ hn₀ |>.2 <| by exact_mod_cast hi₁.le
    have h₂ : (i.2.1 : ℝ) / n ≤ 1 := div_le_one hn₀ |>.2 <| by exact_mod_cast hi₂.le
    have h₁₀ : (0 : ℝ) ≤ i.1 / n := by positivity
    have h₂₀ : (0 : ℝ) ≤ i.2.1 / n := by positivity
    rw [hω _ _ _ (le_mul_of_one_le_right hU.le <| by linarith)
      (by rw [mul_comm 16]; exact mul_le_mul_of_nonneg_left (by linarith) hU.le)
      (le_mul_of_one_le_right hV.le <| by linarith)
      (by rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left (by linarith) hV.le)
      (by positivity) <| div_le_one hn₀ |>.2 <| by exact_mod_cast hi₃.le, Complex.ofReal_zero, zero_mul]
  rw [confDiff, sum_eq_zero hpos, sum_eq_zero hcube, mul_zero, mul_zero, mul_zero, sub_zero]

open scoped Classical in
/-- **Assembly**: if the live coefficients have mass at most `M` and every live configuration
with `c(ω) ≠ 0` has per-configuration error at most `ε`, then the normalized moment is within
`M ε` of `c₂` times the Riemann sum. -/
theorem norm_sub_le_of_conf {q A₀ x : ℝ} (hq : 0 < q) {d : Data K} {Y d₀ : ℝ}
    (hU : 0 < d₀ * Y * d.Hm) (hV : 0 < d.Hn) (hR : 0 < momentPower x)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x <| d.a i) (band x <| d.a j)) {n : ℕ} (hn : 1 ≤ n)
    {M ε : ℝ} (hε : 0 ≤ ε)
    (hM : ∑ ω ∈ univ.filter ConfLive,
      ‖confCoeff A₀ x d Y d₀ ω‖ ≤ M)
    (hD : ∀ ω : Conf x d Y d₀, ConfLive ω → confCoeff A₀ x d Y d₀ ω ≠ 0 →
      ‖confDiff q x d Y d₀ n ω‖ ≤ ε) :
    ‖((d₀ * Y * d.Hm * d.Hn : ℝ) : ℂ)⁻¹ * detMoment q A₀ x d Y d₀ -
        (primitiveDensity : ℂ) * (((n : ℂ) ^ 3)⁻¹ * ∑ i ∈ cubeIndices n,
          lineAverage x d fun ℓ => rootMoment q A₀ x d Y d₀ (d₀ * Y * d.Hm * (1 + i.1 / n))
            (d.Hn * (1 + i.2.1 / n)) (i.2.2 / n) ℓ)‖ ≤ M * ε := by
  rw [sub_eq_sum_confDiff hq hU hV.le hR hdisj n]
  calc _ ≤ ∑ ω ∈ univ.filter fun ω : Conf x d Y d₀ => ConfLive ω,
          ‖confCoeff A₀ x d Y d₀ ω‖ * ‖confDiff q x d Y d₀ n ω‖ :=
      le_of_le_of_eq (norm_sum_le _ _ |>.trans_eq <| sum_congr rfl fun ω _ => norm_mul _ _) (by
        -- step: the configurations that are not live contribute nothing
        rw [sum_filter]
        refine sum_congr rfl fun ω _ => ?_
        split_ifs with hω
        · rfl
        · rw [confDiff_eq_zero_of_not_live q x d hU hV hn ω hω, norm_zero, mul_zero])
    _ ≤ ∑ ω ∈ univ.filter ConfLive,
          ‖confCoeff A₀ x d Y d₀ ω‖ * ε := by
        refine sum_le_sum fun ω hω => ?_
        by_cases hc : confCoeff A₀ x d Y d₀ ω = 0
        · simp [*]
        · exact mul_le_mul_of_nonneg_left (hD ω (mem_filter.1 hω).2 hc) <| norm_nonneg _
    _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hM hε

end Erdos408.OneSided
