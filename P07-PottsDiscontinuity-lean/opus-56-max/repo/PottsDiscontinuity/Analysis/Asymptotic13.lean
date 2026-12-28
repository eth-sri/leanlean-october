module

public import Mathlib
public import PottsDiscontinuity.Infra.Lambda

/-!
# The asymptotics (1.3) of the hyperbolic series

For `lam(q) = arcosh (√q / 2)` and `T(lam) = ∑_{k ≥ 0} 4 / ((2k+1) sinh (π² (2k+1) / (2 lam)))`
we prove `T(lam(q)) ~ 8 exp (-(π² / √(q - 4)))` as `q → 4⁺` (`asymptotic13`).

With `c = π² / (2 lam)` the series is `H(c) = ∑_k 4 / ((2k+1) sinh ((2k+1) c))`, and Tannery's
theorem shows `exp c * H c → 8` as `c → ∞` (`tendsto_exp_mul_hyperbolic_series`).  The exact
identity `2 sinh (arcosh (√q / 2)) = √(q - 4)` (`two_mul_sinh_arcosh_sqrt_div_two`) turns the
exponent `π² / √(q-4)` into `π² / (2 sinh lam)`, which differs from `c` by `o(1)`
(`tendsto_inv_sinh_sub_inv`).
-/

@[expose] public section

open Filter Topology Real

namespace PottsDiscontinuity

/-! ### Elementary hyperbolic estimates -/

theorem exp_div_four_le_sinh {y : ℝ} (hy : 1 ≤ y) : y.exp / 4 ≤ y.sinh := by
  rw [Real.sinh_eq]
  have h2 : 2 ≤ Real.exp (2 * y) := by
    grind [Real.add_one_le_exp]
  have hexp : Real.exp (2 * y) = y.exp * y.exp := by rw [two_mul, Real.exp_add]
  have h3 : y.exp⁻¹ ≤ y.exp / 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ y.exp_pos two_pos]
    nlinarith
  grind [Real.exp_neg]

/-- The `k`-th term of the series `H(c)`, multiplied by `exp c`, is at most `16 exp (-2 k c)`
for `c ≥ 1`. -/
theorem term_le {c : ℝ} (hc : 1 ≤ c) (k : ℕ) :
    c.exp * (4 / ((2 * k + 1) * Real.sinh ((2 * k + 1) * c))) ≤
      16 * Real.exp (-(2 * k * c)) := by
  have hy : 1 ≤ (2 * k + 1) * c := by nlinarith
  have hs := exp_div_four_le_sinh hy
  have hepos := Real.exp_pos ((2 * k + 1) * c)
  have h1 : 4 / ((2 * k + 1) * Real.sinh ((2 * k + 1) * c)) ≤
      16 * Real.exp (-((2 * k + 1) * c)) := by
    calc 4 / ((2 * k + 1) * Real.sinh _)
        ≤ 4 / (Real.exp ((2 * k + 1) * c) / 4) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          nlinarith
      _ = 16 * Real.exp _ := by
          grind [Real.exp_neg]
  calc c.exp * (4 / ((2 * k + 1) * Real.sinh _))
      ≤ c.exp * (16 * Real.exp _) :=
        by gcongr
    _ = 16 * Real.exp _ := by
        rw [← mul_assoc, mul_comm _ 16, mul_assoc, ← Real.exp_add]
        ring

theorem term_nonneg {c : ℝ} (hc : 0 < c) (k : ℕ) :
    0 ≤ c.exp * (4 / ((2 * k + 1) * Real.sinh ((2 * k + 1) * c))) := by
  positivity

theorem tendsto_term_zero :
    Tendsto (fun c  => c.exp * (4 / ((2 * (0 : ℕ) + 1) *
      Real.sinh ((2 * (0 : ℕ) + 1) * c)))) atTop (𝓝 8) := by
  have h1 : Tendsto (fun c  => Real.exp (-(2 * c))) atTop _ :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
  have h2 : Tendsto (fun c  => 8 / (1 - Real.exp (-(2 * c)))) atTop (𝓝 8) := by
    have := (tendsto_const_nhds (x := 8)).div
      ((tendsto_const_nhds (x := 1)).sub h1) (by simp)
    grind [Pi.div_def]
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with c hc
  have hE : Real.exp (-(2 * c)) = c.exp⁻¹ * c.exp⁻¹ := by
    rw [show -(2 * c) = -c + -c by ring, Real.exp_add, Real.exp_neg]
  grind [Real.exp_pos, Real.sinh_eq, Real.exp_neg]

theorem tendsto_term_zero_of_pos {k : ℕ} (hk : 0 < k) :
    Tendsto (fun c  => c.exp * (4 / ((2 * k + 1) *
      Real.sinh ((2 * k + 1) * c)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun c  => 16 * Real.exp (-(2 * c))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop two_pos)).const_mul 16
    grind
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_gt_atTop 0] with c hc using term_nonneg hc k
  filter_upwards [eventually_ge_atTop 1] with c hc
  refine (term_le hc k).trans ?_
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  gcongr
  nlinarith

/-- **Tannery limit**: `exp c * ∑_k 4 / ((2k+1) sinh ((2k+1) c)) → 8` as `c → ∞`. -/
theorem tendsto_exp_mul_hyperbolic_series :
    Tendsto (fun c  => c.exp *
      ∑' k : ℕ, 4 / ((2 * k + 1) * Real.sinh ((2 * k + 1) * c))) atTop (𝓝 8) := by
  have hlt : Real.exp (-2) < 1 := by
    simp
  have hT := tendsto_tsum_of_dominated_convergence 
    (f := fun c (k : ℕ) =>
      c.exp * (4 / ((2 * k + 1) * Real.sinh ((2 * k + 1) * c))))
    (g := fun k  => if k = 0 then 8 else 0) ((summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left 16)
    (fun k => by
      rcases k.eq_zero_or_pos with rfl | hk
      · simpa using tendsto_term_zero
      grind [tendsto_term_zero_of_pos])
    (by
      filter_upwards [eventually_ge_atTop 1] with c hc k
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine (term_le hc k).trans ?_
      rw [← Real.exp_nat_mul]
      have : Real.exp (-(2 * k * c)) ≤ Real.exp (k * -2) := by
        apply Real.exp_le_exp.2
        nlinarith
      linarith)
  simp_all [tsum_mul_left]

/-! ### Comparison of `1 / sinh` and `1 / x` near zero -/

theorem sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : x.sinh ≤ x * x.cosh := by
  have hd : ∀ y : ℝ, HasDerivAt (fun x  => x * x.cosh - x.sinh)
      (y * y.sinh) y := by
    intro y
    convert (((hasDerivAt_id y).mul y.hasDerivAt_cosh).sub y.hasDerivAt_sinh) using 1
    · rfl
    simp
  have hmono : MonotoneOn (fun x  => x * x.cosh - Real.sinh x) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    intro y hy
    rw [interior_Ici] at hy
    rw [(hd y).deriv]
    grind [mul_nonneg, Real.sinh_nonneg_iff]
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp_all

theorem inv_sub_inv_sinh_le {x : ℝ} (hx : 0 < x) :
    0 ≤ 1 / x - 1 / x.sinh ∧ 1 / x - 1 / x.sinh ≤ (x.cosh - 1) / x := by
  have hs  := Real.self_le_sinh_iff.2 hx.le
  have hsc := sinh_le_mul_cosh hx.le
  have e : 1 / x - 1 / x.sinh = (x.sinh - x) / (x * x.sinh) := by
    field_simp
  rw [e]
  constructor
  · positivity
  rw [div_le_div_iff₀ (by positivity) hx]
  nlinarith

theorem tendsto_cosh_sub_one_div :
    Tendsto (fun x  => (Real.cosh x - 1) / x) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.hasDerivAt_cosh 0).tendsto_slope_zero_right
  grind [Real.sinh_zero, Real.cosh_zero, smul_eq_mul]

theorem tendsto_inv_sinh_sub_inv :
    Tendsto (fun x  => 1 / Real.sinh x - 1 / x) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun x  => 1 / x - 1 / Real.sinh x) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ tendsto_cosh_sub_one_div
    · filter_upwards [self_mem_nhdsWithin] with x hx using (inv_sub_inv_sinh_le hx).1
    filter_upwards [self_mem_nhdsWithin] with x hx using (inv_sub_inv_sinh_le hx).2
  have := h.neg
  grind

/-! ### The parameter `lam(q) = arcosh (√q / 2)` -/

theorem two_mul_sinh_arcosh_sqrt_div_two {q : ℝ} (hq : 4 < q) :
    2 * Real.sinh (Real.arcosh (q.sqrt / 2)) = Real.sqrt (q - 4) := by
  have h2 : 2 < q.sqrt := by
    rw [show 2 = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    gcongr
  rw [Real.sinh_arcosh (by linarith)]
  have h4 : (q.sqrt / 2) ^ 2 - 1 = (q - 4) / 2 ^ 2 := by
    grind
  rw [h4, Real.sqrt_div (by linarith), Real.sqrt_sq (by norm_num)]
  ring

theorem tendsto_arcosh_sqrt_div_two :
    Tendsto (fun q  => Real.arcosh (Real.sqrt q / 2)) (𝓝[>] 4) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · -- `lam = arsinh (sinh lam) = arsinh (√(q-4)/2) → arsinh 0 = 0`
    have hs : Tendsto (fun q  => Real.sqrt (q - 4) / 2) (𝓝[>] 4) (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.tendsto 0).comp (by
          have hcont : Continuous fun q : ℝ => q - 4 := by fun_prop
          have := hcont.tendsto 4
          simp_all [tendsto_nhdsWithin_of_tendsto_nhds])).div_const 2
    have h3 := (Real.continuous_arsinh.tendsto 0).comp hs
    rw [Real.arsinh_zero] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    simp 
    rw [← two_mul_sinh_arcosh_sqrt_div_two hq]
    simp
  filter_upwards [self_mem_nhdsWithin] with q hq
  grind [arcosh_pos_of_gt4]

/-! ### The asymptotic equivalence -/

theorem asymptotic13 :
    Asymptotics.IsEquivalent (𝓝[>] 4)
      (fun q => ∑' k : ℕ, 4 / ((2 * k + 1) *
        Real.sinh (π ^ 2 * (2 * k + 1) / (2 * Real.arcosh (q.sqrt / 2)))))
      fun q => 8 * Real.exp (-(π ^ 2 / Real.sqrt (q - 4))) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  set L : ℝ → ℝ := fun q => Real.arcosh _ with hL
  have hLt  := tendsto_arcosh_sqrt_div_two
  have hc : Tendsto (fun q => π ^ 2 / 2 * (L q)⁻¹) _ atTop :=
    Tendsto.const_mul_atTop (by positivity) (tendsto_inv_nhdsGT_zero.comp hLt)
  have hd : Tendsto (fun q => π ^ 2 / Real.sqrt (q - 4) - π ^ 2 / 2 * (L q)⁻¹) (𝓝[>] 4) (𝓝 0) := by
    have h1 := (tendsto_inv_sinh_sub_inv.comp hLt).const_mul (π ^ 2 / 2)
    simp  at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    have h2 := two_mul_sinh_arcosh_sqrt_div_two hq
    grind
  have hlim := ((tendsto_exp_mul_hyperbolic_series.comp hc).div_const 8).mul hd.rexp
  simp only [Real.exp_zero, mul_one] at hlim
  rw [show (8 : ℝ) / 8 = 1 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hLpos  := (arcosh_pos_of_gt4 q hq).1
  simp 
  set c := π ^ 2 / 2 * (L q)⁻¹ with hcdef
  have hu : (∑' k : ℕ, 4 / ((2 * k + 1) *
      Real.sinh (π ^ 2 * (2 * k + 1) / (2 * Real.arcosh (q.sqrt / 2))))) =
      ∑' k : ℕ, 4 / ((2 * k + 1) * Real.sinh ((2 * k + 1) * c)) := by
    grind
  grind [Real.exp_sub, Real.exp_neg, Real.exp_pos]

end PottsDiscontinuity
