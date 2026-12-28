module

public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Log
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.EulerProduct.ExpLog
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Algebra.Group.Submonoid.BigOperators
public import PrimeNumberTheoremAnd.EulerMaclaurin
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section

namespace Real

open Filter Asymptotics

theorem inv_log_eq_o_one : (fun x ↦ 1 / log x) =o[atTop] fun _ ↦ (1:ℝ) := by
    rw [isLittleO_one_iff]
    convert tendsto_log_atTop.inv_tendsto_atTop using 1
    ext; simp

end Real

section

open MeasureTheory Set

/-- The integrand `log v * exp (-v)` is integrable on `Ioi 0`. -/
private lemma integrableOn_log_mul_exp_neg :
    IntegrableOn (fun v => Real.log v * Real.exp (-v)) (Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), integrableOn_union]
  constructor
  · -- On `Ioc 0 1`: dominate by `|log v|`, which is integrable.
    apply Integrable.mono' (show IntegrableOn (fun v => Real.log v) (Ioc 0 1) volume by
        have := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1))
        rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)] at this).norm
    · fun_prop
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with v hv
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h2 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by grind)
      rw [show |Real.exp (-v)| = Real.exp (-v) by simp]
      nlinarith [abs_nonneg (Real.log v)]
  · -- On `Ioi 1`: dominate by `2 * exp (-v/2)`, integrable.
    apply Integrable.mono' (by exact (integrableOn_exp_mul_Ioi (by norm_num : (-1/2 : ℝ) < 0) 1).const_mul 2)
    · fun_prop
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
      have hv1 : 1 ≤ v := le_of_lt hv
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hv1), show |Real.exp (-v)| = Real.exp (-v) by simp]
      -- `log v ≤ v`
      have hlogv : Real.log v ≤ v := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      -- `v ≤ 2 * exp (v/2)`
      have hstep : Real.log v * Real.exp (-v) ≤ 2 * Real.exp (v/2) * Real.exp (-v) := by
        apply mul_le_mul_of_nonneg_right (hlogv.trans (by
            have := Real.add_one_le_exp (v/2)
            linarith)) (le_of_lt (Real.exp_pos _))
      have heq : 2 * Real.exp (v/2) * Real.exp (-v) = 2 * Real.exp (-1/2 * v) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
      linarith

end

namespace Mertens

open Real Finset Filter Asymptotics

open ArithmeticFunction hiding log

lemma sum_Ioc_one_eq_sum_Ioc_zero {f : ℕ → ℝ} {x } (hx : 1 ≤ x) (hf : f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  rw [(by rfl : Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simpa

lemma integral_log_le {a b } (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]

section
variable {x : ℝ}

theorem sum_log_ge (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log (n + 1 : ℕ) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp
  _ ≥ _ := by linarith [log_le_self (by linarith)]

theorem sum_log_eq_sum_mangoldt :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]

end

section
variable (x : ℝ)

noncomputable abbrev E₁Λ  := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, Λ d / d - log x

theorem sum_mangoldt_div_eq : ∑ d ∈ Ioc 0 ⌊ x ⌋₊, Λ d / d = log x + E₁Λ x := by
    grind

end

section
variable {x : ℝ} (hx : 1 ≤ x)
include hx

theorem E₁Λ.ge :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    nlinarith
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ _ :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring

theorem E₁Λ.le :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    nlinarith
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, log d + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · calc
      _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
        refine sum_le_sum fun n hn ↦ ?_
        simp only [mem_Ioc] at hn
        exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
      _ = ⌊x⌋₊ * log x := by simp
      _ ≤ _ := by
        gcongr
        · exact log_nonneg hx
        · exact Nat.floor_le (by linarith)
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring

theorem sum_mangoldt_div_eq_log :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊, Λ d / d - log x| ≤ log 4 + 4 := by
  grind [E₁Λ.le hx, E₁Λ.ge hx, log_nonneg]

end

section
variable (x : ℝ)

noncomputable abbrev E₁p  := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, log p / p - log x

theorem sum_log_prime_div_eq : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, log p / p = log x + E₁p x := by
    grind

end

theorem E₁p.le {x } (hx : 1 ≤ x) :
    E₁p x ≤ log 4 + 4 := by
    linarith [E₁Λ.le hx, show E₁p x ≤ E₁Λ x by
        unfold E₁p E₁Λ
        rw [sum_filter]
        gcongr with p _
        split_ifs with hp
        · simp [vonMangoldt_apply_prime hp]
        positivity]

noncomputable abbrev E₁  := ∑' p : ℕ, if p.Prime then log p / (p*(p-1)) else 0

lemma E₁.summand_nonneg (p : ℕ) : 0 ≤ if p.Prime then log p / (p*(p-1)) else 0 := by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p : ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl

theorem E₁.summable : Summable (fun p : ℕ ↦ if p.Prime then log p / (p*(p-1)) else 0) := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num: 1 < (3 : ℝ) / 2)|>.const_div
    4).of_nonneg_of_le E₁.summand_nonneg fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2)]
    · grw [show (n : ℝ) * ((n : ℝ) - 1) ≥ n ^ 2/ 2 by
          rw [sq, mul_div_assoc]
          gcongr
          suffices (n : ℝ) ≥ 2 by linarith
          exact_mod_cast h.two_le]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc, ← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1 ≤ (n : ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity

private lemma antitoneOn_log_div_sq :
    AntitoneOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp at ht
    have : t + 2 ≠ 0 := by simp; linarith
    fun_prop (disch := grind)
  · refine fun t ht ↦ DifferentiableAt.differentiableWithinAt ?_
    simp at ht
    have : (t + 2) ^ 2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · intro t ht
    simp at ht
    rw [deriv_fun_div (by fun_prop (disch := grind)) (by fun_prop) (by simp; grind), deriv_comp_add_const, deriv_log]
    simp
    field_simp
    simp only [mul_zero, tsub_le_iff_right, zero_add]
    rw [← log_rpow (by linarith), ← log_exp 1, rpow_ofNat]
    gcongr
    nlinarith [exp_one_lt_three]

private lemma log_div_sq_nonneg :
    ∀ t ∈ Set.Ioi 0, 0 ≤ log (t + 2) / (t + 2) ^ 2 := fun t ht ↦  div_nonneg (log_nonneg (by simp_all; linarith)) (by positivity)

private lemma log_div_sq_is_deriv :
    ∀ x ∈ Set.Ici 0, HasDerivAt (fun t ↦ (-log (t + 2) - 1) / (t + 2)) (log (x + 2) / (x + 2) ^ 2) x := by
  intro t ht
  simp at ht
  apply HasDerivAt.comp_add_const (f := (fun t ↦ (-log t - 1)/ t)) t 2
  convert! HasDerivAt.fun_div (c' := -1 / (t + 2)) (d' := 1) _ _  _ using 1
  · field
  · apply HasDerivAt.sub_const
    convert! (hasDerivAt_log (by linarith : t + 2 ≠ 0)).neg using 1
    ring_nf
  · exact hasDerivAt_id _
  · linarith

private lemma tendsto_antideriv_log_div_sq :
    Tendsto (fun t ↦ (-log (t + 2) - 1) / (t + 2)) atTop (nhds 0) := by
  have : Tendsto (fun (t : ℝ) ↦ t + 2) atTop atTop := by exact tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g := (fun t ↦ (-log t - 1) / t)) _ this
  convert! Tendsto.sub (f := (fun t ↦ -log t / t)) (a := 0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by linarith)).neg using 1
    · ext; ring
    · simp

private lemma integrableOn_log_div_sq :
    MeasureTheory.IntegrableOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ioi 0) := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq

private lemma summable_log_div_sq :
    Summable (fun (n : ℕ)↦ log (n + 3) / (n + 3) ^ 2) := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  suffices Summable (fun (n : ℕ) ↦ g n ) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    grind
  exact antitoneOn_log_div_sq.summable_of_integrableOn_Ioi_zero integrableOn_log_div_sq log_div_sq_nonneg

theorem E₁.le : E₁ ≤ (5 * log 2 + 3) / 4 := by
  unfold E₁
  calc
  _ = log 2 / 2 + ∑' (n : ℕ), if (n + 3).Prime then log (n + 3) / ((n + 3) * (n + 2)) else 0 := by
    rw [← E₁.summable.sum_add_tsum_nat_add 3, (by rfl : range 3 = {0, 1, 2})]
    simp [Nat.prime_two]
    ring_nf
  _ ≤ log 2 / 2 + ∑' (n : ℕ), 3 / 2 * (log (n + 3) / (n + 3) ^ 2) := by
    gcongr with n
    · convert! summable_nat_add_iff 3|>.mpr E₁.summable using 4
      · norm_cast
      grind
    · exact summable_log_div_sq.mul_left _
    · split_ifs with h
      · grw [(by linarith : (n + 2 : ℝ) ≥ 2 * (n + 3) / 3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _ = log 2 / 2 + 3 / 2 * ∑' (n : ℕ), log (n + 3) / (n + 3) ^ 2 := by
    rw [tsum_mul_left]
  _ ≤ _ := by
    grw [show ∑' (n : ℕ), log (n + 3) / (n + 3) ^2 ≤ (log 2 + 1) / 2 by
        let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
        calc
        _ = ∑' (n : ℕ), g (n + 1 : ℕ):= by
          grind
        _ ≤ _ := by
          exact antitoneOn_log_div_sq.tsum_add_one_le_integral integrableOn_log_div_sq log_div_sq_nonneg
        _ = _ := by
          rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq]
          ring_nf]
    ring_nf
    rfl

theorem E₁.nonneg : E₁ ≥ 0 :=
  tsum_nonneg E₁.summand_nonneg

theorem E₁p.ge {x } (hx : 1 ≤ x) :
    E₁p x ≥ -2 - E₁ := by
    linarith [show E₁Λ x ≤ E₁p x + E₁ by
        unfold E₁Λ E₁p
        suffices ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / p + E₁ by linarith
        simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
        calc
        _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x ^ (1 / (k : ℝ))⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
          refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
          rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
        _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
          gcongr with k hk
          apply rpow_le_self_of_one_le hx
          simp only [mem_Icc] at hk
          exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
        _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
          apply sum_le_sum_of_subset_of_nonneg
          · grind
          · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
        _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / p + ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
          rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
          simp
        _ ≤ _ := by
          gcongr
          rw [sum_comm]
          conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div, Nat.cast_pow, ← one_div_pow]
          simp_rw [← mul_sum]
          calc
          _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p * (p - 1)) := by
            gcongr with p hp
            simp only [mem_filter, mem_Ioc] at hp
            conv => rhs; rw [← mul_one_div]
            gcongr
            rw [(by rfl : Ioc 1 (max 1 ⌊log x / log 2⌋₊) = Ico 2 (max 1 ⌊log x / log 2⌋₊  + 1))]
            grw [geom_sum_Ico_le_of_lt_one (by simp)]
            · apply le_of_eq
              grind
            · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
          _ ≤ _ := by
            rw [sum_filter]
            exact E₁.summable.sum_le_tsum _ fun p hp ↦ E₁.summand_nonneg p, E₁Λ.ge hx]

theorem E₁p.bounded : ∃ c > 0, ∀ x ≥ 1, |E₁p x| ≤ c := ⟨log 4 + 4, by positivity, fun _ hx ↦ by
    rw [abs_le']
    refine ⟨ E₁p.le hx, ?_ ⟩
    have : log 2 > 0 := by positivity
    have : log 4 = 2 * log 2 := by rw [←Real.log_rpow (by norm_num)]; norm_num
    grind [E₁p.ge hx, E₁.le]⟩

noncomputable abbrev γ  := (∫ t in Set.Ioi 2, E₁Λ t / (t * log t^2)) + 1 - log (log 2)

noncomputable abbrev E₂Λ (x)  := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, Λ d / (d * log d) - log (log x) - γ

lemma sum_Ioc_one_eq_sum_Icc_zero {f : ℕ → ℝ} {x } (hx : 1 ≤ x) (hf1 : f 1 = 0) (hf0 : f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  rw [sum_Ioc_one_eq_sum_Ioc_zero hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa

section
variable {x : ℝ}

private theorem sum_div_log_eq (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * log t^2) := by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (log n)⁻¹ * g n
  · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    grind
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (log n)⁻¹)) (by grind) (by grind)]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by grind) (by grind)]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      grind
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by grind) (by grind)]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn ↦ ?_
      grind
  · intro t ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    conv => arg 1; ext x; rw [deriv_inv_log]
    have : log t ^2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)

private theorem integrable_const_div_mul_log_sq (c) (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ c / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply MeasureTheory.Integrable.const_mul
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ?_ ?_ tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have : log t ≠ 0 := by simp; grind
    have : DifferentiableAt ℝ (fun t ↦ -(log t)⁻¹) t := by
      fun_prop (disch := grind)
    convert! this.hasDerivAt using 1
    simp [deriv_inv_log]
    field
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)

end

attribute [fun_prop] measurable_from_top

section
variable {x : ℝ}

section
variable (hx : 2 ≤ x)
include hx

private theorem integrable_E₁Λ_div_mul_log_sq :
    MeasureTheory.IntegrableOn (fun x ↦ E₁Λ x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := show ∃ c > 0, ∀ x ≥ 1, |E₁Λ x| ≤ c from ⟨log 4 + 4, by positivity, fun x hx ↦ sum_mangoldt_div_eq_log hx⟩
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    grind

private theorem integrable_E₁p_div_mul_log_sq :
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁p.bounded
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    grind

end

lemma deriv_log_log (hx : 1 < x) :
    deriv (fun t ↦ log (log t)) x = 1 / (x * log x) := by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind), deriv_log]
  field

section
variable (hx : 2 ≤ x)
include hx

lemma integral_one_div_mul_log :
    ∫ t in 2..x, 1 / (t * log t) = log (log x) - log (log 2) := by
  rw [← intervalIntegral.integral_deriv_eq_sub (f := fun t ↦ log (log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [deriv_log_log]
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f := (fun t ↦ 1 / (t * log t)))
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      have : log t ≠ 0 := by simp; grind
      fun_prop (disch := grind)
    · intro t ht
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      exact deriv_log_log (by linarith)

lemma intervalIntegrable_one_div_mul_log :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
  have : log t ≠ 0 := by simp; grind
  fun_prop (disch := grind)

end

private theorem integ_div_mul_log_sq (c) (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * log t^2) = c / log x := by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (f := fun x ↦ - c / log x) ?_
      (integrable_const_div_mul_log_sq c hx) ?_ using 1
    · grind
    · intro t ht; simp at ht
      convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using 1
      · grind
      simp; grind
    convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp

theorem E₂Λ.abs_le (hx : 2 ≤ x) :
    |E₂Λ x| ≤ (log 4 + 6) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [show E₂Λ x = E₁Λ x / log x - ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) by
        unfold E₂Λ
        rw [← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp)]
        conv => lhs; arg 1; arg 1; arg 2; ext n; rw [(by field : Λ n / (n * log n) = Λ n / n / log n)]
        rw [sum_div_log_eq hx, sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), sum_mangoldt_div_eq]
        have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, Λ n / n) / (t * log t ^ 2) = ∫ t in 2..x, 1 / (t * log t) + E₁Λ t / (t * log t ^ 2) := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
          rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), sum_mangoldt_div_eq]
          field
        rw [this, intervalIntegral.integral_add]
        · rw [integral_one_div_mul_log hx, add_div, div_self (by simp; grind)]
          unfold γ
          calc
          _ = E₁Λ x / log x + (∫ (x : ℝ) in 2..x, E₁Λ x / (x * log x ^ 2)) -
            ∫ (t : ℝ) in Set.Ioi 2, E₁Λ t / (t * log t ^ 2) := by ring
          _ = _ := by
            rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁Λ_div_mul_log_sq (by rfl)) (integrable_E₁Λ_div_mul_log_sq hx)]
            ring
        · exact intervalIntegrable_one_div_mul_log hx
        · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
          exact integrable_E₁Λ_div_mul_log_sq  (by rfl)|>.mono (by grind) (by rfl), abs_le']
    constructor
    · grw [E₁Λ.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) ≥ - 2 / log x := calc
        _ ≥ _ := by
          apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (-2) hx)
            (integrable_E₁Λ_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁Λ.ge (by linarith)
        _ = _ := integ_div_mul_log_sq (-2) hx
      grind
    grw [E₁Λ.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ _ := by
          apply MeasureTheory.setIntegral_mono_on (integrable_E₁Λ_div_mul_log_sq hx)
            (integrable_const_div_mul_log_sq _ hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁Λ.le (by linarith)
        _ = _ := integ_div_mul_log_sq _ hx
    grind

end

theorem E₂Λ.bound : E₂Λ =O[atTop] fun x ↦ 1 / log x := by
    simp only [one_div, isBigO_iff, norm_eq_abs, norm_inv, eventually_atTop]
    use log 4 + 6, 2
    intro x hx
    convert E₂Λ.abs_le hx using 1
    have : 0 < log x := by apply log_pos; linarith
    grind

theorem E₂Λ.bound' : E₂Λ =o[atTop] fun _ ↦ (1:ℝ) := E₂Λ.bound.trans_isLittleO inv_log_eq_o_one

section

open Set

namespace LogZetaInteg

/-- The summatory coefficient `Λ d / (d log d)`. -/
private noncomputable def c (d : ℕ) : ℝ := Λ d / (d * Real.log d)

/-- The per-index integrand: `c d` times the rpow restricted to `Ici (d:ℝ)`. -/
private noncomputable def f (s : ℝ) (d : ℕ) (x : ℝ) : ℝ :=
    c d * (Set.Ici (d:ℝ)).indicator (fun x => x ^ (-s)) x

@[simp] private lemma c_zero : c 0 = 0 := by simp [c]

@[simp] private lemma c_one : c 1 = 0 := by simp [c, vonMangoldt_apply_one]

/-- `c d ≥ 0` for all `d`. -/
private lemma c_nonneg (d) : 0 ≤ c d := by
  unfold c
  positivity

/-- General comparison majorant: `(log n)^a / n^s` is summable for any real `a` and `s > 1`,
since `(log x)^a = o(x^ε)` for every `ε > 0`. All the summability conditions below reduce to
this by domination. -/
private lemma summable_log_rpow_div_rpow (a : ℝ) {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => (Real.log n) ^ a / (n:ℝ) ^ s) := by
  refine summable_of_isBigO_nat (g := fun n => n ^ ((s - 1) / 2 - s)) ?_ ?_
  · rw [Real.summable_nat_rpow]; linarith
  · have ho : (fun x => (Real.log x) ^ a) =O[atTop] (fun x => x ^ ((s - 1) / 2)) :=
      (isLittleO_log_rpow_rpow_atTop a (by linarith)).isBigO
    exact ((show (fun x : ℝ => (Real.log x) ^ a / x ^ s) =O[atTop] (fun x : ℝ => x ^ ((s - 1) / 2) / x ^ s) by simpa only [div_eq_mul_inv] using ho.mul (isBigO_refl (fun x : ℝ => (x ^ s)⁻¹) atTop)).trans_eventuallyEq (by
        filter_upwards [eventually_gt_atTop 0] with x hx
        rw [← Real.rpow_sub hx])).natCast_atTop

/-- Real summability of `Λ n / (n^s * log n)` for `s > 1` (compare with the previous lemma). -/
private lemma summable_c_term (s) (hs : 1 < s) :
    Summable (fun d => c d * (d ^ (1 - s) / (s - 1))) := by
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_)
    ((show Summable (fun n : ℕ => (Λ n : ℝ) / (n:ℝ) ^ s) by
        refine Summable.of_nonneg_of_le (fun n => div_nonneg vonMangoldt_nonneg (by positivity)) ?_
          (summable_log_rpow_div_rpow 1 hs)
        intro n
        rw [Real.rpow_one]
        gcongr
        exact vonMangoldt_le_log).mul_left (1 / (Real.log 2 * (s - 1))))
  · -- `0 ≤ c d * (d^(1-s)/(s-1))`
    refine mul_nonneg (c_nonneg d) (div_nonneg ?_ (show 0 < s - 1 by linarith).le)
    positivity
  · -- `c d * (d^(1-s)/(s-1)) ≤ (1/(log 2·(s-1)))·(Λ d/d^s)`
    rcases lt_or_ge d 2 with hd | hd
    · rw [show c d = 0 by interval_cases d <;> simp, zero_mul]
      positivity
    · have hd2 : 2 ≤ (d:ℝ) := by exact_mod_cast hd
      have hd0 : 0 < (d:ℝ) := by linarith
      have hlogge : Real.log 2 ≤ Real.log d := by gcongr
      have hcb : d ^ s * Real.log 2 * (s - 1) ≤ d ^ s * Real.log d * (s - 1) :=
        by gcongr
      rw [show c d * ((d:ℝ) ^ (1 - s) / (s - 1)) = Λ d / ((d:ℝ) ^ s * Real.log d * (s - 1)) by
          unfold c
          rw [show 1 - s = -s + 1 by ring, Real.rpow_add hd0, Real.rpow_one, Real.rpow_neg hd0.le]
          field_simp, show 1 / (Real.log 2 * (s - 1)) * (Λ d / d ^ s)
          = Λ d / (d ^ s * Real.log 2 * (s - 1)) from by field_simp]
      gcongr

end LogZetaInteg

end

private theorem mul_integ_log_log_eq (s) (hs : 1 < s) :
    (s - 1) * ∫ x in .Ioi 1, log (log x) * x^(-s) = - log (s - 1) + deriv Gamma 1 :=
  by
      have hs0 : 0 < s - 1 := by linarith
      set f : ℝ → ℝ := fun x => (s - 1) * Real.log x with hf_def
      set f' : ℝ → ℝ := fun x => (s - 1) / x with hf'_def
      set g : ℝ → ℝ := fun u => (Real.log u - Real.log (s - 1)) * Real.exp (-u) with hg_def
      have hf1 : f 1 = 0 := by simp [hf_def]
      have hf_cont : ContinuousOn f (Set.Ici 1) := by
        apply ContinuousOn.mul continuousOn_const
        apply Real.continuousOn_log.mono
        simp
      have hft : Tendsto f atTop atTop := by
        apply Filter.Tendsto.const_mul_atTop hs0
        exact Real.tendsto_log_atTop
      have hff' : ∀ x ∈ Set.Ioi (1:ℝ), HasDerivWithinAt f (f' x) (Set.Ioi x) x := by
        intro x hx
        simp only [Set.mem_Ioi] at hx
        have hxne : x ≠ 0 := by linarith
        have := (Real.hasDerivAt_log hxne).const_mul (s - 1)
        have h2 : HasDerivAt f ((s - 1) * x⁻¹) x := this
        have : (s - 1) * x⁻¹ = f' x := by ring
        rw [this] at h2
        exact h2.hasDerivWithinAt
      have himg_Ioi : f '' Set.Ioi 1 = Set.Ioi 0 := by
        ext y
        simp only [Set.mem_image, Set.mem_Ioi]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have : 0 < Real.log x := Real.log_pos hx
          positivity
        · intro hy
          refine ⟨Real.exp (y / (s - 1)), ?_, ?_⟩
          · exact Real.one_lt_exp_iff.mpr (div_pos hy hs0)
          · rw [hf_def]
            simp only [Real.log_exp]
            field_simp
      have himg_Ici : f '' Set.Ici 1 = Set.Ici 0 := by
        ext y
        simp only [Set.mem_image, Set.mem_Ici]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have : 0 ≤ Real.log x := Real.log_nonneg hx
          positivity
        · intro hy
          refine ⟨Real.exp (y / (s - 1)), ?_, ?_⟩
          · exact Real.one_le_exp_iff.mpr (div_nonneg hy hs0.le)
          · rw [hf_def]
            simp only [Real.log_exp]
            field_simp
      have hg1 : MeasureTheory.IntegrableOn g (f '' Set.Ici 1) := by
        rw [himg_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
        have e1 : MeasureTheory.IntegrableOn (fun u => Real.log u * Real.exp (-u)) (Set.Ioi 0) :=
          integrableOn_log_mul_exp_neg
        have e2 : MeasureTheory.IntegrableOn (fun u => Real.log (s - 1) * Real.exp (-u)) (Set.Ioi 0) :=
          (integrableOn_exp_neg_Ioi 0).const_mul _
        have : g = fun u => Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u) := by
          grind
        rw [this]
        exact e1.sub e2
      have hcov := MeasureTheory.integral_comp_mul_deriv_Ioi hf_cont hft hff' (by
          rw [himg_Ioi]
          apply ContinuousOn.mul
          · apply ContinuousOn.sub _ continuousOn_const
            apply Real.continuousOn_log.mono
            simp
          fun_prop) hg1 (by
          have hff'_Ici : ∀ x ∈ Set.Ici (1:ℝ), HasDerivWithinAt f (f' x) (Set.Ici 1) x := by
            intro x hx
            simp only [Set.mem_Ici] at hx
            have hxne : x ≠ 0 := by linarith
            have hd : HasDerivAt f ((s - 1) * x⁻¹) x := (Real.hasDerivAt_log hxne).const_mul (s - 1)
            rw [show (s - 1) * x⁻¹ = f' x by ring] at hd
            exact hd.hasDerivWithinAt
          have hinj : Set.InjOn f (Set.Ici 1) := (show StrictMonoOn f (Set.Ici 1) by
              intro a ha b hb hab
              simp only [Set.mem_Ici] at ha hb
              apply mul_lt_mul_of_pos_left _ hs0
              gcongr).injOn
          rw [MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
                (s := Set.Ici (1:ℝ)) (f := f) (f' := f') measurableSet_Ici hff'_Ici hinj g] at hg1
          apply hg1.congr
          filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ici] with x hx
          simp only [Set.mem_Ici] at hx
          have hxpos : (0:ℝ) < x := by linarith
          simp only [smul_eq_mul, Function.comp, abs_of_pos (show 0 < f' x by positivity)]
          ring)
      rw [hf1] at hcov
      have hrhs : ∫ u in Set.Ioi 0, g u = deriv Real.Gamma 1 - Real.log (s - 1) := by
        have hsplit : g
            = fun u => Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u) := by
          grind
        rw [show ∫ u in Set.Ioi 0, g u
            = ∫ u in Set.Ioi 0, Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u)
            from by grind, MeasureTheory.integral_sub integrableOn_log_mul_exp_neg ((integrableOn_exp_neg_Ioi 0).const_mul _), show ∫ t in Set.Ioi (0:ℝ), Real.log t * Real.exp (-t) = deriv Real.Gamma 1 by
                set I : ℝ := ∫ t in Set.Ioi (0:ℝ), Real.log t * Real.exp (-t) with hI
                have h1 := Complex.hasDerivAt_GammaIntegral (s := 1) (by norm_num)
                rw [show ∫ t : ℝ in Set.Ioi 0, (↑t : ℂ) ^ ((1 : ℂ) - 1) * (↑(Real.log t) * ↑(Real.exp (-t))) = (I : ℂ) by
                    have key : ∀ t : ℝ, (↑t : ℂ) ^ ((1 : ℂ) - 1) * (↑(Real.log t) * ↑(Real.exp (-t)))
                        = ((Real.log t * Real.exp (-t) : ℝ) : ℂ) := by
                      simp
                    simp_rw [key]
                    rw [integral_complex_ofReal, hI]] at h1
                have h3 := (show HasDerivAt Complex.Gamma I 1 by
                    apply h1.congr_of_eventuallyEq
                    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
                      (show (0:ℝ) < (1:ℂ).re by norm_num)] with z hz
                    exact Complex.Gamma_eq_integral hz).real_of_complex
                rw [← (show HasDerivAt Real.Gamma I 1 by
                    rwa [show (fun x : ℝ => (Complex.Gamma ↑x).re) = Real.Gamma by
                        funext x
                        rw [Complex.Gamma_ofReal, Complex.ofReal_re], Complex.ofReal_re] at h3).deriv], MeasureTheory.integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
      have hlhs : ∫ x in Set.Ioi 1, (g ∘ f) x * f' x
          = (s - 1) * ∫ x in Set.Ioi 1, Real.log (Real.log x) * x ^ (-s) := by
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (show ∀ x ∈ Set.Ioi (1:ℝ), (g ∘ f) x * f' x = (s - 1) * (Real.log (Real.log x) * x ^ (-s)) by
            intro x hx
            simp only [Set.mem_Ioi] at hx
            have hxpos : (0:ℝ) < x := by linarith
            simp only [Function.comp, hf_def, hg_def, hf'_def]
            rw [Real.log_mul (ne_of_gt hs0) (ne_of_gt (Real.log_pos hx))]
            rw [show Real.exp (-((s - 1) * Real.log x)) = x ^ (-(s - 1)) by
                rw [Real.rpow_def_of_pos hxpos]
                ring_nf]
            have hx1 : x ^ (-(s - 1)) * ((s - 1) / x) = (s - 1) * x ^ (-s) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one x, show x ^ (-(s - 1)) * ((s - 1) * x ^ (-1 : ℝ))
                  = (s - 1) * (x ^ (-(s - 1)) * x ^ (-1 : ℝ)) by ring, ← Real.rpow_add hxpos]
              ring_nf
            grind), MeasureTheory.integral_const_mul]
      grind

private theorem mul_integ_gamma_eq (s) (hs : 1 < s) : (s - 1) * ∫ x in .Ioi 1, γ * x^(-s) = γ := by
  rw [MeasureTheory.integral_const_mul γ (· ^ (-s)), @integral_Ioi_rpow_of_lt (-s), one_rpow] <;>
    grind

/-- Comparison test for `x ^ (-s)` decay: if `f` is measurable and dominated by `B * x ^ a` on
`Set.Ioi c` (with `0 < c` and `a + 1 < s`), then `fun x ↦ f x * x ^ (-s)` is integrable there.
This is the integral analogue of the summability of `O(x ^ a / x ^ s)` series and packages the
decay estimate reused for each tail in `log_zeta_eq`. -/
private theorem integrableOn_Ioi_mul_rpow_neg_of_abs_le
    {c B a s : ℝ} (hc : 0 < c) (has : a + 1 < s) {f : ℝ → ℝ} (hf : Measurable f)
    (hbound : ∀ x ∈ Set.Ioi c, |f x| ≤ B * x ^ a) :
    MeasureTheory.IntegrableOn (fun x => f x * x ^ (-s)) (Set.Ioi c) := by
  have hg : MeasureTheory.IntegrableOn (fun x => B * x ^ (a - s)) (Set.Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hc).const_mul B
  refine MeasureTheory.Integrable.mono' hg
    (hf.mul (measurable_id.pow_const (-s))).aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hxpos : 0 < x := hc.trans hx
  have hxs : 0 < x ^ (-s) := Real.rpow_pos_of_pos hxpos _
  rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos hxs]
  calc _ ≤ _ :=
        mul_le_mul_of_nonneg_right (hbound x hx) hxs.le
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hxpos, sub_eq_add_neg]

section
variable (s : ℝ) (hs : 1 < s)
include hs

/-- `log (log x) * x ^ (-s)` is integrable on `Ioi 1` for `s > 1`
(log-log singularity at `1` is integrable; `x^(-s)` gives decay). -/
private theorem integrableOn_log_log_mul_rpow :
    MeasureTheory.IntegrableOn (fun x => log (log x) * x ^ (-s)) (Set.Ioi 1) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (1:ℝ) ≤ 2)]
  apply MeasureTheory.IntegrableOn.union
  · -- Near `1`: `log (log x)` is integrable (log-log singularity) and `x^(-s) ≤ 1`.
    have hll : MeasureTheory.IntegrableOn (fun x => log (log x)) (Set.Ioc 1 2) := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp (by
          apply MeromorphicOn.intervalIntegrable_log
          intro x hx
          rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hx
          exact (analyticAt_log (by grind)).meromorphicAt)
    have hmul : MeasureTheory.IntegrableOn (fun x => x ^ (-s) * log (log x)) (Set.Ioc 1 2) := by
      apply hll.bdd_mul (c := 1)
      · fun_prop
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
        rw [norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by grind) _)]
        calc x ^ (-s) ≤ (1:ℝ) ^ (-s) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hx.1.le (by linarith)
          _ = 1 := Real.one_rpow _
    grind
  · -- Tail (`Ioi 2`): `|log (log x)| ≤ (1/ε + |log (log 2)|)·x^ε` with `ε = (s-1)/2`, `ε + 1 < s`.
    set ε := (s - 1) / 2 with hε
    have hεpos : 0 < ε := by positivity
    refine integrableOn_Ioi_mul_rpow_neg_of_abs_le (a := ε) (B := 1 / ε + |log (log 2)|)
      (by norm_num) (by linarith) (Real.measurable_log.comp Real.measurable_log) ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hx1 : (1:ℝ) ≤ x ^ ε := Real.one_le_rpow (by linarith) hεpos.le
    have hlogx : 0 < log x := Real.log_pos (by linarith)
    have hmono : log 2 ≤ log x := by gcongr
    have hub : log (log x) ≤ x ^ ε / ε :=
      calc _ ≤ log x := (Real.log_le_sub_one_of_pos hlogx).trans (by linarith)
        _ ≤ x ^ ε / ε := Real.log_le_rpow_div (by linarith) hεpos
    have hlb : log (log 2) ≤ log (log x) := Real.log_le_log (by positivity) hmono
    have hxε : 0 ≤ x ^ ε / ε := by positivity
    calc _ ≤ x ^ ε / ε + |log (log 2)| := by
          grind
      _ ≤ _ := by
          have h2 : |log (log 2)| ≤ |log (log 2)| * x ^ ε := le_mul_of_one_le_right (abs_nonneg _) hx1
          grind

/-- `γ * x ^ (-s)` is integrable on `Ioi 1` for `s > 1`. -/
private theorem integrableOn_γ_mul_rpow :
    MeasureTheory.IntegrableOn (fun x => γ * x ^ (-s)) (Set.Ioi 1) := (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul γ

/-- `E₂Λ x * x ^ (-s)` is integrable on `Ioi 1` for `s > 1`
(`E₂Λ ~ -log(log x)` near `1`, and `E₂Λ = O(1/log x)` at `∞`). -/
private theorem integrableOn_E₂Λ_mul_rpow :
    MeasureTheory.IntegrableOn (fun x => E₂Λ x * x ^ (-s)) (Set.Ioi 1) := by
  rw [← Set.Ioo_union_Ici_eq_Ioi (by norm_num : (1:ℝ) < 2)]
  apply MeasureTheory.IntegrableOn.union
  · -- Near `1`: `⌊x⌋₊ = 1`, the sum is `0`, so `E₂Λ x = -log (log x) - γ`.
    have hsub : Set.Ioo (1:ℝ) 2 ⊆ Set.Ioi 1 := by grind
    have hb : MeasureTheory.IntegrableOn
        (fun x => -(log (log x) * x ^ (-s)) - γ * x ^ (-s)) (Set.Ioo 1 2) :=
      ((integrableOn_log_log_mul_rpow s hs).mono_set hsub).neg.sub ((integrableOn_γ_mul_rpow s hs).mono_set hsub)
    apply hb.congr_fun _ measurableSet_Ioo
    intro x hx
    simp only [Set.mem_Ioo] at hx
    have hfloor : ⌊ x ⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith)]
      grind
    have hsum : ∑ d ∈ Ioc 0 ⌊ x ⌋₊, Λ d / ((d:ℝ) * log d) = 0 := by rw [hfloor]; norm_num
    grind
  · -- Tail: `|E₂Λ x| ≤ (log 4 + 6)/log x ≤ (log 4 + 6)/log 2` is bounded (`a = 0`), times decay.
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_mul_rpow_neg_of_abs_le (a := 0) (B := (log 4 + 6) / log 2)
      (by norm_num) (by linarith) (by fun_prop) ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hlog2 : 0 < log 2 := by positivity
    have hc : 0 ≤ log 4 + 6 := by positivity
    rw [Real.rpow_zero, mul_one]
    have hb2 : (log 4 + 6) / log x ≤ (log 4 + 6) / log 2 :=
      by gcongr
    exact (E₂Λ.abs_le (le_of_lt hx)).trans hb2

end

private theorem log_zeta_limit :
    Filter.Tendsto
      (fun s : ℝ => Real.log (riemannZeta s).re + Real.log (s - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  simpa using ((Real.continuousAt_log (by norm_num)).tendsto.comp
        (show Filter.Tendsto (fun s : ℝ => (s - 1) * (riemannZeta (s : ℂ)).re) (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) by
            simpa [Complex.ofReal_sub, Complex.ofReal_mul] using show Filter.Tendsto (fun s : ℝ => (((s : ℂ) - 1) * riemannZeta (s : ℂ)).re) (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) from (Complex.continuous_re.tendsto 1).comp (riemannZeta_residue_one.comp (by
                    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
                    · exact (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
                    · filter_upwards [self_mem_nhdsWithin] with s hs
                      exact Set.mem_compl_singleton_iff.mpr (by
                        norm_num
                        grind))))).congr' ((show (fun s : ℝ => Real.log (riemannZeta (s : ℂ)).re + Real.log (s - 1)) =ᶠ[nhdsWithin 1 (Set.Ioi 1)] fun s : ℝ => Real.log ((s - 1) * (riemannZeta s).re) by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [Real.log_mul (show 0 < s - 1 by grind).ne' (riemannZeta_re_pos_of_one_lt (Set.mem_Ioi.mp hs)).ne']
      ring).mono fun s hs => hs.symm)

section

open MeasureTheory Set

/-- `E₂Λ` is measurable: its Mangoldt-sum part factors through `⌊·⌋₊` and the rest is
continuous/measurable. -/
private lemma measurable_E₂Λ : Measurable E₂Λ := by fun_prop

/-- On `(1,2)` the Mangoldt sum is empty (`⌊x⌋₊ = 1`), so `E₂Λ x = - log (log x) - γ`. -/
private lemma E₂Λ_eq_on_Ioo {x } (hx : x ∈ Set.Ioo 1 2) :
    E₂Λ x = - log (log x) - γ := by
  obtain ⟨h1, h2⟩ := hx
  unfold E₂Λ
  rw [show ⌊x⌋₊ = 1 by
      rw [Nat.floor_eq_iff (by linarith)]
      grind]
  simp

end

theorem deriv_gamma_add_γ_eq_zero : deriv Gamma 1 + γ = 0 := by
  -- For `s > 1`, `log_zeta_eq` rearranges to a constant identity.
  have key : ∀ s : ℝ, 1 < s →
      Real.log (riemannZeta s).re + Real.log (s - 1)
        - (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s) = deriv Gamma 1 + γ := by
    intro s hs
    linarith [show log (riemannZeta (s:ℂ)).re = - log (s - 1) + deriv Gamma 1 + γ + (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x^(-s) by
        rw [show log (riemannZeta (s:ℂ)).re = (s - 1) * ∫ x in .Ioi 1, (log (log x) + γ + E₂Λ x) * x^(-s) by
            rw [show log (riemannZeta (s:ℂ)).re = ∑' n, Λ n / (n^s * log n) by
                set S : ℂ := ∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-(s : ℂ))) with hS
                have hcpow : ∀ p : Nat.Primes, (p : ℂ) ^ (-(s : ℂ)) = (p ^ (-s) : ℝ) := by
                  intro p
                  rw [Complex.ofReal_cpow (by positivity)]
                  push_cast; ring_nf
                set z : Nat.Primes → ℝ := fun p => p ^ (-s) with hz
                have hz_pos : ∀ p : Nat.Primes, 0 < z p := fun p => by
                  have : (0 : ℝ) < p := by exact_mod_cast p.prop.pos
                  positivity
                have hz_lt_one : ∀ p : Nat.Primes, z p < 1 := by
                  intro p
                  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
                  change (p : ℝ) ^ (-s) < 1
                  rw [Real.rpow_neg (by positivity), inv_lt_one_iff₀]
                  right
                  exact (Real.one_lt_rpow_iff_of_pos (by positivity)).mpr (Or.inl ⟨hp1, by linarith⟩)
                set Sr : ℝ := ∑' p : Nat.Primes, -Real.log (1 - z p) with hSr
                have hSeq : S = Sr := by
                  rw [hS, hSr, Complex.ofReal_tsum]
                  exact tsum_congr (by
                      intro p
                      rw [hcpow p]
                      have h1z : (0 : ℝ) < 1 - z p := by grind
                      rw [show (1 : ℂ) - (z p : ℂ) = ((1 - z p : ℝ) : ℂ) by push_cast; ring]
                      rw [← Complex.ofReal_log h1z.le]
                      push_cast
                      ring)
                have hSim : S.im = 0 := by rw [hSeq]; exact Complex.ofReal_im _
                have hSre : S.re = Sr := by rw [hSeq]; exact Complex.ofReal_re _
                have hlog_zeta : Complex.log (riemannZeta (s : ℂ)) = S := by
                  rw [← riemannZeta_eulerProduct_exp_log (s := (s : ℂ)) (show (1 : ℝ) < ((s : ℂ)).re by simpa using hs), Complex.log_exp (by rw [hSim]; exact neg_lt_zero.mpr Real.pi_pos)
                    (by rw [hSim]; exact Real.pi_pos.le)]
                rw [show Real.log (riemannZeta s).re = Sr by
                    have hζim : (riemannZeta s).im = 0 := riemannZeta_im_eq_zero_of_one_lt hs
                    have : Real.log (riemannZeta s).re
                        = (Complex.log (riemannZeta s)).re := by
                      conv_rhs => rw [show riemannZeta (s : ℂ) = ((riemannZeta (s : ℂ)).re : ℂ) by apply Complex.ext <;> simp [hζim]]
                      rw [Complex.log_ofReal_re]
                    grind]
                have htaylor := fun p => hasSum_pow_div_log_of_abs_lt_one ((show ∀ p : Nat.Primes, |z p| < 1 by grind) p)
                have hsummable_z : Summable z := Nat.Primes.summable_rpow.mpr (by linarith)
                have hpoint : ∀ (p : Nat.Primes) (n : ℕ),
                    Λ (p ^ (n + 1)) /
                      (((p : ℕ) ^ (n + 1) : ℕ) ^ s * Real.log ((p ^ (n + 1) : ℕ) : ℝ))
                    = z p ^ (n + 1) / (n + 1) := by
                  intro p n
                  have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast p.prop.one_lt)
                  rw [vonMangoldt_apply_pow (Nat.succ_ne_zero n), vonMangoldt_apply_prime p.prop]
                  rw [show (((p : ℕ) ^ (n + 1) : ℕ) : ℝ) = (p : ℝ) ^ (n + 1) by
                      push_cast
                      ring, Real.log_pow]
                  rw [show z p ^ (n + 1) = (p ^ (n + 1)) ^ (-s) by
                    rw [hz]; rw [← Real.rpow_natCast (p ^ (-s)) (n + 1),
                      ← Real.rpow_natCast p (n + 1), ← Real.rpow_mul (by positivity),
                      ← Real.rpow_mul (by positivity)]; ring_nf, Real.rpow_neg (by positivity)]
                  field_simp
                  push_cast
                  ring
                set F : ℕ → ℝ := fun n => Λ n / (n ^ s * Real.log n) with hF
                rw [show Sr = ∑' (p : Nat.Primes) (n : ℕ), z p ^ (n + 1) / (n + 1) by
                    rw [hSr]
                    exact tsum_congr fun p => ((htaylor p).tsum_eq).symm, ← (show Summable (fun pk : Nat.Primes × ℕ => z pk.1 ^ (pk.2 + 1) / (pk.2 + 1)) by
                        rw [summable_prod_of_nonneg (by
                            intro pk
                            positivity)]
                        refine ⟨fun p => (htaylor p).summable, ?_⟩
                        refine (show Summable (fun p => -Real.log (1 - z p)) by
                            have := Real.summable_log_one_add_of_summable hsummable_z.neg
                            convert! this.neg using 1).congr (fun p => ?_)
                        exact ((htaylor p).tsum_eq).symm).tsum_prod' (fun p => (htaylor p).summable), show ∑' pk : Nat.Primes × ℕ, z pk.1 ^ (pk.2 + 1) / (pk.2 + 1) = ∑' m : {n : ℕ // IsPrimePow n}, F m.val by
                    rw [← Equiv.tsum_eq Nat.Primes.prodNatEquiv (fun m => F m.val)]
                    apply tsum_congr
                    intro pk
                    rw [Nat.Primes.coe_prodNatEquiv_apply, hF]
                    grind]
                exact tsum_subtype_eq_of_support_subset (by
                    intro n hn
                    rw [Function.mem_support] at hn
                    by_contra hpp
                    apply hn
                    simp only [hF, vonMangoldt_eq_zero_iff.mpr hpp, zero_div])]
            symm
            rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (show ∀ x ∈ Set.Ioi 1, (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s) = ∑' d : ℕ, Mertens.LogZetaInteg.f s d x by
                intro x hx
                rw [(show ∀ x ∈ Set.Ioi (1:ℝ), (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s) = (∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, Mertens.LogZetaInteg.c d) * x ^ (-s) by
                    intro x hx
                    simp only [Mertens.E₂Λ, Mertens.LogZetaInteg.c]
                    ring) x hx]
                simp only [Mertens.LogZetaInteg.f]
                rw [Finset.sum_mul]
                have hx0 : 0 ≤ x := by grind
                rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊x⌋₊) ?_]
                · apply Finset.sum_congr rfl
                  intro d hd
                  simp only [Finset.mem_Ioc] at hd
                  have hdx : (d:ℝ) ≤ x := by
                    rw [← Nat.le_floor_iff hx0]; exact hd.2
                  rw [Set.indicator_of_mem (by simpa using hdx)]
                · intro d hd
                  simp only [Finset.mem_Ioc, not_and, not_le] at hd
                  rcases Nat.eq_zero_or_pos d with hd0 | hd0
                  · subst hd0; simp
                  · have hfloor : ⌊x⌋₊ < d := hd hd0
                    have hdx : x < (d:ℝ) := by
                      rw [← Nat.floor_lt hx0]; exact hfloor
                    rw [Set.indicator_of_notMem (by grind)]
                    ring)]
            have hperterm : ∀ d : ℕ, ∫ x in Set.Ioi 1, Mertens.LogZetaInteg.f s d x = Mertens.LogZetaInteg.c d * (d ^ (1 - s) / (s - 1)) := by
              intro d
              rcases Nat.eq_zero_or_pos d with hd0 | hd0
              · subst hd0; simp [Mertens.LogZetaInteg.f]
              simp only [Mertens.LogZetaInteg.f]
              rw [MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_indicator measurableSet_Ici]
              congr 1
              set A : Set ℝ := Set.Ioi 1 ∩ Set.Ici d with hA
              rw [MeasureTheory.setIntegral_congr_set (show A =ᵐ[MeasureTheory.MeasureSpace.volume] Set.Ioi d by
                  have h1 : A =ᵐ[MeasureTheory.MeasureSpace.volume] (Set.Ici (1:ℝ) ∩ Set.Ici (d:ℝ) : Set ℝ) :=
                    MeasureTheory.ae_eq_set_inter MeasureTheory.Ioi_ae_eq_Ici (MeasureTheory.ae_eq_refl _)
                  rw [Set.Ici_inter_Ici, max_eq_right (by exact_mod_cast hd0)] at h1
                  exact h1.trans MeasureTheory.Ioi_ae_eq_Ici.symm), integral_Ioi_rpow_of_lt (by linarith) (by exact_mod_cast hd0),
                show -s + 1 = 1 - s by ring]
              grind
            have hnorm_int : ∀ d : ℕ,
                ∫ x in Set.Ioi 1, ‖Mertens.LogZetaInteg.f s d x‖ = Mertens.LogZetaInteg.c d * (d ^ (1 - s) / (s - 1)) := by
              intro d
              rw [← hperterm d]
              apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
              intro x hx
              simp only [Set.mem_Ioi] at hx
              have hfnn : 0 ≤ Mertens.LogZetaInteg.f s d x := by
                simp only [Mertens.LogZetaInteg.f]
                apply mul_nonneg (Mertens.LogZetaInteg.c_nonneg d)
                by_cases hxd : (d:ℝ) ≤ x
                · rw [Set.indicator_of_mem (by simpa using hxd)]
                  positivity
                · rw [Set.indicator_of_notMem (by simpa using hxd)]
              change ‖Mertens.LogZetaInteg.f s d x‖ = Mertens.LogZetaInteg.f s d x
              rw [Real.norm_eq_abs, abs_of_nonneg hfnn]
            rw [show ∫ x in Set.Ioi 1, ∑' d : ℕ, Mertens.LogZetaInteg.f s d x = ∑' d : ℕ, ∫ x in Set.Ioi 1, Mertens.LogZetaInteg.f s d x by
                refine (MeasureTheory.integral_tsum_of_summable_integral_norm (by
                    intro d
                    unfold Mertens.LogZetaInteg.f
                    apply MeasureTheory.Integrable.const_mul
                    rw [show MeasureTheory.Integrable ((Set.Ici (d:ℝ)).indicator fun x => x ^ (-s))
                        (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioi 1))
                      ↔ MeasureTheory.IntegrableOn ((Set.Ici (d:ℝ)).indicator fun x => x ^ (-s))
                          (Set.Ioi (1:ℝ)) MeasureTheory.MeasureSpace.volume from Iff.rfl,
                      MeasureTheory.integrableOn_indicator_iff measurableSet_Ici]
                    apply MeasureTheory.IntegrableOn.mono_set
                      (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num : (0:ℝ) < 1/2))
                    grind) ?_).symm
                grind [Mertens.LogZetaInteg.summable_c_term]]
            simp_rw [hperterm]
            rw [← tsum_mul_left]
            apply tsum_congr
            intro d
            rcases Nat.eq_zero_or_pos d with hd0 | hd0
            · subst hd0; simp
            · have hdR : 0 < (d:ℝ) := by exact_mod_cast hd0
              have hsub : (d:ℝ) ^ (1 - s) = (d:ℝ) ^ (-s) * (d:ℝ) := by
                rw [show 1 - s = -s + 1 by ring, Real.rpow_add hdR, Real.rpow_one]
              have hs1 : s - 1 ≠ 0 := by linarith
              have hneg : (d:ℝ) ^ (-s) = ((d:ℝ) ^ s)⁻¹ := by
                rw [Real.rpow_neg (le_of_lt hdR)]
              unfold Mertens.LogZetaInteg.c
              grind]
        have key : ∫ x in Set.Ioi 1, (log (log x) + γ + E₂Λ x) * x ^ (-s)
            = (∫ x in Set.Ioi 1, log (log x) * x ^ (-s))
              + (∫ x in Set.Ioi 1, γ * x ^ (-s))
              + ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s) := by
          rw [← MeasureTheory.integral_add (integrableOn_log_log_mul_rpow s hs)
            (integrableOn_γ_mul_rpow s hs), ← MeasureTheory.integral_add (f := fun x => log (log x) * x ^ (-s) + γ * x ^ (-s))
            (g := fun x => E₂Λ x * x ^ (-s))
            ((integrableOn_log_log_mul_rpow s hs).add (integrableOn_γ_mul_rpow s hs))
            (integrableOn_E₂Λ_mul_rpow s hs)]
          grind
        grind [mul_integ_log_log_eq, mul_integ_gamma_eq]]
  -- The LHS is eventually constant, so its limit is that constant.
  have hlim := log_zeta_limit.sub (show Filter.Tendsto (fun s : ℝ => (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨X₀, hX₀⟩ : ∃ X, ∀ x ≥ X, |E₂Λ x| ≤ ε / 2 := by
        have := E₂Λ.bound'.def (by positivity : 0 < ε / 2)
        simp only [Real.norm_eq_abs, abs_one, mul_one] at this
        rw [Filter.eventually_atTop] at this; exact this
      set X := max X₀ 2 with hXdef
      have hX2 : 2 ≤ X := le_max_right _ _
      have hXge : ∀ x ≥ X, |E₂Λ x| ≤ ε / 2 := by grind
      set B := ∫ x in Set.Ioo 1 X, |E₂Λ x| with hBdef
      have hB0 : 0 ≤ B := by positivity
      refine ⟨min 1 (ε / 2 / (B + 1)), by positivity, ?_⟩
      intro s hs hdist
      simp only [Set.mem_Ioi] at hs
      rw [Real.dist_eq] at hdist
      have hs1 : s - 1 < min 1 (ε / 2 / (B + 1)) := by
        grind
      have hsm1 : 0 < s - 1 := by linarith
      have hintAbs : MeasureTheory.IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioi 1) MeasureTheory.MeasureSpace.volume := by
        have h2 : MeasureTheory.IntegrableOn (fun x => |E₂Λ x * x ^ (-s)|) (Set.Ioi 1) MeasureTheory.MeasureSpace.volume :=
          (integrableOn_E₂Λ_mul_rpow s hs).abs
        refine h2.congr_fun ?_ measurableSet_Ioi
        intro x hx; simp only [Set.mem_Ioi] at hx
        change |E₂Λ x * x ^ (-s)| = |E₂Λ x| * x ^ (-s)
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      have hp1 : ∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s) ≤ B := by
        rw [hBdef]
        have ha : MeasureTheory.IntegrableOn (fun x => |E₂Λ x|) (Set.Ioo 1 X) MeasureTheory.MeasureSpace.volume := (show MeasureTheory.IntegrableOn E₂Λ (Set.Ioo 1 X) MeasureTheory.MeasureSpace.volume by
            apply MeasureTheory.IntegrableOn.mono_set _ (show Set.Ioo (1 : ℝ) X ⊆ Set.Ioo 1 2 ∪ Set.Icc 2 X by grind)
            apply MeasureTheory.IntegrableOn.union
            · refine MeasureTheory.Integrable.mono' (show MeasureTheory.IntegrableOn (fun x => |log (x - 1)| + log 2 + |γ|) (Set.Ioo 1 2) MeasureTheory.MeasureSpace.volume by
                have hsum : MeasureTheory.IntegrableOn (fun x => |log (x - 1)| + (log 2 + |γ|)) (Set.Ioo 1 2) MeasureTheory.MeasureSpace.volume :=
                  (show MeasureTheory.IntegrableOn (fun x => |log (x - 1)|) (Set.Ioo 1 2) MeasureTheory.MeasureSpace.volume by
                      have h0 : IntervalIntegrable (fun x => log x) MeasureTheory.MeasureSpace.volume 0 1 :=
                        intervalIntegral.intervalIntegrable_log'
                      have h1 : IntervalIntegrable (fun x => log (x - 1)) MeasureTheory.MeasureSpace.volume (0 + 1) (1 + 1) :=
                        h0.comp_sub_right 1
                      norm_num at h1
                      exact (h1.1.mono_set Set.Ioo_subset_Ioc_self).abs).add (by simp)
                grind) measurable_E₂Λ.aestronglyMeasurable ?_
              filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioo] with x hx
              rw [Real.norm_eq_abs]; exact show |E₂Λ x| ≤ |log (x - 1)| + log 2 + |γ| by
                  obtain ⟨hx1, hx2⟩ := hx
                  have hloglog : |log (log x)| ≤ |log (x - 1)| + log 2 := by
                    have hupper : log (log x) ≤ log (x - 1) := Real.log_le_log (Real.log_pos hx1) (by
                        have := Real.log_le_sub_one_of_pos (by linarith)
                        linarith)
                    have hlower : log (x - 1) - log 2 ≤ log (log x) := by
                      have := Real.log_le_log (by positivity) (show (x - 1) / 2 ≤ log x by
                          have h := Real.log_le_sub_one_of_pos (x := 1 / x) (by positivity)
                          rw [Real.log_div one_ne_zero (by positivity), Real.log_one] at h
                          have h12 : (x - 1) / 2 ≤ 1 - 1 / x := by
                            rw [← sub_nonneg]
                            rw [show 1 - 1 / x - (x - 1) / 2 = (3 * x - 2 - x ^ 2) / (2 * x) by
                                field_simp
                                ring]; exact div_nonneg (by nlinarith) (by positivity)
                          linarith)
                      rwa [Real.log_div (by linarith) (by norm_num)] at this
                    grind
                  grind [E₂Λ_eq_on_Ioo]
            · refine MeasureTheory.Integrable.mono' (g := fun _ => (log 4 + 6) / log 2) ?_
                measurable_E₂Λ.aestronglyMeasurable ?_
              · simp
              · filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Icc] with x hx
                rw [Real.norm_eq_abs]; exact (E₂Λ.abs_le hx.1).trans <| div_le_div_of_nonneg_left (by positivity)
                    (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hx.1)).abs
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo]
        apply MeasureTheory.setIntegral_mono_on (hintAbs.mono_set Set.Ioc_subset_Ioi_self) (ha.congr_set_ae (MeasureTheory.Ioo_ae_eq_Ioc).symm) measurableSet_Ioc
        intro x hx
        have hle1 : x ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by grind) (by linarith)
        calc _ ≤ _ := by gcongr
          _ = _ := mul_one _
      have hXpow : X ^ (1 - s) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      have hbound : (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) ≤ (s - 1) * B + ε / 2 := by
        rw [show ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) = (∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s)) + ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) by
            rw [show Set.Ioi 1 = Set.Ioc 1 X ∪ Set.Ioi X by grind, MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
              (hintAbs.mono_set (by grind))
              (hintAbs.mono_set (by grind))], mul_add]
        have ht2 : (s - 1) * ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) ≤ ε / 2 := by
          calc _
              ≤ _ :=
                mul_le_mul_of_nonneg_left (show ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) ≤ ε / 2 * (X ^ (1 - s) / (s - 1)) by
                    rw [← show ∫ x in Set.Ioi X, x ^ (-s) = X ^ (1 - s) / (s - 1) by
                        rw [integral_Ioi_rpow_of_lt (by linarith) (by linarith),
                          show -s + 1 = 1 - s by ring, show 1 - s = -(s - 1) by ring]
                        grind, ← MeasureTheory.integral_const_mul]
                    apply MeasureTheory.setIntegral_mono_on (hintAbs.mono_set (Set.Ioi_subset_Ioi (by linarith))) ((integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith)).const_mul (ε / 2)) measurableSet_Ioi
                    intro x hx
                    have hxpos : 0 < x := by grind
                    have hb : |E₂Λ x| ≤ ε / 2 := by grind
                    gcongr) hsm1.le
            _ = ε / 2 * X ^ (1 - s) := by
                  grind
            _ ≤ ε / 2 * 1 := by gcongr
            _ = _ := mul_one _
        nlinarith
      have habs_le : |(s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)|
          ≤ (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) := by
        rw [abs_mul, abs_of_pos hsm1]
        gcongr
        rw [← Real.norm_eq_abs]
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
        simp only [Set.mem_Ioi] at hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      rw [Real.dist_eq, sub_zero]
      have hfin : (s - 1) * B + ε / 2 < ε := by
        have h3 : ε / 2 / (B + 1) * (B + 1) = ε / 2 := by field_simp
        linarith [mul_lt_mul_of_pos_right (show s - 1 < ε / 2 / (B + 1) by grind) (show 0 < B + 1 by linarith)]
      grind)
  rw [sub_zero] at hlim
  exact tendsto_nhds_unique (by
      refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin] with s hs
      grind) hlim

theorem γ.eq_eulerMascheroni : γ = eulerMascheroniConstant := by
  linarith [Real.eulerMascheroniConstant_eq_neg_deriv, deriv_gamma_add_γ_eq_zero]

noncomputable def M  := (∫ t in Set.Ioi 2, E₁p t / (t * log t^2)) + 1 - log (log 2)

section
variable (x : ℝ)

noncomputable abbrev E₂p  := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p - log (log x) - M

theorem sum_prime_div_eq : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p = log (log x) + M + E₂p x := by
    ring

end

theorem E₂p.abs_le {x } (hx : 2 ≤ x) :
    |E₂p x| ≤ (log 4 + 6 + E₁) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [show E₂p x = E₁p x / log x - ∫ t in Set.Ioi x, E₁p t / (t * log t^2) by
        unfold E₂p
        rw [sum_filter, ← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp [Nat.not_prime_one])]
        have (n : ℕ) : (if Nat.Prime n then (1 : ℝ) / n else 0) = (if Nat.Prime n then log n / n else 0) / log n := by
          split_ifs with h
          · have : log n ≠ 0 := by simp; grind [h.two_le]
            field
          · simp
        simp_rw [this]
        rw [sum_div_log_eq hx, sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter, sum_log_prime_div_eq]
        have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, if Nat.Prime n then log ↑n / ↑n else 0) / (t * log t ^ 2) = ∫ t in 2..x, 1 / (t * log t) + E₁p t / (t * log t ^2) := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
          rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter, sum_log_prime_div_eq]
          field
        rw [this, intervalIntegral.integral_add]
        · rw [integral_one_div_mul_log hx, add_div, div_self (by simp; grind)]
          unfold M
          calc
          _ = E₁p x / log x + (∫ (x : ℝ) in 2..x, E₁p x / (x * log x ^ 2)) -
            ∫ (t : ℝ) in Set.Ioi 2, E₁p t / (t * log t ^ 2) := by ring
          _ = _ := by
            rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁p_div_mul_log_sq (by rfl)) (integrable_E₁p_div_mul_log_sq hx)]
            ring
        · exact intervalIntegrable_one_div_mul_log hx
        · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
          exact integrable_E₁p_div_mul_log_sq  (by rfl)|>.mono (by grind) (by rfl), abs_le']
    constructor
    · grw [E₁p.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≥ (- 2 - E₁) / log x := calc
        _ ≥ _ := by
          apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (-2 - E₁) hx)
            (integrable_E₁p_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.ge (by linarith)
        _ = _ := integ_div_mul_log_sq (-2 - E₁) hx
      grind
    grw [E₁p.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ _ := by
          apply MeasureTheory.setIntegral_mono_on (integrable_E₁p_div_mul_log_sq hx)
            (integrable_const_div_mul_log_sq _ hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.le (by linarith)
        _ = _ := integ_div_mul_log_sq _ hx
    grind

theorem E₂p.bound : E₂p =O[atTop] fun x ↦ 1 / log x := by
    simp only [one_div, isBigO_iff, norm_eq_abs, norm_inv, eventually_atTop]
    use log 4 + 6 + E₁, 2
    intro x hx
    convert E₂p.abs_le hx using 1
    have : 0 < log x := by apply log_pos; linarith
    grind

theorem sum_prime_div_eq_log_log : ∃ C, ∀ x, 2 ≤ x →
    |∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1:ℝ) / p - log (log x)| ≤ C := by
    use |M| + (log 4 + 6 + E₁) / log 2
    intro x hx
    rw [sum_prime_div_eq]
    calc
      _ = |M + E₂p x| := by ring_nf
      _ ≤ |M| + (log 4 + 6 + E₁) / log x := by grw [abs_add_le, E₂p.abs_le hx]
      _ ≤ _ := by
        gcongr
        have : 0 < log 4 := by positivity
        linarith [E₁.nonneg]

lemma HasSum_log_one_sub_one_div_prime {p : ℕ} (hp : p.Prime) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) / (( n + 1) * p ^ (n + 1))) (log (1 - 1 / p)) := by
  convert! Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 / p) _|>.neg using 1
  · ext
    rw [div_pow, one_pow, div_div]
    ring
  · ring
  · simp only [one_div, abs_inv, Nat.abs_cast]
    exact inv_lt_one_of_one_lt₀ (mod_cast hp.one_lt)

lemma E₂Λ_sub_E₂p_tendsto :
    Tendsto (E₂Λ - E₂p) atTop (nhds 0) := isLittleO_one_iff ℝ|>.mp <| E₂Λ.bound'.sub (E₂p.bound.trans_isLittleO inv_log_eq_o_one)

/-- Function used in the proof of `M.eq`, `Λ n / n * log n` restricted to not primes. -/
noncomputable abbrev M_eq_f (n) :=
    if ¬n.Prime then Λ n /(n * log n) else 0

lemma E₂Λ_sub_E₂p_eq (x) :
    E₂Λ x - E₂p x = ∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_f n - (γ - M) := by
  calc
  _ = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / (n * log n) - ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 : ℝ) / p - (γ - M) := by ring
  _ = _ := by
    rw [sum_filter, ← sum_sub_distrib]
    congr
    ext n
    split_ifs with hn
    · rw [vonMangoldt_apply_prime hn]
      have : log n ≠ 0 := by simp; grind [hn.two_le]
      field
    · ring

lemma M_eq_f.sum_tendsto :
    Tendsto (fun (x : ℝ) ↦ ∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_f n) atTop (nhds (γ - M)) := by
  apply tendsto_sub_nhds_zero_iff.mp
  convert E₂Λ_sub_E₂p_tendsto using 1
  ext
  rw [← E₂Λ_sub_E₂p_eq]
  simp

lemma M_eq_f.HasSum :
    HasSum M_eq_f (γ - M) := by
  refine hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ ?_) _|>.mpr (by
      have : Tendsto (fun (N : ℕ) ↦ (∑ n ∈ Ioc 0 ⌊(N : ℝ)⌋₊, M_eq_f n)) atTop (nhds (γ - M)) := M_eq_f.sum_tendsto.comp tendsto_natCast_atTop_atTop
      simp_rw [Nat.floor_natCast] at this
      apply (this.comp (tendsto_sub_atTop_nat 1)).congr'
      filter_upwards [eventually_ge_atTop 1] with N hn
      rw [Nat.range_eq_Icc_zero_sub_one, ← add_sum_Ioc_eq_sum_Icc] <;> grind)
  positivity

lemma M_eq_f.sum_primes :
    ∑' (p : Nat.Primes), M_eq_f p = 0 := by
  convert! tsum_zero with p
  grind

lemma tsum_primes_eq_tsum_ite (f : ℕ → ℝ) :
    ∑' (n : Nat.Primes), f n = ∑' (n : ℕ), if n.Prime then f n else 0 := by
  convert! _root_.tsum_subtype Nat.Prime f using 2
  ext
  congr

lemma tsum_M_eq_f_eq_tsum :
    -∑' (n : ℕ), M_eq_f n = ∑' p : ℕ, if p.Prime then log (1 - 1 / p) + 1 / p else 0 := by
  rw [tsum_eq_tsum_primes_add_tsum_primes_of_support_subset_prime_powers M_eq_f.HasSum.summable
    (fun n hn ↦ (by simp_all [vonMangoldt_ne_zero_iff])), M_eq_f.sum_primes, zero_add,
    tsum_primes_eq_tsum_ite (fun p ↦ ∑' (k : ℕ), M_eq_f (p ^ (k + 2))), ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  split_ifs with hn
  · rw [← HasSum_log_one_sub_one_div_prime hn|>.tsum_eq, HasSum_log_one_sub_one_div_prime hn|>.summable.tsum_eq_zero_add]
    simp only [ite_not, Nat.cast_pow, log_pow, Nat.cast_add, Nat.cast_ofNat, CharP.cast_eq_zero,
      zero_add, pow_one, one_mul, Nat.cast_one, one_div]
    trans -∑' (k : ℕ), (1 : ℝ) / ((k + 2) * n ^ (k + 2))
    · congr
      ext k
      have : ¬ Nat.Prime (n ^ (k + 2)) := by exact Nat.Prime.not_prime_pow (by grind)
      simp only [this, ↓reduceIte, one_div, mul_inv_rev]
      rw [vonMangoldt_apply_pow (by grind), vonMangoldt_apply_prime hn]
      have : log n ≠ 0 := by simp; grind [hn.two_le]
      field
    · rw [← tsum_neg]
      grind
  · ring

theorem M.eq : M = γ + ∑' p : ℕ, if p.Prime then log (1 - 1 / p) + 1 / p else 0 := by
  rw [← tsum_M_eq_f_eq_tsum, M_eq_f.HasSum.tsum_eq]
  ring

noncomputable def E₃ (x)  := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, log (1 - 1 / p) + log (log x) + eulerMascheroniConstant

theorem prod_one_minus_div_prime_eq {x } (hx : 1 < x) :
    ∏ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 - (1 : ℝ) / p) =
      exp (-eulerMascheroniConstant) * exp (E₃ x) / log x := by
  have hlog : 0 < log x := log_pos hx
  rw [E₃, exp_add, exp_add, exp_sum, exp_log hlog, exp_neg,
    prod_congr rfl fun p hp ↦ exp_log ((show ∀ {p : ℕ}, p.Prime → (0 : ℝ) < 1 - 1 / p from fun {p} hp ↦ by
          have : (2 : ℝ) ≤ p := mod_cast hp.two_le
          grind [one_div_le_one_div_of_le two_pos this]) (mem_filter.mp hp).2)]
  field_simp

noncomputable abbrev M_eq_summand (p : ℕ) := if p.Prime then log (1 - 1 / p) + 1 / p else 0

lemma M_eq_summand_bound (n) :
    |M_eq_summand n| ≤ 2 / n ^ 2 := by
  unfold M_eq_summand
  split_ifs with h
  · trans 1 / n ^ 2 / (1 - 1 / n)
    · convert abs_log_sub_add_sum_range_le (x := 1 / n) _ 1 using 1
      · rw [add_comm]
        simp
      · simp
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast h.one_lt)
    rw [(by ring : (2 : ℝ) / n ^ 2 = 1 / n ^ 2 / (1 / 2))]
    gcongr
    suffices (1 : ℝ) / n ≤ 1 / 2 by linarith
    gcongr
    exact_mod_cast h.two_le
  · rw [abs_zero]
    positivity

lemma M_eq_summable : Summable M_eq_summand := by
  apply Summable.of_abs
  exact Summable.of_nonneg_of_le (by simp) M_eq_summand_bound (Summable.const_div (by simp) _)

lemma tsum_M_eq_summand_eq :
    ∑' (n : ℕ), M_eq_summand n = M - γ := by
  rw [M.eq]
  grind

lemma sum_one_div_sq_le {N : ℝ} (hN : 1 ≤ N) :
    ∑' (n : ℕ), (1 : ℝ) / (n + N) ^ 2 ≤ 2 / N := by
  grw [AntitoneOn.tsum_le_integral (f := (fun t ↦ 1 / (t + N) ^ 2))]
  · have hd : ∀ x ∈ Set.Ici 0, HasDerivAt (fun t ↦ -1 / (t + N)) (1 / (x + N) ^ 2) x := by
      intro t ht
      convert! HasDerivAt.fun_div (d' := (1 : ℝ)) (hasDerivAt_const ..) _ _ using 1
      · ring
      · simpa using hasDerivAt_id' t
      grind
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun _ _ ↦ (by positivity)) ((tendsto_atTop_add_const_right atTop N tendsto_id).const_div_atTop _)]
    ring_nf
    rw [mul_two]
    gcongr
    field_simp
    exact hN
  · unfold AntitoneOn
    intro a ha b hb h
    beta_reduce
    simp at ha hb
    gcongr
  · convert! integrableOn_add_rpow_Ioi_of_lt (by norm_num : (-2 : ℝ) < -1) (by linarith : -N < 0) using 2
    simp
  · exact fun _ _ ↦ (by positivity)

lemma sum_M_eq_summand_le {N } (hN : 0 < N) :
    |∑ n ∈ range N, M_eq_summand n - (M - γ)| ≤ 4 / N := by
  rw [← tsum_M_eq_summand_eq, ← M_eq_summable.sum_add_tsum_nat_add N]
  simp only [sub_add_cancel_left, abs_neg]
  rw [← norm_eq_abs]
  have summable := summable_nat_add_iff N|>.mpr M_eq_summable.norm
  apply norm_tsum_le_tsum_norm summable|>.trans
  apply Summable.tsum_le_tsum (fun _ ↦ M_eq_summand_bound _) summable _|>.trans
  · conv => lhs; arg 1; ext; rw [← mul_one_div]
    rw [tsum_mul_left]
    push_cast
    grw [sum_one_div_sq_le (mod_cast hN)]
    ring_nf
    rfl
  · exact summable_nat_add_iff N|>.mpr (summable_one_div_nat_pow.mpr one_lt_two) |>.const_div _

lemma sum_M_eq_summand_le' {x } (hx : 2 ≤ x) :
    |∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_summand n - (M - γ)| ≤ 4 / x := by
  have := sum_M_eq_summand_le (by grind : 0 < ⌊x⌋₊ + 1)
  rw [Nat.range_eq_Icc_zero_sub_one _ (by grind), ← add_sum_Ioc_eq_sum_Icc (by grind),
    (by simp : M_eq_summand 0 = 0), zero_add] at this
  simp only [add_tsub_cancel_right, Nat.cast_add, Nat.cast_one] at this
  grw [this]
  gcongr
  exact Nat.lt_floor_add_one _|>.le

theorem E₃.abs_le : ∃ C, ∀ x, 2 ≤ x → |E₃ x| ≤ C / log x := by
  unfold E₃
  refine ⟨4 + (log 4 + 6 + E₁), fun x hx ↦ ?_⟩
  calc
  _ = |(∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_summand n - (M - γ)) - E₂p x| := by
    unfold E₂p
    have (n : ℕ) : M_eq_summand n = (if n.Prime then log (1 - 1 / n) else 0) + if n.Prime then (1 : ℝ) / n else 0 := by
      grind
    simp_rw [this]
    rw [sum_filter, sum_filter, sum_add_distrib, γ.eq_eulerMascheroni]
    ring_nf
  _ ≤ _ := by
    grw [abs_sub, E₂p.abs_le hx, sum_M_eq_summand_le' hx]
    have : 4 / x ≤ 4 / log x := by
      gcongr
      · exact log_pos (by linarith)
      · exact log_le_self (by linarith)
    grind
