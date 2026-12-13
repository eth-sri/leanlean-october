module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.Parabolic.LocalHolder
open Real
open Filter Set MeasureTheory
open scoped Topology

/-- A geometric envelope absorbs a recurrence with quadratic dyadic forcing. -/
theorem forced_recurrence_le_geometric
    {θ q E K : ℝ} (hθ : 0 ≤ θ) (hq : (1 / 4 : ℝ) ≤ q)
    (hE : 0 ≤ E) (hgap : E ≤ (q - θ) * K)
    (f : ℕ → ℝ) (hf0 : f 0 ≤ K)
    (hf : ∀ n, f (n + 1) ≤ θ * f n + E * (1 / 4 : ℝ) ^ n) :
    ∀ n, f n ≤ K * q ^ n := by
  intro n
  induction n with
  | zero => simpa only [pow_zero, mul_one] using hf0
  | succ n ih =>
    have hpow : (1 / 4 : ℝ) ^ n ≤ q ^ n := pow_le_pow_left₀ (by norm_num) hq n
    have hforce :=
      (mul_le_mul_of_nonneg_left hpow hE).trans
        (mul_le_mul_of_nonneg_right hgap (pow_nonneg (by linarith only [hq]) n))
    calc f (n + 1) ≤ θ * f n + E * (1 / 4 : ℝ) ^ n := hf n
      _ ≤ θ * (K * q ^ n) + ((q - θ) * K) * q ^ n :=
        add_le_add (mul_le_mul_of_nonneg_left ih hθ) hforce
      _ = K * q ^ (n + 1) := by rw [pow_succ]; ring

/-- Every contraction factor admits a strictly positive Hölder exponent below one. -/
theorem exists_holder_exponent_of_contraction {q : ℝ} (hq : q < 1) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ q ≤ (1 / 2 : ℝ) ^ α := by
  have hcont : ContinuousAt (fun α : ℝ => (1 / 2 : ℝ) ^ α) 0 :=
    continuousAt_const_rpow (by norm_num)
  have hnhds : {α : ℝ | q < (1 / 2 : ℝ) ^ α} ∈ 𝓝 0 :=
    hcont.preimage_mem_nhds (Ioi_mem_nhds (by simpa only [rpow_zero] using hq))
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hnhds
  let α := min (ε / 2) (1 / 2)
  have hα : 0 < α := lt_min (half_pos hε) (by norm_num)
  have hαε : α < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hα1 : α < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨α, hα, hα1, le_of_lt (hsub ?_)⟩
  change dist α 0 < ε
  simpa only [dist_eq, sub_zero, abs_of_pos hα] using hαε

/-- A dyadic scale chosen above `x` bounds the corresponding geometric decay by `2x`. -/
theorem geometric_decay_le_holder_power {q α x : ℝ}
    (hq : 0 ≤ q) (hα : 0 < α) (hqx : q ≤ (1 / 2 : ℝ) ^ α)
    (n : ℕ) (hn : (1 / 2 : ℝ) ^ (n + 1) < x) :
    q ^ n ≤ (2 * x) ^ α := by
  have hpow : (1 / 2 : ℝ) ^ n < 2 * x := by
    rw [pow_succ] at hn
    linarith only [hn]
  calc q ^ n ≤ ((1 / 2 : ℝ) ^ α) ^ n := pow_le_pow_left₀ hq hqx n
    _ = ((1 / 2 : ℝ) ^ n) ^ α := by
      rw [← rpow_natCast, ← rpow_mul (by norm_num),
        ← rpow_natCast, ← rpow_mul (by norm_num), mul_comm α (n : ℝ)]
    _ ≤ (2 * x) ^ α := rpow_le_rpow (pow_nonneg (by norm_num) n) hpow.le hα.le

/-- The literal real square integral is the square of the real L2 seminorm. -/
theorem integral_square_eq_eLpNorm_two_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f : α → ℝ) (hf : MemLp f 2 μ) :
    (∫ x, f x ^ 2 ∂μ) = (eLpNorm f 2 μ).toReal ^ 2 := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofReal (rpow_nonneg
    (integral_nonneg fun _ => sq_nonneg _) _), ENNReal.toReal_ofNat,
    norm_eq_abs, rpow_two, sq_abs]
  exact (rpow_inv_natCast_pow
    (integral_nonneg fun _ => sq_nonneg _) (by norm_num)).symm

end HypoellipticAleksandrov.Parabolic.LocalHolder
