module

public import Erdos821.P3Clean.DensityBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Elementary scale estimates and exponential domination of fixed polynomials. -/

public section

open Filter

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph

theorem bigGroup_card (P : PrimeGroups) : Fintype.card P.BigGroup = P.bigGroups.card := by
  rw [Fintype.card_subtype]
  rfl

theorem bigPrime_lower (F) (x) (P : PrimeGroups) (hP : P.Admissible F x)
    (g : P.BigGroup) (p : P.Prime g.val) : Real.exp (L x ^ F.c) ≤ (p.val : ℝ) := by
  have h := hP.2.2.2.2.2 g.val p.val p.property
  grind

theorem density_power_error (eps : ℝ) (he : 0 ≤ eps) (q : ℕ) (ht : (q : ℝ) * eps ≤ 1) :
    1 ≤ (1 + eps) ^ q ∧ (1 + eps) ^ q - 1 ≤ 2 * q * eps ∧ (1 + eps) ^ q ≤ 3 := by
  have hlo : 1 ≤ (1 + eps) ^ q := one_le_pow₀ (by linarith)
  have hpow : (1 + eps) ^ q ≤ Real.exp ((q : ℝ) * eps) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by simpa only [add_comm] using Real.add_one_le_exp eps) q
  have ht0 : 0 ≤ q * eps := by positivity
  have herr := Real.abs_exp_sub_one_le (x := q * eps)
    (by grind)
  grind

theorem eventually_polynomial_exp (c : ℝ) (hc : 0 < c) (K s E : ℝ) :
    ∀ᶠ x : ℝ in atTop, K * L x ^ s / Real.exp (L x ^ c) ≤ L x ^ (-E) := by
  have hlog := Real.tendsto_log_atTop
  filter_upwards [((tendsto_exp_div_rpow_atTop ((s + E) / c)).comp ((tendsto_rpow_atTop hc).comp hlog)).eventually (eventually_ge_atTop K), hlog.eventually (eventually_ge_atTop 1)] with x hx hL
  have hp : 0 < L x := zero_lt_one.trans_le hL
  change K ≤ Real.exp (L x ^ c) / (L x ^ c) ^ ((s + E) / c) at hx
  rw [show (L x ^ c) ^ ((s + E) / c) = L x ^ (s + E) by
      rw [← Real.rpow_mul hp.le]
      grind] at hx
  have h := (le_div_iff₀ (Real.rpow_pos_of_pos hp (s + E))).mp hx
  rw [Real.rpow_add hp] at h
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  rw [Real.rpow_neg hp.le, mul_comm (L x ^ E)⁻¹]
  exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hp E)).mpr (by linarith)
