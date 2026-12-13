module

public import NearlyMinimax.CompleteSaddleEnergyWitness
public import NearlyMinimax.PaperSharpUpper

@[expose] public section

noncomputable section
open Filter
open scoped Topology

namespace NearlyMinimax

/-! Analytic consequences for the paper's natural sample-size sequence. -/

theorem polynomial_bounds_nat_of_rateBracket {risk : ℕ → ℝ} {lam kappa a Gamma : ℝ}
    (hk : 0 < kappa) (h : HasNatRateBracket risk lam kappa a Gamma) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ epsilon : ℝ, 0 < epsilon →
      ∀ᶠ n : ℕ in atTop,
        c*(n : ℝ)^(-lam-epsilon) ≤ risk n ∧ risk n ≤ A*(n : ℝ)^(-lam) := by
  obtain ⟨c,A,hc,hA,hb⟩ := h
  refine ⟨c,A,hc,hA,fun epsilon he => ?_⟩
  filter_upwards [hb,tendsto_natCast_atTop_atTop.eventually
    (eventually_correction_between_powers kappa a he),
    tendsto_natCast_atTop_atTop.eventually
      ((tendsto_stretched_log_factor hk (a+Gamma)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1))),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 : ℝ))]
    with n hn hlow hupp hn1
  have hn0 : 0 < (n : ℝ) := by positivity
  constructor
  · apply le_trans _ hn.1
    rw [rateScale_eq_base_mul_correction]
    have hr : (n : ℝ)^(-lam-epsilon) = Real.exp (-lam*Real.log n)*(n : ℝ)^(-epsilon) := by
      rw [Real.rpow_def_of_pos hn0,Real.rpow_def_of_pos hn0,←Real.exp_add]
      congr 1
      ring
    rw [hr]
    bound
  · apply le_trans hn.2
    rw [rateScale_eq_base_mul_correction,Real.rpow_def_of_pos hn0, mul_comm (Real.log (n : ℝ)) (-lam)]
    bound

/-! The paper's main bracket and unconditional asymptotic consequences.
The statistical upper and lower bounds used here are proved for the original
model, with constants uniform over the open extension domain. -/

variable {d : ℕ} {C : ModelConstants d} (hreg : highSmoothnessRegime C)

theorem paper_main : MainBracketClaim C :=
  mainBracketClaim_of_separate_bounds C (by
      intro hreg
      obtain ⟨K, hK, n₀, hn₀, hT⟩ := paper_upper_sharp_estimator hreg
      refine ⟨K, hK, n₀, hn₀, ?_⟩
      intro U n hn
      obtain ⟨T, hr⟩ := hT U n hn
      exact minimaxRMS_le_of_estimator_rms hr) (paper_lower_sharp)

include hreg

end NearlyMinimax
