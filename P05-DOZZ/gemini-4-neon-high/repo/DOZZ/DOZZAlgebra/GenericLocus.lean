/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Statements.Defs.DualMu
import DOZZ.Upsilon.StripIdentities
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Topology.MetricSpace.Basic

/-! # Codiscrete affine loci for the DOZZ identities -/

@[expose] public section

open Complex Filter Set Topology

namespace DOZZ.Proofs

theorem eventually_affine_ne_neg_nat {c d : ℂ} (hc : c ≠ 0) :
    ∀ᶠ α : ℂ in codiscrete ℂ, ∀ n : ℕ, c * α + d ≠ -(n : ℂ) := by
  let f : ℕ → ℂ := fun n => -(c⁻¹) * (n : ℂ) - d / c
  have hf : IsClosedEmbedding f := by
    apply Metric.isClosedEmbedding_of_pairwise_le_dist (norm_pos_iff.mpr (neg_ne_zero.mpr (inv_ne_zero hc)))
    intro m n hmn
    have h1 : (1 : ℝ) ≤ |(m : ℝ) - n| := by simpa [Nat.dist_eq] using Nat.pairwise_one_le_dist hmn
    have h2 : ‖(m : ℂ) - n‖ = |(m : ℝ) - n| := by
      rw [show (m : ℂ) - n = (((m : ℝ) - n : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
    rw [dist_eq_norm, show f m - f n = -(c⁻¹) * ((m : ℂ) - n) by dsimp [f]; ring, norm_mul, h2]
    nlinarith [norm_nonneg (-(c⁻¹))]
  filter_upwards [compl_mem_codiscrete_iff.mpr ⟨hf.isClosed_range, hf.isEmbedding.isInducing.isDiscrete_range⟩] with α hα n heq
  refine hα ⟨n, ?_⟩
  dsimp [f]; field_simp [hc]; linear_combination -heq

theorem eventually_affine_lFun_ne_zero {c d : ℂ} (hc : c ≠ 0) :
    ∀ᶠ α : ℂ in codiscrete ℂ, lFun (c * α + d) ≠ 0 := by
  filter_upwards [eventually_affine_ne_neg_nat hc, eventually_affine_ne_neg_nat (c := -c) (d := 1 - d) (neg_ne_zero.mpr hc)]
    with α h1 h2
  exact div_ne_zero (Complex.Gamma_ne_zero h1) (Complex.Gamma_ne_zero fun n hn => h2 n (by linear_combination hn))

theorem eventually_upsilon_affine_ne_zero {γ : ℝ} {U : ℂ → ℂ}
    (hγ : 0 < γ) (hU : IsUpsilon γ U) {c d : ℂ} (hc : c ≠ 0) :
    ∀ᶠ α : ℂ in codiscrete ℂ, U (c * α + d) ≠ 0 := by
  have hf : AnalyticOnNhd ℂ (fun α => U (c * α + d)) Set.univ := fun α _ =>
    (hU.1.analyticAt _).comp (by fun_prop)
  have hf₀ : U (c * (((Q γ : ℂ) / 2 - d) / c) + d) ≠ 0 := by
    rw [show c * (((Q γ : ℂ) / 2 - d) / c) + d = (Q γ : ℂ) / 2 by field_simp [hc]; ring, IsUpsilon.center hγ hU]
    norm_num
  exact hf.preimage_zero_mem_codiscrete hf₀

theorem lFun_gammaSq_real (γ : ℝ) :
    lFun ((γ : ℂ) ^ 2 / 4) = ((Real.Gamma (γ ^ 2 / 4) / Real.Gamma (1 - γ ^ 2 / 4) : ℝ) : ℂ) := by
  rw [lFun, show (γ : ℂ) ^ 2 / 4 = ((γ ^ 2 / 4 : ℝ) : ℂ) by push_cast; ring,
    show 1 - ((γ ^ 2 / 4 : ℝ) : ℂ) = ((1 - γ ^ 2 / 4 : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.ofReal_div]

theorem dozzBase_pos {γ μ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ) :
    0 < dozzBase γ μ := by
  have hq : 0 < γ ^ 2 / 4 := by positivity
  rw [dozzBase, lFun_gammaSq_real, Complex.ofReal_re]
  exact mul_pos (mul_pos Real.pi_pos hμ) (div_pos (Real.Gamma_pos_of_pos hq) (Real.Gamma_pos_of_pos (by nlinarith)))

theorem lFun_mul_neg {q : ℂ} (hq : q ≠ 0)
    (hΓq : Complex.Gamma q ≠ 0) (hΓnegq : Complex.Gamma (-q) ≠ 0) :
    lFun q * lFun (-q) = -1 / q ^ 2 := by
  rw [lFun, lFun, show 1 - -q = q + 1 by ring, show 1 - q = -q + 1 by ring,
    Complex.Gamma_add_one (-q) (neg_ne_zero.mpr hq), Complex.Gamma_add_one q hq]
  field_simp [hq, hΓq, hΓnegq]

/-- Shared codiscrete algebraic step for both DOZZ formula shift equations (`s = γ/2` and `s = 2/γ`). -/
theorem dozzFormula_shift_of_step {γ μ : ℝ} {U : ℂ → ℂ} (hγ : 0 < γ) (hU : IsUpsilon γ U)
    {s : ℂ} {k coeff : ℂ → ℂ} (α₂ α₃ : ℂ)
    (hUshift : ∀ᶠ α in codiscrete ℂ,
      U (α + s) = k α * k (α - s) * U (α - s) ∧
      U ((α + s + α₂ + α₃ - 2 * Q γ) / 2) = k ((α - s + α₂ + α₃ - 2 * Q γ) / 2) * U ((α - s + α₂ + α₃ - 2 * Q γ) / 2) ∧
      U ((α - s + α₂ + α₃) / 2 - (α - s)) = k ((α + s + α₂ + α₃) / 2 - (α + s)) * U ((α + s + α₂ + α₃) / 2 - (α + s)) ∧
      U ((α + s + α₂ + α₃) / 2 - α₂) = k ((α - s + α₂ + α₃) / 2 - α₂) * U ((α - s + α₂ + α₃) / 2 - α₂) ∧
      U ((α + s + α₂ + α₃) / 2 - α₃) = k ((α - s + α₂ + α₃) / 2 - α₃) * U ((α - s + α₂ + α₃) / 2 - α₃))
    (hscal : ∀ᶠ α in codiscrete ℂ,
      ((dozzBase γ μ * (γ / 2) ^ (2 - γ ^ 2 / 2) : ℝ) : ℂ) ^ ((2 * Q γ - (α + s + α₂ + α₃)) / γ) *
        k α * k (α - s) * k ((α + s + α₂ + α₃) / 2 - (α + s)) =
      coeff α * ((dozzBase γ μ * (γ / 2) ^ (2 - γ ^ 2 / 2) : ℝ) : ℂ) ^ ((2 * Q γ - (α - s + α₂ + α₃)) / γ) *
        k ((α - s + α₂ + α₃ - 2 * Q γ) / 2) * k ((α - s + α₂ + α₃) / 2 - α₂) * k ((α - s + α₂ + α₃) / 2 - α₃)) :
    ∀ᶠ α₁ in codiscrete ℂ,
      dozzFormula γ μ U (α₁ + s) α₂ α₃ = coeff α₁ * dozzFormula γ μ U (α₁ - s) α₂ α₃ := by
  have hhalf : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hnhalf : (-1 / 2 : ℂ) ≠ 0 := by norm_num
  filter_upwards [hUshift, hscal,
    eventually_upsilon_affine_ne_zero hγ hU (d := (α₂ + α₃ - s - 2 * Q γ) / 2) hhalf,
    eventually_upsilon_affine_ne_zero hγ hU (d := (α₂ + α₃ + s - 2 * Q γ) / 2) hhalf,
    eventually_upsilon_affine_ne_zero hγ hU (d := (α₂ + α₃ - s) / 2) hnhalf,
    eventually_upsilon_affine_ne_zero hγ hU (d := (α₂ + α₃ + s) / 2) hnhalf,
    eventually_upsilon_affine_ne_zero hγ hU (d := (-α₂ + α₃ - s) / 2) hhalf,
    eventually_upsilon_affine_ne_zero hγ hU (d := (-α₂ + α₃ + s) / 2) hhalf,
    eventually_upsilon_affine_ne_zero hγ hU (d := (α₂ - α₃ - s) / 2) hhalf,
    eventually_upsilon_affine_ne_zero hγ hU (d := (α₂ - α₃ + s) / 2) hhalf]
    with α ⟨hA, h0, h1, h2, h3⟩ hs hu0 hu0p hu1 hu1p hu2 hu2p hu3 hu3p
  have e0 : (1 / 2 : ℂ) * α + (α₂ + α₃ - s - 2 * Q γ) / 2 = (α - s + α₂ + α₃ - 2 * Q γ) / 2 := by ring
  have e0p : (1 / 2 : ℂ) * α + (α₂ + α₃ + s - 2 * Q γ) / 2 = (α + s + α₂ + α₃ - 2 * Q γ) / 2 := by ring
  have e1 : (-1 / 2 : ℂ) * α + (α₂ + α₃ - s) / 2 = (α + s + α₂ + α₃) / 2 - (α + s) := by ring
  have e1p : (-1 / 2 : ℂ) * α + (α₂ + α₃ + s) / 2 = (α - s + α₂ + α₃) / 2 - (α - s) := by ring
  have e2 : (1 / 2 : ℂ) * α + (-α₂ + α₃ - s) / 2 = (α - s + α₂ + α₃) / 2 - α₂ := by ring
  have e2p : (1 / 2 : ℂ) * α + (-α₂ + α₃ + s) / 2 = (α + s + α₂ + α₃) / 2 - α₂ := by ring
  have e3 : (1 / 2 : ℂ) * α + (α₂ - α₃ - s) / 2 = (α - s + α₂ + α₃) / 2 - α₃ := by ring
  have e3p : (1 / 2 : ℂ) * α + (α₂ - α₃ + s) / 2 = (α + s + α₂ + α₃) / 2 - α₃ := by ring
  rw [e0] at hu0; rw [e0p] at hu0p; rw [e1] at hu1; rw [e1p] at hu1p
  rw [e2] at hu2; rw [e2p] at hu2p; rw [e3] at hu3; rw [e3p] at hu3p
  unfold dozzFormula
  rw [← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
  rw [hA, h0, h1, h2, h3]
  linear_combination (deriv U 0 * U (α - s) * U α₂ * U α₃ *
    U ((α - s + α₂ + α₃ - 2 * Q γ) / 2) * U ((α + s + α₂ + α₃) / 2 - (α + s)) *
    U ((α - s + α₂ + α₃) / 2 - α₂) * U ((α - s + α₂ + α₃) / 2 - α₃)) * hs

end DOZZ.Proofs
