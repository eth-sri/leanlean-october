/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Statements.Defs.DualMu

import DOZZ.DOZZAlgebra.GenericLocus
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # DOZZ — punctured limit of the reflection coefficient at Q -/

@[expose] public section

open Complex Filter Set Topology

namespace DOZZ.Proofs

variable {γ : ℝ}

/-- The reflection coefficient has punctured limit `-1` at `Q`. -/
theorem reflectionDOZZ_tendsto_Q (hγ : 0 < γ) (hγ2 : γ < 2) {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (reflectionDOZZ γ μ) (𝓝[≠] (Q γ : ℂ)) (𝓝 (-1)) := by
  have hγne : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
  have hd : Tendsto (fun α : ℂ => (Q γ : ℂ) - α) (𝓝[≠] (Q γ : ℂ)) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using (show ContinuousAt (fun α : ℂ => (Q γ : ℂ) - α) (Q γ : ℂ) by fun_prop).tendsto.mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with α hα; exact sub_ne_zero.2 (Ne.symm hα)⟩
  have hscale : ∀ c : ℂ, c ≠ 0 → Tendsto (fun α => c * ((Q γ : ℂ) - α)) (𝓝[≠] (Q γ : ℂ)) (𝓝[≠] 0) := fun c hc =>
    tendsto_nhdsWithin_iff.2 ⟨by simpa using (tendsto_nhds_of_tendsto_nhdsWithin hd).const_mul c,
      by filter_upwards [self_mem_nhdsWithin] with α hα; exact mul_ne_zero hc (sub_ne_zero.2 (Ne.symm hα))⟩
  have hGammaRatio : Tendsto (fun x : ℂ => Complex.Gamma (-x) / Complex.Gamma x) (𝓝[≠] 0) (𝓝 (-1)) := by
    have h1 : Tendsto (fun x : ℂ => -(Complex.Gamma (1 - x) / Complex.Gamma (1 + x))) (𝓝[≠] 0) (𝓝 (-1)) := by
      have hm : Tendsto (fun x : ℂ => Complex.Gamma (1 - x)) (𝓝[≠] 0) (𝓝 1) := by
        simpa [Function.comp_def, Complex.Gamma_one] using Complex.continuousAt_Gamma_one.tendsto.comp
          (by simpa using (show ContinuousAt (fun x : ℂ => 1 - x) 0 by fun_prop).tendsto.mono_left nhdsWithin_le_nhds)
      have hp : Tendsto (fun x : ℂ => Complex.Gamma (1 + x)) (𝓝[≠] 0) (𝓝 1) := by
        simpa [Function.comp_def, Complex.Gamma_one] using Complex.continuousAt_Gamma_one.tendsto.comp
          (by simpa using (show ContinuousAt (fun x : ℂ => 1 + x) 0 by fun_prop).tendsto.mono_left nhdsWithin_le_nhds)
      simpa using (hm.div hp one_ne_zero).neg
    refine (tendsto_congr' ?_).2 h1
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos), self_mem_nhdsWithin] with x hx h0
    have hx0 : x ≠ 0 := h0
    have hG : Complex.Gamma (1 + x) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
      have := (abs_lt.1 (lt_of_le_of_lt (Complex.abs_re_le_norm x) (by simpa [Metric.mem_ball] using hx))).1
      simp; linarith)
    have hr1 : Complex.Gamma (1 - x) = -x * Complex.Gamma (-x) := by
      simpa [sub_eq_add_neg, add_comm] using Complex.Gamma_add_one (-x) (neg_ne_zero.2 hx0)
    have hr2 : Complex.Gamma (1 + x) = x * Complex.Gamma x := by
      simpa [add_comm] using Complex.Gamma_add_one x hx0
    rw [hr1, hr2]; field_simp [hx0, hG]
  have hx1 : Tendsto (fun α => (γ : ℂ) * ((Q γ : ℂ) - α) / 2) (𝓝[≠] (Q γ : ℂ)) (𝓝[≠] 0) := by
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hscale ((γ : ℂ) / 2) (div_ne_zero hγne (by norm_num))
  have hx2 : Tendsto (fun α => 2 * ((Q γ : ℂ) - α) / (γ : ℂ)) (𝓝[≠] (Q γ : ℂ)) (𝓝[≠] 0) := by
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hscale (2 / (γ : ℂ)) (div_ne_zero (by norm_num) hγne)
  have hpow : Tendsto (fun α => ((dozzBase γ μ : ℝ) : ℂ) ^ (2 * ((Q γ : ℂ) - α) / (γ : ℂ))) (𝓝[≠] (Q γ : ℂ)) (𝓝 1) := by
    simpa using tendsto_const_nhds.cpow (tendsto_nhds_of_tendsto_nhdsWithin hx2)
      (Complex.ofReal_mem_slitPlane.2 (dozzBase_pos hγ hγ2 hμ))
  convert (hpow.neg.mul (hGammaRatio.comp hx1)).mul (hGammaRatio.comp hx2) using 1
  · ext α; simp [reflectionDOZZ]
  · simp

end DOZZ.Proofs
