/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Statements.Defs.DualMu
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import DOZZ.Upsilon.StripIdentities

/-! # Uniqueness of the entire Upsilon continuation -/

@[expose] public section

open Filter Topology

namespace DOZZ.Proofs

variable {γ : ℝ}

private theorem openStrip_mem_nhds (q : ℝ) (hq : 0 < q) :
    {z : ℂ | 0 < z.re ∧ z.re < q} ∈ 𝓝 ((q : ℂ) / 2) :=
  (isOpen_Ioo.preimage Complex.continuous_re).mem_nhds (by simp [hq])

/-- Uniqueness of `Υ_{γ/2}` (identity theorem on the strip). -/
theorem IsUpsilon.unique {U V : ℂ → ℂ} (hγ : 0 < γ) (hU : IsUpsilon γ U)
    (hV : IsUpsilon γ V) : U = V :=
  AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hU.1.analyticAt z) (fun z _ => hV.1.analyticAt z) <| by
    filter_upwards [openStrip_mem_nhds (Q γ) (by unfold Q; positivity)] with z hz
    exact (hU.2 z hz.1 hz.2).trans (hV.2 z hz.1 hz.2).symm

/-- Reflection symmetry `Υ(Q - z) = Υ(z)`. -/
theorem IsUpsilon.reflect {U : ℂ → ℂ} (hγ : 0 < γ) (_hγ2 : γ < 2)
    (hU : IsUpsilon γ U) (z : ℂ) : U (Q γ - z) = U z :=
  congrFun (AnalyticOnNhd.eq_of_eventuallyEq
    (fun w _ => (hU.1.comp (by fun_prop : Differentiable ℂ fun w : ℂ => (Q γ : ℂ) - w)).analyticAt w)
    (fun w _ => hU.1.analyticAt w) <| by
      filter_upwards [openStrip_mem_nhds (Q γ) (by unfold Q; positivity)] with w hw
      have hw' : 0 < ((Q γ : ℂ) - w).re ∧ ((Q γ : ℂ) - w).re < Q γ := by simp; constructor <;> linarith [hw.1, hw.2]
      dsimp only [Function.comp_apply]
      rw [hU.2 _ hw'.1 hw'.2, upsilonLog_reflect γ w hw.1 hw.2, ← hU.2 w hw.1 hw.2]) z

end DOZZ.Proofs
