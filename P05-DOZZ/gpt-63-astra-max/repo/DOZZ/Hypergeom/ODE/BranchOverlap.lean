/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Hypergeom.ODE.PathContinuation
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Set Metric

/-- Continue the two-component Gauss system directly on convex neighborhoods of
segments from zero. Each nonzero point of such a segment is regular on the slit plane. -/
theorem _root_.DOZZ.gauss_hypergeometric_exists :
    ∃ H : ℂ → ℂ → ℂ → ℂ → ℂ, IsGaussHypergeometricFamily H := by
  let F (a b c z : ℂ) := (ordinaryHypergeometric a b c z, deriv (ordinaryHypergeometric a b c) z)
  refine ⟨fun a b c z => (radialContinuation (gaussSystemOperator a b c) (F a b c) z).1, ?_⟩
  intro a b c hc
  have seed : ContinuationChart (gaussSystemOperator a b c) (F a b c) (ball 0 1) (F a b c) := by
    refine ⟨convex_ball _ _, isOpen_ball, mem_ball_self one_pos, .rfl, ?_, ?_⟩
    · intro z hz
      have hf := ordinaryHypergeometric_analyticOnNhd_unitDisk a b c hc z hz
      exact hf.differentiableAt.prodMk hf.deriv.differentiableAt
    intro z hz h0
    have hf := ordinaryHypergeometric_analyticOnNhd_unitDisk a b c hc z hz
    refine (hf.differentiableAt.hasDerivAt.prodMk hf.deriv.differentiableAt.hasDerivAt).congr_deriv ?_
    simp only [F, gaussSystemOperator_apply]
    rw [(gaussHolomorphicOperator_eq_zero_iff_system_residual_eq_zero a b c _ h0
      (by rintro rfl; simp at hz)).mp
      (ordinaryHypergeometric_gaussEquation_on_unitDisk a b c hc z (by simpa using hz))]
  refine ⟨?_, fun z hz => congrArg Prod.fst (seed.agree (show z ∈ ball 0 1 by simpa using hz))⟩
  intro z hz
  refine (seed.differentiableAt gaussRegularPlane_isOpen
    (gaussSystemOperator_differentiableOn a b c) ?_).fst.differentiableWithinAt
  intro t ht hne
  refine ⟨hne, ?_⟩
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp at hre him
  have ht0 : t ≠ 0 := fun ht0 => hne (by rw [ht0, zero_smul])
  rcases hz with hz | hz
  · exact hz (him.resolve_left ht0)
  nlinarith [mul_lt_mul_of_pos_left hz (lt_of_le_of_ne ht.1 ht0.symm), ht.2]

end DOZZ.Proofs
