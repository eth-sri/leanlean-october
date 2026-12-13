module

public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Analysis.Complex.Tietze
public import RequestProject.ReconBasic

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped ComplexConjugate Real

noncomputable section

namespace PolyaNeumann

variable {Ω : Set ℂ} {γ : ℝ → ℂ}

/-- A smooth real cutoff equal to `1` on a ball. -/
lemma exists_cutoff_one_on_ball (R : ℝ) (hR : 0 < R) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ ∀ z ∈ closedBall (0 : ℂ) R, χ z = 1 := by
  let b : ContDiffBump (0 : ℂ) := ⟨R, R + 1, hR, by linarith⟩
  exact ⟨b, b.contDiff, b.hasCompactSupport, fun z hz => b.one_of_mem_closedBall hz⟩

end PolyaNeumann
