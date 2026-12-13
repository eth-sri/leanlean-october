module
/- Isolated from Scott McColm, smccolm/Lean pin 6e2d10c6c2252ee1575bb7ef12dea12e2f1a3af1. MIT-0. See notes/guth-maynard-affine-reuse-audit.md. -/
public import Mathlib
public import MathCollab.Density.DivisorGrowth

@[expose] public section
open Complex Finset Filter FourierTransform MeasureTheory Real Set
open scoped ContDiff FourierTransform Topology
namespace RiemannZeta.GuthMaynard

def DivisorCountBoundProp : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε

theorem divisorCountBound_native : DivisorCountBoundProp := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := MathCollab.Density.divisor_card_subpower hε
  exact ⟨C,by linarith,h⟩

end RiemannZeta.GuthMaynard
