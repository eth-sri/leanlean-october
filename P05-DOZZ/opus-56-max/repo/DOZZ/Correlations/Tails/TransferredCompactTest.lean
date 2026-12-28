module

public import DOZZ.Correlations.Tails.UnpinnedDensity
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory Set
open scoped CompactlySupported

namespace DOZZ.Proofs

/-- The pin-removal weight applied to a translated compact test is again a compact test. -/
theorem transferred_compact_test (z : ℂ) (γ : ℝ)
    (f : BoundedContinuousFunction ℂ ℝ) (hf : HasCompactSupport f) :
    ∃ g : BoundedContinuousFunction ℂ ℝ, HasCompactSupport g ∧
      ∀ w, g w = f (w-z) * Real.exp ((γ ^ 2 + 4) * Real.log (normPlus w)) := by
  let g (w : ℂ) := f (w-z) * Real.exp ((γ ^ 2 + 4) * Real.log (normPlus w))
  let gc : C_c(ℂ, ℝ) := ⟨⟨g, by
      apply Continuous.mul (by fun_prop)
      apply Real.continuous_exp.comp
      apply continuous_const.mul
      apply Continuous.log
      · unfold normPlus
        fun_prop
      grind [normPlus]⟩, (hf.comp_homeomorph (Homeomorph.addRight (-z))).mul_right⟩
  exact ⟨gc.toBoundedContinuousFunction, gc.hasCompactSupport, fun w => rfl⟩

end DOZZ.Proofs
