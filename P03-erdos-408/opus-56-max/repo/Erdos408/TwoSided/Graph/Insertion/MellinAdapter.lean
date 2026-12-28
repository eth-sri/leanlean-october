module

public import Erdos408.TwoSided.Defs
public import Erdos821.Classical.FourierSeparation
public import Erdos821.P5Mellin.MellinCutoff

/-!
# The Mellin cutoff adapter

The adapter for X6 of `blueprint/two_sided_correlation.md` §4.2 (WD §5.2): upstream's
`mellinCutoffTask_proof` (for `MellinCutoffTask`) takes complex cutoffs with `CutoffBound`
derivative bounds and gives densities on `Fin 1 → ℝ`. Here the cutoff class `CutoffAdmissible`
satisfies `CutoffBound` at `C = 1`, `lo = κ⁻¹`, `hi = κ`, `bounds j = max (M j) 0` eventually;
`exists_mellinCutoff` (`Graph/Insertion.lean`) transports the densities to `ℝ` along
`t ↦ (fun _ => t)`.
-/

public section

namespace Erdos408.TwoSided.InsertionMellin

/-- The iterated derivatives of a smooth real function, cast to `ℂ`, have the same norms. -/
theorem norm_iteratedDeriv_ofReal {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ)
    (k : ℕ) (y) :
    ‖iteratedDeriv k (fun y => (Ψ y : ℂ)) y‖ = |iteratedDeriv k Ψ y| := by
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← Real.norm_eq_abs,
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact Complex.ofRealLI.norm_iteratedFDeriv_comp_left hΨ.contDiffAt
    (by exact_mod_cast le_top)
