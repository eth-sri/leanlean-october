/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.ProjectiveSection
public import CCDN.Hilbert.FilteredHilbertPolynomial
import CCDN.Algebra.GridPointInterpolation
import CCDN.Algebra.ProjectiveFiniteFibers

/-! Constant filtered Hilbert polynomial implies empty projective zero locus. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem projectiveIdealZeroLocus_eq_empty_of_hilbert_dimension_zero
    {n : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) ℚ))
    (hdim : (filteredHilbertPolynomial I).natDegree = 0) :
    projectiveIdealZeroLocus I = ∅ := by
  classical
  obtain ⟨N₀, hN₀⟩ := filteredHilbertPolynomial_spec I
  have hP := Polynomial.eq_C_of_natDegree_eq_zero hdim
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
    projective_linear_image_ne_zero_of_finite_zero_fiber I (0 : (Fin (n + 1) → ℚ) →ₗ[ℚ] (Fin 0 → ℚ))
      (Module.finrank ℚ (filteredCoordinateSpace I N₀)) (fun s hs _ => ?_) x hx rfl
  let S : Finset ℚ := s.biUnion fun y => Finset.univ.image y
  let N := max N₀ (Fintype.card (Fin (n + 1)) * (S.card - 1))
  have hdimN : Module.finrank ℚ (filteredCoordinateSpace I N) = Module.finrank ℚ (filteredCoordinateSpace I N₀) := by
    have h₁ := hN₀ N (le_max_left _ _); have h₂ := hN₀ N₀ le_rfl
    rw [hP, Polynomial.eval_C] at h₁ h₂; exact_mod_cast h₁.symm.trans h₂
  have hh := grid_points_filtered_lower I S (fun y : s => y.1) Subtype.val_injective
    (fun y j => Finset.mem_biUnion.mpr ⟨y.1, y.2, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩)
    (fun y f hf => hs y.1 y.2 f hf) (le_max_right _ _ : _ ≤ N)
  exact (by simpa only [Fintype.card_coe] using hh : s.card ≤ _).trans_eq hdimN

end
end CCDN
