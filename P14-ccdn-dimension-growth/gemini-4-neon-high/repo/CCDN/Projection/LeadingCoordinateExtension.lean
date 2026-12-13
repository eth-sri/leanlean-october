/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.PolynomialPredicates
public import CCDN.Hilbert.FilteredHilbertPolynomial
public import CCDN.Hilbert.LinearProjectionFiltration
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import CCDN.Hilbert.LinearCoordinates
import CCDN.Hilbert.PrincipalHilbertPolynomial
import CCDN.Projection.HilbertProjectionDegree
import CCDN.Projection.HomogeneousFiniteProjectionDegree
import CCDN.Projection.HomogeneousProjectionEquation

/-! Extending a linear projection by one leading coordinate preserves integrality and degree. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem projectionCoordinateMap_isIntegral_of_tail {K τ : Type*} [Field K] {m : ℕ}
    (I : Ideal (MvPolynomial τ K)) (l : Fin (m + 1) → MvPolynomial τ K)
    (h : (projectionCoordinateMap I (fun i : Fin m => l i.succ)).IsIntegral) :
    (projectionCoordinateMap I l).IsIntegral := by
  apply RingHom.IsIntegral.tower_top (rename Fin.succ).toRingHom (projectionCoordinateMap I l).toRingHom
  change ((projectionCoordinateMap I l).comp (rename Fin.succ)).IsIntegral
  rwa [show (projectionCoordinateMap I l).comp (rename Fin.succ) =
      projectionCoordinateMap I (fun i : Fin m => l i.succ) from by ext i; simp [projectionCoordinateMap]]

theorem exists_homogeneous_extended_projection_equation
    {K F τ : Type*} [Field K] [Field F] [Algebra K F] [Fintype τ] [LinearOrder τ] {m : ℕ}
    (I : Ideal (MvPolynomial τ K)) [I.IsPrime]
    [Algebra (MvPolynomial τ K ⧸ I) F] [IsScalarTower K (MvPolynomial τ K ⧸ I) F]
    [IsFractionRing (MvPolynomial τ K ⧸ I) F]
    (hI : IsHomogeneousIdeal I) (l : Fin (m + 2) → MvPolynomial τ K) (hl : ∀ i, (l i).IsHomogeneous 1)
    (hint : (projectionCoordinateMap I (fun i : Fin (m + 1) => l i.succ)).IsIntegral)
    (hinj : Function.Injective (projectionCoordinateMap I (fun i : Fin (m + 1) => l i.succ)))
    (hfield : IntermediateField.adjoin K
      (Set.range fun i => algebraMap (MvPolynomial τ K ⧸ I) F ((Ideal.Quotient.mk I) (l i))) = ⊤)
    (d : ℕ) (hdimdeg : HasProjectiveDimensionDegree I m d) :
    ∃ f : MvPolynomial (Fin (m + 2)) K,
      Irreducible f ∧ f.IsHomogeneous d ∧ f.totalDegree = d ∧ 0 < d ∧
      RingHom.ker (projectionCoordinateMap I l) = Ideal.span {f} := by
  have hAI : AlgebraicIndependent K (fun i : Fin (m + 1) => projectionCoordinateMap I l (X i.succ)) := by
    rw [show (fun i : Fin (m + 1) => projectionCoordinateMap I l (X i.succ)) =
        fun i => Ideal.Quotient.mk I (l i.succ) from funext fun i => by simp [projectionCoordinateMap]]
    exact injective_projectionCoordinateMap_iff.mp hinj
  obtain ⟨f, hf, hfpos, _, hker⟩ := exists_hypersurface_projection_equation_degree_le I l
    (fun i => (hl i).totalDegree_le) d hdimdeg (fun i => X i.succ) (fun _ => by simp) hAI
  have hlead := homogeneous_finite_birational_projection_leadingCoeff_eq (F := F) I hI l hl
    (projectionCoordinateMap_isIntegral_of_tail I l hint) hfield
  rw [hker, principal_filteredHilbertPolynomial_leadingCoeff f hf.ne_zero hfpos, hdimdeg.leadingCoeff_eq] at hlead
  have hfdeg : f.totalDegree = d := by
    exact_mod_cast (div_left_inj' (by positivity : ((m + 1).factorial : ℚ) ≠ 0)).mp hlead
  exact ⟨f, hf, hfdeg ▸ homogeneous_projection_equation I hI l hl f hf.ne_zero hker, hfdeg, hfdeg ▸ hfpos, hker⟩

end
end CCDN
