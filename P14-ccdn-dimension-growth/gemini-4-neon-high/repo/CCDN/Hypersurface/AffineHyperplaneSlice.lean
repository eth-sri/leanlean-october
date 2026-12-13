/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.AffineTranslation
public import CCDN.Hypersurface.GraphHyperplaneRestriction
import CCDN.AuxiliaryPolynomial.AffineLeadingTranslation

/-! Parallel affine slices preserve the good leading hyperplane section. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def optionCoordinateShift {K : Type*} [CommRing K] {n : ℕ} (c : K) :
    MvPolynomial (Option (Fin n)) K →ₐ[K] MvPolynomial (Option (Fin n)) K :=
  aeval fun i => Option.elim i (X none + C c) (fun j => X (some j))

private lemma optionCoordinateShift_rename {K : Type*} [CommRing K] {n : ℕ}
    (c : K) (f : MvPolynomial (Option (Fin n)) K) :
    rename (finSuccEquiv n).symm (optionCoordinateShift c f) =
      affineTranslation K (Fin.cons c (fun _ => 0)) (rename (finSuccEquiv n).symm f) := by
  have he : (rename (finSuccEquiv n).symm).toRingHom.comp (optionCoordinateShift c).toRingHom =
      (affineTranslation K (Fin.cons c (fun _ : Fin n => 0))).toRingHom.comp (rename (finSuccEquiv n).symm).toRingHom :=
    MvPolynomial.ringHom_ext (fun _ => by simp [optionCoordinateShift, affineTranslation])
      fun i => by cases i <;> simp [optionCoordinateShift, affineTranslation]
  exact RingHom.congr_fun he f

def affineGraphHyperplaneSlice {K : Type*} [CommRing K] {n : ℕ}
    (a : Fin n → K) (c : K) (f : MvPolynomial (Option (Fin n)) K) : MvPolynomial (Fin n) K :=
  graphHyperplaneRestriction a (optionCoordinateShift c f)

lemma affineGraphHyperplaneSlice_eval {K : Type*} [CommRing K] {n : ℕ}
    (a : Fin n → K) (c : K) (f : MvPolynomial (Option (Fin n)) K) (x : Fin n → K) :
    eval x (affineGraphHyperplaneSlice a c f) = eval (fun i => Option.elim i ((∑ j, a j * x j) + c) x) f := by
  rw [affineGraphHyperplaneSlice, graphHyperplaneRestriction_eval]
  have he : (eval (fun i => Option.elim i (∑ j, a j * x j) x)).comp (optionCoordinateShift c).toRingHom =
      eval (fun i => Option.elim i ((∑ j, a j * x j) + c) x) :=
    MvPolynomial.ringHom_ext (fun _ => by simp [optionCoordinateShift])
      fun i => by cases i <;> simp [optionCoordinateShift]
  exact RingHom.congr_fun he f

lemma affineGraphHyperplaneSlice_top {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ}
    (a : Fin n → K) (c : K) (f : MvPolynomial (Option (Fin n)) K) :
    homogeneousComponent f.totalDegree (affineGraphHyperplaneSlice a c f) =
      graphHyperplaneRestriction a (homogeneousComponent f.totalDegree f) := by
  rw [affineGraphHyperplaneSlice, ← graphHyperplaneRestriction_homogeneousComponent]
  congr 1
  refine rename_injective (finSuccEquiv n).symm (finSuccEquiv n).symm.injective ?_
  rw [rename_homogeneousComponent, optionCoordinateShift_rename, rename_homogeneousComponent]
  simpa only [affineTranslation_totalDegree, ← renameEquiv_apply, totalDegree_renameEquiv] using
    affineTranslation_leading_homogeneousComponent (Fin.cons c (fun _ : Fin n => 0)) (rename (finSuccEquiv n).symm f)

theorem affineGraphHyperplaneSlice_degree {K : Type*} [Field K] {n : ℕ}
    (a : Fin n → K) (c : K) (f : MvPolynomial (Option (Fin n)) K)
    (htop : graphHyperplaneRestriction a (homogeneousComponent f.totalDegree f) ≠ 0) :
    (affineGraphHyperplaneSlice a c f).totalDegree = f.totalDegree := by
  have hdeg : (optionCoordinateShift c f).totalDegree = f.totalDegree := by
    simpa only [← renameEquiv_apply, totalDegree_renameEquiv, affineTranslation_totalDegree] using
      congrArg totalDegree (optionCoordinateShift_rename c f)
  refine le_antisymm ((graphHyperplaneRestriction_totalDegree_le _ _).trans_eq hdeg) (by_contra fun h => ?_)
  have hz := homogeneousComponent_eq_zero f.totalDegree (affineGraphHyperplaneSlice a c f) (by omega)
  rw [affineGraphHyperplaneSlice_top] at hz; exact htop hz

end
end CCDN
