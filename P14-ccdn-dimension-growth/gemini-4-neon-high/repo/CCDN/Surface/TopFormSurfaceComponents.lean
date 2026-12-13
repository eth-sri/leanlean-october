/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.FilteredPrimeDecomposition
public import CCDN.Surface.CurveComponents
public import CCDN.Surface.TopFormAuxiliary
import CCDN.AuxiliaryPolynomial.PlaneAuxiliaryCount
import CCDN.ForMathlib.MvPolynomial
import CCDN.Surface.CompleteIntersectionDegreeBudget
import CCDN.Surface.TopFormBadPrimes

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem top_form_surface_curve_components
    (f : MvPolynomial (Fin 3) ℤ) (hir : HasAbsIrreducibleTopForm f) {B : ℝ} (hB : 1 ≤ B) :
    ∃ g : MvPolynomial (Fin 3) ℤ, g ≠ 0 ∧
      ¬ map (Int.castRingHom ℚ) f ∣ map (Int.castRingHom ℚ) g ∧
      (g.totalDegree : ℝ) ≤ topFormAuxiliaryConstant 1 *
        (f.totalDegree : ℝ) ^ (7 / 2 : ℝ) * B ^ (1 / (f.totalDegree : ℝ) ^ (1 / 2 : ℝ)) ∧
      (∀ x : IntPoint 3, InBox x B → eval x f = 0 → eval x g = 0) ∧
      ∃ S : Finset (Ideal (CoordinatePolynomial 3)),
        ∃ d : Ideal (CoordinatePolynomial 3) → ℕ,
          (∀ P ∈ S, IsSectionCurve (map (Int.castRingHom ℚ) f) (map (Int.castRingHom ℚ) g) P (d P)) ∧
          zeroLocus (map (Int.castRingHom ℚ) f) ∩ zeroLocus (map (Int.castRingHom ℚ) g) =
            ⋃ P ∈ S, idealZeroLocus P ∧
          ((∑ P ∈ S, d P : ℕ) : ℝ) ≤ topFormAuxiliaryConstant 1 *
            (f.totalDegree : ℝ) ^ (9 / 2 : ℝ) * B ^ (1 / (f.totalDegree : ℝ) ^ (1 / 2 : ℝ)) ∧
          (∀ P ∈ S, (polynomialSectionIdeal (map (Int.castRingHom ℚ) f)
            (map (Int.castRingHom ℚ) g)).IsMinimalPrime P) ∧
          ∀ x : IntPoint 3, InBox x B → eval x f = 0 →
            ∃ P ∈ S, rationalPoint x ∈ idealZeroLocus P := by
  classical
  have habs := absolute_irreducible_of_top_homogeneousComponent_irreducible f hir
  have hfQ := rational_irreducible_of_charZero_map f habs
  have hdR : (0 : ℝ) < f.totalDegree := by exact_mod_cast absolute_integer_polynomial_totalDegree_pos f habs
  obtain ⟨g, hg0, hgnd, hgdeg, hgz⟩ := top_form_auxiliary_rational (n := 1) f hir hB
  have hgdegree : (g.totalDegree : ℝ) ≤ topFormAuxiliaryConstant 1 *
      (f.totalDegree : ℝ) ^ (7 / 2 : ℝ) * B ^ (1 / (f.totalDegree : ℝ) ^ (1 / 2 : ℝ)) := by
    norm_num at hgdeg ⊢; exact hgdeg
  obtain ⟨S, d, hcomp, hcover, hbudget, hmin⟩ :=
    exists_completeIntersection_curve_components (map (Int.castRingHom ℚ) f) (map (Int.castRingHom ℚ) g) hfQ hgnd
  rw [rational_map_totalDegree, rational_map_totalDegree] at hbudget
  refine ⟨g, hg0, hgnd, hgdegree, hgz, S, d, hcomp, hcover, ?_, hmin, fun x hx hxf => ?_⟩
  · calc ((∑ P ∈ S, d P : ℕ) : ℝ) ≤ (f.totalDegree : ℝ) * g.totalDegree := by exact_mod_cast hbudget
      _ ≤ (f.totalDegree : ℝ) * (topFormAuxiliaryConstant 1 * (f.totalDegree : ℝ) ^ (7 / 2 : ℝ) *
            B ^ (1 / (f.totalDegree : ℝ) ^ (1 / 2 : ℝ))) := by gcongr
      _ = topFormAuxiliaryConstant 1 * ((f.totalDegree : ℝ) ^ (1 : ℝ) * (f.totalDegree : ℝ) ^ (7 / 2 : ℝ)) *
            B ^ (1 / (f.totalDegree : ℝ) ^ (1 / 2 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hdR]; norm_num
  · have hmz (p : MvPolynomial (Fin 3) ℤ) (hp : eval x p = 0) :
        eval (rationalPoint x) (map (Int.castRingHom ℚ) p) = 0 := by
      have := congrArg (Int.castRingHom ℚ) hp; rwa [map_eval, map_zero] at this
    have hsec : rationalPoint x ∈ ⋃ P ∈ S, idealZeroLocus P := hcover ▸ ⟨hmz f hxf, hmz g (hgz x hx hxf)⟩
    obtain ⟨P, hxP⟩ := Set.mem_iUnion.mp hsec
    obtain ⟨hPS, hxP⟩ := Set.mem_iUnion.mp hxP
    exact ⟨P, hPS, hxP⟩

end
end CCDN
