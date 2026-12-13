/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.PolynomialPredicates
public import CCDN.Hypersurface.IntegerHyperplaneSlices
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Coordinate transport between the graph-hyperplane construction and the finite integral-point count. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

lemma integer_top_irreducible_rename {σ τ : Type*} (e : σ ≃ τ)
    (f : MvPolynomial σ ℤ) (hir : HasAbsIrreducibleTopForm f) :
    HasAbsIrreducibleTopForm (rename e f) := by
  dsimp only [HasAbsIrreducibleTopForm, AbsolutelyIrreducible]
  rw [show (rename e f).totalDegree = f.totalDegree from totalDegree_renameEquiv e f,
    ← rename_homogeneousComponent, map_rename]
  exact (MulEquiv.irreducible_iff (f := renameEquiv _ e)).mpr hir

def graphIntegerNormal {n : ℕ} (D : ℤ) (a : Fin n → ℤ) : IntPoint (n + 1) :=
  Fin.cons D fun i => -a i

lemma graphIntegerNormal_height {n : ℕ} (D : ℤ) (a : Fin n → ℤ) {H : ℕ}
    (hD : |D| ≤ (H : ℤ)) (ha : ∀ i, |a i| ≤ (H : ℤ)) :
    ∀ i, |(graphIntegerNormal D a i : ℝ)| ≤ (H : ℝ) :=
  Fin.cases (by exact_mod_cast hD) fun j => by
    simpa only [graphIntegerNormal, Fin.cons_succ, Int.cast_neg, abs_neg] using
      (show |(a j : ℝ)| ≤ (H : ℝ) by exact_mod_cast ha j)

theorem integer_slice_map_of_option_equations {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℤ) (D : ℤ) (a : Fin n → ℤ) (g : ℤ → MvPolynomial (Fin n) ℤ)
    (hslice : ∀ k (x : Option (Fin n) → ℤ), D * x none - ∑ i, a i * x (some i) = k →
      eval x (rename (finSuccEquiv' 0) f) = 0 → eval (fun i => x (some i)) (g k) = 0)
    (B : ℝ) (k : ℤ) (x : IntPoint (n + 1))
    (hx : x ∈ integerSlicePoints (zeroLocus (map (Int.castRingHom ℚ) f)) B (graphIntegerNormal D a) k) :
    rationalPoint (deleteIntegerCoordinate 0 x) ∈ zeroLocus (map (Int.castRingHom ℚ) (g k)) := by
  classical
  let e : Fin (n + 1) ≃ Option (Fin n) := finSuccEquiv' 0
  let z : Option (Fin n) → ℤ := x ∘ e.symm
  have hznone : z none = x 0 := by simp [z, e]
  have hzsome (i : Fin n) : z (some i) = deleteIntegerCoordinate 0 x i := by simp [z, e, deleteIntegerCoordinate]
  have hzlevel : D * z none - ∑ i, a i * z (some i) = k := by
    have hlevel : ∑ i, graphIntegerNormal D a i * x i = k := (Finset.mem_filter.mp hx).2
    rw [Fin.sum_univ_succ] at hlevel
    simp only [graphIntegerNormal, Fin.cons_zero, Fin.cons_succ, neg_mul, Finset.sum_neg_distrib] at hlevel
    simpa [hznone, hzsome, deleteIntegerCoordinate, sub_eq_add_neg] using hlevel
  have hfxZ : eval x f = 0 := Int.cast_injective <|
    (map_eval (Int.castRingHom ℚ) x f).trans (mem_integralPoints.mp (Finset.mem_filter.mp hx).1).2
  have hgZ := hslice k z hzlevel (by rw [eval_rename]; simpa only [z, e, Function.comp_def, Equiv.symm_apply_apply] using hfxZ)
  change eval (fun i => (deleteIntegerCoordinate 0 x i : ℚ)) (map (Int.castRingHom ℚ) (g k)) = 0
  have he : eval (fun i => (deleteIntegerCoordinate 0 x i : ℚ)) (map (Int.castRingHom ℚ) (g k)) =
      ((eval (fun i => z (some i)) (g k) : ℤ) : ℚ) := by
    simpa only [Function.comp_def, Int.coe_castRingHom, hzsome] using
      (map_eval (Int.castRingHom ℚ) (fun i => z (some i)) (g k)).symm
  rw [he, hgZ, Int.cast_zero]

end
end CCDN
