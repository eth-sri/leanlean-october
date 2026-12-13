/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hypersurface.GraphHyperplaneRestriction
public import CCDN.Algebra.PolynomialPredicates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.CharZero.Infinite
import CCDN.Algebra.IntegerPolynomialAvoidance
import CCDN.Determinant.PlaneMultiplicity
import CCDN.Noether.UniversalPlaneWitness
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Bounded graph hyperplanes

Test for a good *plane* inside a graph hyperplane. On the open set where its
first three remaining rows are independent, every plane lies in such a graph.
Keep these remaining rows fixed and substitute the graph in the plane witness:
this substitution is linear in the slopes, so the same cubic degree suffices.
-/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

private theorem graph_avoidance {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (W : MvPolynomial (PlaneParameters (Option (Fin (3+n)))) K) (hW : W ≠ 0) :
    ∃ (a : Fin (3+n) → ℤ) (v : PlaneParameters (Option (Fin (3+n))) → K),
      (∀ i, 0 ≤ a i ∧ a i ≤ W.totalDegree) ∧
      (∀ j, v (none, j) = ∑ i, (a i : K) * v (some i, j)) ∧ eval v W ≠ 0 := by
  classical
  let P : MvPolynomial (PlaneParameters (Option (Fin (3+n)))) K :=
    Matrix.det (Matrix.of fun i j : Fin 3 => X (some (i.castAdd n), j))
  have hp (v) : eval v P = Matrix.det (Matrix.of fun i j : Fin 3 =>
      v (some (i.castAdd n), j)) := by simp [P, Matrix.det_fin_three]
  have hP : P ≠ 0 := by
    let v : PlaneParameters (Option (Fin (3+n))) → K :=
      fun p => Option.elim p.1 0 (fun i => if i.val = p.2.val then 1 else 0)
    have h : eval v P = 1 := by rw [hp]; norm_num [v, Matrix.det_fin_three]
    intro hz
    simp [hz] at h
  obtain ⟨w, hw⟩ : ∃ w, eval w (W * P) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero hW hP (MvPolynomial.funext fun w => by rw [h w, map_zero])
  rw [eval_mul, hp, ne_eq, mul_eq_zero, not_or] at hw
  let M : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j => w (some (i.castAdd n), j)
  have hM0 : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hw.2)
  obtain ⟨b, hM⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hM0 (fun j => w (none,j))
  let c : Fin (3+n) → K := Fin.addCases b (fun _ => 0)
  let L : PlaneParameters (Option (Fin (3+n))) → MvPolynomial (Fin (3+n)) K :=
    fun p => Option.elim p.1 (∑ i, X i * C (w (some i, p.2))) (fun i => C (w (some i, p.2)))
  let y (x : Fin (3+n) → K) := fun p => eval x (L p)
  have hy (x) (j) : y x (none, j) = ∑ i, x i * w (some i, j) := by
    simp [y, L, Option.elim]
  have he : y c = w := by
    funext ⟨i,j⟩
    cases i with
    | some i => simp [y, L, Option.elim]
    | none =>
      rw [hy, Fin.sum_univ_add]
      simpa [c, Matrix.vecMul, dotProduct, M] using congrFun hM j
  let G := aeval L W
  have hG (x) : eval x G = eval (y x) W := by
    change eval x (eval₂ C L W) = _
    rw [← eval_assoc]
    rfl
  have hG0 : G ≠ 0 := by
    intro hz
    apply hw.1
    rw [← he, ← hG, hz, map_zero]
  have hdeg : G.totalDegree ≤ W.totalDegree := by
    apply linear_eval₂_totalDegree_le (RingHom.id K) L _ W
    rintro ⟨i,j⟩
    cases i with
    | some i => simp [L, Option.elim]
    | none =>
      apply totalDegree_finsetSum_le
      intro i _
      apply (totalDegree_mul _ _).trans
      simp
  obtain ⟨a, ha, hval⟩ := exists_integer_grid_eval_ne_zero_of_totalDegree G hG0 _ hdeg
  rw [hG] at hval
  exact ⟨a, _, ha, fun j => by simp [y, L, Option.elim], hval⟩

/-- An integral graph of slope at most `2d³` preserving geometric irreducibility. -/
theorem exists_geometrically_good_hyperplane {n : ℕ}
    (f : MvPolynomial (Option (Fin (3+n))) ℤ) (hir : AbsolutelyIrreducible f)
    (hd : 0 < f.totalDegree) :
    ∃ a : Fin (3+n) → ℤ, (∀ i, |a i| ≤ (2 * f.totalDegree ^ 3 : ℕ)) ∧
      AbsolutelyIrreducible (graphHyperplaneRestriction a f) := by
  let K := AlgebraicClosure ℚ
  let φ := Int.castRingHom K
  obtain ⟨rows, cols, hw, hwD⟩ := exists_integer_universalPlane_badWitness f hir hd
  let W := universalPlaneBadWitness f rows cols
  have hm : map φ W ≠ 0 := (map_injective φ Int.cast_injective).ne hw |>.trans_eq (map_zero _)
  obtain ⟨a, v, ha, hv, he⟩ := graph_avoidance _ hm
  refine ⟨a, fun i => ?_, ?_⟩
  · rw [abs_of_nonneg (ha i).1]
    exact (ha i).2.trans (by exact_mod_cast (totalDegree_map_le φ W).trans hwD)
  have hs := universalPlaneBadWitness_good_specialization f hd (.of_charZero _) rows cols
    ((eval v).comp (map φ)) he
  rw [bivariateMap_comp_apply, ← universalPlanePolynomial_map] at hs
  unfold AbsolutelyIrreducible
  rw [graphHyperplaneRestriction_map]
  exact (graphHyperplaneRestriction_irreducible_of_plane (map φ f) (φ ∘ a) v hv
    hs.2.2 (hs.2.1.trans (totalDegree_map_of_injective Int.cast_injective f).symm)).2

end
end CCDN
