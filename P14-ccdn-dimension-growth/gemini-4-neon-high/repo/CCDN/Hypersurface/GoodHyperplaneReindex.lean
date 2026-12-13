/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hypersurface.GraphHyperplaneRestriction
import CCDN.ForMathlib.MvPolynomial
import CCDN.Noether.UniversalPlaneSpecialization
import CCDN.Plane.IntegerPlaneHeight
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Transport of the constructed good hyperplane to coordinates suited to the universal Noether family. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

lemma graphHyperplaneRestriction_rename {K σ τ : Type*} [CommRing K] [Fintype σ] [Fintype τ]
    (e : σ ≃ τ) (a : τ → K) (f : MvPolynomial (Option σ) K) :
    rename e (graphHyperplaneRestriction (a ∘ e) f) =
      graphHyperplaneRestriction a (rename (Equiv.optionCongr e) f) := by
  have he : (rename e).toRingHom.comp (graphHyperplaneRestriction (a ∘ e)).toRingHom =
      (graphHyperplaneRestriction a).toRingHom.comp (rename (Equiv.optionCongr e)).toRingHom :=
    MvPolynomial.ringHom_ext (fun _ => by simp [graphHyperplaneRestriction]) fun i => by
      cases i with
      | none =>
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          graphHyperplaneRestriction, aeval_X, Option.elim_none, map_sum, map_mul,
          rename_C, rename_X, Function.comp_apply, Equiv.optionCongr_apply]
        exact e.sum_comp fun j => C (a j) * X j
      | some _ => simp [graphHyperplaneRestriction]
  exact RingHom.congr_fun he f

theorem exists_geometrically_good_graph_reindexed {n : ℕ}
    (f : MvPolynomial (Option (Option (Fin (2 + n)))) ℤ)
    (hir : AbsolutelyIrreducible f) (hd : 0 < f.totalDegree) :
    ∃ a : Option (Fin (2 + n)) → ℚ,
      AbsolutelyIrreducibleRat (graphHyperplaneRestriction a (map (Int.castRingHom ℚ) f)) := by
  classical
  let e : Option (Fin (2 + n)) ≃ Fin (3 + n) :=
    (_root_.finSuccEquiv (2 + n)).symm.trans (finCongr (by omega))
  let F := rename (Equiv.optionCongr e) f
  have hFir : AbsolutelyIrreducible F := by
    dsimp only [AbsolutelyIrreducible]; rw [map_rename]
    exact (MulEquiv.irreducible_iff (f := (renameEquiv (AlgebraicClosure ℚ) (Equiv.optionCongr e)).toMulEquiv)).mpr hir
  let Mpoly : MvPolynomial (PlaneParameters (Option (Fin (3 + n)))) ℤ :=
    Matrix.det (Matrix.of fun i j : Fin 3 => X (some (i.castAdd n), j))
  have hMeval (v : PlaneParameters (Option (Fin (3 + n))) → ℤ) :
      eval v Mpoly = Matrix.det (Matrix.of fun i j : Fin 3 => v (some (i.castAdd n), j)) := by
    simp [Mpoly, Matrix.det_fin_three]
  have hM0 : Mpoly ≠ 0 := fun hz => by
    let v : PlaneParameters (Option (Fin (3 + n))) → ℤ :=
      fun p => Option.elim p.1 0 fun i => if i.val = p.2.val then 1 else 0
    have hv : eval v Mpoly = 1 := by rw [hMeval]; norm_num [v, Matrix.det_fin_three]
    rw [hz, map_zero] at hv; norm_num at hv
  obtain ⟨v, _, hminor, _, hplanedegree, hplaneir⟩ :=
    exists_integer_geometrically_good_plane_avoiding F hFir
      ((totalDegree_renameEquiv (Equiv.optionCongr e) f).symm ▸ hd) Mpoly hM0
  rw [hMeval] at hminor
  let M : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => v (some (i.castAdd n), j)
  let a : Fin (3 + n) → ℤ := Fin.addCases (M.transpose.cramer fun j => v (none, j)) (fun _ : Fin n => 0)
  have hrel (j : Fin 3) : M.det * v (none, j) = ∑ i, a i * v (some i, j) := by
    have hh := Matrix.mulVec_cramer M.transpose fun j => v (none, j)
    rw [Matrix.mulVec_transpose, Matrix.det_transpose] at hh
    rw [Fin.sum_univ_add]
    simpa only [a, Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, add_zero,
      M, Matrix.of_apply, Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] using (congrFun hh j).symm
  let α : Fin (3 + n) → ℚ := fun i => (a i : ℚ) / M.det
  let φ : ℚ →+* AlgebraicClosure ℚ := algebraMap ℚ (AlgebraicClosure ℚ)
  have hDK : (M.det : AlgebraicClosure ℚ) ≠ 0 := by exact_mod_cast hminor
  have hcontain (j : Fin 3) : (Int.castRingHom (AlgebraicClosure ℚ) ∘ v) (none, j) =
      ∑ i, (φ ∘ α) i * (Int.castRingHom (AlgebraicClosure ℚ) ∘ v) (some i, j) := by
    have hh : (M.det : AlgebraicClosure ℚ) * (v (none, j) : AlgebraicClosure ℚ) =
        ∑ i, (a i : AlgebraicClosure ℚ) * (v (some i, j) : AlgebraicClosure ℚ) := by exact_mod_cast hrel j
    simp only [Function.comp_apply, Int.coe_castRingHom, α, map_div₀, map_intCast]
    have hdiv : (v (none, j) : AlgebraicClosure ℚ) =
        (∑ i, (a i : AlgebraicClosure ℚ) * (v (some i, j) : AlgebraicClosure ℚ)) / M.det :=
      (eq_div_iff hDK).mpr (by rw [mul_comm]; exact hh)
    rw [hdiv, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hsection := universalPlaneSection_map (Int.castRingHom (AlgebraicClosure ℚ)) F v
  have hgood := graphHyperplaneRestriction_irreducible_of_plane
    (map (Int.castRingHom (AlgebraicClosure ℚ)) F) (φ ∘ α) (Int.castRingHom (AlgebraicClosure ℚ) ∘ v)
    hcontain (by simpa only [hsection] using hplaneir)
    (by rw [hsection, totalDegree_map_of_injective (RingHom.injective_int _)]; exact hplanedegree)
  refine ⟨α ∘ e, ?_⟩
  have he := congrArg (map φ) (graphHyperplaneRestriction_rename e α (map (Int.castRingHom ℚ) f))
  rw [map_rename] at he
  refine (MulEquiv.irreducible_iff (f := (renameEquiv (AlgebraicClosure ℚ) e).toMulEquiv)).mp ?_
  change Irreducible (rename e (map φ (graphHyperplaneRestriction (α ∘ e) (map (Int.castRingHom ℚ) f))))
  rw [he, graphHyperplaneRestriction_map, ← map_rename, map_map]
  have hφ : φ.comp (Int.castRingHom ℚ) = Int.castRingHom (AlgebraicClosure ℚ) := by ext; simp
  simpa only [F, hφ] using hgood.2

end
end CCDN
