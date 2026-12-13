/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.FilteredHilbertPolynomial
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import CCDN.ForMathlib.MvPolynomial
import CCDN.Hilbert.CurveFunctionField
import CCDN.Hilbert.FunctionFieldRank
import CCDN.Hilbert.LinearProjectionFiltration
import CCDN.Hilbert.ScaledHilbertBlockComparison
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.SimpleModule.Basic

/-! Function-field rank bounds for polynomial parameters of bounded degree. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

variable {K R F σ : Type*} [Field K] [Field R] [Field F]
  [Algebra K R] [Algebra R F] [Algebra K F] [IsScalarTower K R F] [Fintype σ] [LinearOrder σ]
  (I : Ideal (MvPolynomial σ K)) [I.IsPrime]
  [Algebra (MvPolynomial σ K ⧸ I) F] [IsScalarTower K (MvPolynomial σ K ⧸ I) F]
  [IsFractionRing (MvPolynomial σ K ⧸ I) F]

theorem bounded_degree_hilbert_functionField_finite_rank_le
    {τ : Type*} [Fintype τ]
    (d q : ℕ) (hq : 0 < q) (hdimdeg : HasAffineDimensionDegree I (Fintype.card τ) d)
    (l : τ → MvPolynomial σ K) (hl : ∀ i, (l i).totalDegree ≤ q)
    (u : τ → R) (hu : AlgebraicIndependent K u)
    (he : ∀ i, algebraMap (MvPolynomial σ K ⧸ I) F ((Ideal.Quotient.mk I) (l i)) =
      algebraMap R F (u i)) :
    Module.Finite R F ∧ Module.finrank R F ≤ d * q ^ Fintype.card τ := by
  classical
  let A := MvPolynomial σ K ⧸ I
  let φ := IsScalarTower.toAlgHom K A F
  have hbound : ∀ (m : ℕ) (v : Fin m → F), LinearIndependent R v → m ≤ d * q ^ Fintype.card τ := by
    intro m v hv
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) v
    choose a ha using hb
    choose h hh using fun i => Ideal.Quotient.mk_surjective (a i)
    have hlin : LinearIndependent R (fun i => φ ((Ideal.Quotient.mk I) (h i))) := by
      convert field_common_multiple_independent v hv (algebraMap A F b.1)
        (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2) using 1
      funext i; rw [hh]; exact (ha i).trans (Algebra.smul_def _ _)
    let D := Finset.univ.sup fun i => (h i).totalDegree
    refine hilbert_scaled_block_count_le_multiplicity I (Ideal.IsPrime.ne_top ‹I.IsPrime›)
      (Fintype.card τ) d m D q hq hdimdeg fun N => ?_
    let V := restrictTotalDegree τ K N
    let bV := Module.finBasis K V
    let p : Fin (Module.finrank K V) → MvPolynomial τ K := fun j => (bV j).1
    have huN : LinearIndependent K (fun j => aeval u (p j)) :=
      bV.linearIndependent.map' ((aeval u).toLinearMap.comp V.subtype)
        (LinearMap.ker_eq_bot.mpr ((show Function.Injective (aeval u) from hu).comp Subtype.val_injective))
    have hmap : (φ.comp (Ideal.Quotient.mkₐ K I)).comp (aeval l) =
        (IsScalarTower.toAlgHom K R F).comp (aeval u) := by
      ext i; simp only [AlgHom.comp_apply, aeval_X]; exact he i
    let w : Fin m × Fin (Module.finrank K V) → filteredCoordinateSpace I (D + q * N) := fun t =>
      ⟨(Ideal.Quotient.mk I) (h t.1 * aeval l (p t.2)), Submodule.mem_map.mpr ⟨_, by
        rw [mem_restrictTotalDegree]
        exact (totalDegree_mul _ _).trans (Nat.add_le_add
          (Finset.le_sup (f := fun i => (h i).totalDegree) (Finset.mem_univ _))
          ((aeval_totalDegree_le l hl _).trans
            (Nat.mul_le_mul_left q ((mem_restrictTotalDegree _ _ _).mp (bV t.2).2)))), rfl⟩⟩
    have hli : LinearIndependent K (fun t => φ (w t).1) := by
      convert tower_smul_independent _ hlin (fun j => aeval u (p j)) huN using 1
      funext t
      have heq : φ ((Ideal.Quotient.mk I) (aeval l (p t.2))) = algebraMap R F (aeval u (p t.2)) :=
        DFunLike.congr_fun hmap (p t.2)
      simp only [w, map_mul, heq, Algebra.smul_def]; rw [mul_comm]
    have hw : LinearIndependent K w :=
      LinearIndependent.of_comp (φ.toLinearMap.comp (filteredCoordinateSpace I (D + q * N)).subtype) hli
    have hwcard := hw.fintype_card_le_finrank
    simp only [Fintype.card_prod, Fintype.card_fin] at hwcard
    change m * Module.finrank K (restrictTotalDegree τ K N) ≤ _ at hwcard
    rwa [finrank_restrictTotalDegree, ← Nat.choose_symm_add] at hwcard
  have hrank : Module.rank R F ≤ ((d * q ^ Fintype.card τ : ℕ) : Cardinal) := by
    by_contra! hbad
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank
      (show ((d * q ^ Fintype.card τ + 1 : ℕ) : Cardinal) ≤ Module.rank R F by
        simpa only [Nat.cast_add, Nat.cast_one] using Cardinal.add_one_le_of_lt hbad)
    have := hbound _ v hv; omega
  let : Module.Finite R F := Module.rank_lt_aleph0_iff.mp (hrank.trans_lt Cardinal.natCast_lt_aleph0)
  exact ⟨inferInstance, hbound _ (Module.finBasis R F) (Module.finBasis R F).linearIndependent⟩

theorem hilbert_functionField_finite_rank_le
    {τ : Type*} [Fintype τ]
    (d : ℕ) (hdimdeg : HasAffineDimensionDegree I (Fintype.card τ) d)
    (l : τ → MvPolynomial σ K) (hl : ∀ i, (l i).totalDegree ≤ 1)
    (u : τ → R) (hu : AlgebraicIndependent K u)
    (he : ∀ i, algebraMap (MvPolynomial σ K ⧸ I) F ((Ideal.Quotient.mk I) (l i)) =
      algebraMap R F (u i)) :
    Module.Finite R F ∧ Module.finrank R F ≤ d := by
  simpa only [one_pow, mul_one] using
    bounded_degree_hilbert_functionField_finite_rank_le I d 1 one_pos hdimdeg l hl u hu he

end
end CCDN
