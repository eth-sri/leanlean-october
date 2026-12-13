/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.FilteredIntersection
public import Mathlib.RingTheory.Algebraic.Defs
import CCDN.Hilbert.FunctionFieldRank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Localization.Integer

/-! A fraction field of an affine curve is finite over the field of a transcendental linear parameter. -/

@[expose] public section
namespace CCDN
noncomputable section

lemma field_common_multiple_independent {R F ι : Type*} [Field R] [Field F]
    [Algebra R F] [Fintype ι] [DecidableEq ι]
    (v : ι → F) (hv : LinearIndependent R v) (b : F) (hb : b ≠ 0) :
    LinearIndependent R (fun i => b * v i) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  exact Fintype.linearIndependent_iff.mp hv c
    (mul_left_cancel₀ hb (by rw [mul_zero, Finset.mul_sum]; simpa only [mul_smul_comm] using hc)) i

theorem curve_functionField_finite_rank_le
    {K R F σ : Type*} [Field K] [Field R] [Field F]
    [Algebra K R] [Algebra R F] [Algebra K F] [IsScalarTower K R F] [Fintype σ]
    (I : Ideal (MvPolynomial σ K)) [I.IsPrime]
    [Algebra (MvPolynomial σ K ⧸ I) F] [IsScalarTower K (MvPolynomial σ K ⧸ I) F]
    [IsFractionRing (MvPolynomial σ K ⧸ I) F]
    (d : ℕ) (hdegree : HasFilteredCurveDegree I d) (l : MvPolynomial σ K) (hl : l.totalDegree ≤ 1)
    (u : R) (hu : Transcendental K u)
    (he : algebraMap (MvPolynomial σ K ⧸ I) F ((Ideal.Quotient.mk I) l) = algebraMap R F u) :
    Module.Finite R F ∧ Module.finrank R F ≤ d := by
  classical
  let A := MvPolynomial σ K ⧸ I
  let φ := IsScalarTower.toAlgHom K A F
  have hbound : ∀ (m : ℕ) (v : Fin m → F), LinearIndependent R v → m ≤ d := fun m v hv => by
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) v
    choose a ha using hb
    choose h hh using fun i => Ideal.Quotient.mk_surjective (a i)
    have hlin : LinearIndependent R (fun i => φ ((Ideal.Quotient.mk I) (h i))) := by
      convert field_common_multiple_independent v hv (algebraMap A F b.1)
        (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2) using 1
      funext i; rw [hh]; exact (ha i).trans (Algebra.smul_def _ _)
    simpa only [Fintype.card_fin] using polynomial_parameter_rank_le I d hdegree φ l hl u hu he h hlin
  have hrank : Module.rank R F ≤ (d : Cardinal) := by
    by_contra! hbad
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank
      (show ((d + 1 : ℕ) : Cardinal) ≤ Module.rank R F by
        simpa only [Nat.cast_add, Nat.cast_one] using Cardinal.add_one_le_of_lt hbad)
    have := hbound _ v hv; omega
  let : Module.Finite R F := Module.rank_lt_aleph0_iff.mp (hrank.trans_lt Cardinal.natCast_lt_aleph0)
  exact ⟨inferInstance, hbound _ (Module.finBasis R F) (Module.finBasis R F).linearIndependent⟩

end
end CCDN
