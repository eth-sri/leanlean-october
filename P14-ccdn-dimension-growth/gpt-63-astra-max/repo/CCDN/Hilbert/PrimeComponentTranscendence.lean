/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.PointSeparation
public import CCDN.ForMathlib.KrullHeight
public import CCDN.Hilbert.FilteredIntersection
import CCDN.Hilbert.FunctionFieldRank
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! A prime of height two in three variables has a transcendental coordinate,
so a linear Hilbert formula for its quotient has positive slope. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

private lemma height_lower {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsMaximal] : n ≤ I.height := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := (finSuccEquiv K n).toRingEquiv
    let P := I.map e
    have : P.IsMaximal := Ideal.map_isMaximal_of_equiv e
    let J := P.under (MvPolynomial (Fin n) K)
    have  := Polynomial.isMaximal_comap_C_of_isJacobsonRing P
    have : P.LiesOver J := ⟨rfl⟩
    rw [← e.height_map I, Polynomial.height_eq_height_add_one J P, Nat.cast_succ]
    exact add_le_add_left (ih J) 1

theorem height_two_transcendental_coordinate {K : Type*} [Field K]
    (p : Ideal (MvPolynomial (Fin 3) K)) [p.IsPrime] (hp : p.height = 2) :
    ∃ j : Fin 3, Transcendental K ((Ideal.Quotient.mk p) (X j)) := by
  by_contra! h
  simp only [Transcendental, not_not] at h
  have : Algebra.IsIntegral K (MvPolynomial (Fin 3) K ⧸ p) := by
    constructor
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction f using MvPolynomial.induction_on with
    | C a => exact isIntegral_algebraMap
    | add f g hf hg => rw [map_add]; exact hf.add hg
    | mul_X f j hf => rw [map_mul]; exact hf.mul (h j).isIntegral
  have  := (Ideal.Quotient.maximal_ideal_iff_isField_quotient p).mpr
    (isField_of_isIntegral_of_isField' (Field.toIsField K))
  have := height_lower p
  norm_num [hp] at this

theorem height_two_eventual_slope_pos {K : Type*} [Field K]
    (p : Ideal (MvPolynomial (Fin 3) K)) [p.IsPrime] (hp : p.height = 2)
    {d : ℕ} (hlinear : HasFilteredCurveDegree p d) : 0 < d := by
  obtain ⟨N, c, hc⟩ := hlinear
  obtain ⟨j, hj⟩ := height_two_transcendental_coordinate p hp
  let M := N + c.natAbs
  let v : Fin (M + 1) → filteredCoordinateSpace p M := fun k =>
    ⟨((Ideal.Quotient.mk p) (X j)) ^ k.val, Submodule.mem_map.mpr
      ⟨X j ^ k.val, by rw [mem_restrictTotalDegree, totalDegree_X_pow]; omega, by simp⟩⟩
  have hv : LinearIndependent K v := LinearIndependent.of_comp
    (filteredCoordinateSpace p M).subtype (transcendental_powers_independent _ hj _)
  have := hv.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  by_contra! hd
  have h := hc M (by omega)
  simp [Nat.eq_zero_of_le_zero hd] at h
  omega

end
end CCDN
