/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module
import CCDN.ForMathlib.LinearMap

public import CCDN.Algebra.ProjectiveSection
public import CCDN.Height.ProjectiveBox
import CCDN.Algebra.PointSeparation
import CCDN.Height.ProjectivePointSeparation
import Mathlib.LinearAlgebra.StdBasis
public import CCDN.Hilbert.FilteredHilbertPolynomial
public import CCDN.Hilbert.AffineCurveDegree
public import CCDN.Algebra.PolynomialPredicates
import CCDN.ForMathlib.Polynomial
import Mathlib.RingTheory.GradedAlgebra.Radical

/-! Pass from a projective curve to its affine cone, even for an ideal
not assumed homogeneous: the homogeneous core preserves all graded ranks. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Submodule

variable {n d : ℕ} {I : Ideal (CoordinatePolynomial (n+1))}

attribute [local instance] MvPolynomial.gradedAlgebra

theorem curve_core [hp : I.IsPrime] (hdeg : HasProjectiveCurveDegree I d) :
    ∃ J ≤ I, J.IsPrime ∧ IsHomogeneousIdeal J ∧ HasProjectiveCurveDegree J d := by
  let P := I.homogeneousCore (homogeneousSubmodule _ ℚ)
  let J := P.toIdeal
  have hj : J ≤ I := Ideal.toIdeal_homogeneousCore_le ..
  refine ⟨J,hj,hp.homogeneousCore,fun _ h => homogeneousComponent_mem_of_mem P.isHomogeneous h,?_⟩
  obtain ⟨N,c,hc⟩ := hdeg
  refine ⟨N,c,fun t ht => ?_⟩
  rw [← hc t ht]
  let V := homogeneousSubmodule (Fin (n+1)) ℚ t
  let φ (p : Ideal (CoordinatePolynomial (n+1))) := (Ideal.Quotient.mkₐ ℚ p).toLinearMap
  have hk : V ⊓ (φ J).ker = V ⊓ (φ I).ker := by
    ext p
    simp only [mem_inf, LinearMap.mem_ker, φ, AlgHom.toLinearMap_apply,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨fun h => ⟨h.1,hj h.2⟩,fun h => ⟨h.1,
      Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨t,h.1⟩ h.2⟩⟩
  have := Module.Finite.of_fg (homogeneousSubmodule_fg (Fin (n+1)) ℚ t)
  have h := (φ J).finrank_map_add_finrank_inf_ker V
  rw [hk, ← (φ I).finrank_map_add_finrank_inf_ker V] at h
  exact congrArg _ (Nat.add_right_cancel h)

lemma cone_step (h : IsHomogeneousIdeal I) (N : ℕ) :
    affineHilbertFunction I (N+1) = affineHilbertFunction I N + projectiveHilbertFunction I (N+1) := by
  let V := filteredCoordinateSpace I N
  let U := homogeneousCoordinateSpace I (N+1)
  have hp : V ⊔ U = filteredCoordinateSpace I (N+1) := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · rintro _ ⟨p,hp,rfl⟩
      exact ⟨p,(mem_restrictTotalDegree ..).mpr (((mem_restrictTotalDegree ..).mp hp).trans
        (Nat.le_succ N)), rfl⟩
    · rintro _ ⟨p,hp,rfl⟩
      exact ⟨p,(mem_restrictTotalDegree ..).mpr (IsHomogeneous.totalDegree_le hp),rfl⟩
    · rintro _ ⟨p,hp,rfl⟩
      have hdeg := (mem_restrictTotalDegree ..).mp hp
      rw [← sum_homogeneousComponent p, map_sum]
      apply Submodule.sum_mem
      intro i hi
      have := Finset.mem_range.mp hi
      by_cases he : i = N+1
      · subst i
        exact (le_sup_right : U ≤ V ⊔ U) ⟨_,homogeneousComponent_mem _ p,rfl⟩
      · exact (le_sup_left : V ≤ V ⊔ U) ⟨_,(mem_restrictTotalDegree ..).mpr
          ((homogeneousComponent_isHomogeneous i p).totalDegree_le.trans (by omega)),rfl⟩
  have hd : V ⊓ U = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨p,hp,rfl⟩,⟨q,hq,he⟩⟩
    have hh : q - p ∈ I := (Ideal.Quotient.eq ..).mp he
    have hc := h _ hh (N+1)
    rw [map_sub, homogeneousComponent_of_mem hq, ite_eq_left rfl, homogeneousComponent_eq_zero _ _
      (Nat.lt_succ_of_le ((mem_restrictTotalDegree ..).mp hp)),sub_zero] at hc
    rw [← he]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hc
  have hh := finrank_sup_add_finrank_inf_eq V U
  rw [hp,hd,finrank_bot,add_zero] at hh
  exact hh

open Polynomial in
lemma cone_spec (h : IsHomogeneousIdeal I) :
    let P := filteredHilbertPolynomial I
    ∃ N : ℕ, ∀ t ≥ N, (P.comp (Polynomial.X + Polynomial.C 1) - P).eval (t : ℚ) =
      projectiveHilbertFunction I (t+1) := by
  obtain ⟨N,hN⟩ := filteredHilbertPolynomial_spec I
  refine ⟨N,fun t ht => ?_⟩
  simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, ← Nat.cast_add_one, hN t ht, hN (t+1) (by omega)]
  rw [sub_eq_iff_eq_add']
  exact_mod_cast cone_step h t

lemma cone_curve (h : IsHomogeneousIdeal I) (hd : 0 < d) :
    HasProjectiveCurveDegree I d ↔ HasProjectiveDimensionDegree I 1 d := by
  let P := filteredHilbertPolynomial I
  let Q := P.comp (Polynomial.X + Polynomial.C 1) - P
  obtain ⟨N,hN⟩ := cone_spec h
  have he (m) (hm : P.natDegree = m+1) :
      Q.natDegree = m ∧ Q.leadingCoeff = P.leadingCoeff * (m+1) * 1 :=
    ⟨Polynomial.natDegree_comp_X_add_C_sub_self _ hm _ one_ne_zero,
     Polynomial.leadingCoeff_comp_X_add_C_sub_self _ hm _ one_ne_zero⟩
  constructor
  · rintro ⟨M,c,hM⟩
    have hQ : Q = Polynomial.C (d:ℚ) * Polynomial.X + Polynomial.C (d+c:ℚ) := by
      apply polynomial_eq_of_eventual_nat_eval_eq
      refine ⟨M+N,fun t ht => ?_⟩
      rw [hN t (by omega)]
      have hh := congrArg (Int.cast (R := ℚ)) (hM (t+1) (by omega))
      simp at hh ⊢
      grind
    have h0 : (d:ℚ) ≠ 0 := by positivity
    have hq : Q.natDegree = 1 := hQ ▸ Polynomial.natDegree_linear h0
    have hl : Q.leadingCoeff = d := hQ ▸ Polynomial.leadingCoeff_linear h0
    cases hm : P.natDegree with
    | zero => unfold Q at hq; rw [Polynomial.eq_C_of_natDegree_eq_zero hm] at hq; simp at hq
    | succ m =>
      obtain rfl : m = 1 := (he m hm).1.symm.trans hq
      have := (he _ hm).2.symm.trans hl
      refine ⟨hm, ?_⟩
      change P.leadingCoeff = _
      norm_num at this ⊢
      linarith
  · rintro ⟨hm,hp⟩
    obtain ⟨hq,hl⟩ := he 1 hm
    change P.leadingCoeff = _ at hp
    rw [hp] at hl
    have hcalc (t : ℕ) (ht : N ≤ t) :
        (projectiveHilbertFunction I (t+1) : ℚ) = (d:ℚ) * t + Q.coeff 0 := by
      rw [← hN t ht]
      change Q.eval _ = _
      have e := Polynomial.eq_X_add_C_of_natDegree_le_one hq.le
      rw [← hq, ← Polynomial.leadingCoeff, hl] at e
      rw [e]
      norm_num
    refine ⟨N+1,(projectiveHilbertFunction I (N+1):ℤ) - d*(N+1), ?_⟩
    rintro (_|t) ht
    · omega
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hcalc t (by omega),hcalc N le_rfl]
    ring

/-- In dimension at most one the graded ranks are eventually at most d.
This includes the empty projective locus. -/
lemma cone_small (h : IsHomogeneousIdeal I) (hm : (filteredHilbertPolynomial I).natDegree ≤ 1)
    (hd : (filteredHilbertPolynomial I).coeff 1 ≤ (d:ℚ)) (B : ℝ) :
    projectiveCount (projectiveIdealZeroLocus I) B ≤ d := by
  classical
  let S := projectivePoints (projectiveIdealZeroLocus I) B
  obtain ⟨N,hN⟩ := cone_spec h
  let t := N + S.card
  have he := hN t (by unfold t; omega)
  have hr : projectiveHilbertFunction I (t+1) ≤ d := by
    rw [Polynomial.eq_X_add_C_of_natDegree_le_one hm] at he
    simp at he
    exact_mod_cast (show (projectiveHilbertFunction I (t+1):ℚ) ≤ d by linarith)
  obtain ⟨p,hp,he⟩ := exists_projective_point_separators_degree (fun x : S => x.val)
    Subtype.val_injective (M := t+1) (by rw [Fintype.card_coe]; unfold t; omega)
  let v (j : S) : homogeneousCoordinateSpace I (t+1) := ⟨_,⟨p j,hp j,rfl⟩⟩
  let φ := AlgHom.pi fun x : S => coordinatePoint I x.val.rep
    (projectiveIdealZeroLocus_rep (mem_projectivePoints.mp x.property).2)
  have hh : LinearIndependent ℚ v := by
    apply LinearIndependent.of_comp (φ.toLinearMap.comp (homogeneousCoordinateSpace I (t+1)).subtype)
    convert (Pi.basisFun ℚ S).linearIndependent using 1
    ext j i
    simp [φ,v,he,Pi.basisFun_apply,Pi.single_apply]
  simpa only [Fintype.card_coe,S,projectiveCount] using hh.fintype_card_le_finrank.trans hr

end
end CCDN
