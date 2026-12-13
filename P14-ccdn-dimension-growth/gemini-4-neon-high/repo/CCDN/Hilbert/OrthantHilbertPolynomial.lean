/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.MonomialOrthants
public import CCDN.ForMathlib.MvPolynomial
public import Mathlib.RingTheory.Polynomial.HilbertPoly
import Mathlib.Data.Sym.Card

/-! Counting the finite orthant partition gives an eventual polynomial for every lower set. -/

@[expose] public section
namespace CCDN
noncomputable section

open Classical in
def boundedExponentVectorEquivSym (σ : Type*) [Fintype σ] (N : ℕ) :
    {a : σ → ℕ // ∑ i, a i ≤ N} ≃ Sym (Option σ) N :=
  (Sym.equivNatSumLeOfFintype σ N).symm

instance finite_boundedExponentVectors {σ : Type*} [Fintype σ] (N : ℕ) :
    Finite {a : σ → ℕ // ∑ i, a i ≤ N} :=
  Finite.of_equiv (Sym (Option σ) N) (boundedExponentVectorEquivSym σ N).symm

instance finite_boundedLowerExponents {σ : Type*} [Fintype σ]
    (S : Set (σ → ℕ)) (N : ℕ) : Finite {a : σ → ℕ // a ∈ S ∧ ∑ i, a i ≤ N} :=
  Finite.of_injective (fun a => (⟨a.1, a.2.2⟩ : {a : σ → ℕ // ∑ i, a i ≤ N}))
    fun _ _ h => Subtype.ext (congrArg (fun a : {a : σ → ℕ // ∑ i, a i ≤ N} => a.1) h)

private lemma orthantBaseDegree_le {σ : Type*} [Fintype σ] {B : ℕ}
    (b : σ → Fin (B + 1)) : orthantBaseDegree b ≤ Fintype.card σ * B :=
  (Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (b i).isLt).trans_eq (by simp)

def lowerSetOrthantPolynomial {σ : Type*} [Fintype σ]
    (S : Set (σ → ℕ)) (B : ℕ) : Polynomial ℚ := by
  classical
  exact ∑ b : σ → Fin (B + 1), if (fun i => (b i).val) ∈ S then
    Polynomial.preHilbertPoly ℚ (Fintype.card (orthantFree b)) (orthantBaseDegree b) else 0

lemma lowerSetOrthantPolynomial_eval {σ : Type*} [Fintype σ]
    (S : Set (σ → ℕ)) (B : ℕ) (hstable : ∀ a, a ∈ S ↔ clampExponent B a ∈ S)
    (N : ℕ) (hN : Fintype.card σ * B ≤ N) :
    (lowerSetOrthantPolynomial S B).eval (N : ℚ) =
      (Nat.card {a : σ → ℕ // a ∈ S ∧ ∑ i, a i ≤ N} : ℚ) := by
  classical
  have hcount : Nat.card {a : σ → ℕ // a ∈ S ∧ ∑ i, a i ≤ N} =
      ∑ b : σ → Fin (B + 1), if (fun i => (b i).val) ∈ S then
        (Fintype.card (orthantFree b) + (N - orthantBaseDegree b)).choose
          (Fintype.card (orthantFree b)) else 0 := by
    let f : {a : σ → ℕ // a ∈ S ∧ ∑ i, a i ≤ N} → (σ → Fin (B + 1)) := fun a => exponentPattern B a.1
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : (fun i => (b i).val) ∈ S
    · rw [ite_eq_left hb]
      let E : {a : {a : σ → ℕ // a ∈ S ∧ ∑ i, a i ≤ N} // f a = b} ≃
          {a : σ → ℕ // clampExponent B a = (fun i => (b i).val) ∧ ∑ i, a i ≤ N} :=
        { toFun := fun a => ⟨a.1.1, funext fun i => congrArg Fin.val (congrFun a.2 i), a.1.2.2⟩
          invFun := fun a => ⟨⟨a.1, (hstable a.1).mpr (a.2.1.symm ▸ hb), a.2.2⟩,
            funext fun i => Fin.ext (congrFun a.2.1 i)⟩
          left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ => Subtype.ext rfl }
      rw [Nat.card_congr E, ← Nat.card_congr (boundedOrthantEquiv b ((orthantBaseDegree_le b).trans hN)),
        Nat.card_congr (boundedExponentVectorEquivSym _ _), Nat.card_eq_fintype_card,
        Sym.card_sym_eq_choose, Fintype.card_option,
        show Fintype.card (orthantFree b) + 1 + (N - orthantBaseDegree b) - 1 =
          Fintype.card (orthantFree b) + (N - orthantBaseDegree b) by omega]
      exact Nat.choose_symm_add.symm
    · rw [ite_eq_right hb]
      let : IsEmpty {a : {a : σ → ℕ // a ∈ S ∧ ∑ i, a i ≤ N} // f a = b} := ⟨fun a => hb <| by
        have hh := (hstable a.1.1).mp a.1.2.1
        rwa [show clampExponent B a.1.1 = (fun i => (b i).val) from
          funext fun i => congrArg Fin.val (congrFun a.2 i)] at hh⟩
      exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
  rw [hcount]
  simp only [lowerSetOrthantPolynomial, Polynomial.eval_finsetSum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hb
  · rw [Polynomial.preHilbertPoly_eq_choose_add_sub _ _ (((orthantBaseDegree_le b).trans hN).trans (Nat.le_add_right _ _))]
    congr 2; have := (orthantBaseDegree_le b).trans hN; omega
  · simp

theorem lowerSet_eventually_polynomial {σ : Type*} [Fintype σ]
    (S : Set (σ → ℕ)) (hS : IsLowerSet S) :
    ∃ P : Polynomial ℚ, ∃ N : ℕ, ∀ n ≥ N,
      P.eval (n : ℚ) = (Nat.card {a : σ → ℕ // a ∈ S ∧ ∑ i, a i ≤ n} : ℚ) := by
  obtain ⟨B, _, hB⟩ := lowerSet_clamp_stabilizes S hS
  exact ⟨lowerSetOrthantPolynomial S B, Fintype.card σ * B, lowerSetOrthantPolynomial_eval S B hB⟩

end
end CCDN
