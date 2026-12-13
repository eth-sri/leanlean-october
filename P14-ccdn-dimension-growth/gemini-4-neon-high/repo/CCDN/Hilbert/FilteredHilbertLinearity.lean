/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.MonomialRays
public import Mathlib.RingTheory.Algebraic.Defs
import CCDN.Hilbert.FunctionFieldRank
import CCDN.Hilbert.StandardMonomials
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-! Eventual linearity from a linear Hilbert bound. -/

@[expose] public section
namespace CCDN
noncomputable section

private def fullExponentRays {σ : Type*} [Fintype σ] [DecidableEq σ] (S : Set (σ →₀ ℕ)) (B : ℕ) :=
  {p : σ × (σ → Fin B) // (p.2 p.1).val = 0 ∧ ∀ n, exponentRay B p.1 p.2 n ∈ S}

private lemma exponentRay_degree {σ : Type*} [Fintype σ] [DecidableEq σ]
    (B : ℕ) (j : σ) (b : σ → Fin B) (n : ℕ) (hb : (b j).val = 0) :
    Finsupp.degree (exponentRay B j b n) = n + ∑ k, (b k).val := by
  have h := Finsupp.sum_update_add (Finsupp.equivFunOnFinite.symm (fun k => (b k).val)) j n
    (fun _ v => v) (fun _ => rfl) (fun _ _ _ => rfl)
  change (exponentRay B j b n).sum (fun _ v => v) = _
  simpa [exponentRay, Finsupp.sum_fintype, hb, add_comm] using h

private lemma rayBase_weight_le {σ : Type*} [Fintype σ] {B : ℕ} (b : σ → Fin B) :
    (∑ k, (b k).val) ≤ Fintype.card σ * B :=
  (Finset.sum_le_sum fun k _ => (b k).isLt.le).trans_eq (by simp [Nat.mul_comm])

private theorem lowerSet_shell_card_eventually_constant {σ : Type*} [Fintype σ] [DecidableEq σ]
    (S : Set (σ →₀ ℕ)) (hS : IsLowerSet S) (B : ℕ) (hB : 0 < B)
    (hunique : ∀ a ∈ S, ∀ i j, B ≤ a i → B ≤ a j → i = j) :
    ∃ N, ∀ n ≥ N, Nat.card {a : σ →₀ ℕ // a ∈ S ∧ Finsupp.degree a = n} =
      Nat.card (fullExponentRays S B) := by
  classical
  obtain ⟨M, hMB, hM⟩ := lowerSet_rays_eventually_full S hS B
  refine ⟨M + Fintype.card σ * B, fun n hn => ?_⟩
  have hweight (b : σ → Fin B) : (∑ k, (b k).val) ≤ n := (rayBase_weight_le b).trans (by omega)
  let φ : fullExponentRays S B → {a : σ →₀ ℕ // a ∈ S ∧ Finsupp.degree a = n} :=
    fun p => ⟨exponentRay B p.1.1 p.1.2 (n - ∑ k, (p.1.2 k).val), p.2.2 _, by
      rw [exponentRay_degree B _ _ _ p.2.1]; exact Nat.sub_add_cancel (hweight p.1.2)⟩
  have hinj : Function.Injective φ := fun p q he => by
    have he' := congrArg Subtype.val he
    have hj : p.1.1 = q.1.1 := by
      by_contra hj
      have hh : exponentRay B p.1.1 p.1.2 (n - ∑ k, (p.1.2 k).val) p.1.1 =
          exponentRay B q.1.1 q.1.2 (n - ∑ k, (q.1.2 k).val) p.1.1 :=
        congrArg (fun a : σ →₀ ℕ => a p.1.1) he'
      simp [hj] at hh
      have := rayBase_weight_le p.1.2; have := (q.1.2 p.1.1).isLt; omega
    refine Subtype.ext (Prod.ext hj (funext fun k => Fin.ext ?_))
    by_cases hk : k = p.1.1
    · subst k; rw [p.2.1, hj, q.2.1]
    · have hkq : k ≠ q.1.1 := by simpa [hj] using hk
      have hh : exponentRay B p.1.1 p.1.2 (n - ∑ k, (p.1.2 k).val) k =
          exponentRay B q.1.1 q.1.2 (n - ∑ k, (q.1.2 k).val) k :=
        congrArg (fun a : σ →₀ ℕ => a k) he'
      simpa [hk, hkq] using hh
  have hsurj : Function.Surjective φ := fun a => by
    have hex : ∃ j, B ≤ a.1 j := by
      by_contra h; push Not at h
      have hs : Finsupp.degree a.1 ≤ Fintype.card σ * B := by
        rw [Finsupp.degree_eq_sum]
        exact (Finset.sum_le_sum fun k _ => (h k).le).trans_eq (by simp [Nat.mul_comm])
      rw [a.2.2] at hs; omega
    obtain ⟨j, hj⟩ := hex
    have hsmall (k : σ) (hk : k ≠ j) : a.1 k < B := by
      by_contra h; exact hk (hunique a.1 a.2.1 k j (by omega) hj)
    let b : σ → Fin B := fun k => if hk : k = j then ⟨0, hB⟩ else ⟨a.1 k, hsmall k hk⟩
    have hbj : (b j).val = 0 := by simp [b]
    have heq : exponentRay B j b (a.1 j) = a.1 := by
      ext k; simp only [exponentRay_apply]; by_cases hk : k = j <;> simp [hk, b]
    have hdegree : a.1 j + ∑ k, (b k).val = n := by
      rw [← exponentRay_degree B j b _ hbj, heq]; exact a.2.2
    have hfull := (hM j b (a.1 j) (by have := rayBase_weight_le b; omega)).mp (heq.symm ▸ a.2.1)
    refine ⟨⟨(j, b), hbj, hfull⟩, Subtype.ext ?_⟩
    change exponentRay B j b (n - ∑ k, (b k).val) = a.1
    rw [show n - ∑ k, (b k).val = a.1 j by omega, heq]
  exact (Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)).symm

private theorem standard_card_succ {K σ : Type*} [Field K] [Fintype σ]
    [LinearOrder σ] (I : Ideal (MvPolynomial σ K)) (N : ℕ) :
    Module.finrank K (filteredCoordinateSpace I (N + 1)) =
      Module.finrank K (filteredCoordinateSpace I N) +
      Nat.card {a : σ →₀ ℕ // a ∈ Ideal.standardExponents I MonomialOrder.degLex ∧
        Finsupp.degree a = N + 1} := by
  classical
  let E := {a : σ →₀ ℕ // a ∈ Ideal.standardExponents I MonomialOrder.degLex ∧ Finsupp.degree a = N + 1}
  let equiv : Ideal.boundedStandardExponents I MonomialOrder.degLex (N + 1) ≃
      Ideal.boundedStandardExponents I MonomialOrder.degLex N ⊕ E :=
    { toFun := fun a => if h : Finsupp.degree a.1 ≤ N then Sum.inl ⟨a.1, a.2.1, h⟩
        else Sum.inr ⟨a.1, a.2.1, by have := a.2.2; omega⟩
      invFun := fun | .inl b => ⟨b.1, b.2.1, b.2.2.trans (by omega)⟩ | .inr e => ⟨e.1, e.2.1, e.2.2.le⟩
      left_inv := fun a => by dsimp; split_ifs <;> rfl
      right_inv := fun | .inl b => by dsimp; rw [dite_eq_left b.2.2]
                       | .inr e => by dsimp; rw [dite_eq_right (by rw [e.2.2]; omega)] }
  let : Finite E := Finite.of_injective (fun e : E => equiv.symm (.inr e))
    (fun _ _ h => Sum.inr.inj (equiv.symm.injective h))
  rw [filteredCoordinateSpace_finrank_eq_standard_card, filteredCoordinateSpace_finrank_eq_standard_card]
  exact (Nat.card_congr equiv).trans Nat.card_sum

theorem filteredCoordinateSpace_eventually_linear {K σ : Type*} [Field K] [Fintype σ]
    [LinearOrder σ] (I : Ideal (MvPolynomial σ K)) (C : ℕ)
    (hbound : ∀ N ≥ 14, Module.finrank K (filteredCoordinateSpace I N) ≤ C * (N + 2)) :
    ∃ d ≤ C, HasFilteredCurveDegree I d := by
  classical
  let B := 2 * C + 14
  obtain ⟨N, hN⟩ := lowerSet_shell_card_eventually_constant
    (Ideal.standardExponents I MonomialOrder.degLex)
    (Ideal.isLowerSet_standardExponents I MonomialOrder.degLex) B (by dsimp [B]; omega)
    (fun a ha i j hi hj => standard_at_most_one_large I C hbound ha hi hj)
  let d := Nat.card (fullExponentRays (Ideal.standardExponents I MonomialOrder.degLex) B)
  have hformula (k : ℕ) : Module.finrank K (filteredCoordinateSpace I (N + k)) =
      Module.finrank K (filteredCoordinateSpace I N) + d * k := by
    induction k with
    | zero => simp
    | succ k hk =>
      rw [show N + (k + 1) = (N + k) + 1 by omega, standard_card_succ, hN _ (by omega), hk]; ring
  have hd : d ≤ C := by
    by_contra h
    have hbig := hbound (N + (C * (N + 16) + 14)) (by omega)
    rw [hformula] at hbig
    have := Nat.mul_le_mul_right (C * (N + 16) + 14) (show C + 1 ≤ d by omega)
    nlinarith
  refine ⟨d, hd, N, (Module.finrank K (filteredCoordinateSpace I N) : ℤ) - d * N, fun n hn => ?_⟩
  have he := hformula (n - N); rw [Nat.add_sub_of_le hn] at he
  rw [he]; push_cast; rw [Nat.cast_sub hn]; ring

theorem transcendental_coordinate_filtered_lower {K σ : Type*} [Field K] [Fintype σ]
    (I : Ideal (MvPolynomial σ K)) {j : σ}
    (hj : Transcendental K ((Ideal.Quotient.mk I) (MvPolynomial.X j))) (N : ℕ) :
    N + 1 ≤ Module.finrank K (filteredCoordinateSpace I N) := by
  classical
  let v : Fin (N + 1) → filteredCoordinateSpace I N := fun k =>
    ⟨((Ideal.Quotient.mk I) (MvPolynomial.X j)) ^ k.val, Submodule.mem_map.mpr
      ⟨MvPolynomial.X j ^ k.val, by rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_X_pow]; omega, by simp⟩⟩
  have hv : LinearIndependent K v := LinearIndependent.of_comp (filteredCoordinateSpace I N).subtype
    (transcendental_powers_independent ((Ideal.Quotient.mk I) (MvPolynomial.X j)) hj (N + 1))
  simpa using hv.fintype_card_le_finrank

end
end CCDN
