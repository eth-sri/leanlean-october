/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.ForMathlib.StandardExponents
public import CCDN.Hilbert.FilteredIntersection
import CCDN.ForMathlib.MvPolynomial
import CCDN.Hilbert.StandardMonomials

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

instance finite_boundedStandardExponents {K σ : Type*} [Field K] [Fintype σ]
    (I : Ideal (MvPolynomial σ K)) (m : MonomialOrder σ) (N : ℕ) :
    Finite (Ideal.boundedStandardExponents I m N) := by
  classical
  let e := Finsupp.degreeLeEquivSym σ N
  exact Finite.of_injective (fun a : Ideal.boundedStandardExponents I m N => e ⟨a.val, a.property.2⟩)
    fun _ _ h => Subtype.ext (congrArg (Subtype.val : {p : σ →₀ ℕ // p.degree ≤ N} → _) (e.injective h))

theorem standard_at_most_one_large {K σ : Type*} [Field K] [Fintype σ] [LinearOrder σ]
    (I : Ideal (MvPolynomial σ K)) (C : ℕ)
    (hbound : ∀ N ≥ 14, Module.finrank K (filteredCoordinateSpace I N) ≤ C * (N + 2))
    {a : σ →₀ ℕ} (ha : a ∈ Ideal.standardExponents I MonomialOrder.degLex)
    {i j : σ} (hi : 2 * C + 14 ≤ a i) (hj : 2 * C + 14 ≤ a j) : i = j := by
  classical
  by_contra hij
  let B := 2 * C + 14
  let f : Fin (B + 1) × Fin (B + 1) → Ideal.boundedStandardExponents I MonomialOrder.degLex (2 * B) := fun t =>
    ⟨Finsupp.single i t.1.val + Finsupp.single j t.2.val,
      Ideal.isLowerSet_standardExponents I MonomialOrder.degLex (fun k => by
        by_cases hki : k = i
        · subst k; simpa [hij, Ne.symm hij] using (show t.1.val ≤ a i by omega)
        by_cases hkj : k = j
        · subst k; simpa [hij, Ne.symm hij] using (show t.2.val ≤ a j by omega)
        simp [hki, hkj]) ha,
      by change Finsupp.degree _ ≤ 2 * B; rw [map_add, Finsupp.degree_single, Finsupp.degree_single]; omega⟩
  have hinj : Function.Injective f := fun _ _ h => by
    have hval := congrArg Subtype.val h
    have h1 := congrArg (· i) hval; have h2 := congrArg (· j) hval
    simp only [f, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne (Ne.symm hij), add_zero, zero_add] at h1 h2
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hc := Nat.card_le_card_of_injective f hinj
  rw [← filteredCoordinateSpace_finrank_eq_standard_card I (2 * B)] at hc
  simp only [Nat.card_prod, Nat.card_fin, ← pow_two] at hc
  have := hbound (2 * B) (by omega)
  dsimp only [B] at hc this; nlinarith

def exponentRay {σ : Type*} [Fintype σ] [DecidableEq σ] (B : ℕ) (j : σ) (b : σ → Fin B) (n : ℕ) : σ →₀ ℕ :=
  (Finsupp.equivFunOnFinite.symm (fun k => (b k).val)).update j n

@[simp] lemma exponentRay_apply {σ : Type*} [Fintype σ] [DecidableEq σ]
    (B : ℕ) (j : σ) (b : σ → Fin B) (n : ℕ) (k : σ) :
    exponentRay B j b n k = if k = j then n else (b k).val := by simp [exponentRay, Finsupp.update_apply, eq_comm]

theorem lowerSet_rays_eventually_full {σ : Type*} [Fintype σ] [DecidableEq σ]
    (S : Set (σ →₀ ℕ)) (hS : IsLowerSet S) (B : ℕ) :
    ∃ M ≥ B, ∀ (j : σ) (b : σ → Fin B) (n : ℕ), M ≤ n →
      (exponentRay B j b n ∈ S ↔ ∀ k, exponentRay B j b k ∈ S) := by
  classical
  have hex (p : σ × (σ → Fin B)) : ∃ m, (∀ k, exponentRay B p.1 p.2 k ∈ S) ∨ exponentRay B p.1 p.2 m ∉ S := by
    by_cases h : ∀ k, exponentRay B p.1 p.2 k ∈ S
    · exact ⟨0, Or.inl h⟩
    · push Not at h; obtain ⟨m, hm⟩ := h; exact ⟨m, Or.inr hm⟩
  choose m hm using hex
  refine ⟨Finset.univ.sup m + B, by omega, fun j b n hn => ⟨fun hmem => ?_, fun h => h n⟩⟩
  rcases hm (j, b) with hall | hnot
  · exact hall
  · exfalso; refine hnot (hS (fun k => ?_) hmem)
    simp only [exponentRay_apply]; split_ifs
    · have := Finset.le_sup (f := m) (Finset.mem_univ (j, b)); omega
    · exact le_rfl

end
end CCDN
