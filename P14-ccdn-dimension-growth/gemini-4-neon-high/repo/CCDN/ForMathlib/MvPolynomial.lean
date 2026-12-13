/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Degrees, homogeneous components and dimensions of homogeneous submodules. -/

@[expose] public section

namespace Sym

noncomputable def equivNatSumLeOfFintype (α : Type*) [DecidableEq α] [Fintype α] (n : ℕ) :
    Sym (Option α) n ≃ {P : α → ℕ // ∑ i, P i ≤ n} :=
  (equivNatSumOfFintype (Option α) n).trans
    { toFun q := ⟨fun i => q.1 (some i), by have h := q.2; rw [Fintype.sum_option] at h; change ∑ i, q.1 (some i) ≤ n; omega⟩
      invFun p := ⟨fun j => j.elim (n - ∑ i, p.1 i) p.1, by simp only [Fintype.sum_option, Option.elim_none, Option.elim_some]; exact Nat.sub_add_cancel p.2⟩
      left_inv q := Subtype.ext <| funext fun j => by
        cases j with
        | none => have h := q.2; rw [Fintype.sum_option] at h; dsimp; omega
        | some _ => rfl
      right_inv _ := rfl }

end Sym

namespace Finsupp

noncomputable def degreeLeEquivSym (α : Type*) [DecidableEq α] [Fintype α] (n : ℕ) :
    {P : α →₀ ℕ // P.degree ≤ n} ≃ Sym (Option α) n :=
  (equivFunOnFinite.subtypeEquiv fun _ => by simp [degree_eq_sum]).trans (Sym.equivNatSumLeOfFintype α n).symm

end Finsupp

namespace MvPolynomial

theorem totalDegree_map_le {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : MvPolynomial σ R) : (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem totalDegree_map_of_injective {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    {f : R →+* S} (hf : Function.Injective f) (p : MvPolynomial σ R) :
    (map f p).totalDegree = p.totalDegree := by
  simp only [totalDegree, support_map_of_injective p hf]

theorem totalDegree_pos_of_ne_zero_of_not_isUnit {σ K : Type*} [Field K]
    {f : MvPolynomial σ K} (hf : f ≠ 0) (hu : ¬IsUnit f) : 0 < f.totalDegree :=
  Nat.pos_of_ne_zero fun hd => hu <| by
    rw [totalDegree_eq_zero_iff_eq_C.mp hd] at hf ⊢
    exact (isUnit_iff_ne_zero.mpr fun h => hf (by rw [h, map_zero])).map C

theorem totalDegree_pos_of_irreducible {σ K : Type*} [Field K] {f : MvPolynomial σ K}
    (hf : Irreducible f) : 0 < f.totalDegree :=
  totalDegree_pos_of_ne_zero_of_not_isUnit hf.ne_zero hf.not_isUnit

theorem homogeneousComponent_totalDegree_ne_zero {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} (hp : p ≠ 0) : homogeneousComponent p.totalDegree p ≠ 0 := by
  classical
  obtain ⟨m, hm, hd⟩ := Finset.exists_mem_eq_sup p.support (support_nonempty.mpr hp) fun s => s.degree
  intro h
  have hc := congrArg (fun g : MvPolynomial σ R => g.coeff m) h
  rw [coeff_homogeneousComponent, ite_eq_left (show m.degree = p.totalDegree from hd.symm)] at hc
  exact mem_support_iff.mp hm hc

theorem homogeneousComponent_mul_of_isHomogeneous_left {σ K : Type*} [CommRing K]
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) (u : MvPolynomial σ K) (k : ℕ) :
    homogeneousComponent (d + k) (f * u) = f * homogeneousComponent k u := by
  let := MvPolynomial.gradedAlgebra (σ := σ) (R := K)
  simpa only [← DirectSum.Decomposition.decompose'_eq, MvPolynomial.decomposition.decompose'_apply] using
    DirectSum.coe_decompose_mul_add_of_left_mem (homogeneousSubmodule σ K) (j := k) hf (b := u)

theorem finrank_homogeneousSubmodule {σ K : Type*} [Field K] [Fintype σ] (n : ℕ) :
    Module.finrank K (homogeneousSubmodule σ K n) = (Fintype.card σ + n - 1).choose n := by
  classical
  let e : {p : σ →₀ ℕ // p.degree = n} ≃ Sym σ n :=
    ((Sym.equivNatSum σ n).trans (Equiv.subtypeEquivRight fun _ => by simp [Finsupp.degree_apply, Finsupp.sum])).symm
  rw [show homogeneousSubmodule σ K n = restrictSupport K {p | p.degree = n} from
    homogeneousSubmodule_eq_finsupp_supported σ K n, Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)]
  change Nat.card {p : σ →₀ ℕ // p.degree = n} = _
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Sym.card_sym_eq_choose]

theorem finrank_restrictTotalDegree {σ K : Type*} [Field K] [Fintype σ] (N : ℕ) :
    Module.finrank K (restrictTotalDegree σ K N) = (Fintype.card σ + N).choose N := by
  classical
  rw [show restrictTotalDegree σ K N = restrictSupport K {p | p.degree ≤ N} from rfl,
    Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)]
  change Nat.card {p : σ →₀ ℕ // p.degree ≤ N} = _
  rw [Nat.card_congr (Finsupp.degreeLeEquivSym σ N), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose, Fintype.card_option]
  congr 1; omega

theorem finrank_homogeneousSubmodule_fin {K : Type*} [Field K] (n M : ℕ) :
    Module.finrank K (homogeneousSubmodule (Fin (n + 1)) K M) = (n + M).choose M := by
  rw [finrank_homogeneousSubmodule, Fintype.card_fin]; congr 1; omega

end MvPolynomial
