/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.FilteredIntersection
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Algebraic.Basic

/-! Hilbert degree controls function-field rank over a transcendental linear coordinate. -/

@[expose] public section
namespace CCDN
noncomputable section

lemma tower_smul_independent {K R F ι κ : Type*} [Field K] [Field R] [Field F]
    [Algebra K R] [Algebra R F] [Algebra K F] [IsScalarTower K R F]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : ι → F) (hv : LinearIndependent R v) (u : κ → R) (hu : LinearIndependent K u) :
    LinearIndependent K (fun t : ι × κ => u t.2 • v t.1) := by
  rw [Fintype.linearIndependent_iff]; intro c hc t
  have hz := Fintype.linearIndependent_iff.mp hv (fun i => ∑ k, c (i, k) • u k)
    (by simpa only [Fintype.sum_prod_type, Finset.sum_smul, smul_assoc] using hc) t.1
  exact Fintype.linearIndependent_iff.mp hu (fun k => c (t.1, k)) hz t.2

lemma transcendental_powers_independent {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (u : R) (hu : Transcendental K u) (N : ℕ) :
    LinearIndependent K (fun i : Fin N => u ^ i.val) := by
  have hh := ((Polynomial.basisMonomials K).linearIndependent.map' (Polynomial.aeval u).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hu))).comp (fun i : Fin N => i.val) Fin.val_injective
  simpa only [Function.comp_def, Polynomial.coe_basisMonomials, AlgHom.toLinearMap_apply,
    Polynomial.aeval_monomial, map_one, one_mul] using hh

theorem polynomial_parameter_rank_le {K R F σ ι : Type*} [Field K] [Field R] [Field F]
    [Algebra K R] [Algebra R F] [Algebra K F] [IsScalarTower K R F]
    [Fintype σ] [Fintype ι] [DecidableEq ι]
    (I : Ideal (MvPolynomial σ K)) (d : ℕ) (hdegree : HasFilteredCurveDegree I d)
    (φ : (MvPolynomial σ K ⧸ I) →ₐ[K] F) (l : MvPolynomial σ K) (hl : l.totalDegree ≤ 1)
    (u : R) (hu : Transcendental K u) (he : φ ((Ideal.Quotient.mk I) l) = algebraMap R F u)
    (h : ι → MvPolynomial σ K)
    (hi : LinearIndependent R (fun i => φ ((Ideal.Quotient.mk I) (h i)))) :
    Fintype.card ι ≤ d := by
  classical
  let D := Finset.univ.sup fun i => (h i).totalDegree
  have hlow (N : ℕ) : Fintype.card ι * (N + 1) ≤ Module.finrank K (filteredCoordinateSpace I (D + N)) := by
    let v : ι × Fin (N + 1) → filteredCoordinateSpace I (D + N) := fun t =>
      ⟨(Ideal.Quotient.mk I) (h t.1 * l ^ t.2.val), Submodule.mem_map.mpr ⟨_, by
        rw [MvPolynomial.mem_restrictTotalDegree]
        have := Finset.le_sup (f := fun i => (h i).totalDegree) (Finset.mem_univ t.1)
        have := MvPolynomial.totalDegree_pow l t.2.val
        have := MvPolynomial.totalDegree_mul (h t.1) (l ^ t.2.val)
        have := Nat.mul_le_mul_left t.2.val hl; nlinarith [t.2.isLt], rfl⟩⟩
    have hli : LinearIndependent K (fun t => φ (v t).1) := by
      convert tower_smul_independent _ hi (fun k : Fin (N + 1) => u ^ k.val)
        (transcendental_powers_independent u hu (N + 1)) using 1
      funext t; simp only [v, map_mul, map_pow, he, Algebra.smul_def]; rw [mul_comm]
    have hv : LinearIndependent K v :=
      LinearIndependent.of_comp (φ.toLinearMap.comp (filteredCoordinateSpace I (D + N)).subtype) hli
    simpa only [Fintype.card_prod, Fintype.card_fin] using hv.fintype_card_le_finrank
  obtain ⟨N₀, c, hN₀⟩ := hdegree
  by_contra hbad
  let N := d * D + c.natAbs + N₀ + 1
  have heq := hN₀ (D + N) (by dsimp [N]; omega); push_cast at heq
  have hlo : (Fintype.card ι : ℤ) * (N + 1) ≤ (d : ℤ) * (D + N) + c := by rw [← heq]; exact_mod_cast hlow N
  have hmul : ((d : ℤ) + 1) * (N + 1) ≤ (Fintype.card ι : ℤ) * (N + 1) := by
    exact_mod_cast Nat.mul_le_mul_right (N + 1) (show d + 1 ≤ Fintype.card ι by omega)
  have := Int.le_natAbs (a := c)
  have : (N : ℤ) = d * D + c.natAbs + N₀ + 1 := by simp [N]
  nlinarith

end
end CCDN
