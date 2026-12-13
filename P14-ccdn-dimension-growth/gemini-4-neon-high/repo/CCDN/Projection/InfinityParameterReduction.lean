/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.RadialHomogeneousMap
public import Mathlib.RingTheory.Nullstellensatz
import CCDN.ForMathlib.MvPolynomial

/-! Vanishing only at the origin on the infinity section supplies balanced coordinate-power reductions. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def infinityCoordinateMap {K σ : Type*} [Field K] (I : Ideal (MvPolynomial σ K)) :
    MvPolynomial σ K →ₐ[K] projectiveCoordinateAlgebra I ⧸ projectiveInfinityIdeal I :=
  (Ideal.Quotient.mkₐ K (projectiveInfinityIdeal I)).comp (quotientRadialMap I)

def leadingInfinityIdeal {K σ : Type*} [Field K] (I : Ideal (MvPolynomial σ K)) :
    Ideal (MvPolynomial σ K) := RingHom.ker (infinityCoordinateMap I)

lemma leadingInfinityIdeal_component_mem {K σ : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) (f : MvPolynomial σ K) (hf : f ∈ leadingInfinityIdeal I) (n : ℕ) :
    (Ideal.Quotient.mk I) (homogeneousComponent (n + 1) f) ∈ filteredCoordinateSpace I n := by
  obtain ⟨g, hg⟩ := (Ideal.mem_span_singleton (α := projectiveCoordinateAlgebra I)).mp
    (Ideal.Quotient.eq_zero_iff_mem.mp hf)
  have he := congrArg (fun h : projectiveCoordinateAlgebra I =>
    (h : Polynomial (MvPolynomial σ K ⧸ I)).coeff (n + 1)) hg
  change ((quotientRadialMap I f : projectiveCoordinateAlgebra I) :
      Polynomial (MvPolynomial σ K ⧸ I)).coeff (n + 1) =
    (Polynomial.X * (g : Polynomial (MvPolynomial σ K ⧸ I))).coeff (n + 1) at he
  rw [quotientRadialMap_coeff, Polynomial.coeff_X_mul] at he
  exact he ▸ g.2 n

theorem exists_power_reductions_of_infinity_avoidance {K L σ : Type*}
    [Field K] [Field L] [Algebra K L] [IsAlgClosed L] [Fintype σ]
    (I : Ideal (MvPolynomial σ K)) (l : MvPolynomial σ K) (hl : l.IsHomogeneous 1)
    (hzero : ∀ z ∈ MvPolynomial.zeroLocus L (leadingInfinityIdeal I ⊔ Ideal.span {l}), z = 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ j : σ, ∃ r s : MvPolynomial σ K,
      r.totalDegree ≤ N - 1 ∧ s.totalDegree ≤ N - 1 ∧
      (Ideal.Quotient.mk I) (X j ^ N) = (Ideal.Quotient.mk I) r +
        (Ideal.Quotient.mk I) l * (Ideal.Quotient.mk I) s := by
  classical
  let J := leadingInfinityIdeal I ⊔ Ideal.span {l}
  have hp (j : σ) : ∃ m : ℕ, X j ^ m ∈ J := by
    have hm : X j ∈ vanishingIdeal K (MvPolynomial.zeroLocus L J) := fun z hz => by rw [hzero z hz]; simp
    rwa [vanishingIdeal_zeroLocus_eq_radical] at hm
  choose m hm using hp
  let n := Finset.univ.sup m
  refine ⟨n + 1, Nat.succ_pos _, fun j => ?_⟩
  have hpow : X j ^ (n + 1) ∈ J := by
    have hj : m j ≤ n + 1 := (Finset.le_sup (f := m) (Finset.mem_univ j)).trans (Nat.le_succ _)
    simpa only [← pow_add, Nat.sub_add_cancel hj] using J.mul_mem_left (X j ^ (n + 1 - m j)) (hm j)
  obtain ⟨g, hg, t, ht, he⟩ := Submodule.mem_sup.mp hpow
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp ht
  have hrel : X j ^ (n + 1) - l * s ∈ leadingInfinityIdeal I := by
    rw [← he, hs]; simpa only [add_sub_cancel_right] using hg
  have hcomp := leadingInfinityIdeal_component_mem I _ hrel n
  rw [map_sub, homogeneousComponent_eq_self (isHomogeneous_X_pow j (n + 1)),
    show n + 1 = 1 + n by omega, homogeneousComponent_mul_of_isHomogeneous_left hl] at hcomp
  obtain ⟨r, hr, heq⟩ := Submodule.mem_map.mp hcomp
  refine ⟨r, homogeneousComponent n s, (mem_restrictTotalDegree _ _ _).mp hr,
    (homogeneousComponent_isHomogeneous n s).totalDegree_le, ?_⟩
  change (Ideal.Quotient.mk I) r = (Ideal.Quotient.mk I) (X j ^ (1 + n) - l * homogeneousComponent n s) at heq
  rw [map_sub, map_mul] at heq; rw [show n + 1 = 1 + n by omega]
  exact eq_add_of_sub_eq heq.symm

end
end CCDN
