/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.FilteredPrimeDecomposition

/-! Separating prime components makes their filtered dimensions additive up to a degree shift. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem minimalPrimeComponents_filtered_rank_lower {K σ : Type*} [Field K] [Finite σ]
    (I : Ideal (MvPolynomial σ K)) :
    ∃ D : ℕ, ∀ N : ℕ,
      (∑ P : minimalPrimeComponents I, Module.finrank K (filteredCoordinateSpace P.1 N)) ≤
        Module.finrank K (filteredCoordinateSpace I (D + N)) := by
  classical
  let P : minimalPrimeComponents I → Ideal (MvPolynomial σ K) := Subtype.val
  have hprime (i) : (P i).IsPrime := minimalPrimeComponents_isPrime i.2
  have hIP (i) : I ≤ P i := le_minimalPrimeComponents i.2
  obtain ⟨a, ha, hsep⟩ := exists_prime_component_separators P hprime fun p q h =>
    Subtype.ext (minimalPrimeComponents_eq_of_le p.2 q.2 h)
  let D := Finset.univ.sup fun i => (a i).totalDegree
  refine ⟨D, fun N => ?_⟩
  choose v hvdeg hvlin using fun i => exists_filtered_polynomial_basis (P i) N
  let κ (i) := Fin (Module.finrank K (filteredCoordinateSpace (P i) N))
  let φ (i) : (MvPolynomial σ K ⧸ I) →ₐ[K] (MvPolynomial σ K ⧸ P i) :=
    Ideal.Quotient.liftₐ I (Ideal.Quotient.mkₐ K (P i)) fun _ hp =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (hIP i hp)
  have hlin : LinearIndependent K (fun t : Sigma κ => (Ideal.Quotient.mkₐ K I) (a t.1 * v t.1 t.2)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc t
    have : (P t.1).IsPrime := hprime t.1
    have hφ (p : MvPolynomial σ K) : φ t.1 ((Ideal.Quotient.mkₐ K I) p) = (Ideal.Quotient.mkₐ K (P t.1)) p := rfl
    have he := congrArg (φ t.1) hc
    simp only [map_sum, map_smul, hφ, map_mul, map_zero, Fintype.sum_sigma] at he
    rw [Finset.sum_eq_single t.1 (fun j _ hji => by
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr (hsep j t.1 hji)]) (by simp)] at he
    have he' : (Ideal.Quotient.mkₐ K (P t.1)) (a t.1) *
        (∑ k, c ⟨t.1, k⟩ • (Ideal.Quotient.mkₐ K (P t.1)) (v t.1 k)) = 0 := by
      simpa only [Finset.mul_sum, mul_smul_comm] using he
    have hsum := (mul_eq_zero.mp he').resolve_left fun h => ha t.1 (Ideal.Quotient.eq_zero_iff_mem.mp h)
    exact Fintype.linearIndependent_iff.mp (hvlin t.1) (fun k => c ⟨t.1, k⟩) hsum t.2
  let w : Sigma κ → filteredCoordinateSpace I (D + N) := fun t =>
    ⟨(Ideal.Quotient.mkₐ K I) (a t.1 * v t.1 t.2), Submodule.mem_map.mpr ⟨_, by
      rw [mem_restrictTotalDegree]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add
        (Finset.le_sup (f := fun i => (a i).totalDegree) (Finset.mem_univ t.1)) (hvdeg t.1 t.2)), rfl⟩⟩
  have hw : LinearIndependent K w :=
    LinearIndependent.of_comp (filteredCoordinateSpace I (D + N)).subtype hlin
  simpa only [Fintype.card_sigma, Fintype.card_fin, κ] using hw.fintype_card_le_finrank

end
end CCDN
