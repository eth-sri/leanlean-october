/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.FilteredIntersection

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

lemma filteredCoordinateSpace_mono {K σ : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) {m n : ℕ} (hmn : m ≤ n) :
    filteredCoordinateSpace I m ≤ filteredCoordinateSpace I n :=
  Submodule.map_mono fun _ hf => (mem_restrictTotalDegree _ _ _).mpr (((mem_restrictTotalDegree _ _ _).mp hf).trans hmn)

lemma filteredCoordinateSpace_mul_mem {K σ : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) {m n : ℕ} {x y : MvPolynomial σ K ⧸ I}
    (hx : x ∈ filteredCoordinateSpace I m) (hy : y ∈ filteredCoordinateSpace I n) :
    x * y ∈ filteredCoordinateSpace I (m + n) := by
  obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hy
  exact ⟨f * g, (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul _ _).trans
    (Nat.add_le_add ((mem_restrictTotalDegree _ _ _).mp hf) ((mem_restrictTotalDegree _ _ _).mp hg))), by simp⟩

lemma large_exponent_of_degree {σ : Type*} [Fintype σ]
    (e : σ →₀ ℕ) (N : ℕ) (hpos : 0 < e.degree) (he : Fintype.card σ * N ≤ e.degree) : ∃ j, N ≤ e j := by
  classical
  by_contra! hn
  have hs := Finsupp.degree_eq_sum e
  have hnon : (Finset.univ : Finset σ).Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hs; omega
  have hlt := Finset.sum_lt_sum_of_nonempty hnon (fun j _ => hn j)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt; omega

theorem eventual_generation_of_power_reductions {K σ : Type*} [Field K] [Fintype σ]
    (I : Ideal (MvPolynomial σ K)) (l : MvPolynomial σ K) (hl : l.totalDegree ≤ 1)
    (N : ℕ) (hN : 0 < N)
    (hpow : ∀ j : σ, ∃ r s : MvPolynomial σ K, r.totalDegree ≤ N - 1 ∧ s.totalDegree ≤ N - 1 ∧
      (Ideal.Quotient.mk I) (X j ^ N) = (Ideal.Quotient.mk I) r + (Ideal.Quotient.mk I) l * (Ideal.Quotient.mk I) s) :
    ∀ n ≥ Fintype.card σ * N, filteredCoordinateSpace I (n + 1) =
      filteredCoordinateSpace I n ⊔ (filteredCoordinateSpace I n).map (LinearMap.mulLeft K ((Ideal.Quotient.mk I) l)) := by
  classical
  intro n hn
  have hlmem : (Ideal.Quotient.mk I) l ∈ filteredCoordinateSpace I 1 := ⟨l, (mem_restrictTotalDegree _ _ _).mpr hl, rfl⟩
  refine le_antisymm (fun _ ⟨f, hf, hfx⟩ => ?_) (sup_le (filteredCoordinateSpace_mono I (by omega))
    fun _ ⟨y, hy, hxy⟩ => hxy ▸ by simpa only [LinearMap.mulLeft_apply, Nat.add_comm] using filteredCoordinateSpace_mul_mem I hlmem hy)
  rw [← hfx]; change (Ideal.Quotient.mk I) f ∈ _
  rw [← f.support_sum_monomial_coeff, map_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  have hed : e.degree ≤ n + 1 := (Finset.le_sup he).trans ((mem_restrictTotalDegree _ _ _).mp hf)
  by_cases hsmall : e.degree ≤ n
  · exact Submodule.mem_sup_left ⟨monomial e (f.coeff e), (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_monomial_le e _).trans hsmall), rfl⟩
  obtain ⟨j, hj⟩ := large_exponent_of_degree e N (by omega) (by omega)
  obtain ⟨r, s, hr, hs, hrel⟩ := hpow j
  let u := e - Finsupp.single j N
  have hu : u + Finsupp.single j N = e := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hj)
  have hud : u.degree + N = e.degree := by simpa only [map_add, Finsupp.degree_single] using congrArg Finsupp.degree hu
  have hm : monomial e (f.coeff e) = monomial u (f.coeff e) * X j ^ N := by rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, hu]
  have hmul_le (p : MvPolynomial σ K) (hp : p.totalDegree ≤ N - 1) : (monomial u (f.coeff e) * p).totalDegree ≤ n :=
    (totalDegree_mul _ _).trans (by have : (monomial u (f.coeff e)).totalDegree ≤ u.degree := totalDegree_monomial_le u _; omega)
  rw [hm, map_mul, hrel, mul_add]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left ⟨monomial u (f.coeff e) * r, (mem_restrictTotalDegree _ _ _).mpr (hmul_le r hr), by simp⟩)
    (Submodule.mem_sup_right ⟨(Ideal.Quotient.mk I) (monomial u (f.coeff e) * s),
      ⟨monomial u (f.coeff e) * s, (mem_restrictTotalDegree _ _ _).mpr (hmul_le s hs), rfl⟩,
      by simp only [LinearMap.mulLeft_apply, map_mul]; ring⟩)

end
end CCDN
