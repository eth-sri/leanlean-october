/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.HomogeneousHilbert
public import Mathlib.RingTheory.MvPolynomial.Ideal
import CCDN.ForMathlib.MvPolynomial
import CCDN.Hilbert.FilteredIntersection
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

lemma homogeneous_mem_origin_power {K σ : Type*} [CommRing K]
    {f : MvPolynomial σ K} {k : ℕ} (hf : f.IsHomogeneous k) :
    f ∈ idealOfVars σ K ^ k := by
  rw [mem_pow_idealOfVars_iff]; exact fun _ he => (hf.degree_eq_sum_deg_support he).le

lemma sub_homogeneousComponent_mem_origin_power {K σ : Type*} [CommRing K]
    {f : MvPolynomial σ K} {k : ℕ} (hf : f ∈ idealOfVars σ K ^ k) :
    f - homogeneousComponent k f ∈ idealOfVars σ K ^ (k + 1) := by
  rw [mem_pow_idealOfVars_iff'] at hf ⊢
  intro e he
  rw [coeff_sub, coeff_homogeneousComponent]
  by_cases hk : e.degree = k
  · simp [hk]
  · rw [ite_eq_right hk, sub_zero]; exact hf e (by omega)

def originTruncationIdeal {K σ : Type*} [Field K] (f : MvPolynomial σ K) (k : ℕ) :
    Ideal (MvPolynomial σ K) := Ideal.span {f} ⊔ idealOfVars σ K ^ (k + 1)

def originLayer {K σ : Type*} [Field K] (f : MvPolynomial σ K) (k : ℕ) :
    Submodule K (MvPolynomial σ K ⧸ originTruncationIdeal f k) :=
  ((idealOfVars σ K ^ k).restrictScalars K).map
    (Ideal.Quotient.mkₐ K (originTruncationIdeal f k)).toLinearMap

theorem originLayer_eq_homogeneousCoordinateSpace {K σ : Type*} [Field K]
    (f : MvPolynomial σ K) (k : ℕ) :
    originLayer f k = homogeneousCoordinateSpace (originTruncationIdeal f k) k := by
  ext x; constructor
  · rintro ⟨u, hu, rfl⟩
    refine Submodule.mem_map.mpr ⟨homogeneousComponent k u, homogeneousComponent_isHomogeneous k u, sub_eq_zero.mp ?_⟩
    rw [← map_sub]; refine Ideal.Quotient.eq_zero_iff_mem.mpr
      ((show idealOfVars σ K ^ (k + 1) ≤ originTruncationIdeal f k from le_sup_right) ?_)
    simpa only [neg_sub] using (idealOfVars σ K ^ (k + 1)).neg_mem (sub_homogeneousComponent_mem_origin_power hu)
  · rintro ⟨u, hu, rfl⟩; exact Submodule.mem_map.mpr ⟨u, homogeneous_mem_origin_power hu, rfl⟩

lemma initial_form_multiple_mem_truncation {K σ : Type*} [Field K]
    {f : MvPolynomial σ K} {μ k : ℕ} (hf : f ∈ idealOfVars σ K ^ μ) (hk : μ ≤ k)
    {u : MvPolynomial σ K} (hu : u.IsHomogeneous (k - μ)) :
    homogeneousComponent μ f * u ∈ originTruncationIdeal f k := by
  have hr := Ideal.mul_mem_mul (sub_homogeneousComponent_mem_origin_power hf) (homogeneous_mem_origin_power hu)
  rw [← pow_add, show μ + 1 + (k - μ) = k + 1 by omega] at hr
  convert (originTruncationIdeal f k).sub_mem
    ((show Ideal.span {f} ≤ originTruncationIdeal f k from le_sup_left) (Ideal.mem_span_singleton.mpr (dvd_mul_right f u)))
    ((show idealOfVars σ K ^ (k + 1) ≤ originTruncationIdeal f k from le_sup_right) hr) using 1
  ring

theorem originLayer_hilbert_bound {K : Type*} [Field K] {n μ k : ℕ}
    (f : MvPolynomial (Fin (n + 1)) K)
    (hf : f ∈ idealOfVars (Fin (n + 1)) K ^ μ)
    (hμ : homogeneousComponent μ f ≠ 0) (hk : μ ≤ k) :
    Module.finrank K (originLayer f k) + (n + (k - μ)).choose (k - μ) ≤
      (n + k).choose k := by
  let V := homogeneousSubmodule (Fin (n + 1)) K k
  let U := homogeneousMultiples (homogeneousComponent μ f) μ k
  let φ := (Ideal.Quotient.mkₐ K (originTruncationIdeal f k)).toLinearMap
  let _ : Module.Finite K V := Module.Finite.of_fg (homogeneousSubmodule_fg _ _ _)
  have h := finrank_map_add_kernel_subspace_le φ V U
    (fun _ ⟨u, hu, he⟩ => he ▸ by
      change (homogeneousComponent μ f * u).IsHomogeneous k
      simpa only [Nat.add_sub_of_le hk] using (homogeneousComponent_isHomogeneous μ f).mul hu)
    (fun _ ⟨u, hu, he⟩ => he ▸ Ideal.Quotient.eq_zero_iff_mem.mpr (initial_form_multiple_mem_truncation hf hk hu))
  rw [homogeneousMultiples_finrank _ hμ, finrank_homogeneousSubmodule_fin, finrank_homogeneousSubmodule_fin] at h
  rwa [originLayer_eq_homogeneousCoordinateSpace]

instance originLayer_finite {K σ : Type*} [Field K] [Finite σ]
    (f : MvPolynomial σ K) (k : ℕ) : Module.Finite K (originLayer f k) := by
  rw [originLayer_eq_homogeneousCoordinateSpace]
  let _ : Module.Finite K (homogeneousSubmodule σ K k) := Module.Finite.of_fg (homogeneousSubmodule_fg _ _ _)
  unfold homogeneousCoordinateSpace; infer_instance

lemma originLayer_finrank_le {K : Type*} [Field K] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) K) (k : ℕ) :
    Module.finrank K (originLayer f k) ≤ (n + k).choose k := by
  rw [originLayer_eq_homogeneousCoordinateSpace]
  let _ : Module.Finite K (homogeneousSubmodule (Fin (n + 1)) K k) := Module.Finite.of_fg (homogeneousSubmodule_fg _ _ _)
  exact (Submodule.finrank_map_le _ _).trans_eq (finrank_homogeneousSubmodule_fin n k)

theorem plane_originLayer_finrank_le_multiplicity {K : Type*} [Field K]
    {μ k : ℕ} (f : MvPolynomial (Fin 2) K)
    (hf : f ∈ idealOfVars (Fin 2) K ^ μ) (hμ : homogeneousComponent μ f ≠ 0) :
    Module.finrank K (originLayer f k) ≤ μ := by
  by_cases hk : μ ≤ k
  · have h := originLayer_hilbert_bound (n := 1) f hf hμ hk
    simp only [Nat.add_comm 1, Nat.choose_succ_self_right] at h
    change Module.finrank K (originLayer f k) + (k - μ + 1) ≤ k + 1 at h; omega
  · have h := originLayer_finrank_le (n := 1) f k
    simp only [Nat.add_comm 1, Nat.choose_succ_self_right] at h
    change Module.finrank K (originLayer f k) ≤ k + 1 at h; omega

end
end CCDN
