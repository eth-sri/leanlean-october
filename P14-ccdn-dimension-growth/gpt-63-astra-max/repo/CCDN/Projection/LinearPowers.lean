/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.ScaledHomogenization
public import CCDN.Hilbert.AffineCurveDegree
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A reduction of the linear span gives a bound for *every* filtered piece.
If a relation of degree d misses the direction b at infinity, products of d
linear functions reduce to products in which at least one factor comes from
the projection along b. This avoids constructing a projective closure. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Submodule
open scoped Pointwise

variable {A : Type*} [CommRing A] [Algebra ℚ A] {n r : ℕ}

lemma power_span_eq {σ : Type*} (x : σ → A) (D : ℕ) :
    span ℚ (Set.range x) ^ D = (homogeneousSubmodule σ ℚ D).map (aeval x).toLinearMap := by
  rw [← homogeneousSubmodule_one_pow, Submodule.map_pow, homogeneousSubmodule_one_eq_span_X,
    map_span, ← Set.range_comp]
  simp [Function.comp_def]

abbrev generators (ψ : CoordinatePolynomial n →ₐ[ℚ] A) :=
  span ℚ (Set.range (Fin.cons (1 : A) fun i => ψ (X i)))

lemma power_generators (ψ : CoordinatePolynomial n →ₐ[ℚ] A) (N : ℕ) :
    generators ψ ^ N = (restrictTotalDegree (Fin n) ℚ N).map ψ.toLinearMap := by
  have he : aeval (Fin.cons (1 : A) fun i => ψ (X i)) = ψ.comp (aeval (Fin.cons 1 X)) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [generators, power_span_eq, he]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨affineChart n p, (mem_restrictTotalDegree ..).mpr
      ((affineChart_totalDegree_le _).trans (IsHomogeneous.totalDegree_le hp)), rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨scaledHomogenize N 1 p,
      scaledHomogenize_homogeneous 1 p ((mem_restrictTotalDegree ..).mp hp), ?_⟩
    change ψ (affineChart n _) = ψ p
    rw [affineChart_scaledHomogenize_one]

lemma power_generators_rank (ψ : CoordinatePolynomial n →ₐ[ℚ] A) (N : ℕ) :
    Module.finrank ℚ (generators ψ ^ N : Submodule ℚ A) =
      Module.finrank ℚ (filteredCoordinateSpace (RingHom.ker ψ) N) := by
  rw [power_generators, (Submodule.equivMapOfInjective (Ideal.kerLiftAlg ψ).toLinearMap
    (Ideal.kerLiftAlg_injective ψ) _).finrank_eq, filteredCoordinateSpace, ← Submodule.map_comp]
  rfl

private lemma power_relation {σ : Type*} (x : σ → A) (b : σ → ℚ) (z : A)
    (U : Submodule ℚ A) (h : ∀ i, x i - b i • z ∈ U)
    (hz : z ∈ span ℚ (Set.range x)) {D : ℕ} {p : MvPolynomial σ ℚ}
    (hp : p.IsHomogeneous (D + 1)) :
    aeval x p - eval b p • z ^ (D + 1) ∈ U * span ℚ (Set.range x) ^ D := by
  let V := span ℚ (Set.range x)
  change p ∈ homogeneousSubmodule σ ℚ (D+1) at hp
  rw [← homogeneousSubmodule_one_pow, homogeneousSubmodule_one_eq_span_X, span_pow] at hp
  rw [← aeval_eq_eval]
  induction hp using Submodule.span_induction with
  | zero => simp
  | add f g _ _ hf hg =>
    rw [map_add, map_add, add_smul, add_sub_add_comm]
    exact add_mem hf hg
  | smul c f _ hf =>
    rw [map_smul, map_smul, smul_assoc, ← smul_sub]
    exact Submodule.smul_mem _ _ hf
  | mem p hp =>
    induction D generalizing p with
    | zero =>
      simp only [Nat.zero_add, _root_.pow_one, Set.mem_range] at hp
      obtain ⟨i, rfl⟩ := hp
      simpa using h i
    | succ k ih =>
      rw [pow_succ] at hp
      obtain ⟨f, hf, _, ⟨i, rfl⟩, rfl⟩ := Set.mem_mul.mp hp
      have ha := mul_mem_mul (ih f hf) (show x i ∈ V from subset_span ⟨i, rfl⟩)
      rw [mul_assoc, ← pow_succ] at ha
      have hb := mul_mem_mul (h i) ((V ^ (k + 1)).smul_mem (aeval b f) (V.pow_mem_pow hz _))
      rw [map_mul, map_mul, aeval_X, aeval_X, _root_.pow_succ z]
      convert add_mem ha hb using 1
      simp only [Algebra.smul_def, map_mul]
      ring

lemma power_reduction {σ : Type*} {x : σ → A} (b : σ → ℚ) (z : A)
    (U : Submodule ℚ A) (h : ∀ i, x i - b i • z ∈ U)
    (hz : z ∈ span ℚ (Set.range x)) {D : ℕ} {p : MvPolynomial σ ℚ}
    (hp : p.IsHomogeneous (D + 1)) (hzero : aeval x p = 0) (hb : eval b p ≠ 0) :
    span ℚ (Set.range x) ^ (D + 1) ≤ U * span ℚ (Set.range x) ^ D := by
  have hh := power_relation x b z U h hz hp
  rw [hzero, zero_sub, neg_mem_iff, smul_mem_iff _ hb] at hh
  rw [power_span_eq]
  rintro _ ⟨f, hf, rfl⟩
  exact (sub_mem_iff_left _ (Submodule.smul_mem _ _ hh)).mp (power_relation x b z U h hz hf)

lemma power_iterate {V U : Submodule ℚ A} {D : ℕ} (hone : 1 ≤ V)
    (h : V ^ (D + 1) ≤ U * V ^ D) (t : ℕ) : V ^ t ≤ U ^ t * V ^ D := by
  apply (pow_le_pow_right' hone (Nat.le_add_left t D)).trans
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, pow_succ, pow_succ U]
    exact (mul_le_mul' ih (le_refl V)).trans (by rw [mul_assoc, mul_assoc]; exact mul_le_mul' le_rfl h)

lemma generators_one (ψ : CoordinatePolynomial n →ₐ[ℚ] A) : 1 ≤ generators ψ :=
  Submodule.one_le.mpr (subset_span ⟨0, rfl⟩)

lemma generator_mem (ψ : CoordinatePolynomial n →ₐ[ℚ] A) (i) : ψ (X i) ∈ generators ψ :=
  subset_span ⟨Fin.succ i, rfl⟩

lemma generators_mono {ψ : CoordinatePolynomial n →ₐ[ℚ] A} {U : Submodule ℚ A} (h : 1 ≤ U)
    (h' : ∀ i, ψ (X i) ∈ U) : generators ψ ≤ U := by
  apply span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact Fin.cases (motive := fun j => (Fin.cons (1:A) (fun i => ψ (X i)) : Fin (n+1) → A) j ∈ U)
    (one_le.mp h) h' i

lemma filtered_pow (I : Ideal (CoordinatePolynomial n)) (t : ℕ) :
    filteredCoordinateSpace I t = generators (Ideal.Quotient.mkₐ ℚ I) ^ t :=
  (power_generators _ _).symm

lemma rank_product_bound {M P Q : Submodule ℚ A} [Module.Finite ℚ P] [Module.Finite ℚ Q]
    (h : M ≤ P * Q) :
    Module.finrank ℚ M ≤ Module.finrank ℚ P * Module.finrank ℚ Q := by
  have aux (P : Submodule ℚ A) [Module.Finite ℚ P] :
      ∃ b : Fin (Module.finrank ℚ P) → A, span ℚ (Set.range b) = P := by
    refine ⟨P.subtype ∘ Module.finBasis ℚ P, ?_⟩
    rw [Set.range_comp, ← map_span, Module.Basis.span_eq, Submodule.map_top, range_subtype]
  obtain ⟨b, hb⟩ := aux P
  obtain ⟨c, hc⟩ := aux Q
  have := (fg_iff_finiteDimensional (P * Q)).mp (((fg_iff_finiteDimensional P).mpr inferInstance).mul
    ((fg_iff_finiteDimensional Q).mpr inferInstance))
  refine (finrank_mono h).trans ?_
  conv_lhs => rw [← hb, ← hc, span_mul_span]
  change Module.finrank ℚ (span ℚ (Set.image2 (· * ·) (Set.range b) (Set.range c))) ≤ _
  rw [Set.image2_range]
  exact (finrank_range_le_card _).trans (by simp)

end
end CCDN
