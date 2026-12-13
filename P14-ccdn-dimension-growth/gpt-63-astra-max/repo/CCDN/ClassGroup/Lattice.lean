/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.ClassGroup.BalancedGenerator
import CCDN.ClassGroup.EuclideanNumberFieldBasis
import CCDN.ClassGroup.Greedy
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Counting the algebraic integers in the balanced box

Truncate the successive minima at the discriminant root. Their product is
still large: either this is Hadamard's inequality, or multiplication paired
against a missing coordinate forces complementary minima to be large.
This avoids a second theorem of Minkowski and the need for a short integral basis. -/

@[expose] public section
namespace CCDN
noncomputable section
open Module NumberField
open scoped NumberField

variable (K : Type*) [Field K]

private lemma multiplication_permutation {ι : Type*} [Fintype ι] [Algebra ℚ K]
    (b : Basis ι ℚ K) (j : ι) :
    ∃ σ : Equiv.Perm ι, ∀ i, b.coord j (b (σ i) * b i) ≠ 0 := by
  classical
  let P := (LinearMap.mul ℚ K).compr₂ (b.coord j)
  have hP : P.Nondegenerate := by
    constructor <;> intro x h <;> by_contra hn <;>
      have e := h (b j / x)
    · change b.coord j (x * (b j / x)) = 0 at e
      simp [mul_div_cancel₀ _ hn] at e
    · change b.coord j (b j / x * x) = 0 at e
      simp [hn] at e
  by_contra! h
  apply (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hP
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  obtain ⟨i, hi⟩ := h σ
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by
    rw [LinearMap.BilinForm.toMatrix_apply]; exact hi), smul_zero]

variable [NumberField K]

/-- The constant for the balanced box. -/
def latticeCost (n : ℕ) : ℝ := ((2 * (n : ℝ) + 1) * (Real.sqrt n * 18))^n * 2^n

lemma latticeCost_pos (n : ℕ) (hn : 0 < n) : 0 < latticeCost n := by
  unfold latticeCost
  positivity

theorem balanced_box_card (s : Finset (𝓞 K))
    (hs : ∀ x ∈ s, ∀ w : InfinitePlace K, w (x : K) ≤
      18 * |(discr K : ℝ)| ^ (1 / (Module.finrank ℚ K : ℝ))) :
    (s.card : ℝ) ≤ latticeCost (Module.finrank ℚ K) * Real.sqrt |(discr K : ℝ)| := by
  classical
  let n := Module.finrank ℚ K
  let L := mixedEmbedding.euclidean.integerLattice K
  let D := |(discr K : ℝ)|
  let R := D ^ (1 / (n : ℝ))
  have hn : 0 < n := Module.finrank_pos
  have hD : 1 ≤ D := one_le_abs_discr K
  have hR : 1 ≤ R := Real.one_le_rpow hD (by positivity)
  have hpow : R ^ n = D := by unfold R; rw [one_div, Real.rpow_inv_natCast_pow (by positivity) hn.ne']
  obtain ⟨b, hb, hmin⟩ := greedy_basis L (mixedEmbedding.euclidean.finrank K)
  let a (i : Fin n) := min ‖b i‖ R
  have h1 i : 1 ≤ a i := le_min
    (one_le_euclidean_integerLattice_norm K (hb i) (b.ne_zero i)) hR
  have hm : Monotone a := fun i j hij => min_le_min_right _ (hmin i _ (hb j)
    (b.linearIndependent.notMem_span_image (not_lt_of_ge hij)))
  have hprod : (2:ℝ)⁻¹ ^ n * Real.sqrt D ≤ ∏ i, a i := by
    by_cases h : ∀ i, ‖b i‖ ≤ R
    · have hc := covolume_le_prod L b hb
      rw [euclidean_integerLattice_covolume] at hc
      simp only [a, min_eq_left (h _)]
      apply le_trans _ hc
      have hnr : InfinitePlace.nrComplexPlaces K ≤ n := by
        have := InfinitePlace.card_add_two_mul_card_eq_rank K
        unfold n; omega
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hnr) (Real.sqrt_nonneg _)
    push Not at h
    obtain ⟨j, hj⟩ := h
    obtain ⟨v, q, hq, he⟩ := exists_field_basis_of_euclidean_lattice_basis K b hb
    obtain ⟨σ, hσ⟩ := multiplication_permutation K q j
    have ht i : R ≤ a (σ i) * a i := by
      rw [min_mul_of_nonneg _ _ (by linarith [h1 i] : 0 ≤ a i)]
      apply le_min _ (le_mul_of_one_le_right (by positivity) (h1 i))
      rw [mul_min_of_nonneg _ _ (norm_nonneg _)]
      apply le_min _ (le_mul_of_one_le_left (by positivity) ((h1 _).trans (min_le_left _ _)))
      apply hj.le.trans
      rw [← he (σ i), ← he i]
      refine (hmin j _ ?_ ?_).trans (euclideanNumberFieldEmbedding_norm_mul_le K (q (σ i)) (q i))
      · simpa only [hq, RingOfIntegers.coe_eq_algebraMap, map_mul] using
          euclideanNumberFieldEmbedding_mem_integerLattice K (v (σ i) * v i)
      exact euclidean_notMem_basis_span_of_coordinate_ne_zero K b q he (hσ i) (by simp)
    have h := Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => (zero_le_one.trans hR)) (fun i _ => ht i)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib, Equiv.prod_comp,
      ← sq, hpow] at h
    apply le_trans (mul_le_of_le_one_left (Real.sqrt_nonneg _)
      (pow_le_one₀ (by norm_num) (by norm_num)))
    exact (Real.sqrt_le_left (Finset.prod_nonneg fun i _ => zero_le_one.trans (h1 i))).mpr h
  let e (x : 𝓞 K) := euclideanNumberFieldEmbedding K (x : K)
  have he : Function.Injective e := (euclideanNumberFieldEmbedding_injective K).comp
    RingOfIntegers.coe_injective
  have hu : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hb' (i : Fin n) : a i ≤ Real.sqrt n * (18 * R) :=
    (min_le_right _ _).trans (by nlinarith)
  have hs' : ∀ x ∈ s.image e, x ∈ L ∧ ‖x‖ ≤ Real.sqrt n * (18 * R) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨euclideanNumberFieldEmbedding_mem_integerLattice K y,
      euclideanNumberFieldEmbedding_norm_le K (by positivity) _ (hs y hy)⟩
  have H := greedy_grid_bound L hn b a (fun i => zero_lt_one.trans_le (h1 i)) hm
    (fun i x hx h => (min_le_left _ _).trans (hmin i x hx h)) _ hb' hs'
  rw [Finset.card_image_of_injective _ he, ← mul_assoc (Real.sqrt n), ← mul_assoc,
    mul_pow, hpow] at H
  have H' := (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg s.card)).trans H
  apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr (zero_lt_one.trans_le hD))).mp
  rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
  unfold latticeCost
  convert mul_le_mul_of_nonneg_right H' (show (0 : ℝ) ≤ 2^n by positivity) using 1
  · rw [inv_pow]; field_simp
  change _ * 2^n * D = _ * D * 2^n
  ring

end
end CCDN
