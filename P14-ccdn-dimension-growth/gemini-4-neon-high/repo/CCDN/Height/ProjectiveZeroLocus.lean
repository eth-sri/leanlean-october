/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Height.ProjectivePrimitive
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Homogeneous zero loci on rational projective space and their integer representatives. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

lemma homogeneous_eval_smul {K σ : Type*} [CommSemiring K]
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) (a : K) (v : σ → K) :
    eval (a • v) f = a ^ d * eval v f := by
  classical
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  simp only [map_sum, eval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : m.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact hf (mem_support_iff.mp hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  change f.coeff m * (a ^ m.degree * _) = _; rw [hd]; ring

lemma homogeneous_eval_zero_iff_smul {K σ : Type*} [Field K]
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) {a : K} (ha : a ≠ 0) (v : σ → K) :
    eval (a • v) f = 0 ↔ eval v f = 0 := by
  rw [homogeneous_eval_smul hf, mul_eq_zero]; simp [pow_ne_zero _ ha]

lemma homogeneous_eval_zero_iff_projective_eq {K : Type*} [Field K] {n d : ℕ}
    {f : MvPolynomial (Fin (n + 1)) K} (hf : f.IsHomogeneous d)
    {v w : Fin (n + 1) → K} (hv : v ≠ 0) (hw : w ≠ 0)
    (he : Projectivization.mk K v hv = Projectivization.mk K w hw) :
    eval v f = 0 ↔ eval w f = 0 := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff K v w hv hw).mp he
  exact ha ▸ homogeneous_eval_zero_iff_smul hf a.ne_zero w

def projectiveZeroLocus {K : Type*} [Field K] {n : ℕ} (f : MvPolynomial (Fin (n + 1)) K) :
    Set (Projectivization K (Fin (n + 1) → K)) := {x | eval x.rep f = 0}

lemma mem_projectiveZeroLocus_mk {K : Type*} [Field K] {n d : ℕ}
    {f : MvPolynomial (Fin (n + 1)) K} (hf : f.IsHomogeneous d)
    (v : Fin (n + 1) → K) (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ projectiveZeroLocus f ↔ eval v f = 0 :=
  homogeneous_eval_zero_iff_projective_eq hf (Projectivization.mk K v hv).rep_nonzero hv (Projectivization.mk K v hv).mk_rep

lemma mem_projectiveZeroLocus_primitive {n d : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℚ} (hf : f.IsHomogeneous d) (x : ProjectivePoint n) :
    x ∈ projectiveZeroLocus f ↔ eval (rationalPoint (primitiveProjectiveRep x)) f = 0 := by
  have h := mem_projectiveZeroLocus_mk hf (rationalPoint (primitiveProjectiveRep x))
    (rationalPoint_ne_zero (primitiveProjectiveRep_ne_zero x))
  rwa [primitiveProjectiveRep_mk] at h

lemma mem_integer_projectiveZeroLocus {n d : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℤ} (hf : f.IsHomogeneous d) (x : ProjectivePoint n) :
    x ∈ projectiveZeroLocus (map (Int.castRingHom ℚ) f) ↔ eval (primitiveProjectiveRep x) f = 0 := by
  rw [mem_projectiveZeroLocus_primitive (hf.map _)]
  change eval ((Int.castRingHom ℚ) ∘ primitiveProjectiveRep x) (map (Int.castRingHom ℚ) f) = 0 ↔ _
  rw [← map_eval]; exact Int.cast_eq_zero

theorem projective_zero_count_le_of_family_bound {n d : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℤ) (hf : f.IsHomogeneous d) (B R : ℝ)
    (hbound : ∀ (t : ℕ) (z : Fin t → IntPoint (n + 1)) (hz : ∀ i, z i ≠ 0),
      Function.Injective (fun i => Projectivization.mk ℚ (rationalPoint (z i)) (rationalPoint_ne_zero (hz i))) →
      (∀ i, Finset.univ.gcd (z i) = 1) → (∀ i, eval (z i) f = 0) →
      (∀ i, InBox (z i) B) → (t : ℝ) ≤ R) :
    (projectiveCount (projectiveZeroLocus (map (Int.castRingHom ℚ) f)) B : ℝ) ≤ R := by
  classical
  let S := projectivePoints (projectiveZeroLocus (map (Int.castRingHom ℚ) f)) B
  let e := (Fintype.equivFin S).symm
  let z : Fin (Fintype.card S) → IntPoint (n + 1) := fun i => primitiveProjectiveRep (e i).1
  have hz (i) : z i ≠ 0 := primitiveProjectiveRep_ne_zero _
  have h := hbound _ z hz
    (by simp_rw [show ∀ i, Projectivization.mk ℚ (rationalPoint (z i)) (rationalPoint_ne_zero (hz i)) = (e i).1 from
      fun _ => primitiveProjectiveRep_mk _]; exact Subtype.val_injective.comp e.injective)
    (fun _ => primitiveProjectiveRep_gcd _)
    (fun i => (mem_integer_projectiveZeroLocus hf _).mp (mem_projectivePoints.mp (e i).2).2)
    (fun i j => (primitiveProjectiveRep_bound _ j).trans (mem_projectivePoints.mp (e i).2).1)
  simpa only [Fintype.card_coe, S, projectiveCount] using h

end
end CCDN
