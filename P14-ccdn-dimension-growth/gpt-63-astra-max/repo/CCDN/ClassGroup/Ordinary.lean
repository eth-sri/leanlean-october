/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.ClassGroup.Lattice
public import CCDN.Plane.Counts
import CCDN.ClassGroup.OddDegreeNormCurveCount
import CCDN.ClassGroup.OddDegreeNormCurveBaseChange
import CCDN.ClassGroup.SquareNormCurveIrreducibility
import CCDN.Hypersurface.IntegerHyperplaneSlices
import CCDN.AuxiliaryPolynomial.PlaneAuxiliaryCount

/-! # Counting classes by integral translates

Suppose the balanced generator β generates a field of odd index. Count
pairs `(β,z)` with z a small natural number by `z - β`: the number of
possible differences is controlled by the lattice bound, and each fiber
lies on two irreducible plane curves. -/

@[expose] public section
namespace CCDN
noncomputable section
open NumberField NumberField.InfinitePlace Module IntermediateField
open scoped NumberField IntermediateField

variable (K : Type*) [Field K] [NumberField K]

private lemma bounded_infinite_places_norm_le (α : 𝓞 K) {B : ℝ}
    (hα : ∀ w : InfinitePlace K, w (α : K) ≤ B) :
    ((Algebra.norm ℤ α).natAbs : ℝ) ≤ B ^ Module.finrank ℚ K := by
  have he : (∏ w : InfinitePlace K, w (α : K) ^ mult w) =
      ((Algebra.norm ℤ α).natAbs : ℝ) := by
    rw [prod_eq_abs_norm, ← Algebra.coe_norm_int]
    simp
  rw [← he, ← sum_mult_eq (K := K), ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀
  · intro w _
    positivity
  · intro w _
    exact pow_le_pow_left₀ (apply_nonneg _ _) (hα w) _

private lemma norm_points (γ : 𝓞 K) {ε : ℤ} (hε : IsUnit ε) {n : ℕ}
    (hd : finrank ℚ K = n) (hn : 2 ≤ n) (hi : Odd (finrank ℚ⟮(γ : K)⟯ K))
    {T D : ℝ} (hT : 1 ≤ T) (hl : Real.log T + 1 ≤ 4 * D) :
    (count (zeroLocus (MvPolynomial.map (Int.castRingHom ℚ)
      (signedNormCurvePolynomial K γ ε))) (T^n) : ℝ) ≤
      4 * planeCurveConstant * n^4 * T * D^(1 - n%2) := by
  have hH := one_le_pow₀ hT (n := n)
  have hroot : (T ^ n) ^ (1 / (n:ℝ)) = T := by
    rw [one_div, Real.pow_rpow_inv_natCast (by positivity) (by omega)]
  have := planeCurveConstant_pos
  by_cases ho : Odd n
  · have h := signed_norm_curve_log_free_count K γ hε (by omega) (hd ▸ ho) hH
    rw [hd, hroot] at h
    rw [Nat.odd_iff.mp ho, Nat.sub_self, pow_zero, mul_one]
    apply h.trans
    change planeCurveConstant * (n:ℝ)^4 * T ≤ _
    nlinarith [show 0 ≤ planeCurveConstant * (n:ℝ)^4 * T by positivity]
  have hd' := signedNormCurvePolynomial_map_totalDegree K ℚ γ
    (show (ε : ℚ) ≠ 0 by exact_mod_cast hε.ne_zero) (by omega)
  have hir := rational_irreducible_of_charZero_map _
    (signedNormCurvePolynomial_absolute_irreducible_of_odd_subfield_index K γ hε.ne_zero hi)
  have h := count_rational_plane _ hir (by omega) hH
  rw [hd', hd, curveBound, hroot, Real.log_pow] at h
  rw [Nat.not_odd_iff.mp ho, Nat.sub_zero, pow_one]
  apply h.trans
  have ht : n * Real.log T + n ≤ n * (4 * D) := by
    nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)]
  convert mul_le_mul_of_nonneg_left ht (show 0 ≤ planeCurveConstant * (n:ℝ)^3 * T by positivity) using 1 <;> ring

/-- Count a finite set by a map with uniformly bounded fibers. -/
lemma count_by_fibers {I X : Type*} [DecidableEq X] (s : Finset I) (f : I → X)
    {B C : ℝ} (hi : ((s.image f).card : ℝ) ≤ B) (hc : 0 ≤ C)
    (h : ∀ x ∈ s.image f, ((s.filter fun i => f i = x).card : ℝ) ≤ C) :
    (s.card : ℝ) ≤ B * C := by
  rw [Finset.card_eq_sum_card_image f, Nat.cast_sum]
  apply (Finset.sum_le_card_nsmul _ _ C h).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hi hc

lemma ordinary_count {I : Type*} (s : Finset I) (β : I → 𝓞 K) (hb : Function.Injective β)
    (m : I → ℕ) (hm : ∀ i, (Algebra.norm ℤ (β i)).natAbs = m i ^ 2)
    {n : ℕ} (hd : finrank ℚ K = n) (hn : 3 ≤ n)
    (hβ : ∀ i, ∀ w : InfinitePlace K, w (β i : K) < 9 * |(discr K : ℝ)| ^ (1 / (n:ℝ)))
    (hi : ∀ i ∈ s, Odd (finrank ℚ⟮(β i : K)⟯ K)) :
    (s.card : ℝ) ≤ (latticeCost n * (8 * planeCurveConstant * n^4) / 3) *
      |(discr K : ℝ)| ^ (1 / 2 - 1 / (2 * (n:ℝ))) * (Real.log |(discr K : ℝ)|)^(1 - n%2) := by
  classical
  let D := |(discr K : ℝ)|
  let T := 3 * D ^ (1 / (2 * (n:ℝ)))
  have hD : 1 ≤ D := one_le_abs_discr K
  have hlog : 1 ≤ Real.log D := one_le_log_abs_discr K (by omega)
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hT : 1 ≤ T := by
    have := Real.one_le_rpow hD (by positivity : 0 ≤ 1 / (2 * (n:ℝ)))
    unfold T; linarith
  have hl : Real.log T + 1 ≤ 4 * Real.log D := by
    unfold T
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by positivity)]
    have hc : 1 / (2 * (n:ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    nlinarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
  have ht : T^2 = 9 * D ^ (1 / (n:ℝ)) := by
    rw [show T = 3 * _ from rfl, mul_pow, ← Real.rpow_mul_natCast (by positivity)]
    push_cast; ring_nf
  let S := s ×ˢ Finset.range ⌈T^2⌉₊
  let f (p : I × ℕ) := (p.2 : 𝓞 K) - β p.1
  have hz (p) (hp : p ∈ S) : (p.2 : ℝ) < T^2 :=
    Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_product.mp hp).2)
  have hbox : ((S.image f).card : ℝ) ≤ latticeCost n * Real.sqrt D := by
    rw [← hd]
    apply balanced_box_card
    intro γ hγ w
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hγ
    change w.val ((p.2 : K) - (β p.1 : K)) ≤ _
    rw [hd, sub_eq_add_neg]
    apply (w.val.add_le _ _).trans
    rw [AbsoluteValue.map_neg, show w.val (p.2 : K) = _ from w.map_natCast p.2]
    change _ + w (β p.1 : K) ≤ 18 * D ^ (1 / (n:ℝ))
    linarith [hz p hp, show w (β p.1 : K) < 9 * D ^ (1 / (n:ℝ)) from hβ p.1 w]
  let C := 8 * planeCurveConstant * (n:ℝ)^4 * T * (Real.log D)^(1 - n%2)
  have hC : 0 ≤ C := by have := planeCurveConstant_pos; unfold C; positivity
  have H : (S.card : ℝ) ≤ latticeCost n * Real.sqrt D * C := by
    apply count_by_fibers S f hbox hC
    intro γ hγ
    have ho : Odd (finrank ℚ⟮(γ : K)⟯ K) := by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hγ
      apply (hi p.1 (Finset.mem_product.mp hp).1).of_dvd_nat
      apply finrank_dvd_of_le_left
      apply adjoin_simple_le_iff.mpr
      have h := mem_adjoin_simple_self ℚ (f p : K)
      change (p.2 : K) - (β p.1 : K) ∈ ℚ⟮(f p : K)⟯ at h
      simpa only [sub_sub_cancel] using (ℚ⟮(f p : K)⟯).sub_mem (IntermediateField.natCast_mem _ p.2) h
    let Z ε := zeroLocus (MvPolynomial.map (Int.castRingHom ℚ) (signedNormCurvePolynomial K γ ε))
    have hp : ((S.filter fun p => f p = γ).card) ≤ count (Z 1 ∪ Z (-1)) (T^n) := by
      apply Finset.card_le_card_of_injOn (fun p : I × ℕ => ![(m p.1 : ℤ), (p.2 : ℤ)])
      · intro p hp
        obtain ⟨hS, he⟩ := Finset.mem_filter.mp hp
        have hx : algebraMap ℤ (𝓞 K) (p.2 : ℤ) - γ = β p.1 := by
          simp [← he, f, algebraMap_int_eq]
        have hy : InBox ![(m p.1 : ℤ), (p.2 : ℤ)] (T^n) := by
          intro j
          fin_cases j
          · change |((m p.1 : ℤ) : ℝ)| ≤ _
            rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
            apply (sq_le_sq₀ (by positivity) (by positivity)).mp
            rw [← Nat.cast_pow, ← hm, ← pow_mul, mul_comm n, pow_mul, ht, ← hd]
            exact bounded_infinite_places_norm_le K (β p.1) (fun w => (hd ▸ hβ p.1 w).le)
          change |((p.2 : ℤ) : ℝ)| ≤ _
          rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
          exact (hz p hS).le.trans (pow_le_pow_right₀ hT (by omega))
        rcases square_norm_yields_signedNormCurve_point K γ (p.2 : ℤ) (m p.1)
            (by rw [hx, hm]) with h | h
        · exact mem_integralPoints.mpr ⟨hy, Or.inl (mem_integralPoints.mp
            (mem_integer_zeros.mpr ⟨hy, h⟩)).2⟩
        · exact mem_integralPoints.mpr ⟨hy, Or.inr (mem_integralPoints.mp
            (mem_integer_zeros.mpr ⟨hy, h⟩)).2⟩
      intro p hp q hq h
      have he := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
      have hz' := Int.ofNat_inj.mp (show (p.2:ℤ) = q.2 from congrFun h 1)
      simp only [f, hz', sub_right_inj] at he
      exact Prod.ext (hb he) hz'
    apply (Nat.cast_le.mpr (hp.trans (count_union_le _ _ _))).trans
    have h := add_le_add (norm_points K γ isUnit_one hd (by omega) ho hT hl)
      (norm_points K γ (ε := -1) (by simp) hd (by omega) ho hT hl)
    rw [Nat.cast_add]
    exact h.trans_eq (by unfold C; ring)
  simp only [S, Finset.card_product, Finset.card_range, Nat.cast_mul] at H
  have H' := (mul_le_mul_of_nonneg_left (Nat.le_ceil (T^2)) (Nat.cast_nonneg s.card)).trans H
  apply (mul_le_mul_iff_left₀ (show 0 < T^2 by positivity)).mp
  apply H'.trans_eq
  change _ = _ * D ^ _ * (Real.log D)^_ * _
  rw [Real.rpow_sub (by positivity), ← Real.sqrt_eq_rpow]
  unfold C T; field_simp

end
end CCDN
