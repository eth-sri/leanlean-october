/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Plane.ScaledModelCoordinates
public import CCDN.Plane.ScaledPlaneCount
import CCDN.Algebra.HomogeneousSlice
import CCDN.AuxiliaryPolynomial.PlaneAuxiliaryCount
import CCDN.AuxiliaryPolynomial.PolynomialMapAuxiliary
import CCDN.Plane.ScaledModelPosition

/-! The unit-scaled model gives a coefficient-uniform 2/d fallback and a large-coefficient O(d^4) count. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Real

lemma PrimitiveIntegerPolynomial.scaledHomogenize_one {n : ℕ}
    {f : MvPolynomial (Fin n) ℤ} (hf : PrimitiveIntegerPolynomial f) (d : ℕ) :
    PrimitiveIntegerPolynomial (CCDN.scaledHomogenize d 1 f) := fun c hc =>
  hf c fun m => by simpa only [scaledHomogenize_coefficient, one_pow, one_mul] using hc (homogenizedExponent d m)

private lemma unscaled_positioned_points_card_le {M t : ℕ}
    (f : MvPolynomial (Fin 2) ℤ) (hprim : PrimitiveIntegerPolynomial f)
    (hir : Irreducible (MvPolynomial.map (Int.castRingHom ℚ) f))
    (a : Fin 2 → ℤ) (z : Fin t → Fin 2 → ℤ) (hinj : Function.Injective z)
    (hz : ∀ i, eval (z i) f = 0) (g : MvPolynomial (Fin 3) ℤ)
    (hg : IsPointAuxiliary (homogeneousTranslation ℤ a (scaledHomogenize f.totalDegree 1 f))
      g M (fun i j => eval (z i) (scaledModelCoordinates 1 a j))) :
    t ≤ f.totalDegree * M := by
  obtain ⟨g', hg', he, hnd'⟩ := scaledModelCoordinates_auxiliary_transport 1 a f g hg.isHomogeneous hg.not_dvd
  have hchart : affineChart 2 (scaledHomogenize f.totalDegree 1 f) = f := by
    change homogeneousSlice 2 1 (scaledHomogenize f.totalDegree 1 f) = f
    simp only [homogeneousSlice_scaledHomogenize 1 f le_rfl, one_pow, map_one, one_mul]
  exact plane_chart_points_card_le_auxiliary_degree (scaledHomogenize f.totalDegree 1 f) g'
    (scaledHomogenize_homogeneous _ _ le_rfl) (scaledHomogenize_ne_zero _ one_ne_zero fun h => hir.ne_zero (by simp [h]))
    hg' (hprim.scaledHomogenize_one _) (by rw [hchart]) (by rwa [hchart]) hnd' z hinj
    (by simpa only [hchart] using hz) (fun i => (he (z i)).trans (hg.eval_eq_zero i))

private theorem unscaled_plane_large_height_branch
    {F : Type*} [Field F] [CharZero F] [IsAlgClosed F] {t : ℕ}
    (f : MvPolynomial (Fin 2) ℤ) (hprim : PrimitiveIntegerPolynomial f)
    (hir : Irreducible (MvPolynomial.map (Int.castRingHom F) f)) (hd : 0 < f.totalDegree)
    (z : Fin t → Fin 2 → ℤ) (hinj : Function.Injective z) {B C H : ℝ}
    (hzB : IsBoxZeroFamily f B z) (hC : 0 ≤ C) (hcount : PlaneResidueCountBound C f.totalDegree f)
    (a : Fin 2 → ℤ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ f.totalDegree) (hH : 1 ≤ H)
    (hc : CoefficientHeightLE f H)
    (hhi : Real.log H ≤ Real.log |((MonomialOrder.lex.leadingCoeff
      (homogeneousTranslation ℤ a (scaledHomogenize f.totalDegree 1 f)) : ℤ) : ℝ)| + 14 * (f.totalDegree : ℝ) ^ 2)
    (hlarge : 4 * (f.totalDegree : ℝ) * Real.log (((f.totalDegree : ℝ) + 1) * B) ≤ Real.log H) :
    (t : ℝ) ≤ (34 + 8 * Real.exp (heightDeterminantError C + 20)) * (f.totalDegree : ℝ) ^ 4 := by
  obtain ⟨hB, hz, hbox⟩ := hzB
  let d := f.totalDegree; let R := ((d : ℝ) + 1) * B
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le (by linarith) hB
  have hf0 : f ≠ 0 := fun h => hir.ne_zero (by simp [h])
  let model := homogeneousTranslation ℤ a (scaledHomogenize d 1 f)
  have hm0 : model ≠ 0 := by simpa only [map_zero] using (homogeneousTranslation ℤ a).injective.ne (scaledHomogenize_ne_zero d one_ne_zero hf0)
  obtain ⟨M, hM, g, hg⟩ := polynomial_map_auxiliary_large_height_degree
    MonomialOrder.lex model (homogeneousTranslation_homogeneous a (scaledHomogenize_homogeneous _ _ le_rfl)) hm0 hd
    ⟨rfl, hir, hH, hc⟩ (scaledModelCoordinates 1 a) z hz
    ⟨hR, fun i => by rw [scaledModelCoordinates_model_eval, hz i, mul_zero],
      fun i j => scaledModelCoordinates_box hB (by norm_num) (by simpa using hB) a (z i) ha (hbox i) j⟩
    hC 14 (by norm_num) hlarge hhi hcount
  have htR : (t : ℝ) ≤ d * (M : ℝ) := by
    exact_mod_cast unscaled_positioned_points_card_le f hprim (rational_irreducible_of_charZero_map f hir) a z hinj hz g hg
  have ht' := htR.trans (mul_le_mul_of_nonneg_left hM hdR.le)
  rw [show heightDeterminantError C + 6 + 14 = heightDeterminantError C + 20 by ring] at ht'
  exact ht'.trans_eq (by ring)

theorem unscaled_plane_finite_count
    {F : Type*} [Field F] [CharZero F] [IsAlgClosed F] {t : ℕ}
    (f : MvPolynomial (Fin 2) ℤ) (hprim : PrimitiveIntegerPolynomial f)
    (hir : Irreducible (MvPolynomial.map (Int.castRingHom F) f)) (hd : 0 < f.totalDegree)
    (z : Fin t → Fin 2 → ℤ) (hinj : Function.Injective z) {B C : ℝ} (hzB : IsBoxZeroFamily f B z)
    (hC : 0 ≤ C) (hcount : PlaneResidueCountBound C f.totalDegree f) :
    (t : ℝ) ≤ max
      ((f.totalDegree : ℝ) * scaledPlaneAuxiliaryDegreeBound f.totalDegree C (((f.totalDegree : ℝ) + 1) * B) 1)
      ((34 + 8 * Real.exp (heightDeterminantError C + 20)) * (f.totalDegree : ℝ) ^ 4) := by
  obtain ⟨hB, hz, hbox⟩ := hzB
  let d := f.totalDegree; let R := ((d : ℝ) + 1) * B
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le (by linarith) hB
  have hf0 : f ≠ 0 := fun h => hir.ne_zero (by simp [h])
  obtain ⟨a, H, ha, hH, _, hc, hlo, hhi⟩ := exists_scaled_model_position f hf0 hd (h := 1) le_rfl
  by_cases hsmall : Real.log H ≤ 4 * d * Real.log R
  · let model := homogeneousTranslation ℤ a (scaledHomogenize d 1 f)
    have hm0 : model ≠ 0 := by simpa only [map_zero] using (homogeneousTranslation ℤ a).injective.ne (scaledHomogenize_ne_zero d one_ne_zero hf0)
    obtain ⟨M, hM, g, hg⟩ := polynomial_map_auxiliary_small_height_degree
      MonomialOrder.lex model (homogeneousTranslation_homogeneous a (scaledHomogenize_homogeneous _ _ le_rfl)) hm0 hd
      ⟨rfl, hir, hH, hc⟩ (scaledModelCoordinates 1 a) z hz
      ⟨hR, fun i => by rw [scaledModelCoordinates_model_eval, hz i, mul_zero],
        fun i j => scaledModelCoordinates_box hB (by norm_num) (by simpa using hB) a (z i) ha (hbox i) j⟩
      hC (hlo.trans hsmall) hcount
    have htR : (t : ℝ) ≤ d * (M : ℝ) := by
      exact_mod_cast unscaled_positioned_points_card_le f hprim (rational_irreducible_of_charZero_map f hir) a z hinj hz g hg
    have hL : 0 < |((MonomialOrder.lex.leadingCoeff model : ℤ) : ℝ)| :=
      abs_pos.mpr (Int.cast_ne_zero.mpr (MonomialOrder.lex.leadingCoeff_ne_zero_iff.mpr hm0))
    have hratio := scaled_positioned_height_ratio_le hd (h := 1) le_rfl (by simpa using hH) hL hhi
    simp only [Real.log_one, zero_div, add_zero, Real.one_rpow, div_one] at hratio
    have hterm := mul_le_mul_of_nonneg_left hratio
      (show 0 ≤ 2 * Real.exp (heightDeterminantError C + 23) * (d : ℝ) ^ 3 * R ^ (2 / (d : ℝ)) by positivity)
    have hMb : (M : ℝ) ≤ scaledPlaneAuxiliaryDegreeBound d C R 1 := by
      unfold scaledPlaneAuxiliaryDegreeBound
      simp only [Real.log_one, zero_div, add_zero, mul_one, Real.one_rpow, div_one]
      dsimp only [d] at hM hterm ⊢
      ring_nf at hM hterm ⊢; linarith only [hM, hterm]
    exact (htR.trans (mul_le_mul_of_nonneg_left hMb hdR.le)).trans (le_max_left _ _)
  · exact (unscaled_plane_large_height_branch f hprim hir hd z hinj ⟨hB, hz, hbox⟩ hC hcount
      a ha hH hc hhi (le_of_not_ge hsmall)).trans (le_max_right _ _)

theorem unscaled_plane_finite_count_large_coefficient
    {F : Type*} [Field F] [CharZero F] [IsAlgClosed F] {t : ℕ}
    (f : MvPolynomial (Fin 2) ℤ) (hprim : PrimitiveIntegerPolynomial f)
    (hir : Irreducible (MvPolynomial.map (Int.castRingHom F) f)) (hd : 0 < f.totalDegree)
    (z : Fin t → Fin 2 → ℤ) (hinj : Function.Injective z) {B C : ℝ} (hzB : IsBoxZeroFamily f B z)
    (hC : 0 ≤ C) (m : Fin 2 →₀ ℕ) (hm : f.coeff m ≠ 0)
    (hheight : 4 * (f.totalDegree : ℝ) * Real.log (((f.totalDegree : ℝ) + 1) * B) ≤ Real.log |(f.coeff m : ℝ)|)
    (hcount : PlaneResidueCountBound C f.totalDegree f) :
    (t : ℝ) ≤ (34 + 8 * Real.exp (heightDeterminantError C + 20)) * (f.totalDegree : ℝ) ^ 4 := by
  obtain ⟨a, H, ha, hH, _, hc, _, hhi⟩ :=
    exists_scaled_model_position f (fun h => hir.ne_zero (by simp [h])) hd (h := 1) le_rfl
  exact unscaled_plane_large_height_branch f hprim hir hd z hinj hzB hC hcount a ha hH hc hhi
    (hheight.trans (Real.log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr hm)) (hc m)))

end
end CCDN
