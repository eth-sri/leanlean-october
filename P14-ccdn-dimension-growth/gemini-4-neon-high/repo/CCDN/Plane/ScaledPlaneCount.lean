/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Determinant.HeightDeterminant
public import CCDN.Height.CountingHypotheses
public import CCDN.Height.PrimitiveIntegerPolynomial
import CCDN.AuxiliaryPolynomial.PlaneAuxiliaryCount
import CCDN.AuxiliaryPolynomial.PolynomialMapAuxiliary
import CCDN.Plane.ScaledModelCoordinates
import CCDN.Plane.ScaledModelPosition

/-! A prime-scaled plane point bound with arbitrary coefficient height eliminated. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Real

def scaledPlaneAuxiliaryDegreeBound (d : ℕ) (C R p : ℝ) : ℝ :=
  d + Real.log R + 2 * Real.exp (heightDeterminantError C + 23) * Real.exp 14 *
    (d : ℝ) ^ 3 * (1 + Real.log p / d) * R ^ (2 / (d : ℝ)) / p ^ (1 / (d : ℝ)) + 2

theorem scaled_plane_finite_count
    {F : Type*} [Field F] [CharZero F] [IsAlgClosed F] {t : ℕ}
    (f : MvPolynomial (Fin 2) ℤ) (hprim : PrimitiveIntegerPolynomial f)
    (hir : Irreducible (MvPolynomial.map (Int.castRingHom F) f))
    (hd : 0 < f.totalDegree) {p : ℕ} (hp : p.Prime) (hp0 : ¬ (p : ℤ) ∣ f.coeff 0)
    (z : Fin t → Fin 2 → ℤ) (hinj : Function.Injective z)
    {B C : ℝ} (hzB : IsBoxZeroFamily f B z) (hpB : (p : ℝ) ≤ B) (hC : 0 ≤ C)
    (hcount : PlaneResidueCountBound C f.totalDegree f) :
    (t : ℝ) ≤ max
      ((f.totalDegree : ℝ) * scaledPlaneAuxiliaryDegreeBound f.totalDegree C (((f.totalDegree : ℝ) + 1) * B) p)
      ((34 + 8 * Real.exp (heightDeterminantError C + 20)) * (f.totalDegree : ℝ) ^ 4) := by
  obtain ⟨hB, hz, hbox⟩ := hzB
  let d := f.totalDegree; let R := ((d : ℝ) + 1) * B
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le (by linarith) hB
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hf0 : f ≠ 0 := fun h => hir.ne_zero (by simp [h])
  obtain ⟨a, H, ha, hH, hpH, hc, hlo, hhi⟩ := exists_scaled_model_position f hf0 hd hp1
  let model := homogeneousTranslation ℤ a (scaledHomogenize d (p : ℤ) f)
  have hmhom : model.IsHomogeneous d := homogeneousTranslation_homogeneous a (scaledHomogenize_homogeneous _ _ le_rfl)
  have hm0 : model ≠ 0 := by
    simpa only [map_zero] using (homogeneousTranslation ℤ a).injective.ne
      (scaledHomogenize_ne_zero d (by exact_mod_cast hp.ne_zero) hf0)
  let τ := scaledModelCoordinates (p : ℤ) a
  have hfam : IsBoxZeroFamily model R (fun i j => eval (z i) (τ j)) :=
    ⟨hR, fun i => by rw [scaledModelCoordinates_model_eval, hz i, mul_zero],
      fun i j => scaledModelCoordinates_box hB (by positivity) (by exact_mod_cast hpB) a (z i) ha (hbox i) j⟩
  have hirq := rational_irreducible_of_charZero_map f hir
  by_cases hsmall : Real.log H ≤ 4 * d * Real.log R
  · obtain ⟨M, hM, g, hg⟩ := polynomial_map_auxiliary_small_height_degree
      MonomialOrder.lex model hmhom hm0 hd ⟨rfl, hir, hH, hc⟩ τ z hz hfam hC (hlo.trans hsmall) hcount
    have htR : (t : ℝ) ≤ d * (M : ℝ) := by exact_mod_cast scaled_positioned_points_card_le f hprim hirq hp hp0 a z hinj hz g hg
    have hL : 0 < |((MonomialOrder.lex.leadingCoeff model : ℤ) : ℝ)| :=
      abs_pos.mpr (Int.cast_ne_zero.mpr (MonomialOrder.lex.leadingCoeff_ne_zero_iff.mpr hm0))
    have hratio := scaled_positioned_height_ratio_le hd hpR (by exact_mod_cast hpH) hL hhi
    have hterm := mul_le_mul_of_nonneg_left hratio
      (show 0 ≤ 2 * Real.exp (heightDeterminantError C + 23) * (d : ℝ) ^ 3 * R ^ (2 / (d : ℝ)) by positivity)
    have hMb : (M : ℝ) ≤ scaledPlaneAuxiliaryDegreeBound d C R p := by
      unfold scaledPlaneAuxiliaryDegreeBound
      dsimp only [d] at hM hterm ⊢
      ring_nf at hM hterm ⊢
      linarith only [hM, hterm]
    exact (htR.trans (mul_le_mul_of_nonneg_left hMb hdR.le)).trans (le_max_left _ _)
  · obtain ⟨M, hM, g, hg⟩ := polynomial_map_auxiliary_large_height_degree
      MonomialOrder.lex model hmhom hm0 hd ⟨rfl, hir, hH, hc⟩ τ z hz hfam hC 14 (by norm_num) (le_of_not_ge hsmall) hhi hcount
    have htR : (t : ℝ) ≤ d * (M : ℝ) := by exact_mod_cast scaled_positioned_points_card_le f hprim hirq hp hp0 a z hinj hz g hg
    refine (htR.trans (mul_le_mul_of_nonneg_left hM hdR.le)).trans ?_
    rw [show heightDeterminantError C + 6 + 14 = heightDeterminantError C + 20 by ring]
    exact (le_of_eq (by ring)).trans (le_max_right _ _)

end
end CCDN
