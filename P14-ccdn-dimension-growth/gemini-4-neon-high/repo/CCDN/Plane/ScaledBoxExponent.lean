/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Plane.ScaledPlaneCount
import CCDN.ForMathlib.Log

/-! The scaling-prime interval yields the affine box exponent 1/d. -/

@[expose] public section
namespace CCDN
open Real

theorem scaled_plane_finite_count_one_over_degree
    {F : Type*} [Field F] [CharZero F] [IsAlgClosed F] {t : ℕ}
    (f : MvPolynomial (Fin 2) ℤ) (hprim : PrimitiveIntegerPolynomial f)
    (hir : Irreducible (MvPolynomial.map (Int.castRingHom F) f))
    (hd : 0 < f.totalDegree) {p : ℕ} (hp : p.Prime) (hp0 : ¬ (p : ℤ) ∣ f.coeff 0)
    (z : Fin t → Fin 2 → ℤ) (hinj : Function.Injective z)
    {A B C : ℝ} (hzB : IsBoxZeroFamily f B z) (hA : 1 ≤ A) (hpB : (p : ℝ) ≤ B) (hBp : B ≤ A * p)
    (hC : 0 ≤ C) (hcount : PlaneResidueCountBound C f.totalDegree f) :
    (t : ℝ) ≤
      (38 + 8 * Real.exp (heightDeterminantError C + 20) +
        2 * Real.exp (heightDeterminantError C + 23) * Real.exp 14 * Real.exp 2 * A) *
      (f.totalDegree : ℝ) ^ 3 * B ^ (1 / (f.totalDegree : ℝ)) * (Real.log B + f.totalDegree) := by
  have hB := hzB.one_le_radius
  let d := f.totalDegree
  let Q := B ^ (1 / (d : ℝ))
  let U := Real.log B + d
  let E := 2 * Real.exp (heightDeterminantError C + 23) * Real.exp 14
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hB0 : 0 < B := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp0' : (0 : ℝ) < p := by linarith
  have hQ : 1 ≤ Q := Real.one_le_rpow hB (by positivity)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hlogB := Real.log_nonneg hB
  have hlogpB := Real.log_le_log hp0' hpB
  have hlogR : Real.log (((d : ℝ) + 1) * B) ≤ d + Real.log B := by
    rw [Real.log_mul (by positivity) hB0.ne']; linarith [Real.log_add_one_le_self hd0.le]
  have hdeg : ((d : ℝ) + 1) ^ (2 / (d : ℝ)) ≤ Real.exp 2 := by
    rw [Real.rpow_def_of_pos (by positivity)]
    exact Real.exp_le_exp.mpr (by rw [← mul_div_assoc]; exact (div_le_iff₀ hd0).mpr (by linarith [Real.log_add_one_le_self hd0.le]))
  have hquot : (B / p) ^ (1 / (d : ℝ)) ≤ A :=
    (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hp0').mpr hBp) (by positivity)).trans <| by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hA (show 1 / (d : ℝ) ≤ 1 from (div_le_iff₀ hd0).mpr (by linarith))
  have hratio : (((d : ℝ) + 1) * B) ^ (2 / (d : ℝ)) / (p : ℝ) ^ (1 / (d : ℝ)) ≤ Real.exp 2 * A * Q := by
    have he : (((d : ℝ) + 1) * B) ^ (2 / (d : ℝ)) / (p : ℝ) ^ (1 / (d : ℝ)) =
        ((d : ℝ) + 1) ^ (2 / (d : ℝ)) * (B / p) ^ (1 / (d : ℝ)) * Q := by
      rw [Real.mul_rpow (by positivity) hB0.le, Real.div_rpow hB0.le hp0'.le,
        show (2 : ℝ) / d = 1 / d + 1 / d by ring, Real.rpow_add hB0]; dsimp [Q]; ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hdeg hquot (by positivity) (Real.exp_pos _).le) (by positivity)
  have hterm : E * (d : ℝ) ^ 3 * (1 + Real.log p / d) *
        ((((d : ℝ) + 1) * B) ^ (2 / (d : ℝ)) / (p : ℝ) ^ (1 / (d : ℝ))) ≤
      E * Real.exp 2 * A * (d : ℝ) ^ 2 * Q * U := by
    have hh := mul_le_mul (show 1 + Real.log p / d ≤ 1 + Real.log B / d by gcongr) hratio (by positivity) (by positivity)
    have ht := mul_le_mul_of_nonneg_left hh (mul_nonneg hE (pow_nonneg hd0.le 3))
    convert ht using 1; · ring
    · dsimp only [Q, U]; field_simp; ring
  have hrest : (d : ℝ) + Real.log (((d : ℝ) + 1) * B) + 2 ≤ 4 * (d : ℝ) ^ 2 * Q * U := by
    have hprod : 1 ≤ (d : ℝ) ^ 2 * Q := one_le_mul_of_one_le_of_one_le (by nlinarith) hQ
    dsimp [U]; nlinarith [mul_le_mul_of_nonneg_right hprod (show 0 ≤ Real.log B + d by positivity)]
  have hsmall : (d : ℝ) * scaledPlaneAuxiliaryDegreeBound d C (((d : ℝ) + 1) * B) p ≤
      (4 + E * Real.exp 2 * A) * (d : ℝ) ^ 3 * Q * U := by
    have hb : scaledPlaneAuxiliaryDegreeBound d C (((d : ℝ) + 1) * B) p ≤
        (4 + E * Real.exp 2 * A) * (d : ℝ) ^ 2 * Q * U := by
      unfold scaledPlaneAuxiliaryDegreeBound
      calc _ = ((d : ℝ) + Real.log (((d : ℝ) + 1) * B) + 2) + E * (d : ℝ) ^ 3 * (1 + Real.log p / d) *
            ((((d : ℝ) + 1) * B) ^ (2 / (d : ℝ)) / (p : ℝ) ^ (1 / (d : ℝ))) := by dsimp [E]; ring
        _ ≤ _ := by linarith [add_le_add hrest hterm]
    exact (mul_le_mul_of_nonneg_left hb hd0.le).trans_eq (by ring)
  refine (scaled_plane_finite_count f hprim hir hd hp hp0 z hinj hzB hpB hC hcount).trans (max_le ?_ ?_)
  · exact hsmall.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [E]; linarith [Real.exp_pos (heightDeterminantError C + 20)]) (by positivity))
      (by positivity)) (by dsimp [U]; positivity))
  · have hdU : (d : ℝ) ^ 4 ≤ (d : ℝ) ^ 3 * Q * U := by
      have hh : (d : ℝ) ≤ Q * U := by dsimp [U]; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hh (pow_nonneg hd0.le 3)]
    have hK : 34 + 8 * Real.exp (heightDeterminantError C + 20) ≤
        38 + 8 * Real.exp (heightDeterminantError C + 20) + E * Real.exp 2 * A := by
      have : 0 ≤ E * Real.exp 2 * A := by positivity
      linarith
    exact (mul_le_mul_of_nonneg_left hdU (by positivity)).trans <|
      (mul_le_mul_of_nonneg_right hK (by dsimp [U]; positivity)).trans_eq (by dsimp [E, Q, U]; ring)

end CCDN
