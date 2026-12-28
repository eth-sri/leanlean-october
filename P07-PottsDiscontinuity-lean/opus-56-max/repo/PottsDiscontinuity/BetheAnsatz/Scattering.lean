module

public import PottsDiscontinuity.BetheAnsatz.Defs

/-!
# Scalar scattering identities for the coordinate Bethe Ansatz

Companion paper arXiv:1611.09909v1, Lemma `lem:ratios`, equation (6), and equation (19).
The positivity of the real part of `S` makes all scattering factors nonzero for `Δ < -1`.
The Bethe equations and distinctness of the roots are not needed for these identities.
-/

@[expose] public section

open Complex

namespace PottsDiscontinuity.BetheAnsatz

open Bethe

theorem scattering_re (Δ x y : ℝ) :
    (scattering Δ x y).re = x.cos + y.cos - 2 * Δ := by
  rw [scattering, z, exp_neg_I_mul_ofReal, exp_I_mul_ofReal]
  simp only [sub_re, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
    mul_zero, zero_mul, sub_zero, add_zero]
  norm_num

theorem scattering_re_pos {Δ : ℝ} (hΔ : Δ < -1) (x y : ℝ) :
    0 < (scattering Δ x y).re := by
  grind [scattering_re, cos_add_cos_sub_pos]

theorem scattering_ne_zero {Δ : ℝ} (hΔ : Δ < -1) (x y : ℝ) :
    scattering Δ x y ≠ 0 := by
  intro h
  have := scattering_re_pos hΔ x y
  simp_all

/-- On the momentum interval used in Theorem 3.1, only the zero root gives `z = 1`. -/
theorem z_ne_one {p : ℝ} (hp : p ∈ Set.Ioo (-Real.pi) Real.pi) (hp0 : p ≠ 0) :
    z p ≠ 1 := by
  intro h
  have h' : Complex.exp (I * p) = Complex.exp 0 := by simp_all [z]
  have heq := (Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (by simp_all) (by simpa using hp.2.le)
    (by simp_all [Real.pi_pos]) (by positivity)) h'
  simp_all

theorem scattering_eq_inv_z (Δ x y : ℝ) :
    scattering Δ x y = (z x)⁻¹ + z y - 2 * Δ := by
  rw [scattering, Complex.exp_neg]
  rfl

theorem z_mul_scattering (Δ x y : ℝ) :
    z x * scattering Δ x y = 1 + z x * z y - 2 * Δ * z x := by
  grind [scattering_eq_inv_z, z_ne_zero]

/-- The positive-exponent version of the phase identity defining `Θ`. -/
theorem exp_I_theta_eq_scattering {Δ : ℝ} (hΔ : Δ < -1) (x y : ℝ) :
    Complex.exp (I * (theta Δ x y)) =
      z y * scattering Δ y x / (z x * scattering Δ x y) := by
  have h := exp_neg_I_theta hΔ y x
  grind [theta_swap, Complex.ofReal_neg, thetaRhs, mul_sub, Complex.exp_sub, z, scattering]

theorem M_mul_L_sub_one (c : ℝ) {u v : ℂ} (hu : u ≠ 1) (hv : v ≠ 1) :
    M c u * L c v - 1 =
      -c ^ 2 * (1 + u * v - 2 * (anisotropy c) * v) /
        ((1 - u) * (1 - v)) := by
  have hu'  := sub_ne_zero.mpr hu.symm
  have hv'  := sub_ne_zero.mpr hv.symm
  unfold M L anisotropy
  push_cast
  field_simp
  ring

theorem M_mul_L_sub_one_eq_scattering (c : ℝ) {x y : ℝ}
    (hx : z x ≠ 1) (hy : z y ≠ 1) :
    M c (z x) * L c (z y) - 1 =
      -c ^ 2 * (z y * scattering (anisotropy c) y x) /
        ((1 - z x) * (1 - z y)) := by
  grind [M_mul_L_sub_one, z_mul_scattering]

theorem M_mul_L_sub_one_ne_zero {c x y : ℝ} (hc : 2 < c)
    (hx : z x ≠ 1) (hy : z y ≠ 1) :
    M c (z x) * L c (z y) - 1 ≠ 0 := by
  rw [M_mul_L_sub_one_eq_scattering c hx hy]
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast (by grind)
  grind [z_ne_zero, scattering_ne_zero, anisotropy_lt_neg_one]

/-- Equation (6) of the companion paper; the roots need not satisfy the Bethe equations. -/
theorem exp_I_theta_eq_M_L_ratio {c x y : ℝ} (hc : 2 < c)
    (hx : z x ≠ 1) (hy : z y ≠ 1) :
    Complex.exp (I * (theta (anisotropy c) x y)) =
      (M c (z x) * L c (z y) - 1) / (M c (z y) * L c (z x) - 1) := by
  rw [exp_I_theta_eq_scattering (anisotropy_lt_neg_one hc),
    M_mul_L_sub_one_eq_scattering c hx hy, M_mul_L_sub_one_eq_scattering c hy hx]
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast (by grind)
  field_simp

theorem M_eq_neg_scattering_zero (c : ℝ) {y : ℝ} (hy : z y ≠ 1) :
    M c (z y) = -scattering (anisotropy c) 0 y / (1 - z y) := by
  rw [scattering_eq_inv_z, z_zero, inv_one]
  have hy1  := sub_ne_zero.mpr hy.symm
  unfold M anisotropy
  push_cast
  field_simp
  ring

theorem M_ne_zero {c y : ℝ} (hc : 2 < c) (hy : z y ≠ 1) : M c (z y) ≠ 0 := by
  grind [M_eq_neg_scattering_zero, scattering_ne_zero, anisotropy_lt_neg_one]

end PottsDiscontinuity.BetheAnsatz
