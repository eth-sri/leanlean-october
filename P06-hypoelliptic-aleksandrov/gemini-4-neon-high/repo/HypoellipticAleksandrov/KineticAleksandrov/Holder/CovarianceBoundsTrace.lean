module

public import HypoellipticAleksandrov.KineticAleksandrov.Geometry
public import HypoellipticAleksandrov.KineticAleksandrov.Operator
public import HypoellipticAleksandrov.Geometry.KineticPointMeasure
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Holder
open PDE

variable {d : ℕ}

section
open Set MeasureTheory
open scoped ENNReal
/-- Smooth on an open neighbourhood of the specified set, in (t,x,v) coordinates. -/
def IsSmoothNear (psi : KineticPoint d → ℝ) (E : Set (KineticPoint d)) : Prop :=
  ∃ U : Set (KineticPoint d), IsOpen U ∧ E ⊆ U ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (psi ∘ (KineticPoint.equivProd d).symm)
      ((KineticPoint.equivProd d) '' U)

/-- The local neighbourhood Ω_{R₀,𝒞} in the source Hölder estimate. -/
def holderNeighbourhood (R₀ : ℝ) (K : Set (KineticPoint d)) :
    Set (KineticPoint d) :=
  ⋃ P ∈ K, backwardCylinder P (2 * R₀)

/-- Literal oscillation: supremum of values minus infimum of values. -/
def oscillationOn (u : KineticPoint d → ℝ) (E : Set (KineticPoint d)) : ℝ :=
  sSup (u '' E) - sInf (u '' E)

section
variable (A : FullKineticCoefficient d)
include A

/-- The localised positive source in e:amp, including its superlevel indicator. -/
def localizedSource
    (psi u : KineticPoint d → ℝ) : KineticPoint d → ℝ :=
  {P | u P < psi P}.indicator (fun P => max (backwardOperator A psi P) 0)

/-- Source-defined admissible supersolution with Aleksandrov data (p,C_A).
The coefficient is an explicit parameter because the predicate contains P_A.
Under the standing bounded elliptic Borel coefficient assumptions, the local
source norm is finite for every smooth-near-closure barrier; `toReal` is then
its ordinary real Lp norm, as in the Aleksandrov estimate. -/
def IsAdmissibleSupersolution
    (O : Set (KineticPoint d)) (p C_A : ℝ) (u : KineticPoint d → ℝ) : Prop :=
  ContinuousOn u O ∧
    ∀ (P₀ : KineticPoint d) (R : ℝ), 0 < R →
      closure (backwardCylinder P₀ R) ⊆ O →
      ∀ psi : KineticPoint d → ℝ,
        IsSmoothNear psi (closure (backwardCylinder P₀ R)) →
        sSup ((fun P => psi P - u P) '' closure (backwardCylinder P₀ R)) ≤
          sSup ((fun P => max (psi P - u P) 0) '' kineticBoundary P₀ R) +
            C_A * R ^ (2 - (4 * (d : ℝ) + 2) / p) *
              (eLpNorm (localizedSource A psi u) (ENNReal.ofReal p)
                (volume.restrict (backwardCylinder P₀ R))).toReal

/-- A source-defined admissible solution: both u and -u are admissible supersolutions. -/
def IsAdmissibleSolution
    (O : Set (KineticPoint d)) (p C_A : ℝ) (u : KineticPoint d → ℝ) : Prop :=
  IsAdmissibleSupersolution A O p C_A u ∧
    IsAdmissibleSupersolution A O p C_A (fun P => -u P)
end

end

section
open Matrix
open scoped MatrixOrder
/-- Rescaled covariance from the source's transport and velocity diffusion. -/
def ghat (lam theta : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![lam / 64 * (1 + theta ^ 2) + lam * theta ^ 3 / 3,
    lam / 64 * theta + lam * theta ^ 2 / 2;
    lam / 64 * theta + lam * theta ^ 2 / 2, lam / 64 + lam * theta]

/-- Kinetic scaling matrix for the covariance. -/
def covarianceDilation (h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![h ^ (3 / 2 : ℝ), 0; 0, h ^ (1 / 2 : ℝ)]

section
variable (lam h sigma : ℝ)
include lam h sigma

/-- Physical covariance, as the exact rescaling of the dimensionless covariance. -/
def gramian : Matrix (Fin 2) (Fin 2) ℝ :=
  covarianceDilation h * ghat lam (sigma / h) * covarianceDilation h

/-- Covariance quadratic form in native position–velocity coordinates. -/
def qform (y V : Vec d) : ℝ :=
  (gramian lam h sigma)⁻¹ 0 0 * vecDot y y +
    2 * (gramian lam h sigma)⁻¹ 0 1 * vecDot y V +
    (gramian lam h sigma)⁻¹ 1 1 * vecDot V V

/-- Velocity component of the inverse covariance applied to the native vector pair. -/
def pform (y V : Vec d) : Vec d :=
  (gramian lam h sigma)⁻¹ 1 0 • y + (gramian lam h sigma)⁻¹ 1 1 • V

end

/-- Determinant of the dimensionless covariance. -/
theorem det_ghat (lam theta : ℝ) :
    (ghat lam theta).det = lam ^ 2 *
      (1 / 4096 + theta / 64 + theta ^ 3 / 192 + theta ^ 4 / 12) := by
  rw [Matrix.det_fin_two]
  simp [ghat]
  ring

/-- Physical covariance agrees with the polynomial Gramian at every real time. -/
theorem gramian_eq_polynomial (lam : ℝ) {h : ℝ} (hh : 0 < h) (sigma : ℝ) :
    gramian lam h sigma =
      !![lam * h ^ 3 / 64 + lam * h * sigma ^ 2 / 64 + lam * sigma ^ 3 / 3,
        lam * h * sigma / 64 + lam * sigma ^ 2 / 2;
        lam * h * sigma / 64 + lam * sigma ^ 2 / 2, lam * h / 64 + lam * sigma] := by
  have hhalf : h ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) = h := by
    rw [← Real.rpow_add hh]
    norm_num
  have hthree : h ^ (3 / 2 : ℝ) = h * h ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hh, Real.rpow_one]
  have hhalf2 : (h ^ (1 / 2 : ℝ)) ^ 2 = h := by
    simpa only [pow_two] using hhalf
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp [gramian, covarianceDilation, ghat, Matrix.mul_apply, Fin.sum_univ_two, hthree]
    ring_nf
    simp only [hhalf2]
  all_goals field_simp [hh.ne']
  all_goals ring

/-- The two-dimensional Sylvester test, stated in literal scalar block coordinates. -/
theorem posDef_two_of_det {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * b - c ^ 2) :
    (!![a, c; c, b] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose]
  · intro x hx
    have hn : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i <;> simp [h]
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    have hid : a * (x 0 * (a * x 0 + c * x 1) + x 1 * (c * x 0 + b * x 1)) =
        (a * x 0 + c * x 1) ^ 2 + (a * b - c ^ 2) * (x 1) ^ 2 := by ring
    rcases hn with h0 | h1
    · by_cases h1 : x 1 = 0
      · simp only [h1, mul_zero, add_zero, zero_mul]
        nlinarith [sq_pos_of_ne_zero h0]
      · have hp := mul_pos hdet (sq_pos_of_ne_zero h1)
        nlinarith [sq_nonneg (a * x 0 + c * x 1)]
    · have hp := mul_pos hdet (sq_pos_of_ne_zero h1)
      nlinarith [sq_nonneg (a * x 0 + c * x 1)]

/-- Symmetric diagonal dominance implies positive semidefiniteness in scalar block coordinates. -/
theorem posSemidef_two_of_diagonal {a b c : ℝ} (ha : |c| ≤ a) (hb : |c| ≤ b) :
    (!![a, c; c, b] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose]
  · intro x
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    have h0 := mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (x 0))
    have h1 := mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (x 1))
    rcases le_total 0 c with hc | hc
    · rw [abs_of_nonneg hc] at h0 h1
      have h2 := mul_nonneg hc (sq_nonneg (x 0 + x 1))
      nlinarith
    · rw [abs_of_nonpos hc] at h0 h1
      have h2 := mul_nonneg (neg_nonneg.mpr hc) (sq_nonneg (x 0 - x 1))
      nlinarith

/-- A lower bound for the odd covariance monomial on the whole cutoff strip. -/
theorem covariance_cube_lower {theta : ℝ} (ht : -(1 / 128 : ℝ) ≤ theta) :
    -(1 / 128 : ℝ) ^ 3 ≤ theta ^ 3 := by
  by_cases ht0 : 0 ≤ theta
  · have hp := pow_nonneg ht0 3
    linarith
  · have hneg : 0 ≤ -theta := by linarith
    have hle : -theta ≤ (1 / 128 : ℝ) := by linarith
    have hc := pow_le_pow_left₀ hneg hle 3
    nlinarith

/-- The dimensionless covariance is positive definite on the entire closed cutoff strip. -/
theorem posDef_ghat {lam theta : ℝ} (hlam : 0 < lam)
    (ht : -(1 / 128 : ℝ) ≤ theta) : (ghat lam theta).PosDef := by
  have hc := covariance_cube_lower ht
  have hbase : 0 < (1 + theta ^ 2) / 64 + theta ^ 3 / 3 := by
    nlinarith [sq_nonneg theta]
  have hdet : 0 < 1 / 4096 + theta / 64 + theta ^ 3 / 192 + theta ^ 4 / 12 := by
    nlinarith [sq_nonneg (theta ^ 2)]
  unfold ghat
  apply posDef_two_of_det
  · convert mul_pos hlam hbase using 1
    ring
  · have hp := mul_pos (sq_pos_of_pos hlam) hdet
    convert hp using 1
    ring

section
variable {theta : ℝ}

/-- The upper covariance bound for unit ellipticity, in Loewner order. -/
theorem ghat_unit_upper (ht : |theta| ≤ 1) :
    ghat 1 theta ≤ (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have ht0 := (abs_le.mp ht).1
  have ht1 := (abs_le.mp ht).2
  have hsq : theta ^ 2 ≤ 1 := by nlinarith
  have hcube : theta ^ 3 ≤ 1 := by
    by_cases h0 : 0 ≤ theta
    · simpa using pow_le_pow_left₀ h0 ht1 3
    · have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg theta) (not_le.mp h0).le
      nlinarith
  have hc : |theta / 64 + theta ^ 2 / 2| ≤ 33 / 64 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg theta]
  have ha : |-(theta / 64 + theta ^ 2 / 2)| ≤
      2 - ((1 + theta ^ 2) / 64 + theta ^ 3 / 3) := by
    rw [abs_neg]
    linarith
  have hb : |-(theta / 64 + theta ^ 2 / 2)| ≤ 2 - (1 / 64 + theta) := by
    rw [abs_neg]
    linarith
  apply Matrix.le_iff.mpr
  convert posSemidef_two_of_diagonal ha hb using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ghat, Matrix.sub_apply, Matrix.smul_apply]
  all_goals ring

/-- Upper covariance bound on the short negative cutoff strip. -/
theorem ghat_unit_cutoff_upper
    (ht0 : -(1 / 128 : ℝ) ≤ theta) (ht1 : theta ≤ 0) :
    ghat 1 theta ≤ (65 / 4096 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hsq : theta ^ 2 ≤ (1 / 128 : ℝ) ^ 2 := by nlinarith
  have hcube : theta ^ 3 ≤ 0 := by nlinarith [sq_nonneg theta]
  have hc : |theta / 64 + theta ^ 2 / 2| ≤ (1 / 8192 : ℝ) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg theta]
  have ha : |-(theta / 64 + theta ^ 2 / 2)| ≤
      65 / 4096 - ((1 + theta ^ 2) / 64 + theta ^ 3 / 3) := by
    rw [abs_neg]
    linarith
  have hb : |-(theta / 64 + theta ^ 2 / 2)| ≤ 65 / 4096 - (1 / 64 + theta) := by
    rw [abs_neg]
    linarith
  apply Matrix.le_iff.mpr
  convert posSemidef_two_of_diagonal ha hb using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ghat, Matrix.sub_apply, Matrix.smul_apply]
  all_goals ring

/-- Lower covariance bound at the next block, proved by a positive shifted polynomial. -/
theorem ghat_unit_next_lower (ht : -(1 / 128 : ℝ) ≤ theta) :
    (125 / 2048 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ ghat 1 (theta + 1) := by
  let u := theta + 1 / 128
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have ha : 0 < (1 + (theta + 1) ^ 2) / 64 + (theta + 1) ^ 3 / 3 - 125 / 2048 := by
    have heq : (1 + (theta + 1) ^ 2) / 64 + (theta + 1) ^ 3 / 3 - 125 / 2048 =
        u ^ 3 / 3 + 129 * u ^ 2 / 128 + 16637 * u / 16384 + 1859461 / 6291456 := by
      dsimp [u]
      ring
    rw [heq]
    positivity
  have hd : 0 <
      ((1 + (theta + 1) ^ 2) / 64 + (theta + 1) ^ 3 / 3 - 125 / 2048) *
        (1 / 64 + (theta + 1) - 125 / 2048) -
      ((theta + 1) / 64 + (theta + 1) ^ 2 / 2) ^ 2 := by
    have heq :
        ((1 + (theta + 1) ^ 2) / 64 + (theta + 1) ^ 3 / 3 - 125 / 2048) *
          (1 / 64 + (theta + 1) - 125 / 2048) -
        ((theta + 1) / 64 + (theta + 1) ^ 2 / 2) ^ 2 =
        u ^ 4 / 12 + 1939 * u ^ 3 / 6144 + 116971 * u ^ 2 / 262144 +
          23512501 * u / 100663296 + 284017651 / 12884901888 := by dsimp [u]; ring
    rw [heq]
    positivity
  apply Matrix.le_iff.mpr
  convert (posDef_two_of_det ha hd).posSemidef using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ghat, Matrix.sub_apply, Matrix.smul_apply]
  all_goals ring

end

/-- Ellipticity is a scalar factor in the dimensionless covariance. -/
theorem ghat_smul (lam theta : ℝ) : ghat lam theta = lam • ghat 1 theta := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ghat, Matrix.smul_apply] <;> ring

/-- Nonnegative scalar multiplication preserves Loewner order. -/
theorem covariance_smul_le {A B : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (h : A ≤ B) (hc : 0 ≤ c) : c • A ≤ c • B := by gcongr

section
variable {lam theta : ℝ} (hlam : 0 < lam)
include hlam

/-- Upper covariance bound uniform in the ellipticity parameter. -/
theorem ghat_upper (ht : |theta| ≤ 1) :
    ghat lam theta ≤ (2 * lam) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h := covariance_smul_le (ghat_unit_upper ht) hlam.le
  simpa only [← ghat_smul, smul_smul, mul_comm lam 2] using h

/-- The next-block overlap factor is the source's exact dimensionless factor. -/
theorem ghat_overlap
    (ht0 : -(1 / 128 : ℝ) ≤ theta) (ht1 : theta ≤ 0) :
    ghat lam theta ≤ (13 / 50 : ℝ) • ghat lam (theta + 1) := by
  have hupper := ghat_unit_cutoff_upper ht0 ht1
  have hlower := covariance_smul_le (ghat_unit_next_lower ht0)
    (by norm_num : (0 : ℝ) ≤ 13 / 50)
  have heq : (13 / 50 : ℝ) • ((125 / 2048 : ℝ) •
      (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      (65 / 4096 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [smul_smul]
    norm_num
  rw [heq] at hlower
  have h := covariance_smul_le (hupper.trans hlower) hlam.le
  rw [ghat_smul lam theta, ghat_smul lam (theta + 1)]
  simpa only [smul_smul, mul_comm] using h

end

/-- Exact velocity diagonal entry of the inverse dimensionless covariance. -/
theorem ghat_inv_velocity (lam theta : ℝ) :
    (ghat lam theta)⁻¹ 1 1 =
      (lam / 64 * (1 + theta ^ 2) + lam * theta ^ 3 / 3) / (ghat lam theta).det := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv]
  simp [ghat, Matrix.smul_apply, div_eq_mul_inv, mul_comm]

/-- Inverse velocity bound, with exactly the source's constant. -/
theorem ghat_inv_velocity_le {lam theta : ℝ} (hlam : 0 < lam)
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1) : (ghat lam theta)⁻¹ 1 1 ≤ 128 / lam := by
  have hstrip : -(1 / 128 : ℝ) ≤ theta := by linarith
  have hdet := (posDef_ghat hlam hstrip).det_pos
  have hsq : theta ^ 2 ≤ theta := by nlinarith
  have hcube := pow_nonneg ht0 3
  have hfour := pow_nonneg ht0 4
  have hscalar : (1 + theta ^ 2) / 64 + theta ^ 3 / 3 ≤
      128 * (1 / 4096 + theta / 64 + theta ^ 3 / 192 + theta ^ 4 / 12) := by
    nlinarith
  rw [ghat_inv_velocity, div_le_div_iff₀ hdet hlam, det_ghat]
  have h := mul_le_mul_of_nonneg_left hscalar (sq_nonneg lam)
  nlinarith
end

section
open scoped MatrixOrder
/-- At one full block, covariance dominates the source constant lambda/16. -/
theorem ghat_one_lower {lam : ℝ} (hlam : 0 < lam) :
    (lam / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ ghat lam 1 := by
  have hunit : (1 / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ ghat 1 1 := by
    apply Matrix.le_iff.mpr
    have hp := posDef_two_of_det
      (a := (29 / 96 : ℝ)) (b := (61 / 64 : ℝ)) (c := (33 / 64 : ℝ))
      (by norm_num) (by norm_num)
    convert hp.posSemidef using 1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [ghat, Matrix.sub_apply, Matrix.smul_apply]
  have h := covariance_smul_le hunit hlam.le
  rw [ghat_smul lam 1]
  simpa only [smul_smul, div_eq_mul_inv, one_mul] using h
end

section
open Matrix
section
variable (lam h s : ℝ)
include lam h s

/-- Position block of the physical polynomial covariance. -/
def covarianceXX : ℝ :=
  lam * h ^ 3 / 64 + lam * h * s ^ 2 / 64 + lam * s ^ 3 / 3

/-- Mixed block of the physical polynomial covariance. -/
def covarianceXV : ℝ := lam * h * s / 64 + lam * s ^ 2 / 2

/-- Velocity block of the physical polynomial covariance. -/
def covarianceVV : ℝ := lam * h / 64 + lam * s

/-- Scalar determinant of the physical polynomial covariance. -/
def covarianceDet : ℝ :=
  covarianceXX lam h s * covarianceVV lam h s - covarianceXV lam h s ^ 2

end

/-- Physical scalar blocks agree with the rescaled covariance. -/
theorem gramian_eq_blocks (lam : ℝ) {h : ℝ} (hh : 0 < h) (s : ℝ) :
    gramian lam h s =
      !![covarianceXX lam h s, covarianceXV lam h s;
        covarianceXV lam h s, covarianceVV lam h s] :=
  gramian_eq_polynomial lam hh s

section
variable {lam h s : ℝ} (hlam : 0 < lam) (hh : 0 < h) (hs : -(h / 128) ≤ s)
include hlam hh hs

/-- Positive definiteness of the physical covariance on its actual cutoff domain. -/
theorem posDef_gramian : (gramian lam h s).PosDef := by
  have hstrip : -(1 / 128 : ℝ) ≤ s / h := by
    apply (le_div_iff₀ hh).mpr
    linarith
  have hD : (covarianceDilation h)ᴴ = covarianceDilation h := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [covarianceDilation, Matrix.conjTranspose]
  have hdet : (covarianceDilation h).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [covarianceDilation, ne_of_gt (Real.rpow_pos_of_pos hh _)]
  have hpos := (posDef_ghat hlam hstrip).conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_det_ne_zero hdet)
  simpa only [hD, gramian] using hpos

/-- The physical scalar determinant is strictly positive on the cutoff domain. -/
theorem covarianceDet_pos : 0 < covarianceDet lam h s := by
  have hp := (posDef_gramian hlam hh hs).det_pos
  rw [gramian_eq_blocks lam hh, Matrix.det_fin_two] at hp
  simpa [covarianceDet, pow_two] using hp

end

/-- Exact inverse covariance, including the off-diagonal symmetry. -/
theorem gramian_inv_blocks (lam : ℝ) {h : ℝ} (hh : 0 < h) (s : ℝ) :
    (gramian lam h s)⁻¹ =
      !![covarianceVV lam h s / covarianceDet lam h s,
        -covarianceXV lam h s / covarianceDet lam h s;
        -covarianceXV lam h s / covarianceDet lam h s,
        covarianceXX lam h s / covarianceDet lam h s] := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, gramian_eq_blocks lam hh, Matrix.det_fin_two, Ring.inverse_eq_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [covarianceDet, pow_two, Matrix.smul_apply, div_eq_mul_inv, mul_comm]

section
variable (lam h s : ℝ)

/-- Position covariance evolves by twice the mixed covariance. -/
theorem hasDerivAt_covarianceXX :
    HasDerivAt (covarianceXX lam h) (2 * covarianceXV lam h s) s := by
  have hp := ((hasDerivAt_const s (lam * h ^ 3 / 64)).add
    (((hasDerivAt_id s).pow 2).const_mul (lam * h / 64))).add
    (((hasDerivAt_id s).pow 3).const_mul (lam / 3))
  convert hp using 1
  · funext t
    simp only [covarianceXX, Pi.add_apply, Pi.pow_apply, id_eq]
    ring
  · dsimp [covarianceXV]
    ring

/-- Mixed covariance evolves by the velocity covariance. -/
theorem hasDerivAt_covarianceXV :
    HasDerivAt (covarianceXV lam h) (covarianceVV lam h s) s := by
  have hp := ((hasDerivAt_id s).const_mul (lam * h / 64)).add
    (((hasDerivAt_id s).pow 2).const_mul (lam / 2))
  convert hp using 1
  · funext t
    simp only [covarianceXV, Pi.add_apply, Pi.pow_apply, id_eq]
    ring
  · dsimp [covarianceVV]
    ring

/-- Velocity covariance evolves at the diffusion rate. -/
theorem hasDerivAt_covarianceVV :
    HasDerivAt (covarianceVV lam h) lam s := by
  convert ((hasDerivAt_id s).const_mul lam).const_add (lam * h / 64) using 1
  · funext t
    dsimp [covarianceVV]
  · simp only [mul_one]

/-- Determinant evolution; the transport contributions cancel. -/
theorem hasDerivAt_covarianceDet :
    HasDerivAt (covarianceDet lam h) (lam * covarianceXX lam h s) s := by
  have hp := ((hasDerivAt_covarianceXX lam h s).mul
    (hasDerivAt_covarianceVV lam h s)).sub ((hasDerivAt_covarianceXV lam h s).pow 2)
  convert hp using 1
  · funext t
    rfl
  · norm_num
    ring
end

end

/-- Exact rescaling of the inverse velocity block. -/
theorem gramian_inv_velocity_scaling {lam h s : ℝ} (hlam : 0 < lam) (hh : 0 < h)
    (hs : -(h / 128) ≤ s) :
    (gramian lam h s)⁻¹ 1 1 = (ghat lam (s / h))⁻¹ 1 1 / h := by
  have hstrip : -(1 / 128 : ℝ) ≤ s / h := by
    apply (le_div_iff₀ hh).mpr
    linarith
  have hd := (posDef_ghat hlam hstrip).det_pos.ne'
  have hscale : covarianceDet lam h s = h ^ 4 * (ghat lam (s / h)).det := by
    rw [det_ghat]
    unfold covarianceDet covarianceXX covarianceVV covarianceXV
    field_simp
    ring
  have ha : covarianceXX lam h s =
      h ^ 3 * (lam / 64 * (1 + (s / h) ^ 2) + lam * (s / h) ^ 3 / 3) := by
    unfold covarianceXX
    field_simp
  rw [gramian_inv_blocks lam hh, ghat_inv_velocity]
  simp
  rw [hscale, ha]
  field_simp

/-- Native velocity block trace bound, with the original dimension and physical scale. -/
theorem gramian_velocity_trace_le (d : ℕ) {lam h s : ℝ}
    (hlam : 0 < lam) (hh : 0 < h) (hs0 : 0 ≤ s) (hs1 : s ≤ h) :
    Matrix.trace (((gramian lam h s)⁻¹ 1 1) • (1 : Mat d)) ≤
      (128 * (d : ℝ) / lam) / h := by
  have ht0 := div_nonneg hs0 hh.le
  have ht1 := (div_le_one hh).mpr hs1
  have hs : -(h / 128) ≤ s := by linarith
  rw [gramian_inv_velocity_scaling hlam hh hs, Matrix.trace_smul, Matrix.trace_one]
  simp
  have hi := div_le_div_of_nonneg_right (ghat_inv_velocity_le hlam ht0 ht1) hh.le
  have hm := mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  convert hm using 1
  ring

end HypoellipticAleksandrov.KineticAleksandrov.Holder
