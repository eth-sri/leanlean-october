module

public import OAI.NumberTheory.DirichletL.Detector.CorrectionBounds
public import OAI.NumberTheory.DirichletL.Detector.Row

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeEuler

open ActualEisensteinCubic CompletedGauss

local notation "O" => ActualEisensteinCubic.O

section
variable (Q : ℝ)

def coordV (z : ℂ)  := (Q : ℂ) ^ (-6*z)

def coordR (A x z : ℂ)  := A * Q ^ (4-6*x-6*z)

def coordW (v w : ℂ)  := v * Q ^ (-w)

def coordD (eta v x : ℂ)  := eta * star v * Q ^ (-x)

def coordK (eta x w : ℂ)  := eta * (Q-1) * Q ^ (-x-w)

def unramifiedClosed (A eta v x w z)  :=
  let V := coordV Q z
  let R := coordR Q A x z
  let W := coordW Q v w
  let D := coordD Q eta v x
  let K := coordK Q eta x w
  ProbeLocal.continuedCorrection V W D (markedFactor R V Q ⁻¹ K (-D+W*R) 1)

end

section
variable (eta : HeckeFamily.Character) (p : O)

def actualAPhase  :=
  star (FiniteGaussPhase.angularFactor p) ^ 6 * HeckeFamily.elementCoeff eta p ^ 6

def actualUnramifiedClosed (u)
    [(Ideal.span {p} : Ideal O).IsMaximal]
    (hg : ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p}) (x w z)  :=
  unramifiedClosed (Ideal.absNorm (Ideal.span {p})) (actualAPhase eta p)
    (HeckeFamily.elementCoeff eta p)
    (actualSextic (Ideal.span {p}) hg (Ideal.Quotient.mk _ u)) x w z

lemma actualAPhase_norm_le_one :
    ‖actualAPhase eta p‖ ≤ 1 := by
  simp only [actualAPhase, norm_mul, norm_pow, norm_star]
  exact (mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (norm_nonneg _) (CompletedGauss.angularFactor_norm_le_one p))).trans
    (pow_le_one₀ (norm_nonneg _) (ProbeRow.targetMonoid_norm_le_one eta p))

end

variable (Q : ℝ)

section
variable (hQ : 0 < Q)
include hQ

lemma coordV_norm (z) :
    ‖coordV Q z‖ = Q ^ (-6*z.re) := by
  rw [coordV, Complex.norm_cpow_eq_rpow_re_of_pos hQ]
  simp

lemma coordR_norm_le (A x z) (hA : ‖A‖ ≤ 1) :
    ‖coordR Q A x z‖ ≤ Q ^ (4-6*x.re-6*z.re) := by
  rw [coordR, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hQ]
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hQ.le _) hA

lemma coordW_norm_le (v w) (hv : ‖v‖ ≤ 1) :
    ‖coordW Q v w‖ ≤ Q ^ (-w.re) := by
  rw [coordW, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hQ, Complex.neg_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hQ.le _) hv

lemma coordD_norm_le (eta v x)
    (he : ‖eta‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖coordD Q eta v x‖ ≤ Q ^ (-x.re) := by
  rw [coordD, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hQ, Complex.neg_re]
  apply mul_le_of_le_one_left (Real.rpow_nonneg hQ.le _)
  rw [norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) he).trans hv

end

lemma coordK_norm_le (hQ : 1 ≤ Q) (eta x w) (he : ‖eta‖ ≤ 1) :
    ‖coordK Q eta x w‖ ≤ Q ^ (1-x.re-w.re) := by
  have hQ0 := lt_of_lt_of_le zero_lt_one hQ
  rw [coordK, norm_mul, norm_mul, show ‖(Q:ℂ)-1‖ = Q-1 by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hQ)], Complex.norm_cpow_eq_rpow_re_of_pos hQ0, show 1-x.re-w.re = 1 + (-x.re-w.re) by ring, Real.rpow_add hQ0, Real.rpow_one]
  simp only [Complex.sub_re, Complex.neg_re]
  gcongr
  nlinarith
