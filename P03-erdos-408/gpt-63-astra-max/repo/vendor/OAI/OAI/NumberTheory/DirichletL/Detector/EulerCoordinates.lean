module

public import OAI.NumberTheory.DirichletL.Detector.CorrectionBounds
public import OAI.NumberTheory.DirichletL.Detector.Physical

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeEuler
open ActualEisensteinCubic CompletedGauss

section
variable (Q : ℝ)

def coordV (z : ℂ) : ℂ := (Q : ℂ) ^ (-6*z)
def coordR (A x z : ℂ) : ℂ := A * (Q : ℂ) ^ (4-6*x-6*z)
def coordW (v w : ℂ) : ℂ := v * (Q : ℂ) ^ (-w)
def coordD (eta v x : ℂ) : ℂ := eta * star v * (Q : ℂ) ^ (-x)
def coordK (eta x w : ℂ) : ℂ := eta * (Q-1) * (Q : ℂ) ^ (-x-w)

def unramifiedClosed (A eta v x w z : ℂ) : ℂ :=
  let V := coordV Q z
  let R := coordR Q A x z
  let W := coordW Q v w
  let D := coordD Q eta v x
  let K := coordK Q eta x w
  ProbeLocal.continuedCorrection V W D (markedFactor R V (Q:ℂ)⁻¹ K (-D+W*R) 1)

end

section
variable (eta : HeckeFamily.Character)

def actualAPhase (p : Eis) : ℂ :=
  star (FiniteGaussPhase.angularFactor p) ^ 6 * HeckeFamily.elementCoeff eta p ^ 6

def actualUnramifiedClosed (p u : Eis)
    [(⟮p⟯ : EisIdeal).IsMaximal]
    (hg : ConcretePrimeRowBridge.goodLambda ∉ ⟮p⟯) (x w z : ℂ) : ℂ :=
  unramifiedClosed (Ideal.absNorm ⟮p⟯) (actualAPhase eta p)
    (HeckeFamily.elementCoeff eta p)
    (actualSextic ⟮p⟯ hg <| Ideal.Quotient.mk _ u) x w z

lemma actualAPhase_norm_le_one (p : Eis) :
    ‖actualAPhase eta p‖ ≤ 1 := by
  simp only [actualAPhase, norm_mul, norm_pow, norm_star]
  exact mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (norm_nonneg _) <| CompletedGauss.angularFactor_norm_le_one p) |>.trans
    <| pow_le_one₀ (norm_nonneg _) <| ProbeRow.targetMonoid_norm_le_one eta p

end

variable (Q : ℝ)

section
variable (hQ : 0 < Q)
include hQ

lemma coordV_norm (z : ℂ) :
    ‖coordV Q z‖ = Q ^ (-6*z.re) := by
  rw [coordV, Complex.norm_cpow_eq_rpow_re_of_pos hQ]
  simp

lemma coordR_norm_le (A x z : ℂ) (hA : ‖A‖ ≤ 1) :
    ‖coordR Q A x z‖ ≤ Q ^ (4-6*x.re-6*z.re) := by
  rw [coordR, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hQ]
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hQ.le _) hA

lemma coordW_norm_le (v w : ℂ) (hv : ‖v‖ ≤ 1) :
    ‖coordW Q v w‖ ≤ Q ^ (-w.re) := by
  rw [coordW, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hQ, Complex.neg_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hQ.le _) hv

lemma coordD_norm_le (eta v x : ℂ)
    (he : ‖eta‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖coordD Q eta v x‖ ≤ Q ^ (-x.re) := by
  rw [coordD, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hQ, Complex.neg_re]
  apply mul_le_of_le_one_left <| Real.rpow_nonneg hQ.le _
  rw [norm_mul, norm_star]
  bound

end

lemma coordK_norm_le (hQ : 1 ≤ Q) (eta x w : ℂ) (he : ‖eta‖ ≤ 1) :
    ‖coordK Q eta x w‖ ≤ Q ^ (1-x.re-w.re) := by
  have hQ0 := lt_of_lt_of_le zero_lt_one hQ
  rw [coordK, norm_mul, norm_mul, show ‖(Q:ℂ)-1‖ = Q-1 by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg <| sub_nonneg.mpr hQ], Complex.norm_cpow_eq_rpow_re_of_pos hQ0]
  rw [show 1-x.re-w.re = 1 + (-x.re-w.re) by ring, Real.rpow_add hQ0, Real.rpow_one]
  simp only [Complex.sub_re, Complex.neg_re]
  gcongr
  nlinarith

end OAI.SevenEighths.ProbeEuler
