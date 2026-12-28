module

public import OAI.NumberTheory.DirichletL.LogarithmicControl
public import OAI.NumberTheory.DirichletL.Hecke.LogarithmicInput

@[expose] public noncomputable section

namespace OAI

open Set Metric

namespace SevenEighths.HeckeLogarithmic

open HeckeFamily HeckeLogarithmicInput

variable (η : Character)

section
variable (t : ℝ)

def complexity  :=
  2* η.modulus.absNorm *(3+|t|)^2

theorem complexity_ge_exp : Real.exp 1 ≤ complexity η t :=
  show Real.exp 1 ≤ 2 * ↑(Ideal.absNorm η.modulus) * (3 + |t|) ^ 2 by
      have hs : 9 ≤ (3 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
      nlinarith [Real.exp_one_lt_three, mul_le_mul_of_nonneg_right (modulus_norm_ge_one η) (sq_nonneg (3 + |t|))]

end

theorem regular_disk_differentiable {a e t : ℝ}
    (ha : 1/2 ≤ a) (he : 0 < e) :
    DifferentiableOn ℂ (regular η) (ball ((2 : ℂ)+t*Complex.I) (2-a-2*e)) := by
  intro z hz
  exact (show DifferentiableAt ℂ (regular η) z by
      have hs : 0 < z.re := (by
          linarith [LogarithmicControl.disk_re_gt hz])
      by_cases hη : η.residue = 1
      · rw [show regular η = HeckePrincipalStrip.sourceNormalized η by
            funext z
            simp [regular, hη]]
        exact (HeckeOrigin.poleRemoved_entire η z).div (differentiableAt_id.add_const 1) (by
            intro h
            have he := congrArg Complex.re h
            simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at he
            linarith)
      · rw [regular_eq_nonprincipal η hη]
        exact LFunction_entire_nonprincipal η hη z).differentiableWithinAt
