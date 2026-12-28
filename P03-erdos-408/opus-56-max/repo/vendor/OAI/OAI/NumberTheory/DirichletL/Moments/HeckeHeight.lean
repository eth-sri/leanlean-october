module

public import OAI.NumberTheory.DirichletL.Moments.HeckeTwist

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentHeckeHeight

open HeckeFamily CenteredMomentHeckeTwist

local notation "O" => ActualEisensteinCubic.O

def rowTwistedSum (η) (m A₀ z) (W : ℝ → ℂ) (t X : ℝ)  :=
  ∑' I : Ideal O, idealCoeff η I*CanonicalRowCompletion.idealRowHom (m^6*(A₀*z)) I *
    Ideal.absNorm I ^(Complex.I*t)*W (Ideal.absNorm I /X)

theorem rowTwistedSum_eq (η χ) (m A₀ z)
    (hrow : ∀ n, elementCoeff χ n=CanonicalRowCompletion.rowTwist
      (HeckeRowClosure.elementHom η) m 1 (A₀*z) n)
    (W) (t X) :
    rowTwistedSum η m A₀ z W t X=twistedIdealSum χ W t X := by
  apply tsum_congr
  intro I
  have he := HeckeRowClosure.idealCoeff_eq_row η χ m 1 (A₀*z) hrow I
  simp only [one_pow,mul_one] at he
  grind
