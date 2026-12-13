module

public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationConjugation

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeDetectorCoefficientTransfer
open scoped Classical ComplexConjugate
open Complex HeckeFamily HeckeDyadic HeckeInverseAmplification

theorem polynomial_eq_of_idealCoeff (χ ψ : Character)
    (hc : ∀ J : Ideal O,idealCoeff χ J=idealCoeff ψ J)
    (inv : Bool) (W : ℝ→ℂ) (D σ freq : ℝ) :
    polynomial χ inv W D σ freq=polynomial ψ inv W D σ freq := by
  unfold polynomial
  congr 1
  apply tsum_congr
  intro J
  simp only [summand,coefficient,hc]

def orientedProfile (reverse : Bool) (W : ℝ→ℂ) : ℝ→ℂ :=
  if reverse then fun x => conj <| W x else W

def orientedFrequency (reverse : Bool) (freq : ℝ) : ℝ := if reverse then -freq else freq

theorem norm_of_oriented_coefficients (χ ψ : Character) (reverse : Bool)
    (hc : ∀ J : Ideal O,idealCoeff χ J=
      if reverse then conj <| idealCoeff ψ J else idealCoeff ψ J)
    (inv : Bool) (W : ℝ→ℂ) (D σ freq : ℝ) (hD : 0<D) :
    ‖polynomial χ inv W D σ freq‖=
      ‖polynomial ψ inv (orientedProfile reverse W) D σ <| orientedFrequency reverse freq‖ := by
  cases reverse
  · exact congrArg (‖·‖) <| polynomial_eq_of_idealCoeff χ ψ hc inv W D σ freq
  · rw [polynomial_eq_of_idealCoeff χ ψ.inverse (by
        intro J
        simpa only [Bool.true_eq,ite_true,idealCoeff_inverse_conj] using hc J) inv W D σ freq]
    simpa only [orientedProfile,orientedFrequency,Bool.true_eq,ite_true,conj_conj,neg_neg] using (polynomial_inverse_norm ψ inv (fun x => conj <| W x) D σ (-freq) hD)

theorem orientedFrequency_abs (reverse : Bool) (freq : ℝ) :
    |orientedFrequency reverse freq|=|freq| := by cases reverse <;> simp [orientedFrequency]

end OAI.SevenEighths.HeckeDetectorCoefficientTransfer
