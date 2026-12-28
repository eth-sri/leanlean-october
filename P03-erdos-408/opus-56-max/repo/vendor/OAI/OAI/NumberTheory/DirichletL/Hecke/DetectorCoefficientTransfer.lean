module

public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationConjugation

@[expose] public noncomputable section

namespace OAI

open Complex

open scoped ComplexConjugate

namespace SevenEighths.HeckeDetectorCoefficientTransfer

open HeckeFamily HeckeDyadic HeckeInverseAmplification

theorem polynomial_eq_of_idealCoeff (χ ψ)
    (hc : ∀ J,idealCoeff χ J=idealCoeff ψ J)
    (inv) (W) (D σ freq) :
    polynomial χ inv W D σ freq=polynomial ψ inv W D σ freq := by
  unfold polynomial
  congr 1
  apply tsum_congr
  intro J
  simp only [summand,coefficient,hc]

section
variable (reverse : Bool)

def orientedProfile (W : ℝ→ℂ)  :=
  if reverse then fun x => conj (W x) else W

def orientedFrequency (freq : ℝ)  := if reverse then -freq else freq

end

theorem norm_of_oriented_coefficients (χ ψ : Character) (reverse : Bool)
    (hc : ∀ J : Ideal O,idealCoeff χ J=
      if reverse then conj (idealCoeff ψ J) else idealCoeff ψ J)
    (inv : Bool) (W : ℝ→ℂ) (D σ freq : ℝ) (hD : 0<D) :
    ‖polynomial χ inv W D σ freq‖=
      ‖polynomial ψ inv (orientedProfile reverse W) D σ (orientedFrequency reverse freq)‖ := by
  cases reverse
  · exact congrArg (fun z : ℂ => ‖z‖) (polynomial_eq_of_idealCoeff χ ψ hc inv W D σ freq)
  · have hc' : ∀ J : Ideal O,idealCoeff χ J=idealCoeff ψ.inverse J := by
      intro J
      simpa only [Bool.true_eq,ite_true,idealCoeff_inverse_conj] using hc J
    rw [polynomial_eq_of_idealCoeff χ ψ.inverse hc' inv W D σ freq]
    have hh := show ‖polynomial ψ.inverse inv (fun x => conj ((fun x => conj (W x)) x)) D σ (- -freq)‖= ‖polynomial ψ inv (fun x => conj (W x)) D σ (-freq)‖ by
        rw [← show conj (polynomial ψ inv (fun x => conj (W x)) D σ (-freq))= polynomial ψ.inverse inv (fun x => conj ((fun x => conj (W x)) x)) D σ (- -freq) by
            unfold polynomial
            rw [map_mul,conj_tsum,conj_positive_cpow D hD, show conj (-(1/2))= -(1/2 : ℂ) by simp only [map_neg,map_div₀,map_one,map_ofNat]]
            congr 1
            apply tsum_congr
            intro J
            simp only [summand,map_mul,←coefficient_inverse_conj]
            rw [conj_positive_cpow _ (div_pos (norm_pos J) hD),map_neg,conj_shift],norm_conj]
    simpa only [orientedProfile,orientedFrequency,Bool.true_eq,ite_true,conj_conj,neg_neg] using hh

theorem orientedFrequency_abs (reverse) (freq) :
    |orientedFrequency reverse freq|=|freq| := by cases reverse <;> simp [orientedFrequency]
