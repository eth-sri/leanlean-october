module

public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationAggregate

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeInverseAmplification
open scoped Classical ComplexConjugate ContDiff
open Complex HeckeFamily HeckeDyadic

theorem coefficient_inverse_conj (χ : Character) (inv : Bool) (J : Ideal O) :
    coefficient χ.inverse inv J=conj (coefficient χ inv J) := by
  cases inv <;> simp [coefficient,idealCoeff_inverse_conj]

theorem conj_positive_cpow (x : ℝ) (hx : 0<x) (z : ℂ) :
    conj ((x : ℂ)^z)=(x : ℂ)^conj z := by
  have hh := Complex.cpow_conj (x : ℂ) z
    <| by rw [Complex.arg_ofReal_of_nonneg hx.le]; exact Real.pi_ne_zero.symm
  simpa using hh.symm

theorem conj_shift (σ freq : ℝ) : conj (shift σ freq)=shift σ (-freq) := by
  simp only [HeckeDyadic.shift,map_sub,map_mul,conj_ofReal,conj_I,ofReal_neg]
  ring

section
variable (χ : Character) (inv : Bool) (W : ℝ→ℂ) (D σ freq : ℝ) (hD : 0<D)
include hD

theorem conj_polynomial :
    conj (polynomial χ inv W D σ freq)=
      polynomial χ.inverse inv (fun x => conj <| W x) D σ (-freq) := by
  unfold polynomial
  rw [map_mul,conj_tsum,conj_positive_cpow D hD]
  rw [show conj (-(1/2 : ℂ))= -(1/2 : ℂ) by
    simp only [map_neg,map_div₀,map_one,map_ofNat]]
  congr 1
  apply tsum_congr
  intro J
  simp only [summand,map_mul,←coefficient_inverse_conj]
  rw [conj_positive_cpow _ <| div_pos (norm_pos J) hD,map_neg,conj_shift]

theorem polynomial_inverse_norm :
    ‖polynomial χ.inverse inv (fun x => conj <| W x) D σ <| -freq‖=
      ‖polynomial χ inv W D σ freq‖ := by
  rw [←conj_polynomial χ inv W D σ freq hD,norm_conj]

end

variable (W : ℝ→ℂ)

theorem conjugate_profile_support :
    Function.support (fun x => conj <| W x)=Function.support W := by
  ext x
  simp

theorem conjugate_profile_smooth (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ fun x => conj <| W x := Complex.conjCLE.contDiff.comp hW

end OAI.SevenEighths.HeckeInverseAmplification
