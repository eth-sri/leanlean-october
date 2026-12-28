module

public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationFamily
public import OAI.NumberTheory.DirichletL.Hecke.Conjugation
public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationScale

public section

namespace OAI

open Complex

open scoped ComplexConjugate ContDiff

namespace SevenEighths.HeckeInverseAmplification

open HeckeFamily HeckeDyadic

theorem coefficient_inverse_conj (χ) (inv) (J) :
    coefficient χ.inverse inv J=conj (coefficient χ inv J) := by
  cases inv <;> simp [coefficient,idealCoeff_inverse_conj]

theorem conj_positive_cpow (x : ℝ) (hx : 0<x) (z : ℂ) :
    conj ((x : ℂ)^z)= x ^ conj z := by
  simpa  using (Complex.cpow_conj x z
        (by rw [Complex.arg_ofReal_of_nonneg hx.le]; exact Real.pi_ne_zero.symm)).symm

theorem conj_shift (σ freq) : conj (shift σ freq)=shift σ (-freq) := by
  simp only [HeckeDyadic.shift,map_sub,map_mul,conj_ofReal,conj_I,ofReal_neg]
  ring

variable (W : ℝ→ℂ)

theorem conjugate_profile_support :
    Function.support (fun x => conj (W x))=Function.support W := by
  ext x
  simp

theorem conjugate_profile_smooth (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (fun x => conj (W x)) := Complex.conjCLE.contDiff.comp hW
