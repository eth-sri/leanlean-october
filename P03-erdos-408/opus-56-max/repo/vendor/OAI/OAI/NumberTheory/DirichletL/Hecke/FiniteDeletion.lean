module

public import OAI.NumberTheory.DirichletL.Hecke.Reciprocal
public import OAI.NumberTheory.DirichletL.Hecke.IdealOperations
public import OAI.NumberTheory.DirichletL.EulerFactors

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.HeckeFiniteDeletion

open HeckeFamily HeckeReciprocal

section
variable (M : Ideal O) (ψ : Character)

def factors  :=
  EulerFactors.deletedProduct (SmoothMobiusCorrection.primeSet M)
    (fun P => Ideal.absNorm P.val) (fun P => idealCoeff ψ P.val)

theorem factors_eq (s) :
    factors M ψ s = ∏ P ∈ SmoothMobiusCorrection.primeSet M,
      (1 - IdealEuler.weighted (idealCoeff ψ) s P.val) := by
  apply Finset.prod_congr rfl
  intro P _
  simp only [EulerFactors.factor, IdealEuler.weighted, MonoidWithZeroHom.coe_mk,
    ZeroHom.coe_mk, IdealEuler.normWeight, CubicEisenstein.fullIdealWeight,
    P.property.ne_zero, ite_false, Complex.ofReal_natCast]

theorem factors_differentiable :
    Differentiable ℂ (factors M ψ) := by
  apply EulerFactors.differentiable_deletedProduct
  intro P _
  have h := SmoothMobiusCorrection.prime_norm_two_le P
  positivity

theorem factors_ne_zero {s } (hs : 0 < s.re) :
    factors M ψ s ≠ 0 := by
  apply EulerFactors.deletedProduct_ne_zero _ _ _ _ _ hs
  · intro P _
    have h := SmoothMobiusCorrection.prime_norm_two_le P
    exact_mod_cast by omega
  · intro P _
    exact idealCoeff_norm_le_one ψ P.val

end

variable (χ : Character)

theorem LFunction_eq_of_mask_right (ψ)
    (hmask : ∀ I, idealCoeff χ I =
      if IsCoprime I χ.modulus then idealCoeff ψ I else 0)
    {s } (hs : 1 < s.re) :
    LFunction χ s = LFunction ψ s * factors χ.modulus ψ s := by
  rw [LFunction_eq_series χ hs, LFunction_eq_series ψ hs, factors_eq]
  rw [show OAI.SevenEighths.HeckeFamily.idealCoeff χ = OAI.SevenEighths.IdealEuler.deletePrimes (SmoothMobiusCorrection.primeSet χ.modulus) (OAI.SevenEighths.HeckeFamily.idealCoeff ψ) by
      ext I
      rw [OAI.SevenEighths.IdealEuler.deletePrimes_primeSet_apply χ.modulus χ.modulus_ne_bot, hmask]]
  exact OAI.SevenEighths.IdealEuler.series_deletePrimes _ (OAI.SevenEighths.HeckeFamily.idealCoeff ψ) (idealCoeff_norm_le_one ψ) s hs

theorem regularizedL_analytic :
    AnalyticOnNhd ℂ (regularizedL χ) {s : ℂ | 0 < s.re} := by
  apply (Complex.analyticOnNhd_iff_differentiableOn (Complex.isOpen_re_gt 0)).2
  intro s hs
  exact (regularizedL_differentiableAt χ (by intro h; simp [h] at hs)).differentiableWithinAt

section
variable (ψ : Character) (hmask : ∀ I : Ideal O, idealCoeff χ I = if IsCoprime I χ.modulus then idealCoeff ψ I else 0) {s : ℂ} (hs : 0 < s.re)
include hmask hs

theorem regularizedL_eq_of_mask :
    regularizedL χ s = regularizedL ψ s * factors χ.modulus ψ s := by
  apply Eq.symm
  apply Continuation.product_identity_on_halfPlane 0 1
    (regularizedL ψ) (factors χ.modulus ψ) (regularizedL χ)
    (regularizedL_analytic ψ) (by
        apply (Complex.analyticOnNhd_iff_differentiableOn (Complex.isOpen_re_gt 0)).2
        exact (factors_differentiable _ _).differentiableOn) (regularizedL_analytic χ) _ hs
  intro z hz
  have hz' : 1 < z.re := by simpa using hz
  have h0 : z ≠ 0 := by intro h; norm_num [h] at hz'
  have h1 : z ≠ 1 := by intro h; norm_num [h] at hz'
  rw [regularizedL_eq χ h0 h1, regularizedL_eq ψ h0 h1,
    LFunction_eq_of_mask_right χ ψ hmask hz']
  ring

theorem LFunction_eq_of_mask (h1 : s ≠ 1) :
    LFunction χ s = LFunction ψ s * factors χ.modulus ψ s := by
  have h0 : s ≠ 0 := by intro h; simp [h] at hs
  have h := regularizedL_eq_of_mask χ ψ hmask hs
  rw [regularizedL_eq χ h0 h1, regularizedL_eq ψ h0 h1, mul_assoc] at h
  grind

end

theorem regularizedL_one_ne_zero_iff :
    regularizedL χ 1 ≠ 0 ↔ χ.residue = 1 := by
  constructor
  · intro h
    by_contra hχ
    rw [regularizedL_at_one,
      HeckeTheta.pair_g₀_eq_zero _ (HeckeCharacterAnalytic.coefficients_sum_eq_zero χ hχ),
      mul_zero, zero_div] at h
    exact h rfl
  · exact regularizedL_ne_zero_at_one χ

section
variable (ψ : Character) (hmask : ∀ I : Ideal O, idealCoeff χ I = if IsCoprime I χ.modulus then idealCoeff ψ I else 0)
include hmask

theorem principal_iff_of_mask :
    χ.residue = 1 ↔ ψ.residue = 1 := by
  rw [← regularizedL_one_ne_zero_iff χ, ← regularizedL_one_ne_zero_iff ψ,
    regularizedL_eq_of_mask χ ψ hmask (by norm_num),
    mul_ne_zero_iff, and_iff_left (factors_ne_zero χ.modulus ψ (by norm_num))]

theorem LFunction_eq_of_mask_nonprincipal
    (hχ : χ.residue ≠ 1) {s } (hs : 0 < s.re) :
    LFunction χ s = LFunction ψ s * factors χ.modulus ψ s := by
  have ha (η : Character) (hη : η.residue ≠ 1) :
      AnalyticOnNhd ℂ (LFunction η) {z : ℂ | 0 < z.re} := by
    apply (Complex.analyticOnNhd_iff_differentiableOn (Complex.isOpen_re_gt 0)).2
    intro z hz
    exact (LFunction_differentiableAt η (by intro h; simp [h] at hz)
      (Or.inr hη)).differentiableWithinAt
  apply Eq.symm
  apply Continuation.product_identity_on_halfPlane 0 1
    (LFunction ψ) (factors χ.modulus ψ) (LFunction χ) (ha ψ (fun h => hχ ((principal_iff_of_mask χ ψ hmask).mpr h))) (by
        apply (Complex.analyticOnNhd_iff_differentiableOn (Complex.isOpen_re_gt 0)).2
        exact (factors_differentiable _ _).differentiableOn) (ha χ hχ) _ hs
  grind [LFunction_eq_of_mask_right]

theorem LFunction_eq_of_mask_nonpole
    {s } (hs : 0 < s.re) (hpole : s ≠ 1 ∨ χ.residue ≠ 1) :
    LFunction χ s = LFunction ψ s * factors χ.modulus ψ s := by
  grind [LFunction_eq_of_mask, LFunction_eq_of_mask_nonprincipal]

end

theorem exists_primitive_zero {s }
    (hs : 0 < s.re) (hpole : s ≠ 1 ∨ χ.residue ≠ 1) (hz : LFunction χ s = 0) :
    ∃ ψ, FiniteFourier.IsPrimitiveOnIdeals ψ.residue ∧
      (s ≠ 1 ∨ ψ.residue ≠ 1) ∧ LFunction ψ s = 0 := by
  obtain ⟨ψ, _, hp, _, hmask⟩ := exists_primitive_character χ
  refine ⟨ψ, hp, ?_, ?_⟩
  · grind [principal_iff_of_mask]
  grind [LFunction_eq_of_mask_nonpole, factors_ne_zero]
