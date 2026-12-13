module

public import OAI.NumberTheory.DirichletL.Hecke.PrimeScale
public import OAI.NumberTheory.DirichletL.Hecke.RowNonprincipal

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckePrimeNonprincipal
open scoped Classical
open HeckeFamily HeckeRowClosure CanonicalRowCompletion

theorem inverse_twist_elementCoeff (η χ θ : Character) (m f z : O)
    (hχ : ∀ n, elementCoeff χ n=rowTwist (elementHom η) m f z n) (n : O) :
    elementCoeff ((χ.inverse.product θ).inverse) n =
      rowTwist (elementHom <| η.product θ.inverse) m f z n := by
  rw [elementCoeff_inverse,elementCoeff_product,elementCoeff_inverse,mul_inv_rev,inv_inv,hχ]
  change _ = elementCoeff (η.product θ.inverse) n * idealRowHom (m^6*f^4*z) ⟮n⟯
  rw [elementCoeff_product,elementCoeff_inverse]
  change (elementCoeff θ n)⁻¹ *
    (elementCoeff η n * idealRowHom (m^6*f^4*z) ⟮n⟯) = _
  ring

end OAI.SevenEighths.HeckePrimeNonprincipal

namespace OAI.SevenEighths.HeckeDetectorRelativePrime
open scoped Classical
open HeckeFamily

variable (ν : Character) (J : Ideal O)

theorem idealCoeff_ne_zero_of_coprime
    (hJ : J≠0) (hc : IsCoprime J ν.modulus) : idealCoeff ν J≠0 := by
  have hg := ConcretePrimeRowBridge.idealGenerator_ne_zero J hJ
  rw [←ConcretePrimeRowBridge.span_idealGenerator J,idealCoeff_span ν hg]
  apply MulChar.apply_ne_zero_iff.mpr
  apply IdealCharacter.isUnit_mk_iff_isCoprime ν.modulus _ |>.mpr
  simpa only [ConcretePrimeRowBridge.span_idealGenerator] using hc

theorem idealCoeff_inverse :
    idealCoeff ν.inverse J=(idealCoeff ν J)⁻¹ := by
  by_cases hJ : J=0
  · subst J
    simp only [map_zero,inv_zero]
  have hg := ConcretePrimeRowBridge.idealGenerator_ne_zero J hJ
  rw [←ConcretePrimeRowBridge.span_idealGenerator J,idealCoeff_span ν.inverse hg,
    idealCoeff_span ν hg,HeckeFamily.elementCoeff_inverse]

end OAI.SevenEighths.HeckeDetectorRelativePrime
