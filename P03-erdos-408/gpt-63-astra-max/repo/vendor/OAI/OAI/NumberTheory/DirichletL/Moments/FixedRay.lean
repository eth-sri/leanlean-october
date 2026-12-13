module

public import OAI.NumberTheory.DirichletL.Moments.Support
public import OAI.NumberTheory.DirichletL.Moments.Primary
public import OAI.NumberTheory.DirichletL.Hecke.RowClosure

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFixedRay
open scoped Classical
open CanonicalRowCompletion CanonicalQuadraticSieve CenteredMomentSupportedCorrelation
open RayFourExpansion CenteredMomentPrimary HeckeFamily HeckeRowClosure

section
variable (a : Eis) (ha : Supported ⟮a⟯)
include ha

theorem supported_coprime_four :
    IsCoprime (4 : Eis) a := by
  have hn := (supported_span_iff a).mp ha |>.2
  have h2 : IsCoprime (2 : Eis) a := CanonicalRowCompletion.negative_two_prime.irreducible.coprime_iff_not_dvd.mpr
      (by simpa only [neg_dvd] using hn) |>.of_isCoprime_of_dvd_left ⟨-1, by ring⟩
  have h4 : IsCoprime ((2 : Eis)^2) a := h2.pow_left
  simpa only [show (2 : Eis)^2 = 4 by norm_num] using h4

theorem supported_coprime_twelve :
    IsCoprime (12 : Eis) a := by
  have h36 : IsCoprime (36 : Eis) a := by
    convert supported_coprime_four a ha |>.mul_left <| ShortDraftCRT.nine_coprime_of_not_lambda_dvd a (supported_span_iff a |>.mp ha).1 using 1 ; norm_num
  exact h36.of_isCoprime_of_dvd_left ⟨3, by norm_num⟩

theorem supported_rayMask : rayMask a = 1 := by
  rw [rayMask, ite_eq_left <| CenteredMomentCommonSupport.isUnit_residue_of_coprime
    4 a <| supported_coprime_four a ha]

end

def phaseTable (D E : Eis) (r s : RayRing) : ℂ :=
  (QuadraticAllOddCRT.quadraticRaySign
    (QuadraticGaussRay.residueQuotientFour r) <| ActualEisensteinCoordinates.residue E : ℂ) *
  (QuadraticAllOddCRT.quadraticRaySign
    (QuadraticGaussRay.residueQuotientFour s) <| ActualEisensteinCoordinates.residue D : ℂ) *
  (QuadraticAllOddCRT.quadraticRaySign
    (QuadraticGaussRay.residueQuotientFour r) <| QuadraticGaussRay.residueQuotientFour s : ℂ)

theorem phaseTable_mk (D E a b : Eis) :
    phaseTable D E (Ideal.Quotient.mk _ a) (Ideal.Quotient.mk _ b) =
      sexticReciprocityPhase a E * star (sexticReciprocityPhase b D) *
        sexticReciprocityPhase a b := by
  simp only [phaseTable, QuadraticGaussRay.residueQuotientFour_mk,
    sexticReciprocityPhase, star_intCast]

theorem phaseTable_norm (D E : Eis) (r s : RayRing) : ‖phaseTable D E r s‖ ≤ 1 := by
  unfold phaseTable QuadraticAllOddCRT.quadraticRaySign
  split_ifs <;> norm_num

theorem phaseTable_expansion (D E a b : Eis)
    (ha : Supported ⟮a⟯) (hb : Supported ⟮b⟯) :
    sexticReciprocityPhase a E * star (sexticReciprocityPhase b D) *
        sexticReciprocityPhase a b =
      ∑ χ : RayCharacter, ∑ ξ : RayCharacter,
        pairCoeff (phaseTable D E) χ ξ * rayCharacter χ a * rayCharacter ξ b := by
  simpa only [supported_rayMask a ha, supported_rayMask b hb, one_mul,
    phaseTable_mk] using (pair_phase_expansion (phaseTable D E) a b)

theorem phaseTable_mass (D E : Eis) :
    (∑ χ : RayCharacter, ∑ ξ : RayCharacter, ‖pairCoeff (phaseTable D E) χ ξ‖) ≤ 256 := by
  simpa using pairCoeff_sum_norm_le (phaseTable D E) 1
    fun u v => phaseTable_norm D E u v

section
variable (χ : RayCharacter)

def primaryRayHom : Eis →* ℂ where
  toFun n := primaryIdealCharacter 4 χ ⟮n⟯
  map_one' := by simp [← Ideal.one_eq_top]
  map_mul' x y := by rw [← Ideal.span_singleton_mul_span_singleton, map_mul]

theorem primaryRayHom_primary (a : Eis) (hp : λ₀^2 ∣ a - 1) :
    primaryRayHom χ a = rayCharacter χ a := by
  change χ (Ideal.Quotient.mk _ <| CompletedGauss.primaryGenerator ⟮a⟯) = _
  rw [CompletedGauss.primaryGenerator_span a (CubicJacobiGlobal.primary_ne_zero a hp) hp]
  rfl

theorem primaryRayHom_unit_mul (u : Eisˣ) (a : Eis) :
    primaryRayHom χ ((u : Eis) * a) = primaryRayHom χ a := by
  change primaryIdealCharacter 4 χ ⟮(u : Eis) * a⟯ = _
  rw [Ideal.span_singleton_mul_left_unit u.isUnit]
  rfl

theorem primaryRayHom_periodic :
    CanonicalCoefficientClass.FactorsModulo ⟮(12 : Eis)⟯ <| primaryRayHom χ := by
  let F := χ.toMonoidHom.comp (Ideal.Quotient.mk ⟮(4 : Eis)⟯).toMonoidHom
  refine periodic_of_primary _ ?_ _ F ?_ (primaryRayHom_unit_mul χ) ?_ ?_
  · apply Ideal.span_singleton_le_span_singleton.mpr
    exact ActualEisensteinCubic.lambda_sq_dvd_three.trans ⟨4, by norm_num⟩
  · intro x y hxy
    apply congrArg χ
    apply Ideal.Quotient.eq.mpr
    apply Ideal.mem_span_singleton.mpr
    exact (show (4 : Eis) ∣ 12 from ⟨3, by norm_num⟩).trans <| Ideal.mem_span_singleton.mp hxy
  · intro x hx
    have hz : CompletedGauss.primaryGenerator ⟮x⟯ = 0 := by
      by_contra hn
      exact PrimaryIdealUnitReindex.primaryGenerator_span_ne_zero_iff x |>.mp hn hx
    change χ (Ideal.Quotient.mk _ <| CompletedGauss.primaryGenerator ⟮x⟯) = 0
    let := Fintype.one_lt_card_iff_nontrivial.mp <| by rw [rayRing_card]; norm_num
    rw [hz, map_zero, MulChar.map_zero]
  · exact primaryRayHom_primary χ

def primaryRayCharacter : Character :=
  rowCharacter ⟮(12 : Eis)⟯ (Ideal.span_singleton_eq_bot.not.mpr <| by norm_num)
    (primaryRayHom χ) (primaryRayHom_periodic χ) <| by
      intro u
      simpa using primaryRayHom_unit_mul χ u 1

@[simp] theorem primaryRayCharacter_modulus :
    (primaryRayCharacter χ).modulus = ⟮(12 : Eis)⟯ := rfl

theorem primaryRayCharacter_primary (a : Eis)
    (ha : Supported ⟮a⟯) (hp : λ₀^2 ∣ a - 1) :
    elementCoeff (primaryRayCharacter χ) a = rayCharacter χ a := by
  rw [primaryRayCharacter, elementCoeff_rowCharacter,
    ite_eq_left <| CenteredMomentCommonSupport.isUnit_residue_of_coprime
      12 a <| supported_coprime_twelve a ha, primaryRayHom_primary χ a hp]

end

theorem completeSupportExtension_separated (D E h a b : Eis)
    (hD : Supported ⟮D⟯) (hE : Supported ⟮E⟯)
    (ha : Supported ⟮a⟯) (hb : Supported ⟮b⟯) :
    completeSupportExtension D E hD hE h a b =
      actualCorrelation D E hD hE h *
        ∑ χ : RayCharacter, ∑ ξ : RayCharacter,
          pairCoeff (phaseTable D E) χ ξ *
            (rayCharacter χ a * idealRowHom h ⟮a⟯) *
            (rayCharacter ξ b * star (idealRowHom (-h) ⟮b⟯)) := by
  rw [completeSupportExtension]
  have he := phaseTable_expansion D E a b ha hb
  calc
    _ = actualCorrelation D E hD hE h *
        (sexticReciprocityPhase a E * star (sexticReciprocityPhase b D) *
          sexticReciprocityPhase a b) *
        idealRowHom h ⟮a⟯ * star (idealRowHom (-h) ⟮b⟯) := by ring
    _ = _ := by
      rw [he]
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro χ _
      apply Finset.sum_congr rfl
      intro ξ _
      ring

end OAI.SevenEighths.CenteredMomentFixedRay
