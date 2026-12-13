module

public import OAI.NumberTheory.DirichletL.Hecke.RayFamily

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckePrincipalResidue
open scoped Classical
open HeckeFamily HeckeCharacterAnalytic HeckeCoordinates

section
variable (χ : Character) (hχ : χ.residue=1)
include hχ

theorem coefficients_sum_positive :
    ∃ c : ℝ, 0<c ∧ (∑ a, coefficients χ a)=(c : ℂ) := by
  let :=
    Ring.HasFiniteQuotients.finiteQuotient χ.modulus_ne_bot
  let : Fintype <| O ⧸ χ.modulus := Fintype.ofFinite _
  let e := Equiv.prodCongr (finCastEquiv χ.period) <| finCastEquiv χ.period
  have heq : (∑ a, coefficients χ a) =
      (Nat.card (coordinateQuotientHom χ).ker : ℂ) *
        (Fintype.card (O ⧸ χ.modulus)ˣ : ℂ) := Eq.trans
      (by
        apply Finset.sum_congr rfl
        intro a _
        exact coefficients_eq_quotient_character χ a)
      <| Eq.trans
        (e.bijective.sum_comp fun a => χ.residue <| coordinateQuotientHom χ a)
        <| by
        rw [sum_comp_additiveHom _ <| coordinateQuotientHom_surjective χ, hχ,
          MulChar.sum_one_eq_card_units]
  refine ⟨(Nat.card (coordinateQuotientHom χ).ker : ℝ) * Fintype.card (O ⧸ χ.modulus)ˣ, ?_, ?_⟩
  · exact mul_pos (Nat.cast_pos.mpr <| Nat.card_pos (α := coordinateQuotientHom χ |>.ker))
      <| Nat.cast_pos.mpr <| Fintype.card_pos (α := (O ⧸ χ.modulus)ˣ)
  · simpa only [Complex.ofReal_mul, Complex.ofReal_natCast] using heq

theorem principal_residue_positive :
    ∃ R : ℝ, 0<R ∧ HeckeOrigin.poleRemoved χ 1=(R : ℂ) := by
  obtain ⟨c,hc,he⟩ := coefficients_sum_positive χ hχ
  have hN : (0 : ℝ)<χ.period := Nat.cast_pos.mpr <| NeZero.pos χ.period
  let d := ((χ.period : ℝ)^2)^(-(1/2 : ℝ)) *
    (3*(χ.period : ℝ)^2)^(-(1/2 : ℝ))
  refine ⟨Real.pi*(2*d*c)/6, by positivity, ?_⟩
  rw [HeckeOrigin.poleRemoved_one, HeckeReciprocal.regularizedL_at_one,
    HeckeTheta.pair_g₀, he]
  simp only [HeckeTheta.dualScalar, d, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat]

end

theorem fixed_principal_residue_positive (M : Ideal O) [NeZero M] :
    ∃ R : ℝ, 0<R ∧ HeckeOrigin.poleRemoved (HeckeRayFamily.character M 1) 1=(R : ℂ) :=
  principal_residue_positive _ rfl

end OAI.SevenEighths.HeckePrincipalResidue
