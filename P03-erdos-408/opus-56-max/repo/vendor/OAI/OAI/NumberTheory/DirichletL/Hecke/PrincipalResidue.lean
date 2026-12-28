module

public import OAI.NumberTheory.DirichletL.Hecke.RayFamily

public section

namespace OAI

open scoped Classical

namespace SevenEighths.HeckePrincipalResidue

open HeckeFamily HeckeCharacterAnalytic HeckeCoordinates

theorem principal_residue_positive (χ) (hχ : χ.residue=1) :
    ∃ R : ℝ, 0<R ∧ HeckeOrigin.poleRemoved χ 1= R := by
  obtain ⟨c,hc,he⟩ := show ∃ c : ℝ, 0<c ∧ ∑ a, coefficients χ a =(c : ℂ) by
      let : Finite (O ⧸ χ.modulus) :=
        Ring.HasFiniteQuotients.finiteQuotient χ.modulus_ne_bot
      let : Fintype (O ⧸ χ.modulus) := Fintype.ofFinite _
      let e := Equiv.prodCongr (finCastEquiv χ.period) (finCastEquiv χ.period)
      refine ⟨Nat.card (coordinateQuotientHom χ).ker * Fintype.card (O ⧸ χ.modulus)ˣ, ?_, ?_⟩
      · exact mul_pos (Nat.cast_pos.mpr (Nat.card_pos (α := (coordinateQuotientHom χ).ker)))
          (Nat.cast_pos.mpr (Fintype.card_pos (α := (O ⧸ χ.modulus)ˣ)))
      · simpa  using show ∑ a, coefficients χ a = (Nat.card (coordinateQuotientHom χ).ker : ℂ) * (Fintype.card (O ⧸ χ.modulus)ˣ : ℂ) by
          calc
            _ = ∑ a, χ.residue (coordinateQuotientHom χ (e a)) := by
              apply Finset.sum_congr rfl
              intro a _
              exact coefficients_eq_quotient_character χ a
            _ = ∑ a : ZMod χ.period × ZMod χ.period,
                χ.residue (coordinateQuotientHom χ a) :=
              e.bijective.sum_comp (fun a => χ.residue (coordinateQuotientHom χ a))
            _ = _ := by
              rw [sum_comp_additiveHom _ (coordinateQuotientHom_surjective χ), hχ,
                MulChar.sum_one_eq_card_units]
  have hN : 0<χ.period := Nat.cast_pos.mpr (NeZero.pos χ.period)
  let d : ℝ := ((χ.period : ℝ)^2)^(-(1/2 : ℝ)) *
    (3*(χ.period : ℝ)^2)^(-(1/2 : ℝ))
  refine ⟨Real.pi*(2*d*c)/6, by positivity, ?_⟩
  rw [HeckeOrigin.poleRemoved_one, HeckeReciprocal.regularizedL_at_one,
    HeckeTheta.pair_g₀, he]
  simp only [HeckeTheta.dualScalar, d, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
