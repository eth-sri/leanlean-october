module

public import OAI.NumberTheory.DirichletL.Hecke.ZeroSupremum

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.HeckeReciprocal

open HeckeFamily HeckeCharacterAnalytic HeckeCoordinates

theorem coefficients_sum_ne_zero_of_principal (χ) (hχ : χ.residue = 1) :
    ∑ a, coefficients χ a ≠ 0 := by
  let : Finite (O ⧸ χ.modulus) :=
    Ring.HasFiniteQuotients.finiteQuotient χ.modulus_ne_bot
  let : Fintype (O ⧸ χ.modulus) := Fintype.ofFinite _
  let e := Equiv.prodCongr (finCastEquiv χ.period) (finCastEquiv χ.period)
  rw [show ∑ a, coefficients χ a = Nat.card (coordinateQuotientHom χ).ker * Fintype.card (O ⧸ χ.modulus)ˣ by
      calc
        _ = _ := by
          apply Finset.sum_congr rfl
          intro a _
          exact coefficients_eq_quotient_character χ a
        _ = _ :=
          e.bijective.sum_comp (fun a => χ.residue (coordinateQuotientHom χ a))
        _ = _ := by
          rw [sum_comp_additiveHom _ (coordinateQuotientHom_surjective χ), hχ,
            MulChar.sum_one_eq_card_units]]
  apply mul_ne_zero
  · exact_mod_cast (Nat.card_pos (α := (coordinateQuotientHom χ).ker)).ne'
  simp

theorem dualScalar_ne_zero (N) [NeZero N] : HeckeTheta.dualScalar N ≠ 0 := by
  have hN : 0 < N := Nat.cast_pos.mpr (NeZero.pos N)
  unfold HeckeTheta.dualScalar
  apply mul_ne_zero <;> apply Complex.ofReal_ne_zero.mpr
  · positivity
  positivity

variable (χ : Character)

def regularizedL (s)  :=
  HeckeTheta.regularizedLatticeL (coefficients χ) s / 6

theorem regularizedL_eq {s } (h0 : s ≠ 0) (h1 : s ≠ 1) :
    regularizedL χ s = (s - 1) * LFunction χ s := by
  unfold regularizedL LFunction continuedLattice
  rw [HeckeTheta.regularizedLatticeL_eq _ h0 h1]
  ring

theorem regularizedL_at_one :
    regularizedL χ 1 = Real.pi * (HeckeTheta.pair (coefficients χ)).g₀ / 6 := by
  simp [regularizedL, HeckeTheta.regularizedLatticeL, HeckeTheta.regularizedCompleted]

theorem regularizedL_ne_zero_at_one (hχ : χ.residue = 1) :
    regularizedL χ 1 ≠ 0 := by
  rw [regularizedL_at_one]
  exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    (by
        rw [HeckeTheta.pair_g₀]
        grind [dualScalar_ne_zero, coefficients_sum_ne_zero_of_principal])) (by norm_num)

theorem regularizedL_differentiableAt {s } (h0 : s ≠ 0) :
    DifferentiableAt ℂ (regularizedL χ) s :=
  (HeckeTheta.regularizedLatticeL_differentiableAt _ h0).div_const 6

def reciprocal (s)  :=
  if χ.residue = 1 then (s - 1) / regularizedL χ s else (LFunction χ s)⁻¹

theorem reciprocal_eq_inv {s } (h0 : s ≠ 0) (h1 : s ≠ 1) :
    reciprocal χ s = (LFunction χ s)⁻¹ := by
  unfold reciprocal
  grind [regularizedL_eq]

theorem reciprocal_principal_one (hχ : χ.residue = 1) :
    reciprocal χ 1 = 0 := by simp [reciprocal, hχ]

theorem reciprocal_differentiableAt {s }
    (hs : HeckeZeroSupremum.beta < s.re) : DifferentiableAt ℂ (reciprocal χ) s := by
  have h0 : s ≠ 0 := by
    intro h
    simp only [h, Complex.zero_re] at hs
    linarith [HeckeZeroSupremum.half_le_beta]
  by_cases hχ : χ.residue = 1
  · rw [show reciprocal χ = fun z => (z - 1) / regularizedL χ z by
        funext z
        simp [reciprocal, hχ]]
    exact (differentiableAt_id.sub_const 1).div
      (regularizedL_differentiableAt χ h0) (by
          by_cases h1 : s = 1
          · subst s
            exact regularizedL_ne_zero_at_one χ hχ
          rw [regularizedL_eq χ (by
              intro h
              simp only [h, Complex.zero_re] at hs
              linarith [HeckeZeroSupremum.half_le_beta]) h1]
          exact mul_ne_zero (sub_ne_zero.mpr h1)
            (HeckeZeroSupremum.LFunction_ne_zero_of_beta_lt χ hs (Or.inl h1)))
  · rw [show reciprocal χ = fun z => (LFunction χ z)⁻¹ by
        funext z
        simp [reciprocal, hχ]]
    exact (LFunction_differentiableAt χ h0 (Or.inr hχ)).inv
      (HeckeZeroSupremum.LFunction_ne_zero_of_beta_lt χ hs (Or.inr hχ))
