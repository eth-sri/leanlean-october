module

public import OAI.NumberTheory.DirichletL.Descent.MarkedPhase
public import OAI.NumberTheory.DirichletL.Descent.Poisson

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open LocalReflectionBrackets

noncomputable section

lemma scalar_inverse_pair (a b c d : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (h : c*a*b=d) : a⁻¹*b⁻¹ = d⁻¹*c := by
  grind

variable {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (σ ε : Fˣ)

theorem marked_local_phase (B z : F)
    (he : B*z* σ * ε = -1) :
    (χ⁻¹ ^2) σ * phase χ ψ 0 ε =
      -tau χ ψ 2 *(χ (-1))⁻¹^2* χ B ^2* χ z ^2 := by
  have hh := congrArg χ he
  simp only [map_mul] at hh
  have hi := scalar_inverse_pair _ _ _ _ (MulChar.apply_ne_zero_iff.mpr σ.isUnit) (MulChar.apply_ne_zero_iff.mpr ε.isUnit) (MulChar.apply_ne_zero_iff.mpr isUnit_neg_one) hh
  simp only [phase, show 0 ≠ 4 by decide, ↓reduceIte,
    MulChar.pow_apply_coe, MulChar.inv_apply_eq_inv']
  grind

theorem residual_local_phase (A B z : F)
    (hsigma : (σ : F) = A*z) (he : B*z* σ * ε = -1) :
    (χ⁻¹ ^2) σ * phase χ ψ 1 ε =
      tau χ (ψ.mulShift (-1)) 1*tau χ ψ 3 *
        (χ (-1))⁻¹^3* χ A * χ B ^3* χ z ^4 := by
  have hh := congrArg χ he
  simp only [map_mul] at hh
  have hi := scalar_inverse_pair _ _ _ _ (MulChar.apply_ne_zero_iff.mpr σ.isUnit) (MulChar.apply_ne_zero_iff.mpr ε.isUnit) (MulChar.apply_ne_zero_iff.mpr isUnit_neg_one) hh
  have hsig : χ σ = χ A*χ z := by grind
  simp only [phase, show 1 ≠ 4 by decide, show 1 ≠ 0 by decide,
    ↓reduceIte, show 1+2 = 3 by decide,
    MulChar.pow_apply_coe, MulChar.inv_apply_eq_inv']
  grind
