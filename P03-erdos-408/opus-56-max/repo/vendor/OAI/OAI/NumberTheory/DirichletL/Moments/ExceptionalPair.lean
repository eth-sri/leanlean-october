module

public import OAI.NumberTheory.DirichletL.Moments.ChildRows
public import OAI.NumberTheory.DirichletL.Hecke.UnitRows

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentExceptionalPair

open HeckeFamily CenteredExceptionalProfile CenteredMomentChildRows CenteredMomentFixedRay CanonicalRowCompletion RayFourExpansion

local notation "O" => HeckeFamily.O

theorem idealCoeff_ne_zero_iff (χ) (I) :
    idealCoeff χ I ≠ 0 ↔ I ≠ ⊥ ∧ IsCoprime I χ.modulus := by
  change (if I = ⊥ then 0 else χ.residue
    (Ideal.Quotient.mk χ.modulus (Submodule.IsPrincipal.generator I))) ≠ 0 ↔ _
  by_cases hI : I = ⊥
  · grind
  · rw [ite_eq_right hI]
    have he : χ.residue (Ideal.Quotient.mk χ.modulus (Submodule.IsPrincipal.generator I)) ≠ 0 ↔
        IsUnit (Ideal.Quotient.mk χ.modulus (Submodule.IsPrincipal.generator I)) := MulChar.apply_ne_zero_iff
    rw [IdealCharacter.isUnit_mk_iff_isCoprime,Ideal.span_singleton_generator] at he
    grind

theorem fixedInducingRow_of_product (η₁ η₂ τ) (Q)
    (m A z₁ z₂ : O) (hτ : Q ≤ τ.modulus)
    (he : ∀ n, rowTwist (HeckeRowClosure.elementHom η₂) m 1 (A*z₂) n =
      rowTwist (HeckeRowClosure.elementHom η₁) m 1 (A*z₁) n * elementCoeff τ n)
    (hx : FixedInducingRow η₁ Q m A z₁) : FixedInducingRow η₂ Q m A z₂ := by
  obtain ⟨χ,ψ,hprim,hind,hQ,hrow⟩ := hx
  obtain ⟨ρ,hρ,hQρ,hindρ⟩ := show ∃ ρ : Character, FiniteFourier.IsPrimitiveOnIdeals ρ.residue ∧ Q ≤ ρ.modulus ∧ InducedBy (χ.product τ) ρ by
      obtain ⟨ρ,hmod,hprim,hnorm,hmask⟩ := show ∃ ρ : Character, ψ.modulus ⊓ τ.modulus ≤ ρ.modulus ∧ FiniteFourier.IsPrimitiveOnIdeals ρ.residue ∧ ρ.modulus.absNorm ≤ ψ.modulus.absNorm * τ.modulus.absNorm ∧ ∀ I : Ideal OAI.SevenEighths.HeckeFamily.O, idealCoeff ψ I * idealCoeff τ I = if IsCoprime I (ψ.modulus ⊓ τ.modulus) then idealCoeff ρ I else 0 by
          let : Finite (OAI.SevenEighths.HeckeFamily.O ⧸ ψ.modulus) :=
            Ring.HasFiniteQuotients.finiteQuotient ψ.modulus_ne_bot
          let : Finite (OAI.SevenEighths.HeckeFamily.O ⧸ τ.modulus) :=
            Ring.HasFiniteQuotients.finiteQuotient τ.modulus_ne_bot
          obtain ⟨M, φ, hφ, hM, hM₀, hprim, hnorm, hmask, _⟩ :=
            IdealCharacter.exists_primitive_product_associate ψ.modulus τ.modulus
              ψ.residue τ.residue ψ.unit_trivial τ.unit_trivial
          exact ⟨Character.ofResidue M hM₀ φ hφ, hM, hprim, hnorm, hmask⟩
      refine ⟨ρ,hprim,(le_inf hQ hτ).trans hmod,?_⟩
      intro I
      by_cases hI : I = 0
      · grind
      by_cases hc : IsCoprime I (χ.product τ).modulus
      · have hn := (idealCoeff_ne_zero_iff _ I).mpr ⟨hI,hc⟩
        rw [idealCoeff_product] at hn
        have he : idealCoeff χ I = idealCoeff ψ I := by rw [hind I,ite_eq_left ((idealCoeff_ne_zero_iff χ I).mp (left_ne_zero_of_mul hn) |>.2)]
        have hcψ := (idealCoeff_ne_zero_iff _ I).mp (show idealCoeff (ψ.product τ) I ≠ 0 by
            rw [idealCoeff_product,← he]
            exact hn) |>.2
        change IsCoprime I (ψ.modulus ⊓ τ.modulus) at hcψ
        rw [ite_eq_left hc,idealCoeff_product,he,hmask I,ite_eq_left hcψ]
      grind [idealCoeff_ne_zero_iff]
  refine ⟨χ.product τ,ρ,hρ,hindρ,hQρ,?_⟩
  intro n
  rw [elementCoeff_product,hrow n,he n]

def rayRatio (χ ξ)  :=
  (primaryRayCharacter χ).inverse.product (primaryRayCharacter ξ)

theorem childCharacter_ratio (η) (χ ξ) (n) :
    elementCoeff (childCharacter η ξ) n =
      elementCoeff (childCharacter η χ) n * elementCoeff (rayRatio χ ξ) n := by
  simp only [childCharacter,rayRatio,elementCoeff_product,elementCoeff_inverse]
  by_cases hn : IsUnit (Ideal.Quotient.mk (Ideal.span {12}) n)
  · have hχ : elementCoeff (primaryRayCharacter χ) n ≠ 0 :=
      MulChar.apply_ne_zero_iff.mpr hn
    field_simp
  · have hz (ψ : RayCharacter) : elementCoeff (primaryRayCharacter ψ) n = 0 :=
      MulChar.map_nonunit _ hn
    grind

def reflectionRatio (χ ξ)  :=
  (rayRatio χ ξ).product (HeckeUnitRows.character (-1))
