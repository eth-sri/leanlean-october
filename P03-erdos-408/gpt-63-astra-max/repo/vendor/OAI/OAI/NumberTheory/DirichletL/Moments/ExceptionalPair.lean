module

public import OAI.NumberTheory.DirichletL.Moments.FixedRay
public import OAI.NumberTheory.DirichletL.CenteredExceptionalProfile
public import OAI.NumberTheory.DirichletL.Hecke.UnitRows

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentChildRows
open scoped Classical
open CanonicalQuadraticSieve HeckeFamily CenteredMomentFixedRay RayFourExpansion

variable (η : Character)

section
variable (χ : RayCharacter)

def childCharacter : Character :=
  η.product <| primaryRayCharacter χ

@[simp] theorem childCharacter_modulus :
    (childCharacter η χ).modulus = η.modulus ⊓ ⟮(12 : Eis)⟯ := rfl

theorem childCharacter_primary (n : Eis)
    (hn : Supported ⟮n⟯) (hp : λ₀^2 ∣ n - 1) :
    elementCoeff (childCharacter η χ) n = elementCoeff η n * rayCharacter χ n := by
  rw [childCharacter, elementCoeff_product, primaryRayCharacter_primary χ n hn hp]

end

section
variable (e : Eis) (he : elementCoeff η e ≠ 0)
include he

theorem old_coefficient_nonzero_coprime : IsCoprime ⟮e⟯ η.modulus :=
  IdealCharacter.isUnit_mk_iff_isCoprime _ _ |>.mp <| MulChar.apply_ne_zero_iff.mp he

theorem old_coefficient_prime_coprime (P : EisIdeal) (hP : P ∣ ⟮e⟯) :
    IsCoprime η.modulus P :=
  old_coefficient_nonzero_coprime η e he |>.symm.of_isCoprime_of_dvd_right hP

end

theorem childCharacter_coprime (χ : RayCharacter) (Q P : EisIdeal)
    (hQ : Q ≤ ⟮(72 : Eis)⟯) (hQP : IsCoprime Q P)
    (hηP : IsCoprime η.modulus P) : IsCoprime (childCharacter η χ).modulus P := by
  have h12 : IsCoprime ⟮(12 : Eis)⟯ P :=
    hQP.of_isCoprime_of_dvd_left <| Ideal.dvd_iff_le.mpr <| hQ.trans
      <| Ideal.span_singleton_le_span_singleton.mpr ⟨6, by norm_num⟩
  exact hηP.mul_left h12 |>.of_isCoprime_of_dvd_left
    <| Ideal.dvd_iff_le.mpr Ideal.mul_le_inf

theorem separated_exceptional_count (χ : RayCharacter)
    (Q : EisIdeal) (hQ0 : Q ≠ 0) (hQ : Q ≠ ⊤) (hQ72 : Q ≤ ⟮(72 : Eis)⟯)
    (m A e : Eis) (hm : m ≠ 0) (hA : A ≠ 0) (hmLam : λ₀ ∣ m) (hm2 : (2 : Eis) ∣ m)
    (he : elementCoeff η e ≠ 0) (T : Finset Eis) (hT : ∀ z ∈ T, z ≠ 0)
    (hex : ∀ z ∈ T, CenteredExceptionalProfile.FixedInducingRow (childCharacter η χ) Q m A z)
    (D : EisIdeal) (hD : Squarefree D)
    (hgood : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors D,
      λ₀ ∉ P ∧ (2 : Eis) ∉ P ∧ IsCoprime Q P ∧ P ∣ ⟮e⟯ ∧
        CenteredExceptionalCount.valuation ⟮A⟯ P % 6 = 2)
    (Z C M F : ℝ) (hZ : 0 < Z) (hC : 0 ≤ C)
    (hDnorm : Z ^ (F / 2) ≤ 𝒩 D)
    (hN : ∀ z ∈ T, 𝒩 ⟮z⟯ ≤ C * Z ^ M) :
    (T.card : ℝ) ≤ 768 * (6 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors Q).toFinset.card *
      C ^ᵣ (1 / 6) * Z ^ ((M - 2 * F) / 6) := by
  apply CenteredExceptionalProfile.fixed_support_exceptional_count
    (childCharacter η χ) Q hQ0 hQ hQ72 m A hm hA hmLam hm2 T hT hex D hD
      ?_ Z C M F hZ hC hDnorm hN
  intro P hP
  obtain ⟨hg,h2,hQP,hPe,hval⟩ := hgood P hP
  exact ⟨hg,h2,hQP,childCharacter_coprime η χ Q P hQ72 hQP
    <| old_coefficient_prime_coprime η e he P hPe,hval⟩

end OAI.SevenEighths.CenteredMomentChildRows

namespace OAI.SevenEighths.CenteredMomentExceptionalPair
open scoped Classical
open HeckeFamily CenteredExceptionalProfile CenteredMomentChildRows CenteredMomentFixedRay
open CanonicalRowCompletion RayFourExpansion

theorem idealCoeff_ne_zero_iff (χ : Character) (I : HeckeIdeal) :
    idealCoeff χ I ≠ 0 ↔ I ≠ ⊥ ∧ IsCoprime I χ.modulus := by
  change (if I = ⊥ then 0 else χ.residue
    <| Ideal.Quotient.mk χ.modulus <| Submodule.IsPrincipal.generator I) ≠ 0 ↔ _
  by_cases hI : I = ⊥
  · simp [*]
  · rw [ite_eq_right hI]
    have he : χ.residue (Ideal.Quotient.mk χ.modulus <| Submodule.IsPrincipal.generator I) ≠ 0 ↔
        IsUnit (Ideal.Quotient.mk χ.modulus <| Submodule.IsPrincipal.generator I) := MulChar.apply_ne_zero_iff
    rw [IdealCharacter.isUnit_mk_iff_isCoprime,Ideal.span_singleton_generator] at he
    exact he.trans (and_iff_right hI).symm

theorem fixed_primitive_product (χ ψ τ : Character) (h : InducedBy χ ψ)
    (Q : HeckeIdeal) (hψ : Q ≤ ψ.modulus) (hτ : Q ≤ τ.modulus) :
    ∃ ρ : Character, FiniteFourier.IsPrimitiveOnIdeals ρ.residue ∧
      Q ≤ ρ.modulus ∧ InducedBy (χ.product τ) ρ := by
  obtain ⟨ρ,hmod,hprim,hnorm,hmask⟩ := exists_primitive_product_character ψ τ
  refine ⟨ρ,hprim,le_inf hψ hτ |>.trans hmod,?_⟩
  intro I
  by_cases hI : I = 0
  · simp only [hI,idealCoeff_zero,ite_self]
  by_cases hc : IsCoprime I (χ.product τ).modulus
  · have hn := idealCoeff_ne_zero_iff (χ.product τ) I |>.mpr ⟨hI,hc⟩
    rw [idealCoeff_product] at hn
    have he : idealCoeff χ I = idealCoeff ψ I := by rw [h I,ite_eq_left ((idealCoeff_ne_zero_iff χ I).mp (left_ne_zero_of_mul hn) |>.2)]
    have hcψ := (idealCoeff_ne_zero_iff (ψ.product τ) I).mp (by
      rw [idealCoeff_product,← he]
      exact hn) |>.2
    change IsCoprime I (ψ.modulus ⊓ τ.modulus) at hcψ
    rw [ite_eq_left hc,idealCoeff_product,he,hmask I,ite_eq_left hcψ]
  · rw [show idealCoeff (χ.product τ) I = 0 by
        by_contra hn
        exact hc (idealCoeff_ne_zero_iff (χ.product τ) I |>.mp hn).2,ite_eq_right hc]

theorem fixedInducingRow_of_product (η₁ η₂ τ : Character) (Q : HeckeIdeal)
    (m A z₁ z₂ : HeckeO) (hτ : Q ≤ τ.modulus)
    (he : ∀ n, rowTwist (HeckeRowClosure.elementHom η₂) m 1 (A*z₂) n =
      rowTwist (HeckeRowClosure.elementHom η₁) m 1 (A*z₁) n * elementCoeff τ n)
    (hx : FixedInducingRow η₁ Q m A z₁) : FixedInducingRow η₂ Q m A z₂ := by
  obtain ⟨χ,ψ,hprim,hind,hQ,hrow⟩ := hx
  obtain ⟨ρ,hρ,hQρ,hindρ⟩ := fixed_primitive_product χ ψ τ hind Q hQ hτ
  refine ⟨χ.product τ,ρ,hρ,hindρ,hQρ,?_⟩
  intro n
  rw [elementCoeff_product,hrow n,he n]

def rayRatio (χ ξ : RayCharacter) : Character :=
  primaryRayCharacter χ |>.inverse.product <| primaryRayCharacter ξ

theorem childCharacter_ratio (η : Character) (χ ξ : RayCharacter) (n : HeckeO) :
    elementCoeff (childCharacter η ξ) n =
      elementCoeff (childCharacter η χ) n * elementCoeff (rayRatio χ ξ) n := by
  simp only [childCharacter,rayRatio,elementCoeff_product,elementCoeff_inverse]
  by_cases hn : IsUnit (Ideal.Quotient.mk ⟮(12 : HeckeO)⟯ n)
  · have hχ : elementCoeff (primaryRayCharacter χ) n ≠ 0 :=
      MulChar.apply_ne_zero_iff.mpr hn
    field_simp
  · have hz (ψ : RayCharacter) : elementCoeff (primaryRayCharacter ψ) n = 0 :=
      MulChar.map_nonunit _ hn
    rw [hz χ,hz ξ]
    ring

def reflectionRatio (χ ξ : RayCharacter) : Character :=
  rayRatio χ ξ |>.product <| HeckeUnitRows.character (-1 : HeckeOˣ)

theorem reflectionRatio_modulus (χ ξ : RayCharacter) (Q : HeckeIdeal)
    (hQ : Q ≤ ⟮(72 : HeckeO)⟯) : Q ≤ (reflectionRatio χ ξ).modulus := by
  refine le_inf (le_inf ?_ ?_) ?_
  · exact hQ.trans <| Ideal.span_singleton_le_span_singleton.mpr ⟨6,by norm_num⟩
  · exact hQ.trans <| Ideal.span_singleton_le_span_singleton.mpr ⟨6,by norm_num⟩
  · exact hQ.trans <| Ideal.span_singleton_le_span_singleton.mpr ⟨2,by norm_num⟩

end OAI.SevenEighths.CenteredMomentExceptionalPair
