module

public import OAI.NumberTheory.DirichletL.Hecke.IdealBridge

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeFamily
open scoped Classical

private instance : IsPrincipalIdealRing O := IsCyclotomicExtension.Rat.three_pid K

theorem idealCoeff_product (χ ψ : Character) (I : Ideal O) :
    idealCoeff (χ.product ψ) I = idealCoeff χ I * idealCoeff ψ I :=
  IdealCharacter.ofResidue_product _ _ _ _ _ _ I

theorem exists_primitive_character (χ : Character) :
    ∃ ψ : Character,
      χ.modulus ≤ ψ.modulus ∧
      FiniteFourier.IsPrimitiveOnIdeals ψ.residue ∧
      ψ.modulus.absNorm ≤ χ.modulus.absNorm ∧
      ∀ I : Ideal O, idealCoeff χ I =
        if IsCoprime I χ.modulus then idealCoeff ψ I else 0 := by
  let :=
    Ring.HasFiniteQuotients.finiteQuotient χ.modulus_ne_bot
  obtain ⟨M, φ, hφ, hM, hM₀, hprim, hnorm, hmask, _⟩ :=
    IdealCharacter.exists_primitive_associate χ.modulus χ.residue χ.unit_trivial
  exact ⟨Character.ofResidue M hM₀ φ hφ, hM, hprim, hnorm, hmask⟩

theorem exists_primitive_product_character (χ ψ : Character) :
    ∃ ρ : Character,
      χ.modulus ⊓ ψ.modulus ≤ ρ.modulus ∧
      FiniteFourier.IsPrimitiveOnIdeals ρ.residue ∧
      ρ.modulus.absNorm ≤ χ.modulus.absNorm * ψ.modulus.absNorm ∧
      ∀ I : Ideal O, idealCoeff χ I * idealCoeff ψ I =
        if IsCoprime I (χ.modulus ⊓ ψ.modulus) then idealCoeff ρ I else 0 := by
  let :=
    Ring.HasFiniteQuotients.finiteQuotient χ.modulus_ne_bot
  let :=
    Ring.HasFiniteQuotients.finiteQuotient ψ.modulus_ne_bot
  obtain ⟨M, φ, hφ, hM, hM₀, hprim, hnorm, hmask, _⟩ :=
    IdealCharacter.exists_primitive_product_associate χ.modulus ψ.modulus
      χ.residue ψ.residue χ.unit_trivial ψ.unit_trivial
  exact ⟨Character.ofResidue M hM₀ φ hφ, hM, hprim, hnorm, hmask⟩

end OAI.SevenEighths.HeckeFamily

namespace OAI.SevenEighths.HeckeRowClosure
open scoped Classical
open HeckeFamily

section
variable (M : Ideal O)

theorem periodic_of_primary (hM : M ≤ ⟮λ₀ ^ 2⟯) (G F : O →* ℂ)
    (hF : CanonicalCoefficientClass.FactorsModulo M F)
    (hu : ∀ (u : Oˣ) x, G ((u : O) * x) = G x)
    (hz : ∀ x, λ₀ ∣ x → G x = 0)
    (hagree : ∀ x, λ₀ ^ 2 ∣ x - 1 → G x = F x) :
    CanonicalCoefficientClass.FactorsModulo M G := by
  intro x y hxy
  have hdiff := Ideal.mem_span_singleton.mp <| hM hxy
  have hdiff' := dvd_pow_self λ₀ (by decide : 2 ≠ 0) |>.trans hdiff
  by_cases hx : λ₀ ∣ x
  · have hy : λ₀ ∣ y := by
      convert dvd_sub hx hdiff' using 1 ; ring
    simp [*]
  · have hspec := CompletedGauss.primaryGenerator_spec ⟮x⟯ (PrimaryIdealUnitReindex.primaryGenerator_span_ne_zero_iff x |>.mpr hx)
    obtain ⟨u, hu'⟩ := Ideal.span_singleton_eq_span_singleton.mp hspec.1.symm
    have hp : λ₀ ^ 2 ∣ (u : O) * x - 1 := by
      have hp' : λ₀ ^ 2 ∣ CompletedGauss.primaryGenerator ⟮x⟯ - 1 := hspec.2
      rwa [mul_comm, hu']
    rw [← hu u x, ← hu u y, hagree _ hp, hagree _ <| by
      have hd := hdiff.trans <| dvd_mul_left (x-y) (u : O)
      convert dvd_sub hp hd using 1 ; ring]
    apply hF
    simpa only [mul_sub] using M.mul_mem_left (u : O) hxy

section
variable (G : O →* ℂ) (hG : CanonicalCoefficientClass.FactorsModulo M G)

def quotientRow : (O ⧸ M) →* ℂ where
  toFun x := Quotient.liftOn' x G fun a b hab => hG a b <| M.quotientRel_def.mp hab
  map_one' := G.map_one
  map_mul' x y := by
    refine Quotient.inductionOn₂' x y ?_
    exact G.map_mul

@[simp] theorem quotientRow_mk (z : O) :
    quotientRow M G hG (Ideal.Quotient.mk M z) = G z := rfl

def residueRow : MulChar (O ⧸ M) ℂ :=
  MulChar.ofUnitHom <| Units.map <| quotientRow M G hG

theorem residueRow_mk (z : O) :
    residueRow M G hG (Ideal.Quotient.mk M z) =
      if IsUnit <| Ideal.Quotient.mk M z then G z else 0 := rfl

end

variable (hM : M ≠ ⊥) (G : O →* ℂ) (hG : CanonicalCoefficientClass.FactorsModulo M G)
  (hu : ∀ u : Oˣ, G (u : O) = 1)

def rowCharacter : Character :=
  Character.ofResidue M hM (residueRow M G hG) <| by
    intro u
    rw [residueRow_mk, ite_eq_left <| u.isUnit.map <| Ideal.Quotient.mk M, hu]

theorem elementCoeff_rowCharacter (z : O) :
    elementCoeff (rowCharacter M hM G hG hu) z =
      if IsUnit <| Ideal.Quotient.mk M z then G z else 0 := residueRow_mk M G hG z

end

section
variable (η : Character)

def elementHom : O →* ℂ where
  toFun := elementCoeff η
  map_one' := elementCoeff_one η
  map_mul' := elementCoeff_mul η

theorem elementHom_periodic :
    CanonicalCoefficientClass.FactorsModulo η.modulus <| elementHom η := by
  intro x y hxy
  apply congrArg η.residue
  exact Ideal.Quotient.eq.mpr hxy

theorem elementHom_norm (x : O) : ‖elementHom η x‖ ≤ 1 := by
  let := Ring.HasFiniteQuotients.finiteQuotient η.modulus_ne_bot
  let : Fintype <| O ⧸ η.modulus := Fintype.ofFinite _
  exact FiniteRayExpansion.norm_char_le_one η.residue _

section
variable (m f z : O)

theorem rowTwist_unit_mul (u : Oˣ) (n : O) :
    CanonicalRowCompletion.rowTwist (elementHom η) m f z ((u : O)*n) =
      CanonicalRowCompletion.rowTwist (elementHom η) m f z n := by
  change elementCoeff η ((u : O)*n) * CanonicalRowCompletion.idealRowHom (m^6*f^4*z) ⟮(u : O)*n⟯ = elementCoeff η n * CanonicalRowCompletion.idealRowHom (m^6*f^4*z) ⟮n⟯
  rw [elementCoeff_unit_mul, Ideal.span_singleton_mul_left_unit u.isUnit]

theorem rowTwist_unit (u : Oˣ) :
    CanonicalRowCompletion.rowTwist (elementHom η) m f z (u : O) = 1 := by
  simpa using rowTwist_unit_mul η m f z u 1

theorem rowTwist_periodic (hmLam : λ₀ ∣ m) (hm2 : (2 : O) ∣ m)
    (u : Oˣ) (a b : ℕ) (r : O)
    (hr : CanonicalQuadraticSieve.Supported ⟮r⟯)
    (hpr : λ₀ ^ 2 ∣ r-1) (hx : f^4*z = (u : O)*λ₀^a*(2 : O)^b*r) :
    CanonicalCoefficientClass.FactorsModulo
      (η.modulus * ⟮m⟯ * ⟮(72 : O)⟯ * ⟮r⟯)
      <| CanonicalRowCompletion.rowTwist (elementHom η) m f z := by
  refine periodic_of_primary _ ?_ _
    (CanonicalRowCompletion.actualPeriodicRow (elementHom η) m u a b r hr)
    (CanonicalRowCompletion.actualPeriodicRow_periodic _ _ (elementHom_periodic η) _ _ _ _ _ hr)
    (rowTwist_unit_mul η m f z) ?_ ?_
  · have hd72 : λ₀ ^ 2 ∣ (72 : O) := ActualEisensteinCubic.lambda_sq_dvd_three.trans ⟨24, by norm_num⟩
    exact Ideal.mul_le_left.trans Ideal.mul_le_right |>.trans
      <| Ideal.span_singleton_le_iff_mem _ |>.mpr <| Ideal.mem_span_singleton.mpr hd72
  · intro n hn
    apply CanonicalRowCompletion.rowTwist_zero_of_not_supported _ _ _ _ _ hmLam hm2
    intro hs
    exact CanonicalQuadraticSieve.supported_span_iff n |>.mp hs |>.1 hn
  · apply CanonicalRowCompletion.rowTwist_eq_actualPeriodicRow_primary <;> assumption

end

section
variable (m f z n : O) (hmLam : λ₀ ∣ m) (hm2 : (2 : O) ∣ m) (u : Oˣ) (a b : ℕ) (r : O)
  (hx : f^4*z = (u : O)*λ₀^a*(2 : O)^b*r)
  (hn : CanonicalRowCompletion.rowTwist (elementHom η) m f z n ≠ 0)
include hmLam hm2 hn

theorem rowTwist_nonzero_coprime :
    CanonicalQuadraticSieve.Supported ⟮n⟯ ∧ IsCoprime n (m^6*f^4*z) := by
  have hs : CanonicalQuadraticSieve.Supported ⟮n⟯ := by
    by_contra h
    exact hn <| CanonicalRowCompletion.rowTwist_zero_of_not_supported _ _ _ _ _ hmLam hm2 h
  refine ⟨hs, ?_⟩
  have hrow : CanonicalRowCompletion.idealRowHom (m^6*f^4*z) ⟮n⟯ ≠ 0 :=
    right_ne_zero_of_mul hn
  have hp := pow_ne_zero 6 hrow
  rw [← CanonicalRowCompletion.idealRowHom_argument_pow _ _ _ hs,
    CanonicalRowCompletion.idealRowHom_sixth_mask _ _ hs] at hp
  by_cases hc : IsCoprime ⟮n⟯ ⟮m^6*f^4*z⟯
  · exact Ideal.isCoprime_span_singleton_iff _ _ |>.mp hc
  · simp [hc] at hp

include hx in
theorem rowTwist_nonzero_unit :
    IsUnit <| Ideal.Quotient.mk
      (η.modulus * ⟮m⟯ * ⟮(72 : O)⟯ * ⟮r⟯) n := by
  obtain ⟨hs, hc⟩ := rowTwist_nonzero_coprime η m f z n hmLam hm2 hn
  have hm := hc.of_isCoprime_of_dvd_right ⟨m^5*f^4*z, by ring⟩
  have hr : IsCoprime n r := hc.of_isCoprime_of_dvd_right
    ⟨m^6*((u : O)*λ₀^a*(2 : O)^b), by
      grind⟩
  have h2 := hm.of_isCoprime_of_dvd_right hm2
  have h72 : IsCoprime n (72 : O) := by
    convert (h2.pow_right : IsCoprime n ((2 : O)^3)).mul_right (ShortDraftCRT.nine_coprime_of_not_lambda_dvd n
      (CanonicalQuadraticSieve.supported_span_iff n |>.mp hs).1).symm using 1 ; norm_num
  have hη : IsCoprime ⟮n⟯ η.modulus := by
    apply IdealCharacter.isUnit_mk_iff_isCoprime _ _ |>.mp
    exact MulChar.apply_ne_zero_iff.mp <| left_ne_zero_of_mul hn
  rw [IdealCharacter.isUnit_mk_iff_isCoprime, IsCoprime.mul_right_iff,
    IsCoprime.mul_right_iff, IsCoprime.mul_right_iff]
  exact ⟨⟨⟨hη, Ideal.isCoprime_span_singleton_iff _ _ |>.mpr hm⟩,
    Ideal.isCoprime_span_singleton_iff _ _ |>.mpr h72⟩,
    Ideal.isCoprime_span_singleton_iff _ _ |>.mpr hr⟩

end

variable (m f z : O)

theorem exists_row_character (hm : m ≠ 0) (hf : f ≠ 0) (hz : z ≠ 0)
    (hmLam : λ₀ ∣ m) (hm2 : (2 : O) ∣ m) :
    ∃ χ : Character, ∀ n : O, elementCoeff χ n =
      CanonicalRowCompletion.rowTwist (elementHom η) m f z n := by
  obtain ⟨u, a, b, r, hr, hpr, hx, hM, _, _, _⟩ :=
    CanonicalRowCompletion.exists_actual_periodic_row (elementHom η) η.modulus
      η.modulus_ne_bot (elementHom_periodic η) (elementHom_norm η) m f z hm hf hz hmLam hm2
  let M := η.modulus * ⟮m⟯ * ⟮(72 : O)⟯ * ⟮r⟯
  let G := CanonicalRowCompletion.rowTwist (elementHom η) m f z
  refine ⟨rowCharacter M hM G (rowTwist_periodic η m f z hmLam hm2 u a b r hr hpr hx) <| rowTwist_unit η m f z, ?_⟩
  intro n
  rw [elementCoeff_rowCharacter]
  split_ifs with hn
  · rfl
  · exact Eq.symm <| not_not.mp fun h => hn <| rowTwist_nonzero_unit η m f z n hmLam hm2 u a b r hx h

def rowConductorBound : ℕ :=
  η.modulus.absNorm * ⟮m⟯.absNorm * ⟮(72 : O)⟯.absNorm *
    (⟮f⟯.absNorm ^ 4 * ⟮z⟯.absNorm)

theorem row_modulus_norm_le (hf : f ≠ 0) (hz : z ≠ 0) (u : Oˣ) (a b : ℕ) (r : O)
    (hx : f^4*z = (u : O)*λ₀^a*(2 : O)^b*r) :
    (η.modulus * ⟮m⟯ * ⟮(72 : O)⟯ * ⟮r⟯).absNorm ≤
      rowConductorBound η m f z := by
  have hprod : (⟮f^4*z⟯ : Ideal O) ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr <| mul_ne_zero (pow_ne_zero _ hf) hz
  let := Ring.HasFiniteQuotients.finiteQuotient hprod
  have hle : (⟮f^4*z⟯ : Ideal O) ≤ ⟮r⟯ := by
    apply Ideal.span_singleton_le_iff_mem _ |>.mpr
    apply Ideal.mem_span_singleton.mpr
    exact ⟨(u : O)*λ₀^a*(2 : O)^b, by rw [hx]; ring⟩
  have hn := FiniteConductor.absNorm_le_of_le hle
  rw [show (⟮f^4*z⟯ : Ideal O) = ⟮f⟯^4 * ⟮z⟯ by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton], map_mul, map_pow] at hn
  simpa only [rowConductorBound, map_mul] using
    Nat.mul_le_mul_left
      (η.modulus.absNorm * ⟮m⟯.absNorm * ⟮(72 : O)⟯.absNorm) hn

theorem exists_row_character_with_conductor
    (hm : m ≠ 0) (hf : f ≠ 0) (hz : z ≠ 0)
    (hmLam : λ₀ ∣ m) (hm2 : (2 : O) ∣ m) :
    ∃ χ : Character, χ.modulus.absNorm ≤ rowConductorBound η m f z ∧
      ∀ n : O, elementCoeff χ n =
        CanonicalRowCompletion.rowTwist (elementHom η) m f z n := by
  obtain ⟨u, a, b, r, hr, hpr, hx, hM, _, _, _⟩ :=
    CanonicalRowCompletion.exists_actual_periodic_row (elementHom η) η.modulus
      η.modulus_ne_bot (elementHom_periodic η) (elementHom_norm η) m f z hm hf hz hmLam hm2
  let M := η.modulus * ⟮m⟯ * ⟮(72 : O)⟯ * ⟮r⟯
  let G := CanonicalRowCompletion.rowTwist (elementHom η) m f z
  refine ⟨rowCharacter M hM G (rowTwist_periodic η m f z hmLam hm2 u a b r hr hpr hx) <| rowTwist_unit η m f z,
    row_modulus_norm_le η m f z hf hz u a b r hx, ?_⟩
  intro n
  rw [elementCoeff_rowCharacter]
  split_ifs with hn
  · rfl
  · exact Eq.symm <| not_not.mp fun h => hn <| rowTwist_nonzero_unit η m f z n hmLam hm2 u a b r hx h

end

theorem idealCoeff_eq_row (η χ : Character) (m f z : O)
    (heq : ∀ n : O, elementCoeff χ n =
      CanonicalRowCompletion.rowTwist (elementHom η) m f z n) (I : Ideal O) :
    idealCoeff χ I = idealCoeff η I * CanonicalRowCompletion.idealRowHom (m^6*f^4*z) I := by
  by_cases hI : I = 0
  · subst I
    rw [map_zero, map_zero, zero_mul]
  let n := ConcretePrimeRowBridge.idealGenerator I
  have hn := ConcretePrimeRowBridge.idealGenerator_ne_zero I hI
  rw [← ConcretePrimeRowBridge.span_idealGenerator I, idealCoeff_span χ hn, heq]
  rw [idealCoeff_span η hn]
  rfl

end OAI.SevenEighths.HeckeRowClosure
