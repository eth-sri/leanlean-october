module

public import OAI.NumberTheory.DirichletL.Hecke.IdealOperations

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.HeckeRowClosure

open HeckeFamily

section
variable (M : Ideal O)

theorem periodic_of_primary
    (hM : M ≤ Ideal.span {λ₀ ^ 2}) (G F : O →* ℂ)
    (hF : CanonicalCoefficientClass.FactorsModulo M F)
    (hu : ∀ (u : Oˣ) x, G ((u : O) * x) = G x)
    (hz : ∀ x, λ₀ ∣ x → G x = 0)
    (hagree : ∀ x, λ₀ ^ 2 ∣ x - 1 → G x = F x) :
    CanonicalCoefficientClass.FactorsModulo M G := by
  intro x y hxy
  have hdiff : λ₀ ^ 2 ∣ x - y := Ideal.mem_span_singleton.mp (hM hxy)
  by_cases hx : λ₀ ∣ x
  · have hy : λ₀ ∣ y := by
      convert dvd_sub hx ((dvd_pow_self λ₀ (by decide)).trans hdiff) using 1 ; ring
    grind
  · have hg := PrimaryIdealUnitReindex.primaryGenerator_span_ne_zero_iff x |>.mpr hx
    have hspec := CompletedGauss.primaryGenerator_spec (Ideal.span {x}) hg
    obtain ⟨u, hu'⟩ := Ideal.span_singleton_eq_span_singleton.mp hspec.1.symm
    have hp : λ₀ ^ 2 ∣ (u : O) * x - 1 := by
      have hp' : λ₀ ^ 2 ∣ CompletedGauss.primaryGenerator (Ideal.span {x}) - 1 := hspec.2
      grind
    rw [← hu u x, ← hu u y, hagree _ hp, hagree _ (by
        convert dvd_sub hp (hdiff.trans (dvd_mul_left (x-y) (u : O))) using 1
        ring)]
    apply hF
    simpa only [mul_sub] using M.mul_mem_left u hxy

section
variable (G : O →* ℂ) (hG : CanonicalCoefficientClass.FactorsModulo M G)

def quotientRow : (O ⧸ M) →* ℂ where
  toFun x := Quotient.liftOn' x G (fun a b hab => hG a b (M.quotientRel_def.mp hab))
  map_one' := G.map_one
  map_mul' x y := by
    refine Quotient.inductionOn₂' x y ?_
    exact G.map_mul

@[simp] theorem quotientRow_mk (z : O) :
    quotientRow M G hG (Ideal.Quotient.mk M z) = G z := rfl

def residueRow  :=
  MulChar.ofUnitHom (Units.map (quotientRow M G hG))

theorem residueRow_mk (z) :
    residueRow M G hG (Ideal.Quotient.mk M z) =
      if IsUnit (Ideal.Quotient.mk M z) then G z else 0 := by
  by_cases hz : IsUnit (Ideal.Quotient.mk M z)
  · obtain ⟨u, hu⟩ := hz
    rw [ite_eq_left (hu ▸ u.isUnit), ← hu]
    change MulChar.ofUnitHom (Units.map (quotientRow M G hG)) u = G z
    rw [MulChar.ofUnitHom_coe]
    change quotientRow M G hG u = G z
    rw [hu, quotientRow_mk]
  · rw [ite_eq_right hz]
    exact MulChar.map_nonunit _ hz

end

end

def rowCharacter (M : Ideal O) (hM : M ≠ ⊥) (G : O →* ℂ)
    (hG : CanonicalCoefficientClass.FactorsModulo M G)
    (hu : ∀ u : Oˣ, G (u : O) = 1) : Character :=
  Character.ofResidue M hM (residueRow M G hG) (by
    intro u
    rw [residueRow_mk, ite_eq_left (u.isUnit.map (Ideal.Quotient.mk M)), hu])

theorem elementCoeff_rowCharacter (M : Ideal O) (hM : M ≠ ⊥) (G : O →* ℂ)
    (hG : CanonicalCoefficientClass.FactorsModulo M G)
    (hu : ∀ u : Oˣ, G (u : O) = 1) (z) :
    elementCoeff (rowCharacter M hM G hG hu) z =
      if IsUnit (Ideal.Quotient.mk M z) then G z else 0 := residueRow_mk M G hG z

variable (η : Character)

def elementHom : O →* ℂ where
  toFun := elementCoeff η
  map_one' := elementCoeff_one η
  map_mul' := elementCoeff_mul η

theorem elementHom_periodic :
    CanonicalCoefficientClass.FactorsModulo η.modulus (elementHom η) := by
  intro x y hxy
  apply congrArg η.residue
  exact Ideal.Quotient.eq.mpr hxy

theorem elementHom_norm (x) : ‖elementHom η x‖ ≤ 1 := by
  let : Finite (O ⧸ η.modulus) := Ring.HasFiniteQuotients.finiteQuotient η.modulus_ne_bot
  let : Fintype (O ⧸ η.modulus) := Fintype.ofFinite _
  exact FiniteRayExpansion.norm_char_le_one η.residue _

section
variable (m f z : O)

section
variable (u : Oˣ)

theorem rowTwist_unit_mul (n : O) :
    CanonicalRowCompletion.rowTwist (elementHom η) m f z ((u : O)*n) =
      CanonicalRowCompletion.rowTwist (elementHom η) m f z n := by
  change elementCoeff η (u*n) * CanonicalRowCompletion.idealRowHom (m^6*f^4*z) (Ideal.span {u*n}) = elementCoeff η n * CanonicalRowCompletion.idealRowHom (m^6*f^4*z) (Ideal.span {n})
  rw [elementCoeff_unit_mul, Ideal.span_singleton_mul_left_unit u.isUnit]

theorem rowTwist_unit :
    CanonicalRowCompletion.rowTwist (elementHom η) m f z u = 1 := by
  simpa using rowTwist_unit_mul η m f z u 1

end

theorem rowTwist_periodic
    (hmLam : λ₀ ∣ m) (hm2 : 2 ∣ m)
    (u : Oˣ) (a b) (r : O)
    (hr : CanonicalQuadraticSieve.Supported (Ideal.span {r}))
    (hpr : λ₀ ^ 2 ∣ r-1) (hx : f^4*z = u *λ₀^a* 2 ^b*r) :
    CanonicalCoefficientClass.FactorsModulo
      (η.modulus * Ideal.span {m} * Ideal.span {(72 : O)} * Ideal.span {r})
      (CanonicalRowCompletion.rowTwist (elementHom η) m f z) := by
  refine periodic_of_primary _ ?_ _
    (CanonicalRowCompletion.actualPeriodicRow (elementHom η) m u a b r hr)
    (CanonicalRowCompletion.actualPeriodicRow_periodic _ _ (elementHom_periodic η) _ _ _ _ _ hr)
    (rowTwist_unit_mul η m f z) ?_ ?_
  · exact (Ideal.mul_le_left.trans Ideal.mul_le_right).trans
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr (ActualEisensteinCubic.lambda_sq_dvd_three.trans ⟨24, by norm_num⟩)))
  · intro n hn
    apply CanonicalRowCompletion.rowTwist_zero_of_not_supported _ _ _ _ _ hmLam hm2
    intro hs
    exact ((CanonicalQuadraticSieve.supported_span_iff n).mp hs).1 hn
  · exact CanonicalRowCompletion.rowTwist_eq_actualPeriodicRow_primary
      _ _ _ _ hmLam hm2 u a b r hr hpr hx

section
variable (n : O) (hmLam : λ₀ ∣ m) (hm2 : (2 : O) ∣ m)
include hmLam hm2

theorem rowTwist_nonzero_coprime
    (hn : CanonicalRowCompletion.rowTwist (elementHom η) m f z n ≠ 0) :
    CanonicalQuadraticSieve.Supported (Ideal.span {n}) ∧ IsCoprime n (m^6*f^4*z) := by
  have hs : CanonicalQuadraticSieve.Supported (Ideal.span {n}) := by
    by_contra h
    exact hn (CanonicalRowCompletion.rowTwist_zero_of_not_supported _ _ _ _ _ hmLam hm2 h)
  refine ⟨hs, ?_⟩
  have hp := pow_ne_zero 6 (show CanonicalRowCompletion.idealRowHom (m^6*f^4*z) (Ideal.span {n}) ≠ 0 from right_ne_zero_of_mul hn)
  rw [← CanonicalRowCompletion.idealRowHom_argument_pow _ _ _ hs,
    CanonicalRowCompletion.idealRowHom_sixth_mask _ _ hs] at hp
  by_cases hc : IsCoprime (Ideal.span {n}) (Ideal.span {m^6*f^4*z})
  · exact (Ideal.isCoprime_span_singleton_iff _ _).mp hc
  grind

theorem rowTwist_nonzero_unit
    (u : Oˣ) (a b) (r)
    (hx : f^4*z = u *λ₀^a* 2 ^b*r)
    (hn : CanonicalRowCompletion.rowTwist (elementHom η) m f z n ≠ 0) :
    IsUnit (Ideal.Quotient.mk
      (η.modulus * Ideal.span {m} * Ideal.span {(72 : O)} * Ideal.span {r}) n) := by
  obtain ⟨hs, hc⟩ := rowTwist_nonzero_coprime η m f z n hmLam hm2 hn
  have hm : IsCoprime n m := hc.of_isCoprime_of_dvd_right ⟨m^5*f^4*z, by ring⟩
  rw [IdealCharacter.isUnit_mk_iff_isCoprime, IsCoprime.mul_right_iff,
    IsCoprime.mul_right_iff, IsCoprime.mul_right_iff]
  exact ⟨⟨⟨by
      apply (IdealCharacter.isUnit_mk_iff_isCoprime _ _).mp
      exact MulChar.apply_ne_zero_iff.mp (left_ne_zero_of_mul hn), (Ideal.isCoprime_span_singleton_iff _ _).mpr hm⟩,
    (Ideal.isCoprime_span_singleton_iff _ _).mpr (by
        convert ((hm.of_isCoprime_of_dvd_right hm2).pow_right : IsCoprime n (2^3)).mul_right ((ShortDraftCRT.nine_coprime_of_not_lambda_dvd n
              ((CanonicalQuadraticSieve.supported_span_iff n).mp hs).1).symm) using 1
        norm_num)⟩,
    (Ideal.isCoprime_span_singleton_iff _ _).mpr (hc.of_isCoprime_of_dvd_right
          ⟨m^6*(u*λ₀^a*2^b), by
            grind⟩)⟩

end

theorem exists_row_character
    (hm : m ≠ 0) (hf : f ≠ 0) (hz : z ≠ 0)
    (hmLam : λ₀ ∣ m) (hm2 : 2 ∣ m) :
    ∃ χ, ∀ n, elementCoeff χ n =
      CanonicalRowCompletion.rowTwist (elementHom η) m f z n := by
  obtain ⟨u, a, b, r, hr, hpr, hx, hM, _, _, _⟩ :=
    CanonicalRowCompletion.exists_actual_periodic_row (elementHom η) η.modulus
      η.modulus_ne_bot (elementHom_periodic η) (elementHom_norm η) m f z hm hf hz hmLam hm2
  let M := η.modulus * Ideal.span {m} * Ideal.span {72} * Ideal.span {r}
  let G := CanonicalRowCompletion.rowTwist (elementHom η) m f z
  refine ⟨rowCharacter M hM G (rowTwist_periodic η m f z hmLam hm2 u a b r hr hpr hx) (rowTwist_unit η m f z), ?_⟩
  intro n
  rw [elementCoeff_rowCharacter]
  split_ifs with hn
  · rfl
  · exact Eq.symm (not_not.mp (fun h => hn (rowTwist_nonzero_unit η m f z n hmLam hm2 u a b r hx h)))

def rowConductorBound  :=
  η.modulus.absNorm * (Ideal.span {m}).absNorm * (Ideal.span {(72 : O)}).absNorm *
    ((Ideal.span {f}).absNorm ^ 4 * (Ideal.span {z}).absNorm)

theorem row_modulus_norm_le
    (hf : f ≠ 0) (hz : z ≠ 0) (u : Oˣ) (a b) (r)
    (hx : f^4*z = u *λ₀^a* 2 ^b*r) :
    (η.modulus * Ideal.span {m} * Ideal.span { 72 } * Ideal.span {r}).absNorm ≤
      rowConductorBound η m f z := by
  let : Finite (O ⧸ Ideal.span {f^4*z}) := Ring.HasFiniteQuotients.finiteQuotient (Ideal.span_singleton_eq_bot.not.mpr (mul_ne_zero (pow_ne_zero _ hf) hz))
  have hn := FiniteConductor.absNorm_le_of_le (show Ideal.span {f^4*z} ≤ Ideal.span {r} by
      apply (Ideal.span_singleton_le_iff_mem _).mpr
      exact Ideal.mem_span_singleton.mpr ⟨u*λ₀^a*2^b, by grind⟩)
  rw [show Ideal.span {f^4*z} = Ideal.span {f} ^4 * Ideal.span {z} by rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton], map_mul, map_pow] at hn
  simpa only [rowConductorBound, map_mul] using
    Nat.mul_le_mul_left
      (η.modulus.absNorm * (Ideal.span {m}).absNorm * (Ideal.span {72}).absNorm) hn

theorem exists_row_character_with_conductor
    (hm : m ≠ 0) (hf : f ≠ 0) (hz : z ≠ 0)
    (hmLam : λ₀ ∣ m) (hm2 : 2 ∣ m) :
    ∃ χ, χ.modulus.absNorm ≤ rowConductorBound η m f z ∧
      ∀ n, elementCoeff χ n =
        CanonicalRowCompletion.rowTwist (elementHom η) m f z n := by
  obtain ⟨u, a, b, r, hr, hpr, hx, hM, _, _, _⟩ :=
    CanonicalRowCompletion.exists_actual_periodic_row (elementHom η) η.modulus
      η.modulus_ne_bot (elementHom_periodic η) (elementHom_norm η) m f z hm hf hz hmLam hm2
  let M := η.modulus * Ideal.span {m} * Ideal.span {72} * Ideal.span {r}
  let G := CanonicalRowCompletion.rowTwist (elementHom η) m f z
  refine ⟨rowCharacter M hM G (rowTwist_periodic η m f z hmLam hm2 u a b r hr hpr hx) (rowTwist_unit η m f z),
    row_modulus_norm_le η m f z hf hz u a b r hx, ?_⟩
  intro n
  rw [elementCoeff_rowCharacter]
  split_ifs with hn
  · rfl
  · exact Eq.symm (not_not.mp (fun h => hn (rowTwist_nonzero_unit η m f z n hmLam hm2 u a b r hx h)))

end

theorem idealCoeff_eq_row (χ) (m f z : O)
    (heq : ∀ n, elementCoeff χ n =
      CanonicalRowCompletion.rowTwist (elementHom η) m f z n) (I) :
    idealCoeff χ I = idealCoeff η I * CanonicalRowCompletion.idealRowHom (m^6*f^4*z) I := by
  by_cases hI : I = 0
  · grind
  let n := ConcretePrimeRowBridge.idealGenerator I
  have hn := ConcretePrimeRowBridge.idealGenerator_ne_zero I hI
  rw [← ConcretePrimeRowBridge.span_idealGenerator I, idealCoeff_span χ hn, heq]
  rw [idealCoeff_span η hn]
  rfl
