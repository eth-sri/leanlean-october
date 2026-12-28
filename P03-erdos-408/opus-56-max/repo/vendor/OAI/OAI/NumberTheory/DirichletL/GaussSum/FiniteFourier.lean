module

public import OAI.NumberTheory.DirichletL.Arithmetic.EisensteinIdeals
public import OAI.NumberTheory.DirichletL.Mellin.LogProfiles

@[expose] public noncomputable section

namespace OAI

open MulChar AddChar Filter MeasureTheory Real

namespace ShortDraftFiniteGaussFourier

open scoped Classical

variable {F : Type*} [Field F] [Fintype F]

theorem gauss_transform (χ : MulChar F ℂ) (ψ : AddChar F ℂ)
    (hχ : χ ≠ 1) (h : F) :
    ∑ x : F, χ x * ψ (h * x) =
      if h = 0 then 0 else (χ h)⁻¹ * gaussSum χ ψ := by
  classical
  by_cases hh : h = 0
  · subst h
    simp only [zero_mul, map_zero_eq_one, mul_one, ite_true]
    exact MulChar.sum_eq_zero_of_ne_one hχ
  · have hu : IsUnit h := isUnit_iff_ne_zero.mpr hh
    have hshift := gaussSum_mulShift_eq χ ψ hu.unit
    simp only [gaussSum, AddChar.mulShift_apply] at hshift
    simpa only [hu.unit_spec, ite_eq_right hh, inv_apply_eq_inv' χ h, gaussSum] using hshift

end ShortDraftFiniteGaussFourier

open Finset Complex

namespace ActualCubicChar

variable {R F : Type*} [CommRing R] [IsDomain R] [Field F]

noncomputable def cubic_roots_equiv (ρ : R →+* F) (ζ : R)
    (hζ : IsPrimitiveRoot ζ 3) (hζF : IsPrimitiveRoot (ρ ζ) 3) :
    rootsOfUnity 3 R ≃* rootsOfUnity 3 F := by
  classical
  letI : Fintype (rootsOfUnity 3 R) := Fintype.ofFinite _
  letI : Fintype (rootsOfUnity 3 F) := Fintype.ofFinite _
  apply MulEquiv.ofBijective (restrictRootsOfUnity ρ 3)
  apply (Fintype.bijective_iff_surjective_and_card _).2
  constructor
  · exact show Function.Surjective (restrictRootsOfUnity ρ 3) by
      intro η
      obtain ⟨j, _, hj⟩ := hζF.eq_pow_of_pow_eq_one (by exact (mem_rootsOfUnity' 3 η).mp η.property)
      let z : rootsOfUnity 3 R := rootsOfUnity.mkOfPowEq ζ hζ.pow_eq_one
      refine ⟨z ^ j, ?_⟩
      apply rootsOfUnity.coe_injective
      change ρ (ζ ^ j) = (η : Fˣ)
      grind
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      hζ.card_rootsOfUnity, hζF.card_rootsOfUnity]

variable [Fintype F]

def euler_to_roots (m : ℕ) (hq : Fintype.card F - 1 = m * 3) :
    Fˣ →* rootsOfUnity 3 F where
  toFun u := rootsOfUnity.mkOfPowEq ((u : F) ^ m) (by
    rw [← pow_mul, ← hq]
    exact FiniteField.pow_card_sub_one_eq_one (u : F) u.ne_zero)
  map_one' := by
    apply rootsOfUnity.coe_injective
    simp
  map_mul' u v := by
    apply rootsOfUnity.coe_injective
    simp [mul_pow]

variable (ρ : R →+* F) (ζ : R) (hζ : IsPrimitiveRoot ζ 3) (hζF : IsPrimitiveRoot (ρ ζ) 3) (m : ℕ) (hq : Fintype.card F - 1 = m * 3)

noncomputable def cubicResidueChar  :=
  MulChar.ofUnitHom <|
    (Subgroup.subtype _).comp <|
      (cubic_roots_equiv ρ ζ hζ hζF).symm.toMonoidHom.comp
        (euler_to_roots m hq)

theorem cubicResidueChar_reduce_unit (u : Fˣ) :
    ρ (cubicResidueChar ρ ζ hζ hζF m hq u) = u ^ m := by
  let e := cubic_roots_equiv ρ ζ hζ hζF
  simp only [cubicResidueChar, MulChar.ofUnitHom_coe, MonoidHom.comp_apply]
  have he := e.apply_symm_apply (euler_to_roots m hq u)
  have he' := congrArg (fun v : rootsOfUnity 3 F => ((v : Fˣ) : F)) he
  exact he'

theorem cubicResidueChar_pow_three :
    cubicResidueChar ρ ζ hζ hζF m hq ^ 3 = 1 := by
  apply MulChar.ext
  intro u
  rw [(cubicResidueChar ρ ζ hζ hζF m hq).pow_apply_coe,
    MulChar.one_apply_coe]
  simp only [cubicResidueChar, MulChar.ofUnitHom_coe, MonoidHom.comp_apply]
  let v : rootsOfUnity 3 R :=
    (cubic_roots_equiv ρ ζ hζ hζF).symm (euler_to_roots m hq u)
  change ((v : Rˣ) : R) ^ 3 = 1
  exact (mem_rootsOfUnity' 3 (v : Rˣ)).mp v.property

end ActualCubicChar

namespace ActualEisensteinCubic

section

open NumberField

abbrev K := CyclotomicField 3 ℚ

abbrev O := NumberField.RingOfIntegers K

scoped[OAI] notation "Eis" => ActualEisensteinCubic.O

instance : IsCyclotomicExtension {3} ℚ K :=
  CyclotomicField.isCyclotomicExtension 3 ℚ

def omega : O :=
  (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger

def lambda  := omega - 1

noncomputable instance quotientFintype (P : Ideal O) [P.IsMaximal] :
    Fintype (O ⧸ P) := Fintype.ofFinite _

noncomputable instance quotientField (P : Ideal O) [P.IsMaximal] :
    Field (O ⧸ P) := Ideal.Quotient.field P

theorem omega_primitive : IsPrimitiveRoot omega 3 := (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger_isPrimitiveRoot

def traceLambda  := 1 + 2 * omega

section
variable (P : Ideal O) [P.IsMaximal] (hgood : lambda ∉ P)
include hgood

theorem omega_reduced_primitive :
    IsPrimitiveRoot (Ideal.Quotient.mk P omega) 3 := by
  let : Field (O ⧸ P) := Ideal.Quotient.field P
  let ρ : O →+* O ⧸ P := Ideal.Quotient.mk P
  have hpow : ρ omega ^ 3 = 1 := by
    rw [← map_pow, omega_primitive.pow_eq_one, map_one]
  have hne : ρ omega ≠ 1 := by
    intro he
    apply hgood
    exact (Ideal.Quotient.eq_zero_iff_mem).mp (show ρ (omega - 1) = 0 by grind)
  apply IsPrimitiveRoot.mk_of_lt _ (by decide) hpow
  intro l hl0 hl3
  have hl : l = 1 ∨ l = 2 := by omega
  rcases hl with rfl | rfl
  · simpa using hne
  grind

theorem card_sub_one_div_three :
    3 ∣ Nat.card (O ⧸ P) - 1 := by
  classical
  let : Field (O ⧸ P) := Ideal.Quotient.field P
  let : Fintype (O ⧸ P) := Fintype.ofFinite _
  let hζ := omega_reduced_primitive P hgood
  let u : (O ⧸ P)ˣ := (hζ.isUnit (by decide)).unit
  have hu : IsPrimitiveRoot u 3 := hζ.isUnit_unit (by decide)
  have h := orderOf_dvd_natCard u
  rw [← hu.eq_orderOf] at h
  simpa only [Nat.card_eq_fintype_card, Fintype.card_units] using h

end

section
variable (P : Ideal O) [P.IsMaximal] (hgood : lambda ∉ P)

noncomputable def cubicChar : MulChar (O ⧸ P) O := by
  classical
  letI : Field (O ⧸ P) := Ideal.Quotient.field P
  letI : Fintype (O ⧸ P) := Fintype.ofFinite _
  let m := (Fintype.card (O ⧸ P) - 1) / 3
  have hq : Fintype.card (O ⧸ P) - 1 = m * 3 :=
    (Nat.div_mul_cancel (by simpa only [Nat.card_eq_fintype_card] using
      card_sub_one_div_three P hgood)).symm
  exact ActualCubicChar.cubicResidueChar (Ideal.Quotient.mk P) omega
    omega_primitive (omega_reduced_primitive P hgood) m hq

theorem cubicChar_reduce (x) :
    (Ideal.Quotient.mk P) (cubicChar P hgood x) =
      x ^ ((Nat.card (O ⧸ P) - 1) / 3) := by
  classical
  let : Field (O ⧸ P) := Ideal.Quotient.field P
  let : Fintype (O ⧸ P) := Fintype.ofFinite _
  let m := (Fintype.card (O ⧸ P) - 1) / 3
  have hq : Fintype.card (O ⧸ P) - 1 = m * 3 :=
    (Nat.div_mul_cancel (by simpa only [Nat.card_eq_fintype_card] using
      card_sub_one_div_three P hgood)).symm
  rw [Nat.card_eq_fintype_card]
  change (Ideal.Quotient.mk P)
      (ActualCubicChar.cubicResidueChar (Ideal.Quotient.mk P) omega
        omega_primitive (omega_reduced_primitive P hgood) m hq x) = x ^ m
  by_cases hx : x = 0
  · subst x
    rw [(ActualCubicChar.cubicResidueChar (Ideal.Quotient.mk P) omega
      omega_primitive (omega_reduced_primitive P hgood) m hq).map_zero,
      map_zero, zero_pow (show 0 < m by
          have hcard : 1 < Fintype.card (O ⧸ P) := Fintype.one_lt_card
          omega).ne']
  · let u : (O ⧸ P)ˣ := (isUnit_iff_ne_zero.mpr hx).unit
    rw [← (isUnit_iff_ne_zero.mpr hx).unit_spec]
    exact ActualCubicChar.cubicResidueChar_reduce_unit
      _ omega omega_primitive
      _ m hq u

theorem cubicChar_pow_three : cubicChar P hgood ^ 3 = 1 := by
  classical
  let : Field (O ⧸ P) := Ideal.Quotient.field P
  let : Fintype (O ⧸ P) := Fintype.ofFinite _
  let m := (Fintype.card (O ⧸ P) - 1) / 3
  have hq : Fintype.card (O ⧸ P) - 1 = m * 3 :=
    (Nat.div_mul_cancel (by simpa  using
      card_sub_one_div_three P hgood)).symm
  change ActualCubicChar.cubicResidueChar (Ideal.Quotient.mk P) omega
    omega_primitive (omega_reduced_primitive P hgood) m hq ^ 3 = 1
  grind [ActualCubicChar.cubicResidueChar_pow_three]

theorem cubicChar_ne_one : cubicChar P hgood ≠ 1 := by
  classical
  let : Field (O ⧸ P) := Ideal.Quotient.field P
  let : Fintype (O ⧸ P) := Fintype.ofFinite _
  let m := (Fintype.card (O ⧸ P) - 1) / 3
  have hq : Fintype.card (O ⧸ P) - 1 = m * 3 :=
    (Nat.div_mul_cancel (by simpa  using
      card_sub_one_div_three P hgood)).symm
  have hm : 0 < m := by
    have hcard : 1 < Fintype.card (O ⧸ P) := Fintype.one_lt_card
    omega
  intro hχ
  have hdvd := (FiniteField.forall_pow_eq_one_iff (O ⧸ P) m).mp (by
      intro u
      apply Units.ext
      have hr := cubicChar_reduce P hgood u
      rw [hχ, MulChar.one_apply_coe, map_one] at hr
      simpa  using hr.symm)
  rw [hq] at hdvd
  have hle := Nat.le_of_dvd hm hdvd
  omega

theorem cubicChar_order : orderOf (cubicChar P hgood) = 3 := by
  rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one (cubicChar_pow_three P hgood)) with h1 | h3
  · exact False.elim ((cubicChar_ne_one P hgood) (orderOf_eq_one_iff.mp h1))
  · exact h3

theorem cubicJacobi_primary :
    ∃ z ∈ Algebra.adjoin ℤ {omega},
      jacobiSum (cubicChar P hgood) (cubicChar P hgood) =
        -1 + z * lambda ^ 2 := by
  classical
  let : Field (O ⧸ P) := Ideal.Quotient.field P
  let : Fintype (O ⧸ P) := Fintype.ofFinite _
  simpa only [lambda] using
    exists_jacobiSum_eq_neg_one_add (n := 3) (by decide)
      (cubicChar_pow_three P hgood) (cubicChar_pow_three P hgood)
      (by simpa  using card_sub_one_div_three P hgood)
      omega_primitive

theorem cubicJacobi_mem_prime :
    jacobiSum (cubicChar P hgood) (cubicChar P hgood) ∈ P := by
  classical
  let : Field (O ⧸ P) := Ideal.Quotient.field P
  let : Fintype (O ⧸ P) := Fintype.ofFinite _
  let m := (Fintype.card (O ⧸ P) - 1) / 3
  have hq : Fintype.card (O ⧸ P) - 1 = m * 3 :=
    (Nat.div_mul_cancel (by simpa  using
      card_sub_one_div_three P hgood)).symm
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  rw [jacobiSum, map_sum]
  simp_rw [map_mul, cubicChar_reduce P hgood]
  simp only [Nat.card_eq_fintype_card]
  have hm : 2 * m < Fintype.card (Eis ⧸ P) - 1 := (by
        have hcard : 1 < Fintype.card (O ⧸ P) := Fintype.one_lt_card
        omega)
  classical
  simp_rw [sub_eq_add_neg, add_pow]
  simp only [one_pow, one_mul, mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  calc
    _ =
        (-1) ^ (m - j) * ↑(m.choose j) *
          ∑ x : Eis ⧸ P, x ^ (m + (m - j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = 0 := by rw [FiniteField.sum_pow_lt_card_sub_one (Eis ⧸ P) _ (by omega)]; ring

end

noncomputable def conjK : K ≃ₐ[ℚ] K :=
  IsCyclotomicExtension.fromZetaAut
    ((IsCyclotomicExtension.zeta_spec 3 ℚ K).pow_of_coprime 2 (by decide))
    (Polynomial.cyclotomic.irreducible_rat (by decide))

noncomputable def conjO : O ≃+* O :=
  RingOfIntegers.mapRingEquiv conjK.toRingEquiv

theorem conjO_omega : conjO omega = omega ^ 2 := by
  apply RingOfIntegers.coe_injective
  exact IsCyclotomicExtension.fromZetaAut_spec
    ((IsCyclotomicExtension.zeta_spec 3 ℚ K).pow_of_coprime 2 (by decide))
    (Polynomial.cyclotomic.irreducible_rat (by decide))

variable (P : Ideal O) [P.IsMaximal] (hgood : lambda ∉ P)

theorem cubicChar_conj_eq_inv (x) :
    conjO (cubicChar P hgood x) = (cubicChar P hgood)⁻¹ x := by
  classical
  let : Field (O ⧸ P) := Ideal.Quotient.field P
  let χ := cubicChar P hgood
  rw [show χ⁻¹ = χ ^ 2 by
      apply inv_eq_iff_mul_eq_one.mpr
      simpa only [pow_succ, mul_comm] using cubicChar_pow_three P hgood, χ.pow_apply' (by decide)]
  by_cases hx : x = 0
  · subst x
    simp
  · obtain ⟨j, _, hj⟩ := omega_primitive.eq_pow_of_pow_eq_one (by
            rw [← χ.pow_apply' (by decide), cubicChar_pow_three P hgood]
            exact MulChar.one_apply (isUnit_iff_ne_zero.mpr hx))
    rw [← hj, map_pow, conjO_omega]
    ring

theorem cubicJacobi_mul_conj :
    jacobiSum (cubicChar P hgood) (cubicChar P hgood) *
      conjO (jacobiSum (cubicChar P hgood) (cubicChar P hgood)) =
        Nat.card (O ⧸ P) := by
  rw [show conjO (jacobiSum (cubicChar P hgood) (cubicChar P hgood)) = jacobiSum (cubicChar P hgood)⁻¹ (cubicChar P hgood)⁻¹ by
      classical
      rw [jacobiSum, map_sum]
      simp_rw [map_mul, cubicChar_conj_eq_inv P hgood]
      rfl]
  classical
  let : Field (O ⧸ P) := Ideal.Quotient.field P
  let : Fintype (O ⧸ P) := Fintype.ofFinite _
  let ι : O →+* K := algebraMap O K
  let ψ := (cubicChar P hgood).ringHomComp ι
  have hψ := (MulChar.ringHomComp_ne_one_iff RingOfIntegers.coe_injective).mpr
      (cubicChar_ne_one P hgood)
  apply RingOfIntegers.coe_injective
  rw [map_mul, ← jacobiSum_ringHomComp, ← jacobiSum_ringHomComp,
    ← MulChar.ringHomComp_inv]
  simpa  using jacobiSum_mul_jacobiSum_inv (by
          rw [ringChar.eq_zero]
          exact (CharP.char_is_prime (O ⧸ P) (ringChar (O ⧸ P))).ne_zero.symm) hψ hψ (by
              rw [show ψ * ψ =
                (cubicChar P hgood * cubicChar P hgood).ringHomComp ι by
                  exact (MulChar.ringHomComp_mul _ _ _).symm]
              exact (MulChar.ringHomComp_ne_one_iff RingOfIntegers.coe_injective).mpr (by
                  intro h
                  have hd : orderOf (cubicChar P hgood) ∣ 2 := by
                    rw [← pow_two] at h
                    exact orderOf_dvd_of_pow_eq_one h
                  rw [cubicChar_order P hgood] at hd
                  norm_num at hd))

end

section
variable (P : Ideal O) [P.IsMaximal]

noncomputable def quadraticCharO :
    MulChar (O ⧸ P) O := by
  classical
  letI : Field (O ⧸ P) := Ideal.Quotient.field P
  letI : Fintype (O ⧸ P) := Fintype.ofFinite _
  exact (quadraticChar (O ⧸ P)).ringHomComp (Int.castRingHom O)

section
variable (hgood : lambda ∉ P)

noncomputable def sexticChar  :=
  cubicChar P hgood ^ 2 * quadraticCharO P

theorem sexticChar_powers :
    sexticChar P hgood ^ 2 = cubicChar P hgood ∧
    sexticChar P hgood ^ 3 = quadraticCharO P ∧
    sexticChar P hgood ^ 6 = 1 := by
  have hc := cubicChar_pow_three P hgood
  have hq := show quadraticCharO P ^ 2 = 1 by
      classical
      let : Field (O ⧸ P) := Ideal.Quotient.field P
      let : Fintype (O ⧸ P) := Fintype.ofFinite _
      exact ((quadraticChar_isQuadratic (O ⧸ P)).comp (Int.castRingHom O)).sq_eq_one
  let c := cubicChar P hgood
  let q := quadraticCharO P
  have hthree : (c ^ 2 * q) ^ 3 = q := by
    calc
      _ = (c ^ 3) ^ 2 * q ^ 2 * q := by simp [mul_pow]; group
      _ = q := by rw [hc, hq]; group
  refine ⟨by
      calc
        (c ^ 2 * q) ^ 2 = c ^ 4 * q ^ 2 := by rw [mul_pow, ← pow_mul]
        _ = c := by rw [hq]; calc
          _ = c ^ 3 * c := by group
          _ = c := by grind, hthree, ?_⟩
  calc
    (c ^ 2 * q) ^ 6 = ((c ^ 2 * q) ^ 3) ^ 2 := by group
    _ = 1 := by grind

end

end

theorem lambda_not_dvd_two : ¬ lambda ∣ 2 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hprime := (IsCyclotomicExtension.zeta_spec 3 ℚ K).zeta_sub_one_prime'
  let I : Ideal O := Ideal.span {lambda}
  let : I.IsMaximal := (Ideal.isPrime_span_singleton_of_prime hprime).isMaximal (Ideal.span_singleton_eq_bot.not.mpr hprime.ne_zero)
  let : Field (O ⧸ I) := Ideal.Quotient.field I
  let : Fintype (O ⧸ I) := Fintype.ofFinite _
  intro hdiv
  have heven := FiniteField.even_card_of_char_two (by
      exact (Nat.prime_dvd_prime_iff_eq
        (CharP.char_is_prime (O ⧸ I) (ringChar (O ⧸ I))) Nat.prime_two).mp ((ringChar.spec (O ⧸ I) 2).mp ((Ideal.Quotient.eq_zero_iff_mem).mpr ((Ideal.mem_span_singleton).mpr hdiv))))
  rw [← Nat.card_eq_fintype_card, show Nat.card (O ⧸ I) = 3 by
      change Nat.card (O ⧸ Ideal.span {omega - 1}) = 3
      rw [omega,
        (IsCyclotomicExtension.zeta_spec 3 ℚ K).card_quotient_toInteger_sub_one,
        (IsCyclotomicExtension.zeta_spec 3 ℚ K).norm_toInteger_sub_one_of_prime_ne_two'
          (by decide)]
      norm_num] at heven
  norm_num at heven

theorem conjK_ne_refl : conjK ≠ AlgEquiv.refl := by
  intro he
  have hw : omega ^ 2 = omega := conjO_omega.symm.trans (by
        apply NumberField.RingOfIntegers.coe_injective
        change conjK omega = omega
        rw [he]
        rfl)
  exact (omega_primitive.ne_one (by decide)) (by
      apply mul_left_cancel₀ (omega_primitive.isUnit (by decide)).ne_zero
      grind)

theorem galois_card_two : Fintype.card (K ≃ₐ[ℚ] K) = 2 := by
  classical
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {3} ℚ K
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ K,
    IsCyclotomicExtension.finrank (n := 3) K
      (Polynomial.cyclotomic.irreducible_rat (by decide))]
  decide

theorem norm_int_eq_mul_conjO (p) :
    Algebra.norm ℤ p = p * conjO p := by
  apply NumberField.RingOfIntegers.coe_injective
  have h := by
      classical
      let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {3} ℚ K
      have h := Algebra.norm_eq_prod_automorphisms ℚ (p : K)
      rw [show (Finset.univ : Finset (K ≃ₐ[ℚ] K)) = {(AlgEquiv.refl : K ≃ₐ[ℚ] K), conjK} by
          symm
          apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          rw [Finset.card_univ, galois_card_two, Finset.card_pair]
          exact conjK_ne_refl.symm, Finset.prod_pair conjK_ne_refl.symm] at h
      simpa using h
  rwa [← Algebra.coe_norm_int p] at h

variable (P : Ideal O) [P.IsMaximal]

section
variable (hgood : lambda ∉ P)
include hgood

theorem cubicJacobi_eq_neg_primary_generator_of_principal (p) (hP : P = Ideal.span {p})
    (hprimary : lambda ^ 2 ∣ p - 1) :
    jacobiSum (cubicChar P hgood) (cubicChar P hgood) = -p := by
  let J := jacobiSum (cubicChar P hgood) (cubicChar P hgood)
  obtain ⟨u, hJu⟩ := show ∃ u : Oˣ, jacobiSum (cubicChar P hgood) (cubicChar P hgood) = p * u by
      classical
      let J := jacobiSum (cubicChar P hgood) (cubicChar P hgood)
      obtain ⟨v, hv⟩ := show p ∣ J from (Ideal.mem_span_singleton).mp (hP ▸ cubicJacobi_mem_prime P hgood)
      have hqne : (Nat.card (O ⧸ P) : O) ≠ 0 := by
        exact_mod_cast Nat.card_pos.ne'
      have hnorm := show p * conjO p = (Nat.card (O ⧸ P) : O) ∨ p * conjO p = -(Nat.card (O ⧸ P) : O) by
          have habs : (Algebra.norm ℤ p).natAbs = Nat.card (O ⧸ P) := by
            calc
              _ = _ :=
                (Ideal.absNorm_span_singleton p).symm
              _ = Ideal.absNorm P := by grind
              _ = _ := by
                rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
          have hsq : Algebra.norm ℤ p * Algebra.norm ℤ p =
              Nat.card (O ⧸ P) * Nat.card (O ⧸ P) := by
            grind
          rcases mul_eq_zero.mp (show (Algebra.norm ℤ p - Nat.card (O ⧸ P)) * (Algebra.norm ℤ p + Nat.card (O ⧸ P)) = 0 by grind) with hpos | hneg
          · left
            simp [← norm_int_eq_mul_conjO p, show Algebra.norm ℤ p = Nat.card (O ⧸ P) from sub_eq_zero.mp hpos]
          · right
            simp [← norm_int_eq_mul_conjO p, add_eq_zero_iff_eq_neg.mp hneg]
      have hpne : p * conjO p ≠ 0 := by
        grind
      have hprod : p * conjO p * (v * conjO v) = (Nat.card (O ⧸ P) : O) := by
        grind [cubicJacobi_mul_conj]
      have hvunit : IsUnit v := by
        rcases show v * conjO v = 1 ∨ v * conjO v = -1 by
            rcases hnorm with hpos | hneg
            · left
              apply mul_left_cancel₀ hpne
              grind
            · right
              apply mul_left_cancel₀ hpne
              grind with h | h
        · exact IsUnit.of_mul_eq_one (conjO v) h
        · apply IsUnit.of_mul_eq_one (-conjO v)
          grind
      refine ⟨hvunit.unit, ?_⟩
      simpa  using hv
  change J = p * (u : O) at hJu
  obtain ⟨z, _, hJ⟩ := cubicJacobi_primary P hgood
  have hJmod : lambda ^ 2 ∣ J + 1 := by
    refine ⟨z, ?_⟩
    grind
  have hucong : lambda ^ 2 ∣ (u : O) + 1 := by
    have heq : (u : O) + 1 = J + 1 - (p - 1) * (u : O) := by
      grind
    rw [heq]
    exact dvd_sub hJmod (dvd_mul_of_dvd_left hprimary _)
  have hunit : u = 1 ∨ u = -1 := by
    apply IsCyclotomicExtension.Rat.Three.eq_one_or_neg_one_of_unit_of_congruent
      (IsCyclotomicExtension.zeta_spec 3 ℚ K) u
    refine ⟨(-1 : ℤ), ?_⟩
    simpa only [lambda, omega, Int.cast_neg, Int.cast_one, sub_neg_eq_add] using hucong
  rcases hunit with h1 | hneg
  · exact False.elim (lambda_not_dvd_two ((dvd_pow_self lambda (by decide)).trans (show lambda ^ 2 ∣ 2 by simpa [h1, one_add_one_eq_two] using hucong)))
  · rw [hneg] at hJu
    simpa  using hJu

theorem cubicJacobi_exists_primary_generator :
    ∃ p, P = Ideal.span {p} ∧ lambda ^ 2 ∣ p - 1 ∧
      jacobiSum (cubicChar P hgood) (cubicChar P hgood) = -p := by
  let J := jacobiSum (cubicChar P hgood) (cubicChar P hgood)
  refine ⟨-J, ?_, ?_, by ring⟩
  · simpa  using by
      classical
      let J := jacobiSum (cubicChar P hgood) (cubicChar P hgood)
      have habsJ : Ideal.absNorm (Ideal.span {J}) = Nat.card (O ⧸ P) := by
        rw [Ideal.absNorm_span_singleton, show Algebra.norm ℤ J = (Nat.card (O ⧸ P) : ℤ) by
            apply (Int.cast_injective : Function.Injective (Int.cast : ℤ → O))
            rw [norm_int_eq_mul_conjO]
            exact cubicJacobi_mul_conj P hgood]
        simp
      have habsP : Ideal.absNorm P = Nat.card (O ⧸ P) := by
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
      obtain ⟨Q, hQ⟩ := (Ideal.dvd_iff_le).mpr ((Ideal.span_singleton_le_iff_mem P).mpr (cubicJacobi_mem_prime P hgood))
      rw [hQ, Ideal.absNorm_eq_one_iff.mp (mul_left_cancel₀ Nat.card_pos.ne' ((show Nat.card (O ⧸ P) = Nat.card (O ⧸ P) * Ideal.absNorm Q by grind).symm.trans (by ring))), ← Ideal.one_eq_top, mul_one]
  · obtain ⟨z, _, hJ⟩ := cubicJacobi_primary P hgood
    refine ⟨-z, ?_⟩
    grind

theorem primary_generator_mul_conj_eq_card (p) (hP : P = Ideal.span {p})
    (hprimary : lambda ^ 2 ∣ p - 1) :
    p * conjO p = Nat.card (O ⧸ P) := by
  have h := cubicJacobi_mul_conj P hgood
  rw [cubicJacobi_eq_neg_primary_generator_of_principal P hgood p hP hprimary,
    map_neg] at h
  grind

end

theorem quadraticCharO_ne_one
    (hchar : ringChar (O ⧸ P) ≠ 2) : quadraticCharO P ≠ 1 := by
  classical
  let : Field (O ⧸ P) := Ideal.Quotient.field P
  let : Fintype (O ⧸ P) := Fintype.ofFinite _
  exact (MulChar.ringHomComp_ne_one_iff
    (Int.cast_injective (α := O))).2 (quadraticChar_ne_one hchar)

section
variable (hgood : lambda ∉ P) (hchar : ringChar (O ⧸ P) ≠ 2)
include hchar

theorem sexticChar_order :
    orderOf (sexticChar P hgood) = 6 := by
  have h2 := (sexticChar_powers P hgood).1
  have hdiv := orderOf_dvd_of_pow_eq_one ((sexticChar_powers P hgood).2.2)
  have hne2 : orderOf (sexticChar P hgood) ≠ 2 := by
    intro he
    have hχ2 := pow_orderOf_eq_one (sexticChar P hgood)
    rw [he, h2] at hχ2
    exact cubicChar_ne_one P hgood hχ2
  have hne3 : orderOf (sexticChar P hgood) ≠ 3 := by
    intro he
    have hχ3 := pow_orderOf_eq_one (sexticChar P hgood)
    rw [he, (sexticChar_powers P hgood).2.1] at hχ3
    exact quadraticCharO_ne_one P hchar hχ3
  have hne1 : orderOf (sexticChar P hgood) ≠ 1 := by
    intro he
    rw [orderOf_eq_one_iff.mp he] at h2
    exact cubicChar_ne_one P hgood (by simpa using h2.symm)
  have hpos : 0 < orderOf (sexticChar P hgood) := Nat.pos_of_ne_zero (by
      intro he
      norm_num [he] at hdiv)
  have hle : orderOf (sexticChar P hgood) ≤ 6 := Nat.le_of_dvd (by norm_num) hdiv
  have hne4 : orderOf (sexticChar P hgood) ≠ 4 := by
    intro he
    norm_num [he] at hdiv
  have hne5 : orderOf (sexticChar P hgood) ≠ 5 := by
    intro he
    norm_num [he] at hdiv
  omega

theorem sexticChar_reduce_unit
    (u : (O ⧸ P)ˣ) :
    (Ideal.Quotient.mk P) (sexticChar P hgood u) =
      u ^ ((Nat.card (O ⧸ P) - 1) / 6) := by
  classical
  let : Field (O ⧸ P) := Ideal.Quotient.field P
  let : Fintype (O ⧸ P) := Fintype.ofFinite _
  let N := Fintype.card (O ⧸ P)
  let m := (N - 1) / 6
  have hthree : 3 ∣ N - 1 := by
    simpa  using card_sub_one_div_three P hgood
  have hodd : N % 2 = 1 := FiniteField.odd_card_of_char_ne_two hchar
  have hN : 1 < N := Fintype.one_lt_card
  have hsix : 6 ∣ N - 1 := by omega
  have hsize : N - 1 = 6 * m := by
    omega
  let ρ : O →+* O ⧸ P := Ideal.Quotient.mk P
  have hfermat : (u : O ⧸ P) ^ (N - 1) = 1 :=
    FiniteField.pow_card_sub_one_eq_one _ (Units.ne_zero u)
  change ρ ((cubicChar P hgood ^ 2 * quadraticCharO P) (u : O ⧸ P)) = _
  rw [MulChar.mul_apply, MulChar.pow_apply', map_mul, map_pow, show ρ _ = u ^ ((N - 1) / 3) by simpa  using cubicChar_reduce P hgood _, show ρ _ = u ^ (N / 2) by
      exact quadraticChar_eq_pow_of_char_ne_two' hchar u]
  rw [show (N - 1) / 3 = 2 * m by omega, show N / 2 = 3 * m by omega]
  simpa  using
    by
      calc
        _ =
            (u : O ⧸ P) ^ (7 * m) := by
              ring
        _ = (u : O ⧸ P) ^ m * (u : O ⧸ P) ^ (N - 1) := by
          rw [hsize, ← pow_add]; ring
        _ = (u : O ⧸ P) ^ m := by grind
  all_goals norm_num

end

theorem quotient_char_ne_two_of_two_not_mem
    (h2 : 2 ∉ P) : ringChar (O ⧸ P) ≠ 2 := by
  let : Field (O ⧸ P) := Ideal.Quotient.field P
  intro heq
  have hz : (ringChar (O ⧸ P) : O ⧸ P) = 0 := ringChar.Nat.cast_ringChar
  rw [heq] at hz
  apply h2
  exact (Ideal.Quotient.eq_zero_iff_mem).mp (by simpa only [map_ofNat, Nat.cast_ofNat] using hz)
