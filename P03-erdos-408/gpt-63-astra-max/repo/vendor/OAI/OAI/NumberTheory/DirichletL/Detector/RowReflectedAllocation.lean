module

public import OAI.NumberTheory.DirichletL.PrimeRows.DiskControl
public import OAI.NumberTheory.DirichletL.PrimeRows.BufferedBin

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeRowRadicalConductor
open scoped Classical
open HeckeFamily HeckeRowClosure CanonicalRowCompletion CanonicalQuadraticSieve
open UniqueFactorizationMonoid

theorem idealRowHom_congr_radical (I : HeckeIdeal) (x y : HeckeO)
    (hxy : x-y ∈ I.radical) : idealRowHom x I = idealRowHom y I := by
  by_cases hI : I = 0
  · subst I
    simp only [map_zero]
  change (if I=0 then 0 else _) = (if I=0 then 0 else _)
  rw [ite_eq_right hI, ite_eq_right hI]
  congr 1
  apply Multiset.map_congr rfl
  intro P hP
  have hle := (Ideal.isPrime_of_prime (prime_of_normalized_factor P hP)).radical_le_iff.mpr
    (((Ideal.mem_normalizedFactors_iff hI).mp hP).2)
  unfold localRowValue
  split_ifs with hg
  · congr 1
    exact Ideal.Quotient.eq.mpr <| hle hxy
  · rfl

theorem radical_ne_bot (I : HeckeIdeal) (hI : I ≠ ⊥) : I.radical ≠ ⊥ := fun h => hI <| bot_unique <| h ▸ I.le_radical

theorem movingNumeratorRow_radical_periodic (r : HeckeO)
    (hr : Supported ⟮r⟯) :
    CanonicalCoefficientClass.FactorsModulo ⟮r⟯.radical
      <| movingNumeratorRow r hr := idealRowHom_congr_radical _

theorem actualPeriodicRow_radical_periodic (Ψ : HeckeO →* ℂ) (Q : HeckeIdeal)
    (hΨ : CanonicalCoefficientClass.FactorsModulo Q Ψ)
    (m : HeckeO) (u : HeckeOˣ) (a b : ℕ) (r : HeckeO) (hr : Supported ⟮r⟯) :
    CanonicalCoefficientClass.FactorsModulo
      (Q * ⟮m⟯ * ⟮(72 : HeckeO)⟯ * ⟮r⟯.radical)
      <| actualPeriodicRow Ψ m u a b r hr := by
  intro x y hxy
  have hm := Ideal.mul_le_right <| Ideal.mul_le_left <| Ideal.mul_le_left hxy
  have h72 := Ideal.mul_le_right <| Ideal.mul_le_left hxy
  have hrxy := Ideal.mul_le_right hxy
  change Ψ x * coprimalityMask m x * numeratorBadTwist u a b r hr x *
      movingNumeratorRow r hr x =
    Ψ y * coprimalityMask m y * numeratorBadTwist u a b r hr y *
      movingNumeratorRow r hr y
  rw [hΨ x y <| Ideal.mul_le_left <| Ideal.mul_le_left <| Ideal.mul_le_left hxy, coprimalityMask_periodic m x y hm,
    numeratorBadTwist_periodic u a b r hr x y h72,
    movingNumeratorRow_radical_periodic r hr x y hrxy]

section
variable (η : Character)

theorem rowTwist_radical_periodic (m f z : HeckeO)
    (hmLam : λ₀ ∣ m) (hm2 : (2 : HeckeO) ∣ m)
    (u : HeckeOˣ) (a b : ℕ) (r : HeckeO) (hr : Supported ⟮r⟯)
    (hpr : λ₀ ^ 2 ∣ r-1) (hx : f^4*z = (u : HeckeO)*λ₀^a*(2 : HeckeO)^b*r) :
    CanonicalCoefficientClass.FactorsModulo
      (η.modulus * ⟮m⟯ * ⟮(72 : HeckeO)⟯ * ⟮r⟯.radical)
      <| rowTwist (elementHom η) m f z := by
  refine periodic_of_primary _ ?_ _ (actualPeriodicRow (elementHom η) m u a b r hr)
    (actualPeriodicRow_radical_periodic _ _ (elementHom_periodic η) _ _ _ _ _ hr)
    (rowTwist_unit_mul η m f z) ?_ ?_
  · have hd72 : λ₀ ^ 2 ∣ (72 : HeckeO) := ActualEisensteinCubic.lambda_sq_dvd_three.trans ⟨24, by norm_num⟩
    exact Ideal.mul_le_left.trans Ideal.mul_le_right |>.trans
      <| Ideal.span_singleton_le_iff_mem _ |>.mpr <| Ideal.mem_span_singleton.mpr hd72
  · intro n hn
    apply rowTwist_zero_of_not_supported _ _ _ _ _ hmLam hm2
    intro hs
    exact supported_span_iff n |>.mp hs |>.1 hn
  · apply rowTwist_eq_actualPeriodicRow_primary <;> assumption

theorem rowTwist_nonzero_radical_unit (m f z n : HeckeO)
    (hmLam : λ₀ ∣ m) (hm2 : (2 : HeckeO) ∣ m)
    (u : HeckeOˣ) (a b : ℕ) (r : HeckeO)
    (hx : f^4*z = (u : HeckeO)*λ₀^a*(2 : HeckeO)^b*r)
    (hn : rowTwist (elementHom η) m f z n ≠ 0) :
    IsUnit <| Ideal.Quotient.mk
      (η.modulus * ⟮m⟯ * ⟮(72 : HeckeO)⟯ * ⟮r⟯.radical) n := by
  have hu := rowTwist_nonzero_unit η m f z n hmLam hm2 u a b r hx hn
  exact hu.map <| Ideal.Quotient.factor <| Ideal.mul_mono_right ⟮r⟯.le_radical

theorem exists_row_character_radical (m f z : HeckeO)
    (hm : m ≠ 0) (hf : f ≠ 0) (hz : z ≠ 0)
    (hmLam : λ₀ ∣ m) (hm2 : (2 : HeckeO) ∣ m) :
    ∃ χ : Character,
      χ.modulus.absNorm ≤ η.modulus.absNorm * ⟮m⟯.absNorm *
        ⟮(72 : HeckeO)⟯.absNorm * ⟮f^4*z⟯.radical.absNorm ∧
      ∀ n : HeckeO, elementCoeff χ n = rowTwist (elementHom η) m f z n := by
  obtain ⟨u, a, b, r, hr, hpr, hx, _, _, _, _⟩ :=
    exists_actual_periodic_row (elementHom η) η.modulus η.modulus_ne_bot
      (elementHom_periodic η) (elementHom_norm η) m f z hm hf hz hmLam hm2
  change f^4*z = (u : HeckeO)*λ₀^a*(2 : HeckeO)^b*r at hx
  let M := η.modulus * ⟮m⟯ * ⟮(72 : HeckeO)⟯ * ⟮r⟯.radical
  have hM : M ≠ ⊥ := mul_ne_zero
    (mul_ne_zero (mul_ne_zero η.modulus_ne_bot
      <| Ideal.span_singleton_eq_bot.not.mpr hm)
      <| Ideal.span_singleton_eq_bot.not.mpr <| by norm_num)
    <| radical_ne_bot _ hr.1
  refine ⟨HeckeRowClosure.rowCharacter M hM _ (rowTwist_radical_periodic η m f z hmLam hm2 u a b r hr hpr hx) <| rowTwist_unit η m f z, ?_, ?_⟩
  · change M.absNorm ≤ _
    have hfr : ⟮f^4*z⟯ ≤ (⟮r⟯ : HeckeIdeal) := by
      apply Ideal.span_singleton_le_iff_mem _ |>.mpr
      exact Ideal.mem_span_singleton.mpr ⟨(u : HeckeO)*λ₀^a*(2 : HeckeO)^b, by rw [hx]; ring⟩
    have hF : (⟮f^4*z⟯ : HeckeIdeal).radical ≠ ⊥ :=
      radical_ne_bot _ <| Ideal.span_singleton_eq_bot.not.mpr <| mul_ne_zero (pow_ne_zero _ hf) hz
    let :=
      Ring.HasFiniteQuotients.finiteQuotient hF
    simpa only [M, map_mul] using Nat.mul_le_mul_left
      (η.modulus.absNorm * ⟮m⟯.absNorm * ⟮(72 : HeckeO)⟯.absNorm) <| FiniteConductor.absNorm_le_of_le <| Ideal.radical_mono hfr
  · intro n
    rw [elementCoeff_rowCharacter]
    split_ifs with hn
    · rfl
    · exact Eq.symm <| not_not.mp fun h => hn
        <| rowTwist_nonzero_radical_unit η m f z n hmLam hm2 u a b r hx h

end

theorem periodic_sup (G : HeckeO →* ℂ) (I J : HeckeIdeal)
    (hI : CanonicalCoefficientClass.FactorsModulo I G)
    (hJ : CanonicalCoefficientClass.FactorsModulo J G) :
    CanonicalCoefficientClass.FactorsModulo (I ⊔ J) G := by
  intro x y hxy
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hxy
  calc
    _ = G (x-a) := hI _ _ <| by convert ha using 1; ring
    _ = _ := hJ _ _ <| by convert hb using 1; linear_combination -hab

theorem primitive_of_equal_elements (χ θ : Character)
    (hel : ∀ n : HeckeO, elementCoeff χ n = elementCoeff θ n) :
    ∃ ψ : Character, χ.modulus ≤ ψ.modulus ∧
      FiniteFourier.IsPrimitiveOnIdeals ψ.residue ∧
      ψ.modulus.absNorm ≤ θ.modulus.absNorm ∧
      ∀ I : HeckeIdeal, idealCoeff χ I =
        if IsCoprime I χ.modulus then idealCoeff ψ I else 0 := by
  have hθ : CanonicalCoefficientClass.FactorsModulo θ.modulus <| elementHom χ := by
    intro x y hxy
    change elementCoeff χ x = elementCoeff χ y
    rw [hel x, hel y]
    exact elementHom_periodic θ x y hxy
  let M := χ.modulus ⊔ θ.modulus
  have hM : M ≠ ⊥ := fun h => χ.modulus_ne_bot <| bot_unique <| h ▸ le_sup_left
  have hG := periodic_sup (elementHom χ) χ.modulus θ.modulus (elementHom_periodic χ) hθ
  have hu : ∀ u : HeckeOˣ, elementHom χ (u : HeckeO) = 1 := fun u => χ.unit_trivial u
  let ρ := HeckeRowClosure.rowCharacter M hM (elementHom χ) hG hu
  have hr (n : HeckeO) : elementCoeff ρ n = elementCoeff χ n := by
    change elementCoeff (HeckeRowClosure.rowCharacter M hM _ hG hu) n = _
    rw [elementCoeff_rowCharacter]
    split_ifs with hn
    · rfl
    · have hz : elementCoeff χ n = 0 := by
        by_contra hne
        have hu : IsUnit <| Ideal.Quotient.mk χ.modulus n := MulChar.apply_ne_zero_iff.mp hne
        exact hn <| hu.map <| Ideal.Quotient.factor <| show χ.modulus ≤ M from le_sup_left
      exact hz.symm
  obtain ⟨ψ, hψ, hp, hn, hmask⟩ := exists_primitive_character ρ
  refine ⟨ψ, le_sup_left.trans hψ, hp, ?_, ?_⟩
  · let : Finite <| HeckeO ⧸ θ.modulus := Ring.HasFiniteQuotients.finiteQuotient θ.modulus_ne_bot
    exact hn.trans <| FiniteConductor.absNorm_le_of_le <| show θ.modulus ≤ M from le_sup_right
  · intro I
    by_cases hI : I = 0
    · subst I
      simp only [map_zero, ite_self]
    let n := ConcretePrimeRowBridge.idealGenerator I
    have hn0 : n ≠ 0 := ConcretePrimeRowBridge.idealGenerator_ne_zero I hI
    have hs : ⟮n⟯ = I := ConcretePrimeRowBridge.span_idealGenerator I
    have hre : idealCoeff ρ I = idealCoeff χ I := by
      rw [← hs, idealCoeff_span _ hn0, idealCoeff_span _ hn0, hr]
    by_cases hc : IsCoprime I χ.modulus
    · have hu : IsUnit <| Ideal.Quotient.mk χ.modulus n :=
        IdealCharacter.isUnit_mk_iff_isCoprime _ _ |>.mpr <| hs.symm ▸ hc
      have huM : IsUnit <| Ideal.Quotient.mk M n :=
        hu.map <| Ideal.Quotient.factor <| show χ.modulus ≤ M from le_sup_left
      have hcM : IsCoprime I M := hs ▸ (IdealCharacter.isUnit_mk_iff_isCoprime _ _).mp huM
      simpa only [hre, show ρ.modulus = M from rfl, hcM, hc, ite_true] using hmask I
    · rw [ite_eq_right hc]
      simpa only [hc, ite_false] using idealCoeff_source_mask χ I

theorem rawRow_small_presentation (u : HeckeInverseAmplification.FreeRow) :
    ∃ θ : Character,
      θ.modulus.absNorm ≤ ProbeHighRowFamily.conductorConstant *
        (⟮u.val⟯ : HeckeIdeal).radical.absNorm ∧
      ∀ n : HeckeO, elementCoeff (ProbeHighRowFamily.rawRow u) n = elementCoeff θ n := by
  obtain ⟨θ, hn, he⟩ := exists_row_character_radical
    (ProbePhysical.fixedSourcePrincipal ∅ <| by simp) ProbeHighRowFamily.rowMaskElement 1 u.val
    ProbeHighRowFamily.rowMaskElement_ne_zero one_ne_zero u.property.1
    (dvd_mul_left _ _) <| dvd_mul_right _ _
  refine ⟨θ, ?_, ?_⟩
  · simpa [ProbeHighRowFamily.conductorConstant, ProbePhysical.fixedSourcePrincipal,
      HeckeRayFamily.character, Character.ofResidue] using hn
  · intro n
    exact Classical.choose_spec
      (exists_row_character_with_conductor (ProbePhysical.fixedSourcePrincipal ∅ <| by simp)
        ProbeHighRowFamily.rowMaskElement 1 u.val ProbeHighRowFamily.rowMaskElement_ne_zero
        one_ne_zero u.property.1 (dvd_mul_left _ _) <| dvd_mul_right _ _) |>.2 n |>.trans (he n).symm

theorem equal_elements_excludePrimes (χ θ : Character)
    (he : ∀ n : HeckeO, elementCoeff χ n = elementCoeff θ n)
    (S : HeckeIdeals) (hS : ∀ P ∈ S, Prime P) (n : HeckeO) :
    elementCoeff (χ.excludePrimes S hS) n = elementCoeff (θ.excludePrimes S hS) n := by
  have hc : IsCoprime ⟮n⟯ χ.modulus ↔ IsCoprime ⟮n⟯ θ.modulus := by
    have huχ : elementCoeff χ n ≠ 0 ↔ IsCoprime ⟮n⟯ χ.modulus :=
      MulChar.apply_ne_zero_iff.trans <| IdealCharacter.isUnit_mk_iff_isCoprime _ _
    rw [he n] at huχ
    exact huχ.symm.trans <| MulChar.apply_ne_zero_iff.trans <| IdealCharacter.isUnit_mk_iff_isCoprime _ _
  simp only [Character.excludePrimes, elementCoeff_refineModulus,
    IdealCharacter.isUnit_mk_iff_isCoprime, IsCoprime.mul_right_iff, hc, he n]

section
variable (S : HeckeIdeals)

def fixedConductorConstant : ℕ :=
  ProbeHighRowFamily.conductorConstant * (∏ P ∈ S, P).absNorm

theorem rowCharacter_primitive_radical
    (hS : ∀ P ∈ S, Prime P) (u : HeckeInverseAmplification.FreeRow) :
    ∃ ψ : Character, (ProbeHighRowFamily.rowCharacter S hS u).modulus ≤ ψ.modulus ∧
      FiniteFourier.IsPrimitiveOnIdeals ψ.residue ∧
      ψ.modulus.absNorm ≤ fixedConductorConstant S *
        (⟮u.val⟯ : HeckeIdeal).radical.absNorm ∧
      ∀ I : HeckeIdeal, idealCoeff (ProbeHighRowFamily.rowCharacter S hS u) I =
        if IsCoprime I (ProbeHighRowFamily.rowCharacter S hS u).modulus
        then idealCoeff ψ I else 0 := by
  obtain ⟨θ, hn, he⟩ := rawRow_small_presentation u
  obtain ⟨ψ, hle, hp, hb, hmask⟩ := primitive_of_equal_elements
    (ProbeHighRowFamily.rowCharacter S hS u) (θ.excludePrimes S hS)
    <| equal_elements_excludePrimes _ θ he S hS
  refine ⟨ψ, hle, hp, hb.trans ?_, hmask⟩
  change (θ.modulus * ∏ P ∈ S, P).absNorm ≤ _
  rw [map_mul]
  simpa only [fixedConductorConstant, mul_assoc, mul_comm, mul_left_comm] using
    Nat.mul_le_mul_right (∏ P ∈ S, P).absNorm hn

end

theorem prod_le_radical_prod_pow {ι : Type*} (T : Finset ι)
    (P : ι → HeckeIdeal) (e : ι → ℕ) (he : ∀ i ∈ T, 1 ≤ e i) :
    (∏ i ∈ T, P i) ≤ (∏ i ∈ T, P i ^ e i).radical := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have hei : e i ≠ 0 := by have := he i <| Finset.mem_insert_self i T; omega
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Ideal.radical_mul, Ideal.radical_pow (P i) hei]
    exact Ideal.mul_le_inf.trans <| inf_le_inf (P i).le_radical
      <| ih fun j hj => he j <| Finset.mem_insert_of_mem hj

theorem radical_norm_selected_deficit {ι : Type*} [Fintype ι]
    (I : HeckeIdeal) (hI : I ≠ 0) (P : ι → HeckeIdeal)
    (hP : ∀ i, Prime <| P i) (hdis : Function.Injective P)
    (e : ι → ℕ) (he : ∀ i, 1 ≤ e i) (hdiv : ∀ i, P i ^ e i ∣ I) :
    I.radical.absNorm * ∏ i, (P i).absNorm ^ (e i - 1) ≤ I.absNorm := by
  let (i : ι) := Ideal.isPrime_of_prime (hP i) |>.isMaximal (hP i).ne_zero
  obtain ⟨B, hB⟩ := Fintype.prod_dvd_of_coprime (by
    intro i j hij
    exact Ideal.isCoprime_of_isMaximal (hdis.ne hij) |>.pow) hdiv
  have hsmall0 : (∏ i, P i) * B ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hP i |>.ne_zero) <| by
      intro hz
      apply hI
      rw [hB, hz, mul_zero]
  have hsmall : (∏ i, P i) * B ≤ I.radical := by
    rw [hB, Ideal.radical_mul]
    exact Ideal.mul_le_inf.trans <| inf_le_inf
      (prod_le_radical_prod_pow Finset.univ P e fun i _ => he i) B.le_radical
  let := Ring.HasFiniteQuotients.finiteQuotient hsmall0
  have hn := FiniteConductor.absNorm_le_of_le hsmall
  have hprod : (∏ i, P i) * (∏ i, P i ^ (e i-1)) = ∏ i, P i ^ e i := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_succ']
    congr 1
    exact Nat.sub_add_cancel <| he i
  calc
    _ ≤
        ((∏ i, P i) * B).absNorm * (∏ i, P i ^ (e i-1)).absNorm := by
      simpa only [map_prod, map_pow] using Nat.mul_le_mul_right
        (∏ i, (P i).absNorm ^ (e i-1)) hn
    _ = I.absNorm := by
      grind

variable (S : HeckeIdeals) (hS : ∀ P ∈ S, Prime P)
include hS

theorem rowCharacter_primitive_selected_deficit (u : HeckeInverseAmplification.FreeRow) :
    ∃ ψ : Character, (ProbeHighRowFamily.rowCharacter S hS u).modulus ≤ ψ.modulus ∧
      FiniteFourier.IsPrimitiveOnIdeals ψ.residue ∧
      (∀ I : HeckeIdeal, idealCoeff (ProbeHighRowFamily.rowCharacter S hS u) I =
        if IsCoprime I (ProbeHighRowFamily.rowCharacter S hS u).modulus
        then idealCoeff ψ I else 0) ∧
      ∀ (k : ℕ) (P : Fin k → HeckeIdeal), (∀ i, Prime (P i)) → Function.Injective P →
        ∀ (e : Fin k → ℕ), (∀ i, 2 ≤ e i) →
          (∀ i, P i ^ e i ∣ ⟮u.val⟯) →
          ψ.modulus.absNorm * ∏ i, (P i).absNorm ^ (e i-1) ≤
            fixedConductorConstant S * (⟮u.val⟯ : HeckeIdeal).absNorm := by
  obtain ⟨ψ, hle, hp, hn, hm⟩ := rowCharacter_primitive_radical S hS u
  refine ⟨ψ, hle, hp, hm, ?_⟩
  intro k P hP hdis e he hdiv
  exact le_trans (Nat.mul_le_mul_right _ hn) (by simpa only [mul_assoc] using Nat.mul_le_mul_left (fixedConductorConstant S) (radical_norm_selected_deficit ⟮u.val⟯
      (Ideal.span_singleton_eq_bot.not.mpr u.property.1) P hP hdis e
      (fun i => (by have := he i; omega)) hdiv))

theorem fixedConductorConstant_pos : 0 < fixedConductorConstant S := by
  have hnorm (I : HeckeIdeal) (hI : I ≠ 0) :=
    Nat.pos_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hI
  unfold fixedConductorConstant ProbeHighRowFamily.conductorConstant
  exact mul_pos (mul_pos
    (hnorm _ <| Ideal.span_singleton_eq_bot.not.mpr ProbeHighRowFamily.rowMaskElement_ne_zero)
    <| hnorm _ <| Ideal.span_singleton_eq_bot.not.mpr <| by norm_num)
    <| hnorm _ <| Finset.prod_ne_zero_iff.mpr fun P hP => hS P hP |>.ne_zero

end OAI.SevenEighths.ProbeRowRadicalConductor

namespace OAI.SevenEighths.ProbeRowReflectedAllocation
open scoped Classical Topology ComplexConjugate
open Complex HeckeFamily HeckeInverseAmplification ProbeHighRowFamily HeckeFiniteDeletion
open HeckeReciprocalGrowth HeckeDeletionBounds ProbeRowRadicalConductor

lemma prod_rpow_nonneg {ι : Type*} (T : Finset ι) (q : ι → ℝ)
    (hq : ∀ i ∈ T, 0 ≤ q i) (A : ℝ) :
    (∏ i ∈ T, q i) ^ A = ∏ i ∈ T, q i ^ A := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (hq i <| Finset.mem_insert_self i T)
        <| Finset.prod_nonneg fun j hj => hq j <| Finset.mem_insert_of_mem hj,
      ih fun j hj => hq j <| Finset.mem_insert_of_mem hj]

lemma selected_exponent_allocation {a e : ℝ} (ha : 51/100 ≤ a)
    (he : 0 < e) {j : ℕ} (hj : 2 ≤ j) :
    -(1-a-6*e) ≤ (j-1 : ℕ)*(a-1/2+6*e)-1/2 := by
  have hA : 0 ≤ a-1/2+6*e := by linarith
  have hj' : (1 : ℝ) ≤ (j-1 : ℕ) := by exact_mod_cast (show 1 ≤ j-1 by omega)
  nlinarith [mul_le_mul_of_nonneg_right hj' hA]

theorem allocation_of_deficit {k : ℕ} (q : Fin k → ℝ)
    (hq : ∀ i, 1 ≤ q i) (j : Fin k → ℕ) (hj : ∀ i, 2 ≤ j i)
    (N D a e : ℝ) (hN : 0 ≤ N) (ha : 51/100 ≤ a) (he : 0 < e)
    (hdef : N * ∏ i, q i ^ (j i-1) ≤ D) :
    N ^ (a-1/2+6*e) * ∏ i, q i ^ (-(1-a-6*e)) ≤
      D ^ (a-1/2+6*e) * ∏ i, q i ^ (-(1/2 : ℝ)) := by
  let A := a-1/2+6*e
  have hA : 0 ≤ A := by dsimp [A]; linarith
  have hq0 (i) : 0 ≤ q i := (by linarith [hq i])
  have hlocal (i) : q i ^ (-(1-a-6*e)) ≤
      (q i ^ (j i-1)) ^ A * q i ^ (-(1/2 : ℝ)) := by
    rw [← Real.rpow_natCast_mul <| hq0 i, ← Real.rpow_add <| by linarith [hq i]]
    apply Real.rpow_le_rpow_of_exponent_le <| hq i
    exact selected_exponent_allocation ha he <| hj i
  have hprod := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => Real.rpow_nonneg (hq0 i) _)
    fun i _ => hlocal i
  rw [Finset.prod_mul_distrib, ← prod_rpow_nonneg Finset.univ
    (fun i => q i ^ (j i-1)) (fun i _ => pow_nonneg (hq0 i) _) A] at hprod
  have hD0 : 0 ≤ ∏ i, q i ^ (j i-1) := Finset.prod_nonneg fun i _ => pow_nonneg (hq0 i) _
  exact le_trans
    (mul_le_mul_of_nonneg_left hprod <| Real.rpow_nonneg hN _)
    <| le_of_eq_of_le
      (by
      rw [Real.mul_rpow hN hD0]; ring)
      <| mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (mul_nonneg hN hD0) hdef hA)
      <| Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hq0 i) _

lemma prime_norm_ge_one (P : HeckeIdeal) (hP : Prime P) : (1 : ℝ) ≤ P.absNorm := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hP.ne_zero

section
variable (S : HeckeIdeals) (hS : ∀ P ∈ S, Prime P) (u : FreeRow)

lemma original_row_conductor_le :
    (rowCharacter S hS u |>.modulus.absNorm : ℝ) ≤
      (fixedConductorConstant S : ℝ) * (⟮u.val⟯ : HeckeIdeal).absNorm := by
  exact_mod_cast (by simpa only [fixedConductorConstant, mul_assoc, mul_comm, mul_left_comm]
    using rowCharacter_conductor S hS u)

lemma original_row_deletion_radical_le :
    𝒩 (radical (rowCharacter S hS u).modulus) ≤
      (fixedConductorConstant S : ℝ) * (⟮u.val⟯ : HeckeIdeal).absNorm :=
  by
    let χ := rowCharacter S hS u
    have hd : radical χ.modulus ∣ χ.modulus := by
      unfold radical SmoothMobiusCorrection.primeProduct
      rw [SmoothMobiusCorrection.prod_primeSet χ.modulus fun J => J]
      exact IdealMobiusDivisorSum.support_product_dvd χ.modulus_ne_bot <| Finset.Subset.refl _
    have hn : 𝒩 (radical χ.modulus) ≤ χ.modulus.absNorm := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_iff_ne_zero.mpr
        <| Ideal.absNorm_eq_zero_iff.not.mpr χ.modulus_ne_bot) <| map_dvd Ideal.absNorm hd
    exact hn.trans <| original_row_conductor_le S hS u

theorem row_same_primitive_allocation :
    ∃ ψ : Character, (rowCharacter S hS u).modulus ≤ ψ.modulus ∧
      FiniteFourier.IsPrimitiveOnIdeals ψ.residue ∧
      (∀ I : HeckeIdeal, idealCoeff (rowCharacter S hS u) I =
        if IsCoprime I (rowCharacter S hS u).modulus then idealCoeff ψ I else 0) ∧
      ∀ (k : ℕ) (P : Fin k → HeckeIdeal), (∀ i, Prime <| P i) → Function.Injective P →
        ∀ (j : Fin k → ℕ), (∀ i, 2 ≤ j i) →
          (∀ i, P i ^ j i ∣ ⟮u.val⟯) →
          ∀ a e : ℝ, 51/100 ≤ a → 0 < e →
          (ψ.modulus.absNorm : ℝ) ^ (a-1/2+6*e) *
              ∏ i, 𝒩 (P i) ^ (-(1-a-6*e)) ≤
            ((fixedConductorConstant S : ℝ) * (⟮u.val⟯ : HeckeIdeal).absNorm) ^
              (a-1/2+6*e) * ∏ i, 𝒩 (P i) ^ (-(1/2 : ℝ)) := by
  obtain ⟨ψ, hle, hp, hm, hdef⟩ := rowCharacter_primitive_selected_deficit S hS u
  refine ⟨ψ, hle, hp, hm, ?_⟩
  intro k P hP hdis j hj hdiv a e ha he
  apply allocation_of_deficit _ (fun i => prime_norm_ge_one _ <| hP i) j hj
    _ _ a e (by positivity) ha he
  exact_mod_cast hdef k P hP hdis j hj hdiv

end

lemma actual_multiplicity_divisor (u : FreeRow) (p : HeckeO) (hp : Prime p) :
    (⟮p⟯ : HeckeIdeal) ^ multiplicity p u.val ∣ ⟮u.val⟯ ∧
      multiplicity p u.val < 6 := by
  refine ⟨⟨⟮unitPart u p hp⟯, ?_⟩, multiplicity_lt_six u p hp⟩
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
  exact congrArg (fun x => (⟮x⟯ : HeckeIdeal)) (unitPart_spec u p hp).1

theorem buffered_reflected_right_bound (e ε : ℝ)
    (he : 0 < e) (he' : e < 1/1000) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} [Fintype ι] (χ : ι → Character)
      (B a : ℝ) (i : ℕ), 2 < B → 51/100 ≤ a → a ≤ 1 →
      detectorMaximum χ (3*(i+1 : ℕ)*B) < a+2*e →
      ∀ (j : ι), (χ j).residue ≠ 1 →
      ∀ w : ℂ, w.re = 1-a-6*e → |w.im| ≤ (3*i+2 : ℕ)*B →
      ‖LFunction (χ j) <| 1-conj w‖ ≤
        C * (presentationComplexity (χ j) <| (3*i+2 : ℕ)*B) ^ ε := by
  obtain ⟨C, hC, hb⟩ := buffered_regular_control e ε he he' hε
  refine ⟨C, hC, ?_⟩
  intro ι _ χ B a i hB ha ha1 hmax j hχ w hw hwi
  have h := hb χ B a i hB ha ha1 hmax j w.im hwi (1-conj w) (by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have heq : 1-conj w-((2 : ℂ)+w.im*I) = ((a+6*e-2 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp; linarith
      · simp
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos <| by linarith]
    linarith)
  rw [HeckeLogarithmicInput.regular_eq_nonprincipal _ hχ] at h
  have hc : presentationComplexity (χ j) w.im ≤
      presentationComplexity (χ j) ((3*i+2 : ℕ)*B) := by
    unfold presentationComplexity HeckeLogarithmic.complexity
    rw [abs_of_nonneg <| (abs_nonneg _).trans hwi]
    gcongr
  apply (le_trans (le_add_of_nonneg_right <| norm_nonneg _) h).trans
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by
    unfold presentationComplexity HeckeLogarithmic.complexity; positivity) hc hε.le) hC.le

theorem central_deletion_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (χ ψ : Character) (a e : ℝ),
      0 < e → 51/100 ≤ a → a ≤ 1 →
      ∀ w : ℂ, w.re = 1-a-6*e →
      ‖factors χ.modulus ψ w‖ * ‖(factors χ.modulus ψ <| 1-conj w)⁻¹‖ ≤
        C * 𝒩 (radical χ.modulus) ^ (6*e+2*ε) := by
  obtain ⟨Cl, hCl, hl⟩ := factors_any_re_subpower_bound ε hε
  obtain ⟨Cr, hCr, hr⟩ := factors_radical_subpower_bound (1/2) ε (by norm_num) hε
  refine ⟨Cl*Cr, mul_pos hCl hCr, ?_⟩
  intro χ ψ a e he ha ha1 w hw
  have hR := HeckeDyadic.radical_norm_ge_one χ.modulus
  have hleft : ‖factors χ.modulus ψ w‖ ≤
      Cl * 𝒩 (radical χ.modulus) ^ (6*e+ε) := by
    apply hl χ.modulus ψ w |>.trans
    apply mul_le_mul_of_nonneg_left _ hCl.le
    apply Real.rpow_le_rpow_of_exponent_le hR
    have hm : max (-w.re) 0 ≤ 6*e := max_le (by linarith) <| by positivity
    linarith
  have hright := le_add_of_nonneg_left (norm_nonneg _) |>.trans
      <| hr χ.modulus ψ (1-conj w) <| by simp; linarith
  exact le_of_le_of_eq (mul_le_mul hleft hright (norm_nonneg _) <| by positivity) <| by
      rw [mul_mul_mul_comm, ← Real.rpow_add <| by linarith]
      congr 2
      ring

variable (e ε : ℝ) (he : 0 < e) (he' : e < 1/1000) (hε : 0 < ε)
include he he' hε

theorem buffered_same_primitive_reflected :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} [Fintype ι] (χ : ι → Character)
      (B a : ℝ) (i : ℕ), 2 < B → 51/100 ≤ a → a ≤ 1 →
      detectorMaximum χ (3*(i+1 : ℕ)*B) < a+2*e →
      ∀ (j : ι) (ψ : Character), FiniteFourier.IsPrimitiveOnIdeals ψ.residue →
      (χ j).residue ≠ 1 →
      (∀ I : HeckeIdeal, idealCoeff (χ j) I =
        if IsCoprime I (χ j).modulus then idealCoeff ψ I else 0) →
      ∀ w : ℂ, w.re = 1-a-6*e → |w.im| ≤ (3*i+2 : ℕ)*B →
      ‖LFunction (χ j) w‖ ≤ C * (ψ.modulus.absNorm : ℝ) ^ (a-1/2+6*e) *
        𝒩 (radical (χ j).modulus) ^ (6*e+2*ε) *
        (3+(3*i+2 : ℕ)*B)^2 *
        (presentationComplexity (χ j) <| (3*i+2 : ℕ)*B) ^ ε := by
  obtain ⟨Cg, hCg, hg⟩ := HeckeDyadicReflection.original_reflected_bound
  obtain ⟨Cb, hCb, hb⟩ := buffered_reflected_right_bound e ε he he' hε
  obtain ⟨Cd, hCd, hd⟩ := central_deletion_bound ε hε
  refine ⟨Cg*Cb*Cd, by positivity, ?_⟩
  intro ι _ χ B a i hB ha ha1 hmax j ψ hp hχ hm w hw hwi
  have hr := hg (χ j) ψ hp hχ hm w (by linarith) <| by linarith
  rw [show 1/2-w.re = a-1/2+6*e by rw [hw]; ring] at hr
  have hright := hb χ B a i hB ha ha1 hmax j hχ w hw hwi
  have hdel := hd (χ j) ψ a e he ha ha1 w hw
  have hpc0 : 0 ≤ presentationComplexity (χ j) ((3*i+2 : ℕ)*B) := by
    unfold presentationComplexity HeckeLogarithmic.complexity
    positivity
  calc
    _ ≤ Cg * (ψ.modulus.absNorm : ℝ) ^ (a-1/2+6*e) * (3+(3*i+2 : ℕ)*B)^2 *
        (Cb * (presentationComplexity (χ j) <| (3*i+2 : ℕ)*B) ^ ε) *
        (Cd * 𝒩 (radical (χ j).modulus) ^ (6*e+2*ε)) :=
      le_trans hr <| by
      gcongr
    _ = _ := by ring

theorem source_calibrated_reflected_allocation :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : HeckeIdeals) (hS : ∀ P ∈ S, Prime P)
      (hmaxS : ∀ P ∈ S, P.IsMaximal)
      (_hbad : CanonicalQuadraticSieve.fixedBadPrimes ⊆ S)
      (u : FreeRow), u.val ≠ 1 →
      ∃ ψ : Character, (rowCharacter S hS u).modulus ≤ ψ.modulus ∧
        FiniteFourier.IsPrimitiveOnIdeals ψ.residue ∧
        (∀ I : HeckeIdeal, idealCoeff (rowCharacter S hS u) I =
          if IsCoprime I (rowCharacter S hS u).modulus then idealCoeff ψ I else 0) ∧
        (((ProbePhysical.calibrationForSet S hmaxS).residueMonoid u.val ≠ 0) →
          (rowCharacter S hS u).residue ≠ 1 ∧ ψ.residue ≠ 1) ∧
        ∀ {ι : Type*} [Fintype ι] (η : Character) (twists : ι → Character)
          (B a : ℝ) (i : ℕ), 2 < B → 51/100 ≤ a → a ≤ 1 →
          detectorMaximum (sourceDetectorFamily S hS η u twists) (3*(i+1 : ℕ)*B) < a+2*e →
          ∀ (k : ℕ) (P : Fin k → HeckeIdeal), (∀ j, Prime <| P j) → Function.Injective P →
          ∀ (v : Fin k → ℕ), (∀ j, 2 ≤ v j) →
            (∀ j, P j ^ v j ∣ ⟮u.val⟯) →
            ∀ w : ℂ, w.re = 1-a-6*e → |w.im| ≤ (3*i+2 : ℕ)*B →
            ‖star ((ProbePhysical.calibrationForSet S hmaxS).residueMonoid u.val) *
                HeckeOrigin.continued (rowCharacter S hS u) w‖ *
                ∏ j, 𝒩 (P j) ^ (-w.re) ≤
              C * (((fixedConductorConstant S : ℝ) *
                (⟮u.val⟯ : HeckeIdeal).absNorm) ^ (a-1/2+6*e) *
                ∏ j, 𝒩 (P j) ^ (-(1/2 : ℝ))) *
                𝒩 (radical (rowCharacter S hS u).modulus) ^ (6*e+2*ε) *
                (3+(3*i+2 : ℕ)*B)^2 *
                (presentationComplexity (rowCharacter S hS u) <| (3*i+2 : ℕ)*B) ^ ε := by
  obtain ⟨C, hC, hb⟩ := buffered_same_primitive_reflected e ε he he' hε
  refine ⟨C, hC, ?_⟩
  intro S hS hmaxS hbad u hu
  obtain ⟨ψ, hle, hp, hm, hall⟩ := row_same_primitive_allocation S hS u
  have hactive (hc : (ProbePhysical.calibrationForSet S hmaxS).residueMonoid u.val ≠ 0) :
      (rowCharacter S hS u).residue ≠ 1 ∧ ψ.residue ≠ 1 := by
    have hn := calibrated_row_nonprincipal S hS hmaxS hbad u hu hc
    exact ⟨hn, fun h => hn <| (principal_iff_of_mask _ ψ hm).mpr h⟩
  refine ⟨ψ, hle, hp, hm, hactive, ?_⟩
  intro ι _ η twists B a i hB ha ha1 hbin k P hP hdis v hv hdiv w hw hwi
  have hpc0 : 0 ≤ presentationComplexity (rowCharacter S hS u) ((3*i+2 : ℕ)*B) := by
    unfold presentationComplexity HeckeLogarithmic.complexity
    positivity
  by_cases hc : (ProbePhysical.calibrationForSet S hmaxS).residueMonoid u.val = 0
  · simp only [hc, star_zero, zero_mul, norm_zero]
    positivity
  · have hn := (hactive hc).1
    have hL := hb (sourceDetectorFamily S hS η u twists) B a i hB ha ha1 hbin
      (Sum.inl true) ψ hp hn hm w hw hwi
    simp only [sourceDetectorFamily_numerator] at hL
    have hweighted : ‖star ((ProbePhysical.calibrationForSet S hmaxS).residueMonoid u.val) *
        HeckeOrigin.continued (rowCharacter S hS u) w‖ ≤ ‖LFunction (rowCharacter S hS u) w‖ := by
      rw [HeckeOrigin.continued, ite_eq_right hn, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) <| by
        rw [norm_star]
        exact (ProbePhysical.calibrationForSet S hmaxS).residueMonoid_norm_le_one _
    have hal := hall k P hP hdis v hv hdiv a e ha he
    rw [← hw] at hal
    calc
      _ ≤ (C * 𝒩 (radical (rowCharacter S hS u).modulus) ^ (6*e+2*ε) *
          (3+(3*i+2 : ℕ)*B)^2 *
          (presentationComplexity (rowCharacter S hS u) <| (3*i+2 : ℕ)*B) ^ ε) *
          ((ψ.modulus.absNorm : ℝ) ^ (a-1/2+6*e) *
          ∏ j, 𝒩 (P j) ^ (-w.re)) :=
        le_of_le_of_eq (mul_le_mul_of_nonneg_right (hweighted.trans hL) <| Finset.prod_nonneg fun j _ => Real.rpow_nonneg (by positivity) _) <| by ring
      _ ≤ _ := le_of_le_of_eq (mul_le_mul_of_nonneg_left hal <| by positivity) <| by ring

end OAI.SevenEighths.ProbeRowReflectedAllocation
