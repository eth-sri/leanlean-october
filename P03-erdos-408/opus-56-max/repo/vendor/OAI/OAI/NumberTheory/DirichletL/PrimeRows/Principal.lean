module

public import OAI.NumberTheory.DirichletL.PrimeRows.Character
public import OAI.NumberTheory.DirichletL.Hecke.RowNonprincipal
public import OAI.NumberTheory.DirichletL.Hecke.UnitRows
public import OAI.NumberTheory.DirichletL.UnitSexticWitness

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical CanonicalRowCompletion CanonicalQuadraticSieve UniqueFactorizationMonoid

local notation "O" => HeckeFamily.O

lemma rawRow_elementCoeff (u : FreeRow) (n : O) :
    elementCoeff (rawRow u) n = rowTwist (HeckeRowClosure.elementHom
      (fixedSourcePrincipal ∅ (by simp))) rowMaskElement 1 u.val n :=
  (Classical.choose_spec (HeckeRowClosure.exists_row_character_with_conductor
    (fixedSourcePrincipal ∅ (by simp)) rowMaskElement 1 u.val
    rowMaskElement_ne_zero one_ne_zero u.property.1 (dvd_mul_left _ _) (dvd_mul_right _ _))).2 n

lemma rowCharacter_principal_iff (S) (hS : ∀P∈S,Prime P) (u) :
    (rowCharacter S hS u).residue=1 ↔ (rawRow u).residue=1 :=
  HeckeFiniteDeletion.principal_iff_of_mask _ _ (excludePrimes_mask (rawRow u) S hS)

lemma supported_coprime_row_fixed (r : O) (hr : Supported (Ideal.span {r})) :
    IsCoprime (Ideal.span {r})
      ((fixedSourcePrincipal ∅ (by simp)).modulus*Ideal.span {rowMaskElement}*
        Ideal.span {(72:O)}) := by
  have hl : IsCoprime λ₀ r :=
    PrimaryIdealUnitReindex.lambda_prime_actual.irreducible.coprime_iff_not_dvd.mpr
      ((supported_span_iff r).mp hr).1
  have hn : IsCoprime (-2) r := negative_two_prime.irreducible.coprime_iff_not_dvd.mpr
    (by simpa  using ((supported_span_iff r).mp hr).2)
  have h2 : IsCoprime 2 r := hn.of_isCoprime_of_dvd_left ⟨-1,by ring⟩
  rw [show (fixedSourcePrincipal ∅ (by simp)).modulus=1 by simp [fixedSourcePrincipal,HeckeRayFamily.character,Character.ofResidue],one_mul]
  exact ((Ideal.isCoprime_span_singleton_iff _ _).mpr ((h2.mul_left hl).symm)).mul_right
    ((Ideal.isCoprime_span_singleton_iff _ _).mpr (show IsCoprime 72 r by
        convert (h2.pow_left (m:=3)).mul_left (ShortDraftCRT.nine_coprime_of_not_lambda_dvd r
              ((supported_span_iff r).mp hr).1) using 1
        norm_num).symm)

theorem rawRow_principal_supported_isUnit (u : FreeRow)
    (hu : Supported (Ideal.span {u.val})) (hp : (rawRow u).residue=1) : IsUnit u.val := by
  obtain ⟨v,hv⟩ := exists_supported_primary_unit u.val hu
  let r : O := v*u.val
  have hspan := Ideal.span_singleton_mul_left_unit v.isUnit u.val
  have hr := hspan.symm ▸ hu
  have hone : Ideal.span {u.val} =1 := by
    rw [←hspan,←Ideal.prod_normalizedFactors_eq_self hr.1,show normalizedFactors (Ideal.span {r})=0 by
        apply Multiset.eq_zero_iff_forall_notMem.mpr
        intro P hP
        exact Nat.not_dvd_of_pos_of_lt (Multiset.count_pos.mpr hP) (by
            rw [hspan]
            exact u.property.2 P) (HeckeRowNonprincipal.principal_row_multiplicity
                  (fixedSourcePrincipal ∅ (by simp)) (rawRow u) rowMaskElement 1 u.val
                  (dvd_mul_left _ _) (dvd_mul_right _ _) v⁻¹ 0 0 r hr hv (by simp [r]) (rawRow_elementCoeff u) hp P hP ((supported_coprime_row_fixed r hr).symm.of_isCoprime_of_dvd_right (dvd_of_mem_normalizedFactors hP))),Multiset.prod_zero]
  exact Ideal.span_singleton_eq_top.mp (by grind)

lemma idealCoeff_principal_eq_one (χ) (hχ : χ.residue=1)
    (I) (hI : idealCoeff χ I≠0) : idealCoeff χ I=1 := by
  change IdealCharacter.value χ.modulus χ.residue I=1
  change IdealCharacter.value χ.modulus χ.residue I≠0 at hI
  unfold IdealCharacter.value at *
  split_ifs at * with hzero
  · grind
  · rw [hχ,MulChar.one_apply (MulChar.apply_ne_zero_iff.mp hI)]

variable (S : Finset (Ideal O)) (hS : ∀P∈S,Prime P) (hbad : CanonicalQuadraticSieve.fixedBadPrimes⊆S) (u : FreeRow)
include hbad

theorem rowCharacter_unit_nonprincipal
    (v : Oˣ) (hu : u.val=(v:O)) (hv : v≠1) :
    (rowCharacter S hS u).residue≠1 := by
  obtain ⟨P,hmax,hPS,hN,hg,hodd,hval0,hval1⟩ := UnitSexticWitness.exists_unit_witness v hv S 0
  let : P.IsMaximal := hmax
  let Q : PrimeIdeal := ⟨P,Ideal.prime_of_isPrime (show P≠0 by grind) hmax.isPrime⟩
  have he : idealCoeff (rowCharacter S hS u) P=idealRowHom v P := by
    rw [rowCharacter_coeff S hS hbad,highExclusion_prime S hS Q,ite_eq_right hPS,one_mul,hu]
  grind [idealCoeff_principal_eq_one]

theorem rowCharacter_principal_supported_eq_one
    (hu : Supported (Ideal.span {u.val})) (hp : (rowCharacter S hS u).residue=1) : u.val=1 := by
  obtain ⟨v,hv⟩ := rawRow_principal_supported_isUnit u hu ((rowCharacter_principal_iff S hS u).mp hp)
  by_contra hn
  exact rowCharacter_unit_nonprincipal S hS hbad u v hv.symm (by
      intro he
      subst v
      exact hn hv.symm) hp
