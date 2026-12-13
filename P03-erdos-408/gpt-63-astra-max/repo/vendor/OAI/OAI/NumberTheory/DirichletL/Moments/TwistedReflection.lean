module

public import OAI.NumberTheory.DirichletL.Moments.ReflectionDeletion
public import OAI.NumberTheory.DirichletL.Hecke.DetectorDyadicSupport

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentNaturalPrimitive
open scoped Classical
open HeckeFamily IdealMobiusDivisorSum UniqueFactorizationMonoid

section
variable (M C : HeckeIdeal)

def redundantSet : HeckeIdeals := primeSupport M\primeSupport C
def redundantIdeal : HeckeIdeal := ∏P∈redundantSet M C,P

lemma redundantSet_prime : ∀P∈redundantSet M C,Prime P :=
  fun _ h=>support_prime (Finset.mem_sdiff.mp h).1

lemma redundantSet_subset : redundantSet M C⊆primeSupport M :=
  Finset.sdiff_subset

lemma redundantIdeal_squarefree : Squarefree <| redundantIdeal M C :=
  squarefree_support_product <| redundantSet_subset M C

lemma redundantIdeal_ne_zero : redundantIdeal M C≠0 :=
  support_product_ne_zero <| redundantSet_subset M C

lemma redundantIdeal_support : primeSupport (redundantIdeal M C)=redundantSet M C := by
  unfold primeSupport redundantIdeal
  rw [factors_support_product <| redundantSet_subset M C]
  exact Finset.val_toFinset _

lemma redundantIdeal_coprime (hC : C≠0) : IsCoprime (redundantIdeal M C) C := by
  apply IdealCoprimeSieveOperator.primeSupport_disjoint_iff (redundantIdeal_ne_zero M C) hC |>.mp
  rw [redundantIdeal_support]
  exact Finset.disjoint_left.mpr fun P hp hc=>Finset.mem_sdiff.mp hp |>.2 hc

variable (hM : M≠0) (hC : C≠0) (hCM : C∣M)
include hM hC hCM

lemma primitive_redundant_dvd :
    C*redundantIdeal M C∣M := redundantIdeal_coprime M C hC |>.symm.mul_dvd hCM
    <| support_product_dvd hM <| redundantSet_subset M C

lemma primitive_redundant_norm :
    C.absNorm*(redundantIdeal M C).absNorm≤M.absNorm := by
  have h := Nat.le_of_dvd (Nat.pos_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hM)
    <| map_dvd Ideal.absNorm <| primitive_redundant_dvd M C hM hC hCM
  simpa using h

end

lemma coprime_support_iff (I M : HeckeIdeal) (hM : M≠0) :
    IsCoprime I M ↔ ∀P∈primeSupport M,IsCoprime I P := by
  have hprod (s : Multiset HeckeIdeal) : IsCoprime I s.prod ↔ ∀P∈s,IsCoprime I P := by
    induction s using Multiset.induction_on with
    | empty => simpa using (isCoprime_one_right : IsCoprime I (1 : HeckeIdeal))
    | cons a s ih => simp only [Multiset.prod_cons,IsCoprime.mul_right_iff,Multiset.mem_cons,
        forall_eq_or_imp,ih]
  trans IsCoprime I (normalizedFactors M).prod
  · rw [Ideal.prod_normalizedFactors_eq_self hM]
  · simpa only [primeSupport,Multiset.mem_toFinset] using hprod <| normalizedFactors M

lemma coprime_original_iff (I M C : HeckeIdeal) (hM : M≠0) (hC : C≠0) (hCM : C∣M) :
    IsCoprime I M ↔ IsCoprime I C ∧ ∀P∈redundantSet M C,IsCoprime I P := by
  constructor
  · intro h
    refine ⟨h.of_isCoprime_of_dvd_right hCM,?_⟩
    intro P hP
    exact coprime_support_iff I M hM |>.mp h P <| redundantSet_subset M C hP
  · rintro ⟨hIC,hIR⟩
    apply coprime_support_iff I M hM |>.mpr
    intro P hP
    by_cases hPC : P∈primeSupport C
    · exact coprime_support_iff I C hC |>.mp hIC P hPC
    · exact hIR P <| Finset.mem_sdiff.mpr ⟨hP,hPC⟩

theorem idealCoeff_natural_deletion (χ ψ : Character) (hmod : χ.modulus≤ψ.modulus)
    (hmask : ∀I : HeckeIdeal,idealCoeff χ I=if IsCoprime I χ.modulus then idealCoeff ψ I else 0)
    (I : HeckeIdeal) :
    idealCoeff χ I=idealCoeff (ψ.excludePrimes (redundantSet χ.modulus ψ.modulus)
      <| redundantSet_prime χ.modulus ψ.modulus) I := by
  rw [hmask I,idealCoeff_excludePrimes]
  have hm := coprime_original_iff I χ.modulus ψ.modulus χ.modulus_ne_bot ψ.modulus_ne_bot
    <| Ideal.dvd_iff_le.mpr hmod
  by_cases hC : IsCoprime I ψ.modulus
  · simp_all
  · simp only [show idealCoeff ψ I=0 by simpa only [hC,ite_false] using idealCoeff_source_mask ψ I,ite_self]

theorem exists_natural_primitive (χ : Character) :
    ∃ψ : Character,χ.modulus≤ψ.modulus ∧
      FiniteFourier.IsPrimitiveOnIdeals ψ.residue ∧
      (χ.residue≠1 → ψ.residue≠1) ∧
      Squarefree (redundantIdeal χ.modulus ψ.modulus) ∧
      IsCoprime (redundantIdeal χ.modulus ψ.modulus) ψ.modulus ∧
      ψ.modulus*redundantIdeal χ.modulus ψ.modulus∣χ.modulus ∧
      ψ.modulus.absNorm*(redundantIdeal χ.modulus ψ.modulus).absNorm≤χ.modulus.absNorm ∧
      ∀I : HeckeIdeal,idealCoeff χ I=idealCoeff
        (ψ.excludePrimes (redundantSet χ.modulus ψ.modulus)
          <| redundantSet_prime χ.modulus ψ.modulus) I := by
  obtain ⟨ψ,hmod,hprim,_,hmask⟩ := exists_primitive_character χ
  refine ⟨ψ,hmod,hprim,?_,redundantIdeal_squarefree _ _,redundantIdeal_coprime _ _ ψ.modulus_ne_bot,
    primitive_redundant_dvd _ _ χ.modulus_ne_bot ψ.modulus_ne_bot <| Ideal.dvd_iff_le.mpr hmod,
    primitive_redundant_norm _ _ χ.modulus_ne_bot ψ.modulus_ne_bot <| Ideal.dvd_iff_le.mpr hmod,
    idealCoeff_natural_deletion χ ψ hmod hmask⟩
  intro hχ hψ
  exact hχ <| HeckeFiniteDeletion.principal_iff_of_mask χ ψ hmask |>.mpr hψ

end OAI.SevenEighths.CenteredMomentNaturalPrimitive

namespace OAI.SevenEighths.CenteredMomentNaturalReflection
open scoped Classical SchwartzMap
open HeckeFamily CenteredMomentReflectionDeletion CenteredMomentNaturalPrimitive
open EisensteinSchwartzPoisson

local instance : IsPrincipalIdealRing HeckeO := IsCyclotomicExtension.Rat.three_pid K

lemma polynomial_coeff_congr (χ ψ : Character)
    (h : ∀I,idealCoeff χ I=idealCoeff ψ I) (W : ℝ→ℂ) (X : ℝ) :
    HeckeDyadic.polynomial χ false W X 0 0=HeckeDyadic.polynomial ψ false W X 0 0 := by
  unfold HeckeDyadic.polynomial
  congr 1
  apply tsum_congr
  intro I
  unfold HeckeDyadic.summand HeckeDyadic.coefficient
  rw [h]

lemma inverse_deletion_coeff (χ ψ : Character) (S : HeckeIdeals)
    (hS : ∀P∈S,Prime P) (h : ∀I,idealCoeff χ I=idealCoeff (ψ.excludePrimes S hS) I)
    (I : HeckeIdeal) : idealCoeff χ.inverse I=idealCoeff (ψ.inverse.excludePrimes S hS) I := by
  rw [idealCoeff_inverse_conj,h,idealCoeff_excludePrimes,idealCoeff_excludePrimes,
    idealCoeff_inverse_conj]
  split_ifs <;> simp

theorem primitive_character_deleted (ψ : Character)
    (hp : FiniteFourier.IsPrimitiveOnIdeals ψ.residue) (hn : ψ.residue≠1) :
    ∃G : ℂ,‖G‖=1 ∧ ∀(S : HeckeIdeals)(hS : ∀P∈S,Prime P)
      (W : 𝒮ℂ)(X : ℝ),0<X →
      (∀D∈S.powerset,Summable (reflectedTerm ψ ψ.inverse S hS (paperRadialFourier W)
        X (ψ.modulus.absNorm:ℝ) D)) ∧
      HeckeDyadic.polynomial (ψ.excludePrimes S hS) false W X 0 0=
        G*∑D∈S.powerset,∑'H : SmoothIdeal S,
          reflectedTerm ψ ψ.inverse S hS (paperRadialFourier W) X (ψ.modulus.absNorm:ℝ) D H := by
  rcases ψ with ⟨M,hM,χ,hu,p,hp0,hpm⟩
  obtain ⟨c,hc⟩ := Submodule.IsPrincipal.principal M
  change M=⟮c⟯ at hc
  subst M
  let : NeZero c := ⟨by simpa only [ne_eq,Ideal.span_singleton_eq_bot] using hM⟩
  refine ⟨TraceCharacter.normalizedGauss c χ,TraceCharacter.normalizedGauss_norm c χ hp,?_⟩
  intro S hS W X hX
  have hh := primitive_deleted_reflection c χ hu hp hn S hS W X hX
  rw [ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span] at hh
  exact hh

variable (χ : Character) (hn : χ.residue≠1)
include hn

theorem original_natural_reflection :
    ∃(ψ : Character)(G : ℂ),FiniteFourier.IsPrimitiveOnIdeals ψ.residue ∧ ψ.residue≠1 ∧ ‖G‖=1 ∧
      let S := redundantSet χ.modulus ψ.modulus
      let hS := redundantSet_prime χ.modulus ψ.modulus
      ψ.modulus.absNorm*(redundantIdeal χ.modulus ψ.modulus).absNorm≤χ.modulus.absNorm ∧
      IsCoprime (redundantIdeal χ.modulus ψ.modulus) ψ.modulus ∧
      (∀I,idealCoeff χ I=idealCoeff (ψ.excludePrimes S hS) I) ∧
      ∀(W : 𝒮ℂ)(X : ℝ),0<X →
        (∀D∈S.powerset,Summable (reflectedTerm ψ ψ.inverse S hS (paperRadialFourier W)
          X (ψ.modulus.absNorm:ℝ) D)) ∧
        HeckeDyadic.polynomial χ false W X 0 0=
          G*∑D∈S.powerset,∑'H : SmoothIdeal S,
            reflectedTerm ψ ψ.inverse S hS (paperRadialFourier W) X (ψ.modulus.absNorm:ℝ) D H := by
  obtain ⟨ψ,hmod,hprim,hne,hsq,hcop,hdvd,hnorm,hcoeff⟩ := exists_natural_primitive χ
  obtain ⟨G,hG,hreflection⟩ := primitive_character_deleted ψ hprim <| hne hn
  refine ⟨ψ,G,hprim,hne hn,hG,hnorm,hcop,hcoeff,?_⟩
  intro W X hX
  have hh := hreflection _ (redundantSet_prime χ.modulus ψ.modulus) W X hX
  exact ⟨hh.1,polynomial_coeff_congr χ _ hcoeff W X |>.trans hh.2⟩

theorem original_inverse_reflection :
    ∃(ψ : Character)(G : ℂ),FiniteFourier.IsPrimitiveOnIdeals ψ.residue ∧ ψ.residue≠1 ∧ ‖G‖=1 ∧
      let S := redundantSet χ.modulus ψ.modulus
      ψ.modulus.absNorm*(redundantIdeal χ.modulus ψ.modulus).absNorm≤χ.modulus.absNorm ∧
      ∀(W : 𝒮ℂ)(X : ℝ),0<X →
        HeckeDyadic.polynomial χ false W X 0 0=
          G*∑D∈S.powerset,∑'H : SmoothIdeal S,
            (UniqueFactorizationMonoid.moebius <| ∏P∈D,P:ℂ)*idealCoeff ψ (∏P∈D,P)*
              idealCoeff ψ.inverse H.val.val /
              (Real.sqrt <| 𝒩 (∏P∈D,P)*norm H.val:ℂ)*
              HeckeDyadic.polynomial χ.inverse false (paperRadialFourier W)
                ((ψ.modulus.absNorm:ℝ)*𝒩 (∏P∈D,P)/(X*norm H.val)) 0 0 := by
  obtain ⟨ψ,G,hprim,hne,hG,hnorm,hcop,hcoeff,hreflect⟩ := original_natural_reflection χ hn
  refine ⟨ψ,G,hprim,hne,hG,hnorm,?_⟩
  intro W X hX
  rw [hreflect W X hX |>.2]
  congr 1
  apply Finset.sum_congr rfl
  intro D hD
  apply tsum_congr
  intro H
  unfold reflectedTerm
  rw [←polynomial_coeff_congr χ.inverse _
    <| inverse_deletion_coeff χ ψ _ (redundantSet_prime χ.modulus ψ.modulus) hcoeff]

end OAI.SevenEighths.CenteredMomentNaturalReflection

namespace OAI.SevenEighths.CenteredMomentTwistedReflection
open scoped Classical ContDiff
open HeckeFamily

lemma polynomial_twisted_source (χ : Character) (W : ℝ→ℂ) (X t : ℝ) (hX : 0<X) :
    HeckeDyadic.polynomial χ false W X 0 (2*Real.pi*t)=
      HeckeDyadic.polynomial χ false (CompletedHeight.normTwistedSource W t) X 0 0 := by
  unfold HeckeDyadic.polynomial
  congr 1
  apply tsum_congr
  intro I
  have hm := HeckeDetectorDyadicBridge.norm_phase (I.val.absNorm:ℝ) X (HeckeDyadic.norm_pos I) hX 0 t
  simp only [neg_zero,Complex.cpow_zero,one_mul,Complex.zero_re,Complex.zero_im,sub_zero] at hm
  unfold HeckeDyadic.summand HeckeDyadic.coefficient
  simp only [Bool.false_eq_true,ite_false,HeckeDyadic.shift,Complex.ofReal_zero,zero_mul,sub_zero,
    neg_zero,Complex.cpow_zero,mul_one,CompletedHeight.normTwistedSource]
  simp only [HeckeDyadic.norm,HeckeDyadic.shift] at hm ⊢
  rw [hm]
  simp only [Complex.ofReal_zero]
  ring

end OAI.SevenEighths.CenteredMomentTwistedReflection
