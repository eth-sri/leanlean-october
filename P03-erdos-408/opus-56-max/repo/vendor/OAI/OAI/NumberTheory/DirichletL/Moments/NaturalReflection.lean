module

public import OAI.NumberTheory.DirichletL.Moments.NaturalPrimitive
public import OAI.NumberTheory.DirichletL.Moments.ReflectionDeletion
public import OAI.NumberTheory.DirichletL.Hecke.Conjugation

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentNaturalReflection

open HeckeFamily CenteredMomentReflectionDeletion CenteredMomentNaturalPrimitive EisensteinSchwartzPoisson

local notation "O" => HeckeFamily.O

local instance : IsPrincipalIdealRing O := IsCyclotomicExtension.Rat.three_pid K

variable (χ : Character)

lemma polynomial_coeff_congr (ψ)
    (h : ∀I,idealCoeff χ I=idealCoeff ψ I) (W) (X) :
    HeckeDyadic.polynomial χ false W X 0 0=HeckeDyadic.polynomial ψ false W X 0 0 := by
  unfold HeckeDyadic.polynomial
  congr 1
  apply tsum_congr
  intro I
  unfold HeckeDyadic.summand HeckeDyadic.coefficient
  grind

variable (hn : χ.residue≠1)
include hn

theorem original_natural_reflection :
    ∃(ψ : Character)(G : ℂ),FiniteFourier.IsPrimitiveOnIdeals ψ.residue ∧ ψ.residue≠1 ∧ ‖G‖=1 ∧
      let S := redundantSet χ.modulus ψ.modulus
      let hS := redundantSet_prime χ.modulus ψ.modulus
      ψ.modulus.absNorm*(redundantIdeal χ.modulus ψ.modulus).absNorm≤χ.modulus.absNorm ∧
      IsCoprime (redundantIdeal χ.modulus ψ.modulus) ψ.modulus ∧
      (∀I,idealCoeff χ I=idealCoeff (ψ.excludePrimes S hS) I) ∧
      ∀(W : 𝓢(ℝ,ℂ))(X : ℝ),0<X →
        (∀D∈S.powerset,Summable (reflectedTerm ψ ψ.inverse S hS (paperRadialFourier W)
          X ψ.modulus.absNorm D)) ∧
        HeckeDyadic.polynomial χ false W X 0 0=
          G*∑D∈S.powerset,∑'H : SmoothIdeal S,
            reflectedTerm ψ ψ.inverse S hS (paperRadialFourier W) X ψ.modulus.absNorm D H := by
  obtain ⟨ψ,hmod,hprim,hne,hsq,hcop,hdvd,hnorm,hcoeff⟩ := show ∃ψ : Character,χ.modulus≤ψ.modulus ∧ FiniteFourier.IsPrimitiveOnIdeals ψ.residue ∧ (χ.residue≠1 → ψ.residue≠1) ∧ Squarefree (redundantIdeal χ.modulus ψ.modulus) ∧ IsCoprime (redundantIdeal χ.modulus ψ.modulus) ψ.modulus ∧ ψ.modulus*redundantIdeal χ.modulus ψ.modulus∣χ.modulus ∧ ψ.modulus.absNorm*(redundantIdeal χ.modulus ψ.modulus).absNorm≤χ.modulus.absNorm ∧ ∀I : Ideal O,idealCoeff χ I=idealCoeff (ψ.excludePrimes (redundantSet χ.modulus ψ.modulus) (redundantSet_prime χ.modulus ψ.modulus)) I by
      obtain ⟨ψ,hmod,hprim,_,hmask⟩ := exists_primitive_character χ
      refine ⟨ψ,hmod,hprim,?_,OAI.IdealMobiusDivisorSum.squarefree_support_product (redundantSet_subset χ.modulus ψ.modulus),redundantIdeal_coprime _ _ ψ.modulus_ne_bot,
        primitive_redundant_dvd _ _ χ.modulus_ne_bot ψ.modulus_ne_bot (Ideal.dvd_iff_le.mpr hmod),
        by
            have hM := χ.modulus_ne_bot
            have h := Nat.le_of_dvd (Nat.pos_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hM))
              (map_dvd Ideal.absNorm (primitive_redundant_dvd χ.modulus ψ.modulus hM ψ.modulus_ne_bot (Ideal.dvd_iff_le.mpr hmod)))
            grind,
        by
            intro I
            rw [hmask I,idealCoeff_excludePrimes]
            have hm := coprime_original_iff I χ.modulus ψ.modulus χ.modulus_ne_bot ψ.modulus_ne_bot
              (Ideal.dvd_iff_le.mpr hmod)
            by_cases hC : IsCoprime I ψ.modulus
            · grind
            · have hz : idealCoeff ψ I=0 := by simpa only [hC,ite_false] using idealCoeff_source_mask ψ I
              grind⟩
      intro hχ hψ
      exact hχ ((HeckeFiniteDeletion.principal_iff_of_mask χ ψ hmask).mpr hψ)
  obtain ⟨G,hG,hreflection⟩ := show ∃G : ℂ,‖G‖=1 ∧ ∀(S : Finset (Ideal O))(hS : ∀P∈S,Prime P) (W : 𝓢(ℝ,ℂ))(X : ℝ),0<X → (∀D∈S.powerset,Summable (reflectedTerm ψ ψ.inverse S hS (paperRadialFourier W) X (ψ.modulus.absNorm:ℝ) D)) ∧ HeckeDyadic.polynomial (ψ.excludePrimes S hS) false W X 0 0= G*∑D∈S.powerset,∑'H : SmoothIdeal S, reflectedTerm ψ ψ.inverse S hS (paperRadialFourier W) X (ψ.modulus.absNorm:ℝ) D H by
      rcases ψ with ⟨M,hM,χ,hu,p,hp0,hpm⟩
      obtain ⟨c,hc⟩ := Submodule.IsPrincipal.principal M
      subst M
      let : NeZero c := ⟨by simpa  using hM⟩
      refine ⟨TraceCharacter.normalizedGauss c χ,TraceCharacter.normalizedGauss_norm c χ hprim,?_⟩
      intro S hS W X hX
      have hh := primitive_deleted_reflection c χ hu hprim (hne hn) S hS W X hX
      rwa [ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span] at hh
  refine ⟨ψ,G,hprim,hne hn,hG,hnorm,hcop,hcoeff,?_⟩
  intro W X hX
  have hh := hreflection _ (redundantSet_prime χ.modulus ψ.modulus) W X hX
  exact ⟨hh.1,(polynomial_coeff_congr χ _ hcoeff W X).trans hh.2⟩

theorem original_inverse_reflection :
    ∃(ψ : Character)(G : ℂ),FiniteFourier.IsPrimitiveOnIdeals ψ.residue ∧ ψ.residue≠1 ∧ ‖G‖=1 ∧
      let S := redundantSet χ.modulus ψ.modulus
      ψ.modulus.absNorm*(redundantIdeal χ.modulus ψ.modulus).absNorm≤χ.modulus.absNorm ∧
      ∀(W : 𝓢(ℝ,ℂ))(X : ℝ),0<X →
        HeckeDyadic.polynomial χ false W X 0 0=
          G*∑D∈S.powerset,∑'H : SmoothIdeal S,
            UniqueFactorizationMonoid.moebius (∏P∈D,P) *idealCoeff ψ (∏P∈D,P)*
              idealCoeff ψ.inverse H.val.val /
              Real.sqrt (Ideal.absNorm (∏P∈D,P) *norm H.val) *
              HeckeDyadic.polynomial χ.inverse false (paperRadialFourier W)
                (ψ.modulus.absNorm * Ideal.absNorm (∏P∈D,P) /(X*norm H.val)) 0 0 := by
  obtain ⟨ψ,G,hprim,hne,hG,hnorm,hcop,hcoeff,hreflect⟩ := original_natural_reflection χ hn
  refine ⟨ψ,G,hprim,hne,hG,hnorm,?_⟩
  intro W X hX
  rw [(hreflect W X hX).2]
  congr 1
  apply Finset.sum_congr rfl
  intro D hD
  apply tsum_congr
  intro H
  unfold reflectedTerm
  rw [←polynomial_coeff_congr χ.inverse _
    (by
        intro I
        rw [idealCoeff_inverse_conj,hcoeff,idealCoeff_excludePrimes,idealCoeff_excludePrimes,
          idealCoeff_inverse_conj]
        grind)]
