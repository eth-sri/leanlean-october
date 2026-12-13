module

public import OAI.NumberTheory.DirichletL.Moments.NonprincipalGate
public import OAI.NumberTheory.DirichletL.Moments.CommonMaskExpansion
public import OAI.NumberTheory.DirichletL.Moments.CoreFloor

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentNaturalRowSource
open scoped Classical
open HeckeFamily CompletedGauss UniqueFactorizationMonoid ConcretePrimeRowBridge

lemma support_prime (R P : HeckeIdeal) (hP : P∈primeSupport R) : Prime P :=
  prime_of_normalized_factor P <| Multiset.mem_toFinset.mp hP

lemma coprime_support_iff (I R : HeckeIdeal) (hR : R≠0) :
    (∀P∈primeSupport R,IsCoprime I P) ↔ IsCoprime I R := by
  constructor
  · intro h
    have aux : ∀s : Multiset HeckeIdeal,(∀P∈s,IsCoprime I P)→IsCoprime I s.prod := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simpa using (isCoprime_one_right : IsCoprime I 1)
      | @cons a s ih =>
        intro hs
        rw [Multiset.prod_cons]
        exact hs a (Multiset.mem_cons_self _ _) |>.mul_right
          <| ih fun P hP=>hs P <| Multiset.mem_cons_of_mem hP
    rw [←Ideal.prod_normalizedFactors_eq_self hR]
    exact aux _ fun P hP=>h P <| Multiset.mem_toFinset.mpr hP
  · intro h P hP
    exact h.of_isCoprime_of_dvd_right <| dvd_of_mem_normalizedFactors <| Multiset.mem_toFinset.mp hP

section
variable (χ : Character)

def excluded (R : HeckeIdeal) : Character :=
  χ.excludePrimes (primeSupport R) <| support_prime R

lemma excluded_ideal (R : HeckeIdeal) (hR : R≠0) (I : HeckeIdeal) :
    idealCoeff (excluded χ R) I=if IsCoprime I R then idealCoeff χ I else 0 := by
  simp only [excluded,idealCoeff_excludePrimes,coprime_support_iff I R hR]

variable (hχ0 : elementCoeff χ 0=0) (R : HeckeIdeal) (hR : R≠0) (n : HeckeO)
include hχ0 hR

lemma excluded_element :
    elementCoeff (excluded χ R) n=
      if IsCoprime ⟮n⟯ R then elementCoeff χ n else 0 := by
  by_cases hn : n=0
  · subst n
    rw [show elementCoeff (excluded χ R) 0=0 by
      rw [excluded,Character.excludePrimes,elementCoeff_refineModulus,hχ0]
      split_ifs <;> rfl,hχ0]
    split_ifs <;> rfl
  · rw [←idealCoeff_span _ hn,excluded_ideal χ R hR,idealCoeff_span χ hn]

lemma excluded_element_generator :
    elementCoeff (excluded χ R) n=
      if IsCoprime n <| idealGenerator R then elementCoeff χ n else 0 := by
  rw [excluded_element χ hχ0 R hR]
  conv_lhs => rw [←span_idealGenerator R,Ideal.isCoprime_span_singleton_iff]

end
open HeckeRowClosure CanonicalRowCompletion CenteredMomentSecondHeightFamily
open CenteredMomentFixedRowMask CenteredExceptionalProfile

structure NaturalRow (η : Character) (z : HeckeO) where
  character : Character
  modulus_bound : character.modulus.absNorm≤rowConductorBound η fixedBadMask 1 z
  element : ∀n,elementCoeff character n=rowTwist (elementHom η) fixedBadMask 1 z n

def naturalRow (η : Character) (z : HeckeO) (hz : z≠0) : NaturalRow η z := by
  let e:=exists_row_character_with_conductor η fixedBadMask 1 z
    fixedBadMask_ne_zero one_ne_zero hz (dvd_mul_right _ _) <| dvd_mul_left _ _
  exact ⟨Classical.choose e,Classical.choose_spec e |>.1,Classical.choose_spec e |>.2⟩

section
variable {η : Character} {z : HeckeO} (F : NaturalRow η z)

lemma NaturalRow.ideal (I : HeckeIdeal) :
    idealCoeff F.character I=idealCoeff η I*idealRowHom (fixedBadMask^6*z) I := by
  simpa using idealCoeff_eq_row η F.character fixedBadMask 1 z F.element I

lemma NaturalRow.element_zero :
    elementCoeff F.character 0=0 := by
  rw [F.element]
  change elementHom η 0*idealRowHom (fixedBadMask^6*1^4*z) ⟮(0:HeckeO)⟯=0
  rw [Ideal.span_singleton_zero]
  change elementHom η 0*idealRowHom (fixedBadMask^6*1^4*z) (0:HeckeIdeal)=0
  rw [idealRowHom (fixedBadMask^6*1^4*z) |>.map_zero,mul_zero]

section
variable (R : HeckeIdeal) (hR : R≠0)
include hR

lemma NaturalRow.masked_element (n : HeckeO) :
    elementCoeff (excluded F.character R) n=
      rowTwist (elementHom η) (fixedBadMask*idealGenerator R) 1 z n := by
  rw [excluded_element_generator F.character F.element_zero R hR,F.element]
  simpa using row_mask_mul η fixedBadMask (idealGenerator R) 1 z n
      (dvd_mul_right _ _) (dvd_mul_left _ _) |>.symm

lemma NaturalRow.masked_ideal (I : HeckeIdeal) :
    idealCoeff (excluded F.character R) I=
      idealCoeff η I*idealRowHom ((fixedBadMask*idealGenerator R)^6*z) I := by
  simpa using idealCoeff_eq_row η (excluded F.character R)
    (fixedBadMask*idealGenerator R) 1 z (F.masked_element R hR) I

end

theorem NaturalRow.nonprincipal (hz : z≠0) (Q R : HeckeIdeal) (hR : R≠0)
    (hex : ¬FixedInducingRow η Q (fixedBadMask*idealGenerator R) 1 z) :
    F.character.residue≠1 := by
  have hbase : ¬FixedInducingRow η Q fixedBadMask 1 z := fun h => hex <| fixedInducingRow_mul_mask_iff η Q fixedBadMask (idealGenerator R) 1 z
      fixedBadMask_ne_zero (idealGenerator_ne_zero R hR) one_ne_zero hz
      (dvd_mul_right _ _) (dvd_mul_left _ _) |>.mpr h
  exact CenteredMomentNonprincipalGate.actual_row_nonprincipal η F.character Q fixedBadMask 1 z
    (by simpa using F.element) hbase

end

def fixedConductorFactor : ℕ := ⟮fixedBadMask⟯.absNorm*⟮(72:HeckeO)⟯.absNorm

section
variable {η : Character} {z : HeckeO} (F : NaturalRow η z)

lemma NaturalRow.natural_modulus_bound :
    F.character.modulus.absNorm≤η.modulus.absNorm*fixedConductorFactor*⟮z⟯.absNorm := by
  simpa [rowConductorBound,fixedConductorFactor,Ideal.span_singleton_one,mul_assoc] using F.modulus_bound

theorem NaturalRow.modulus_power_bound (Z m q Cz : ℝ) (hZ : 0<Z) (_hCz : 0≤Cz)
    (hη : (η.modulus.absNorm:ℝ)≤Z^m)
    (hz : 𝒩 ⟮z⟯≤Cz*Z^q) :
    (F.character.modulus.absNorm:ℝ)≤(fixedConductorFactor:ℝ)*Cz*Z^(m+q) := by
  have hb : (F.character.modulus.absNorm:ℝ)≤
      (η.modulus.absNorm:ℝ)*(fixedConductorFactor:ℝ)*𝒩 ⟮z⟯ :=
    by exact_mod_cast F.natural_modulus_bound
  apply hb.trans
  exact le_of_le_of_eq (mul_le_mul (mul_le_mul_of_nonneg_right hη <| Nat.cast_nonneg _) hz
        (Nat.cast_nonneg _) <| mul_nonneg (Real.rpow_nonneg hZ.le _) <| Nat.cast_nonneg _) <| by rw [Real.rpow_add hZ]; ring

end
open CenteredMomentHeckeHeight CenteredMomentHeckeTwist CenteredMomentHeckeSlots
open CenteredMomentRetainedEnergy

section
variable {η : Character} {z : HeckeO} (F : NaturalRow η z) (R : HeckeIdeal) (hR : R≠0)
include hR

lemma NaturalRow.masked_plain (W : ℝ→ℂ) (t X : ℝ) :
    rowTwistedSum η (fixedBadMask*idealGenerator R) 1 z W t X=
      twistedIdealSum (excluded F.character R) W t X := rowTwistedSum_eq η (excluded F.character R) (fixedBadMask*idealGenerator R) 1 z
    (by simpa using F.masked_element R hR) W t X

lemma NaturalRow.masked_slot (S : HeckeIdeals) (β : HeckeIdeal→ℂ) (t : ℝ) :
    rowSlot η (fixedBadMask*idealGenerator R) 1 z S β t=
      ∑I∈S,β I*idealCoeff (excluded F.character R) I*(I.absNorm:ℂ)^(Complex.I*t) := by
  unfold rowSlot
  apply Finset.sum_congr rfl
  intro I hI
  rw [F.masked_ideal R hR I,one_mul]

end

theorem NaturalRow.masked_positive {ι : Type*} [Fintype ι] [DecidableEq ι]
    {η : Character} {z : HeckeO} (F : NaturalRow η z) (R : HeckeIdeal) (hR : R≠0)
    (W₁ W₂ : ℝ→ℂ) (S : ι→HeckeIdeals) (β : ι→HeckeIdeal→ℂ)
    (P : ι→ℝ) (t X₁ X₂ : ℝ) :
    positiveSlotRow η (fixedBadMask*idealGenerator R) 1 z W₁ W₂ S β P t X₁ X₂=
      (Real.sqrt <| X₁*X₂*∏i,P i:ℂ)⁻¹*
        (twistedIdealSum (excluded F.character R) W₁ t X₁*
          twistedIdealSum (excluded F.character R) W₂ t X₂*
          ∏i,∑I∈S i,β i I*idealCoeff (excluded F.character R) I*(I.absNorm:ℂ)^(Complex.I*t)) := by
  simp only [positiveSlotRow,F.masked_plain R hR,F.masked_slot R hR]

end OAI.SevenEighths.CenteredMomentNaturalRowSource

namespace OAI.SevenEighths.CenteredMomentCommonMaskEnergy
open scoped Classical SchwartzMap ContDiff
open HeckeFamily CenteredMomentCommonMaskExpansion CenteredMomentNaturalRowSource
open CenteredMomentHeckeTwist CenteredMomentHeckeCancellation CenteredMomentLattice
open CenteredMomentRetainedEnergy CenteredMomentRetainedProfile

theorem finite_shared_energy {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a f : ι→κ→ℂ) (ρ : κ→ℝ) (hρ : ∀j,0≤ρ j)
    (ha : ∀i j,‖a i j‖≤ρ j) (E : ℝ) (hE : 0≤E)
    (hf : ∀j,(∑i,‖f i j‖^2)≤E) :
    (∑i,‖∑j,a i j*f i j‖^2)≤(∑j,ρ j)^2*E := by
  have hb (j : κ) : (∑i,‖a i j*f i j‖^2)≤(ρ j*Real.sqrt E)^2 := le_trans
      (le_of_le_of_eq
        (Finset.sum_le_sum fun i _=>by
        rw [norm_mul,mul_pow]
        bound)
        (Finset.mul_sum _ _ _).symm)
      <| le_of_le_of_eq (mul_le_mul_of_nonneg_left (hf j) <| sq_nonneg _) <| by rw [mul_pow,Real.sq_sqrt hE]
  have hh := CompletedGauss.finite_tsum_energy_bound
    (fun j i=>a i j*f i j) (ρ ·*Real.sqrt E)
    (fun j=>mul_nonneg (hρ j) <| Real.sqrt_nonneg _) (summable_of_hasFiniteSupport <| Set.toFinite _) hb
  simpa only [tsum_fintype,←Finset.sum_mul,mul_pow,Real.sq_sqrt hE] using hh.2

lemma triple_sum {τ υ ξ A : Type*} [AddCommMonoid A]
    (S : Finset τ) (T : Finset υ) (U : Finset ξ)
    [Fintype ({x // x∈S}×{x // x∈T}×{x // x∈U})]
    (g : τ→υ→ξ→A) :
    (∑j : {x // x∈S}×{x // x∈T}×{x // x∈U},g j.1.val j.2.1.val j.2.2.val)=
      ∑x∈S,∑y∈T,∑z∈U,g x y z := by
  have hh : (∑j : {x // x∈S}×{x // x∈T}×{x // x∈U},g j.1.val j.2.1.val j.2.2.val)=
      ∑j∈S×ˢ(T×ˢU),g j.1 j.2.1 j.2.2 := by
    apply Finset.sum_bij fun j _=>(j.1.val,j.2.1.val,j.2.2.val)
    · grind
    · grind
    · intro j hj
      obtain ⟨h1,h23⟩:=Finset.mem_product.mp hj
      obtain ⟨h2,h3⟩:=Finset.mem_product.mp h23
      exact ⟨(⟨j.1,h1⟩,⟨j.2.1,h2⟩,⟨j.2.2,h3⟩),Finset.mem_univ _,rfl⟩
    · intro j _
      rfl
  simpa only [Finset.sum_product] using hh

theorem actual_shared_energy {α : Type*} [DecidableEq α]
    (F : Finset α) (b M : α→ℝ) (hM : ∀j∈F,0≤M j) (ε : ℝ) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀{ι : Type*} [Fintype ι],
      ∀(R : HeckeIdeals)(hR : ∀I∈R,Prime I)(χ : ι→Character)
        (W₁ W₂ : ι→𝒮ℂ)(X₁ X₂ : ι→ℝ)
        (pool : ι→α→HeckeIdeals)(β : ι→α→HeckeIdeal→ℂ)(P : ι→α→ℝ),
      (∀i,0<X₁ i) → (∀i,0<X₂ i) →
      (∀i j,j∈F → ∀I∈pool i j,Prime I) → (∀i j,j∈F → 0<P i j) →
      (∀i j,j∈F → ∀I∈pool i j,‖β i j I‖≤M j) →
      (∀i j,j∈F → ∀I∈pool i j,β i j I≠0 → 𝒩 I≤b j*P i j) →
      ∀E : ℝ,0≤E →
      (∀D₁∈R.powerset,∀D₂∈R.powerset,∀J∈F.powerset,
        (∑i,‖HeckeDyadic.polynomial (χ i) false (W₁ i)
          (X₁ i/𝒩 (∏I∈D₁,I)) 0 0 *
          HeckeDyadic.polynomial (χ i) false (W₂ i)
          (X₂ i/𝒩 (∏I∈D₂,I)) 0 0 *
          ∏j∈F\J,naturalSlot (χ i) (pool i j) (β i j) (P i j)‖^2)≤E) →
      (∑i,‖HeckeDyadic.polynomial (χ i |>.excludePrimes R hR) false (W₁ i) (X₁ i) 0 0 *
        HeckeDyadic.polynomial (χ i |>.excludePrimes R hR) false (W₂ i) (X₂ i) 0 0 *
        ∏j∈F,naturalSlot (χ i |>.excludePrimes R hR) (pool i j) (β i j) (P i j)‖^2)≤
        C*𝒩 (∏I∈R,I)^ε*E := by
  obtain ⟨C,hC,hmass⟩:=uniform_mass_subpower F b M hM (ε/2) <| by positivity
  refine ⟨C^2,sq_pos_of_pos hC,?_⟩
  intro ι _ R hR χ W₁ W₂ X₁ X₂ pool β P hX₁ hX₂ hp hP hβ hs E hE he
  let κ := {D : HeckeIdeals // D∈R.powerset} ×
    {D : HeckeIdeals // D∈R.powerset} × {J : Finset α // J∈F.powerset}
  let a (i : ι) (j : κ) := signedCoefficient (χ i) R j.1.val j.2.1.val j.2.2.val (pool i) (β i) <| P i
  let f (i : ι) (j : κ) := HeckeDyadic.polynomial (χ i) false (W₁ i)
    (X₁ i/𝒩 (∏I∈j.1.val,I)) 0 0 *
    HeckeDyadic.polynomial (χ i) false (W₂ i)
    (X₂ i/𝒩 (∏I∈j.2.1.val,I)) 0 0 *
    ∏k∈F\j.2.2.val,naturalSlot (χ i) (pool i k) (β i k) (P i k)
  let ρ (j : κ) := uniformMajorant R j.1.val j.2.1.val j.2.2.val b M
  have hρ (j : κ) : 0≤ρ j := uniformMajorant_nonneg _ _ _ _ _ _
    fun k hk=>hM k <| Finset.mem_powerset.mp j.2.2.property hk
  have ha (i : ι) (j : κ) : ‖a i j‖≤ρ j := signedCoefficient_uniform (χ i) R hR _ _
      (Finset.mem_powerset.mp j.1.property) (Finset.mem_powerset.mp j.2.1.property)
      _ (pool i) (β i) (P i) b M
      (fun k hk=>hp i k <| Finset.mem_powerset.mp j.2.2.property hk)
      (fun k hk=>hP i k <| Finset.mem_powerset.mp j.2.2.property hk)
      (fun k hk=>hM k <| Finset.mem_powerset.mp j.2.2.property hk)
      (fun k hk=>hβ i k <| Finset.mem_powerset.mp j.2.2.property hk)
      fun k hk=>hs i k <| Finset.mem_powerset.mp j.2.2.property hk
  have hh:=finite_shared_energy a f ρ hρ ha E hE
    fun j=>he j.1.val j.1.property j.2.1.val j.2.1.property j.2.2.val j.2.2.property
  have hid (i : ι) : (∑j,a i j*f i j)=
      HeckeDyadic.polynomial (χ i |>.excludePrimes R hR) false (W₁ i) (X₁ i) 0 0 *
      HeckeDyadic.polynomial (χ i |>.excludePrimes R hR) false (W₂ i) (X₂ i) 0 0 *
      ∏j∈F,naturalSlot (χ i |>.excludePrimes R hR) (pool i j) (β i j) (P i j) := triple_sum R.powerset R.powerset F.powerset
      (fun D₁ D₂ J=>signedCoefficient (χ i) R D₁ D₂ J (pool i) (β i) (P i)*
        (HeckeDyadic.polynomial (χ i) false (W₁ i) (X₁ i/𝒩 (∏I∈D₁,I)) 0 0 *
         HeckeDyadic.polynomial (χ i) false (W₂ i) (X₂ i/𝒩 (∏I∈D₂,I)) 0 0 *
         ∏k∈F\J,naturalSlot (χ i) (pool i k) (β i k) (P i k))) |>.trans
      (simultaneous_deletion (χ i) R hR (W₁ i) (W₂ i) (X₁ i) (X₂ i) (hX₁ i) (hX₂ i)
        F (pool i) (hp i) (β i) <| P i).symm
  have hm := triple_sum R.powerset R.powerset F.powerset
      (fun D₁ D₂ J=>uniformMajorant R D₁ D₂ J b M) |>.trans_le <| hmass R hR
  have hr : (𝒩 (∏I∈R,I)^(ε/2))^2=𝒩 (∏I∈R,I)^ε := by
    rw [←Real.rpow_natCast,←Real.rpow_mul <| Nat.cast_nonneg _]
    congr 1
    norm_num
  simp_rw [hid] at hh
  exact hh.trans <| mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Finset.sum_nonneg fun j _=>hρ j) hm 2) hE |>.trans_eq
      <| by rw [mul_pow,hr]

lemma sqrt_inverse_cpow (X : ℝ) (hX : 0<X) :
    (Real.sqrt X:ℂ)⁻¹=(X:ℂ)^(-(1/2:ℂ)) := by
  rw [Complex.cpow_neg,Real.sqrt_eq_rpow]
  congr 1
  simpa using (Complex.ofReal_cpow hX.le (1/2:ℝ))

lemma plain_zero_height (χ : Character) (W : ℝ→ℂ) (X : ℝ) (hX : 0<X) :
    HeckeDyadic.polynomial χ false W X 0 0=(Real.sqrt X:ℂ)⁻¹*idealSum χ W X := by
  rw [sqrt_inverse_cpow X hX]
  unfold HeckeDyadic.polynomial idealSum
  congr 1
  have he:=tsum_subtype_eq_of_support_subset
    (s:={I : HeckeIdeal | I≠0}) (f:=fun I : HeckeIdeal=>idealCoeff χ I*W (𝒩 I/X))
    <| by intro I hI hi;subst I;exact hI <| by norm_num
  change (∑' I : HeckeDyadic.NonzeroIdeal,idealCoeff χ I.val*W ((I.val.absNorm:ℝ)/X))=_ at he
  simpa only [HeckeDyadic.summand,HeckeDyadic.coefficient,Bool.false_eq_true,ite_false,
    HeckeDyadic.norm,HeckeDyadic.shift,Complex.ofReal_zero,zero_mul,mul_zero,sub_zero,
    neg_zero,Complex.cpow_zero,mul_one,HeckeDyadic.NonzeroIdeal,UnrestrictedIdealReindex.NonzeroIdeal] using he

section
variable (β : HeckeIdeal→ℂ) (t : ℝ) (I : HeckeIdeal)

def heightCoefficient : ℂ :=
  β I*(I.absNorm:ℂ)^(Complex.I*t)

lemma heightCoefficient_norm (hI : I≠0) :
    ‖heightCoefficient β t I‖=‖β I‖ := by
  have hn : (0:ℝ)<I.absNorm := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hI
  rw [heightCoefficient,norm_mul]
  rw [show ‖(I.absNorm:ℂ)^(Complex.I*t)‖=1 by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos hn <| Complex.I*t,mul_one]

end

theorem original_positive_normalized {α : Type*} [Fintype α] [DecidableEq α]
    {η : Character} {z : HeckeO} (F : NaturalRow η z) (R : HeckeIdeal) (hR : R≠0)
    (W₁ W₂ : ℝ→ℂ) (a₁ b₁ a₂ b₂ : ℝ) (ha₁ : 0<a₁) (ha₂ : 0<a₂)
    (hs₁ : Function.support W₁⊆Set.Icc a₁ b₁) (hs₂ : Function.support W₂⊆Set.Icc a₂ b₂)
    (hW₁ : ContDiff ℝ ∞ W₁) (hW₂ : ContDiff ℝ ∞ W₂)
    (pool : α→HeckeIdeals) (β : α→HeckeIdeal→ℂ) (P : α→ℝ)
    (hP : ∀i,0<P i) (t X₁ X₂ : ℝ) (hX₁ : 0<X₁) (hX₂ : 0<X₂) :
    positiveSlotRow η (CenteredMomentSecondHeightFamily.fixedBadMask*ConcretePrimeRowBridge.idealGenerator R)
      1 z W₁ W₂ pool β P t X₁ X₂=
      (X₁:ℂ)^(Complex.I*t)*(X₂:ℂ)^(Complex.I*t)*
        (HeckeDyadic.polynomial (excluded F.character R) false
          (normPowerProfile W₁ a₁ b₁ ha₁ hs₁ hW₁ t) X₁ 0 0 *
         HeckeDyadic.polynomial (excluded F.character R) false
          (normPowerProfile W₂ a₂ b₂ ha₂ hs₂ hW₂ t) X₂ 0 0 *
         ∏i,naturalSlot (excluded F.character R) (pool i) (heightCoefficient (β i) t) (P i)) := by
  rw [F.masked_positive R hR,twistedIdealSum_scale _ W₁ a₁ b₁ ha₁ hs₁ hW₁ t X₁ hX₁,
    twistedIdealSum_scale _ W₂ a₂ b₂ ha₂ hs₂ hW₂ t X₂ hX₂,
    plain_zero_height _ _ X₁ hX₁,plain_zero_height _ _ X₂ hX₂]
  have hn : (Real.sqrt <| X₁*X₂*∏i,P i:ℂ)⁻¹=
      (Real.sqrt X₁:ℂ)⁻¹*(Real.sqrt X₂:ℂ)⁻¹*∏i,(Real.sqrt <| P i:ℂ)⁻¹ := by
    rw [Real.sqrt_mul (mul_pos hX₁ hX₂).le,Real.sqrt_mul hX₁.le,
      Real.sqrt_prod _ fun i _=>hP i |>.le,Complex.ofReal_mul,Complex.ofReal_mul,
      Complex.ofReal_prod,mul_inv_rev,mul_inv_rev,Finset.prod_inv_distrib]
    ring
  have hc (i : α) : (∑I∈pool i,β i I*idealCoeff (excluded F.character R) I*(I.absNorm:ℂ)^(Complex.I*t))=
      ∑I∈pool i,idealCoeff (excluded F.character R) I*heightCoefficient (β i) t I := by
    apply Finset.sum_congr rfl
    intro I hI
    unfold heightCoefficient
    ring
  simp_rw [hc]
  simp only [naturalSlot,Finset.prod_mul_distrib]
  rw [hn]
  ring

lemma positive_height_phase_norm (X t : ℝ) (hX : 0<X) : ‖(X:ℂ)^(Complex.I*t)‖=1 := by
  simpa using Complex.norm_cpow_eq_rpow_re_of_pos hX <| Complex.I*t

variable {α : Type*} [Fintype α]

theorem original_positive_deletion [DecidableEq α]
    (η : Character) (z : HeckeO) (hz : z≠0) (R : HeckeIdeal) (hR : R≠0)
    (W₁ W₂ : ℝ→ℂ) (a₁ b₁ a₂ b₂ : ℝ) (ha₁ : 0<a₁) (ha₂ : 0<a₂)
    (hs₁ : Function.support W₁⊆Set.Icc a₁ b₁) (hs₂ : Function.support W₂⊆Set.Icc a₂ b₂)
    (hW₁ : ContDiff ℝ ∞ W₁) (hW₂ : ContDiff ℝ ∞ W₂)
    (pool : α→HeckeIdeals) (hp : ∀i,∀I∈pool i,Prime I)
    (β : α→HeckeIdeal→ℂ) (P : α→ℝ) (hP : ∀i,0<P i)
    (t X₁ X₂ : ℝ) (hX₁ : 0<X₁) (hX₂ : 0<X₂) :
    let χ:=naturalRow η z hz |>.character
    let S:=CompletedGauss.primeSupport R
    positiveSlotRow η (CenteredMomentSecondHeightFamily.fixedBadMask*ConcretePrimeRowBridge.idealGenerator R)
      1 z W₁ W₂ pool β P t X₁ X₂=
      (X₁:ℂ)^(Complex.I*t)*(X₂:ℂ)^(Complex.I*t)*
        ∑D₁∈S.powerset,∑D₂∈S.powerset,∑J∈(Finset.univ : Finset α).powerset,
          signedCoefficient χ S D₁ D₂ J pool (fun i=>heightCoefficient (β i) t) P *
          (HeckeDyadic.polynomial χ false (normPowerProfile W₁ a₁ b₁ ha₁ hs₁ hW₁ t)
            (X₁/𝒩 (∏I∈D₁,I)) 0 0 *
           HeckeDyadic.polynomial χ false (normPowerProfile W₂ a₂ b₂ ha₂ hs₂ hW₂ t)
            (X₂/𝒩 (∏I∈D₂,I)) 0 0 *
           ∏i∈Finset.univ\J,naturalSlot χ (pool i) (heightCoefficient (β i) t) (P i)) := by
  dsimp only
  rw [original_positive_normalized (naturalRow η z hz) R hR W₁ W₂ a₁ b₁ a₂ b₂
    ha₁ ha₂ hs₁ hs₂ hW₁ hW₂ pool β P hP t X₁ X₂ hX₁ hX₂]
  congr 1
  exact simultaneous_deletion (naturalRow η z hz).character (CompletedGauss.primeSupport R)
    (support_prime R) (normPowerProfile W₁ a₁ b₁ ha₁ hs₁ hW₁ t)
    (normPowerProfile W₂ a₂ b₂ ha₂ hs₂ hW₂ t) X₁ X₂ hX₁ hX₂ Finset.univ pool
    (fun i _=>hp i) (fun i=>heightCoefficient (β i) t) P

theorem original_retained_normalized [DecidableEq α]
    {η : Character} {z : HeckeO} (F : NaturalRow η z) (R : HeckeIdeal) (hR : R≠0)
    (W₁ W₂ : ℝ→ℂ) (a₁ b₁ a₂ b₂ : ℝ) (ha₁ : 0<a₁) (ha₂ : 0<a₂)
    (hs₁ : Function.support W₁⊆Set.Icc a₁ b₁) (hs₂ : Function.support W₂⊆Set.Icc a₂ b₂)
    (hW₁ : ContDiff ℝ ∞ W₁) (hW₂ : ContDiff ℝ ∞ W₂)
    (pool : α→HeckeIdeals) (β : α→HeckeIdeal→ℂ) (P : α→ℝ) (hP : ∀i,0<P i)
    (t X₁ X₂ : ℝ) (hX₁ : 0<X₁) (hX₂ : 0<X₂) (hr₁ : 1≤X₁*b₁) (hr₂ : 1≤X₂*b₂) :
    retainedPositiveRow η (CenteredMomentSecondHeightFamily.fixedBadMask*ConcretePrimeRowBridge.idealGenerator R)
      1 z W₁ W₂ pool β P t X₁ X₂=
      ((clippedScale X₁):ℂ)^(Complex.I*t)*((clippedScale X₂):ℂ)^(Complex.I*t)*
        (HeckeDyadic.polynomial (excluded F.character R) false
          (retainedProfile W₁ a₁ b₁ ha₁ hs₁ hW₁ X₁ hX₁ hr₁ t) (clippedScale X₁) 0 0 *
         HeckeDyadic.polynomial (excluded F.character R) false
          (retainedProfile W₂ a₂ b₂ ha₂ hs₂ hW₂ X₂ hX₂ hr₂ t) (clippedScale X₂) 0 0 *
         ∏i,naturalSlot (excluded F.character R) (pool i) (heightCoefficient (β i) t) (P i)) := original_positive_normalized F R hR (dilated W₁ <| clipDilation X₁)
    (dilated W₂ <| clipDilation X₂) (a₁/max 1 b₁) b₁ (a₂/max 1 b₂) b₂
    (div_pos ha₁ <| lt_of_lt_of_le zero_lt_one <| le_max_left _ _)
    (div_pos ha₂ <| lt_of_lt_of_le zero_lt_one <| le_max_left _ _)
    (dilated_support W₁ a₁ b₁ (max 1 b₁) (clipDilation X₁) ha₁ (le_max_left _ _)
      (clipDilation_ge_one X₁ hX₁) (clipDilation_le b₁ X₁ hX₁ hr₁) hs₁)
    (dilated_support W₂ a₂ b₂ (max 1 b₂) (clipDilation X₂) ha₂ (le_max_left _ _)
      (clipDilation_ge_one X₂ hX₂) (clipDilation_le b₂ X₂ hX₂ hr₂) hs₂)
    (dilated_contDiff W₁ hW₁ _) (dilated_contDiff W₂ hW₂ _) pool β P hP t
    _ _ (by unfold clippedScale;positivity) <| by unfold clippedScale;positivity

theorem original_retained_zero
    (η : Character) (m A z : HeckeO) (W₁ W₂ : ℝ→ℂ) (b₁ b₂ : ℝ)
    (hs₁ : Function.support W₁⊆Set.Iic b₁) (hs₂ : Function.support W₂⊆Set.Iic b₂)
    (pool : α→HeckeIdeals) (β : α→HeckeIdeal→ℂ) (P : α→ℝ)
    (t X₁ X₂ : ℝ) (hX₁ : 0<X₁) (hX₂ : 0<X₂)
    (hz : X₁*b₁<1 ∨ X₂*b₂<1) :
    retainedPositiveRow η m A z W₁ W₂ pool β P t X₁ X₂=0 := by
  unfold retainedPositiveRow positiveSlotRow
  rw [←clipped_rowTwistedSum η m A z W₁ t X₁ hX₁,
    ←clipped_rowTwistedSum η m A z W₂ t X₂ hX₂]
  rcases hz with h|h
  · rw [strict_subunit_rowTwistedSum_zero η m A z W₁ b₁ t X₁ hX₁ hs₁ h]
    simp
  · rw [strict_subunit_rowTwistedSum_zero η m A z W₂ b₂ t X₂ hX₂ hs₂ h]
    simp

end OAI.SevenEighths.CenteredMomentCommonMaskEnergy
