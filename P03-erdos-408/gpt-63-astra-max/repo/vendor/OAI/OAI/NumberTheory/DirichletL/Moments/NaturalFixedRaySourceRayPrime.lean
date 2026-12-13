module

public import OAI.NumberTheory.DirichletL.Moments.NaturalFixedRaySourceAllocatedErrorMass
public import OAI.NumberTheory.DirichletL.Moments.DetectorDictionarySource
public import OAI.NumberTheory.DirichletL.Detector.FinalAssemblyData
public import OAI.NumberTheory.DirichletL.Moments.PrimeHeight

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentNaturalFixedRaySource

section
open scoped Classical ComplexConjugate
open HeckeFamily CenteredMomentNaturalRowSource CenteredMomentSecondHeightFamily
open CenteredMomentRetainedEnergy CenteredMomentHeckeSlots CenteredMomentHeckeHeight
open ProbeHighRowFamily ConcretePrimeRowBridge

lemma rowMaskElement_eq_fixed : rowMaskElement=fixedBadMask := by
  exact mul_comm _ _

lemma excluded_one_ideal (χ : Character) (I : HeckeIdeal) :
    idealCoeff (excluded χ 1) I=idealCoeff χ I := by
  simp only [excluded_ideal χ 1 one_ne_zero,isCoprime_one_right,ite_true]

lemma natural_unit_mask_coefficient {η : Character} {z : HeckeO} (F : NaturalRow η z) (I : HeckeIdeal) :
    idealCoeff η I*CanonicalRowCompletion.idealRowHom ((fixedBadMask*idealGenerator 1)^6*z) I=
      idealCoeff η I*CanonicalRowCompletion.idealRowHom (fixedBadMask^6*z) I := by
  rw [←F.masked_ideal 1 one_ne_zero,excluded_one_ideal,F.ideal]

lemma natural_unit_mask_positive {ι : Type*} [Fintype ι] [DecidableEq ι]
    {η : Character} {z : HeckeO} (F : NaturalRow η z) (W₁ W₂ : ℝ→ℂ)
    (S : ι→HeckeIdeals) (β : ι→HeckeIdeal→ℂ) (P : ι→ℝ) (t X₁ X₂ : ℝ) :
    positiveSlotRow η (fixedBadMask*idealGenerator 1) 1 z W₁ W₂ S β P t X₁ X₂=
      positiveSlotRow η fixedBadMask 1 z W₁ W₂ S β P t X₁ X₂ := by
  simp only [positiveSlotRow,rowTwistedSum,rowSlot,one_mul,natural_unit_mask_coefficient F]

end

section
open scoped Classical
open HeckeFamily HeckeInverseAmplification CenteredExceptionalProfile
open CenteredMomentSecondHeightFamily ConcretePrimeRowBridge
variable {Δ : ℝ} {D : Parameters.HighData Δ}

variable (F : ProbeFinalAssembly.SourceData D)

def sourceFixedIdeal : HeckeIdeal :=
  F.modulus⊓⟮(72:HeckeO)⟯

lemma sourceFixedIdeal_ne_zero : sourceFixedIdeal F≠0 :=
  Ideal.inf_ne_bot_of_ne_bot (NeZero.ne F.modulus)
    <| Ideal.span_singleton_eq_bot.not.mpr (by norm_num : (72:HeckeO)≠0)

lemma sourceFixedIdeal_ne_top : sourceFixedIdeal F≠⊤ := by
  have hmem : ⟮goodLambda⟯∈F.S := by
    apply F.exclusions.bad
    change ⟮goodLambda⟯∈({⟮goodLambda⟯,⟮(2:HeckeO)⟯} : HeckeIdeals)
    simp
  have hle : F.modulus≤⟮goodLambda⟯ := by
    apply Ideal.dvd_iff_le.mp
    exact Finset.dvd_prod_of_mem (fun P =>P) hmem
  have hprime := F.maximal _ hmem |>.isPrime
  intro h
  exact hprime.ne_top <| top_le_iff.mp <| h ▸ (inf_le_left.trans hle : sourceFixedIdeal F≤⟮goodLambda⟯)

lemma sourceFixedIdeal_le_modulus : sourceFixedIdeal F≤F.modulus := inf_le_left
lemma sourceFixedIdeal_le_72 : sourceFixedIdeal F≤⟮(72:HeckeO)⟯ := inf_le_right

def sourceExceptional (η : Character) (u : FreeRow) : Prop :=
  FixedInducingRow η (internalQ (sourceFixedIdeal F) η)
    (fixedBadMask*idealGenerator 1) 1 u.val

end

section
open scoped Classical Topology
open Filter HeckeFamily HeckeInverseAmplification ProbeHighRowFamily UniqueFactorizationMonoid
open CenteredMomentDetectorDictionary CenteredExceptionalProfile CenteredExceptionalCount
open ConcretePrimeRowBridge CenteredMomentSecondHeightFamily

theorem fixed_inducing_free_support (η : Character) (Q : HeckeIdeal)
    (hQ0 : Q≠0) (hQ : Q≠⊤) (hQ72 : Q≤⟮(72:HeckeO)⟯) (hQη : Q≤η.modulus)
    (m : HeckeO) (hm : m≠0) (hml : goodLambda∣m) (hm2 : (2:HeckeO)∣m)
    (u : FreeRow) (hu : FixedInducingRow η Q m 1 u.val) :
    u.val∈HeckeExceptionalRows.rows (normalizedFactors Q).toFinset := by
  obtain ⟨χ,ψ,hprim,hind,hψ,hχ⟩:=hu
  refine ⟨u.property.1,?_⟩
  intro P hP
  refine ⟨?_,u.property.2 P⟩
  by_contra hout
  have hp :=prime_of_normalized_factor P hP
  let :=Ideal.isPrime_of_prime hp |>.isMaximal hp.ne_zero
  obtain ⟨hl,h2,hQP⟩:=outside_fixed_support Q hQ0 hQ72 P hp hout
  have hz:=actual_row_numerator_valuation_zero η χ ψ hind Q hQ hQ72 hψ
    m 1 u.val hm one_ne_zero u.property.1 hml hm2
    (by simpa using hχ) P hl h2 hQP <| hQP.of_isCoprime_of_dvd_left <| Ideal.dvd_iff_le.mpr hQη
  simp only [one_pow,one_mul,valuation] at hz
  have hpos:=Multiset.count_pos.mpr hP
  have hlt:=u.property.2 P
  omega

variable {Δ : ℝ} {D : Parameters.HighData Δ}

variable (F : ProbeFinalAssembly.SourceData D) (η : Character)

def sourceExceptionalBound : ℕ :=
  HeckeExceptionalRows.bound (normalizedFactors <| internalQ (sourceFixedIdeal F) η).toFinset

lemma source_exceptional_norm (u : FreeRow) (hu : sourceExceptional F η u) :
    ⟮u.val⟯.absNorm≤sourceExceptionalBound F η := by
  apply HeckeExceptionalRows.row_norm_bound _
    fun P hP=>prime_of_normalized_factor P <| Multiset.mem_toFinset.mp hP
  apply fixed_inducing_free_support η (internalQ (sourceFixedIdeal F) η)
    (internalQ_ne_zero _ (sourceFixedIdeal_ne_zero F) η)
    (internalQ_ne_top _ (sourceFixedIdeal_ne_top F) η)
    (inf_le_left.trans <| sourceFixedIdeal_le_72 F) inf_le_right
    (fixedBadMask*idealGenerator 1)
    (mul_ne_zero fixedBadMask_ne_zero <| idealGenerator_ne_zero _ one_ne_zero)
    (dvd_mul_right _ _ |>.trans <| dvd_mul_right _ _)
    (dvd_mul_left _ _ |>.trans <| dvd_mul_right _ _) u hu

theorem eventually_source_no_exceptional :
    ∀ᶠZ : ℝ in atTop,∀label : Sum Bool <| RayQuotient.Characters F.modulus ⊤,∀u : FreeRow,
      Z ^ᵣ (1/100)≤rowNorm u →
      ¬sourceExceptional F (sourceMomentBase F.modulus ⊤ le_top F.S F.exclusions.prime η label) u := by
  have hh : ∀ᶠZ : ℝ in atTop,∀label : Sum Bool <| RayQuotient.Characters F.modulus ⊤,
      (sourceExceptionalBound F <| sourceMomentBase F.modulus ⊤ le_top F.S F.exclusions.prime η label:ℝ)<Z ^ᵣ (1/100) := by
    apply Filter.eventually_all.mpr
    intro label
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100)).eventually <| eventually_gt_atTop _
  filter_upwards [hh] with Z hz
  intro label u hu hex
  exact (not_lt_of_ge <| hu.trans <| by
    change 𝒩 ⟮u.val⟯≤_
    exact_mod_cast source_exceptional_norm F _ u hex) <| hz label

end

section
open scoped Classical ContDiff Topology
open Filter HeckeFamily HeckePrimeRay HeckeZeroSupremum CenteredMomentDetectorDictionary
open CenteredMomentNaturalRowSource CenteredExceptionalProfile CenteredMomentSecondHeightFamily
open CenteredMomentFixedRayInducingTransport CenteredMomentWholeSlotDeletion
open CenteredMomentPrimeSlot
variable (M : HeckeIdeal) [NeZero M]

local instance : Finite <| HeckeO⧸M := Ring.HasFiniteQuotients.finiteQuotient <| NeZero.ne M

variable (H : Subgroup (HeckeO⧸M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

lemma natural_relative_twists {η : Character} {z : HeckeO} (F : NaturalRow η z) (hz : z≠0)
    (η₀ : Character) (Q : HeckeIdeal) (hQM : Q≤M)
    (hex : ¬FixedInducingRow η (internalQ Q η₀) fixedBadMask 1 z) :
    ∀θ : RayQuotient.Characters M H,
      (twistedFamily M H hH (F.character.product η₀.inverse) θ).residue≠1 := by
  apply CenteredMomentRayNonprincipal.all_ray_twists_nonprincipal M H hH
    (η.product η₀.inverse) (F.character.product η₀.inverse) (internalQ Q η₀)
    fixedBadMask 1 z ?_ (inf_le_left.trans hQM) <| not_fixedInducingRow_product_iff η η₀.inverse _ fixedBadMask 1 z inf_le_right
        fixedBadMask_ne_zero one_ne_zero hz (dvd_mul_right _ _) (dvd_mul_left _ _) |>.mpr hex
  exact product_row_presentation η F.character η₀.inverse fixedBadMask 1 z
    <| by simpa using F.element

include hH

variable (W : ℝ→ℂ) (a b : ℝ) (ha : 0<a) (hWs : Function.support W⊆Set.Icc a b)
  (hW : ContDiff ℝ ∞ W) (Lmod Lslot loss lo hi κ : ℝ) (hLm : 0≤Lmod) (hLs : 0≤Lslot)
  (hloss : 0<loss) (hbeta : (51/100:ℝ)≤beta) (hκ : 2*beta-1≤κ)
include ha hWs hW hLm hLs hloss hbeta hκ

theorem natural_relative_slot_bound :
    ∃degree : ℕ,∃C : ℝ,0<C ∧ ∀η₀ : Character,∀ᶠZ : ℝ in atTop,
      ∀P : ℝ,1≤P → P≤Z^Lslot → ∀η : Character,∀z : HeckeO,z≠0 →
      ∀F : NaturalRow η z,(F.character.modulus.absNorm:ℝ)≤Z^Lmod →
      ∀Q : HeckeIdeal,Q≤M → ¬FixedInducingRow η (internalQ Q η₀) fixedBadMask 1 z →
      ∀σ t v : ℝ,lo≤σ → σ≤hi →
      ‖normalizedSlot η fixedBadMask 1 z (primePool M H b P)
        (fun I=>idealCoeff η₀.inverse I*HeckePrimeAnnular.annularWeight W P σ v I) t P‖^2≤
        C*(1+|t|+|v|)^degree*Z^loss*P^κ := by
  obtain ⟨degree,C,Z₀,hC,hZ₀,hbound⟩:=CenteredMomentPrimeHeight.ray_prime_all_height_squared
    M H hH W a b ha hWs hW (Lmod+1) Lslot loss lo hi κ (by linarith) hLs hloss hbeta hκ
  refine ⟨degree,C,hC,?_⟩
  intro η₀
  filter_upwards [eventually_ge_atTop Z₀,eventually_ge_atTop (η₀.modulus.absNorm:ℝ),
    eventually_gt_atTop (0:ℝ)] with Z hZ0 hη₀ hZ
  intro P hP hPcap η z hz F hcond Q hQM hex σ t v hσ hσhi
  have hb:=hbound Z P hZ0 hP hPcap (F.character.product η₀.inverse) (by
    have hb : (F.character.product η₀.inverse |>.modulus.absNorm:ℝ)≤
        (F.character.modulus.absNorm:ℝ)*(η₀.modulus.absNorm:ℝ) := by
      exact_mod_cast HeckePrimeScale.product_modulus_bound F.character η₀.inverse
    apply hb.trans
    calc
      _≤Z^Lmod*Z := mul_le_mul hcond hη₀ (Nat.cast_nonneg _) <| Real.rpow_nonneg hZ.le _
      _=Z^(Lmod+1) := by rw [Real.rpow_add hZ,Real.rpow_one])
    (natural_relative_twists M H hH F hz η₀ Q hQM hex) σ (t+v) hσ hσhi
  rw [relative_normalizedSlot_eq_ray M H η F.character η₀.inverse fixedBadMask 1 z
    (by simpa using F.element) W b P σ t v <| zero_lt_one.trans_le hP,norm_mul,
    CenteredMomentTwist.norm_real_imaginary_power P t <| zero_lt_one.trans_le hP,one_mul]
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ <| Real.rpow_nonneg (zero_le_one.trans hP) _
  apply mul_le_mul_of_nonneg_right _ <| Real.rpow_nonneg hZ.le _
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact pow_le_pow_left₀ (by positivity) (by linarith [abs_add_le t v]) degree

theorem natural_character_slot_bound :
    ∃degree : ℕ,∃C : ℝ,0<C ∧ ∀ν : Character,∀ᶠZ : ℝ in atTop,
      ∀P : ℝ,1≤P → P≤Z^Lslot → ∀η : Character,∀z : HeckeO,z≠0 →
      ∀F : NaturalRow η z,(F.character.modulus.absNorm:ℝ)≤Z^Lmod →
      ∀Q : HeckeIdeal,Q≤M → Q≤ν.modulus → ¬FixedInducingRow η Q fixedBadMask 1 z →
      ∀σ t v : ℝ,lo≤σ → σ≤hi →
      ‖normalizedSlot η fixedBadMask 1 z (primePool M H b P)
        (fun I=>idealCoeff ν I*HeckePrimeAnnular.annularWeight W P σ v I) t P‖^2≤
        C*(1+|t|+|v|)^degree*Z^loss*P^κ := by
  obtain ⟨degree,C,hC,hbound⟩:=natural_relative_slot_bound M H hH W a b ha hWs hW
    Lmod Lslot loss lo hi κ hLm hLs hloss hbeta hκ
  refine ⟨degree,C,hC,?_⟩
  intro ν
  filter_upwards [hbound ν.inverse] with Z hz
  intro P hP hPcap η z hz0 F hcond Q hQM hQν hex σ t v hσ hσhi
  have hQeq : internalQ Q ν.inverse=Q := inf_eq_left.mpr hQν
  have he:=hz P hP hPcap η z hz0 F hcond Q hQM (by simpa only [hQeq] using hex) σ t v hσ hσhi
  simpa only [idealCoeff_inverse_conj,starRingEnd_self_apply] using he

end
open scoped Classical ContDiff Topology
open Filter HeckeFamily HeckeZeroSupremum CenteredMomentNaturalRowSource CenteredExceptionalProfile
open CenteredMomentSecondHeightFamily CenteredMomentWholeSlotDeletion CenteredMomentPrimeSlot
variable (M : HeckeIdeal) [NeZero M]

local instance : Finite <| HeckeO⧸M := Ring.HasFiniteQuotients.finiteQuotient <| NeZero.ne M

variable (H : Subgroup (HeckeO⧸M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

theorem natural_ray_slots_uniform (W : ℝ→ℂ) (a b : ℝ) (ha : 0<a)
    (hWs : Function.support W⊆Set.Icc a b) (hW : ContDiff ℝ ∞ W)
    (Lmod Lslot loss lo hi κ : ℝ) (hLm : 0≤Lmod) (hLs : 0≤Lslot) (hloss : 0<loss)
    (hbeta : (51/100:ℝ)≤beta) (hκ : 2*beta-1≤κ) :
    ∃degree : ℕ,∃C : ℝ,0<C ∧ ∀η₀ : Character,∀ᶠZ : ℝ in atTop,
      ∀θ : RayQuotient.Characters M H,
      ∀P : ℝ,1≤P → P≤Z^Lslot → ∀η : Character,∀z : HeckeO,z≠0 →
      ∀F : NaturalRow η z,(F.character.modulus.absNorm:ℝ)≤Z^Lmod →
      ∀Q : HeckeIdeal,Q≤M → ¬FixedInducingRow η (internalQ Q η₀) fixedBadMask 1 z →
      ∀σ t v : ℝ,lo≤σ → σ≤hi →
      ‖normalizedSlot η fixedBadMask 1 z (primePool M H b P)
        (fun I=>idealCoeff (relativeCharacter M H hH η₀ θ) I*
          HeckePrimeAnnular.annularWeight W P σ v I) t P‖^2≤
        C*(1+|t|+|v|)^degree*Z^loss*P^κ := by
  obtain ⟨degree,C,hC,hbound⟩:=natural_character_slot_bound M H hH W a b ha hWs hW
    Lmod Lslot loss lo hi κ hLm hLs hloss hbeta hκ
  refine ⟨degree,C,hC,?_⟩
  intro η₀
  have hall:=Filter.eventually_all.mpr fun θ =>
    hbound <| relativeCharacter M H hH η₀ θ
  filter_upwards [hall] with Z hz
  intro θ P hP hPcap η z hz0 F hcond Q hQM hex σ t v hσ hσhi
  exact hz θ P hP hPcap η z hz0 F hcond (internalQ Q η₀)
    (inf_le_left.trans hQM)
    (relativeCharacter_fixedQ M H hH η₀ θ (internalQ Q η₀) (inf_le_left.trans hQM) inf_le_right)
    hex σ t v hσ hσhi

end OAI.SevenEighths.CenteredMomentNaturalFixedRaySource
