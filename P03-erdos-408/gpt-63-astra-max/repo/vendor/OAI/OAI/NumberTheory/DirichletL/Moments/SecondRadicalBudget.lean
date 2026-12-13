module

public import OAI.NumberTheory.DirichletL.Moments.NonprincipalGate

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondRadicalBudget
open scoped Classical Topology
open HeckeFamily CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss
open CenteredMomentSecondRadicalFamily CenteredMomentSecondMovingSupport
open CenteredMomentSecondCanonical CenteredMomentSecondCanonicalNonunit
open CenteredMomentSecondCanonicalLedger CenteredMomentSecondHeightFamily
open CenteredMomentCanonicalFirst CenteredMomentChildRows CenteredMomentPartitionNorm
open CenteredMomentHeckeColumnWindow RayFourExpansion CenteredMomentSupport

def fixedFactor : ℕ := ⟮(12:Eis)⟯.absNorm*
  ⟮fixedBadMask⟯.absNorm*⟮(72:Eis)⟯.absNorm

theorem fixedFactor_pos : 0<fixedFactor := by
  unfold fixedFactor
  apply Nat.mul_pos
  · apply Nat.mul_pos
    · simp
    · exact Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
        <| Ideal.span_singleton_eq_bot.not.mpr fixedBadMask_ne_zero
  simp

theorem child_modulus_bound (η : Character) (χ : RayCharacter) :
    (childCharacter η χ).modulus.absNorm≤η.modulus.absNorm*⟮(12:Eis)⟯.absNorm := by
  have hn : η.modulus*⟮(12:Eis)⟯≠0 := mul_ne_zero η.modulus_ne_bot
    <| Ideal.span_singleton_eq_bot.not.mpr <| by norm_num
  simpa only [map_mul] using Nat.le_of_dvd
    (Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hn) <| map_dvd Ideal.absNorm <| by
      apply Ideal.dvd_iff_le.mpr
      exact le_inf Ideal.mul_le_left Ideal.mul_le_right

section
variable (C D : EisIdeal) (hC : Supported C) (hD : Supported D)
  (hCD : CompletedGauss.primeSupport C=CompletedGauss.primeSupport D)
  (U : Finset <| CommonIndex C D) (w : Eis)
  (hne : idealCorrelation C D hC hD
    (commonFrequencyGenerator C D*w)≠0)
include hCD hne

theorem active_radical_dvd :
    (∏P∈fixedActiveSet C D U,P.val)∣
      (∏P∈U,P.val)*⟮nonunitFrequencyGenerator C D U⟯ := by
  have hd := Finset.prod_dvd_prod_of_subset (fixedActiveSet C D U)
    (U∪nonunitPartitionSet C D U) (fun P =>P.val)
    <| fixedActiveSet_subset C D hC hD hCD U w hne
  rw [Finset.prod_union <| by
    apply Finset.disjoint_left.mpr
    intro P hP hV
    exact Finset.mem_sdiff.mp hV |>.2 hP] at hd
  rw [nonunitFrequencyGenerator_span]
  simpa only [unitIdeal,commonPrime_span C D hC] using hd

theorem active_radical_norm_bound :
    (∏P∈fixedActiveSet C D U,P.val).absNorm≤
      (∏P∈U,P.val).absNorm*⟮nonunitFrequencyGenerator C D U⟯.absNorm := by
  have hp (S : Finset <| CommonIndex C D) : (∏P∈S,P.val)≠0 :=
    Finset.prod_ne_zero_iff.mpr fun P _=>commonPrime_supported_ideal C D hC P |>.1
  simpa only [map_mul] using Nat.le_of_dvd
    (Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr <| mul_ne_zero (hp U) <| by
      rw [nonunitFrequencyGenerator_span]
      simpa only [unitIdeal,commonPrime_span C D hC] using hp <| nonunitPartitionSet C D U)
    <| map_dvd Ideal.absNorm <| active_radical_dvd C D hC hD hCD U w hne

end

theorem exists_second_budgeted_family (η : Character) (χ : RayCharacter)
    (C D : EisIdeal) (hC : Supported C) (U : Finset <| CommonIndex C D) :
    ∃τ : Character,
      (∀n:Eis,elementCoeff τ n=rowTwist (HeckeRowClosure.elementHom <| childCharacter η χ)
        fixedBadMask 1 (CenteredMomentSecondSixthReduction.reducedNumerator C D U) n) ∧
      (∀I:EisIdeal,Supported I → ∀t:ℝ,heightCoeff τ t I=heightCoeff η t I*
        idealRowHom (CenteredMomentSecondSixthReduction.reducedNumerator C D U) I*
        rayCharacter χ (primaryGenerator I)) ∧
      ∀(hD : Supported D),CompletedGauss.primeSupport C=CompletedGauss.primeSupport D →
      ∀w:Eis,idealCorrelation C D hC hD
        (commonFrequencyGenerator C D*w)≠0 →
      τ.modulus.absNorm≤η.modulus.absNorm*fixedFactor*
        (∏P∈U,P.val).absNorm*⟮nonunitFrequencyGenerator C D U⟯.absNorm := by
  obtain ⟨τ,hN,he,ht⟩ := exists_second_radical_family η χ C D hC U
  refine ⟨τ,he,ht,?_⟩
  intro hD hCD w hne
  have h1 := child_modulus_bound η χ
  have h2 := active_radical_norm_bound C D hC hD hCD U w hne
  apply hN.trans
  exact le_of_le_of_eq (Nat.mul_le_mul (Nat.mul_le_mul_right _ <| Nat.mul_le_mul_right _ h1) h2) <| by unfold fixedFactor;ring

theorem conductor_log_bound (η τ : Character) (A B : EisIdeal) (hA : A≠0) (hB : B≠0)
    (hN : τ.modulus.absNorm≤η.modulus.absNorm*fixedFactor*A.absNorm*B.absNorm)
    (Z : ℝ) (hZ : 1<Z) :
    Real.logb Z (τ.modulus.absNorm:ℝ)≤Real.logb Z (η.modulus.absNorm:ℝ)+
      Real.logb Z (fixedFactor:ℝ)+Real.logb Z 𝒩 A+Real.logb Z 𝒩 B := by
  have hτ : (0:ℝ)<τ.modulus.absNorm := by
    exact_mod_cast (Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr τ.modulus_ne_bot)
  have hη : (η.modulus.absNorm:ℝ)≠0 := Nat.cast_ne_zero.mpr
    <| Ideal.absNorm_eq_zero_iff.not.mpr η.modulus_ne_bot
  have hK : (fixedFactor:ℝ)≠0 := Nat.cast_ne_zero.mpr <| Nat.ne_zero_of_lt fixedFactor_pos
  have ha : 𝒩 A≠0 := Nat.cast_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hA
  have hh := Real.logb_le_logb_of_le hZ hτ <| show (τ.modulus.absNorm:ℝ)≤
      (η.modulus.absNorm:ℝ)*fixedFactor*A.absNorm*B.absNorm by exact_mod_cast hN
  rwa [Real.logb_mul (mul_ne_zero (mul_ne_zero hη hK) ha) <| Nat.cast_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hB,
    Real.logb_mul (mul_ne_zero hη hK) ha,Real.logb_mul hη hK] at hh

end OAI.SevenEighths.CenteredMomentSecondRadicalBudget
