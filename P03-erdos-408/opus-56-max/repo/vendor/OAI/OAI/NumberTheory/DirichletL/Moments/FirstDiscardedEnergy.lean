module

public import OAI.NumberTheory.DirichletL.Moments.FirstDiscarded

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentFirstDiscardedEnergy

open ActualEisensteinCubic ConcreteTraceCRT CubicEisenstein EisensteinSchwartzPoisson ConcretePrimeRowBridge CenteredMomentFirstReduced CenteredMomentSectorLocalization CenteredMomentCommonSupport CenteredMomentCanonicalFirst CenteredMomentSupportedCorrelation CenteredMomentActive CenteredMomentCompleteCommon IdealMobiusDivisorSum

local notation "O" => ActualEisensteinCubic.O

section
variable (a b r : O) (ha : a≠0) (hb : b≠0)
include ha hb

theorem tripleRow_norm_le_one
    (χa) (χb)
    (G) (hG : ∀ x,‖G x‖≤1) (z) :
    ‖tripleRow a b r χa χb G z‖≤1 := by
  let := finite_quotient_span ha
  let := finite_quotient_span hb
  let : Fintype (Residue a) := Fintype.ofFinite _
  let : Fintype (Residue b) := Fintype.ofFinite _
  rw [tripleRow,norm_mul,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _)
      (QuadraticInitialBound.norm_finite_character_le_one χa _)).trans
      (QuadraticInitialBound.norm_finite_character_le_one χb _))).trans (hG _)

theorem tripleFourier_norm_le_full (hr : r≠0)
    (χa) (χb)
    (G) (hG : ∀ x,‖G x‖≤1) (h : O) :
    ‖tripleFourier a b r ha hb hr χa χb G h‖≤normValue (a*(b*r)) := by
  let := finite_quotient_span (mul_ne_zero ha (mul_ne_zero hb hr))
  let : Fintype (Residue (a*(b*r))) := Fintype.ofFinite _
  rw [tripleFourier,tsum_fintype]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ _x : Residue (a*(b*r)),1 := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [norm_mul,(quotientTrace _ _).norm_apply,mul_one,tripleResidue_mk]
      exact tripleRow_norm_le_one a b r ha hb χa χb G hG z
    _ = _ := by simp [normValue,Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card]

end

variable (I J : Ideal O)

section
variable (hI : CanonicalQuadraticSieve.Supported I)

theorem activeFunction_norm_le_one
    (x) : ‖activeFunction I J hI x‖≤1 := by
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
  calc
    _ = _ :=
      congrArg norm (principalSexticRow_mk (activePrime I J) (activeCoprime I J)
        (activeGood I J hI) (CenteredMomentCanonicalFirst.activeExponent I J)
        (activeConductor I J) (span_finitePrimeModulus _) z)
    _ ≤ 1 := QuadraticInitialBound.finiteSexticRow_norm_le_one _ _ _ z

def canonicalDiscardedTerm (hJ : CanonicalQuadraticSieve.Supported J)
    (E) (W : 𝓢(ℝ,ℂ)) (K Tsec Z ξ)  :=
  let e := primeSubsetGenerator (fun P : CommonIndex I J => P.val) E
  let a := residualGenerator I J
  let b := residualGenerator J I
  let r := activeConductor I J
  let k := K/normValue e
  UniqueFactorizationMonoid.moebius (∏ P∈E,P.val) *
    tripleRow a b r (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ (activeFunction I J hI) e*
    ((k/normValue (a*(b*r)):ℝ) *∑' h : O,
      discardedWeight (frequencyRadius Tsec Z ξ) (normValue h) *
        tripleFourier a b r (supported_element_ne_zero _ (residualGenerator_supported I J hI))
          (supported_element_ne_zero _ (residualGenerator_supported J I hJ)) (finitePrimeModulus_ne_zero _)
          (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ (activeFunction I J hI) h*
        paperRadialFourier W (k/normValue (a*(b*r)) *normValue h))

end

def inactiveSubsets  :=
  (principalSupport Finset.univ (leftExponent I J) (rightExponent I J)).powerset

theorem inactiveSubsets_card :
    (inactiveSubsets I J).card≤2^(primeSupport I).card := by
  rw [inactiveSubsets,Finset.card_powerset]
  apply Nat.pow_le_pow_right (by norm_num)
  calc
    _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
    _ = (commonSupport I J).card := by simp
    _ ≤ _ := Finset.card_le_card Finset.inter_subset_left
