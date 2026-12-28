module

public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalFamily
public import OAI.NumberTheory.DirichletL.Moments.SecondEnergySplit
public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalKernel

public section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentSecondExceptionalSourceFamily

open HeckeFamily CanonicalQuadraticSieve CenteredMomentSecondEnergySplit CenteredMomentSecondLiveBlock CenteredMomentSecondExceptionalFamily CenteredMomentSecondExceptionalKernel CenteredMomentSecondCanonical CenteredMomentCanonicalFirst CenteredMomentSecondCanonicalNonunit CenteredMomentSecondHeightFamily CenteredMomentChildRows RayFourExpansion CenteredExceptionalProfile

local notation "O"=>HeckeFamily.O

variable (η : Character) (χ₀ : RayCharacter) (Q : Ideal O)

section
variable (m : O) (C D : Ideal O) (U : Finset (CommonIndex C D)) (R : ℝ) (z : O) (hz : z∈partRows true η χ₀ Q m C D U R)
include m C D U R hz

lemma exceptional_part_nonzero:z≠0:=
  sourceRows_nonzero C D U R z (Finset.mem_filter.mp hz).1

lemma exceptional_part_inducing:
    FixedInducingRow (childCharacter η χ₀) Q m
      (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) z:=
  (Finset.mem_filter.mp hz).2

end

lemma actual_family_both_rows
    (hQ:Q≤Ideal.span { 72 })(m:O)(hm:m≠0)
    (hml:ConcretePrimeRowBridge.goodLambda∣m)(hm2:(2:O)∣m)
    (C D:Ideal O)(hC:Supported C)(hD:Supported D)(U)
    (τ)(hf:Family η C D hC hD U τ)(R):
    (∀χ,∀z∈partRows true η χ₀ Q m C D U R,
      FixedInducingRow (τ χ) Q fixedBadMask 1 z) ∧
    ∀χ,∀z∈partRows true η χ₀ Q m C D U R,
      FixedInducingRow (τ χ) Q fixedBadMask 1 (-z) :=by
  have hz0:=exceptional_part_nonzero η χ₀ Q m C D U R
  have hex:=exceptional_part_inducing η χ₀ Q m C D U R
  constructor
  · intro χ z hz
    exact (hf.inducing_iff χ Q m z hm (hz0 z hz) hml hm2).mp ((exceptional_rows_pair η χ₀ χ χ Q hQ m _ hml hm2 _ hex).1 z hz)
  · intro χ z hz
    have hh:=(exceptional_rows_pair η χ₀ χ χ⁻¹ Q hQ m _ hml hm2 _ hex).2 z hz
    simp only [inv_inv] at hh
    exact (hf.inducing_iff χ Q m (-z) hm (neg_ne_zero.mpr (hz0 z hz)) hml hm2).mp hh

lemma exceptional_part_live(m)
    (C D)(U)(R):
    liveRows C D U R (partRows true η χ₀ Q m C D U R)=
      partRows true η χ₀ Q m C D U R :=by
  apply Finset.filter_eq_self.mpr
  intro z hz
  exact liveRows_weight C D U R _ z (Finset.mem_filter.mp hz).1
