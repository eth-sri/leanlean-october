module

public import OAI.NumberTheory.DirichletL.Moments.SecondSupportedChildren
public import OAI.NumberTheory.DirichletL.Moments.SecondChildRadialWidth
public import OAI.NumberTheory.DirichletL.Moments.FirstAmplificationChoice
public import OAI.NumberTheory.DirichletL.Moments.OriginalCommonHarmonic

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondNonexceptionalPhysical
open scoped Classical ContDiff
open CanonicalQuadraticSieve CenteredMomentSecondWindowBudget CenteredMomentCommonRadialData
open CenteredMomentCommonRadialPointwise CenteredMomentSecondOriginalChildren
open CenteredMomentExceptionalAmplitudePair
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

lemma paired_sqrt (A E₁ E₂ c d:ℝ) (hA:0≤A) (hE₁:0≤E₁) (hE₂:0≤E₂)
    (hc:0<c) (_hd:0<d) :
    Real.sqrt (A*E₁/c)*Real.sqrt (A*E₂/d)=A/Real.sqrt (c*d)*Real.sqrt (E₁*E₂) := by
  rw [←Real.sqrt_mul <| div_nonneg (mul_nonneg hA hE₁) hc.le,
    show A*E₁/c*(A*E₂/d)=A^2*(E₁*E₂)/(c*d) by ring,
    Real.sqrt_div <| mul_nonneg (sq_nonneg A) <| mul_nonneg hE₁ hE₂,
    Real.sqrt_mul <| sq_nonneg A,Real.sqrt_sq hA]
  ring

omit [DecidableEq ι] in
theorem paired_core_budget (s:Input ι) (C D:EisIdeal) (hC:Supported C) (hD:Supported D)
    (Ce Z δ E₁ E₂ t:ℝ) (hCe:0≤Ce) (hZ:0≤Z) (hE₁:0≤E₁) (hE₂:0≤E₂)
    (J₁ J₂:ℕ) :
    windowBudget J₁ t (core s C Ce Z δ E₁)*windowBudget J₂ t (core s D Ce Z δ E₂)=
      Ce*Z^δ*profileCost s*volume s.toData/Real.sqrt (𝒩 C*D.absNorm)*
        Real.sqrt (E₁*E₂)*heightEnvelope t^(J₁+J₂)*profileMoment J₁*profileMoment J₂ := by
  have hc:0<𝒩 C:=by exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hC.1
  have hd:0<𝒩 D:=by exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hD.1
  have hA:0≤Ce*Z^δ*profileCost s*volume s.toData:=mul_nonneg (mul_nonneg (mul_nonneg hCe <| Real.rpow_nonneg hZ _) <| profileCost_nonneg s) (volume_pos s.toData).le
  have he (G:EisIdeal) (E:ℝ):core s G Ce Z δ E=
      Ce*Z^δ*profileCost s*volume s.toData*E/𝒩 G:=by
    unfold core volume
    ring
  rw [he C E₁,he D E₂]
  simp only [windowBudget,pow_add]
  have hh:=paired_sqrt _ E₁ E₂ _ _ hA hE₁ hE₂ hc hd
  grind

end OAI.SevenEighths.CenteredMomentSecondNonexceptionalPhysical

namespace OAI.SevenEighths.CenteredMomentSecondNonexceptionalChosenBlock
open scoped Classical ContDiff
open HeckeFamily CanonicalQuadraticSieve CenteredMomentSecondCanonical CenteredMomentCanonicalFirst
open CenteredMomentSecondCanonicalNonunit CenteredMomentRestrictedEnergy
open CenteredMomentSectorLocalization RayFourExpansion CenteredMomentRadialEligibleEnergy
open CenteredMomentSecondOriginalChildren CenteredMomentSecondHeightFamily
open CenteredMomentSecondExceptionalFamily CenteredMomentFirstAmplificationChoice
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

def canonicalRadial (τ:Character)(Q:EisIdeal)(n:Fin 4→ℤ):Radial:=
  sourceRadial (fun z=>z≠0 ∧ ¬CenteredExceptionalProfile.FixedInducingRow τ Q fixedBadMask 1 z)
    ballProfile (dyadicScale <| n 1) (dyadicScale_pos _) fun _z=>ballProfile_nonneg _

lemma sourceRadial_eq_canonical {η:Character}{C D:EisIdeal}{hC:Supported C}{hD:Supported D}
    {U:Finset <| CommonIndex C D}{τ:RayCharacter→Character}
    (h:Family η C D hC hD U τ)(χ:RayCharacter)(Q:EisIdeal)(m:Eis)
    (hm:m≠0)(hml:ConcretePrimeRowBridge.goodLambda∣m)(hm2:(2:Eis)∣m)(n:Fin 4→ℤ):
    sourceRadial (nonexceptional η χ Q m
      <| commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U)
      ballProfile (dyadicScale <| n 1) (dyadicScale_pos _) (fun _z=>ballProfile_nonneg _)=
      canonicalRadial (τ χ) Q n:=by
  simp only [canonicalRadial,show nonexceptional η χ Q m (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U)=
      (fun z=>z≠0 ∧ ¬CenteredExceptionalProfile.FixedInducingRow (τ χ) Q fixedBadMask 1 z) by
    funext z
    exact propext <| h.nonexceptional_iff χ Q m z hm hml hm2]

end OAI.SevenEighths.CenteredMomentSecondNonexceptionalChosenBlock
