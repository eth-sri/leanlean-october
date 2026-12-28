module

public import OAI.NumberTheory.DirichletL.Energy.CanonicalAmplifiedUniform
public import OAI.NumberTheory.DirichletL.Moments.FirstAmplifiedPowerBudget
public import OAI.NumberTheory.DirichletL.Moments.FirstCommonReferencePower
public import OAI.NumberTheory.DirichletL.Moments.FirstMixedMainError
public import OAI.NumberTheory.DirichletL.Energy.FirstLiveAdmission
public import OAI.NumberTheory.DirichletL.Energy.FirstAnnularAdmission

@[expose] public noncomputable section

namespace OAI

open Filter

namespace SevenEighths.CenteredMomentEnergyAmplifierFamilyAdmission

open HeckeFamily CenteredMomentFirstSourceConductorCaps CenteredMomentAmplificationRadicalFamily CenteredMomentAmplificationActiveFactor CenteredMomentFirstAmplificationChoice CenteredMomentFirstPhysicalSource CenteredMomentSecondHeightFamily CenteredMomentChildRows

def referenceCost  := max 1 rayCost

theorem actual_error_reference_cap (ρ υ:Character)(χ)
    (p:O)(hp:p≠0)(n)(hn:n=0 ∨ n=5 ∨ n=6)(Z)(hZ:1<Z)
    (hυ:υ.modulus.absNorm≤radicalBound (childCharacter ρ χ) fixedBadMask p
      (errorMovingExponent n)):
    υ.modulus.absNorm ≤referenceCost* ρ.modulus.absNorm *
      Z^ errorMoving p Z (n+1) :=by
  have hN:υ.modulus.absNorm≤
      (childCharacter ρ χ).modulus.absNorm *(Ideal.span {fixedBadMask}).absNorm*
        (Ideal.span {(72:O)}).absNorm*Z^ errorMoving p Z (n+1) :=by
    rw [←radicalBound_error_power (childCharacter ρ χ) fixedBadMask p hp Z hZ n hn]
    exact_mod_cast hυ
  have hr: (childCharacter ρ χ).modulus.absNorm ≤
      (ρ.modulus.absNorm:ℝ)*(Ideal.span {(12:O)}).absNorm:=by exact_mod_cast CenteredMomentSecondRadicalBudget.child_modulus_bound ρ χ
  calc
    _≤ (ρ.modulus.absNorm:ℝ)*(Ideal.span {(12:O)}).absNorm *
        (Ideal.span {fixedBadMask}).absNorm*(Ideal.span {(72:O)}).absNorm*
        Z^ errorMoving p Z (n+1) :=by apply hN.trans;gcongr
    _=rayCost*(ρ.modulus.absNorm:ℝ)*Z^ errorMoving p Z (n+1) :=by
      unfold rayCost fixedPresentationCost;ring
    _≤_:=by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (zero_lt_one.trans hZ).le _)
      exact mul_le_mul_of_nonneg_right (le_max_right 1 rayCost) (Nat.cast_nonneg _)
