module

public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalPhysicalPair
public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalKernel
public import OAI.NumberTheory.DirichletL.Moments.SecondDivisorSupport

@[expose] public noncomputable section

namespace OAI

open MeasureTheory

namespace SevenEighths.CenteredMomentFiniteProfileExceptionalPhysical

open HeckeFamily UniqueFactorizationMonoid CenteredMomentCommonRadialData CenteredMomentHeckeColumnWindow CenteredMomentExceptionalAmplitudePair CenteredMomentLogDyadic CenteredMomentCommonExceptionalCost CenteredMomentFiniteProfileExceptional CenteredMomentFiniteProfileExceptionalCommon CenteredMomentCanonicalFirst CenteredMomentSecondCanonicalNonunit CenteredMomentForcing ConcretePrimeRowBridge

local notation "O" => HeckeFamily.O

universe u

variable {ι:Type u}[Fintype ι][DecidableEq ι]

variable {wlo whi : ℝ} (Sprofile : Finset (ℕ×ℕ)) (s : Input ι) (p : Profiles wlo whi) (J : ℕ) (Q C D : Ideal O) (U : Finset (CommonIndex C D)) (K Z ε δ θ r Cr M : ℝ)

def sourceBudget :=
  K*(768* 6 ^(normalizedFactors Q).toFinset.card*Cr^(1/6:ℝ))*
    Z^((M-4*Real.logb Z (Ideal.absNorm (forcingIdeal (fun P =>P.val)
      (leftExponent C D) (rightExponent C D) (nonunitPartitionSet C D U))))/6+
      2*ε+δ-max (r-min (Real.logb Z C.absNorm) (Real.logb Z D.absNorm)) 0)*
    (C.absNorm *D.absNorm)^θ*
    ((1+2*Real.pi)^(4*J)*profileMass Sprofile s.toData s.toData p p J*
      frozenProfile s*frozenProfile s/(C.absNorm *D.absNorm))*volume s.toData*
    (∫u:ℝ,(1+‖u‖)^J*‖columnDensity logAnnulus logAnnulus_compact logAnnulus_smooth u‖)^2

lemma sourceBudget_nonneg(hK:0≤K)(hZ:0≤Z)(hCr:0≤Cr):
    0≤sourceBudget Sprofile s p J Q C D U K Z ε δ θ r Cr M:=by
  have hp:=profileMass_nonneg Sprofile s.toData s.toData p p J
  have hf:=frozenProfile_nonneg s
  have hv:0≤volume s.toData:=(volume_pos s.toData).le
  unfold sourceBudget
  positivity
