module

public import OAI.NumberTheory.DirichletL.Moments.FirstAmplifiedCapacitySource
public import OAI.NumberTheory.DirichletL.Moments.FirstSecondActiveErrorGates
public import OAI.NumberTheory.DirichletL.Moments.SecondCapacitySourceShift
public import OAI.NumberTheory.DirichletL.Moments.AmplificationChildSourceCaps
public import OAI.NumberTheory.DirichletL.Energy.InputParentCapacity

public section

namespace OAI.SevenEighths.CenteredMomentFirstAmplifiedActiveCapacitySource

open HeckeFamily CenteredMomentCommonRadialData CenteredMomentCommonAllocationSum CenteredMomentCommonRawScale CenteredMomentAmplificationChildInput CenteredMomentAmplificationChildSourceCaps

variable {ι:Type*}[Fintype ι]

open CenteredMomentFirstSecondActiveErrorGates CenteredMomentFirstAnnularInput

theorem active_error_volume (s : Input ι) (C R)
    (B) (τ) (t)
    (Q : Ideal O) (hQ : Q≠0) (k)
    (hslot : ∀i,∀I∈(activeInput (child s C R B τ t)).slots i,IsCoprime Q I)
    (Bp)
    (υ) (v) :
    volume (errorInput s C R B τ t Q k Bp υ v)=
      volume s/(rawReduction B.val s.P*(Q.absNorm:ℝ)^k) := by
  rw [errorInput,child_volume _ Q hQ k hslot,active_volume,common_volume]
  ring
