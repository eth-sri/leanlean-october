module

public import OAI.NumberTheory.DirichletL.Moments.SecondSectorEnergy
public import OAI.NumberTheory.DirichletL.Moments.SecondSourceMask

public section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentSecondLiveEnergy

open HeckeFamily CenteredMomentRestrictedSource CenteredMomentSourceLiveColumn CenteredMomentSourceMass CenteredMomentAddedZeroUniform CenteredMomentAmplificationLiveMask

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [Fintype ι]

theorem live_divisor_energy (S : ι ⊕ Fin 2 → Finset (Ideal O))
    (B) (hB : ∀ i,B i≠0) (C R L)
    (ν) (Wslot) (P)
    (W₁ W₂) (X₁ X₂ Y₁ Y₂) (B₁ B₂)
    (f) (keep) (W) (K) :
    sourceRestrictedEnergy keep (finiteColumns (liveBox S B hB))
      (finiteColumnCoefficient (liveBox S B hB) (liveProfile B C R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂))
      (fun I => (if L∣I then 1 else 0)*f I) W K=
    sourceRestrictedEnergy keep (finiteColumns (liveBox S B hB))
      (finiteColumnCoefficient (liveBox S B hB) (maskedLiveProfile B C R L ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂)) f W K := by
  unfold sourceRestrictedEnergy
  congr 1
  funext I
  rw [maskedLiveProfile,column_mask]
  dsimp only [liveProfile]
  ring
