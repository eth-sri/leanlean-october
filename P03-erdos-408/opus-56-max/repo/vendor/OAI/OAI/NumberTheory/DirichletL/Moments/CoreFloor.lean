module

public import OAI.NumberTheory.DirichletL.Moments.BottomStage

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentCoreFloor

open HeckeFamily CenteredMomentHeckeHeight CenteredMomentRetainedEnergy CenteredMomentInductionEnergy

open CenteredMomentRadialEligibleEnergy (Radial)

open ConcreteTraceCRT

variable (η : Character) (m A : O)

def zeroRow (z : O) (t) (W₁ W₂) (X₁ X₂) :=
  (Real.sqrt (X₁*X₂):ℂ)⁻¹*(rowTwistedSum η m A z W₁ t X₁*rowTwistedSum η m A z W₂ t X₂)

variable (t : ℝ) (W₁ W₂ : ℝ→ℂ) (X₁ X₂ : ℝ) (r : Radial)

def zeroEnergy :=
  ∑'z:O,if r.keep z then ‖zeroRow η m A z t W₁ W₂ X₁ X₂‖^2*
    (r.profile (‖eisEmbedding z‖^2/r.scale)).re else 0

theorem zero_energy_eq:
    zeroEnergy η m A t W₁ W₂ X₁ X₂ r=
    energy η m A t W₁ W₂ (fun _:Fin 0=>∅) (fun _:Fin 0=>0) (fun _:Fin 0=>1)
      X₁ X₂ r.keep r.profile r.scale:=by
  simp [zeroEnergy,energy,zeroRow,positiveSlotRow]
