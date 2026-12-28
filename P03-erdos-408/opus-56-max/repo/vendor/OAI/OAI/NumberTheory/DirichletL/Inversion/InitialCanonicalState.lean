module

public import OAI.NumberTheory.DirichletL.Inversion.InitialEnergyCallerState
public import OAI.NumberTheory.DirichletL.Inversion.InitialEnergyCallerRanges
public import OAI.NumberTheory.DirichletL.Descent.SecondNormalizedEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialCanonicalState

open ActualEisensteinCubic CompletedGauss InverseMoment

local notation "O"=>ActualEisensteinCubic.O

def fullPunctureWidth (Z)(t:Ideal O)(j:O) :=
  Real.logb Z (Ideal.absNorm (Ideal.span {j*primaryGenerator t}))

theorem assigned_label_weight_le {σ }[DecidableEq σ]
    (slots J₁ J₂:Finset σ)(K)(hK:slots.card≤K)
    (h₁:J₁⊆slots)(h₂:J₂⊆slots)(f:Ideal O)(hf:f≠0):
    ((IdealMobiusDivisorSum.idealDivisors f).card:ℝ)^(J₁.card+J₂.card+1)≤secondLabelWeight K f := by
  have hcard1:=Finset.card_le_card h₁
  have hcard2:=Finset.card_le_card h₂
  exact pow_le_pow_right₀ (by exact_mod_cast Finset.one_le_card.mpr ⟨1,(IdealMobiusDivisorSum.mem_idealDivisors hf).mpr (one_dvd _)⟩) (by omega)
