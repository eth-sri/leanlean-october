module

public import OAI.NumberTheory.DirichletL.Moments.PositiveSummability

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentInductionEnergy

open HeckeFamily CenteredMomentRetainedEnergy ConcreteTraceCRT

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

def energy (η) (m A:O) (t) (W₁ W₂)
    (S:ι→Finset (Ideal O)) (β:ι→Ideal O→ℂ) (P) (X₁ X₂)
    (keep:O→Prop) (Φ:𝓢(ℝ,ℂ)) (K)  :=
  ∑'z:O,if keep z then ‖positiveSlotRow η m A z W₁ W₂ S β P t X₁ X₂‖^2*
    (Φ (‖eisEmbedding z‖^2/K)).re else 0
