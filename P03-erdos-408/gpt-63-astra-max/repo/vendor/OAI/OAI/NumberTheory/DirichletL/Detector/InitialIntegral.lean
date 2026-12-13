module

public import OAI.NumberTheory.DirichletL.Detector.InitialMajorant

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical
open ProbeMellinBoundary

variable (S : EisIdeals) (D : EisIdeal) (η : HeckeFamily.Character)
  (mask : NonzeroFrequency→ℂ)

section
variable (σ υ ξ : ℝ) (i : FullHighIndex)

def initialHighOnLines (p : HeightSpace) : ℂ :=
  fullHighCoefficient S D η mask ((σ:ℂ)+p.1.1*Complex.I)
    ((υ:ℂ)+p.2*Complex.I) ((ξ:ℂ)+p.1.2*Complex.I) i

lemma initialHighOnLines_continuous :
    Continuous <| initialHighOnLines S D η mask σ υ ξ i := by
  unfold initialHighOnLines
  have hc : Continuous fun p : HeightSpace =>
      (((σ:ℂ)+p.1.1*Complex.I,(υ:ℂ)+p.2*Complex.I),(ξ:ℂ)+p.1.2*Complex.I) := by fun_prop
  have hh := fullHighCoefficient_continuous S D η mask i |>.comp hc
  exact hh

end

lemma initialHighOnLines_norm_le (hm : ∀H,‖mask H‖≤1) (σ υ ξ : ℝ)
    (i : FullHighIndex) (p : HeightSpace) :
    ‖initialHighOnLines S D η mask σ υ ξ i p‖≤ initialHighMajorant σ υ ξ i := fullHighCoefficient_norm_le S D η mask hm _ _ _ σ υ ξ (by simp) (by simp) (by simp) i

end OAI.SevenEighths.ProbePhysical
