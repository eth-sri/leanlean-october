module

public import ImprovedExponents.Pipeline.Fits
public import ImprovedExponents.Pipeline.HostBound
public import ImprovedExponents.HostMid.Defs
public import ImprovedExponents.ParamRoutines.Rat

@[expose] public section

namespace ImprovedExponents

open ThreeSumApsp ThreeSumApsp.Spec Light Light.Sec3 Light.Sec4 ParamRoutines HostMid

theorem hostBound_iff_claim17Mid (M : DetTimeModel) (MM : ℕ → ℝ) (D g : ℕ → ℕ) :
    HostBound M MM D g (fun n => pieceSizeNat (D n) (g n) * Nat.sqrt (D n))
      ↔ Claim17Mid M MM D g :=
  Iff.rfl

def MidHostRat (M : DetTimeModel) : Prop :=
  ∀ a b c d : ℕ, 1 ≤ b → 1 ≤ d → a ≤ 2 * b → c ≤ 3 * d →
    HostBound M strassen (paramDRat a b) (paramGRatOf a b c d)
      (fun n => pieceSizeNat (paramDRat a b n) (paramGRatOf a b c d n)
        * Nat.sqrt (paramDRat a b n))

end ImprovedExponents
