module

public import Erdos821.S2High.AddressHelpers

@[expose] public noncomputable section

namespace Erdos821.S2High

variable {a : ℕ} (B : Finset (Fin a)) (hB : B.Nonempty)

def birthBlockPivot  :=
  Classical.choose hB

theorem birthBlockPivot_mem :
    birthBlockPivot B hB ∈ B := Classical.choose_spec hB
