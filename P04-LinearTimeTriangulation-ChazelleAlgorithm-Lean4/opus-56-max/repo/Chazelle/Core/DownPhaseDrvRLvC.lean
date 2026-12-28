module

public import Chazelle.Core.DownPhaseDrvRLvB
public import Chazelle.Core.DownPhaseDrvRRoundSpec

/-!
# Down-phase driver (RAM side): one level, the contracts of the components for one program

`HostMeets`, `RegMeets`, `ExtMeets`, `RoundMeets`: the `Meets` statements of `HostRamSpec`,
`RegionSpec`, `ExtractRamSpec`, `RoundsSpec` for a fixed program (definitionally the bodies of the
contracts; `*_of` unpack the contracts).
-/

namespace Chazelle.Core.DrvR

open Machine

@[expose] public section

/-- The `Meets` statement of `HostRamSpec` for one program. -/
def HostMeets (s : Stmt) (κ : ℕ) : Prop :=
  HostRamOn s κ

theorem hostMeets_of (h : HostRamSpec) : ∃ s κ, HostMeets s κ := h

/-- The `Meets` statement of `RegionSpec` for one program. -/
def RegMeets (O : OracleIface) (s : Stmt) (κ : ℕ) : Prop :=
  RegionOn O s κ

theorem regMeets_of {O : OracleIface} (h : RegionSpec O) : ∃ s κ, RegMeets O s κ := h

/-- The `Meets` statement of `ExtractRamSpec` for one program. -/
def ExtMeets (s : Stmt) (κ : ℕ) : Prop :=
  ExtractRamOn s κ

theorem extMeets_of (h : ExtractRamSpec) : ∃ s κ, ExtMeets s κ := h
