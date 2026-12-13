module

public import Chazelle.Core.SweepIoHoleChain
public import Chazelle.Core.RestoreTHoles

namespace Chazelle.Core

namespace SweepIo

@[expose] public section

open Machine Programs

abbrev chain_x_cases := @Restore.chain_x_cases

theorem holeList_one (c : Config) (h : c.nreg 241309 = 1) :
    ShotList.holeList c 241300 = [ShotList.holeAt c 241300 0] := by
  simp [ShotList.holeList, h]

def HoleOut (M : Model) (Q : Polygon) (c : Config) (z : Point) : Prop :=
  c.nreg 241309 ≤ 3 ∧
    (∀ j < c.nreg 241309, c.nreg (241300 + 10 + 2 * j) < M.W.n ∧
      c.nreg (241300 + 11 + 2 * j) < M.W.n ∧ c.nreg (241300 + 10 + 2 * j) ≠ c.nreg (241300 + 11 + 2 * j)) ∧
    Restore.Cover M Q (ShotList.holeList c 241300) z ∧ Restore.Near M Q (ShotList.holeList c 241300) z

def holeL : List ℕ := chainHL ++ [243092, 243093]
abbrev hole_mem := @Restore.hole_memG 241300
abbrev vHole_six := @Restore.vHole_six
abbrev vtx_hole_ne := @Restore.vtx_hole_ne
abbrev sOf_sideS := @Restore.sOf_sideS

theorem chainH_exec {P : Polygon} {W : ℕ} {c : Config} (hw : WordsBounded W c) {H : Host} {C : Chain}
    (hC : ChainDescAt c.nmem (c.nreg 243020) (Qof P) H C)
    (hwf : c.nreg 243020 + 5 ≤ c.nreg ALLOC) (hsimp : C.P.Simple) (hWm : 2 * C.m + 7 ≤ W)
    (h22 : c.nreg 243022 = 0) (h23 : c.nreg 243023 = 1)
    (hxp : ProperPos (chainModel C) (Qof P) P.n ⟨c.nreg 243005, c.nreg 243006⟩)
    (hxe : c.nreg 243005 < (chainModel C).W.n)
    (hxc : c.nreg 243006 = 0 ∨ 0 < (chainModel C).param (Qof P) ⟨c.nreg 243005, c.nreg 243006⟩)
    (hxC : (chainModel C).pos (Qof P) ⟨c.nreg 243005, c.nreg 243006⟩ ∈ C.set) :
    ∃ c' k, Exec P W chainH c c' k ∧ k ≤ 100 ∧ HoleOut (chainModel C) (Qof P) c'
      ((chainModel C).pos (Qof P) ⟨c.nreg 243005, c.nreg 243006⟩) ∧ Out c c' holeL := by
  obtain ⟨c', k, ex, hk, hout, ho⟩ := Restore.chainHG_exec 243000 241300 (Or.inr (by decide))
    hw hC hwf hsimp hWm h22 h23 hxp hxe hxc hxC
  exact ⟨c', k, ex, by omega, hout, ho⟩

end

end SweepIo

end Chazelle.Core
