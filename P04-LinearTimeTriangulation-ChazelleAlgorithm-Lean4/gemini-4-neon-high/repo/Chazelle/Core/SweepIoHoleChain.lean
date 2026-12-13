module

public import Chazelle.Core.SweepIoHoleRam
public import Chazelle.Core.RestoreTHoleChain

namespace Chazelle.Core

namespace SweepIo

@[expose] public section

open Machine Programs

variable {P : Polygon} {W : ℕ} {c : Config}

abbrev chainPre := Restore.chainPreG 243000
abbrev sS := Restore.sSG 243000
abbrev jS := Restore.jSG 243000
abbrev edgeH := Restore.edgeHG 243000 241300
abbrev topH := Restore.topHG 243000 241300
abbrev vtxH := Restore.vtxHG 243000 241300
abbrev chainH := Restore.chainHG 243000 241300
def chainHL : List ℕ := [243090, 243095, 243096, 243097, 243098, 243099, 243100, 243101, 243102, 243103,
  243104, 243105, 243106, 243107, 243108, 243109, 243110, 243111, 243112, 243113, 243114, 241309, 241310,
  241311, 241312, 241313, 241314, 241315]
abbrev sOf := Restore.sOf

abbrev chainPre_exec := @Restore.chainPreG_exec P W c 243000 241300
abbrev sS_exec := @Restore.sSG_exec P W c 243000
abbrev jS_exec := @Restore.jSG_exec P W c 243000
abbrev edgeH_exec := @Restore.edgeHG_exec P W c 243000 241300 (Or.inr (by decide))
abbrev vtxH_exec := @Restore.vtxHG_exec P W c 243000 241300 (Or.inr (by decide))

end

end SweepIo

end Chazelle.Core
