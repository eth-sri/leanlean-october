module

public import Chazelle.Core.RestoreTHoleRam

namespace Chazelle.Core.SweepIo

@[expose] public section

abbrev Out := Restore.Out
abbrev Out.refl := @Restore.Out.refl
abbrev Out.trans := @Restore.Out.trans
abbrev Out.mono := @Restore.Out.mono
abbrev out_instr := @Restore.out_instr
abbrev condSub := Restore.condSub
abbrev condSub_exec := @Restore.condSub_exec
abbrev candS := Restore.candS
abbrev candS_exec := @Restore.candS_exec
abbrev nxtS := Restore.nxtS
abbrev nxtS_exec := @Restore.nxtS_exec
abbrev wrap_succ := @Restore.wrap_succ

end

end Chazelle.Core.SweepIo
