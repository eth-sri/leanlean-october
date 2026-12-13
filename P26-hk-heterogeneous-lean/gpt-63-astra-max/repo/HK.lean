import HK.SBI5Complex

/-! Specialize the orbit results and assemble the counterexamples. -/
namespace HK

corollary sbc7_closed_form c7.form
corollary sbi7_closed_form i7.form
corollary sbc6_closed_form c6.form
corollary sbi7b_closed_form i7b.form
corollary sbc5_closed_form c5.form
corollary sbi6_closed_form i6.form

corollary sbc7_neighbors c7.table
corollary sbi7_neighbors i7.table
corollary sbc6_neighbors c6.table
corollary sbi7b_neighbors i7b.table
corollary sbc5_neighbors c5.table
corollary sbi6_neighbors i6.table

corollary sbc6_digraph_constant c6.constant
corollary sbi7b_digraph_constant i7b.constant

variable (t : ℕ)
local infixr:35 " ⋏ " => And.intro

corollary small_digraph_constant c5.constant t ⋏ i6.constant t
corollary tendsto_limits c7.conv ⋏ i7.conv ⋏ c6.conv ⋏ i7b.conv
corollary small_tendsto c5.conv ⋏ i6.conv
corollary not_fixedFrom c7.bad.1 t ⋏ i7.bad.1 t ⋏ c6.bad.1 t ⋏ i7b.bad.1 t
corollary small_not_fixedFrom c5.bad.1 t ⋏ i6.bad.1 t
corollary not_pseudoStableAfter fun x y t => c7.bad.2 x t ⋏ i7.bad.2 x t ⋏ c6.bad.2 y t ⋏ i7b.bad.2 x t
corollary small_not_pseudoStableAfter fun x y t => c5.bad.2 x t ⋏ i6.bad.2 y t

corollary alternating_fvct c7.final t ⋏ i7.final t
corollary sbc6_fvct c6.final
corollary sbi7b_fvct i7b.final
corollary sbc5_fvct c5.final
corollary sbi6_fvct i6.final

corollary c6ratios c6.factor 1…4
corollary i7bratios i7b.factor {1,2,4,5}
corollary sbc6_perStepFactor c6ratios.1
corollary sbi7b_perStepFactor i7bratios.1
corollary sbc5_perStepFactor (c5.factor 1…3).1
corollary sbi6_perStepFactor (i6.factor 1…4).1
corollary sbc6_perStepFactor_not_tendsto c6ratios.2
corollary sbi7b_perStepFactor_not_tendsto i7bratios.2

corollary sbc7_digraph_not_eventually_constant c7.changes.1
corollary sbi7_digraph_not_eventually_constant i7.changes.1
corollary not_conjecture22_sbc_seven c7.changes.2
corollary not_conjecture22_sbi_seven i7.changes.2

corollary failC c5.reject c5.bad
corollary failI i6.reject i6.bad
corollary not_conjecture23_sbc_five failC.1
corollary not_conjecture23_sbi_six failI.1
corollary not_theorem64iv_sbc_five failC.2.1
corollary not_theorem64iv_sbi_six failI.2.1

local macro "refute " n:ident h:term:arg p:term : command =>
  `(theorem $n : ¬ $p  := mt (· _) $h)

refute not_conjecture22_sbc not_conjecture22_sbc_seven Conjecture22For .sbc
refute not_conjecture22_sbi not_conjecture22_sbi_seven Conjecture22For .sbi
refute not_conjecture22 not_conjecture22_sbc Conjecture22
refute not_conjecture23_sbc failC.1 Conjecture23For .sbc
refute not_conjecture23_sbi five.1 Conjecture23For .sbi
refute not_conjecture23 not_conjecture23_sbc Conjecture23
refute not_theorem64iv_sbc failC.2.1 Theorem64ivFor .sbc
refute not_theorem64iv_sbi five.2.1 Theorem64ivFor .sbi
refute not_theorem64iv not_theorem64iv_sbc Theorem64iv

refute not_theorem64iv_literal_sbc failC.2.2 Theorem64ivLiteralFor .sbc
refute not_theorem64iv_literal_sbi five.2.2 Theorem64ivLiteralFor .sbi
refute not_theorem64iv_literal not_theorem64iv_literal_sbc Theorem64ivLiteral
