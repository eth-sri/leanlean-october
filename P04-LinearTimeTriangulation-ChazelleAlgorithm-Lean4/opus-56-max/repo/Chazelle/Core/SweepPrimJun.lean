module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepPrimArrMath
public import Chazelle.Core.SweepLabelJ
public import Chazelle.Core.SweepLabelJL

/-!
# Sweep RAM primitives (WP-D2), part 11: the index arithmetic of a junction

design-merge-v2 §9.1 and §9.6 item 5 (`corrL`, `corrR`, `wholePos`): the walks of
`M = chainModel J.whole`, `M₁ = chainModel J.left`, `M₂ = chainModel J.right` agree along the
stretches of the correspondences `Sweep.corr_right` (base `g = 6 + tpos J.whole J.m₁` in `M`,
`g' = 6 + tpos J.right 0` in `M₂`, lengths `rL1`, `rL2`, gap `rδ`) and `Sweep.corr_left` (base
`6 + tpos J.whole (J.m₁ + 2 J.m₂)`, `6 + tpos J.left J.m₁`, `lL1`, `lL2`, `lδ`).

* `junConst` computes the ten constants from the three chain descriptors (`junConst_meets`);
  `tpos C J` is `candIdx m S J` (`tpos_eq_cand`).
* The conversions are then index arithmetic on these constants (`SweepPrimIdx`): a walk index of
  `M` at offset `d` is `(g + d) mod n`, the corresponding index of `M₂` is
  `(g' + dq L1 δ d) mod n₂`, and `Sweep.Corr.sidePt_eq`, `attach_iff`, `faces_iff` transfer
  points, attachments and faced sets.
-/

namespace Chazelle.Core.SweepPrim

open Machine Machine.Stmt Programs SignK

@[expose] public section

/-! ## The tour offsets -/

variable {J : Merge.Junction} {P Q : Polygon} {W X j s d dst : ℕ} {H : Host}

/-- **The tour offset** `tpos C J = (J + 2m - S) mod 2m` is the candidate index. -/
theorem tpos_eq_cand (C : Chain) {J : ℕ} (hJ : J < 2 * C.m) :
    C.tpos J = candIdx C.m (C.sideS C.sideBeta) J := by
  have hS := C.sideS_lt C.sideBeta
  unfold Chain.tpos WalkEmbed.bS candIdx
  split_ifs with h
  · rw [auto Nat.mod_eq_of_lt]; omega
  · rwd [show J + 2 * C.m - C.sideS C.sideBeta = (J - C.sideS C.sideBeta) + 2 * C.m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt]

/-! ## Reading a descriptor -/

/-- Read the number of edges (`50101`), `2m` (`50108`) and the tour position `S = sideS` of the
box (`50102`) of the chain descriptor at the address in `50100`. -/
def readS : Stmt :=
  block [.constN 50104 2, .addN 50105 50100 50104, .loadN 50101 50105,
      .constN 50104 3, .addN 50105 50100 50104, .loadN 50106 50105,
      .constN 50104 4, .addN 50105 50100 50104, .loadN 50107 50105,
      .addN 50108 50101 50101, .constN 50109 1] ;;
    .ifLtN 50107 50109 (.instr (.subN 50102 50108 50106))
      (.ifLtN 50109 50107 (.instr (.subN 50102 50108 50106)) (.instr (.copyN 50102 50106)))

set_option hygiene false

local macro "exec_block_script_2" : tactic => `(tactic| (
    exec_block
    all_goals try omega
    refine ⟨by omega, ?_, ?_, ?_, by grind⟩ <;> config_simp <;>
      grind))

local macro "refine_spec_ifLtN_true_7" : tactic => `(tactic| (
    refine spec_ifLtN_true (by omega) (spec_instr (Exec.subN e₁.wb_right _ _ _)
      fun _ => ⟨by omega, ?_, fun r hr => by simp [hr]⟩)
    simp only [upd_same]; rw [q08, q06, hsS, show C.sideBeta = false by
                              grind]; rfl))

section
variable (c : Config) (hw : WordsBounded W c)
include hw

theorem readS_exec
    (hX : c.nreg 50100 = X) {C : Chain}
    (hC : ChainDescAt c.nmem X Q H C) (hXW : X + 5 ≤ W) (hmW : 2 * C.m ≤ W) :
    runs P W readS c 16 c', c'.nreg 50101 = C.m ∧
      c'.nreg 50102 = C.sideS C.sideBeta ∧ c'.nreg 50108 = 2 * C.m ∧
      (agreesOn r c' c, (r < 50101 ∨ 50109 < r)) ∧ c'.nmem = c.nmem := by
  obtain ⟨-, -, -, hm⟩ := hC
  obtain ⟨c₁, k₁, e₁, hk₁, q⟩ : runsEq P W (block [.constN 50104 2,
      .addN 50105 50100 50104, .loadN 50101 50105, .constN 50104 3, .addN 50105 50100 50104,
      .loadN 50106 50105, .constN 50104 4, .addN 50105 50100 50104, .loadN 50107 50105,
      .addN 50108 50101 50101, .constN 50109 1]) c 11 c₁,
    (c₁.nreg 50101 = C.m ∧ c₁.nreg 50106 = C.topIdx ∧ c₁.nreg 50107 = c.nmem (X + 4) ∧
        c₁.nreg 50108 = 2 * C.m ∧ c₁.nreg 50109 = 1 ∧
        (agreesOn r c₁ c, (r < 50101 ∨ 50109 < r)) ∧ c₁.nmem = c.nmem) := by
    exec_block
    all_goals try omega
    all_goals try (config_simp; rw [hX]; omega)
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · config_simp; grind
    · grind
    · grind
    · grind
    · config_simp
    · intro r hr; simp only [upd]; grind
  obtain ⟨q01, q06, q07, q08, q09, r₁, m₁⟩ := q
  have hsS : C.sideS C.sideBeta = if C.sideBeta = true then C.topIdx else 2 * C.m - C.topIdx := by
    grind [Chain.sideS]
  obtain ⟨c₂, k₂, e₂, hk₂, q02, r₂⟩ : runs P W (.ifLtN 50107 50109 (.instr (.subN 50102 50108 50106))
        (.ifLtN 50109 50107 (.instr (.subN 50102 50108 50106)) (.instr (.copyN 50102 50106)))) c₁ 5 c₂,
    c₂.nreg 50102 = C.sideS C.sideBeta ∧
      keeps c₂ c₁ [50102] := by
    by_cases h0 : c.nmem (X + 4) < 1
    · refine_spec_ifLtN_true_7
    · refine spec_ifLtN_false (by omega) ?_
      by_cases h2 : 1 < c.nmem (X + 4)
      · refine_spec_ifLtN_true_7
      · refine spec_ifLtN_false (by omega) (spec_instr (Exec.copyN e₁.wb_right _ _)
          fun _ => ⟨by omega, ?_, fun r hr => by simp [hr]⟩)
        simp only [upd_same]; rw [q06, hsS, show C.sideBeta = true by grind]; rfl
  refine ⟨c₂, _, e₁ ;; e₂, by omega, by grind, q02,
    by grind, by grind,
    by rw [(exec_frameB e₂ (B := fun r => r == 50102) (by decide)).2.2.1, m₁]⟩

/-! ## Generic arithmetic blocks -/

/-- `dst := candIdx`-style: `if j < s then j + d else j - s`. -/
def candR (j s d dst : ℕ) : Stmt := .ifLtN j s (.instr (.addN dst j d)) (.instr (.subN dst j s))

theorem candR_exec
    (hjd : c.nreg j < c.nreg s → c.nreg j + c.nreg d ≤ W) :
    runs P W (candR j s d dst) c 3 c',
      c'.nreg dst = (if c.nreg j < c.nreg s then c.nreg j + c.nreg d else c.nreg j - c.nreg s) ∧
      keeps c' c [dst] := by
  unfold candR
  by_cases h : c.nreg j < c.nreg s
  · exact spec_ifLtN_true h (auto spec_instr (Exec.addN hw _ _ _ (hjd h)))
  · exact spec_ifLtN_false h (auto spec_instr (auto Exec.subN))

/-- The right lengths `rL1, rL2, rδ` from `A = 2m - τ` (`50130`), `B = 2m₂ - τ'` (`50131`), `2m₂` (`50115`). -/
def selR : Stmt :=
  .ifLtN 50130 50115 (block [.addN 50212 50115 50160, .constN 50213 0, .constN 50214 0])
    (.ifLtN 50131 50115 (block [.copyN 50212 50131, .subN 50213 50115 50131, .constN 50214 7])
      (block [.copyN 50212 50115, .constN 50213 0, .constN 50214 0]))

theorem selR_exec
    (h7 : c.nreg 50160 = 7) (hW : c.nreg 50115 + 7 ≤ W) :
    runs P W selR c 7 c',
      c'.nreg 50212 = (if c.nreg 50130 < c.nreg 50115 then c.nreg 50115 + 7 else
        if c.nreg 50131 < c.nreg 50115 then c.nreg 50131 else c.nreg 50115) ∧
      c'.nreg 50213 = (if c.nreg 50130 < c.nreg 50115 then 0 else
        if c.nreg 50131 < c.nreg 50115 then c.nreg 50115 - c.nreg 50131 else 0) ∧
      c'.nreg 50214 = (if c.nreg 50130 < c.nreg 50115 then 0 else
        if c.nreg 50131 < c.nreg 50115 then 7 else 0) ∧
      keeps c' c [50212, 50213, 50214] := by
  unfold selR
  by_cases ha : c.nreg 50130 < c.nreg 50115
  · refine spec_ifLtN_true ha ?_
    exec_block_script_2
  · refine spec_ifLtN_false ha ?_
    by_cases hb : c.nreg 50131 < c.nreg 50115
    · refine spec_ifLtN_true hb ?_
      exec_block_script_2
    · refine spec_ifLtN_false hb ?_
      exec_block
      all_goals grind

/-- The left lengths `lL1, lL2, lδ` from `A' = 2m - τL` (`50132`), `B' = 2m₁ - τ'L` (`50133`), `2m₁` (`50118`). -/
def selL : Stmt :=
  .ifLtN 50132 50118 (block [.addN 50217 50118 50160, .constN 50218 0, .constN 50219 0])
    (.ifLtN 50133 50118 (block [.copyN 50217 50133, .subN 50218 50118 50133, .constN 50219 7])
      (block [.copyN 50217 50118, .constN 50218 0, .constN 50219 0]))

theorem selL_exec
    (h7 : c.nreg 50160 = 7) (hW : c.nreg 50118 + 7 ≤ W) :
    runs P W selL c 7 c',
      c'.nreg 50217 = (if c.nreg 50132 < c.nreg 50118 then c.nreg 50118 + 7 else
        if c.nreg 50133 < c.nreg 50118 then c.nreg 50133 else c.nreg 50118) ∧
      c'.nreg 50218 = (if c.nreg 50132 < c.nreg 50118 then 0 else
        if c.nreg 50133 < c.nreg 50118 then c.nreg 50118 - c.nreg 50133 else 0) ∧
      c'.nreg 50219 = (if c.nreg 50132 < c.nreg 50118 then 0 else
        if c.nreg 50133 < c.nreg 50118 then 7 else 0) ∧
      keeps c' c [50217, 50218, 50219] := by
  unfold selL
  by_cases ha : c.nreg 50132 < c.nreg 50118
  · refine spec_ifLtN_true ha ?_
    exec_block_script_2
  · refine spec_ifLtN_false ha ?_
    by_cases hb : c.nreg 50133 < c.nreg 50118
    · refine spec_ifLtN_true hb ?_
      exec_block_script_2
    · refine spec_ifLtN_false hb ?_
      exec_block
      all_goals grind

end


/-! ## The constants of a junction -/

/-- Read the three descriptors: `C` into `50110 … 50112`, `C₂` into `50113 … 50115`, `C₁` into
`50101`, `50102`, `50108` (number of edges, `sideS`, `2m`). -/
def junHead : Stmt :=
  block [.constN 50119 6, .constN 50160 7, .copyN 50100 50202] ;; readS ;;
    block [.copyN 50110 50101, .copyN 50111 50102, .copyN 50112 50108, .copyN 50100 50201] ;;
      readS ;;
        block [.copyN 50113 50101, .copyN 50114 50102, .copyN 50115 50108,
            .copyN 50100 50200] ;; readS

/-- The four tour offsets. -/
def junMid : Stmt :=
  block [.copyN 50116 50101, .copyN 50117 50102, .copyN 50118 50108,
      .subN 50121 50112 50111, .constN 50123 0, .subN 50124 50115 50114,
      .addN 50126 50116 50115, .subN 50128 50118 50117] ;;
    candR 50116 50111 50121 50120 ;; candR 50123 50114 50124 50122 ;;
      candR 50126 50111 50121 50125 ;; candR 50116 50117 50128 50127

/-- The bases and the differences. -/
def junOut : Stmt :=
  block [.addN 50210 50119 50120, .addN 50211 50119 50122, .subN 50130 50112 50120,
    .subN 50131 50115 50122, .addN 50215 50119 50125, .addN 50216 50119 50127,
    .subN 50132 50112 50125, .subN 50133 50118 50127]

/-- **The constants of a junction** from the descriptors of `C₁` (`50200`), `C₂` (`50201`) and
`C` (`50202`): `50210 = 6 + tpos C m₁`, `50211 = 6 + tpos C₂ 0`, `50212 … 50214 = rL1, rL2, rδ`,
`50215 = 6 + tpos C (m₁ + 2 m₂)`, `50216 = 6 + tpos C₁ m₁`, `50217 … 50219 = lL1, lL2, lδ`. -/
def junConst : Stmt :=
  junHead ;; junMid ;; junOut ;; selR ;; selL

/-- The registers `junConst` writes. -/
def Bjun (r : ℕ) : Bool := decide (50100 ≤ r ∧ r < 50200) || decide (50210 ≤ r ∧ r < 50220)

attribute [grind =] Bjun

theorem wr_junConst : wr Bjun junConst = true := by decide

/-- The values read by `junHead`. -/
structure HeadVals (J : Merge.Junction) (c : Config) : Prop where
  v10 : c.nreg 50110 = J.whole.m
  v11 : c.nreg 50111 = J.whole.sideS J.whole.sideBeta
  v12 : c.nreg 50112 = 2 * J.whole.m
  v13 : c.nreg 50113 = J.right.m
  v14 : c.nreg 50114 = J.right.sideS J.right.sideBeta
  v15 : c.nreg 50115 = 2 * J.right.m
  v01 : c.nreg 50101 = J.left.m
  v02 : c.nreg 50102 = J.left.sideS J.left.sideBeta
  v08 : c.nreg 50108 = 2 * J.left.m
  v19 : c.nreg 50119 = 6
  v60 : c.nreg 50160 = 7

theorem junHead_exec (c : Config) (hw : WordsBounded W c)
    (hJ : JunctionAt c.nmem (c.nreg 50200) (c.nreg 50201) (c.nreg 50202) P.sheared H J)
    (hXl : c.nreg 50200 + 5 ≤ W) (hXr : c.nreg 50201 + 5 ≤ W) (hXw : c.nreg 50202 + 5 ≤ W)
    (hWm : 2 * J.whole.m + 7 ≤ W) :
    runs P W junHead c 70 c', HeadVals J c' ∧ c'.nmem = c.nmem ∧
      agreesOn r c' c, (r < 50100 ∨ 50200 ≤ r) := by
  obtain ⟨hCl, hCr, hCw⟩ := hJ
  have_hwm
  have_hlm
  have_hrm
  obtain ⟨c₁, k₁, e₁, hk₁, q⟩ : runsEq P W (block [.constN 50119 6, .constN 50160 7,
      .copyN 50100 50202]) c 3 c₁,
    (c₁.nreg 50119 = 6 ∧ c₁.nreg 50160 = 7 ∧
      c₁.nreg 50100 = c.nreg 50202 ∧
      keeps c₁ c [50119, 50160, 50100] ∧ c₁.nmem = c.nmem) := by
    exec_block
    all_goals grind
  obtain ⟨p19, p60, p00, r₁, m₁⟩ := q
  obtain ⟨c₂, k₂, e₂, hk₂, a01, a02, a08, r₂, m₂⟩ := auto readS_exec (P := P) c₁ e₁.wb_right p00
    (by rwa [m₁])
  obtain ⟨c₃, k₃, e₃, hk₃, q⟩ : runsEq P W (block [.copyN 50110 50101,
      .copyN 50111 50102, .copyN 50112 50108, .copyN 50100 50201]) c₂ 4 c₃,
    (c₃.nreg 50110 = J.whole.m ∧ c₃.nreg 50111 = J.whole.sideS J.whole.sideBeta ∧
        c₃.nreg 50112 = 2 * J.whole.m ∧ c₃.nreg 50100 = c.nreg 50201 ∧
        keeps c₃ c₂ [50110, 50111, 50112, 50100]) := by
    have hw₂ := e₂.wb_right
    exec_block
    grind
  obtain ⟨p10, p11, p12, p00', r₃⟩ := q
  have m₃ : c₃.nmem = c.nmem := by
    rw [(auto exec_frameB e₃ (B := fun r => decide (50100 ≤ r ∧ r < 50113))).2.2.1, m₂, m₁]
  obtain ⟨c₄, k₄, e₄, hk₄, b01, b02, b08, r₄, m₄⟩ := auto readS_exec (P := P) c₃ e₃.wb_right p00'
    (by rwa [m₃])
  obtain ⟨c₅, k₅, e₅, hk₅, q⟩ : runsEq P W (block [.copyN 50113 50101,
      .copyN 50114 50102, .copyN 50115 50108, .copyN 50100 50200]) c₄ 4 c₅,
    (c₅.nreg 50113 = J.right.m ∧ c₅.nreg 50114 = J.right.sideS J.right.sideBeta ∧
        c₅.nreg 50115 = 2 * J.right.m ∧ c₅.nreg 50100 = c.nreg 50200 ∧
        keeps c₅ c₄ [50113, 50114, 50115, 50100]) := by
    have hw₄ := e₄.wb_right
    exec_block
    grind
  obtain ⟨p13, p14, p15, p00'', r₅⟩ := q
  have m₅ : c₅.nmem = c.nmem := by
    rw [(auto exec_frameB e₅ (B := fun r => decide (50100 ≤ r ∧ r < 50116))).2.2.1, m₄, m₃]
  obtain ⟨c₆, k₆, e₆, hk₆, d01, d02, d08, r₆⟩ := auto readS_exec (P := P) c₅ e₅.wb_right p00''
    (by rwa [m₅])
  refine ⟨c₆, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆, by omega, ⟨by grind, by grind, by grind, ?_, ?_, ?_, d01, d02, d08, ?_, ?_⟩, by grind,
    fun r hr => ?_⟩
  all_goals grind

/-- The tour offsets computed by `junMid`. -/
structure MidVals (J : Merge.Junction) (c : Config) : Prop where
  t20 : c.nreg 50120 = J.whole.tpos J.m₁
  t22 : c.nreg 50122 = J.right.tpos 0
  t25 : c.nreg 50125 = J.whole.tpos (J.m₁ + 2 * J.m₂)
  t27 : c.nreg 50127 = J.left.tpos J.m₁
  v12 : c.nreg 50112 = 2 * J.whole.m
  v15 : c.nreg 50115 = 2 * J.right.m
  v18 : c.nreg 50118 = 2 * J.left.m
  v19 : c.nreg 50119 = 6
  v60 : c.nreg 50160 = 7

section
variable (c : Config) (hw : WordsBounded W c)
include hw

theorem junMid_exec
    (hv : HeadVals J c) (hWm : 2 * J.whole.m + 7 ≤ W) :
    runs P W junMid c 20 c', MidVals J c' ∧
      agreesOn r c' c, (r < 50100 ∨ 50200 ≤ r) := by
  have_hwm
  have_hlm
  have_hrm
  have_h1_5
  obtain ⟨c₁, k₁, e₁, hk₁⟩ : runsEq P W (block [.copyN 50116 50101, .copyN 50117 50102,
      .copyN 50118 50108, .subN 50121 50112 50111, .constN 50123 0, .subN 50124 50115 50114,
      .addN 50126 50116 50115, .subN 50128 50118 50117]) c 8 c₁,
    (c₁.nreg 50116 = J.m₁ ∧ c₁.nreg 50117 = J.left.sideS J.left.sideBeta ∧
        c₁.nreg 50118 = 2 * J.m₁ ∧
        c₁.nreg 50121 = 2 * J.whole.m - J.whole.sideS J.whole.sideBeta ∧ c₁.nreg 50123 = 0 ∧
        c₁.nreg 50124 = 2 * J.right.m - J.right.sideS J.right.sideBeta ∧
        c₁.nreg 50126 = J.m₁ + 2 * J.m₂ ∧
        c₁.nreg 50128 = 2 * J.m₁ - J.left.sideS J.left.sideBeta ∧
        keeps c₁ c [50116, 50117, 50118, 50121, 50123, 50124, 50126, 50128]) := by
    exec_block
    all_goals try omega
    all_goals try (config_simp; rw [hv.v01, hv.v15, hlm, hrm]; omega)
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hv.v01
    · exact hv.v02
    · exact hv.v08
    all_goals grind [HeadVals.v01, HeadVals.v15, HeadVals.v11, HeadVals.v14, HeadVals.v02, HeadVals.v08, HeadVals.v12]
  obtain ⟨c₂, k₂, e₂, hk₂⟩ := candR_exec (P := P) (j := 50116) (s := 50111) (d := 50121)
    (dst := 50120) c₁ e₁.wb_right (by grind [HeadVals.v11])
  obtain ⟨c₃, k₃, e₃, hk₃⟩ := auto candR_exec (P := P) (j := 50123) (s := 50114) (d := 50124)
    (dst := 50122) c₂ e₂.wb_right
  obtain ⟨c₄, k₄, e₄, hk₄⟩ := candR_exec (P := P) (j := 50126) (s := 50111) (d := 50121)
    (dst := 50125) c₃ e₃.wb_right (by grind [HeadVals.v11])
  obtain ⟨c₅, k₅, e₅, hk₅⟩ := auto candR_exec (P := P) (j := 50116) (s := 50117) (d := 50128)
    (dst := 50127) c₄ e₄.wb_right
  refine ⟨c₅, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅, by omega, ⟨by grind [HeadVals.v11, tpos_eq_cand], by grind [HeadVals.v14, tpos_eq_cand], by grind [HeadVals.v11, tpos_eq_cand], by grind [tpos_eq_cand], ?_, ?_, ?_, ?_, ?_⟩, fun r hr => ?_⟩
  all_goals grind [HeadVals.v15, HeadVals.v60, HeadVals.v19, HeadVals.v12]

theorem junOut_exec
    (hv : MidVals J c) (hWm : 2 * J.whole.m + 7 ≤ W) :
    runsEq P W junOut c 8 c', c'.nreg 50210 = 6 + J.whole.tpos J.m₁ ∧
      c'.nreg 50211 = 6 + J.right.tpos 0 ∧
      c'.nreg 50130 = 2 * J.whole.m - J.whole.tpos J.m₁ ∧
      c'.nreg 50131 = 2 * J.right.m - J.right.tpos 0 ∧
      c'.nreg 50215 = 6 + J.whole.tpos (J.m₁ + 2 * J.m₂) ∧
      c'.nreg 50216 = 6 + J.left.tpos J.m₁ ∧
      c'.nreg 50132 = 2 * J.whole.m - J.whole.tpos (J.m₁ + 2 * J.m₂) ∧
      c'.nreg 50133 = 2 * J.left.m - J.left.tpos J.m₁ ∧
      c'.nreg 50115 = 2 * J.right.m ∧ c'.nreg 50118 = 2 * J.left.m ∧ c'.nreg 50160 = 7 ∧
      agreesOn r c' c, (r < 50100 ∨ 50220 ≤ r) := by
  have tR := WalkEmbed.tpos_lt J.whole J.m₁
  have tR' := WalkEmbed.tpos_lt J.right 0
  have tL := WalkEmbed.tpos_lt J.whole (J.m₁ + 2 * J.m₂)
  have tL' := WalkEmbed.tpos_lt J.left J.m₁
  have_hwm
  have_hlm
  have_hrm
  exec_block
  all_goals try (config_simp; rw [hv.v19, hv.t20]; omega)
  all_goals try (config_simp; rw [hv.v19, hv.t22]; omega)
  all_goals try (config_simp; rw [hv.v19, hv.t25]; omega)
  all_goals try (config_simp; rw [hv.v19, hv.t27]; omega)
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · grind [MidVals.v19, MidVals.t20]
  · grind [MidVals.v19, MidVals.t22]
  · grind [MidVals.v12, MidVals.t20]
  · grind [MidVals.t22, MidVals.v15]
  · grind [MidVals.v19, MidVals.t25]
  · grind [MidVals.v19, MidVals.t27]
  · grind [MidVals.v12, MidVals.t25]
  · grind [MidVals.v18, MidVals.t27]
  · exact hv.v15
  · exact hv.v18
  · exact hv.v60
  · intro r hr; grind

end

/-- **Contract of `junConst`** (at most `120` steps). -/
theorem junConst_meets : Meets junConst {bLocate}
    (fun P W c => c.nreg 50200 + 5 ≤ W ∧ c.nreg 50201 + 5 ≤ W ∧ c.nreg 50202 + 5 ≤ W ∧
      ∃ H J, JunctionAt c.nmem (c.nreg 50200) (c.nreg 50201) (c.nreg 50202) P.sheared H J ∧
        2 * J.whole.m + 7 ≤ W)
    (fun P c c' => ∀ H J, JunctionAt c.nmem (c.nreg 50200) (c.nreg 50201) (c.nreg 50202)
      P.sheared H J →
      c'.nreg 50210 = 6 + J.whole.tpos J.m₁ ∧
      c'.nreg 50211 = 6 + J.right.tpos 0 ∧
      c'.nreg 50212 = J.rL1 ∧ c'.nreg 50213 = J.rL2 ∧ c'.nreg 50214 = J.rδ ∧
      c'.nreg 50215 = 6 + J.whole.tpos (J.m₁ + 2 * J.m₂) ∧
      c'.nreg 50216 = 6 + J.left.tpos J.m₁ ∧
      c'.nreg 50217 = Sweep.lL1 J ∧ c'.nreg 50218 = Sweep.lL2 J ∧ c'.nreg 50219 = J.lδ)
    (fun _ _ => 120) := by
  intro P W c hw ⟨hXl, hXr, hXw, H, J, hJ, hWm⟩ hroom
  have_hwm
  have_hlm
  have_hrm
  obtain ⟨c₁, k₁, e₁, hk₁, hv₁, -⟩ := auto junHead_exec c
  obtain ⟨c₂, k₂, e₂, hk₂, hv₂, -⟩ := junMid_exec c₁ e₁.wb_right hv₁ hWm
  obtain ⟨c₃, k₃, e₃, hk₃, o10, o11, a30, a31, o15, o16, a32, a33, a15, a18, a60, -⟩ :=
    junOut_exec c₂ e₂.wb_right hv₂ hWm
  obtain ⟨c₄, k₄, e₄, hk₄⟩ := selR_exec (P := P) c₃ e₃.wb_right a60
    (by omega)
  obtain ⟨c₅, k₅, e₅, hk₅⟩ := auto selL_exec (P := P) c₄ e₄.wb_right
  have ex : Exec P W junConst c c₅ _ := e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅
  refine ⟨c₅, _, ex, by grind, ?_, ?_⟩
  · intro H' J' ⟨hCl', hCr', hCw'⟩
    obtain ⟨hCl, hCr, hCw⟩ := hJ
    have eL := NFLoc.chain_eq_of_desc hCl' hCl
    have eR := NFLoc.chain_eq_of_desc hCr' hCr
    have eW := NFLoc.chain_eq_of_desc hCw' hCw
    have e1 : J'.m₁ = J.m₁ := congrArg Chain.m eL
    have e2 : J'.m₂ = J.m₂ := congrArg Chain.m eR
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · grind
    · grind
    · unfold Merge.Junction.rL1; grind
    · unfold Merge.Junction.rL2; grind
    all_goals grind [Sweep.lL2, Merge.Junction.lδ, Sweep.lL1, Merge.Junction.rδ]
  · exact auto NFLoc.frame_of_frameB (exec_frameB ex wr_junConst)
