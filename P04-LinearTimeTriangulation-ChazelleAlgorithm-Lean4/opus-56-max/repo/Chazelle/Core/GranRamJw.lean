module

public import Chazelle.Auto
public import Chazelle.Core.GranRamMu

/-!
# WP-F, RAM part 3: the joined-gap weights on the RAM

* `Cst c E d`: the constant registers of the worklist loop (band `bGran`);
* `gwStmt`: `r92 := gwt sz eg pz r90 r91`;
* `ddStmt`: `r89 := [r88 dies]` from the positions `n1 = r68`, `n2 = r69` of the chord and their
  death bits `r72`, `r73`;
* `jwStmt`: `r85 := jw` for the position `r86` with death bit `r87`.
-/

namespace Chazelle.Core.Gran

open Machine Machine.Stmt Programs SignK

@[expose] public section

variable {E : Env} {d : Dm} {P : Polygon} {W rj rn rb rp cc k : ℕ} {st : St} {b b1 b2 : Bool}

/-- **The constant registers of the worklist loop.** -/
structure Cst (c : Config) (E : Env) (d : Dm) : Prop where
  γ : c.nreg 90014 = E.γ
  sz : c.nreg 90018 = E.sz
  one : c.nreg 90019 = 1
  three : c.nreg 90020 = 3
  two : c.nreg 90021 = 2
  bLive : c.nreg 90030 = d.b0
  bS0 : c.nreg 90031 = d.b0 + d.oS0
  bS1 : c.nreg 90032 = d.b0 + d.oS1
  bNd0 : c.nreg 90033 = d.b0 + d.oNd0
  bNd1 : c.nreg 90034 = d.b0 + d.oNd1
  bDeg : c.nreg 90035 = d.b0 + d.oDeg
  bWt : c.nreg 90036 = d.b0 + d.oWt
  bExb : c.nreg 90037 = d.b0 + d.oExb
  bCnt : c.nreg 90038 = d.b0 + d.oCnt
  bNxt : c.nreg 90039 = d.b0 + d.oNxt
  bPrv : c.nreg 90040 = d.b0 + d.oPrv
  bEg : c.nreg 90041 = d.b0 + d.oEg
  bPz : c.nreg 90042 = d.b0 + d.oPz
  bStk : c.nreg 90043 = d.b0 + d.oStk
  bTmp : c.nreg 90044 = d.b0 + d.oTmp

/-- The constant registers survive any statement writing only registers of `B` avoiding
`90000 … 90059`. -/
theorem Cst.frame {c c' : Config} (h : Cst c E d)
    (hr : agreesOn r c' c, r < 90045 → 90000 ≤ r) : Cst c' E d := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [auto hr]; assumption)

/-! ## The weight of a gap -/

/-- `r92 := gwt sz eg pz r90 r91`. -/
def gwStmt : Stmt :=
  block [.addN 90093 90041 90090, .loadN 90094 90093, .addN 90093 90041 90091,
      .loadN 90095 90093, .addN 90093 90042 90091, .loadN 90096 90093, .addN 90097 90095 90096] ;;
    .ifLtN 90090 90091 (.instr (.subN 90092 90097 90094))
      (.ifLtN 90091 90090
        (.instr (.subN 90098 90018 90094) ;;
          .ifLtN 90097 90094 (.instr (.copyN 90099 90097)) (.instr (.copyN 90099 90094)) ;;
            .instr (.addN 90092 90098 90099))
        (.instr (.copyN 90092 90018)))

/-- Registers in `[a, b)`. -/
def Bin (a b : ℕ) (r : ℕ) : Bool := decide (a ≤ r ∧ r < b)

attribute [grind =] Bin

theorem wr_gwStmt : wr (Bin 90092 90100) gwStmt = true := by decide

/-- **The weight of a gap between two positions.** -/
theorem gwStmt_exec (c : Config)
    (hw : WordsBounded W c) (hC : Cst c E d) (henc : Enc c.nmem d st)
    (ha : c.nreg 90090 < d.A) (hb : c.nreg 90091 < d.A)
    (hbx : st.eg (c.nreg 90091) + st.pz (c.nreg 90091) ≤ E.sz) (hszW : E.sz ≤ W)
    (hbase : d.b0 + d.oEnd ≤ W) :
    runs P W gwStmt c 20 c', c'.nreg 90092 = gwt E.sz st.eg st.pz (c.nreg 90090) (c.nreg 90091) ∧
      FrameB (Bin 90092 90100) c c' := by
  suffices h : ∃ c' k, Exec P W gwStmt c c' k ∧ k ≤ 20 ∧
      c'.nreg 90092 = gwt E.sz st.eg st.pz (c.nreg 90090) (c.nreg 90091) by
    obtain ⟨c', k, e, hk, hr⟩ := h
    exact ⟨c', k, e, hk, hr, exec_frameB e wr_gwStmt⟩
  set a := c.nreg 90090
  set b := c.nreg 90091
  have ra := henc.eg a ha
  have rb := henc.eg b hb
  have rx := henc.pz b hb
  have hEg := hC.bEg
  have hPz := hC.bPz
  have hsz := hC.sz
  refine spec_seq ?_
  exec_block
  · rw [hEg]; dm_simp; omega
  · config_simp; rw [hEg]; dm_simp; omega
  · config_simp; rw [hPz]; dm_simp; omega
  · grind
  -- after the loads
  unfold gwt
  by_cases hab : a < b
  · refine spec_ifLtN_true (by grind)
      (spec_instr (Exec.subN ‹_› _ _ _) fun _ => ⟨by omega, ?_⟩)
    config_simp
    rwd [ite_eq_right, ite_eq_left hab, hEg, hPz, rb, rx, ra]
  · refine spec_ifLtN_false (by grind) ?_
    by_cases hba : b < a
    · refine spec_ifLtN_true (by grind) ?_
      refine spec_seq (spec_instr (Exec.subN ‹_› _ _ _) fun hw₁ => ?_)
      have hmin : ∀ c₁, WordsBounded W c₁ → c₁.nreg 90099 =
          min (st.eg b + st.pz b) (st.eg a) → c₁.nreg 90098 = E.sz - st.eg a →
          runsEq P W (.instr (.addN 90092 90098 90099)) c₁ 1 c',
            c'.nreg 90092 = (E.sz - st.eg a) + min (st.eg b + st.pz b) (st.eg a) := by
        intro c₁ hw₁ h99 h98
        refine ⟨_, 1, auto Exec.addN, rfl, ?_⟩
        grind
      by_cases hm : st.eg b + st.pz b < st.eg a
      · have e1 := Exec.copyN (P := P) hw₁ 90099 90097
        obtain ⟨c', k₂, e2, hk₂⟩ := auto hmin _ e1.wb_right
        refine ⟨c', _, auto Exec.ifLtN_true ;; e2, by omega, ?_⟩
        grind
      · have e1 := Exec.copyN (P := P) hw₁ 90099 90094
        obtain ⟨c', k₂, e2, hk₂⟩ := auto hmin _ e1.wb_right
        refine ⟨c', _, auto Exec.ifLtN_false ;; e2, by omega, ?_⟩
        grind
    · refine spec_ifLtN_false (by grind)
        (spec_instr (Exec.copyN ‹_› _ _) fun _ => ⟨by omega, ?_⟩)
      config_simp
      rwd [ite_eq_left, hsz]

/-! ## The death test -/

/-- `r89 := [r88 = r68 ∧ r72 = 1] ∨ [r88 = r69 ∧ r73 = 1]`. -/
def ddStmt : Stmt :=
  .instr (.constN 90089 0) ;;
    .ifLtN 90088 90068 .skip (.ifLtN 90068 90088 .skip
        (.ifLtN 90072 90019 .skip (.instr (.constN 90089 1)))) ;;
      .ifLtN 90088 90069 .skip (.ifLtN 90069 90088 .skip
        (.ifLtN 90073 90019 .skip (.instr (.constN 90089 1))))

theorem wr_ddStmt : wr (Bin 90089 90090) ddStmt = true := by decide

section
variable (c : Config) (hw : WordsBounded W c) (hW : 1 ≤ W) (h19 : c.nreg 90019 = 1)
include hw hW h19

/-- One test of `ddStmt`. -/
theorem ddOne_exec
    (hb : c.nreg rb = bit b)
    :
    ∃ c' k, Exec P W (.ifLtN rj rn .skip (.ifLtN rn rj .skip
        (.ifLtN rb 90019 .skip (.instr (.constN 90089 1))))) c c' k ∧ k ≤ 7 ∧
      c'.nreg 90089 = (if c.nreg rj = c.nreg rn ∧ b = true then 1 else c.nreg 90089) ∧
      keeps c' c [90089] := by
  by_cases h1 : c.nreg rj < c.nreg rn
  · exact ⟨c, _, .ifLtN_true h1 (.skip hw), by grind⟩
  by_cases h2 : c.nreg rn < c.nreg rj
  · exact ⟨c, _, .ifLtN_false h1 (.ifLtN_true h2 (.skip hw)), by grind⟩
  cases b with
  | false =>
    exact ⟨c, _, .ifLtN_false h1 (.ifLtN_false h2 (.ifLtN_true (by grind [bit])
      (.skip hw))), by omega, by simp, by omega⟩
  | true =>
    refine ⟨_, _, .ifLtN_false h1 (.ifLtN_false h2 (.ifLtN_false (by grind [bit])
      (Exec.constN hw 90089 1 hW))), by omega, ?_, by grind⟩
    grind

/-- **The death test.** -/
theorem ddStmt_exec
    (h72 : c.nreg 90072 = bit b1)
    (h73 : c.nreg 90073 = bit b2) :
    runs P W ddStmt c 20 c', c'.nreg 90089 = bit ((decide (c.nreg 90088 = c.nreg 90068) && b1) ||
        (decide (c.nreg 90088 = c.nreg 90069) && b2)) ∧ FrameB (Bin 90089 90090) c c' := by
  suffices h : ∃ c' k, Exec P W ddStmt c c' k ∧ k ≤ 20 ∧
      c'.nreg 90089 = bit ((decide (c.nreg 90088 = c.nreg 90068) && b1) ||
        (decide (c.nreg 90088 = c.nreg 90069) && b2)) by
    obtain ⟨c', k, e, hk, hr⟩ := h
    exact ⟨c', k, e, hk, hr, exec_frameB e wr_ddStmt⟩
  have e0 := auto Exec.constN (P := P) hw 90089 0
  set c₀ := { c with nreg := upd c.nreg 90089 0 }
  obtain ⟨c₁, k₁, e₁, hk₁⟩ := auto ddOne_exec (P := P) (rj := 90088) (rn := 90068) (rb := 90072)
    c₀ e0.wb_right hW (b := b1)
  obtain ⟨c₂, k₂, e₂, hk₂⟩ := auto ddOne_exec (P := P) (rj := 90088) (rn := 90069) (rb := 90073)
    c₁ e₁.wb_right hW (b := b2)
  refine ⟨c₂, _, e0 ;; e₁ ;; e₂, by omega, ?_⟩
  grind [bit]

end

/-! ## The weight of the gap around a dying position -/

/-- The skip-or-load step of `jwStmt`. -/
theorem skipLoad_exec (c : Config) (hw : WordsBounded W c)
 (h19 : c.nreg 90019 = 1) (h89 : c.nreg 90089 = bit b)
    (hW : b = true → c.nreg rb + c.nreg rp ≤ W) (_h80 : rb ≠ 90080) (_h19' : rb ≠ 90019)
    (_hp80 : rp ≠ 90080) (_hp89 : rp ≠ 90089) :
    runs P W (.ifLtN 90089 90019 .skip (block [.addN 90080 rb rp, .loadN rp 90080])) c 4 c',
      c'.nreg rp = (if b then c.nmem (c.nreg rb + c.nreg rp) else c.nreg rp) ∧
      keeps c' c [90080, rp] ∧ c'.nmem = c.nmem := by
  cases b with
  | false =>
    exact ⟨c, _, .ifLtN_true (by grind [bit]) (.skip hw), by omega, by simp,
      by omega, rfl⟩
  | true =>
    refine spec_ifLtN_false (by grind [bit]) ?_
    exec_block
    all_goals grind

/-- `r85 := jw` for the position `r86` with death bit `r87`. -/
def jwStmt : Stmt :=
  .ifLtN 90087 90019 (.instr (.constN 90085 0))
    (block [.addN 90080 90040 90086, .loadN 90081 90080, .copyN 90088 90081] ;;
      ddStmt ;;
        .ifLtN 90089 90019 .skip (block [.addN 90080 90040 90081, .loadN 90081 90080]) ;;
          block [.addN 90080 90039 90086, .loadN 90082 90080, .copyN 90088 90082] ;;
            ddStmt ;;
              .ifLtN 90089 90019 .skip (block [.addN 90080 90039 90082, .loadN 90082 90080]) ;;
                block [.copyN 90090 90081, .copyN 90091 90082] ;;
                  gwStmt ;; .instr (.copyN 90085 90092))

theorem wr_jwStmt : wr (Bin 90080 90100) jwStmt = true := by decide

/-- **The weight of the gap around a dying position** (`St.jw`). -/
theorem jwStmt_exec (c : Config)
    (hw : WordsBounded W c) (hW1 : 1 ≤ W) (hC : Cst c E d) (henc : Enc c.nmem d st)
    (h86 : c.nreg 90086 = k) (h87 : c.nreg 90087 = bit (decide (st.cnt k = 1)))
    (h68 : c.nreg 90068 = st.nd0 cc) (h69 : c.nreg 90069 = st.nd1 cc)
    (h72 : c.nreg 90072 = bit (decide (st.cnt (st.nd0 cc) = 1)))
    (h73 : c.nreg 90073 = bit (decide (st.cnt (st.nd1 cc) = 1)))
    (hk : k < d.A) (hkL : 0 < st.cnt k)
    (hring : ∀ j, j < d.A → 0 < st.cnt j → st.prv j < d.A ∧ 0 < st.cnt (st.prv j) ∧
      st.nxt j < d.A ∧ 0 < st.cnt (st.nxt j))
    (hbx : ∀ j, j < d.A → st.eg j + st.pz j ≤ E.sz) (hszW : E.sz ≤ W)
    (hbase : d.b0 + d.oEnd ≤ W) :
    runs P W jwStmt c 100 c', c'.nreg 90085 = st.jw E cc k ∧
      FrameB (Bin 90080 90100) c c' := by
  suffices h : ∃ c' k', Exec P W jwStmt c c' k' ∧ k' ≤ 100 ∧ c'.nreg 90085 = st.jw E cc k by
    obtain ⟨c', k', e, hk', hr⟩ := h
    exact ⟨c', k', e, hk', hr, exec_frameB e wr_jwStmt⟩
  unfold jwStmt St.jw
  by_cases h1 : st.cnt k = 1
  swap
  · refine spec_ifLtN_true (by grind [bit, Cst.one])
      (spec_instr (auto Exec.constN) fun _ => ⟨by omega, ?_⟩)
    config_simp; rw [ite_eq_right h1]
  refine spec_ifLtN_false (by grind [bit, Cst.one]) ?_
  rw [ite_eq_left h1]
  obtain ⟨hpA, hpL, hsA, hsL⟩ := hring k hk hkL
  -- the predecessor
  obtain ⟨c₁, k₁, e₁, hk₁, q⟩ : runsEq P W (block [.addN 90080 90040 90086,
      .loadN 90081 90080, .copyN 90088 90081]) c 3 c₁,
    (c₁.nreg 90081 = st.prv k ∧ c₁.nreg 90088 = st.prv k ∧
        keeps c₁ c [90080, 90081, 90088] ∧ c₁.nmem = c.nmem) := by
    exec_block
    · rw [hC.bPrv, h86]; dm_simp; omega
    · refine ⟨rfl, ?_, ?_, by grind, rfl⟩ <;>
        (config_simp; rw [hC.bPrv, h86, henc.prv k hk])
  obtain ⟨q81, q88, qr, qm⟩ := q
  obtain ⟨c₂, k₂, e₂, hk₂, d₂, f₂⟩ := auto ddStmt_exec (P := P) c₁ e₁.wb_right hW1
    (b1 := decide (st.cnt (st.nd0 cc) = 1)) (b2 := decide (st.cnt (st.nd1 cc) = 1))
    (by grind [Cst.one])
  have g₂ := f₂.1
  obtain ⟨c₃, k₃, e₃, hk₃, p₃, r₃⟩ := auto skipLoad_exec (P := P) c₂ e₂.wb_right (rb := 90040) (rp := 90081)
    (b := st.dd cc (st.prv k)) (by grind [Cst.one]) (by
      rwd [d₂, q88, qr,
        qr, h68, h69]
      rfl)
    fun _ => by
      rwd [g₂, g₂, qr, q81,
        hC.bPrv]
      dm_simp; omega
  have hpr : c₃.nreg 90081 = st.prD cc k := by
    rwd [p₃, g₂, g₂, qr, q81,
      hC.bPrv, f₂.2.2.1, qm]
    unfold St.prD
    split_ifs
    · exact henc.prv _ hpA
    omega
  have w₃ := e₃.wb_right
  -- the successor
  have c3r : keeps c₃ c [90080, 90081, 90088, 90089] := by
    grind
  have m3 : c₃.nmem = c.nmem := by grind
  obtain ⟨c₄, k₄, e₄, hk₄, q⟩ : runsEq P W (block [.addN 90080 90039 90086,
      .loadN 90082 90080, .copyN 90088 90082]) c₃ 3 c₄,
    (c₄.nreg 90082 = st.nxt k ∧ c₄.nreg 90088 = st.nxt k ∧
        keeps c₄ c₃ [90080, 90082, 90088] ∧
        c₄.nmem = c₃.nmem) := by
    exec_block
    · rwd [c3r,
        c3r, hC.bNxt, h86]; dm_simp; omega
    · refine ⟨rfl, ?_, ?_, fun r h1 h2 h3 => by grind, rfl⟩ <;>
        (config_simp; rw [auto c3r,
          auto c3r, hC.bNxt, h86, m3, henc.nxt k hk])
  obtain ⟨q82, q88', qr', qm'⟩ := q
  have c4r : keeps c₄ c [90080, 90081, 90082, 90088, 90089] := by grind
  obtain ⟨c₅, k₅, e₅, hk₅, d₅, f₅⟩ := auto ddStmt_exec (P := P) c₄ e₄.wb_right hW1
    (b1 := decide (st.cnt (st.nd0 cc) = 1)) (b2 := decide (st.cnt (st.nd1 cc) = 1))
    (by grind [Cst.one])
  have g₅ := f₅.1
  obtain ⟨c₆, k₆, e₆, hk₆, p₆, r₆, m₆⟩ := auto skipLoad_exec (P := P) c₅ e₅.wb_right (rb := 90039) (rp := 90082)
    (b := st.dd cc (st.nxt k)) (by rwd [g₅,
      c4r, hC.one]) (by
      rwd [d₅, q88', c4r,
        c4r, h68, h69]
      rfl)
    (by
      intro _
      rwd [g₅, g₅,
        c4r, q82, hC.bNxt]
      dm_simp; omega)
  have hsu : c₆.nreg 90082 = st.suD cc k := by
    rwd [p₆, g₅, g₅,
      c4r, q82, hC.bNxt,
      f₅.2.2.1, qm', m3]
    unfold St.suD
    split_ifs
    · exact henc.nxt _ hsA
    omega
  have hpr6 : c₆.nreg 90081 = st.prD cc k := by
    grind
  have w₆ := e₆.wb_right
  have c6r : agreesOn r c₆ c, r < 90080 := fun r hr => by
    rw [auto r₆ r, auto g₅ r,
      auto c4r r]
  -- the bounds of the two neighbours
  have hpD : st.prD cc k < d.A := by
    unfold St.prD; split_ifs
    all_goals grind
  have hsD : st.suD cc k < d.A := by
    unfold St.suD; split_ifs
    all_goals grind
  -- the copies and the weight
  obtain ⟨c₇, k₇, e₇, hk₇, q90, q91, r₇⟩ : runsEq P W (block [.copyN 90090 90081, .copyN 90091 90082]) c₆ 2 c₇,
    c₇.nreg 90090 = st.prD cc k ∧ c₇.nreg 90091 = st.suD cc k ∧
      keeps c₇ c₆ [90090, 90091] := by
    exec_block <;> grind
  obtain ⟨c₈, k₈, e₈, hk₈, g₈, -⟩ := auto gwStmt_exec (P := P) c₇ e₇.wb_right (hC.frame fun r hr _ => by
      rwd [r₇, c6r]) (show Enc c₇.nmem d st by
      have := (auto exec_frameB e₇ (B := Bin 90090 90092)).2.2.1
      grind)
  refine ⟨_, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇ ;; e₈ ;;
    Exec.copyN e₈.wb_right 90085 90092, by omega, ?_⟩
  grind
