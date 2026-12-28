module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvBRegM

/-!
# Down-phase base (D9), RAM: one point of a region

The points of the region are in the point array at `PA = r212015` (`PtArr`: three words per
point, kind `0` vertex / `1` edge point, then the indices), `NP = r212016` points, the current
point `k = r212017`.  One point (`ptS`):

1. `loadS`: the previous, current and next points (cyclically) into the register triples
   `212060`, `212063`, `212066`;
2. `vtxS`: the vertex test (`qvx`): a vertex `.vtx i`, or an edge point at the abscissa of its
   height vertex (two sign tests); flag `r212043`, vertex `i` into `212070`;
3. if a vertex: the corner test `cornerS` (bits `212084`, `212085` for the directions `+1`,
   `-1`), and for each direction code `d` whose bit is set (`dirS`): the far-end scan `farS` and
   the append `emitS`;
4. `k := k + 1`.
-/

namespace Chazelle.Core.DrvB

open Machine Machine.Stmt Programs SignK WalkKey
open BuildRam (FrameM FrameM.mono FrameM.trans FrameB.toM)
open DrvR (ivB qE)

@[expose] public section

/-! ## The point array -/

variable {q r PA ir x idx k NP d i b : ℕ} {E : BEnv} {c c' : Config}
  {T T' : List (ℕ × (ℕ × ℕ × ℕ))} {s : SymPt}

/-- A symbolic point at `a` in memory (kind `0` vertex, `1` edge point, then its indices). -/
def PtAt (m : ℕ → ℕ) (a : ℕ) : SymPt → Prop
  | .vtx i => m a = 0 ∧ m (a + 1) = i
  | .onEdge e h => m a = 1 ∧ m (a + 1) = e ∧ m (a + 2) = h

/-- **The point array** at `PA`. -/
def PtArr (m : ℕ → ℕ) (PA : ℕ) (l : List SymPt) : Prop :=
  ∀ k, k < l.length → PtAt m (PA + 3 * k) (l.getD k (.vtx 0))

/-! ## The records of a point -/

open Classical in
/-- The emitted indices at point `k`. -/
noncomputable def emAt (Q : Polygon) (l : List SymPt) (k : ℕ) : List (ℕ × ℕ) :=
  (List.range 2).filterMap fun d =>
    if (qvx Q (l.getD k (.vtx 0))).isSome ∧ emitAt Q l k d then some (k, d) else none

theorem emIdx_eq (Q : Polygon) (l : List SymPt) :
    emIdx Q l = (List.range l.length).flatMap (emAt Q l) := rfl

/-- **The records of point `k`.** -/
noncomputable def ptRecs (li : Bool) (Q : Polygon) (l : List SymPt) (k : ℕ) :
    List (ℕ × ℕ × ℕ) :=
  (emAt Q l k).map (recAt li Q l)

theorem regList_eq_flatMap (li : Bool) (Q : Polygon) (l : List SymPt) :
    regList li Q l = (List.range l.length).flatMap (ptRecs li Q l) := by
  unfold regList ptRecs; rw [emIdx_eq, List.map_flatMap]

open Classical in
theorem emAt_eq (Q : Polygon) (l : List SymPt) (k : ℕ) :
    emAt Q l k = (if (qvx Q (l.getD k (.vtx 0))).isSome ∧ emitAt Q l k 0 then [(k, 0)] else []) ++
      (if (qvx Q (l.getD k (.vtx 0))).isSome ∧ emitAt Q l k 1 then [(k, 1)] else []) := by
  unfold emAt
  rw [show List.range 2 = [0, 1] from rfl]
  grind

/-! ## The program -/

/-- Load the point with index in `ir` into the register triple `x`. -/
def ldPtS (ir x : ℕ) : Stmt :=
  block [.addN 212042 ir ir, .addN 212042 212042 ir, .addN 212042 212042 212015,
    .loadN x 212042, .addN 212042 212042 212000, .loadN (x + 1) 212042,
    .addN 212042 212042 212000, .loadN (x + 2) 212042]

/-- The indices of the neighbours, `k - 1` and `k + 1` cyclically. -/
def nbS : Stmt :=
  .ifLtN 212001 212017 (.instr (.subN 212040 212017 212000))
      (.instr (.subN 212040 212016 212000)) ;;
    .instr (.addN 212041 212017 212000) ;;
      .ifLtN 212041 212016 .skip (.instr (.constN 212041 0))

/-- The three points of the corner. -/
def loadS : Stmt :=
  nbS ;; ldPtS 212040 212060 ;; ldPtS 212017 212063 ;; ldPtS 212041 212066

/-- **The vertex test**: flag `212043` (`1` iff the point is a vertex of `Q`), the vertex into
`212070`. -/
def vtxS : Stmt :=
  .ifLtN 212063 212000
    (block [.constN 212043 1, .copyN 212070 212064])
    (block [.constN 212056 0, .copyN 212057 212065] ;;
      tstR 0 212063 212056 212056 212044 ;;
        tstR 0 212056 212063 212063 212045 ;;
          block [.subN 212043 212000 212044, .subN 212043 212043 212045,
            .copyN 212070 212065])

/-- One direction: if the bit `b` is set, the far-end scan and the append. -/
def dirS (d b : ℕ) : Stmt :=
  .ifLtN 212001 b (.instr (.constN 212086 d) ;; farS ;; emitS) .skip

/-- **One point of the region.** -/
def ptS : Stmt :=
  loadS ;; vtxS ;; .ifLtN 212001 212043
    (cornerS ;; dirS 0 212084 ;; dirS 1 212085) .skip ;;
    .instr (.addN 212017 212017 212000)

/-- The registers `dirS` writes. -/
def Bdir (r : ℕ) : Bool := decide (r = 212086) || Bfar r || Bemit r

/-- The registers `ptS` writes. -/
def Bpt (r : ℕ) : Bool :=
  Bk r || decide (r = 212017) || decide (212036 ≤ r ∧ r ≤ 212112) || Bemit r

attribute [grind =] Bdir Bpt

theorem bpt_dir (h : Bdir q = true) : Bpt q = true := by
  grind

/-- The registers fixed during the points of a region. -/
def FixP (q : ℕ) : Prop :=
  FixB q ∨ q = 216031 ∨ q = 212033 ∨ q = 212034 ∨ q = 212015 ∨ q = 212016

attribute [grind =] FixP

theorem bdir_fix (h : FixP q) : Bdir q = false := by
  unfold FixP FixB at h
  simp only [Bdir, Bfar, Bemit, Brec, DrvD.Bapp, DrvD.BappT, DrvD.Bscan, BuildRam.Bhalf, Bk,
    Bool.or_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- The step bound of one direction. -/
def dirK (C : ℕ) : ℕ := ((visK + 2) * C + 24) * 5 + 2 * (DrvD.scanK + 2) * 5 + 60

attribute [grind =] dirK

/-- **The state at a point of region `r`**: the fixed registers, the region registers, the point
array at `PA` (above the output area), the output `T` so far. -/
structure PtSt (E : BEnv) (r PA : ℕ) (c : Config) (T : List (ℕ × (ℕ × ℕ × ℕ))) : Prop where
  wb : WordsBounded E.W c
  regs : BRegs E c
  p31 : c.nreg 216031 = E.RP r
  lp : 0 < E.K → c.nreg 212033 = E.LP r
  nR : c.nreg 212034 = E.nRg r
  pa : c.nreg 212015 = PA
  np : c.nreg 212016 = (E.pts r).length
  arr : PtArr c.nmem PA (E.pts r)
  hPA : E.B₂ + 10 * E.P.n ≤ PA
  hPAW : PA + 3 * (E.pts r).length ≤ E.W
  out : OutSt E c T

section
variable (h : PtSt E r PA c T) (hw : WordsBounded E.W c')
include h hw

/-- The state survives a change of the registers outside `FixP` and of the output area. -/
theorem PtSt.step
    (hr : agreesOn q c' c, FixP q)
    (hm : ∀ a, (a < E.B₂ ∨ E.B₂ + 10 * E.P.n ≤ a) → c'.nmem a = c.nmem a)
    (hout : OutSt E c' T') : PtSt E r PA c' T' := by
  refine ⟨hw, auto h.regs.congr, by grind [p31],
    fun hK => by grind [lp], by grind [nR],
    by grind [pa], by grind [np], fun k hk => ?_,
    h.hPA, h.hPAW, hout⟩
  have := h.arr k hk
  have hp := h.hPA
  cases hs : (E.pts r).getD k (.vtx 0) with
  | vtx i =>
    grind [PtAt]
  | onEdge e g =>
    grind [PtAt]

/-- The step bound of one point. -/
def ptK (C : ℕ) : ℕ := 2 * dirK C + 2900

attribute [grind =] ptK

/-- The state survives a register-only change outside the fixed and output registers. -/
theorem PtSt.regStep
    (hr : agreesOn q c' c, (FixP q ∨ (216020 ≤ q ∧ q ≤ 216022)))
    (hm : c'.nmem = c.nmem) : PtSt E r PA c' T := by
  refine h.step hw (by grind) (by grind) ?_
  obtain ⟨a1⟩ := h.out
  refine ⟨by grind,
    by grind,
    by grind, by grind,
    by grind, by grind,
    by grind⟩

end

/-- The registers `vtxS` writes. -/
def Bvt (r : ℕ) : Bool :=
  Bk r || decide (212043 ≤ r ∧ r ≤ 212045) || decide (r = 212056 ∨ r = 212057 ∨ r = 212070)

attribute [grind =] Bvt

section exec

variable {P : Polygon} {W : ℕ}

/-- **Loading a point.** -/
theorem ldPtS_exec (c : Config) (hw : WordsBounded W c)
    (hir : c.nreg ir = idx) (hPA : c.nreg 212015 = PA) (c0 : c.nreg 212000 = 1)
    (hpt : PtAt c.nmem (PA + 3 * idx) s) (hb : PA + 3 * idx + 2 ≤ W) (hir' : ir ≠ 212042)
    (hx : 212043 ≤ x) :
    runsEq P W (ldPtS ir x) c 8 c', c'.SymPtIn x s ∧
      FrameB (fun r => decide (r = 212042) || decide (x ≤ r ∧ r ≤ x + 2)) c c' := by
  obtain ⟨c', k, ex, hk, v0, v1, v2⟩ : runsEq P W (ldPtS ir x) c 8 c',
    c'.nreg x = c.nmem (PA + 3 * idx) ∧ c'.nreg (x + 1) = c.nmem (PA + 3 * idx + 1) ∧
      c'.nreg (x + 2) = c.nmem (PA + 3 * idx + 2) := by
    exec_block
    all_goals grind
  refine ⟨c', k, ex, hk, ?_, ?_⟩
  · cases s with
    | vtx i => exact ⟨v0.trans hpt.1, v1.trans hpt.2⟩
    | onEdge e h => exact ⟨v0.trans hpt.1, v1.trans hpt.2.1, v2.trans hpt.2.2⟩
  · refine exec_frameB ex ?_
    simp [ldPtS, block, wr, wrOK]

/-- **The neighbours.** -/
theorem nbS_exec (c : Config) (hw : WordsBounded W c) (hk : c.nreg 212017 = k)
    (hNP : c.nreg 212016 = NP) (hkN : k < NP) (c0 : c.nreg 212000 = 1) (c1 : c.nreg 212001 = 0) :
    runs P W nbS c 7 c', c'.nreg 212040 = (k + NP - 1) % NP ∧
      c'.nreg 212041 = (k + 1) % NP ∧
      FrameB (fun r => decide (r = 212040) || decide (r = 212041)) c c' := by
  have hNW := hNP ▸ hw.1 212016
  -- `k - 1`
  obtain ⟨c₁, k₁, e₁, hk₁⟩ : runs P W (.ifLtN 212001 212017
      (.instr (.subN 212040 212017 212000)) (.instr (.subN 212040 212016 212000))) c 3 c₁,
    c₁.nreg 212040 = (k + NP - 1) % NP ∧ keeps c₁ c [212040] := by
    by_cases h0 : 0 < k
    · refine ⟨_, _, auto .ifLtN_true _ (Exec.subN hw 212040 212017 212000), by omega, ?_, by grind⟩
      simp only [Machine.upd_same, hk, c0]
      rwd [show k + NP - 1 = (k - 1) + NP by omega, Nat.add_mod_right, Nat.mod_eq_of_lt]
    · refine ⟨_, _, auto .ifLtN_false _ (Exec.subN hw 212040 212016 212000), by omega, ?_, by grind⟩
      simp only [Machine.upd_same, hNP, c0]
      rwd [show k = 0 by omega, Nat.zero_add, Nat.mod_eq_of_lt]
  have k1 : c₁.nreg 212017 = k := by grind
  have n1 : c₁.nreg 212016 = NP := by grind
  have c0' : c₁.nreg 212000 = 1 := by grind
  have e₂ := auto Exec.addN (P := P) e₁.wb_right 212041 212017 212000
  set c₂ := { c₁ with nreg := upd c₁.nreg 212041 (c₁.nreg 212017 + c₁.nreg 212000) }
    with hc₂
  have v41 : c₂.nreg 212041 = k + 1 := by grind
  have n2 : c₂.nreg 212016 = NP := by grind
  by_cases h1 : k + 1 < NP
  · have ex : Exec P W nbS c c₂ (k₁ + (1 + (0 + 1))) :=
      e₁ ;; e₂ ;; auto .ifLtN_true _ (.skip e₂.wb_right)
    refine ⟨c₂, _, ex, by omega, by grind, by rw [v41, Nat.mod_eq_of_lt h1],
      exec_frameB ex (by decide)⟩
  · have ex : Exec P W nbS c _ (k₁ + (1 + (1 + 2))) :=
      e₁ ;; e₂ ;; auto .ifLtN_false _ (Exec.constN e₂.wb_right 212041 0 (Nat.zero_le _))
    refine ⟨_, _, ex, by omega, by grind, ?_, exec_frameB ex (by decide)⟩
    simp only [Machine.upd_same]
    rw [show k + 1 = NP by omega, Nat.mod_self]

/-- The registers `loadS` writes. -/
def Bld (r : ℕ) : Bool := decide (212040 ≤ r ∧ r ≤ 212042) || decide (212060 ≤ r ∧ r ≤ 212068)

attribute [grind =] Bld

set_option maxHeartbeats 2000000 in
/-- **The three points of the corner.** -/
theorem loadS_exec (c : Config) (hw : WordsBounded W c) {l : List SymPt}
    (hk : c.nreg 212017 = k) (hNP : c.nreg 212016 = l.length) (hkN : k < l.length)
    (hPA : c.nreg 212015 = PA) (hb : PA + 3 * l.length ≤ W) (harr : PtArr c.nmem PA l)
    (c0 : c.nreg 212000 = 1) (c1 : c.nreg 212001 = 0) :
    runs P W loadS c 32 c', c'.SymPtIn 212060 (l.getD ((k + l.length - 1) % l.length) (.vtx 0)) ∧
      c'.SymPtIn 212063 (l.getD k (.vtx 0)) ∧
      c'.SymPtIn 212066 (l.getD ((k + 1) % l.length) (.vtx 0)) ∧ FrameB Bld c c' := by
  obtain ⟨c₁, k₁, e₁, hk₁, v40, v41, f₁⟩ := auto nbS_exec (P := P) c
  have g₁ : keeps c₁ c [212040, 212041] := by grind
  have i1 : (k + l.length - 1) % l.length < l.length := auto Nat.mod_lt
  have i2 : (k + 1) % l.length < l.length := auto Nat.mod_lt
  obtain ⟨c₂, k₂, e₂, hk₂, s₂, f₂⟩ := auto ldPtS_exec (P := P) c₁ e₁.wb_right
    (x := 212060) v40 (by rwd [g₁, hPA])
    _ (by rw [f₁.2.2.1]; exact harr _ i1)
  have g₂ : agreesOn r c₂ c₁, r ≠ 212042 → (r < 212060 ∨ 212062 < r) := by grind
  obtain ⟨c₃, k₃, e₃, hk₃, s₃, f₃⟩ := auto ldPtS_exec (P := P) c₂ e₂.wb_right (ir := 212017)
    (x := 212063) (by rwd [g₂, g₁, hk])
    (by rwd [g₂, g₁, hPA])
    _
    (by rw [f₂.2.2.1, f₁.2.2.1]; exact harr _ hkN)
  have g₃ : agreesOn r c₃ c₂, r ≠ 212042 → (r < 212063 ∨ 212065 < r) := by grind
  obtain ⟨c₄, k₄, e₄, hk₄, s₄, f₄⟩ := auto ldPtS_exec (P := P) c₃ e₃.wb_right (ir := 212041)
    (x := 212066) (by rwd [g₃, g₂, v41])
    (by rwd [g₃, g₂,
      g₁, hPA])
    _
    (by rw [f₃.2.2.1, f₂.2.2.1, f₁.2.2.1]; exact harr _ i2)
  have hBld : ∀ {B : ℕ → Bool} {c c' : Config}, FrameB B c c' →
      (∀ r, B r = true → Bld r = true) → FrameB Bld c c' := fbMono
  refine ⟨c₄, _, e₁ ;; e₂ ;; e₃ ;; e₄, by omega, ?_, ?_, s₄, ?_⟩
  · refine symPtIn_copy s₂ ?_ ?_ ?_ <;>
      grind
  · refine symPtIn_copy s₃ ?_ ?_ ?_ <;> grind
  · refine fbTrans (hBld f₁ ?_) (fbTrans (hBld f₂ ?_) (fbTrans (hBld f₃ ?_) (hBld f₄ ?_))) <;>
      grind <;> grind <;> omega

/-- **The vertex test.** -/
theorem vtxS_exec (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (c : Config) (hw : WordsBounded W c)
 (hs : c.SymPtIn 212063 s) (hsl : s.Lt P.n) (c0 : c.nreg 212000 = 1) :
    runs P W vtxS c 500 c', FrameB Bvt c c' ∧ c'.nreg 212043 ≤ 1 ∧
      (c'.nreg 212043 = 1 → qvx P.sheared s = some (c'.nreg 212070)) ∧
      (c'.nreg 212043 = 1 ↔ (qvx P.sheared s).isSome) := by
  cases s with
  | vtx i =>
    obtain ⟨k0⟩ := hs
    obtain ⟨c', k, e, hk⟩ : runsEq P W (block [.constN 212043 1,
        .copyN 212070 212064]) c 2 c',
      c'.nreg 212043 = 1 ∧ c'.nreg 212070 = i := by
      exec_block
      all_goals grind
    have ex : Exec P W vtxS c c' _ := auto .ifLtN_true
    refine ⟨c', _, ex, by omega, auto exec_frameB, by omega, fun _ => ?_, ?_⟩
    all_goals grind [qvx]
  | onEdge e h =>
    obtain ⟨k0⟩ := hs
    obtain ⟨c₁, k₁, e₁, hk₁, v56, v57, g₁⟩ : runsEq P W (block [.constN 212056 0,
        .copyN 212057 212065]) c 2 c₁,
      c₁.nreg 212056 = 0 ∧ c₁.nreg 212057 = h ∧
        keeps c₁ c [212056, 212057] := by
      exec_block
      all_goals grind
    have hv : c₁.SymPtIn 212056 (.vtx h) := ⟨v56, v57⟩
    have hp : c₁.SymPtIn 212063 (.onEdge e h) :=
      ⟨by grind, by grind,
        by grind⟩
    have o63 : OutK 212063 := by grind
    have o56 : OutK 212056 := by grind
    obtain ⟨c₂, k₂, e₂, hk₂, f₂, b₂⟩ := tstR_exec hG hW (op := 0) (by norm_num)
      o63 o56 o56 (d := 212044) c₁ e₁.wb_right hp hv hv hsl hsl.2 hsl.2
    have hp₂ : c₂.SymPtIn 212063 (.onEdge e h) := symPtIn_copy hp (by grind) (by grind) (by grind)
    obtain ⟨c₃, k₃, e₃, hk₃⟩ := tstR_exec hG hW (op := 0) (by norm_num)
      o56 o63 o63 (d := 212045) c₂ e₂.wb_right (symPtIn_copy hv (by grind) (by grind) (by grind)) hp₂ hp₂ hsl.2 hsl hsl
    have v44 : c₃.nreg 212044 = c₂.nreg 212044 := by grind
    obtain ⟨c₄, k₄, e₄, hk₄⟩ : runsEq P W (block [.subN 212043 212000 212044,
        .subN 212043 212043 212045, .copyN 212070 212065]) c₃ 3 c₄,
      c₄.nreg 212043 = 1 - c₃.nreg 212044 - c₃.nreg 212045 ∧ c₄.nreg 212070 = h := by
      have w₃ := e₃.wb_right
      exec_block
      grind
    have ex : Exec P W vtxS c c₄ _ :=
      .ifLtN_false (by omega) (e₁ ;; e₂ ;; e₃ ;; e₄)
    have fr : FrameB Bvt c c₄ := by
      refine fbTrans (exec_frameB e₁ (by decide)) (fbTrans (fbMono f₂ fun r hr => ?_)
        (fbTrans (by grind) (exec_frameB e₄ (by decide))))
      all_goals grind
    grind [SignTest, SymPt.eval, qvx]

section
variable (hE : BGood E) (hr : r < E.K + 1)
include hE hr

/-- The direction code and the far-end scan of `dirS`. -/
theorem dirS_far (c : Config)
 (hS : PtSt E r PA c T) (hd : d ≤ 1)
    (hi : c.nreg 212070 = i) (hkd : (k, d) ∈ emIdx E.Q (E.pts r))
    (hqi : qvx E.Q ((E.pts r).getD k (.vtx 0)) = some i) :
    ∃ c₁ c₂ k₂, Exec E.P E.W (.instr (.constN 212086 d)) c c₁ 1 ∧ Exec E.P E.W farS c₁ c₂ k₂ ∧
      k₂ ≤ ((visK + 2) * E.Cm + 24) * E.nRg r + 4 ∧
      FrameB (fun q => decide (q = 212086) || Bfar q) c c₂ ∧
      c₂.nreg 212097 = farW E.li E.Q i d ∧ c₂.nreg 212086 = d ∧ i < E.P.n := by
  have hn3 := hE.hn3
  have hBW := hE.hBW
  obtain ⟨i', hi', hin, -, hdir, hES⟩ := hE.far_ok hr hkd
  rw [hqi, Option.some.injEq] at hi'
  subst hi'
  have e₁ := auto Exec.constN (P := E.P) hS.wb 212086 d
  have g₁ : ∀ q, q ≠ 212086 → (upd c.nreg 212086 d) q = c.nreg q := by grind
  have v₁ : (upd c.nreg 212086 d) 212086 = d := Machine.upd_same _ _ _
  set c₁ := { c with nreg := upd c.nreg 212086 d } with hc₁
  have R₁ : BRegs E c₁ := auto hS.regs.congr
  have hld : ∀ t, t < E.nRg r → LdOK c₁ E.P.n t (E.stF r t) (E.cntF r t) ∧
      (0 < c₁.nreg 212012 → c₁.nreg 216014 + 5 * c₁.nmem (c₁.nreg 212033 + t) + 3 ≤ E.W) ∧
      (0 < c₁.nreg 212012 → c₁.nreg 212033 + E.nRg r ≤ E.W) := fun t ht =>
    hE.ld_ok hr c₁ hS.out.low R₁.K R₁.d14 (by grind [PtSt.lp]) ht
  obtain ⟨c₂, k₂⟩ := auto farS_exec hE.hG _ _ c₁
    e₁.wb_right (stF := E.stF r) R₁.n
    (by grind [PtSt.nR])
    _ (hE.hCm r hr) _
    (fun hK => by
      rcases Nat.eq_zero_or_pos (E.nRg r) with h0 | h0
      · rw [h0, Nat.add_zero]; exact e₁.wb_right.1 _
      grind) R₁.li
    _ hin v₁ hd
    R₁.c0 R₁.c1 R₁.c2
  have hQn := hE.hQn
  obtain ⟨-, hbw⟩ := auto far_found hE.hQ hE.hDH _ hdir hES (show BestOK E.Q E.Q.n i (sgnD d) E.li (ESr E.P.n (E.stF r) (E.cntF r) (E.nRg r) 0)
      (c₂.nreg 212099) (c₂.nreg 212097) (c₂.nreg 212098) by grind)
  grind

/-- **One direction of a vertex point**: if the corner bit `b` is set, the far end is `farW`
and the record `recAt (k, d)` is appended. -/
theorem dirS_on (c : Config)
 (hS : PtSt E r PA c T)
    (_hb : c.nreg b ≤ 1) (hd : d ≤ 1)
    (hi : c.nreg 212070 = i)
    (hem : c.nreg b = 1 → (k, d) ∈ emIdx E.Q (E.pts r))
    (hqi : c.nreg b = 1 → qvx E.Q ((E.pts r).getD k (.vtx 0)) = some i)
    (hT : c.nreg b = 1 → T.length < 2 * E.P.n) (h1 : c.nreg b = 1) :
    runs E.P E.W (dirS d b) c (dirK E.Cm) c',
      PtSt E r PA c' (T ++ [(r, recAt E.li E.Q (E.pts r) (k, d))]) ∧
      FrameM Bdir c c' ∧ (∀ a, (a < E.B₂ ∨ E.B₂ + 10 * E.P.n ≤ a) → c'.nmem a = c.nmem a) := by
  have O := hS.out
  have hBW := hE.hBW
  · have hkd := hem h1
    obtain ⟨c₁, c₂, k₂, e₁, e₂, hk₂, f₂, hbw, h86, hin⟩ := dirS_far hE hr c hS hd hi hkd (hqi h1)
    have hQn := hE.hQn
    have R₂ : BRegs E c₂ := auto hS.regs.congr
    have k₂' : agreesOn q c₂ c, q ≠ 212086 → Bfar q = false := by grind
    -- the record
    have hrec : recAt E.li E.Q (E.pts r) (k, d) = vtrip E.li E.P.n i d (farW E.li E.Q i d) := by
      grind [recAt]
    have hxm : vtrip E.li E.P.n i d (farW E.li E.Q i d) ∈ E.recs r := by
      rw [← hrec]; exact List.mem_map_of_mem hkd
    obtain ⟨a1⟩ := hE.areas hr
    have hBK : E.BK = E.B₂ + 3 * (2 * E.P.n) := by unfold BEnv.BK; ring
    obtain ⟨c₃, k₃, e₃, hk₃, f₃, w₃, hm₃⟩ := auto emitS_exec (P := E.P)
      hE.hG hE.hWh c₂ e₂.wb_right (li := E.li) (i := i) (d := d) (w := farW E.li E.Q i d) (r := r)
      (K := E.K) (MD := E.MD) (H := E.H) (A₀ := E.B₂) (B₂ := E.B₂) (Kmax := 2 * E.P.n)
      (m₀ := E.m₀) (N := E.N) (T := T)
      _ hin
      h86 hd hbw R₂.li R₂.n R₂.K R₂.c0 R₂.c1 R₂.d02 R₂.d03
      R₂.d05 R₂.d14 R₂.d16 R₂.d17
      (by rwd [k₂', hS.p31]; rfl) R₂.md
      (by rwd [k₂']; exact O.cnt)
      (by rwd [k₂']; exact O.dst)
      (by rwd [k₂', O.dstB, hBK])
      (fun a ha => by
        rw [f₂.2.2.1]; exact O.low a ha) le_rfl (hT h1) _ _
      (by have := hE.LP_lt hr; unfold BEnv.LP at this; omega)
      (by rw [f₂.2.2.1]; exact O.list) (fun hK => by rw [f₂.2.2.1, ← hBK]; exact O.bk hK)
      (fun hK q hq => by rw [f₂.2.2.1, ← hBK]; exact O.bk0 hK q hq) (hE.nA_eq hr)
      (fun hK m hm hmW s hs => auto hE.scan_ok)
      fun hK s hs => auto hE.hex_ok
    have ha5 := hE.arcs_le5 hr
    have FM : FrameM Bdir c c₃ :=
      (by grind)
    have hmem : ∀ a, (a < E.B₂ ∨ E.B₂ + 10 * E.P.n ≤ a) → c₃.nmem a = c.nmem a := by grind
    refine ⟨c₃, _, by
        have := Exec.ifLtN_true (b := b) (e := .skip)
          (by rw [hS.regs.c1, h1]; omega) (e₁ ;; e₂ ;; e₃)
        exact this, ?_, ?_, FM, hmem⟩
    · have m1 := Nat.mul_le_mul_left ((visK + 2) * E.Cm + 24) (hE.nRg_le5 hr)
      grind
    · refine hS.step w₃ (fun q hq => ?_) hmem ⟨?_, ?_, ?_, ?_, fun hK => ?_, fun hK => ?_, fun a ha => ?_⟩
      · grind [bdir_fix]
      · grind
      · grind
      · grind
      · grind
      · rw [hrec, hBK]; grind
      · intro q hq; rw [hBK]; grind
      · rw [hmem a (Or.inl ha)]; exact O.low a ha

/-- **One direction of a vertex point**: if the corner bit `b` is set, the far end is `farW`
and the record `recAt (k, d)` is appended. -/
theorem dirS_exec (c : Config)
 (hS : PtSt E r PA c T)
    (hb : c.nreg b ≤ 1) (hd : d ≤ 1)
    (hi : c.nreg 212070 = i)
    (hem : c.nreg b = 1 → (k, d) ∈ emIdx E.Q (E.pts r))
    (hqi : c.nreg b = 1 → qvx E.Q ((E.pts r).getD k (.vtx 0)) = some i)
    (hT : c.nreg b = 1 → T.length < 2 * E.P.n) :
    runs E.P E.W (dirS d b) c (dirK E.Cm) c',
      PtSt E r PA c' (T ++ if c.nreg b = 1 then [(r, recAt E.li E.Q (E.pts r) (k, d))] else []) ∧
      FrameM Bdir c c' ∧ (∀ a, (a < E.B₂ ∨ E.B₂ + 10 * E.P.n ≤ a) → c'.nmem a = c.nmem a) := by
  by_cases h1 : c.nreg b = 1
  · grind [dirS_on]
  · have h0 : c.nreg b = 0 := by omega
    rw [ite_eq_right h1, List.append_nil]
    have ex : Exec E.P E.W (dirS d b) c c 2 :=
      auto .ifLtN_false _ (.skip hS.wb)
    grind

set_option maxHeartbeats 8000000 in
/-- **One point of a region**: its records `ptRecs k` are appended. -/
theorem ptS_exec (c : Config)
 (hS : PtSt E r PA c T) (hk : c.nreg 212017 = k)
    (hkn : k < (E.pts r).length)
    (hT : T.length + (ptRecs E.li E.Q (E.pts r) k).length ≤ 2 * E.P.n) :
    runs E.P E.W ptS c (ptK E.Cm) c',
      PtSt E r PA c' (T ++ (ptRecs E.li E.Q (E.pts r) k).map fun x => (r, x)) ∧
      c'.nreg 212017 = k + 1 ∧ FrameM Bpt c c' ∧
      (∀ a, (a < E.B₂ ∨ E.B₂ + 10 * E.P.n ≤ a) → c'.nmem a = c.nmem a) := by
  have hW3 : E.P.n + 3 ≤ E.W := by have := hE.hWh; grind
  set l := E.pts r with hl
  have hlt : ∀ s ∈ l, s.Lt E.P.n := by rw [← hE.hQn]; exact hE.pts_lt hr
  have hgetD : ∀ j, j < l.length → (l.getD j (.vtx 0)).Lt E.P.n := by grind
  have hpos : 0 < l.length := by omega
  -- 1. the three points
  obtain ⟨c₁, k₁, e₁, hk₁, sa, sv, sb, f₁⟩ := loadS_exec (P := E.P) c hS.wb hk hS.np hkn hS.pa
    hS.hPAW hS.arr hS.regs.c0 hS.regs.c1
  have S₁ := auto hS.regStep e₁.wb_right _
    f₁.2.2.1
  -- 2. the vertex test
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, hb₂, hq₂, hs₂⟩ := vtxS_exec hE.hG hW3 c₁ e₁.wb_right sv
    (hgetD k hkn) S₁.regs.c0
  have S₂ := S₁.regStep e₂.wb_right (fun q hq =>
      f₂.1 q (by unfold FixP FixB at hq; simp only [Bvt, Bk, Bool.or_eq_false_iff,
        decide_eq_false_iff_not]; omega)) f₂.2.2.1
  have keep₂ : agreesOn q c₂ c₁, 212060 ≤ q → q ≤ 212068 := by grind
  set C : Prop := (qvx E.Q (l.getD k (.vtx 0))).isSome = true with hC
  -- the records of the point
  have hrecs : ∀ (b0 b1 : Prop) [Decidable b0] [Decidable b1],
      (b0 ↔ C ∧ emitAt E.Q l k 0) → (b1 ↔ C ∧ emitAt E.Q l k 1) →
      (ptRecs E.li E.Q l k).map (fun x => (r, x)) =
        (if b0 then [(r, recAt E.li E.Q l (k, 0))] else []) ++
          (if b1 then [(r, recAt E.li E.Q l (k, 1))] else []) := by
    grind [emAt_eq, ptRecs]
  have FM₂ : FrameM Bpt c₁ c₂ := auto (FrameB.toM f₂).mono
  have hk₂ : c₂.nreg 212017 = k := by grind
  have c1₂ : c₂.nreg 212001 = 0 := S₂.regs.c1
  have c0₂ : c₂.nreg 212000 = 1 := S₂.regs.c0
  by_cases hf : c₂.nreg 212043 = 1
  · have hqv := hq₂ hf
    set i := c₂.nreg 212070 with hi
    obtain ⟨c₃, k₃, e₃, hk₃, f₃, b84, b85⟩ := cornerS_exec (P := E.P) hE.hG hW3 c₂ e₂.wb_right
      (auto symPtIn_copy sa (auto keep₂)) (auto symPtIn_copy sv (auto keep₂)) (auto symPtIn_copy sb (auto keep₂)) (hgetD _ (Nat.mod_lt _ hpos)) (hgetD _ hkn) (hgetD _ (Nat.mod_lt _ hpos)) c0₂ c1₂
    have e0 : emitAt E.Q l k 0 ↔ c₃.nreg 212084 = 1 := by
      grind [emitAt, sgnD]
    have e1 : emitAt E.Q l k 1 ↔ c₃.nreg 212085 = 1 := by
      grind [emitAt, sgnD]
    have hL := (show ∀ (b0 b1 : Prop) [Decidable b0] [Decidable b1],
      (b0 ↔ C ∧ emitAt E.Q l k 0) → (b1 ↔ C ∧ emitAt E.Q l k 1) →
      (ptRecs E.li E.Q l k).length = (if b0 then 1 else 0) + (if b1 then 1 else 0) by
        intro b0 b1 _ _ h0 h1
        have := congrArg List.length (hrecs b0 b1 h0 h1)
        rw [List.length_map] at this
        rw [this, List.length_append]
        split_ifs <;> rfl) (c₃.nreg 212084 = 1) (c₃.nreg 212085 = 1)
      (by grind) (by grind)
    -- direction `+1`
    obtain ⟨c₄, k₄, e₄, hk₄, S₄, F₄, M₄⟩ := auto dirS_exec hE hr c₃ (S₂.regStep e₃.wb_right (fun q hq => f₃.1 q (by
        unfold FixP FixB at hq; simp only [Bcor, Bk, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        omega)) f₃.2.2.1) (k := k) (d := 0) (b := 212084)
      (i := i) b84 _ (auto f₃.1) (fun h => auto mem_emIdx.2)
      fun _ => hqv
    have b85' : c₄.nreg 212085 = c₃.nreg 212085 := F₄.1 _ (by decide)
    obtain ⟨c₅, k₅, e₅, hk₅, S₅, F₅, M₅⟩ := auto dirS_exec hE hr c₄ S₄ (k := k) (d := 1) (b := 212085)
      (i := i) _ _ (by rw [F₄.1 _ (by decide), auto f₃.1])
      (fun h => auto mem_emIdx.2)
      (fun _ => hqv) fun h => by
        grind
    -- the counter
    have k₅' : c₅.nreg 212017 = k := by rw [F₅.1 _ (by decide), F₄.1 _ (by decide), show c₃.nreg 212017 = k by rw [auto f₃.1, hk₂]]
    have c0₅ : c₅.nreg 212000 = 1 := S₅.regs.c0
    have hkW : k + 1 ≤ E.W := by
      have h1 : PA + 3 * l.length ≤ E.W := hS.hPAW; omega
    have e₆ := auto Exec.addN (P := E.P) S₅.wb 212017 212017 212000
    have f₆ : FrameB (fun q => decide (q = 212017)) c₅ _ := exec_frameB e₆ (by decide)
    refine ⟨_, _, e₁ ;; e₂ ;; auto .ifLtN_true _ (e₃ ;; e₄ ;; e₅) ;; e₆, ?_, ?_, ?_, ?_, fun a ha => ?_⟩
    · grind
    · rw [show T ++ (ptRecs E.li E.Q l k).map (fun x => (r, x)) =
        (T ++ if c₃.nreg 212084 = 1 then [(r, recAt E.li E.Q l (k, 0))] else []) ++
          (if c₄.nreg 212085 = 1 then [(r, recAt E.li E.Q l (k, 1))] else []) by
          rw [List.append_assoc, auto hrecs (c₃.nreg 212084 = 1) (c₄.nreg 212085 = 1)]]
      refine S₅.regStep e₆.wb_right (fun q hq => f₆.1 q ?_) f₆.2.2.1
      rcases hq with hq | hq
      · unfold FixP FixB at hq; simp only [decide_eq_false_iff_not]; omega
      grind
    · grind
    · refine ((FrameB.toM f₁).mono (by grind)).trans (FM₂.trans (((FrameB.toM f₃).mono (by grind)).trans ((F₄.mono fun q hq => bpt_dir hq).trans
        ((F₅.mono fun q hq => bpt_dir hq).trans ((FrameB.toM f₆).mono fun q hq => ?_)))))
      grind
    grind
  · -- not a vertex: no records
    have hf' : c₂.nreg 212043 = 0 := by omega
    have e₆ := Exec.addN (P := E.P) e₂.wb_right 212017 212017 212000 (by rw [hk₂, c0₂]; have h1 : PA + 3 * l.length ≤ E.W := hS.hPAW; omega)
    have f₆ : FrameB (fun q => decide (q = 212017)) c₂ _ := exec_frameB e₆ (by decide)
    have ex : Exec E.P E.W ptS c _ (k₁ + (k₂ + (2 + 1))) :=
      e₁ ;; e₂ ;; auto .ifLtN_false _ (.skip e₂.wb_right) ;; e₆
    refine ⟨_, _, ex, ?_, ?_, ?_, ?_, by grind⟩
    · grind
    · rw [show (ptRecs E.li E.Q l k).map (fun x => (r, x)) = [] by
          rw [auto hrecs False False]
          simp, List.append_nil]
      refine S₂.regStep e₆.wb_right (fun q hq => f₆.1 q ?_) f₆.2.2.1
      rcases hq with hq | hq
      · simp only [decide_eq_false_iff_not]; grind
      grind
    all_goals grind
