module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SignKernel
public import Chazelle.Core.NFKey
public import Chazelle.Core.NFSearch

/-!
# Comparing walk keys on the RAM (WP-C, target 1)

Double identification (`LocateSpec`) searches the arc-sequence table of a normal form for the
query position `x`: the monotone predicate is "the start `s` of the arc lies before `x`",

* `key s < key x` if `x` has height code `0` (a vertex of the walk), and
* `key s ≤ key x` otherwise (`KeyPred`).

Both reduce to comparisons of edge indices and at most **one height test** of two vertices of
`Q = Qof P`, provided both positions lie on the walk proper (`ProperPos`: parameter in `[0, 1)`,
height code at most `n`) and the **direction code** of the query edge (`dirCode`: `1` upward, `2`
downward, `0` horizontal) is known (`keyDec_iff`, from `NFKey.key_lt_key_iff_of_same_edge`).  The
direction is computed once per query (it needs the walk vertices, see `NFLocate`), so each
comparison costs a constant.

## The comparison procedure `keyCmp`

Registers read (band `bSign`, above the part `10000 … 10499` that the sign kernel writes):
`10500` the query edge, `10501` the query height code, `10502` the direction code, `10503` the
base `AB` of the arc area of the normal form, `10504` the number `A` of arcs.  The item (an arc
index `j`) is in `lr 100`; the answer goes to `lr 102`.  It loads the start of arc `j` (words
`AB + 5 j + 1`, `AB + 5 j + 2`) and runs the sign kernel `SignK.signProg` (test `1`) on the two
height vertices when needed.  Written registers: `lr 101`, `lr 102` and `10000 … 10499`
(`Bcmp`); no memory.

Main result: `keyCmp_predOK`, the contract `SearchR.PredOK` of the binary search, with the
invariant `CmpJ` (stable under the search, `cmpJ_stable`) and the predicate `cmpPr`.
-/

namespace Chazelle.Core.WalkKey

open Machine Machine.Stmt Programs SignK SearchR

@[expose] public section

/-! ## The sign kernel with an explicit write set -/

variable {P Q : Polygon} {W n k : ℕ} {M : Model} {x s s' : WPos}

/-- The registers written by the sign kernel: `10000 … 10499`. -/
def Bk (r : ℕ) : Bool := decide (10000 ≤ r ∧ r < 10500)

attribute [grind =] Bk

/-- **The sign kernel** as an execution lemma with the explicit frame `Bk` (no allocator, no
memory): three symbolic points in `10000 …`, `10003 …`, `10006 …`, the test in `10009`, the
answer bit in `10010`. -/
theorem sig_exec (c : Config) (hw : WordsBounded W c) (hG : P.GoodEnv)
    (hW : P.n + 3 ≤ W) (hop : c.nreg 10009 ≤ 3) {s₁ s₂ s₃ : SymPt} (hl₁ : s₁.Lt P.n)
    (hl₂ : s₂.Lt P.n) (hl₃ : s₃.Lt P.n) (hi₁ : c.SymPtIn 10000 s₁) (hi₂ : c.SymPtIn 10003 s₂)
    (hi₃ : c.SymPtIn 10006 s₃) :
    runs P W signProg c 230 c', FrameB Bk c c' ∧ c'.nreg 10010 ≤ 1 ∧
      (c'.nreg 10010 = 1 ↔
        SignTest (c.nreg 10009) (s₁.eval P.sheared) (s₂.eval P.sheared) (s₃.eval P.sheared)) := by
  have hW' : P.n ≤ W := by omega
  obtain ⟨c1, k1, e1, hk1, p1n, p11, p12, p13, p1z⟩ := prelude_spec c hw hW
  have f1 := auto exec_frameB e1 (B := Bpre)
  obtain ⟨c2, k2, e2, hk2, hr1⟩ := auto loadPt_spec 10000 10100 _ c1 e1.wb_right
    p1n p11 p1z hW' s₁ hl₁
    (auto symPtIn_of_eq)
  have f2 := auto exec_frameB e2 (B := Bload 10100)
  obtain ⟨c3, k3, e3, hk3, hr2⟩ := auto loadPt_spec 10003 10110 _ c2
    e2.wb_right _ _
    _ hW' s₂ hl₂
    (auto symPtIn_of_eq)
  have f3 := auto exec_frameB e3 (B := Bload 10110)
  obtain ⟨c4, k4, e4, hk4, hr3⟩ := auto loadPt_spec 10006 10120 _ c3
    e3.wb_right _
    _
    _ hW' s₃ hl₃
    (auto symPtIn_of_eq)
  have f4 := auto exec_frameB e4 (B := Bload 10120)
  obtain ⟨c5, k5, e5, hk5, hx, hy, hd⟩ := polyStmt_spec (P := P) c4 e4.wb_right
    (auto repAt_of_eq)
    (auto repAt_of_eq) hr3
  have f5 := auto exec_frameB e5 (B := Bpoly)
  have z5 : c5.rreg 10020 = 0 := by grind
  obtain ⟨c6, k6, e6, hk6, hsel⟩ := auto selStmt_spec (P := P) c5 e5.wb_right
  have f6 := auto exec_frameB e6 (B := Bsel)
  obtain ⟨c7, k7, e7, hk7, hb1, hb2, hpos, hzero⟩ :=
    auto lexStmt_spec (P := P) 10020 10410 10411 _ _
      [10400, 10401, 10402, 10403, 10404] c6 e6.wb_right
  have f7 := auto exec_frameB e7 (B := Blex)
  obtain ⟨c8, k8, e8, hk8, hf1, hf2⟩ := auto finStmt_spec (P := P) c7 e7.wb_right
  rw [show c7.nreg 10009 = c.nreg 10009 by grind] at hf1 hf2
  rw [hsel, show c5.nreg 10009 = c.nreg 10009 by grind] at hpos hzero
  have ex := e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq e8))))))
  refine ⟨c8, _, ex, by grind, exec_frameB ex (by decide), ?_, ?_⟩
  · omega
  · have hm := signTest_iff_lex P hG.2 s₁ s₂ s₃ hl₁ hl₂ hl₃ (c.nreg 10009)
    by_cases h : c.nreg 10009 < 3
    all_goals grind

/-! ## The mathematics of the comparison -/

/-- **The direction code** of walk edge `e`: `1` upward, `2` downward, `0` horizontal. -/
noncomputable def dirCode (M : Model) (e : ℕ) : ℕ :=
  if (M.wa e).2 < (M.wb e).2 then 1 else if (M.wb e).2 < (M.wa e).2 then 2 else 0

/-- **The search predicate** for the query `x`: the position `s` lies strictly before `x` (if `x`
has height code `0`) or not after `x` (otherwise). -/
def KeyPred (M : Model) (Q : Polygon) (x s : WPos) : Prop :=
  if x.hgt = 0 then M.key Q s < M.key Q x else M.key Q s ≤ M.key Q x

/-- The predicate is monotone in the key of `s`. -/
theorem KeyPred.mono (h : KeyPred M Q x s)
    (hle : M.key Q s' ≤ M.key Q s) : KeyPred M Q x s' := by
  grind [KeyPred]

/-- **The decision computed by the machine**, for any positions (the guard `n < s.hgt` keeps
the sign kernel in range). -/
noncomputable def keyDec (Q : Polygon) (n : ℕ) (x : WPos) (d : ℕ) (s : WPos) : Bool :=
  if s.edge < x.edge then true
  else if x.edge < s.edge then false
  else if x.hgt < 1 then false
  else if d < 1 then true
  else if s.hgt < 1 then true
  else if n < s.hgt then false
  else if d < 2 then !decide ((Q.vtx (x.hgt - 1)).2 < (Q.vtx (s.hgt - 1)).2)
  else !decide ((Q.vtx (s.hgt - 1)).2 < (Q.vtx (x.hgt - 1)).2)

attribute [grind =] keyDec

/-- The height of a position with a nonzero code. -/
theorem hgtY_of_pos (h : 1 ≤ x.hgt) :
    M.hgtY Q x = (Q.vtx (x.hgt - 1)).2 := by
  grind [Model.hgtY]

/-- A position with code `0` has parameter `0`. -/
theorem param_of_code_zero (h : x.hgt = 0) :
    M.param Q x = 0 := by
  grind [Model.param]

/-- **The machine decision is the search predicate** for positions of the walk proper, with the
direction code of the query edge. -/
theorem keyDec_iff (hx : M.ProperPos Q n x)
    (hs : M.ProperPos Q n s) :
    keyDec Q n x (dirCode M x.edge) s = true ↔ KeyPred M Q x s := by
  obtain ⟨hx0, hx1, -⟩ := hx
  obtain ⟨hs0⟩ := hs
  have kx : M.key Q x = x.edge + M.param Q x := rfl
  have ks : M.key Q s = s.edge + M.param Q s := rfl
  unfold keyDec KeyPred
  by_cases h1 : s.edge < x.edge
  · have : (s.edge : ℝ) + 1 ≤ x.edge := by exact_mod_cast h1
    grind
  rw [ite_eq_right h1]
  by_cases h2 : x.edge < s.edge
  · have : (x.edge : ℝ) + 1 ≤ s.edge := by exact_mod_cast h2
    grind
  rw [ite_eq_right h2]
  have he : s.edge = x.edge := by omega
  by_cases h3 : x.hgt < 1
  · grind [param_of_code_zero]
  rw [ite_eq_right h3, ite_eq_right (by omega : ¬ x.hgt = 0)]
  by_cases h4 : dirCode M x.edge < 1
  · rw [ite_eq_left h4]
    simp only [true_iff]
    have hh : (M.wa x.edge).2 = (M.wb x.edge).2 := by
      unfold dirCode at h4
      grind
    have e2 := Model.key_eq_of_horizontal (Q := Q) (by rw [he]; omega)
    grind
  rw [ite_eq_right h4]
  by_cases h5 : s.hgt < 1
  · grind [param_of_code_zero]
  rw [ite_eq_right h5, ite_eq_right (by omega : ¬ n < s.hgt)]
  have hlt := Model.key_lt_key_iff_of_same_edge (M := M) (Q := Q) he.symm (by
      intro hh
      unfold dirCode at h4
      grind)
  grind [dirCode, hgtY_of_pos]

/-! ## The comparison procedure -/

/-- The height test: `vtx (x.hgt - 1)` against `vtx (s.hgt - 1)` (upward edge) or the reverse
(downward edge), test `1` (ordinate order); the answer is `1 - bit`. -/
def kerPart : Stmt :=
  block [.constN 10013 2, .constN 10000 0, .constN 10003 0, .constN 10006 0,
      .constN 10009 1, .subN 10015 10501 50102, .subN 10016 10012 50102, .copyN 10007 10015] ;;
    .ifLtN 10502 10013 (block [.copyN 10001 10015, .copyN 10004 10016])
        (block [.copyN 10001 10016, .copyN 10004 10015]) ;;
      signProg ;; .instr (.subN 50102 50102 10010)

/-- The decision on a loaded start position (`10011`: edge, `10012`: code); `lr 102` holds `1`
on entry. -/
def cmpPos : Stmt :=
  .ifLtN 10011 10500 .skip
    (.ifLtN 10500 10011 (.instr (.constN 50102 0))
      (.ifLtN 10501 50102 (.instr (.constN 50102 0))
        (.ifLtN 10502 50102 .skip
          (.ifLtN 10012 50102 .skip
            (.instr (.inputSize 10014) ;;
              .ifLtN 10014 10012 (.instr (.constN 50102 0)) kerPart)))))

/-- Load the start of arc `lr 100` from the arc area at `10503`. -/
def loadPos : Stmt := block [.addN 50101 50100 50100, .addN 50101 50101 50101,
  .addN 50101 50101 50100, .addN 50101 50101 10503, .addN 50101 50101 50102, .loadN 10011 50101,
  .addN 50101 50101 50102, .loadN 10012 50101]

/-- **The comparison procedure** (answer `0` for items out of range). -/
def keyCmp : Stmt :=
  .instr (.constN 50102 1) ;;
    .ifLtN 50100 10504 (loadPos ;; cmpPos) (.instr (.constN 50102 0))

/-- The instruction writes a real register only if it is accepted by `B` (natural registers
are unrestricted), and is not a store, an `emit` or a control instruction. -/
def wrROK (B : ℕ → Bool) : Instr → Bool
  | .inputSize _ | .constN _ _ | .copyN _ _ | .addN _ _ _ | .subN _ _ _ | .loadN _ _ => true
  | .constR r _ | .copyR r _ | .addR r _ _ | .subR r _ _ | .mulR r _ _ | .divR r _ _ => B r
  | .loadR r _ | .readX r _ | .readY r _ => B r
  | _ => false

/-- Every instruction of the statement satisfies `wrROK B`. -/
def wrR (B : ℕ → Bool) : Stmt → Bool
  | .skip => true
  | .instr i => wrROK B i
  | .seq s t => wrR B s && wrR B t
  | .ifLtN _ _ t e => wrR B t && wrR B e
  | .ifLtR _ _ t e => wrR B t && wrR B e
  | .whileLtN _ _ b => wrR B b
  | .whileLtR _ _ b => wrR B b

/-- **Real-register frame**: a statement whose real writes are accepted by `B` changes no other
real register. -/
theorem exec_rframe {B : ℕ → Bool} {s : Stmt} {c c' : Config}
    (h : Exec P W s c c' k) (hs : wrR B s = true) : ∀ r, B r = false → c'.rreg r = c.rreg r := by
  induction h with
  | skip _ => grind
  | @instr ins c c' _ he _ _ =>
    simp only [wrR] at hs
    cases ins <;> simp only [wrROK, Bool.false_eq_true] at hs <;>
      simp only [Instr.effect, Option.some.injEq] at he <;>
      (try split at he) <;> (try simp only [Option.some.injEq, reduceCtorEq] at he) <;> subst he <;>
      intro j hj <;>
      first_rfl
  | seq _ _ ih₁ ih₂ =>
    grind [wrR]
  | ifLtN_true _ _ ih =>
    grind [wrR]
  | ifLtN_false _ _ ih =>
    grind [wrR]
  | ifLtR_true _ _ ih =>
    grind [wrR]
  | ifLtR_false _ _ ih =>
    grind [wrR]
  | whileLtN_false _ _ => grind
  | whileLtN_true _ _ _ ih₁ ih₂ => exact fun r hr => (ih₂ hs r hr).trans (ih₁ hs r hr)
  | whileLtR_false _ _ => grind
  | whileLtR_true _ _ _ ih₁ ih₂ => exact fun r hr => (ih₂ hs r hr).trans (ih₁ hs r hr)

theorem wrR_keyCmp : wrR Bk keyCmp = true := by decide

/-- The registers written by `keyCmp`. -/
def Bcmp (r : ℕ) : Bool := decide (r = 50101) || decide (r = 50102) || Bk r

attribute [grind =] Bcmp

theorem wr_keyCmp : wr Bcmp keyCmp = true := by decide

section
variable (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (c : Config) (hw : WordsBounded W c)
include hG hW hw

/-- The kernel part answers the height test. -/
theorem kerPart_exec
    (h1 : c.nreg 50102 = 1) (hx1 : 1 ≤ c.nreg 10501)
    (hxn : c.nreg 10501 ≤ P.n) (hs1 : 1 ≤ c.nreg 10012) (hsn : c.nreg 10012 ≤ P.n) :
    runs P W kerPart c 245 c', c'.nreg 50102 = (if (if c.nreg 10502 < 2 then
          !decide ((P.sheared.vtx (c.nreg 10501 - 1)).2 < (P.sheared.vtx (c.nreg 10012 - 1)).2)
        else !decide ((P.sheared.vtx (c.nreg 10012 - 1)).2 < (P.sheared.vtx (c.nreg 10501 - 1)).2))
        then 1 else 0) := by
  obtain ⟨c₁, k₁, e₁, hk₁, q⟩ : runsEq P W (block [.constN 10013 2, .constN 10000 0,
      .constN 10003 0, .constN 10006 0, .constN 10009 1, .subN 10015 10501 50102,
      .subN 10016 10012 50102, .copyN 10007 10015]) c 8 c₁,
    (c₁.nreg 10013 = 2 ∧ c₁.nreg 10000 = 0 ∧ c₁.nreg 10003 = 0 ∧ c₁.nreg 10006 = 0 ∧
        c₁.nreg 10009 = 1 ∧ c₁.nreg 10015 = c.nreg 10501 - 1 ∧
        c₁.nreg 10016 = c.nreg 10012 - 1 ∧ c₁.nreg 10007 = c.nreg 10501 - 1 ∧
        c₁.nreg 50102 = 1 ∧ c₁.nreg 10502 = c.nreg 10502) := by
    exec_block
    all_goals grind
  obtain ⟨q13⟩ := q
  have w₁ := e₁.wb_right
  -- the two orders
  obtain ⟨c₂, k₂, e₂, hk₂, a₁, a₄, r₂⟩ : runs P W (.ifLtN 10502 10013
      (block [.copyN 10001 10015, .copyN 10004 10016])
      (block [.copyN 10001 10016, .copyN 10004 10015])) c₁ 4 c₂,
    c₂.nreg 10001 = (if c.nreg 10502 < 2 then c.nreg 10501 - 1 else c.nreg 10012 - 1) ∧
      c₂.nreg 10004 = (if c.nreg 10502 < 2 then c.nreg 10012 - 1 else c.nreg 10501 - 1) ∧
      keeps c₂ c₁ [10001, 10004] := by
    by_cases hd : c.nreg 10502 < 2
    · refine_spec_ifLtN_true
      grind
    · refine_spec_ifLtN_false_2
      grind
  set a := (if c.nreg 10502 < 2 then c.nreg 10501 - 1 else c.nreg 10012 - 1) with ha
  set b := (if c.nreg 10502 < 2 then c.nreg 10012 - 1 else c.nreg 10501 - 1) with hb
  obtain ⟨c₃, k₃, e₃, hk₃, f₃, bit₃, sig₃⟩ := auto sig_exec c₂ e₂.wb_right hG hW
    (s₁ := .vtx a) (s₂ := .vtx b) (s₃ := .vtx (c.nreg 10501 - 1))
    _ (show a < P.n by grind) (show b < P.n by grind) (show c.nreg 10501 - 1 < P.n by omega)
    ⟨by grind, a₁⟩ ⟨by grind, a₄⟩
    ⟨by grind, by grind⟩
  have w₃ := e₃.wb_right
  have n102 : c₃.nreg 50102 = 1 := by
    grind
  rw [show c₂.nreg 10009 = 1 by grind] at sig₃
  refine ⟨_, _, e₁ ;; e₂ ;; e₃ ;; Exec.subN w₃ 50102 50102 10010, by omega, ?_⟩
  grind [SignTest, SymPt.eval]

/-- The decision on a loaded position. -/
theorem cmpPos_exec
    (h1 : c.nreg 50102 = 1) (hxn : c.nreg 10501 ≤ P.n) :
    runs P W cmpPos c 260 c',
      c'.nreg 50102 = (if keyDec P.sheared P.n ⟨c.nreg 10500, c.nreg 10501⟩ (c.nreg 10502)
        ⟨c.nreg 10011, c.nreg 10012⟩ then 1 else 0) := by
  unfold cmpPos keyDec
  simp only
  by_cases t1 : c.nreg 10011 < c.nreg 10500
  · exact spec_ifLtN_true t1 (auto spec_skip)
  rw [ite_eq_right t1]
  refine spec_ifLtN_false t1 ?_
  by_cases t2 : c.nreg 10500 < c.nreg 10011
  · rw [ite_eq_left t2]
    refine spec_ifLtN_true t2 (spec_instr (auto Exec.constN) fun _ => ?_)
    grind
  rw [ite_eq_right t2]
  refine spec_ifLtN_false t2 ?_
  by_cases t3 : c.nreg 10501 < 1
  · rw [ite_eq_left t3]
    refine spec_ifLtN_true (by omega)
      (spec_instr (auto Exec.constN) fun _ => ?_)
    grind
  rw [ite_eq_right t3]
  refine spec_ifLtN_false (by omega) ?_
  by_cases t4 : c.nreg 10502 < 1
  · exact auto spec_ifLtN_true _ (auto spec_skip)
  rw [ite_eq_right t4]
  refine spec_ifLtN_false (by omega) ?_
  by_cases t5 : c.nreg 10012 < 1
  · exact auto spec_ifLtN_true _ (auto spec_skip)
  rw [ite_eq_right t5]
  refine spec_ifLtN_false (by omega) ?_
  have hn : P.n ≤ W := by omega
  refine spec_seq ⟨_, _, Exec.inputSize hw 10014 hn, ?_⟩
  have w₁ := WordsBounded.upd_nreg hw hn c.pc (r := 10014)
  by_cases t6 : P.n < c.nreg 10012
  · rw [ite_eq_left t6]
    refine spec_ifLtN_true (by grind)
      (spec_instr (auto Exec.constN) fun _ => ?_)
    grind
  rw [ite_eq_right t6]
  refine spec_ifLtN_false (by grind) ?_
  obtain ⟨c'⟩ := auto kerPart_exec
  grind

/-- **The comparison procedure** computes the bit of `cmpPrC`: the decision on the start of arc
`lr 100` (`0` out of range). -/
theorem keyCmp_exec
    (hxn : c.nreg 10501 ≤ P.n)
    (hAB : c.nreg 10503 + 5 * c.nreg 10504 ≤ W) :
    runs P W keyCmp c 275 c', c'.nreg 50102 = (if (if c.nreg 50100 < c.nreg 10504 then
        keyDec P.sheared P.n ⟨c.nreg 10500, c.nreg 10501⟩ (c.nreg 10502)
          ⟨c.nmem (c.nreg 10503 + 5 * c.nreg 50100 + 1),
            c.nmem (c.nreg 10503 + 5 * c.nreg 50100 + 2)⟩ else false) then 1 else 0) := by
  have w₀ := WordsBounded.upd_nreg hw (show 1 ≤ W by omega) c.pc (r := 50102)
  refine spec_seq ⟨_, _, auto Exec.constN hw 50102 1, ?_⟩
  by_cases hj : c.nreg 50100 < c.nreg 10504
  · rw [ite_eq_left hj]
    refine spec_ifLtN_true (by grind) ?_
    obtain ⟨c₁, k₁, e₁, hk₁, q⟩ : ∃ c₁ k₁, Exec P W loadPos
        { c with nreg := upd c.nreg 50102 1 } c₁ k₁ ∧ k₁ = 8 ∧
        (c₁.nreg 10011 = c.nmem (c.nreg 10503 + 5 * c.nreg 50100 + 1) ∧
          c₁.nreg 10012 = c.nmem (c.nreg 10503 + 5 * c.nreg 50100 + 2) ∧
          c₁.nreg 50102 = 1 ∧ c₁.nreg 10500 = c.nreg 10500 ∧ c₁.nreg 10501 = c.nreg 10501 ∧
          c₁.nreg 10502 = c.nreg 10502) := by
      exec_block <;> grind
    obtain ⟨q11, q12, q102, q500⟩ := q
    obtain ⟨c₂, k₂, e₂, hk₂⟩ := auto cmpPos_exec hG hW c₁ e₁.wb_right
    refine ⟨c₂, k₁ + k₂, e₁ ;; e₂, by omega, ?_⟩
    grind
  · rw [ite_eq_right hj]
    refine spec_ifLtN_false (by grind)
      (spec_instr (auto Exec.constN) fun _ => ?_)
    grind

end

/-! ## The contract of the search -/

/-- **The invariant of the search** for the query `x`, direction code `d`, arc area `AB` with
`A` arcs, memory `m₀` below `A₀`; register `10505` carries a value `SB` across the search. -/
def CmpJ (x : WPos) (d AB A SB A₀ : ℕ) (m₀ : ℕ → ℕ) (c : Config) : Prop :=
  c.nreg 10500 = x.edge ∧ c.nreg 10501 = x.hgt ∧ c.nreg 10502 = d ∧ c.nreg 10503 = AB ∧
    c.nreg 10504 = A ∧ c.nreg 10505 = SB ∧ ∀ a, a < A₀ → c.nmem a = m₀ a

/-- **The predicate of the search**: the machine decision on the start of arc `j`. -/
noncomputable def cmpPr (P : Polygon) (x : WPos) (d AB A : ℕ) (m₀ : ℕ → ℕ) (j : ℕ) : Bool :=
  if j < A then keyDec P.sheared P.n x d ⟨m₀ (AB + 5 * j + 1), m₀ (AB + 5 * j + 2)⟩ else false

attribute [grind =] cmpPr

/-- The invariant is insensitive to the writes of the search. -/
theorem cmpJ_stable (x : WPos) (d AB A SB A₀ : ℕ) (m₀ : ℕ → ℕ) :
    JStableL (CmpJ x d AB A SB A₀ m₀) A₀ := by
  grind [JStableL, CmpJ]

/-- **Target 1: the comparison procedure meets the contract of the binary search**, with the
invariant `CmpJ` and the predicate `cmpPr`, in at most `275` steps, writing only `lr 101`,
`lr 102` and the band `bSign`. -/
theorem keyCmp_predOK (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (x : WPos)
    (hx : x.hgt ≤ P.n) (d AB A SB A₀ : ℕ) (m₀ : ℕ → ℕ) (hAB : AB + 5 * A ≤ A₀) (hA₀ : A₀ ≤ W) :
    PredOK P W keyCmp {bSign} (CmpJ x d AB A SB A₀ m₀) (cmpPr P x d AB A m₀) 275 := by
  intro c hw hJ
  obtain ⟨h0⟩ := hJ
  obtain ⟨c', k, e, hk, hr⟩ := auto keyCmp_exec hG hW c
  have fb := exec_frameB e wr_keyCmp
  refine ⟨c', k, e, hk, ⟨by grind, by grind, by grind, ?_, ?_, ?_, by grind⟩, ?_,
    ?_, ?_, fb.2.2.1, fb.2.2.2.1, fb.2.2.2.2⟩
  all_goals grind [wrR_keyCmp, exec_rframe]
