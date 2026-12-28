module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreTDir
public import Chazelle.Core.RestoreTRun

/-!
# WP-E, the candidate test on the RAM, part 15: comparing keys in the interior model

In the interior model of `Q` (vertices of pairwise distinct heights) the key order of two proper
positions is lexicographic: first the walk edge, then, on one edge, the parameter, which compares
like the heights of the positions in the direction of the edge (`param_lt_iff_same_edge`).  The
height of a position is that of a vertex of `Q`: the vertex `h - 1` for the height code `h ≥ 1`,
the start vertex of the edge (`intIdx`) for the code `0`.  Two runs of WP-C's height comparison
`dirTail` (the direction code of the edge, and the comparison of the two heights) decide it.

* `key_lt_lex`: the lexicographic order of keys.
* `iKey a b d e`: the bits `key x < key y`, `key y < key x` into `50210`, `50211`
  (`iKey_exec`).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Machine.Stmt Programs SweepPrim NFLoc SignK WalkKey

/-! ## Mathematics -/

variable {n bit e a src dst d : ℕ} {x y : WPos} {c : Config}

/-- **The lexicographic order of keys** of proper positions. -/
theorem key_lt_lex {M : Model} {Q : Polygon} (hx : M.ProperPos Q n x)
    (hy : M.ProperPos Q n y) :
    M.key Q x < M.key Q y ↔ x.edge < y.edge ∨ (x.edge = y.edge ∧ M.param Q x < M.param Q y) := by
  unfold Model.key
  obtain ⟨hx0, hx1, -⟩ := hx
  obtain ⟨hy0, hy1, -⟩ := hy
  constructor
  · intro h
    rcases lt_trichotomy x.edge y.edge with h' | h' | h'
    · omega
    · grind
    · exfalso
      have : (y.edge : ℝ) + 1 ≤ x.edge := by exact_mod_cast h'
      linarith
  · rintro (h | ⟨h, h'⟩)
    · have_x
      linarith
    grind

/-- The index in `Q` of vertex `e` of the interior walk, for the orientation bit `bit`. -/
def iIdx (bit n e : ℕ) : ℕ := if bit = 1 then e else n - 1 - e

attribute [grind =] iIdx

/-- The index of the vertex of `Q` at the height of a position of the interior walk. -/
def hIdx (bit n : ℕ) (x : WPos) : ℕ := if x.hgt = 0 then iIdx bit n x.edge else x.hgt - 1

variable {P : Polygon}

section
variable (hbit : bit = 1 ↔ P.sheared.LeftInside)
include hbit

theorem interior_wa
    (he : e < P.n) :
    P.sheared.interiorModel.wa e = P.sheared.vtx (iIdx bit P.n e) := by
  have_hn
  grind [Model.wa, Polygon.n, Polygon.interiorModel, Polygon.vtx, Polygon.interiorWalk]

theorem interior_hgtY
    (he : x.edge < P.n) :
    P.sheared.interiorModel.hgtY P.sheared x = (P.sheared.vtx (hIdx bit P.n x)).2 := by
  grind [Model.hgtY, hIdx, interior_wa]

end

theorem iIdx_lt (he : e < n) : iIdx bit n e < n := by
  grind

theorem hIdx_lt (he : x.edge < n) (hh : x.hgt ≤ n) : hIdx bit n x < n := by
  grind [hIdx]


theorem interior_wb (hbit : bit = 1 ↔ P.sheared.LeftInside)
    (he : e < P.n) :
    P.sheared.interiorModel.wb e = P.sheared.vtx (iIdx bit P.n ((e + 1) % P.n)) := by
  have_hn
  unfold Model.wb
  rw [show P.sheared.interiorModel.W.n = P.n by
      grind [Polygon.n, Polygon.interiorModel, Polygon.interiorWalk]]
  have := interior_wa hbit (e := (e + 1) % P.n) (auto Nat.mod_lt)
  unfold Model.wa at this
  omega

theorem dirOf_one {a b : ℝ} : NFLoc.dirOf a b = 1 ↔ a < b := by
  grind [NFLoc.dirOf]

theorem dirOf_two {a b : ℝ} : NFLoc.dirOf a b = 2 ↔ b < a := by
  grind [NFLoc.dirOf]

theorem dirOf_le (a b : ℝ) : NFLoc.dirOf a b ≤ 2 := by
  grind [NFLoc.dirOf]

/-! ## The machine -/

/-- Set a bit register. -/
def setB (r : ℕ) : Stmt := .instr (.constN r 1)

/-- The height index: `dst := 50121` (the start vertex of the edge) for the code `0`, else
`code - 1`. -/
def hSel (src dst : ℕ) : Stmt :=
  .ifLtN src 50032 (.instr (.copyN dst 50121)) (.instr (.subN dst src 50032))

/-- The bits from the direction code `50120` and the height comparison `10502`. -/
def iDecide : Stmt :=
  .ifLtN 50120 50032 .skip
    (.ifLtN 50032 50120
      (.ifLtN 10502 50032 .skip (.ifLtN 50032 10502 (setB 50210) (setB 50211)))
      (.ifLtN 10502 50032 .skip (.ifLtN 50032 10502 (setB 50211) (setB 50210))))

/-- The start of the comparison on one edge: its direction code into `50120`, the index of its
start vertex into `50121`. -/
def iEdge (a : ℕ) : Stmt :=
  block [.copyN 50000 83000, .copyN 50002 a] ;; intIdx ;;
    block [.copyN 50121 50041, .constN 50040 0, .constN 50043 0] ;; dirTail ;;
      block [.copyN 50120 10502, .constN 50032 1]

/-- The comparison of two positions on one edge. -/
def iSame (a b _d e : ℕ) : Stmt :=
  iEdge a ;; hSel b 50122 ;; hSel e 50123 ;;
    block [.constN 50040 0, .copyN 50041 50122, .constN 50043 0, .copyN 50044 50123] ;;
      dirTail ;; .instr (.constN 50032 1) ;; iDecide

/-- **The key comparison of the interior model.** -/
def iKey (a b d e : ℕ) : Stmt :=
  block [.constN 50210 0, .constN 50211 0] ;;
    .ifLtN a d (setB 50210) (.ifLtN d a (setB 50211) (iSame a b d e))

/-- The registers `iKey` writes. -/
def Bik (r : ℕ) : Bool :=
  Bdir r || r == 50000 || r == 50002 || (50120 ≤ r && r < 50124) || r == 50210 || r == 50211

attribute [grind =] Bik

theorem wr_intIdx : wr Bdir intIdx = true := by decide

theorem wr_iKey (a b d e : ℕ) : wr Bik (iKey a b d e) = true := by
  simp only [iKey, iSame, iEdge, hSel, iDecide, setB, wr, block, wrOK, show wr Bik intIdx = true from wr_mono wr_intIdx (by grind), show wr Bik dirTail = true from wr_mono wr_dirTail (by grind), Bool.and_true,
    Bool.true_and]
  decide


variable {W : ℕ}

theorem iEdge_exec (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (hw : WordsBounded W c)
 (hbit : bit = 1 ↔ P.sheared.LeftInside)
    (hmd : c.nmem (c.nreg 83000 + 1) = bit) (hD : c.nreg 83000 + 1 ≤ W) (ha : c.nreg a < P.n)
    (ha8 : 80000 ≤ a ∧ a < 90000) :
    runs P W (iEdge a) c 1100 c', c'.nreg 50120 = dirCode P.sheared.interiorModel (c.nreg a) ∧
      c'.nreg 50121 = iIdx bit P.n (c.nreg a) ∧ c'.nreg 50032 = 1 := by
  obtain ⟨c₁, k₁, e₁, hk₁⟩ : runsEq P W (block [.copyN 50000 83000, .copyN 50002 a]) c 2 c₁,
    c₁.nreg 50000 = c.nreg 83000 ∧ c₁.nreg 50002 = c.nreg a ∧ c₁.nmem = c.nmem := by
    exec_block
    grind
  obtain ⟨c₂, k₂, e₂, hk₂⟩ := auto intIdx_exec hW c₁ e₁.wb_right
  obtain ⟨c₃, k₃, e₃, hk₃, s40, s41, s43, s44⟩ : runsEq P W (block [.copyN 50121 50041, .constN 50040 0, .constN 50043 0]) c₂ 3 c₃,
    c₃.nreg 50040 = 0 ∧ c₃.nreg 50041 = c₂.nreg 50041 ∧ c₃.nreg 50043 = 0 ∧
      c₃.nreg 50044 = c₂.nreg 50044 ∧ c₃.nreg 50121 = c₂.nreg 50041 := by
    have w₂ := e₂.wb_right
    exec_block
    all_goals grind
  obtain ⟨c₄, k₄, e₄, hk₄⟩ := dirTail_exec hG hW c₃ e₃.wb_right
    (sa := .vtx (iIdx bit P.n (c.nreg a))) (sb := .vtx (iIdx bit P.n ((c.nreg a + 1) % P.n)))
    (iIdx_lt ha) (iIdx_lt (auto Nat.mod_lt)) ⟨s40, by grind⟩ ⟨s43, by grind⟩
  obtain ⟨c₅, k₅, e₅, hk₅, t120, t121, t32⟩ : runsEq P W (block [.copyN 50120 10502, .constN 50032 1]) c₄ 2 c₅,
    c₅.nreg 50120 = c₄.nreg 10502 ∧ c₅.nreg 50121 = c₄.nreg 50121 ∧ c₅.nreg 50032 = 1 := by
    have w₄ := e₄.wb_right
    exec_block
    all_goals grind
  refine ⟨c₅, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅, by omega, ?_, ?_, t32⟩
  all_goals grind [SymPt.eval, interior_wb, NFLoc.dirOf, interior_wa, dirCode]


/-- The decision on the direction code `dv` and the height comparison `cv`. -/
theorem iDecide_exec (hw : WordsBounded W c) (hW : 1 ≤ W)
    (h32 : c.nreg 50032 = 1) (h10 : c.nreg 50210 = 0) (h11 : c.nreg 50211 = 0)
    (hd : c.nreg 50120 ≤ 2) (hc : c.nreg 10502 ≤ 2) :
    runs P W iDecide c 9 c', c'.nreg 50210 ≤ 1 ∧ c'.nreg 50211 ≤ 1 ∧
      (c'.nreg 50210 = 1 ↔ (c.nreg 50120 = 1 ∧ c.nreg 10502 = 1) ∨
        (c.nreg 50120 = 2 ∧ c.nreg 10502 = 2)) ∧
      (c'.nreg 50211 = 1 ↔ (c.nreg 50120 = 1 ∧ c.nreg 10502 = 2) ∨
        (c.nreg 50120 = 2 ∧ c.nreg 10502 = 1)) := by
  unfold iDecide setB
  rcases (show c.nreg 50120 = 0 ∨ c.nreg 50120 = 1 ∨ c.nreg 50120 = 2 by omega) with d | d | d <;>
  rcases (show c.nreg 10502 = 0 ∨ c.nreg 10502 = 1 ∨ c.nreg 10502 = 2 by omega) with v | v | v
  all_goals
    repeat (first
      | (refine spec_ifLtN_true (by omega) ?_)
      | (refine spec_ifLtN_false (by omega) ?_))
  all_goals first
    | exact spec_skip hw (by omega)
    | exact auto spec_instr (auto Exec.constN)


/-- The registers `iEdge` writes. -/
def BiE (r : ℕ) : Bool := Bdir r || r == 50000 || r == 50002 || r == 50120 || r == 50121

attribute [grind =] BiE

theorem wr_iEdge (a : ℕ) : wr BiE (iEdge a) = true := by
  simp only [iEdge, wr, block, wrOK, show wr BiE intIdx = true from wr_mono wr_intIdx (by grind), show wr BiE dirTail = true from wr_mono wr_dirTail (by grind), Bool.and_true, Bool.true_and]
  decide

/-- The height index selection. -/
theorem hSel_exec (hw : WordsBounded W c) (h32 : c.nreg 50032 = 1)
    (_hdst : dst ≠ src) :
    runs P W (hSel src dst) c 3 c',
      c'.nreg dst = (if c.nreg src = 0 then c.nreg 50121 else c.nreg src - 1) ∧
      keeps c' c [dst] := by
  unfold hSel
  by_cases h : c.nreg src < c.nreg 50032
  · refine spec_ifLtN_true h (auto spec_instr (auto Exec.copyN))
    all_goals grind
  · refine spec_ifLtN_false h (auto spec_instr (auto Exec.subN))
    all_goals grind

section
variable (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (hw : WordsBounded W c)
  (hbit : bit = 1 ↔ P.sheared.LeftInside) (hmd : c.nmem (c.nreg 83000 + 1) = bit)
  (hD : c.nreg 83000 + 1 ≤ W)
include hG hW hw hbit hmd hD

/-- **The comparison on one edge** (interior model). -/
theorem iSame_exec
    {b : ℕ}
    (h8 : ∀ r ∈ [a, b, d, e], 80000 ≤ r ∧ r < 90000)
    (h10 : c.nreg 50210 = 0) (h11 : c.nreg 50211 = 0) (hsame : c.nreg a = c.nreg d)
    (hx : P.sheared.interiorModel.ProperPos P.sheared P.n ⟨c.nreg a, c.nreg b⟩)
    (hy : P.sheared.interiorModel.ProperPos P.sheared P.n ⟨c.nreg d, c.nreg e⟩)
    (hxe : c.nreg a < P.n) :
    runs P W (iSame a b d e) c 2200 c',
      BitIs c' 50210 (P.sheared.interiorModel.key P.sheared ⟨c.nreg a, c.nreg b⟩ <
        P.sheared.interiorModel.key P.sheared ⟨c.nreg d, c.nreg e⟩) ∧
      BitIs c' 50211 (P.sheared.interiorModel.key P.sheared ⟨c.nreg d, c.nreg e⟩ <
        P.sheared.interiorModel.key P.sheared ⟨c.nreg a, c.nreg b⟩) := by
  set M := P.sheared.interiorModel
  obtain ⟨c₁, k₁, e₁, hk₁, d120, d121, d32⟩ := iEdge_exec hG hW hw hbit hmd hD hxe (h8 a (by simp))
  have f₁ := exec_frameB e₁ (wr_iEdge a)
  have g₁ : agreesOn r c₁ c, 80000 ≤ r → r < 90000 := by grind
  obtain ⟨c₂, k₂, e₂, hk₂⟩ := auto hSel_exec (P := P) e₁.wb_right (src := b) (dst := 50122)
  obtain ⟨c₃, k₃, e₃, hk₃⟩ := auto hSel_exec (P := P) e₂.wb_right (src := e) (dst := 50123)
  -- the height indices
  obtain ⟨c₄, k₄, e₄, hk₄, s40, s41, s43, s44⟩ : runsEq P W (block [.constN 50040 0, .copyN 50041 50122, .constN 50043 0, .copyN 50044 50123]) c₃ 4 c₄,
    c₄.nreg 50040 = 0 ∧ c₄.nreg 50041 = c₃.nreg 50122 ∧ c₄.nreg 50043 = 0 ∧
      c₄.nreg 50044 = c₃.nreg 50123 ∧
      keeps c₄ c₃ [50040, 50041, 50043, 50044] := by
    have w₃ := e₃.wb_right
    exec_block
    all_goals grind
  obtain ⟨c₅, k₅, e₅, hk₅⟩ := dirTail_exec hG hW c₄ e₄.wb_right
    (sa := .vtx (hIdx bit P.n ⟨c.nreg a, c.nreg b⟩))
    (sb := .vtx (hIdx bit P.n ⟨c.nreg d, c.nreg e⟩)) (hIdx_lt hxe hx.2.2) (auto hIdx_lt _ hy.2.2)
    ⟨s40, by grind [hIdx]⟩ ⟨s43, by grind [hIdx]⟩
  have e₆ := auto Exec.constN (P := P) e₅.wb_right 50032 1
  set c₆ := { c₅ with nreg := upd c₅.nreg 50032 1 }
  have p120 : c₆.nreg 50120 = dirCode M (c.nreg a) := by
    grind
  have p02 : c₆.nreg 10502 = NFLoc.dirOf (P.sheared.vtx (hIdx bit P.n ⟨c.nreg a, c.nreg b⟩)).2
      (P.sheared.vtx (hIdx bit P.n ⟨c.nreg d, c.nreg e⟩)).2 := by
    grind [SymPt.eval]
  obtain ⟨c₇, k₇, e₇, hk₇, b1, b2, i1, i2⟩ := auto iDecide_exec (P := P) e₆.wb_right _
    _ _ _
    (by grind [dirCode]) (by rw [p02]; exact dirOf_le _ _)
  refine ⟨c₇, k₁ + (k₂ + (k₃ + (k₄ + (k₅ + (1 + k₇))))),
    e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇, by omega, ⟨b1, ?_⟩, ⟨b2, ?_⟩⟩
  · rw [i1, p120, p02, dirOf_one, dirOf_two, key_lt_lex hx hy]
    have hbase := param_lt_iff_same_edge M P.sheared (x := ⟨c.nreg a, c.nreg b⟩)
      (y := ⟨c.nreg d, c.nreg e⟩) hsame
    grind [interior_hgtY]
  · rw [i2, p120, p02, dirOf_one, dirOf_two, key_lt_lex hy hx]
    have hbase := param_lt_iff_same_edge M P.sheared (x := ⟨c.nreg d, c.nreg e⟩)
      (y := ⟨c.nreg a, c.nreg b⟩) hsame.symm
    grind [interior_hgtY]


/-- **The key comparison of the interior model.** -/
theorem iKey_exec
    {b : ℕ}
    (h8 : ∀ r ∈ [a, b, d, e], 80000 ≤ r ∧ r < 90000)
    (hx : P.sheared.interiorModel.ProperPos P.sheared P.n ⟨c.nreg a, c.nreg b⟩)
    (hy : P.sheared.interiorModel.ProperPos P.sheared P.n ⟨c.nreg d, c.nreg e⟩)
    (hxe : c.nreg a < P.n) (_hye : c.nreg d < P.n) :
    runs P W (iKey a b d e) c 2210 c',
      BitIs c' 50210 (P.sheared.interiorModel.key P.sheared ⟨c.nreg a, c.nreg b⟩ <
        P.sheared.interiorModel.key P.sheared ⟨c.nreg d, c.nreg e⟩) ∧
      BitIs c' 50211 (P.sheared.interiorModel.key P.sheared ⟨c.nreg d, c.nreg e⟩ <
        P.sheared.interiorModel.key P.sheared ⟨c.nreg a, c.nreg b⟩) := by
  have ha8 := h8 a (by simp)
  have hb8 := h8 b (by simp)
  have hd8 := h8 d (by simp)
  have he8 := h8 e (by simp)
  obtain ⟨c₁, k₁, e₁, hk₁, q10, q11, g₁, hm₁⟩ : runsEq P W (block [.constN 50210 0, .constN 50211 0]) c 2 c₁,
    c₁.nreg 50210 = 0 ∧
      c₁.nreg 50211 = 0 ∧ (agreesOn r c₁ c, 80000 ≤ r → r < 90000) ∧
      c₁.nmem = c.nmem := by
    exec_block
    all_goals grind
  simp only [(g₁ a ha8.1 ha8.2).symm, (g₁ b hb8.1 hb8.2).symm, (g₁ d hd8.1 hd8.2).symm, (g₁ e he8.1 he8.2).symm] at hx hy hxe _hye ⊢
  refine_spec_seq_2
  by_cases t1 : c₁.nreg a < c₁.nreg d
  · refine spec_ifLtN_true t1 (spec_instr (auto Exec.constN e₁.wb_right) fun _ =>
      ⟨by omega, ⟨by grind, ?_⟩, ⟨by grind, ?_⟩⟩)
    all_goals grind [key_lt_lex]
  · by_cases t2 : c₁.nreg d < c₁.nreg a
    · refine spec_ifLtN_false t1 (spec_ifLtN_true t2 (spec_instr (auto Exec.constN e₁.wb_right)
        fun _ => ⟨by omega, ⟨by grind, ?_⟩, ⟨by grind, ?_⟩⟩))
      all_goals grind [key_lt_lex]
    · refine spec_ifLtN_false t1 (spec_ifLtN_false t2 ?_)
      obtain ⟨c'⟩ := auto iSame_exec hG hW e₁.wb_right
      grind
