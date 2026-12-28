module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseOracleChR3

/-!
# WP-M (E7-B, RAM part 8): the boundary symbolic point of a chain-model hit

The interior shooter shoots at the chain arcs of a subarc with the chain shooter, which answers
with a position `⟨e, h⟩` (registers `140011`, `140012`) of the walk of the chain model.  `hsI`
turns it into the boundary symbolic point `hitSymV n cs L S v e h` of `Q` (`hitSym_ch`), in the
registers `170130 …` (kind, then one or two indices):

* `cvI`: `170136 := cVtxV n cs L S i` for `i` in `170134` (the vertex of `Q` at the walk
  vertex `6 + i`: `mod2` by two conditional subtractions, `sideE`, then `+ cs` modulo `n`);
* `hsI`: the top vertex `v` for the box and the slit, the vertex `a` of the walk vertex `e` if
  the height is its own, else the point of the edge of `Q` from `a` to the next vertex `a'`
  (`edgeOf`) at the height of `h - 1`.

Scratch: `170133 … 170140`.
-/

namespace Chazelle.Core.IOrc

open Machine Machine.Stmt Programs SignK
open Chazelle.Chain (sideE)

@[expose] public section

/-! ## The programs -/

variable {c c' : Config} {cs L S v i a a' e h : ℕ}

/-- `170136 := cVtxV n cs L S i` (`i` in `170134`). -/
def cvI : Stmt :=
  block [.addN 170136 170076 170134] ;;
  .ifLtN 170136 170089 .skip (block [.subN 170136 170136 170089]) ;;
  .ifLtN 170136 170089 .skip (block [.subN 170136 170136 170089]) ;;
  .ifLtN 170037 170136 (block [.subN 170136 170089 170136]) .skip ;;
  block [.addN 170136 170038 170136] ;;
    .ifLtN 170136 170010 .skip (block [.subN 170136 170136 170010])

/-- The vertex `v` (the top): kind `0`. -/
def vtxV : Stmt := block [.constN 170130 0, .copyN 170131 170079]

/-- The vertex `a` (`170137`): kind `0`. -/
def vtxA : Stmt := block [.constN 170130 0, .copyN 170131 170137]

/-- The edge point: the edge `edgeOf n a a'` and the height vertex `h - 1` (`170139`). -/
def onE : Stmt :=
  block [.addN 170140 170137 170011] ;;
  .ifLtN 170140 170010 .skip (block [.constN 170140 0]) ;;
  .ifLtN 170140 170138 (block [.copyN 170131 170138])
      (.ifLtN 170138 170140 (block [.copyN 170131 170138]) (block [.copyN 170131 170137])) ;;
    block [.constN 170130 1, .copyN 170132 170139]

/-- The general case `6 ≤ e < 2 L + 6`. -/
def genI : Stmt :=
  block [.subN 170134 140011 170133] ;; cvI ;;
  block [.copyN 170137 170136, .addN 170134 170134 170011] ;; cvI ;;
  block [.copyN 170138 170136] ;;
    .ifLtN 170012 140012
      (block [.subN 170139 140012 170011] ;;
        .ifLtN 170139 170137 onE (.ifLtN 170137 170139 onE vtxA))
      vtxA

/-- **The boundary symbolic point of the hit** `⟨140011, 140012⟩` into `170130 …`. -/
def hsI : Stmt :=
  block [.constN 170133 6, .addN 170135 170089 170133] ;;
    .ifLtN 140011 170133 vtxV (.ifLtN 140011 170135 genI vtxV)

/-- The registers `hsI` writes. -/
def Bhs (r : ℕ) : Bool := decide (170130 ≤ r ∧ r < 170141)

attribute [grind =] Bhs

theorem wr_hsI : wr Bhs hsI = true := by decide

/-! ## Execution -/

section exec

variable {P : Polygon} {W : ℕ}

/-- The register facts `cvI` and `hsI` read. -/
structure HRegs (P : Polygon) (W : ℕ) (c : Config) (cs L S v : ℕ) : Prop where
  r10 : c.nreg 170010 = P.n
  r11 : c.nreg 170011 = 1
  r12 : c.nreg 170012 = 0
  r37 : c.nreg 170037 = L
  r38 : c.nreg 170038 = cs
  r76 : c.nreg 170076 = S
  r79 : c.nreg 170079 = v
  r89 : c.nreg 170089 = 2 * L
  hcs : cs < P.n
  hS : S ≤ 2 * L
  hL : 1 ≤ L
  hLn : L + 1 ≤ P.n
  hW : 256 * P.n + 16 ≤ W

theorem HRegs.keep (h : HRegs P W c cs L S v)
    (hk : agreesOn r c' c, Bhs r = false) : HRegs P W c' cs L S v :=
  ⟨by grind [r10], by grind [r11],
    by grind [r12], by grind [r37],
    by grind [r38], by grind [r76],
    by grind [r79], by grind [r89], h.hcs, h.hS,
    h.hL, h.hLn, h.hW⟩

section
variable (hw : WordsBounded W c)
include hw

/-- A conditional subtraction `r := r - b` if `b ≤ r`. -/
theorem condSub_exec (r b : ℕ) :
    ∃ k, Exec P W (.ifLtN r b .skip (block [.subN r r b])) c
      { c with nreg := upd c.nreg r (if c.nreg r < c.nreg b then c.nreg r else c.nreg r - c.nreg b) }
      k ∧ k ≤ 3 :=
  exec_ite_upd c (fun _ => ⟨0, exec_skip_upd hw r, by omega⟩)
    fun _ => ⟨1, exec_subN_upd hw r r b, le_rfl⟩

/-- A conditional reflection `r := b - r` if `a < r`. -/
theorem condRef_exec (r a b : ℕ) :
    ∃ k, Exec P W (.ifLtN a r (block [.subN r b r]) .skip) c
      { c with nreg := upd c.nreg r (if c.nreg a < c.nreg r then c.nreg b - c.nreg r else c.nreg r) }
      k ∧ k ≤ 3 :=
  exec_ite_upd c (fun _ => ⟨1, exec_subN_upd hw r b r, by omega⟩)
    fun _ => ⟨0, exec_skip_upd hw r, by omega⟩

end

/-- **The vertex of `Q` at a walk vertex of the double boundary.** -/
theorem cvI_exec (c : Config) (hw : WordsBounded W c) (hR : HRegs P W c cs L S v)
 (hi : c.nreg 170134 = i) (hi2 : i ≤ 2 * L) :
    ∃ k, Exec P W cvI c { c with nreg := upd c.nreg 170136 (cVtxV P.n cs L S i) } k ∧ k ≤ 18 := by
  have hW := hR.hW
  have hcs := hR.hcs
  have hS := hR.hS
  have hLn := hR.hLn
  have hL1 := hR.hL
  have e₀ := exec_addN_upd (P := P) hw 170136 170076 170134 (by grind [HRegs.r76])
  obtain ⟨k₁, e₁, hk₁⟩ := condSub_exec (P := P) e₀.wb_right 170136 170089
  obtain ⟨k₂, e₂, hk₂⟩ := condSub_exec (P := P) e₁.wb_right 170136 170089
  obtain ⟨k₃, e₃, hk₃⟩ := condRef_exec (P := P) e₂.wb_right 170136 170037 170089
  config_simp at e₁
  config_simp at e₂
  config_simp at e₃
  simp only [hR.r76, hi, hR.r89, hR.r37] at e₀ e₁ e₂ e₃
  set j := if (if S + i < 2 * L then S + i else S + i - 2 * L) < 2 * L then
      (if S + i < 2 * L then S + i else S + i - 2 * L) else
      (if S + i < 2 * L then S + i else S + i - 2 * L) - 2 * L with hj
  have hjm : j = mod2 L (S + i) := by
    grind
  have hjL : (if L < j then 2 * L - j else j) = sideE L j := by
    grind
  have hj2 : j < 2 * L := by grind
  have hjE : sideE L j ≤ L := by grind
  have e₄ := exec_addN_upd (P := P) e₃.wb_right 170136 170038 170136 (by grind [HRegs.r38])
  config_simp at e₄
  rw [hR.r38, hjL] at e₄
  rw [hjL] at e₃
  obtain ⟨k₅, e₅, hk₅⟩ := condSub_exec (P := P) e₄.wb_right 170136 170010
  config_simp at e₅
  rw [hR.r10, show (if cs + sideE L j < P.n then cs + sideE L j else cs + sideE L j - P.n) =
      cVtxV P.n cs L S i by
      unfold cVtxV; rw [← hjm]
      split_ifs with h
      · rw [Nat.mod_eq_of_lt h]
      · rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt]] at e₅
  refine ⟨_, e₀ ;; e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅, by omega⟩

/-- The vertex `v`. -/
theorem vtxV_exec (c : Config) (hw : WordsBounded W c) :
    runsEq P W vtxV c 2 c', c'.SymPtIn 170130 (.vtx (c.nreg 170079)) := by
  exec_block
  all_goals grind [Config.SymPtIn]

/-- The vertex `a`. -/
theorem vtxA_exec (c : Config) (hw : WordsBounded W c) (hW : 1 ≤ W) :
    runsEq P W vtxA c 2 c', c'.SymPtIn 170130 (.vtx (c.nreg 170137)) := by
  exec_block
  all_goals grind [Config.SymPtIn]

/-- The choice of the edge of the edge point. -/
theorem onETail_exec (c : Config) (hw : WordsBounded W c) (h37 : c.nreg 170137 = a)
    (h38 : c.nreg 170138 = a') (h40 : c.nreg 170140 = (a + 1) % P.n) (hW : 1 ≤ W) :
    runs P W (.ifLtN 170140 170138 (block [.copyN 170131 170138])
      (.ifLtN 170138 170140 (block [.copyN 170131 170138]) (block [.copyN 170131 170137])) ;;
      block [.constN 170130 1, .copyN 170132 170139]) c 7 c',
      c'.SymPtIn 170130 (.onEdge (ShootCut.edgeOf P.n (.vtx a) (.vtx a')) (c.nreg 170139)) := by
  refine spec_seq ?_
  set q := (a + 1) % P.n with hq
  by_cases hne : q = a'
  · refine spec_ifLtN_false (by omega) ?_
    refine_spec_ifLtN_false_2
    all_goals grind [ShootCut.edgeOf, Config.SymPtIn]
  · by_cases h1 : q < a'
    · refine_spec_ifLtN_true
      all_goals grind [ShootCut.edgeOf, Config.SymPtIn]
    · have h2 : a' < q := by omega
      refine spec_ifLtN_false (by omega) ?_
      refine_spec_ifLtN_true
      all_goals grind [ShootCut.edgeOf, Config.SymPtIn]

/-- **The edge point.** -/
theorem onE_exec (c : Config) (hw : WordsBounded W c) (h37 : c.nreg 170137 = a)
    (h38 : c.nreg 170138 = a') (h10 : c.nreg 170010 = P.n) (h11 : c.nreg 170011 = 1)
    (ha : a < P.n) (hW : P.n + 1 ≤ W) :
    runs P W onE c 12 c',
      c'.SymPtIn 170130 (.onEdge (ShootCut.edgeOf P.n (.vtx a) (.vtx a')) (c.nreg 170139)) := by
  refine spec_seq ?_
  exec_block
  · omega
  refine spec_seq ?_
  by_cases hq1 : a + 1 < P.n
  · refine_spec_ifLtN_true_2
    obtain ⟨c'⟩ := auto onETail_exec (a := a) (a' := a') _ ‹_›
      _ _
      (by config_simp; rw [h37, h11, Nat.mod_eq_of_lt hq1])
    grind
  · refine_spec_ifLtN_false
    · omega
    obtain ⟨c'⟩ := auto onETail_exec (a := a) (a' := a') _ ‹_›
      _ _
      (by config_simp; rw [show a + 1 = P.n by omega, Nat.mod_self])
    grind

/-- The general case, without the frame. -/
theorem genI_exec (c : Config) (hw : WordsBounded W c) (hR : HRegs P W c cs L S v)
 (he : c.nreg 140011 = e) (hh : c.nreg 140012 = h) (h33 : c.nreg 170133 = 6)
    (h6 : 6 ≤ e) (he2 : e < 2 * L + 6) :
    runs P W genI c 70 c', c'.SymPtIn 170130 (if h = 0 ∨ h - 1 = cVtxV P.n cs L S (e - 6) then
        .vtx (cVtxV P.n cs L S (e - 6))
        else .onEdge (ShootCut.edgeOf P.n (.vtx (cVtxV P.n cs L S (e - 6)))
          (.vtx (cVtxV P.n cs L S (e - 6 + 1)))) (h - 1)) := by
  have hW := hR.hW
  have hL1 := hR.hL
  have hcs := hR.hcs
  have hLn := hR.hLn
  have kR : ∀ {c c' : Config}, HRegs P W c cs L S v →
      (agreesOn r c' c, (r < 170130 ∨ 170141 ≤ r)) → HRegs P W c' cs L S v :=
    by grind [HRegs.keep]
  set a := cVtxV P.n cs L S (e - 6) with had
  set a' := cVtxV P.n cs L S (e - 6 + 1) with had'
  have ha : a < P.n := by rw [had]; exact auto Nat.mod_lt
  -- `170134 := e - 6`
  obtain ⟨c₁, k₁, e₁, hk₁, b34, r₁⟩ : runsEq P W (block [.subN 170134 140011 170133]) c 1 c₁,
    c₁.nreg 170134 = e - 6 ∧ keeps c₁ c [170134] := by
    exec_block
    grind
  have R₁ := kR hR fun r hr => auto r₁ r
  obtain ⟨k₂, e₂, hk₂⟩ := auto cvI_exec c₁ e₁.wb_right
  have w₂ := e₂.wb_right
  -- `170137 := a`, `170134 := e - 6 + 1`
  obtain ⟨c₃, k₃, e₃, hk₃, b37, b34', r₃⟩ : ∃ c₃ k₃, Exec P W
      (block [.copyN 170137 170136, .addN 170134 170134 170011])
      { c₁ with nreg := upd c₁.nreg 170136 a } c₃ k₃ ∧ k₃ = 2 ∧ c₃.nreg 170137 = a ∧
      c₃.nreg 170134 = e - 6 + 1 ∧ keeps c₃ c₁ [170137, 170134, 170136] := by
    exec_block
    all_goals grind [HRegs.r11]
  have R₃ := kR R₁ fun r hr => auto r₃ r
  obtain ⟨k₄, e₄, hk₄⟩ := auto cvI_exec c₃ e₃.wb_right
  have w₄ := e₄.wb_right
  -- `170138 := a'`
  obtain ⟨c₅, k₅, e₅, hk₅, b38, b37', r₅⟩ : ∃ c₅ k₅, Exec P W (block [.copyN 170138 170136])
      { c₃ with nreg := upd c₃.nreg 170136 a' } c₅ k₅ ∧ k₅ = 1 ∧ c₅.nreg 170138 = a' ∧
      c₅.nreg 170137 = a ∧ keeps c₅ c₃ [170138, 170136] := by
    exec_block
    grind
  have R₅ := kR R₃ fun r hr => auto r₅ r
  have w₅ := e₅.wb_right
  have h12' := R₅.r12
  have hh' : c₅.nreg 140012 = h := by grind
  -- the decision
  by_cases hv : h = 0 ∨ h - 1 = a
  · rw [ite_eq_left hv]
    -- `vtxA` (possibly after the two comparisons)
    have hA : runs P W (.ifLtN 170012 140012
        (block [.subN 170139 140012 170011] ;;
          .ifLtN 170139 170137 onE (.ifLtN 170137 170139 onE vtxA)) vtxA) c₅ 9 c',
      c'.SymPtIn 170130 (.vtx a) := by
      rcases hv with h0 | h0
      · refine spec_ifLtN_false (by omega) ?_
        obtain ⟨c'⟩ := auto vtxA_exec (P := P) c₅
        grind
      · by_cases hz : h = 0
        · refine spec_ifLtN_false (by omega) ?_
          obtain ⟨c'⟩ := auto vtxA_exec (P := P) c₅
          grind
        refine_spec_ifLtN_true_6
        refine spec_ifLtN_false (by grind [HRegs.r11]) ?_
        refine spec_ifLtN_false (by grind [HRegs.r11]) ?_
        obtain ⟨c'⟩ := auto vtxA_exec (P := P) _ ‹_›
        grind
    obtain ⟨c', k, e', hk, s'⟩ := hA
    exact ⟨c', _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e', by omega, s'⟩
  · rw [ite_eq_right hv]
    push Not at hv
    have hB : runs P W (.ifLtN 170012 140012
        (block [.subN 170139 140012 170011] ;;
          .ifLtN 170139 170137 onE (.ifLtN 170137 170139 onE vtxA)) vtxA) c₅ 18 c',
      c'.SymPtIn 170130 (.onEdge (ShootCut.edgeOf P.n (.vtx a) (.vtx a')) (h - 1)) := by
      refine_spec_ifLtN_true_6
      have o := auto onE_exec { c₅ with nreg := upd c₅.nreg 170139 (c₅.nreg 140012 - c₅.nreg 170011) }
        (‹WordsBounded W { c₅ with nreg := upd c₅.nreg 170139 (c₅.nreg 140012 - c₅.nreg 170011) }›) (a' := a') _ _
        (by exact R₅.r10) (by exact R₅.r11)
      obtain ⟨c', k, e', hk, s'⟩ := o
      config_simp at s'
      rw [hh', R₅.r11] at s'
      by_cases hlt : h - 1 < a
      · refine spec_ifLtN_true (by grind [HRegs.r11]) ?_
        exact by grind
      · refine spec_ifLtN_false (by grind [HRegs.r11]) ?_
        refine spec_ifLtN_true (by grind [HRegs.r11]) ?_
        exact by grind
    obtain ⟨c', k, e', hk, s'⟩ := hB
    exact ⟨c', _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e', by omega, s'⟩

/-- **The boundary symbolic point of a hit.** -/
theorem hsI_exec (c : Config) (hw : WordsBounded W c) (hR : HRegs P W c cs L S v)
 (he : c.nreg 140011 = e) (hh : c.nreg 140012 = h) (he2 : e < 2 * L + 7) :
    runs P W hsI c 90 c', c'.SymPtIn 170130 (hitSymV P.n cs L S v e h) ∧
      FrameB Bhs c c' := by
  have hW := hR.hW
  have hLn := hR.hLn
  obtain ⟨c₁, k₁, e₁, hk₁, a33, a35, R₁, f₁⟩ : runsEq P W (block [.constN 170133 6, .addN 170135 170089 170133]) c 2 c₁,
    c₁.nreg 170133 = 6 ∧ c₁.nreg 170135 = 2 * L + 6 ∧ HRegs P W c₁ cs L S v ∧
      keeps c₁ c [170133, 170135] := by
    exec_block
    all_goals grind [HRegs.r89, HRegs.keep]
  have b11 : c₁.nreg 140011 = e := by grind
  suffices hX : ∃ c' k, Exec P W hsI c c' k ∧ k ≤ 90 ∧
      c'.SymPtIn 170130 (hitSymV P.n cs L S v e h) by
    obtain ⟨c', k, ex, hk, s'⟩ := hX
    exact ⟨c', k, ex, hk, s', exec_frameB ex wr_hsI⟩
  unfold hsI hitSymV
  refine_spec_seq_2
  by_cases h6 : e < 6
  · refine spec_ifLtN_true (by omega) ?_
    obtain ⟨c₂⟩ := auto vtxV_exec (P := P) c₁ e₁.wb_right
    grind [HRegs.r79]
  refine spec_ifLtN_false (by omega) ?_
  by_cases h7 : e < 2 * L + 6
  · refine spec_ifLtN_true (by omega) ?_
    obtain ⟨c₂⟩ := auto genI_exec c₁ e₁.wb_right R₁ b11 (show c₁.nreg 140012 = h by grind)
    grind
  · refine spec_ifLtN_false (by omega) ?_
    obtain ⟨c₂⟩ := auto vtxV_exec (P := P) c₁ e₁.wb_right
    grind [HRegs.r79]
