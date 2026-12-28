module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.NFLocate

/-!
# Double identification: the direction of the query edge, interior model (WP-C, target 2)

The direction code (`WalkKey.dirCode`) of a walk edge compares the heights of its two walk
vertices.  `dirTail` does this for two symbolic points of `Q` held in `lr 40 … lr 42` and
`lr 43 … lr 45` (two runs of the sign kernel, test `1`), writing the code into `10502`
(`dirTail_exec`).  For the **interior model** the walk vertices of edge `e` are vertices of `Q`,
`e` and `(e + 1) mod n` in the direction of the orientation bit, reversed otherwise
(`interiorWalk_vtx`); `intDir` computes them (`intDir_exec`).  The chain model is in
`NFLocateChain`.
-/

namespace Chazelle.Core.NFLoc

open Machine Machine.Stmt Programs SignK WalkKey

@[expose] public section

/-! ## The height comparison of two symbolic points -/

variable {r r' W p : ℕ} {s sa sb : SymPt} {P : Polygon}

/-- The direction code of two heights: `1` if `a < b`, `2` if `b < a`, `0` if equal. -/
noncomputable def dirOf (a b : ℝ) : ℕ := if a < b then 1 else if b < a then 2 else 0

theorem dirCode_eq (M : Model) (e : ℕ) : dirCode M e = dirOf (M.wa e).2 (M.wb e).2 := rfl

/-- Load the points of `lr 40` (first and third) and `lr 43` (second) into the kernel, test `1`. -/
def kerLoad (a b : ℕ) : Stmt := block [.copyN 10000 a, .copyN 10001 (a + 1), .copyN 10002 (a + 2),
  .copyN 10003 b, .copyN 10004 (b + 1), .copyN 10005 (b + 2), .copyN 10006 a,
  .copyN 10007 (a + 1), .copyN 10008 (a + 2), .constN 10009 1]

/-- **The height comparison**: `10502 := dirOf y(lr 40) y(lr 43)`. -/
def dirTail : Stmt :=
  kerLoad 50040 50043 ;; signProg ;; .instr (.copyN 50037 10010) ;;
    kerLoad 50043 50040 ;; signProg ;; .instr (.constN 50032 1) ;;
      .ifLtN 50037 50032
        (.ifLtN 10010 50032 (.instr (.constN 10502 0)) (.instr (.constN 10502 2)))
        (.instr (.constN 10502 1))

theorem wr_dirTail : wr Bdir dirTail = true := by decide

/-- A symbolic point in three registers is copied by three copies. -/
theorem symPtIn_copy {c c' : Config} (h : c.SymPtIn r s)
    (h0 : c'.nreg r' = c.nreg r) (h1 : c'.nreg (r' + 1) = c.nreg (r + 1))
    (h2 : c'.nreg (r' + 2) = c.nreg (r + 2)) : c'.SymPtIn r' s := by
  cases s with
  | vtx i => grind [Config.SymPtIn]
  | onEdge e hh => grind [Config.SymPtIn]

section
variable (hW : 1 ≤ W) (c : Config) (hw : WordsBounded W c)
include hW hw

/-- Loading the kernel. -/
theorem kerLoad_exec_ab
    (hsa : c.SymPtIn 50040 sa) (hsb : c.SymPtIn 50043 sb) :
    runsEq P W (kerLoad 50040 50043) c 10 c', c'.SymPtIn 10000 sa ∧
      c'.SymPtIn 10003 sb ∧ c'.SymPtIn 10006 sa ∧ c'.nreg 10009 = 1 ∧
      (agreesOn r c' c, (r < 10000 ∨ 10010 ≤ r)) := by
  exec_block
  all_goals try exact hW
  refine ⟨rfl, ?_, ?_, ?_, by config_simp, fun r hr => ?_⟩
  · exact symPtIn_copy hsa (by config_simp) (by config_simp) (by config_simp)
  · grind [symPtIn_copy]
  · grind [symPtIn_copy]
  · simp_upd_2

/-- Loading the kernel, the other order. -/
theorem kerLoad_exec_ba
    (hsa : c.SymPtIn 50043 sa) (hsb : c.SymPtIn 50040 sb) :
    runsEq P W (kerLoad 50043 50040) c 10 c', c'.SymPtIn 10000 sa ∧
      c'.SymPtIn 10003 sb ∧ c'.SymPtIn 10006 sa ∧ c'.nreg 10009 = 1 ∧
      (agreesOn r c' c, (r < 10000 ∨ 10010 ≤ r)) := by
  exec_block
  all_goals try exact hW
  refine ⟨rfl, ?_, ?_, ?_, by config_simp, fun r hr => ?_⟩
  · exact symPtIn_copy hsa (by config_simp) (by config_simp) (by config_simp)
  · grind [symPtIn_copy]
  · grind [symPtIn_copy]
  · simp_upd_2

end

set_option hygiene false

local macro "refine_spec_ifLtN_false_5" : tactic => `(tactic| (
    refine spec_ifLtN_false (by omega)
      (spec_instr (auto Exec.constN) fun _ => ⟨by omega, ?_⟩)))

/-- **The height comparison of two symbolic points** (at most `490` steps). -/
theorem dirTail_exec (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (c : Config)
    (hw : WordsBounded W c) (hla : sa.Lt P.n) (hlb : sb.Lt P.n)
    (hsa : c.SymPtIn 50040 sa) (hsb : c.SymPtIn 50043 sb) :
    runs P W dirTail c 490 c', FrameB Bdir c c' ∧
      c'.nreg 10502 = dirOf (sa.eval P.sheared).2 (sb.eval P.sheared).2 := by
  obtain ⟨c₁, k₁, e₁, hk₁, i1, i2, i3, o1, r1⟩ := auto kerLoad_exec_ab (P := P) _ c hw
    hsa hsb
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, bit₂, sig₂⟩ := auto sig_exec c₁ e₁.wb_right hG hW
    _ hla hlb hla i1 i2 i3
  rw [o1] at sig₂
  simp only [SignTest] at sig₂
  have e₃ := Exec.copyN (P := P) e₂.wb_right 50037 10010
  have w₃ := e₃.wb_right
  set c₃ := { c₂ with nreg := upd c₂.nreg 50037 (c₂.nreg 10010) }
  have up₃ : c₃.nreg 50037 = c₂.nreg 10010 := by grind
  obtain ⟨c₄, k₄, e₄, hk₄, j1, j2, j3, o4, r4⟩ := auto kerLoad_exec_ba (P := P) _ c₃ w₃
    (show c₃.SymPtIn 50043 sb by grind [symPtIn_copy]) (show c₃.SymPtIn 50040 sa by grind [symPtIn_copy])
  obtain ⟨c₅, k₅, e₅, hk₅, f₅, bit₅, sig₅⟩ := auto sig_exec c₄ e₄.wb_right hG hW
    _ hlb hla hlb j1 j2 j3
  rw [o4] at sig₅
  simp only [SignTest] at sig₅
  have up₅ : c₅.nreg 50037 = c₂.nreg 10010 := by
    grind
  have e₆ := auto Exec.constN (P := P) e₅.wb_right 50032 1
  have w₆ := e₆.wb_right
  set c₆ := { c₅ with nreg := upd c₅.nreg 50032 1 }
  have h6a : c₆.nreg 50037 = c₂.nreg 10010 := by grind
  have h6b : c₆.nreg 10010 = c₅.nreg 10010 := by grind
  have h6c : c₆.nreg 50032 = 1 := by grind
  set ya := (sa.eval P.sheared).2
  set yb := (sb.eval P.sheared).2
  obtain ⟨c₇, k₇, e₇, hk₇, r₇⟩ : runs P W (.ifLtN 50037 50032
      (.ifLtN 10010 50032 (.instr (.constN 10502 0)) (.instr (.constN 10502 2)))
      (.instr (.constN 10502 1))) c₆ 4 c₇,
    c₇.nreg 10502 = dirOf ya yb := by
    unfold dirOf
    by_cases hab : ya < yb
    · have := sig₂.2 hab
      refine_spec_ifLtN_false_5
      simp [hab]
    · have h0 : c₂.nreg 10010 = 0 := by grind
      refine spec_ifLtN_true (by omega) ?_
      by_cases hba : yb < ya
      · have := sig₅.2 hba
        refine_spec_ifLtN_false_5
        simp [hab, hba]
      · have h0' : c₅.nreg 10010 = 0 := by grind
        refine spec_ifLtN_true (by omega)
          (spec_instr (auto Exec.constN) fun _ => ⟨by omega, ?_⟩)
        simp [hab, hba]
  exact ⟨c₇, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇, by omega, exec_frameB (e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇) wr_dirTail, r₇⟩

/-! ## The interior model -/

/-- The walk of the interior model has `n` vertices. -/
theorem interiorWalk_n (Q : Polygon) : Q.interiorWalk.n = Q.n := by
  grind [Polygon.n, Polygon.interiorWalk]

open Classical in
/-- **The vertices of the interior walk**: vertex `p < n` is vertex `p` of `Q` (orientation bit
set) or vertex `n - 1 - p`. -/
theorem interiorWalk_vtx (Q : Polygon) (hp : p < Q.n) :
    Q.interiorWalk.vtx p = if Q.LeftInside then Q.vtx p else Q.vtx (Q.n - 1 - p) := by
  grind [Polygon.n, Polygon.vtx, Polygon.interiorWalk]

/-- The indices of the interior model: bit, `(e + 1) mod n`, and the two vertex indices. -/
def intIdx : Stmt :=
  block [.inputSize 50030, .constN 50032 1, .addN 50031 50002 50032,
      .addN 50033 50000 50032, .loadN 50033 50033] ;;
    .ifLtN 50031 50030 .skip (.instr (.constN 50031 0)) ;;
      .ifLtN 50033 50032 (block [.subN 50036 50030 50032, .subN 50041 50036 50002,
          .subN 50044 50036 50031])
        (.ifLtN 50032 50033 (block [.subN 50036 50030 50032, .subN 50041 50036 50002,
            .subN 50044 50036 50031])
          (block [.copyN 50041 50002, .copyN 50044 50031]))

/-- **The direction procedure of the interior model.** -/
def intDir : Stmt :=
  intIdx ;; block [.constN 50040 0, .constN 50043 0] ;; dirTail

theorem wr_intDir : wr Bdir intDir = true := by decide

/-- The indices computed by `intIdx`. -/
theorem intIdx_exec (hW : P.n + 3 ≤ W) (c : Config) (hw : WordsBounded W c)
    (he : c.nreg 50002 < P.n) (hD : c.nreg 50000 + 1 ≤ W) :
    runs P W intIdx c 14 c', c'.nreg 50041 = (if c.nmem (c.nreg 50000 + 1) = 1 then c.nreg 50002
        else P.n - 1 - c.nreg 50002) ∧
      c'.nreg 50044 = (if c.nmem (c.nreg 50000 + 1) = 1 then (c.nreg 50002 + 1) % P.n
        else P.n - 1 - (c.nreg 50002 + 1) % P.n) := by
  obtain ⟨c₁, k₁, e₁, hk₁, q⟩ : runsEq P W (block [.inputSize 50030, .constN 50032 1,
      .addN 50031 50002 50032, .addN 50033 50000 50032, .loadN 50033 50033]) c 5 c₁,
    (c₁.nreg 50030 = P.n ∧ c₁.nreg 50032 = 1 ∧ c₁.nreg 50031 = c.nreg 50002 + 1 ∧
        c₁.nreg 50033 = c.nmem (c.nreg 50000 + 1) ∧ c₁.nreg 50002 = c.nreg 50002) := by
    exec_block
    all_goals grind
  obtain ⟨q30, q32, q31, q33⟩ := q
  have w₁ := e₁.wb_right
  obtain ⟨c₂, k₂, e₂, hk₂, s31, s30, s32, s33, s02⟩ : runs P W (.ifLtN 50031 50030 .skip (.instr (.constN 50031 0))) c₁ 3 c₂,
    c₂.nreg 50031 = (c.nreg 50002 + 1) % P.n ∧ c₂.nreg 50030 = P.n ∧ c₂.nreg 50032 = 1 ∧
      c₂.nreg 50033 = c.nmem (c.nreg 50000 + 1) ∧ c₂.nreg 50002 = c.nreg 50002 := by
    by_cases h : c.nreg 50002 + 1 < P.n
    · refine spec_ifLtN_true (by omega) (spec_skip w₁ ⟨by omega, ?_⟩)
      rw [q31, Nat.mod_eq_of_lt h]
      omega
    · refine_spec_ifLtN_false_5
      config_simp
      rw [show c.nreg 50002 + 1 = P.n by omega, Nat.mod_self]
      omega
  have w₂ := e₂.wb_right
  set b := c.nmem (c.nreg 50000 + 1)
  set e := c.nreg 50002
  set e1 := (c.nreg 50002 + 1) % P.n
  have hrev : ∀ d , WordsBounded W d → d.nreg 50030 = P.n → d.nreg 50032 = 1 →
      d.nreg 50002 = e → d.nreg 50031 = e1 →
      runsEq P W (block [.subN 50036 50030 50032, .subN 50041 50036 50002,
        .subN 50044 50036 50031]) d 3 c', c'.nreg 50041 = P.n - 1 - e ∧
        c'.nreg 50044 = P.n - 1 - e1 := by
    intro d hd a b' c'' d''
    exec_block
    grind
  obtain ⟨c₃, k₃, e₃, hk₃, r41, r44⟩ : runs P W (.ifLtN 50033 50032
      (block [.subN 50036 50030 50032, .subN 50041 50036 50002, .subN 50044 50036 50031])
      (.ifLtN 50032 50033 (block [.subN 50036 50030 50032, .subN 50041 50036 50002,
          .subN 50044 50036 50031])
        (block [.copyN 50041 50002, .copyN 50044 50031]))) c₂ 6 c₃,
    c₃.nreg 50041 = (if b = 1 then e else P.n - 1 - e) ∧
      c₃.nreg 50044 = (if b = 1 then e1 else P.n - 1 - e1) := by
    by_cases h0 : b < 1
    · obtain ⟨c', k, ex, hk⟩ := auto hrev c₂
      refine ⟨c', k + 1, auto .ifLtN_true, by omega, ?_, ?_⟩
      all_goals grind
    · by_cases h2 : 1 < b
      · obtain ⟨c', k, ex, hk⟩ := auto hrev c₂
        refine ⟨c', k + 1 + 2, auto .ifLtN_false _
          (auto .ifLtN_true), by omega, ?_, ?_⟩
        all_goals grind
      · refine spec_ifLtN_false (by omega)
          (spec_ifLtN_false (by omega) ?_)
        exec_block
        grind
  exact ⟨c₃, _, e₁ ;; e₂ ;; e₃, by omega, r41, r44⟩

/-- **The direction procedure of the interior model** (at most `510` steps). -/
theorem intDir_exec (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (c : Config)
    (hw : WordsBounded W c) (he : c.nreg 50002 < P.n) (hD : c.nreg 50000 + 1 ≤ W)
    (hbit : c.nmem (c.nreg 50000 + 1) = 1 ↔ P.sheared.LeftInside) :
    runs P W intDir c 510 c', FrameB Bdir c c' ∧
      c'.nreg 10502 = dirCode P.sheared.interiorModel (c.nreg 50002) := by
  obtain ⟨c₁, k₁, e₁, hk₁⟩ := auto intIdx_exec hW c
  have w₁ := e₁.wb_right
  obtain ⟨c₂, k₂, e₂, hk₂, a, b, x41⟩ : runsEq P W (block [.constN 50040 0, .constN 50043 0]) c₁ 2 c₂,
    c₂.nreg 50040 = 0 ∧
      c₂.nreg 50043 = 0 ∧ c₂.nreg 50041 = c₁.nreg 50041 ∧ c₂.nreg 50044 = c₁.nreg 50044 := by
    exec_block
    all_goals grind
  have hn : P.sheared.n = P.n := shear_n _ P
  have hn0 : 0 < P.n := by omega
  set e := c.nreg 50002
  set ia := (if c.nmem (c.nreg 50000 + 1) = 1 then e else P.n - 1 - e)
  set ib := (if c.nmem (c.nreg 50000 + 1) = 1 then (e + 1) % P.n else P.n - 1 - (e + 1) % P.n)
  obtain ⟨c₃, k₃, e₃, hk₃, f₃, d₃⟩ := dirTail_exec hG hW c₂ e₂.wb_right
    (sa := .vtx ia) (sb := .vtx ib) (show ia < P.n by grind) (show ib < P.n by
      have := Nat.mod_lt (e + 1) hn0
      grind) ⟨a, by grind⟩ ⟨b, by grind⟩
  refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, by omega, exec_frameB (e₁ ;; e₂ ;; e₃) wr_intDir, ?_⟩
  rw [d₃, dirCode_eq]
  simp only [SymPt.eval, Model.wa, Model.wb, Polygon.interiorModel]
  rwd [interiorWalk_n, hn, interiorWalk_vtx,
    interiorWalk_vtx _ (by rw [hn]; exact Nat.mod_lt _ hn0), hn]
  grind
