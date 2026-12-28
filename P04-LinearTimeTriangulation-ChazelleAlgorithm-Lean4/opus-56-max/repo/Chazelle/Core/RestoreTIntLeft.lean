module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreTDisp
public import Chazelle.Core.RestoreTLeftMath

/-!
# WP-E, the candidate test on the RAM, part 18: the sector test in the interior model

`iLeft`: inside a walk edge (height code `≠ 0`, a positive parameter by the canonical coding),
the sector test is the turn from the edge (`left_inside_iff`); at a walk vertex it combines the
two turns with the orientation of the corner, one run of the sign kernel on the three vertices of
`Q` (`left_vertex_iff`).  The vertices of the interior walk are vertices of `Q` (`intIdx`).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Machine.Stmt Programs SweepPrim NFLoc SignK
open Chazelle.Chain (sideCross)

variable {r p n bit q : ℕ}

variable {P : Polygon} {W : ℕ} {M : Model} {N : NF} {c₀ c : Config}

/-- Copy the bit `50210 = 1` into `r`. -/
def copyBit (r : ℕ) : Stmt :=
  .instr (.constN r 0) ;; .ifLtN 50210 83023 .skip (.ifLtN 83023 50210 .skip (setB r))

theorem copyBit_exec (hr : 50100 ≤ r ∧ r < 50200) {p : Prop} (hI : TInv W c₀ c)
    (hp : c.nreg 50210 = 1 ↔ p) :
    ∃ c' k, Exec P W (copyBit r) c c' k ∧ k ≤ 6 ∧ c'.nreg r ≤ 1 ∧ (c'.nreg r = 1 ↔ p) ∧
      TStep W c₀ c c' k ∧ FrameB (fun q => q == r) c c' := by
  have h23 := hI.h23
  have e₁ := auto Exec.constN (P := P) hI.hw r 0
  set c₁ := { c with nreg := upd c.nreg r 0 }
  have fin : ∀ c' k, Exec P W (copyBit r) c c' k → c'.nreg r ≤ 1 → (c'.nreg r = 1 ↔ p) →
      k ≤ 6 → ∃ c' k, Exec P W (copyBit r) c c' k ∧ k ≤ 6 ∧ c'.nreg r ≤ 1 ∧
        (c'.nreg r = 1 ↔ p) ∧ TStep W c₀ c c' k ∧ FrameB (fun q => q == r) c c' :=
    fun c' k ex h1 h2 hk =>
    ⟨c', k, ex, hk, h1, h2, auto hI.stepB ex.wb_right (B := fun q => q == r)
      (exec_frameB ex (by simp [copyBit, setB, wr, wrOK])) _ k,
      exec_frameB ex (by simp [copyBit, setB, wr, wrOK])⟩
  unfold copyBit
  by_cases a : c₁.nreg 50210 < c₁.nreg 83023
  · refine fin _ _ (e₁ ;; .ifLtN_true a (.skip e₁.wb_right)) (by grind) ?_ (by omega)
    grind
  · by_cases b : c₁.nreg 83023 < c₁.nreg 50210
    · refine fin _ _ (e₁ ;; .ifLtN_false a (.ifLtN_true b (.skip e₁.wb_right))) (by grind) ?_
        (by omega)
      grind
    · refine fin _ _ (e₁ ;; .ifLtN_false a (.ifLtN_false b (Exec.constN e₁.wb_right r 1 (by have := hI.hw.1 83023; omega))))
        (by grind) ?_ (by omega)
      grind


/-! ## The corner -/

/-- The three vertices of `Q` at the candidate vertex `p` of the interior walk (previous, `p`,
next) as symbolic points in `50140`, `50143`, `50146`. -/
def cornerS : Stmt :=
  (block [.copyN 50000 83000, .constN 50032 1] ;;
    .ifLtN 83005 83023 (block [.inputSize 50002, .subN 50002 50002 50032])
      (.instr (.subN 50002 83005 50032))) ;;
    intIdx ;; block [.copyN 50141 50041, .copyN 50144 50044, .copyN 50002 83005] ;;
      intIdx ;; block [.copyN 50147 50044, .constN 50140 0, .constN 50143 0,
        .constN 50146 0]

/-- The registers `cornerS` writes. -/
def Bcor (r : ℕ) : Bool :=
  Bdir r || r == 50000 || r == 50002 || r == 50140 || r == 50141 || r == 50143 || r == 50144 ||
    r == 50146 || r == 50147

attribute [grind =] Bcor

theorem wr_cornerS : wr Bcor cornerS = true := by
  decide

/-- The previous vertex index. -/
theorem prev_succ (hp : p < n) : ((p + n - 1) % n + 1) % n = p := by
  rcases Nat.eq_zero_or_pos p with rfl | h0
  · rwd [Nat.zero_add, Nat.mod_eq_of_lt (show n - 1 < n by omega), Nat.sub_add_cancel,
      Nat.mod_self]
  · rw [show p + n - 1 = (p - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show p - 1 < n by omega), Nat.sub_add_cancel h0, Nat.mod_eq_of_lt hp]

theorem cornerS_exec (_hG : P.GoodEnv) (hW : P.n + 3 ≤ W) {c : Config} (hw : WordsBounded W c)
 (hmd : c.nmem (c.nreg 83000 + 1) = bit) (hD : c.nreg 83000 + 1 ≤ W)
    (hp : c.nreg 83005 < P.n) (h23 : c.nreg 83023 = 1) :
    runs P W cornerS c 50 c',
      c'.SymPtIn 50140 (.vtx (iIdx bit P.n ((c.nreg 83005 + P.n - 1) % P.n))) ∧
      c'.SymPtIn 50143 (.vtx (iIdx bit P.n (c.nreg 83005))) ∧
      c'.SymPtIn 50146 (.vtx (iIdx bit P.n ((c.nreg 83005 + 1) % P.n))) := by
  set p := c.nreg 83005
  have hn : 0 < P.n := by omega
  set pe := (p + P.n - 1) % P.n with hpe
  have hpeL : pe < P.n := Nat.mod_lt _ hn
  obtain ⟨c₁, k₁, e₁, hk₁, q1⟩ : runs P W (block [.copyN 50000 83000, .constN 50032 1] ;;
        .ifLtN 83005 83023 (block [.inputSize 50002, .subN 50002 50002 50032])
          (.instr (.subN 50002 83005 50032))) c 6 c₁,
    (c₁.nreg 50000 = c.nreg 83000 ∧ c₁.nreg 50002 = pe ∧ c₁.nmem = c.nmem ∧
        c₁.nreg 83005 = p) := by
    refine spec_seq ?_
    obtain ⟨c', k', e', hk', p00, p32, pm, p05, p23⟩ : runsEq P W (block [.copyN 50000 83000, .constN 50032 1]) c 2 c',
      c'.nreg 50000 = c.nreg 83000 ∧ c'.nreg 50032 = 1 ∧ c'.nmem = c.nmem ∧
        c'.nreg 83005 = c.nreg 83005 ∧ c'.nreg 83023 = c.nreg 83023 := by
      exec_block
      all_goals grind
    refine ⟨c', k', e', ?_⟩
    have w' := e'.wb_right
    by_cases h0 : c'.nreg 83005 < c'.nreg 83023
    · refine spec_ifLtN_true h0 ?_
      have hp0 : p = 0 := by omega
      exec_block
      · omega
      · refine ⟨by omega, by grind, ?_, pm, by grind⟩
        config_simp
        rwd [p32, hpe, hp0, Nat.zero_add, Nat.mod_eq_of_lt]
    · refine spec_ifLtN_false h0 (spec_instr (auto Exec.subN) fun _ => ?_)
      have hp1 : 0 < p := by omega
      refine ⟨by omega, by grind, ?_, pm, by grind⟩
      config_simp
      rwd [p32, p05, hpe, show p + P.n - 1 = (p - 1) + P.n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt]
  obtain ⟨q00⟩ := q1
  obtain ⟨c₂, k₂, e₂, hk₂⟩ := auto intIdx_exec hW c₁ e₁.wb_right
  have w₂ := e₂.wb_right
  have f₂ := exec_frameB e₂ wr_intIdx
  have q05' : c₂.nreg 83005 = p := by grind
  have q00' : c₂.nreg 50000 = c.nreg 83000 := by
    grind
  obtain ⟨c₃, k₃, e₃, hk₃⟩ : runsEq P W (block [.copyN 50141 50041, .copyN 50144 50044, .copyN 50002 83005]) c₂ 3 c₃,
    c₃.nreg 50141 = c₂.nreg 50041 ∧ c₃.nreg 50144 = c₂.nreg 50044 ∧
      c₃.nreg 50002 = c₂.nreg 83005 ∧ c₃.nreg 50000 = c₂.nreg 50000 ∧ c₃.nmem = c₂.nmem := by
    exec_block
    grind
  obtain ⟨c₄, k₄, e₄, hk₄⟩ := auto intIdx_exec hW c₃ e₃.wb_right
  have f₄ := exec_frameB e₄ wr_intIdx
  obtain ⟨c₅, k₅, e₅, hk₅, u147, u140, u143, u146, u141⟩ : runsEq P W (block [.copyN 50147 50044, .constN 50140 0, .constN 50143 0, .constN 50146 0]) c₄ 4 c₅,
    c₅.nreg 50147 = c₄.nreg 50044 ∧ c₅.nreg 50140 = 0 ∧ c₅.nreg 50143 = 0 ∧
      c₅.nreg 50146 = 0 ∧ c₅.nreg 50141 = c₄.nreg 50141 ∧ c₅.nreg 50144 = c₄.nreg 50144 := by
    have w₄ := e₄.wb_right
    exec_block
    all_goals grind
  refine ⟨c₅, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅, by omega, ⟨u140, ?_⟩, ⟨u143, ?_⟩,
    ⟨u146, ?_⟩⟩
  all_goals grind [prev_succ]


/-! ## Combining -/

/-- `50210 := (o ∧ n ∧ p) ∨ (¬ o ∧ (n ∨ p))` for the bits `o = 50150`, `n = 50130`,
`p = 50131`. -/
def combineS : Stmt :=
  .instr (.constN 50210 0) ;; .ifLtN 50150 83023
    (.ifLtN 50130 83023 (.ifLtN 50131 83023 .skip (setB 50210)) (setB 50210))
    (.ifLtN 50130 83023 .skip (.ifLtN 50131 83023 .skip (setB 50210)))

theorem combineS_exec {c : Config} (hw : WordsBounded W c) (hW1 : 1 ≤ W) (h23 : c.nreg 83023 = 1)
    {po pn pp : Prop} (ho : BitIs c 50150 po) (hn : BitIs c 50130 pn) (hp : BitIs c 50131 pp) :
    runs P W combineS c 8 c', BitIs c' 50210 ((po ∧ pn ∧ pp) ∨ (¬ po ∧ (pn ∨ pp))) ∧
      keeps c' c [50210] := by
  have e₁ := auto Exec.constN (P := P) hw 50210 0
  set c₁ := { c with nreg := upd c.nreg 50210 0 }
  have g : keeps c₁ c [50210] := by grind
  have h23' : c₁.nreg 83023 = 1 := by grind
  have h10 : c₁.nreg 50210 = 0 := by grind
  refine spec_seq ⟨c₁, 1, e₁, ?_⟩
  rcases bit01 (ho.of_eq (auto g 50150)) with ⟨qo, no⟩ | ⟨qo, no⟩ <;>
  rcases bit01 (hn.of_eq (auto g 50130)) with ⟨qn, nn⟩ | ⟨qn, nn⟩ <;>
  rcases bit01 (hp.of_eq (auto g 50131)) with ⟨qp⟩ | ⟨qp⟩
  all_goals
    repeat (first
      | (refine spec_ifLtN_true (by omega) ?_)
      | (refine spec_ifLtN_false (by omega) ?_))
  all_goals first
    | exact spec_skip e₁.wb_right (by grind [BitIs])
    | exact spec_instr (auto Exec.constN e₁.wb_right) (by grind [BitIs])


/-! ## The sector test -/

theorem primReg (h : (10000 ≤ r ∧ r < 20000) ∨ (50000 ≤ r ∧ r < 60000)) :
    bandOf r ∈ primBands ∧ r ≠ ALLOC := by
  grind

/-- Reset a turn code other than `1` to `0`. -/
def fixBit : Stmt := .ifLtN 83023 50210 (.instr (.constN 50210 0)) .skip

/-- The vertex case of the interior sector test. -/
def iVertexLeft : Stmt :=
  tTurnN ;; copyBit 50130 ;; tTurnP ;; copyBit 50131 ;; cornerS ;;
    kbit 50140 50143 50146 2 50150 ;; combineS

/-- **The sector test of the interior model.** -/
def iLeft : Stmt := .ifLtN 83006 83023 iVertexLeft (tTurnN ;; fixBit)

theorem interior_vtx (hbit : bit = 1 ↔ P.sheared.LeftInside)
    (hq : q < P.n) : P.sheared.interiorModel.W.vtx q = P.sheared.vtx (iIdx bit P.n q) :=
  interior_wa hbit hq

theorem iIdx_inj (hp : p < n) (hq : q < n) (h : iIdx bit n p = iIdx bit n q) :
    p = q := by
  grind

theorem wr_combineS : wr (fun q => q == 50210) combineS = true := by decide

theorem iLeft_ok_vertex (hE : TGood P W M N c₀) (hI : TInv W c₀ c)
    (hM : M = P.sheared.interiorModel) (hbit : c₀.nmem (c₀.nreg 83000 + 1) = 1 ↔
      P.sheared.LeftInside) (hv : c₀.nreg 83006 = 0)
    (hroom : c.nreg ALLOC + 11000 ≤ W) :
    ∃ c' k, Exec P W iVertexLeft c c' k ∧ k ≤ 11000 ∧
      BitIs c' 50210 (LeftB M P c₀.xOf (c₀.nreg 83008)) ∧ TStep W c₀ c c' k := by
  have hG := hE.hG
  have hWn : P.n + 3 ≤ W := by have := hE.hW; grind
  have hn3 := hG.1.1
  have_hQn
  have hn : M.W.n = P.n := by rw [hM]; exact interior_n
  have hp : c₀.nreg 83005 < P.n := by rw [← hn]; exact hE.hxe
  set bit := c₀.nmem (c₀.nreg 83000 + 1)
  obtain ⟨c₁, k₁, e₁, hk₁, t₁, s₁⟩ := auto turn_ok.1 P W M N c₀ c
  have f₁ := exec_frameB e₁ wr_tTurnN
  obtain ⟨c₂, k₂, e₂, hk₂, b₂0, b₂, s₂, f₂⟩ := auto copyBit_exec (P := P) (r := 50130) _
    s₁.1
  -- the previous turn
  obtain ⟨c₃, k₃, e₃, hk₃, t₃, s₃⟩ := turn_ok.2 P W M N c₀ c₂ hE s₂.1 hv
    (by have := s₂.2.1.2.2.2.2.2.2; grind)
  have f₃ := exec_frameB e₃ wr_tTurnP
  obtain ⟨c₄, k₄, e₄, hk₄, b₄0, b₄, s₄, f₄⟩ := auto copyBit_exec (P := P) (r := 50131) _
    s₃.1
  have hA₄ : c₄.nreg ALLOC ≤ c.nreg ALLOC + (k₁ + k₂ + k₃ + k₄) := by
    have := s₂.2.1.2.2.2.2.2.2; have := s₄.2.1.2.2.2.2.2.2; grind
  have hI₄ := s₄.1
  have i5 := auto hI₄.hin 83005
  obtain ⟨c₅, k₅, e₅, hk₅, y40, y43, y46⟩ := auto cornerS_exec hG hWn hI₄.hw (show c₄.nmem (c₄.nreg 83000 + 1) = bit by
      rwd [hI₄.hin, hI₄.hm _ (by have := hE.hwfMD.1; omega)]) (by
      have := (hI₄.modelDesc hE).2.1; omega)
    _ hI₄.h23
  rw [i5] at y40 y43 y46
  have f₅ := exec_frameB e₅ wr_cornerS
  have s₅ := hI₄.stepB e₅.wb_right f₅ (fun r hr => primReg (by
    simp only [Bcor, Bdir, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hr; omega)) k₅
  -- the orientation
  set p := c₀.nreg 83005
  set pe := (p + P.n - 1) % P.n
  set pb := (p + 1) % P.n
  have hpe : pe < P.n := auto Nat.mod_lt
  have hpb : pb < P.n := auto Nat.mod_lt
  obtain ⟨c₆, k₆, e₆, hk₆, f₆, o₆0, o₆⟩ := auto kbit_exec hG hWn c₅ e₅.wb_right (op := 2) (dst := 50150)
    (sa := .vtx (iIdx bit P.n pe)) (sb := .vtx (iIdx bit P.n p)) (sd := .vtx (iIdx bit P.n pb))
    _ _ _ _ _
    (show (iIdx bit P.n pe) < P.n from iIdx_lt hpe) (show (iIdx bit P.n p) < P.n from iIdx_lt hp)
    (show (iIdx bit P.n pb) < P.n from iIdx_lt hpb) y40 y43 y46
  have s₆ := s₅.1.stepB e₆.wb_right f₆ (fun r hr => auto primReg) k₆
  -- the combination
  obtain ⟨c₇, k₇, e₇, hk₇, bit₇, -⟩ := auto combineS_exec (P := P) e₆.wb_right _
    s₆.1.h23 ⟨o₆0, o₆⟩ (auto BitIs.of_eq ⟨b₂0, b₂⟩) (auto BitIs.of_eq ⟨b₄0, b₄⟩)
  refine ⟨c₇, k₁ + (k₂ + (k₃ + (k₄ + (k₅ + (k₆ + k₇))))),
    e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇, by omega, ?_,
    s₁.trans (s₂.trans (s₃.trans (s₄.trans (s₅.trans (s₆.trans (s₆.1.stepB e₇.wb_right (exec_frameB e₇ wr_combineS) (fun r hr => auto primReg) k₇))))))⟩
  refine ⟨bit₇.1, bit₇.2.trans ?_⟩
  -- the corner in terms of the walk
  have wv : M.W.vtx p = P.sheared.vtx (iIdx bit P.n p) := by grind [interior_vtx]
  have wb : M.W.vtx ((p + 1) % M.W.n) = P.sheared.vtx (iIdx bit P.n pb) := by
    grind [interior_vtx]
  have wa : M.W.vtx ((p + M.W.n - 1) % M.W.n) = P.sheared.vtx (iIdx bit P.n pe) := by
    grind [interior_vtx]
  have hne : ∀ q, q < P.n → q ≠ p → (P.sheared.vtx (iIdx bit P.n q)).2 ≠
      (P.sheared.vtx (iIdx bit P.n p)).2 := fun q hq hqp => (distinct_Qof hG) _ _ (by rw [hQn]; exact iIdx_lt hq)
    (by rw [hQn]; exact iIdx_lt hp) fun h => hqp (auto iIdx_inj)
  have hbp : pb ≠ p := by
    intro h
    simp only [pb] at h
    rcases Nat.lt_or_ge (p + 1) P.n with h1 | h1
    · rw [Nat.mod_eq_of_lt h1] at h; omega
    · rw [show p + 1 = P.n by omega, Nat.mod_self] at h; omega
  rw [left_vertex_iff (WalkKey.param_of_code_zero hv) (by
      show (M.W.vtx ((p + 1) % M.W.n)).2 ≠ (M.W.vtx p).2
      grind) (by
      show (M.W.vtx ((p + M.W.n - 1) % M.W.n)).2 ≠ (M.W.vtx p).2
      grind [prev_succ])]
  show _ ↔ (0 < sideCross (M.W.vtx ((p + 1) % M.W.n) - M.W.vtx p)
      (M.W.vtx ((p + M.W.n - 1) % M.W.n) - M.W.vtx p) ∧ _) ∨
    (¬ 0 < sideCross (M.W.vtx ((p + 1) % M.W.n) - M.W.vtx p)
      (M.W.vtx ((p + M.W.n - 1) % M.W.n) - M.W.vtx p) ∧ _)
  rw [show sideCross (M.W.vtx ((p + 1) % M.W.n) - M.W.vtx p)
      (M.W.vtx ((p + M.W.n - 1) % M.W.n) - M.W.vtx p) =
      det (P.sheared.vtx (iIdx bit P.n pe)) (P.sheared.vtx (iIdx bit P.n p))
        (P.sheared.vtx (iIdx bit P.n pb)) by
      rw [wb, wv, wa, Chazelle.Chain.sideCross_corner]]
  simp only [SymPt.eval, SignTest]
