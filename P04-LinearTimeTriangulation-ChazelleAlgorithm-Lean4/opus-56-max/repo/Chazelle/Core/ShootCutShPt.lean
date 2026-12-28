module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepPrimAbs
public import Chazelle.Core.ShootCutBox

/-!
# WP-G, part 40: the point record of a walk position (`ptKey`)

The ray-shooter compares the points of walk positions of a chain model with the origin of the
ray: abscissae and ordinates.  The primitive `ptKey` (calling convention of the sweep primitives,
`SweepPrim.prim_meets`) takes a walk position `x = (e, h)` of `chainModel C` (`50201`, `50202`)
and returns in `50210 …` a **point record** of its point `z`:

* `50210 … 50213`: an abscissa record of `z.1` (`SweepPrim.AbsRec`);
* `50214`, `50215`: an **ordinate record** of `z.2` (`HRec`): kind `0` (`-R`), `2` (`R`), or `1`
  and a vertex of `Q` at the height of `z` (`|z.2| < R`);
* `50216 … 50219`: flag `1` and a symbolic point of `Q` whose point is `z` (for a vertex of the
  chain and a point inside a tour edge), or flag `0` (the box and the slit).

The input may be a vertex of the box (height code `0`), or any position of the walk proper
strictly inside the height range of the box.
-/

namespace Chazelle.Core.ShootCut

open Machine Machine.Stmt Programs SignK SweepPrim

@[expose] public section

/-! ## Records -/

variable {r r' k e hc n f i : ℕ}

/-- **An ordinate record** at `r`: kind `0` (`y = -R`), `2` (`y = R`), or `1` and a vertex of
`Q` at height `y`, `|y| < R`. -/
def HRec (P : Polygon) (c : Config) (r : ℕ) (y R : ℝ) : Prop :=
  (c.nreg r = 0 ∧ y = -R) ∨ (c.nreg r = 2 ∧ y = R) ∨
    (c.nreg r = 1 ∧ |y| < R ∧ c.nreg (r + 1) < P.n ∧ y = (P.sheared.vtx (c.nreg (r + 1))).2)

/-- **A symbolic record** at `r`: flag `1` and a symbolic point of `Q` whose point is `z`. -/
def FRec (P : Polygon) (c : Config) (r : ℕ) (z : Point) : Prop :=
  c.nreg r = 1 → ∃ s, c.SymPtIn (r + 1) s ∧ s.Lt P.n ∧ s.eval P.sheared = z

/-- The point record of `z` at `50210`. -/
def PtRec (P : Polygon) (c : Config) (z : Point) (R : ℝ) : Prop :=
  AbsRec P c 50210 z.1 R ∧ HRec P c 50214 z.2 R ∧ FRec P c 50216 z

theorem absRec_copy' {P : Polygon} {c c' : Config} {x R : ℝ} (h : AbsRec P c r x R)
    (h0 : c'.nreg r' = c.nreg r) (h1 : c'.nreg (r' + 1) = c.nreg (r + 1))
    (h2 : c'.nreg (r' + 2) = c.nreg (r + 2)) (h3 : c'.nreg (r' + 3) = c.nreg (r + 3)) :
    AbsRec P c' r' x R := by
  obtain_hR
  · grind
  · grind
  · refine_inr

/-! ## The machine -/

/-- The ordinate kind and the symbolic flag of a box vertex. -/
def hyV (k : ℕ) : Stmt := block [.constN 50214 k, .constN 50216 0]

/-- A vertex of the box on the line of the slit (`0` or `5`). -/
def ptTopV : Stmt := absTop ;; hyV 2

/-- A box corner: constant abscissa and ordinate kinds. -/
def hxy (x y : ℕ) : Stmt := block [.constN 50210 x, .constN 50214 y, .constN 50216 0]

/-- The vertices of the box (`e < 6`, code `0`). -/
def ptBoxV : Stmt :=
  .ifLtN 50201 50032 ptTopV
    (.ifLtN 50201 50082 (hxy 0 2)
      (.ifLtN 50201 50083 (hxy 0 0)
        (.ifLtN 50201 50084 (hxy 2 0)
          (.ifLtN 50201 50085 (hxy 2 2) ptTopV))))

/-- A position inside a vertical edge of the box block (`1`, `3`, `5`). -/
def ptBoxS : Stmt :=
  block [.constN 50214 1, .subN 50215 50202 50032, .constN 50216 0] ;;
    .ifLtN 50201 50082 (.instr (.constN 50210 0))
      (.ifLtN 50201 50084 (.instr (.constN 50210 2)) absTop)

/-- A vertex of the tour. -/
def ptVtx : Stmt :=
  .instr (.subN 50120 50201 50081) ;; tvLoad 50211 ;;
    block [.constN 50210 1, .copyN 50217 50211, .copyN 50218 50212, .copyN 50219 50213,
        .constN 50216 1, .constN 50214 1] ;;
      .ifLtN 50211 50032 (.instr (.copyN 50215 50212)) (.instr (.copyN 50215 50213))

/-- The ordinate of a position inside a walk edge, and its symbolic flag. -/
def hyI (f : ℕ) : Stmt := block [.constN 50214 1, .subN 50215 50202 50032, .constN 50216 f]

/-- Inside a tour edge. -/
def ptTour : Stmt :=
  absTour ;; hyI 1 ;;
    block (copies [(50217, 50211), (50218, 50212), (50219, 50213)])

/-- Inside a tour edge or the up-slit edge. -/
def ptInt : Stmt :=
  block [.subN 50120 50201 50081, .addN 50143 50053 50053] ;;
    .ifLtN 50120 50143 ptTour (absTop ;; hyI 0)

/-- **The primitive `ptKey`.** -/
def ptKey : Stmt :=
  pHead ;; .ifLtN 50201 50081 (.ifLtN 50202 50032 ptBoxV ptBoxS) (classify .skip ptVtx ptInt)

theorem wr_ptKey : wr Bprim ptKey = true := by decide

/-! ## The box vertices -/

variable {P : Polygon} {W : ℕ} {H : Host} {C : Chain}

theorem hyV_exec (c : Config) (hw : WordsBounded W c) (hW : 3 ≤ W) (hk : k ≤ 2) :
    runsEq P W (hyV k) c 2 c', c'.nreg 50214 = k ∧ c'.nreg 50216 = 0 ∧
      keeps c' c [50214, 50216] := by
  exec_block
  all_goals grind

theorem abs_top_lt (C : Chain) : |C.top.1| < C.radius :=
  lt_of_le_of_lt (C.abs_le_coordBound_of_mem_set C.top_mem_set).1 C.coordBound_lt_radius

/-- The point of a box vertex. -/
theorem pos_box_vtx (C : Chain) (Q : Polygon) (e : ℕ) :
    C.model.pos Q ⟨e, 0⟩ = (C.sideWalk C.sideBeta).vtx e := by
  rw [pos_eq_sidePt, show C.model.param Q ⟨e, 0⟩ = 0 from rfl,
    Chazelle.Chain.sidePt_zero]; rfl

section
variable (c : Config)

theorem ptTopV_exec (hE : CEnv P W H C c) :
    runs P W ptTopV c (27 * H.length + 47) c', PtRec P c' (C.top.1, C.radius) C.radius := by
  obtain ⟨c₁, k₁, e₁, hk₁⟩ := absTop_exec c hE
  obtain ⟨c₂, k₂, e₂, hk₂⟩ := auto hyV_exec (P := P) c₁ e₁.wb_right (by have := hE.hW; omega)
    (k := 2)
  refine ⟨c₂, _, e₁ ;; e₂, by omega, by grind [absRec_copy'],
    auto Or.inr, fun h => by omega⟩

theorem hxy_exec (hw : WordsBounded W c) (hW : 3 ≤ W) {x y : ℕ} (hx : x = 0 ∨ x = 2)
    (hy : y = 0 ∨ y = 2) {pt : Point} (hR : 0 < C.radius) (px0 : x = 0 → pt.1 = -C.radius)
    (px2 : x = 2 → pt.1 = C.radius) (py0 : y = 0 → pt.2 = -C.radius)
    (py2 : y = 2 → pt.2 = C.radius) :
    runsEq P W (hxy x y) c 3 c', PtRec P c' pt C.radius := by
  obtain ⟨c'⟩ : runsEq P W (hxy x y) c 3 c',
    c'.nreg 50210 = x ∧ c'.nreg 50214 = y ∧ c'.nreg 50216 = 0 := by
    exec_block
    all_goals grind
  grind [PtRec, HRec, AbsRec, FRec]

theorem ptBoxV_exec (hE : CEnv P W H C c) (h01 : c.nreg 50201 = e)
    (he : e < 6) :
    runs P W ptBoxV c (27 * H.length + 60) c',
      PtRec P c' ((C.sideWalk C.sideBeta).vtx e) C.radius := by
  have hR := C.radius_pos
  have hW := hE.hW
  have hw := hE.wb
  have W3 : 3 ≤ W := by omega
  unfold ptBoxV
  have v1 := C.sideWalk_vtx_one C.sideBeta
  have v2 := C.sideWalk_vtx_two C.sideBeta
  have v3 := C.sideWalk_vtx_three C.sideBeta
  have v4 := C.sideWalk_vtx_four C.sideBeta
  by_cases h0 : e < 1
  · obtain rfl : e = 0 := by omega
    obtain ⟨c', k, ex, hk, pr⟩ := ptTopV_exec c hE
    exact ⟨c', _, .ifLtN_true (by rw [h01, hE.r32]; omega) ex, by omega, by
      exact pr⟩
  have t0 : ¬ c.nreg 50201 < c.nreg 50032 := by rw [h01, hE.r32]; omega
  by_cases h2 : e < 2
  · obtain rfl : e = 1 := by omega
    obtain ⟨c', k, ex, hk, pr⟩ := auto hxy_exec (P := P) c hw W3 (Or.inl rfl)
      (Or.inr rfl) (pt := (C.sideWalk C.sideBeta).vtx 1)
    exact ⟨c', _, .ifLtN_false t0 (.ifLtN_true (by rw [h01, hE.r82]; omega) ex), by omega, pr⟩
  have t1 : ¬ c.nreg 50201 < c.nreg 50082 := by rw [h01, hE.r82]; omega
  by_cases h3 : e < 3
  · obtain rfl : e = 2 := by omega
    obtain ⟨c', k, ex, hk, pr⟩ := auto hxy_exec (P := P) c hw W3 (Or.inl rfl)
      (Or.inl rfl) (pt := (C.sideWalk C.sideBeta).vtx 2)
    exact ⟨c', _, .ifLtN_false t0 (.ifLtN_false t1 (.ifLtN_true (by rw [h01, hE.r83]; omega)
      ex)), by omega, pr⟩
  have t2 : ¬ c.nreg 50201 < c.nreg 50083 := by rw [h01, hE.r83]; omega
  by_cases h4 : e < 4
  · obtain rfl : e = 3 := by omega
    obtain ⟨c', k, ex, hk, pr⟩ := auto hxy_exec (P := P) c hw W3 (Or.inr rfl)
      (Or.inl rfl) (pt := (C.sideWalk C.sideBeta).vtx 3)
    exact ⟨c', _, .ifLtN_false t0 (.ifLtN_false t1 (.ifLtN_false t2 (.ifLtN_true
      (by rw [h01, hE.r84]; omega) ex))), by omega, pr⟩
  have t3 : ¬ c.nreg 50201 < c.nreg 50084 := by rw [h01, hE.r84]; omega
  by_cases h5 : e < 5
  · obtain rfl : e = 4 := by omega
    obtain ⟨c', k, ex, hk, pr⟩ := auto hxy_exec (P := P) c hw W3 (Or.inr rfl)
      (Or.inr rfl) (pt := (C.sideWalk C.sideBeta).vtx 4)
    exact ⟨c', _, .ifLtN_false t0 (.ifLtN_false t1 (.ifLtN_false t2 (.ifLtN_false t3
      (.ifLtN_true (by rw [h01, hE.r85]; omega) ex)))), by omega, pr⟩
  obtain rfl : e = 5 := by omega
  obtain ⟨c', k, ex, hk, pr⟩ := ptTopV_exec c hE
  exact ⟨c', _, .ifLtN_false t0 (.ifLtN_false t1 (.ifLtN_false t2 (.ifLtN_false t3
    (.ifLtN_false (by rw [h01, hE.r85]; omega) ex)))), by omega, by exact pr⟩

end

/-! ## Positions inside a vertical edge of the box block -/

/-- A positive parameter: the point is not a box vertex. -/
theorem box_param_pos' (C : Chain) (Q : Polygon) (he : e < 6)
    (hp : 0 ≤ C.model.param Q ⟨e, hc⟩)
    (hy : |(C.model.pos Q ⟨e, hc⟩).2| < C.radius) :
    0 < C.model.param Q ⟨e, hc⟩ := by
  rcases hp.lt_or_eq with h | h
  · omega
  · exfalso
    have hv : C.model.pos Q ⟨e, hc⟩ = C.model.W.vtx e := by
      rw [pos_eq_sidePt, ← h, Chazelle.Chain.sidePt_zero]
    rcases auto walk_vtx_box C (q := e) with h1 | h1 <;> grind
    all_goals grind

set_option hygiene false

local macro "have_hY" : tactic => `(tactic| (
    have hY : (C.model.pos P.sheared ⟨e, hc⟩).2 = (P.sheared.vtx (hc - 1)).2 := by
      grind [Model.pos, Model.param]))

theorem ptBoxS_exec (c : Config) (hE : CEnv P W H C c) (h01 : c.nreg 50201 = e)
    (h02 : c.nreg 50202 = hc) (he : e < 6) (hc1 : 1 ≤ hc) (hhn : hc ≤ P.n)
    (hp : 0 ≤ C.model.param P.sheared ⟨e, hc⟩)
    (hy : |(C.model.pos P.sheared ⟨e, hc⟩).2| < C.radius) :
    runs P W ptBoxS c (27 * H.length + 60) c',
      PtRec P c' (C.model.pos P.sheared ⟨e, hc⟩) C.radius := by
  have hW := hE.hW
  have hw := hE.wb
  have hne := ne_of_param_pos (auto box_param_pos' C P.sheared)
  -- the ordinate
  have_hY
  obtain ⟨c₁, k₁, e₁, hk₁⟩ : runsEq P W (block [.constN 50214 1,
      .subN 50215 50202 50032, .constN 50216 0]) c 3 c₁,
    c₁.nreg 50214 = 1 ∧
      c₁.nreg 50215 = hc - 1 ∧ c₁.nreg 50216 = 0 ∧
      keeps c₁ c [50214, 50215, 50216] := by
    exec_block
    all_goals first | omega | skip
    refine ⟨rfl, by config_simp, ?_, by config_simp, fun r h1 h2 h3 => ?_⟩
    · config_simp; rw [h02, hE.r32]
    · simp_upd
  have hE₁ := auto hE.frame (auto exec_frameB e₁ (B := fun r => r == 50214 ||
    r == 50215 || r == 50216)) e₁.wb_right
  have q01 : c₁.nreg 50201 = e := by grind
  have hHR : ∀ c' : Config, (agreesOn r c' c₁, 50214 ≤ r → r < 50217) →
      HRec P c' 50214 (C.model.pos P.sheared ⟨e, hc⟩).2 C.radius ∧
        FRec P c' 50216 (C.model.pos P.sheared ⟨e, hc⟩) := by grind [HRec, FRec]
  obtain ⟨-, b1, -, b3, -, b5, -⟩ := C.sidePt_box C.sideBeta
    (C.model.param P.sheared ⟨e, hc⟩)
  have hpt : C.model.pos P.sheared ⟨e, hc⟩ =
      (C.sideWalk C.sideBeta).sidePt e (C.model.param P.sheared ⟨e, hc⟩) := rfl
  have hnot : e ≠ 0 ∧ e ≠ 2 ∧ e ≠ 4 := by
    refine ⟨fun h => hne ?_, fun h => hne ?_, fun h => hne ?_⟩ <;> subst h <;>
      exact auto box_horizontal C
  by_cases h2 : e < 2
  · obtain rfl : e = 1 := by omega
    refine ⟨_, _, e₁ ;; .ifLtN_true (by rw [q01, hE₁.r82]; omega) (auto Exec.constN (P := P) e₁.wb_right 50210 0), by omega,
      ⟨C.radius_pos, by grind⟩, by grind⟩
  by_cases h4 : e < 4
  · obtain rfl : e = 3 := by omega
    refine ⟨_, _, e₁ ;; .ifLtN_false (by rw [q01, hE₁.r82]; omega)
      (.ifLtN_true (by rw [q01, hE₁.r84]; omega) (auto Exec.constN (P := P) e₁.wb_right 50210 2)), by omega,
      ⟨C.radius_pos, by grind⟩, by grind⟩
  obtain rfl : e = 5 := by omega
  obtain ⟨c₂, k₂, e₂, hk₂⟩ := absTop_exec c₁ hE₁
  refine ⟨c₂, _, e₁ ;; .ifLtN_false (by rw [q01, hE₁.r82]; omega)
    (.ifLtN_false (by rw [q01, hE₁.r84]; omega) e₂), by omega, by grind,
    hHR _ fun r h1 h2 => (exec_frameB e₂ (B := fun r => Btv 50211 r || r == 50120 || r == 50210)
      (by decide)).1 r (by interval_cases r <;> decide)⟩

/-! ## Tour vertices -/

/-- The height index of a symbolic point. -/
def hIdx : SymPt → ℕ
  | .vtx k => k
  | .onEdge _ h => h

theorem hIdx_lt {s : SymPt} (h : s.Lt n) : hIdx s < n := by
  cases s with
  | vtx k => exact h
  | onEdge e h' => exact h.2

theorem hIdx_snd (Q : Polygon) (s : SymPt) : (s.eval Q).2 = (Q.vtx (hIdx s)).2 := by
  cases s <;> rfl

section
variable (c : Config)

theorem ptVtx_exec (hE : CEnv P W H C c) (h01 : c.nreg 50201 = e)
    (he6 : 6 ≤ e) (hen : e < 2 * C.m + 7) (hpar : C.model.param P.sheared ⟨e, hc⟩ = 0) :
    runs P W ptVtx c (27 * H.length + 60) c',
      PtRec P c' (C.model.pos P.sheared ⟨e, hc⟩) C.radius ∧ c'.nreg 50216 = 1 := by
  have hW := hE.hW
  have_e₁_2
  have_hv_3
  have hb := C.abs_le_coordBound_of_mem_set (show C.model.W.vtx (e - 6 + 6) ∈ C.set by
      rwd [walk_vtx_tour]; exact C.vertex_mem_set (C.sideIdx_le _ _))
  have hlt := C.coordBound_lt_radius
  have s32 := hE₂.r32
  obtain ⟨c₃, k₃, e₃, hk₃, q10, q17, q18, q19, q16⟩ : runsEq P W (block [.constN 50210 1, .copyN 50217 50211, .copyN 50218 50212, .copyN 50219 50213,
        .constN 50216 1, .constN 50214 1]) c₂ 6 c₃,
    c₃.nreg 50210 = 1 ∧
      c₃.nreg 50217 = c₂.nreg 50211 ∧ c₃.nreg 50218 = c₂.nreg 50212 ∧
      c₃.nreg 50219 = c₂.nreg 50213 ∧ c₃.nreg 50216 = 1 ∧ c₃.nreg 50214 = 1 ∧
      keeps c₃ c₂ [50210, 50217, 50218, 50219, 50216, 50214] := by
    have hw₂ := e₂.wb_right
    exec_block
    all_goals grind
  have g : agreesOn r c₃ c₂, 50211 ≤ r → r < 50214 := by grind
  have isp₃ := auto symPtIn_of_eq
  have c32 : c₃.nreg 50032 = 1 := by grind
  obtain ⟨c₄, k₄, e₄, hk₄, q15, r₄⟩ : runs P W (.ifLtN 50211 50032
      (.instr (.copyN 50215 50212)) (.instr (.copyN 50215 50213))) c₃ 3 c₄,
    c₄.nreg 50215 = hIdx sp ∧ keeps c₄ c₃ [50215] := by
    cases sp with
    | vtx k =>
      obtain ⟨i0, i1⟩ := isp₃
      exact ⟨_, _, auto .ifLtN_true _ (Exec.copyN e₃.wb_right _ _), by norm_num,
        by simp [i1, hIdx], by grind⟩
    | onEdge e' h' =>
      obtain ⟨i0, i1, i2⟩ := isp₃
      exact ⟨_, _, auto .ifLtN_false _ (Exec.copyN e₃.wb_right _ _), by norm_num,
        by simp [i2, hIdx], by grind⟩
  refine ⟨c₄, _, e₁ ;; e₂ ;; e₃ ;; e₄, by omega, ⟨⟨C.radius_pos, Or.inr (Or.inr
    ⟨by grind, by grind, sp,
      auto symPtIn_of_eq, lsp, by grind⟩)⟩,
    Or.inr (Or.inr ⟨by grind, by grind,
      by rw [q15]; exact hIdx_lt lsp, by rw [q15, hv, ← vsp, hIdx_snd]⟩),
    fun _ => ⟨sp, auto symPtIn_of_eq (NFLoc.symPtIn_copy isp q17 q18 q19), lsp, by grind⟩⟩,
    by grind⟩

/-! ## Positions inside a tour edge or the up-slit edge -/

theorem hyI_exec (hw : WordsBounded W c) (hW : 3 ≤ W) (h32 : c.nreg 50032 = 1)
 (hf : f ≤ 1) :
    runsEq P W (hyI f) c 3 c', c'.nreg 50214 = 1 ∧
      c'.nreg 50215 = c.nreg 50202 - 1 ∧ c'.nreg 50216 = f ∧
      keeps c' c [50214, 50215, 50216] := by
  exec_block
  all_goals grind

/-- **The symbolic point inside a tour edge.** -/
theorem absTour_exec' (hE : CEnv P W H C c) (hreg : HostRegular P.n H)
    (h20 : c.nreg 50120 = i) (h02 : c.nreg 50202 = hc) (hi : i < 2 * C.m)
    (ht : 0 < C.model.param P.sheared ⟨i + 6, hc⟩) (hhn : hc ≤ P.n) :
    runs P W absTour c (60 * H.length + 150) c', c'.nreg 50210 = 1 ∧
      c'.nreg 50202 = hc ∧ c'.nreg 50032 = 1 ∧ ∃ E, E < P.n ∧
        c'.SymPtIn 50211 (.onEdge E (hc - 1)) ∧
        (SymPt.onEdge E (hc - 1)).eval P.sheared = C.model.pos P.sheared ⟨i + 6, hc⟩ := by
  have hW := hE.hW
  have hNn := hE.n_eq
  have hNW := hE.NW
  have hmN := C.m_lt
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, hE₂, s₁, i₁, l₁, v₁, x₁⟩ := auto tvLoad_exec c hE h20
    hi.le (dst := 50130)
  have e₃ := Exec.addN (P := P) e₂.wb_right 50120 50120 50032
    (by rw [auto f₂.1, h20, hE₂.r32]; omega)
  set c₃ := { c₂ with nreg := upd c₂.nreg 50120 (c₂.nreg 50120 + c₂.nreg 50032) }
    with hc₃
  obtain ⟨c₄, k₄, e₄, hk₄, f₄, hE₄, s₂, i₂, l₂, v₂, x₂⟩ := auto tvLoad_exec c₃ (hE₂.step e₃ (by decide)) (i := i + 1)
    (by rw [hc₃]; simp [f₂.1 _ (by decide : Btv 50130 50120 = false) ▸ h20, hE₂.r32])
    _ (dst := 50136)
  obtain ⟨c₅, k₅, e₅, hk₅, v₅, r₅⟩ := auto edgeIdxS_exec c₄ e₄.wb_right _
    hE₄.r32 (symPtIn_keep (auto symPtIn_of_eq) f₄
      (by intro j h1 h2; interval_cases j <;> decide)) i₂ l₁ l₂
  have q02 : c₅.nreg 50202 = hc := by
    rwd [r₅, f₄.1, hc₃]
    simp only [Config.nreg_mk]
    rwd [upd_other, f₂.1, h02]
  have q32 : c₅.nreg 50032 = 1 := by
    rwd [r₅, hE₄.r32]
  obtain ⟨hEi, hx⟩ := auto tour_abs hE.hG hE.hP
  have_hc1_2
  obtain ⟨c₆, k₆, e₆, hk₆, q⟩ : runsEq P W outE c₅ 4 c₆,
    (c₆.nreg 50210 = 1 ∧ c₆.SymPtIn 50211 (.onEdge (hostEdgeIdx P.n s₁ s₂) (hc - 1)) ∧
        c₆.nreg 50202 = hc ∧ c₆.nreg 50032 = 1) := by
    unfold outE
    have hw₅ := e₅.wb_right
    exec_block
    all_goals grind [Config.SymPtIn]
  obtain ⟨q10, q11, q02', q32'⟩ := q
  -- the ordinate of the point
  have hY : (C.model.pos P.sheared ⟨i + 6, hc⟩).2 = (P.sheared.vtx (hc - 1)).2 := by
    rw [Model.pos_snd (ne_of_param_pos ht)]
    obtain_h_2
    rfl
  refine ⟨c₆, _, e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆, by omega, q10, q02', q32', _, hEi,
    q11, ?_⟩
  grind [SymPt.eval]

theorem ptInt_exec (hE : CEnv P W H C c) (hreg : HostRegular P.n H)
    (h01 : c.nreg 50201 = e) (h02 : c.nreg 50202 = hc) (he6 : 6 ≤ e) (hen : e < 2 * C.m + 7)
    (ht : 0 < C.model.param P.sheared ⟨e, hc⟩) (ht1 : C.model.param P.sheared ⟨e, hc⟩ < 1)
    (hhn : hc ≤ P.n) :
    runs P W ptInt c (60 * H.length + 200) c',
      PtRec P c' (C.model.pos P.sheared ⟨e, hc⟩) C.radius ∧
      (e < 2 * C.m + 6 → c'.nreg 50216 = 1) := by
  have hW := hE.hW
  have hm1 := C.one_le
  have hNW := hE.NW
  have hNn := hE.n_eq
  have hmN := C.m_lt
  have hne := ne_of_param_pos ht
  have_hc1_2
  have_hY
  obtain_c₁
  have_hE₁
  have q02 : c₁.nreg 50202 = hc := by grind
  by_cases hlt : e - 6 < 2 * C.m
  · obtain ⟨c₂, k₂, e₂, hk₂, o10, o02, o32, E, hE', o11, hv⟩ := auto absTour_exec' c₁
    rw [show e - 6 + 6 = e by omega] at hv
    obtain ⟨c₃, k₃, e₃, hk₃⟩ := auto hyI_exec (P := P) c₂ e₂.wb_right _
      o32 le_rfl
    obtain ⟨c₄, e₄, v₄, f₄⟩ := auto copies_exec (P := P) [(50217, 50211), (50218, 50212),
      (50219, 50213)] c₃ e₃.wb_right
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at v₄
    obtain ⟨v17, v18, v19⟩ := v₄
    have hb := C.abs_le_coordBound_of_mem_set (show C.model.pos P.sheared ⟨e, hc⟩ ∈ C.set by
        rw [pos_eq_sidePt]
        rw [show e = e - 6 + 6 by omega] at ht ht1 ⊢
        exact auto C.sideWalk_tour_pt_mem _ hlt.le _ ht.le)
    have hl := C.coordBound_lt_radius
    have o11'' :=
      symPtIn_of_eq (auto symPtIn_of_eq) fun j h1 h2 => auto (show ∀ r, r ≠ 50217 → r ≠ 50218 → r ≠ 50219 → c₄.nreg r = c₃.nreg r by grind) j
    have lt : (SymPt.onEdge E (hc - 1)).Lt P.n := ⟨hE', by omega⟩
    refine ⟨c₄, _, e₁ ;; auto .ifLtN_true _ (e₂ ;; e₃ ;; e₄),
      by grind,
      ⟨⟨C.radius_pos, by grind⟩,
      auto Or.inr,
      fun _ => ⟨_, NFLoc.symPtIn_copy (auto symPtIn_of_eq) v17 v18 v19, lt, hv⟩⟩,
      by grind⟩
  · have_he
    obtain ⟨c₂, k₂, e₂, hk₂⟩ := absTop_exec c₁ hE₁
    have f₂ := exec_frameB e₂ (B := fun r => Btv 50211 r || r == 50120 || r == 50210)
      (by decide)
    have o02 : c₂.nreg 50202 = hc := by rwd [f₂.1, q02]
    obtain ⟨c₃, k₃, e₃, hk₃⟩ := auto hyI_exec (P := P) c₂ e₂.wb_right _
      (by rwd [f₂.1, hE₁.r32]) (f := 0)
    -- the point on the up-slit edge
    subst_he
    have hpt : C.model.pos P.sheared ⟨2 * C.m + 6, hc⟩ =
        (C.top.1, C.top.2 + C.model.param P.sheared ⟨2 * C.m + 6, hc⟩ *
          (C.radius - C.top.2)) := by
      exact e6
    have htop := C.top_snd_lt_radius
    have htop' := (abs_le.1 (C.abs_le_coordBound_of_mem_set C.top_mem_set).2).1
    have hl := C.coordBound_lt_radius
    have hy : |(C.model.pos P.sheared ⟨2 * C.m + 6, hc⟩).2| < C.radius := by
      rw [hpt, abs_lt]
      constructor <;> nlinarith
    refine ⟨c₃, _, e₁ ;; auto .ifLtN_false _ (e₂ ;; e₃),
      by omega, ⟨?_, auto Or.inr,
      fun h => by omega⟩, by omega⟩
    grind [absRec_copy']

end

/-! ## The contract -/

/-- The input condition of `ptKey`: a position of the walk proper, a box vertex or strictly inside
the height range of the box, and a regular host. -/
def PtIn (P : Polygon) (_ : ℕ) (C : Chain) (c : Config) : Prop :=
  c.nreg 50201 < C.model.W.n ∧
    C.model.ProperPos P.sheared P.n ⟨c.nreg 50201, c.nreg 50202⟩ ∧
    (c.nreg 50202 = 0 ∨
      |(C.model.pos P.sheared ⟨c.nreg 50201, c.nreg 50202⟩).2| < C.radius) ∧
    ∀ H', HostAt c.nmem (c.nmem (c.nreg 50200)) H' → HostRegular P.n H'

/-- The output condition of `ptKey`. -/
def PtOut (P : Polygon) (C : Chain) (c c' : Config) : Prop :=
  PtRec P c' (C.model.pos P.sheared ⟨c.nreg 50201, c.nreg 50202⟩) C.radius ∧
    (6 ≤ c.nreg 50201 → (c.nreg 50201 < 2 * C.m + 6 ∨
      C.model.param P.sheared ⟨c.nreg 50201, c.nreg 50202⟩ = 0) → c'.nreg 50216 = 1)

/-- **Contract of `ptKey`** (at most `15800` steps). -/
theorem ptKey_meets : Meets ptKey primBands (PrimPre PtIn) (PrimPost PtOut)
    (fun _ _ => 15800) := by
  refine prim_meets (by grind) wr_ptKey ?_
  intro P W H C c₀ c hC hE ⟨hen, ⟨hp0, hp1, hhn⟩, hy, hreg⟩ hinp
  have_hn_2
  have hlen := hE.hlen
  have_i01
  set e := c₀.nreg 50201
  set hc := c₀.nreg 50202
  by_cases h6 : e < 6
  · have t0 : c.nreg 50201 < c.nreg 50081 := by rw [i01, hE.r81]; omega
    by_cases hh : hc < 1
    · obtain ⟨c', k, ex, hk⟩ := auto ptBoxV_exec c
      refine ⟨c', _, .ifLtN_true t0 (.ifLtN_true (by rw [i02, hE.r32]; omega) ex), by omega, ?_⟩
      grind [PtOut, pos_box_vtx]
    · obtain ⟨c', k, ex, hk, pr⟩ := auto ptBoxS_exec c
      exact ⟨c', _, .ifLtN_true t0 (.ifLtN_false (by rw [i02, hE.r32]; omega) ex), by omega,
        pr, by omega⟩
  · have hy' : |(C.model.pos P.sheared ⟨e, hc⟩).2| < C.radius := by
      rcases hy with h | h
      · rw [show C.model.pos P.sheared ⟨e, hc⟩ = C.model.W.vtx (e - 6 + 6) by
            grind [Chain.model, pos_box_vtx]]
        exact lt_of_le_of_lt (C.abs_le_coordBound_of_mem_set (by rwd [walk_vtx_tour]; exact C.vertex_mem_set (C.sideIdx_le _ _))).2 C.coordBound_lt_radius
      omega
    obtain ⟨c', k, ex, hk, pr⟩ := classify_exec (Kb := 0) (Kv := 27 * H.length + 60)
      (Ki := 60 * H.length + 200)
      (R := fun c' => PtRec P c' (C.model.pos P.sheared ⟨e, hc⟩) C.radius ∧
        (6 ≤ e → (e < 2 * C.m + 6 ∨ C.model.param P.sheared ⟨e, hc⟩ = 0) →
          c'.nreg 50216 = 1)) c₀ c hE hinp hen
      hp0 hhn hy'
      (fun _ _ _ _ he _ => absurd he h6)
      (fun c₂ hE₂ g₂ h6' hpar => by
        obtain ⟨c', k, ex, hk, pr, fl⟩ := auto ptVtx_exec c₂ hE₂ (auto g₂ 50201)
        exact ⟨c', k, ex, hk, pr, fun _ _ => fl⟩)
      fun c₂ hE₂ g₂ _ h6' hpos => by
        obtain ⟨c', k, ex, hk, pr, fl⟩ := auto ptInt_exec c₂ hE₂ (hreg H hC.1)
          (auto g₂ 50201) (auto g₂ 50202)
        refine ⟨c', k, ex, hk, pr, fun _ h => fl ?_⟩
        rcases h with h | h
        · exact h
        · exact absurd h (ne_of_gt hpos)
    exact ⟨c', _, .ifLtN_false (by rw [i01, hE.r81]; omega) ex, by omega, pr⟩
