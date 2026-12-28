module

public import Chazelle.Auto
public import Chazelle.Core.ShootCutShRec
public import Chazelle.Core.ShootCutShK0

/-!
# WP-G, part 57: the loop over the piece records

After the core, the ray-shooter walks its piece records (`140110`: the record pointer, up to the
end `140100` of the records) and shoots at each piece: a kind-0 piece segment by segment
(`pieceK0`), a kind-1 piece by a query of its Lemma 3.6 structure (`pieceK1`).  The best first
hit so far is kept in `140210 …` (`CandAt`).

* `lpInit_exec`: the set-up (`140334 := 2m + 7`, the record pointer, no candidate);
* `lpLoad_exec`: the nine words of a record into `140250 …`;
* `LpCtx`: the fixed facts of the loop; `LpI`: its invariant; `FrameNK`: a frame without its
  step bound.
-/

namespace Chazelle.Core.ShootCut

open Machine Machine.Stmt Programs SignK NFLoc

@[expose] public section

/-! ## The programs -/

variable {D A₀ m p k : ℕ} {c c₁ c₂ c' : Config}

/-- The set-up of the loop: `140334 := 2m + 7` (from the chain descriptor at `140403`), the
record pointer `140110 := A₀ + 1`, no candidate. -/
def lpInit : Stmt := block [.addN 140113 140403 K1, .addN 140113 140113 K1, .loadN 140112 140113,
  .addN 140114 140112 140112, .constN 140115 7, .addN 140334 140114 140115,
  .addN 140110 140101 K1, .constN 140210 0]

/-- The first five words of a record. -/
def lpLoadA : Stmt := block [.loadN 140250 140110, .addN 140110 140110 K1,
  .loadN 140251 140110, .addN 140110 140110 K1, .loadN 140252 140110, .addN 140110 140110 K1,
  .loadN 140253 140110, .addN 140110 140110 K1, .loadN 140254 140110, .addN 140110 140110 K1]

/-- The last four words of a record. -/
def lpLoadB : Stmt := block [.loadN 140255 140110, .addN 140110 140110 K1,
  .loadN 140256 140110, .addN 140110 140110 K1, .loadN 140257 140110, .addN 140110 140110 K1,
  .loadN 140258 140110, .addN 140110 140110 K1]

/-- A record into `140250 …`. -/
def lpLoad : Stmt := lpLoadA ;; lpLoadB

/-- One piece. -/
def lpBody (query : Stmt) : Stmt := lpLoad ;; .ifLtN 140254 K1 pieceK0 (pieceK1 query)

/-- **The loop over the pieces.** -/
def shLoop (query : Stmt) : Stmt := lpInit ;; .whileLtN 140110 140100 (lpBody query)

/-- The registers written by `lpInit`. -/
def Blpi (r : ℕ) : Bool := decide (140110 ≤ r ∧ r < 140116) || r == 140334 || r == 140210

/-- The registers written by `lpLoad`. -/
def Blpl (r : ℕ) : Bool := decide (140250 ≤ r ∧ r < 140259) || r == 140110

attribute [grind =] Blpi Blpl

theorem wr_lpInit : wr Blpi lpInit = true := by decide

theorem wr_lpLoad : wr Blpl lpLoad = true := by decide

/-! ## The set-up and the loads -/

variable {P : Polygon} {W : ℕ} {H : Host} {C : Chain} {z : Point} {σ : ℝ}

theorem lpInit_exec (c : Config) (hw : WordsBounded W c) (h1 : c.nreg K1 = 1)
    (h403 : c.nreg 140403 = D) (hm : c.nmem (D + 2) = m) (h101 : c.nreg 140101 = A₀)
    (hD : D + 2 ≤ W) (hmW : 2 * m + 7 ≤ W) (hA : A₀ + 1 ≤ W) :
    runsEq P W lpInit c 8 c', c'.nreg 140334 = 2 * m + 7 ∧
      c'.nreg 140110 = A₀ + 1 ∧ c'.nreg 140210 = 0 ∧ FrameB Blpi c c' := by
  obtain ⟨c', k, ex, hk, v34, v10, v210⟩ : runsEq P W lpInit c 8 c',
    c'.nreg 140334 = 2 * m + 7 ∧ c'.nreg 140110 = A₀ + 1 ∧ c'.nreg 140210 = 0 := by
    unfold lpInit
    simp only [K1]
    exec_block
    all_goals grind
  exact ⟨c', k, ex, hk, v34, v10, v210, exec_frameB ex wr_lpInit⟩

theorem lpLoadA_exec (c : Config) (hw : WordsBounded W c) (h1 : c.nreg K1 = 1)
    (h10 : c.nreg 140110 = p) (hp : p + 9 ≤ W) :
    runsEq P W lpLoadA c 10 c', c'.nreg 140110 = p + 5 ∧
      c'.nreg 140250 = c.nmem p ∧ c'.nreg 140251 = c.nmem (p + 1) ∧
      c'.nreg 140252 = c.nmem (p + 2) ∧ c'.nreg 140253 = c.nmem (p + 3) ∧
      c'.nreg 140254 = c.nmem (p + 4) := by
  unfold lpLoadA
  simp only [K1]
  exec_block <;> config_simp <;> grind

theorem lpLoadB_exec (c : Config) (hw : WordsBounded W c) (h1 : c.nreg K1 = 1)
    (h10 : c.nreg 140110 = p) (hp : p + 4 ≤ W) :
    runsEq P W lpLoadB c 8 c', c'.nreg 140110 = p + 4 ∧
      c'.nreg 140255 = c.nmem p ∧ c'.nreg 140256 = c.nmem (p + 1) ∧
      c'.nreg 140257 = c.nmem (p + 2) ∧ c'.nreg 140258 = c.nmem (p + 3) := by
  unfold lpLoadB
  exec_block <;> config_simp <;> grind

theorem lpLoad_exec (c : Config) (hw : WordsBounded W c) (h1 : c.nreg K1 = 1)
    (h10 : c.nreg 140110 = p) (hp : p + 9 ≤ W) :
    runsEq P W lpLoad c 18 c', c'.nreg 140110 = p + 9 ∧
      c'.nreg 140250 = c.nmem p ∧ c'.nreg 140251 = c.nmem (p + 1) ∧
      c'.nreg 140252 = c.nmem (p + 2) ∧ c'.nreg 140253 = c.nmem (p + 3) ∧
      c'.nreg 140254 = c.nmem (p + 4) ∧ c'.nreg 140255 = c.nmem (p + 5) ∧
      c'.nreg 140256 = c.nmem (p + 6) ∧ c'.nreg 140257 = c.nmem (p + 7) ∧
      c'.nreg 140258 = c.nmem (p + 8) ∧ FrameB Blpl c c' := by
  obtain ⟨c₁, k₁, e₁, hk₁, q10, q0⟩ := auto lpLoadA_exec (P := P) c
  have f₁ := auto exec_frameB (B := Blpl)
  obtain ⟨c₂, k₂, e₂, hk₂, u10, u5⟩ := auto lpLoadB_exec (P := P) c₁ e₁.wb_right
  have f₂ := auto exec_frameB (B := fun r => decide (140255 ≤ r ∧ r < 140259) || r == 140110)
  refine ⟨c₂, _, e₁ ;; e₂, by omega, by rw [u10], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    exec_frameB (e₁ ;; e₂) wr_lpLoad⟩ <;> grind

/-! ## The invariant -/

/-- The point set of a piece. -/
noncomputable def pcSetOf (C : Chain) (Q : Polygon) (pc : Pc) : Set Point :=
  C.model.arcSet (C.model.key Q pc.s) (C.model.key Q pc.e)

/-- The point set of a list of pieces. -/
noncomputable def psSet (C : Chain) (Q : Polygon) (l : List Pc) : Set Point :=
  ⋃ pc ∈ l, pcSetOf C Q pc

theorem psSet_nil (C : Chain) (Q : Polygon) : psSet C Q [] = ∅ := by simp [psSet]

theorem psSet_append (C : Chain) (Q : Polygon) (l : List Pc) (pc : Pc) :
    psSet C Q (l ++ [pc]) = psSet C Q l ∪ pcSetOf C Q pc := by
  ext x; simp [psSet, or_comm]

/-- A frame for the bands of the oracles, without its bound on the growth of the allocator. -/
def FrameNK (c c' : Config) : Prop :=
  (agreesOn r c' c, bandOf r ∉ oracleBands → r ≠ ALLOC) ∧
    (∀ r, bandOf r ∉ oracleBands → c'.rreg r = c.rreg r) ∧
    sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
    sameBelow (c.nreg ALLOC) c'.rmem c.rmem ∧ c'.output = c.output ∧
    c.nreg ALLOC ≤ c'.nreg ALLOC

theorem FrameNK.refl (c : Config) : FrameNK c c :=
  ⟨by omega, by grind, by omega, by grind, rfl, le_rfl⟩

theorem FrameNK.step (h₁ : FrameNK c c₁)
    (h₂ : Frame oracleBands c₁ c₂ k) : FrameNK c c₂ := by
  grind [FrameNK]

theorem FrameNK.frame (h : FrameNK c c')
    (hk : c'.nreg ALLOC ≤ c.nreg ALLOC + k) : Frame oracleBands c c' k :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, hk⟩

/-- **The fixed facts of the loop.** -/
structure LpCtx (O : OracleIface) (P : Polygon) (W : ℕ) (C : Chain) (z : Point)
    (m₀ : ℕ → ℕ) (h γ A₀ : ℕ) (s e : WPos) (ps : List Pc) : Prop where
  hV : O.Valid
  arc : ArcOK C P.sheared s e ps
  ok : ∀ pc ∈ ps, PcOK P C m₀ h γ pc
  hsP : C.model.ProperPos P.sheared P.n s
  heP : C.model.ProperPos P.sheared P.n e
  hs1 : s.edge < 2 * C.m + 7
  he1 : e.edge < 2 * C.m + 7
  hsin : s.hgt = 0 ∨ |(C.model.pos P.sheared s).2| < C.radius
  hein : e.hgt = 0 ∨ |(C.model.pos P.sheared e).2| < C.radius
  hwt : C.model.arcWt (C.model.key P.sheared s) (C.model.key P.sheared e) ≤ γ
  hz : z ∉ C.model.arcSet (C.model.key P.sheared s) (C.model.key P.sheared e)
  hR : Robust A₀ m₀ fun m' => GradeRaw O P m' h A₀
  hQs : P.sheared.Simple
  hnW : 2 * C.m + 7 + 1 ≤ W

/-- **The invariant of the loop** (start `cs`, per-piece bound `K`). -/
def LpI (P : Polygon) (W : ℕ) (H : Host) (C : Chain) (z : Point) (σ : ℝ) (m₀ : ℕ → ℕ)
    (A₀ : ℕ) (ps : List Pc) (cs : Config) (K : ℕ) (c : Config) : Prop :=
  WordsBounded W c ∧ ShEnv P W H C z σ c ∧ OrgOK P C z σ c ∧ dirOf (c.nreg 140008) = σ ∧
    c.nreg 140334 = 2 * C.m + 7 ∧ c.nreg 140100 = A₀ + 1 + 9 * ps.length ∧
    Rec9 c.nmem A₀ ps ∧ sameBelow A₀ c.nmem m₀ ∧
    A₀ + 1 + 9 * ps.length ≤ c.nreg ALLOC ∧ FrameNK cs c ∧
    c.nreg ALLOC + (A₀ + 1 + 9 * ps.length - c.nreg 140110) * (K + 2) ≤ W ∧
    ∃ j, j ≤ ps.length ∧ c.nreg 140110 = A₀ + 1 + 9 * j ∧
      CandAt P C c 140210 (psSet C P.sheared (ps.take j)) z σ
