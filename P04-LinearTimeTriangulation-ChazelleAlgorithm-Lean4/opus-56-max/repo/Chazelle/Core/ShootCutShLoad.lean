module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutShEdge

/-!
# WP-G, part 43: the shooting environment and point records in band `bShoot`

* `ShEnv`: the facts the shooting loop of the ray-shooter keeps (the chain descriptor at the
  address in `140403`, the constant `K1`, the records of the origin `z`: abscissa `140230 …`
  (weak), ordinate `140234 …`, and the direction bit `140241`);
* `ptLoad e h B`: the point record (`ptKey`) of the walk position in the registers `e`, `h` into
  `B … B + 10` (abscissa, ordinate with slot, symbolic point).
-/

namespace Chazelle.Core.ShootCut

open Machine Machine.Stmt Programs SignK SweepPrim

@[expose] public section

variable {c c' : Config} {B e h : ℕ}

/-- **The shooting environment.** -/
structure ShEnv (P : Polygon) (W : ℕ) (H : Host) (C : Chain) (z : Point) (σ : ℝ) (c : Config) :
    Prop where
  hG : P.GoodEnv
  hW : hostWords P.n ≤ W
  hD : ChainDescAt c.nmem (c.nreg 140403) P.sheared H C
  hwf : ChainWF P (c.nreg ALLOC) c.nmem (c.nreg 140403)
  hreg : ∀ H', HostAt c.nmem (c.nmem (c.nreg 140403)) H' → HostRegular P.n H'
  k1 : c.nreg K1 = 1
  ox : AbsRecW P c 140230 z.1 C.radius
  oy : HRecS P c 140234 z.2 C.radius
  sig : c.nreg 140241 ≤ 1 ∧ (c.nreg 140241 = 1 ↔ σ = 1)
  hσ : σ = 1 ∨ σ = -1

/-- The registers the environment reads. -/
def envR (r : ℕ) : Prop :=
  r = 140403 ∨ r = K1 ∨ (140230 ≤ r ∧ r < 140237) ∨ r = 140241 ∨ r = ALLOC

attribute [grind =] envR

/-- **The environment survives** any step that keeps its registers and the memory. -/
theorem ShEnv.keep {P : Polygon} {W : ℕ} {H : Host} {C : Chain} {z : Point} {σ : ℝ}
 (h : ShEnv P W H C z σ c) (hm : c'.nmem = c.nmem)
    (hr : agreesOn r c' c, envR r) : ShEnv P W H C z σ c' := by
  have eA := hr ALLOC (by unfold envR; simp)
  refine ⟨h.hG, h.hW, by rw [hm, hr 140403 (Or.inl rfl)]; exact h.hD, by grind [hwf],
    by grind [hreg], by grind [k1],
    auto h.ox.copy,
    auto h.oy.copy, ?_, h.hσ⟩
  grind [sig]

theorem ShEnv.frame {P : Polygon} {W : ℕ} {H : Host} {C : Chain} {z : Point} {σ : ℝ}
 {B : ℕ → Bool} (h : ShEnv P W H C z σ c) (hf : FrameB B c c')
    (hB : ∀ r, envR r → B r = false) : ShEnv P W H C z σ c' :=
  auto h.keep hf.2.2.1

/-! ## Loading a point record -/

/-- The point record of the walk position `(e, h)` into `B … B + 10`. -/
def ptLoad (e h B : ℕ) : Stmt :=
  block (copies [(50200, 140403), (50201, e), (50202, h)]) ;;
    ptKey ;; block (copies [(B, 50210), (B + 1, 50211), (B + 2, 50212), (B + 3, 50213),
      (B + 4, 50214), (B + 6, 50215), (B + 7, 50216), (B + 8, 50217), (B + 9, 50218),
      (B + 10, 50219)]) ;; .instr (.constN (B + 5) 0)

/-- The registers written by `ptLoad _ _ B`. -/
def Bld (B r : ℕ) : Bool := Bprim r || decide (50200 ≤ r ∧ r < 50203) || decide (B ≤ r ∧ r < B + 11)

attribute [grind =] Bld

/-- The point record of `z` at `B`. -/
def PtRecB (P : Polygon) (c : Config) (B : ℕ) (z : Point) (R : ℝ) : Prop :=
  AbsRec P c B z.1 R ∧ HRecS P c (B + 4) z.2 R ∧ FRec P c (B + 7) z

variable {P : Polygon} {W : ℕ} {H : Host} {C : Chain} {z : Point} {σ : ℝ}

/-- The facts of the environment that loading a point record needs. -/
structure LdEnv (P : Polygon) (W : ℕ) (H : Host) (C : Chain) (c : Config) : Prop where
  hG : P.GoodEnv
  hW : hostWords P.n ≤ W
  hD : ChainDescAt c.nmem (c.nreg 140403) P.sheared H C
  hwf : ChainWF P (c.nreg ALLOC) c.nmem (c.nreg 140403)
  hreg : ∀ H', HostAt c.nmem (c.nmem (c.nreg 140403)) H' → HostRegular P.n H'

theorem ShEnv.ld (E : ShEnv P W H C z σ c) : LdEnv P W H C c :=
  ⟨E.hG, E.hW, E.hD, E.hwf, E.hreg⟩

theorem ptLoad_exec' (c : Config) (hw : WordsBounded W c) (E : LdEnv P W H C c)
 (he : 140000 ≤ e ∧ e < 150000) (hh : 140000 ≤ h ∧ h < 150000)
    (hB : 140000 ≤ B ∧ B + 11 ≤ 150000)
    (hen : c.nreg e < C.model.W.n)
    (hp : C.model.ProperPos P.sheared P.n ⟨c.nreg e, c.nreg h⟩)
    (hy : c.nreg h = 0 ∨
      |(C.model.pos P.sheared ⟨c.nreg e, c.nreg h⟩).2| < C.radius)
    (hroom : c.nreg ALLOC + 15800 ≤ W) :
    runs P W (ptLoad e h B) c 15820 c',
      PtRecB P c' B (C.model.pos P.sheared ⟨c.nreg e, c.nreg h⟩) C.radius ∧
      FrameB (Bld B) c c' ∧
      (6 ≤ c.nreg e → (c.nreg e < 2 * C.m + 6 ∨
        C.model.param P.sheared ⟨c.nreg e, c.nreg h⟩ = 0) → c'.nreg (B + 7) = 1) := by
  obtain ⟨c₁, e₁, v₁, k₁, rr₁, m₁, rm₁⟩ := auto copies_exec (P := P)
    [(50200, 140403), (50201, e), (50202, h)] c hw _ (by simp)
  simp_mem_cons_2
  obtain ⟨v00, v01, v02⟩ := v₁
  have k₁' : agreesOn r c₁ c, ¬ (50200 ≤ r ∧ r < 50203) := fun r hr =>
    k₁ r (by first | (simp; done) | (simp; omega))
  obtain ⟨c₂, k₂, e₂, hk₂, post₂, -⟩ := auto ptKey_meets P W c₁ e₁.wb_right
    ⟨E.hG, E.hW, by grind [LdEnv.hwf], H, C, by rw [m₁, v00]; exact E.hD,
      ⟨by omega, by grind, by grind,
        by grind [LdEnv.hreg]⟩⟩
  replace hk₂ : k₂ ≤ 15800 := hk₂
  have pr' := post₂ H C (by rw [m₁, v00]; exact E.hD)
  have pr :=
    pr'.1
  have fl : 6 ≤ c.nreg e → (c.nreg e < 2 * C.m + 6 ∨
      C.model.param P.sheared ⟨c.nreg e, c.nreg h⟩ = 0) → c₂.nreg 50216 = 1 := by
    have := pr'.2; grind
  rw [v01, v02] at pr
  obtain ⟨ax, hy', fr⟩ := pr
  have F₂ := exec_frameB e₂ wr_ptKey
  -- the copies
  obtain ⟨c₃, e₃, v₃, k₃, rr₃⟩ := copies_exec (P := P) [(B, 50210), (B + 1, 50211),
    (B + 2, 50212), (B + 3, 50213), (B + 4, 50214), (B + 6, 50215), (B + 7, 50216),
    (B + 8, 50217), (B + 9, 50218), (B + 10, 50219)] c₂ e₂.wb_right (by first | (simp; done) | (simp; omega))
    (by first | (simp; done) | (simp; omega))
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at v₃
  obtain ⟨w0⟩ := v₃
  have e₄ := auto Exec.constN (P := P) e₃.wb_right (B + 5) 0
  set c₄ := { c₃ with nreg := upd c₃.nreg (B + 5) 0 } with hc₄
  refine ⟨c₄, _, (show Exec P W (ptLoad e h B) c c₄ (3 + (k₂ + (10 + 1))) by
      exact e₁ ;; e₂ ;; e₃ ;; e₄), by omega, ⟨?_, ?_, ?_⟩, ?_, by grind⟩
  · exact auto absRec_copy'
  · grind [HRecS, HRec]
  · intro h7
    obtain ⟨s, hs, hl, hv⟩ := auto fr
    refine ⟨s, NFLoc.symPtIn_copy hs ?_ ?_ ?_, hl, hv⟩
    all_goals grind
  · refine ⟨fun r hr => ?_, by grind, ?_, ?_, ?_⟩
    · simp only [Bld, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hr
      rw [auto (show ∀ r, r ≠ B + 5 → c₄.nreg r = c₃.nreg r by grind) r, k₃ r (by first | (simp; done) | (simp; omega)), F₂.1 r hr.1.1, k₁' r hr.1.2]
    all_goals grind

theorem ptLoad_exec (c : Config) (hw : WordsBounded W c) (E : ShEnv P W H C z σ c)
 (he : 140000 ≤ e ∧ e < 150000) (hh : 140000 ≤ h ∧ h < 150000)
    (hB : 140000 ≤ B ∧ B + 11 ≤ 150000)
    (hen : c.nreg e < C.model.W.n)
    (hp : C.model.ProperPos P.sheared P.n ⟨c.nreg e, c.nreg h⟩)
    (hy : c.nreg h = 0 ∨
      |(C.model.pos P.sheared ⟨c.nreg e, c.nreg h⟩).2| < C.radius)
    (hroom : c.nreg ALLOC + 15800 ≤ W) :
    runs P W (ptLoad e h B) c 15820 c',
      PtRecB P c' B (C.model.pos P.sheared ⟨c.nreg e, c.nreg h⟩) C.radius ∧
      FrameB (Bld B) c c' := by
  obtain ⟨c', k, ex, hk, pr, fr, -⟩ := ptLoad_exec' c hw E.ld he hh hB hen hp hy hroom
  grind
