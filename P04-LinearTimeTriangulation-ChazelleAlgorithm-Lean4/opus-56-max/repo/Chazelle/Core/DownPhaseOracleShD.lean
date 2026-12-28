module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseOracleShC

/-!
# WP-M (E7-B, RAM part 11): one sub-query of the interior shooter

A sub-query serves a subarc of `L ≤ n - 1` walk edges of the interior walk from `⟨u, sh⟩` to
`⟨(u + ee) mod n, eh⟩` (registers `170033 … 170037`, `SubOK`): `sqS sh` builds the chain
`ch Q u L` and its descriptor (`chainI`), then shoots at its one chain arc (`τ ≤ L`,
`chainArcs_one`) or at its two chain arcs meeting at the top (`L < τ`, `chainArcs_two`).
`sqS_exec`: the running best hit then describes the first hit on the union with the point set
`oset (interiorWalk Q) u x (ee + t₂)` of the subarc.
-/

namespace Chazelle.Core.IOrc

open Machine Machine.Stmt Programs SignK WalkKey SweepPrim
open Chazelle.Visibility (rayPt)

@[expose] public section

/-! ## The programs -/

variable {r τ sh ee eh L k u sh₀ : ℕ}

/-- The one chain arc `⟨6 + τ, sh⟩ … ⟨6 + τ + ee, eh⟩`. -/
def arcOne : Stmt :=
  block [.constN 170133 6, .addN 140001 170133 170077, .copyN 140002 170034,
    .addN 140003 140001 170035, .copyN 140004 170036]

/-- The first of two chain arcs: `⟨6 + τ, sh⟩ … ⟨2 L + 6, 0⟩`. -/
def arcTwoA : Stmt :=
  block [.constN 170133 6, .addN 140001 170133 170077, .copyN 140002 170034,
    .addN 140003 170089 170133, .constN 140004 0]

/-- The second of two chain arcs: `⟨6, 0⟩ … ⟨6 + (ee - (2 L - τ)), eh⟩`. -/
def arcTwoB : Stmt :=
  block [.constN 170133 6, .copyN 140001 170133, .constN 140002 0, .subN 170142 170089 170077,
    .subN 170143 170035 170142, .addN 140003 170133 170143, .copyN 140004 170036]

/-- **A sub-query of the interior shooter.** -/
def sqS (sh : Stmt) : Stmt :=
  chainI ;; .ifLtN 170037 170077
    (arcTwoA ;; shotI sh ;; arcTwoB ;; shotI sh)
    (arcOne ;; shotI sh)

/-- The registers of band `17` a sub-query writes. -/
def BSQ (r : ℕ) : Bool :=
  decide (170038 ≤ r ∧ r < 170042) || decide (170046 ≤ r ∧ r < 170092) ||
    decide (170130 ≤ r ∧ r < 170144)

/-- The registers an arc block writes. -/
def Barc (r : ℕ) : Bool :=
  decide (140000 ≤ r ∧ r < 140014) || decide (r = 170133 ∨ r = 170142 ∨ r = 170143)

attribute [grind =] BSQ Barc

theorem wr_arcOne : wr Barc arcOne = true := by decide
theorem wr_arcTwoA : wr Barc arcTwoA = true := by decide
theorem wr_arcTwoB : wr Barc arcTwoB = true := by decide

theorem barc_io (h : Barc r = true) : bandOf r ∈ ioBands ∧ r ≠ ALLOC :=
  auto io_of_band

/-! ## Execution -/

section exec

variable {P : Polygon} {W : ℕ} {O : OracleIface} {s : Stat}

set_option hygiene false

local macro "obtain_c_11" : tactic => `(tactic| (
    obtain ⟨c', k, e, h1, h2, h3, h4, h5⟩ := h))

section
variable (c : Config) (hw : WordsBounded W c) (h77 : c.nreg 170077 = τ)
include hw h77

theorem arcOne_exec
    (h34 : c.nreg 170034 = sh) (h35 : c.nreg 170035 = ee)
    (h36 : c.nreg 170036 = eh) (hW : 6 + τ + ee ≤ W) :
    runsEq P W arcOne c 5 c', c'.nreg 140001 = 6 + τ ∧ c'.nreg 140002 = sh ∧
      c'.nreg 140003 = 6 + τ + ee ∧ c'.nreg 140004 = eh ∧ FrameB Barc c c' := by
  suffices h : ∃ c' k, Exec P W arcOne c c' k ∧ k = 5 ∧ c'.nreg 140001 = 6 + τ ∧
      c'.nreg 140002 = sh ∧ c'.nreg 140003 = 6 + τ + ee ∧ c'.nreg 140004 = eh by
    obtain_c_11
    exact ⟨c', k, e, h1, h2, h3, h4, h5, exec_frameB e wr_arcOne⟩
  exec_block
  all_goals grind

theorem arcTwoA_exec
    (h34 : c.nreg 170034 = sh) (h89 : c.nreg 170089 = 2 * L)
    (hW : 2 * L + 6 ≤ W) (hτ : 6 + τ ≤ W) :
    runsEq P W arcTwoA c 5 c', c'.nreg 140001 = 6 + τ ∧ c'.nreg 140002 = sh ∧
      c'.nreg 140003 = 2 * L + 6 ∧ c'.nreg 140004 = 0 ∧ FrameB Barc c c' := by
  suffices h : ∃ c' k, Exec P W arcTwoA c c' k ∧ k = 5 ∧ c'.nreg 140001 = 6 + τ ∧
      c'.nreg 140002 = sh ∧ c'.nreg 140003 = 2 * L + 6 ∧ c'.nreg 140004 = 0 by
    obtain_c_11
    exact ⟨c', k, e, h1, h2, h3, h4, h5, exec_frameB e wr_arcTwoA⟩
  exec_block
  all_goals grind

theorem arcTwoB_exec
    (h35 : c.nreg 170035 = ee) (h36 : c.nreg 170036 = eh)
    (h89 : c.nreg 170089 = 2 * L) (hW : 6 + ee ≤ W) :
    runsEq P W arcTwoB c 7 c', c'.nreg 140001 = 6 ∧ c'.nreg 140002 = 0 ∧
      c'.nreg 140003 = 6 + (ee - (2 * L - τ)) ∧ c'.nreg 140004 = eh ∧ FrameB Barc c c' := by
  suffices h : ∃ c' k, Exec P W arcTwoB c c' k ∧ k = 7 ∧ c'.nreg 140001 = 6 ∧
      c'.nreg 140002 = 0 ∧ c'.nreg 140003 = 6 + (ee - (2 * L - τ)) ∧ c'.nreg 140004 = eh by
    obtain_c_11
    exact ⟨c', k, e, h1, h2, h3, h4, h5, exec_frameB e wr_arcTwoB⟩
  exec_block
  all_goals grind

end

/-- The frame of `chainI`. -/
theorem frame_chainI {c c' : Config} (hk : 14 ≤ k) (hA : c'.nreg ALLOC = c.nreg ALLOC + 6)
    (hm : sameBelow (c.nreg ALLOC) c'.nmem c.nmem)
    (hr : agreesOn r c' c, Bchain r = false → r ≠ ALLOC)
    (hrr : ∀ r, Bchain r = false → c'.rreg r = c.rreg r) (hrm : c'.rmem = c.rmem)
    (ho : c'.output = c.output) : Frame ioBands c c' k := by
  grind

/-- The subarc's offsets: its end offset is at most `L`. -/
theorem sub_y_le {Q : Polygon} (h : SubOK Q u L sh ee eh) :
    ee + Q.interiorModel.param Q ⟨(u + ee) % Q.n, eh⟩ ≤ L := by
  rcases h.hee with ⟨h0, h1⟩ | ⟨h0, h1, -⟩
  · grind [Model.param]
  · have := h.he.2.1
    have : (ee : ℝ) + 1 = L := by exact_mod_cast h1
    linarith

/-- **A sub-query of the interior shooter.** -/
theorem sqS_exec {sh : Stmt} {F : ℕ → ℕ}
    (hsh : ShooterOK sh oracleBands F O.gradeCtx OkModel) (c : Config) (hw : WordsBounded W c)
    (hS : SEnv P W O s c)
    (h33 : c.nreg 170033 = u) (h34 : c.nreg 170034 = sh₀) (h35 : c.nreg 170035 = ee)
    (h36 : c.nreg 170036 = eh) (h37 : c.nreg 170037 = L)
    (hsub : SubOK P.sheared u L sh₀ ee eh) (hLγ : L ≤ s.γ)
    (ho1 : |(s.o.eval P.sheared).1| ≤ P.sheared.coordBound)
    (ho2 : |(s.o.eval P.sheared).2| ≤ P.sheared.coordBound) (hol : s.o.Lt P.n)
    (hoA : s.o.eval P.sheared ∉ oset P.sheared.interiorWalk u
      (P.sheared.interiorModel.param P.sheared ⟨u, sh₀⟩)
      (ee + P.sheared.interiorModel.param P.sheared ⟨(u + ee) % P.sheared.n, eh⟩))
    {Sp : Set Point} (hB : BestI P c Sp (s.o.eval P.sheared) (dirOf s.dir))
    (hroom : c.nreg ALLOC + 2 * F s.γ + 1204 * Nat.log 2 (2 * L) + 4500 ≤ W) :
    ∃ c' k, Exec P W (sqS sh) c c' k ∧ k ≤ 2 * F s.γ + 1204 * Nat.log 2 (2 * L) + 4500 ∧
      BestI P c' (Sp ∪ oset P.sheared.interiorWalk u
        (P.sheared.interiorModel.param P.sheared ⟨u, sh₀⟩)
        (ee + P.sheared.interiorModel.param P.sheared ⟨(u + ee) % P.sheared.n, eh⟩))
        (s.o.eval P.sheared) (dirOf s.dir) ∧ SEnv P W O s c' ∧ Frame ioBands c c' k ∧
      (agreesOn r c' c, 170000 ≤ r → r < 180000 → BSQ r = false) := by
  have_hQ_2
  have_hW
  have h1 := hsub.h1
  have h2 := hsub.h2
  have hu := hsub.hu
  have hee := sub_ee_le hsub
  set x := P.sheared.interiorModel.param P.sheared ⟨u, sh₀⟩ with hx
  set y := (ee : ℝ) + P.sheared.interiorModel.param P.sheared ⟨(u + ee) % P.sheared.n, eh⟩ with hy
  set_C
  obtain ⟨c₁, k₁, e₁, hk₁, hk₁', C₁, d78, dA, dm, dr, drr, drm, dout⟩ := auto chainI_exec c hw hS h33 h37
    _ h1 h2 (hLγ.trans hS.cap)
  have F₁ : Frame ioBands c c₁ k₁ := auto frame_chainI
  have g₁ : agreesOn r c₁ c, 170000 ≤ r → r < 180000 → BSQ r = false :=
    fun r r1 r2 hr => auto dr r (by
      simp only [Bchain, Bk, Bool.or_eq_false_iff, decide_eq_false_iff_not]; grind)
  have_b34
  -- the arc blocks keep the chain state and the best hit
  have keepArc : ∀ {d d' : Config}, FrameB Barc d d' → CEnv P W O s u L h1 h2 d →
      CEnv P W O s u L h1 h2 d' := fun F hC => auto hC.keep (fun r hr => F.1 r (by
        unfold CRegs at hr; simp only [Barc, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega))
      _ (by rw [F.1 _ (by decide)])
  have keepArcB : ∀ {d d' : Config} {S' : Set Point}, FrameB Barc d d' →
      BestI P d S' (s.o.eval P.sheared) (dirOf s.dir) →
      BestI P d' S' (s.o.eval P.sheared) (dirOf s.dir) := fun F hb => hb.keep fun r r1 r2 =>
        F.1 r (by simp only [Barc, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega)
  have bandArc : ∀ {d d' : Config}, FrameB Barc d d' → agreesOn r d' d, 170000 ≤ r → r < 180000 →
      BSQ r = false := fun F r r1 r2 hr => F.1 r (by
        simp only [BSQ, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hr
        simp only [Barc, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega)
  have bandShot : ∀ {d d' : Config}, (agreesOn r d' d, 170000 ≤ r → r < 180000 → Bupd r = false) → agreesOn r d' d, 170000 ≤ r → r < 180000 → BSQ r = false := fun F r r1 r2 hr => F r r1 r2 (by
        simp only [BSQ, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hr
        simp only [Bupd, Bk, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega)
  by_cases hs : tau P.sheared u L h1 h2 ≤ L
  · -- one chain arc
    obtain ⟨c₂, k₂, e₂, hk₂, a1, a2, a3, a4, Fa⟩ := auto arcOne_exec (P := P) c₁ e₁.wb_right C₁.r77
    obtain ⟨c₃, k₃, e₃, hk₃, hB₃, C₃, F₃, g₃⟩ := shotI_exec hsh c₂ e₂.wb_right (keepArc Fa C₁)
      (sa := ⟨6 + tau P.sheared u L h1 h2, sh₀⟩) (ea := ⟨6 + tau P.sheared u L h1 h2 + ee, eh⟩)
      a1 a2 a3 a4 (auto chainArcs_one) (oset_sub_set hu h1 h2 (sub_y_le hsub)) ho1 ho2 hol hoA (keepArcB Fa (auto hB.keep)) (by rw [Fa.1 _ (by decide), dA]; omega)
    refine ⟨c₃, _, e₁ ;; .ifLtN_false (by rw [C₁.r37, C₁.r77]; omega) (e₂ ;; e₃), by omega, hB₃, C₃.env, auto ((F₁.trans (frameIO_of_frameB (fun r h => barc_io h) Fa k₂)).trans F₃).mono (by simp), fun r r1 r2 hr => ?_⟩
    rw [auto bandShot g₃ r, auto bandArc Fa r, auto g₁ r]
  · -- two chain arcs meeting at the top
    push Not at hs
    obtain ⟨harcA, harcB⟩ := auto chainArcs_two
    set L₁ := 2 * L - tau P.sheared u L h1 h2 with hL₁
    have hx1 : x ≤ (L₁ : ℝ) := by
      have := hsub.hs.2.1
      have : (1 : ℝ) ≤ L₁ := by exact_mod_cast (by omega)
      linarith
    have hL₁y : (L₁ : ℝ) ≤ y := by
      have : (L₁ : ℝ) ≤ ee := by exact_mod_cast (by rcases hsub.hee with ⟨-, h'⟩ | ⟨-, h', -⟩ <;> omega)
      have := hsub.he.1
      linarith
    have hU := oset_union P.sheared.interiorWalk u hx1 hL₁y
    obtain ⟨c₂, k₂, e₂, hk₂, a1, a2, a3, a4, Fa⟩ := auto arcTwoA_exec (P := P) c₁ e₁.wb_right C₁.r77 b34 C₁.r89
    obtain ⟨c₃, k₃, e₃, hk₃, hB₃, C₃, F₃, g₃⟩ := shotI_exec hsh c₂ e₂.wb_right (keepArc Fa C₁)
      (sa := ⟨6 + tau P.sheared u L h1 h2, sh₀⟩) (ea := ⟨2 * L + 6, 0⟩)
      a1 a2 a3 a4 harcA ((oset_mono _ _ le_rfl hL₁y).trans (oset_sub_set hu h1 h2 (sub_y_le hsub))) ho1 ho2 hol (fun h =>
        hoA (oset_mono _ _ le_rfl hL₁y h)) (keepArcB Fa (auto hB.keep)) (by rw [Fa.1 _ (by decide), dA]; omega)
    -- the second arc
    obtain ⟨c₄, k₄, e₄, hk₄, a1', a2', a3', a4', Fb⟩ := auto arcTwoB_exec (P := P) c₃ e₃.wb_right
      C₃.r77 (show c₃.nreg 170035 = ee by
        rw [auto bandShot,
          auto bandArc]; omega) (show c₃.nreg 170036 = eh by
        rw [auto bandShot,
          auto bandArc]; omega) C₃.r89
    obtain ⟨c₅, k₅, e₅, hk₅, hB₅, C₅, F₅, g₅⟩ := shotI_exec hsh c₄ e₄.wb_right (keepArc Fb C₃)
      (sa := ⟨6, 0⟩) (ea := ⟨6 + (ee - L₁), eh⟩) a1' a2' a3' a4' harcB ((oset_mono _ _ hx1 le_rfl).trans (oset_sub_set hu h1 h2 (sub_y_le hsub))) ho1 ho2 hol (fun h =>
        hoA (oset_mono _ _ hx1 le_rfl h))
      (keepArcB Fb hB₃) (by
        rw [Fb.1 _ (by decide)]
        have := Fa.1 ALLOC (by decide)
        grind)
    refine ⟨c₅, _, e₁ ;; .ifLtN_true (by rw [C₁.r37, C₁.r77]; omega) (e₂ ;; e₃ ;; e₄ ;; e₅), by omega, ?_, C₅.env,
      auto ((((F₁.trans (frameIO_of_frameB (fun r h => barc_io h) Fa k₂)).trans F₃).trans (frameIO_of_frameB (fun r h => barc_io h) Fb k₄)).trans F₅).mono (by simp),
      fun r r1 r2 hr => ?_⟩
    · grind
    · rw [auto bandShot g₅ r, auto bandArc Fb r, auto bandShot g₃ r,
        auto bandArc Fa r, auto g₁ r]
