module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseOracleShB

/-!
# WP-M (E7-B, RAM part 10): one shot of the interior shooter at a chain arc

`shotI sh`: with the ends of a chain arc of the chain `C` of a stretch in `140001 … 140004`, the
shooter's inputs (the descriptor `170078`, the symbolic origin `170020 …`, the direction, `γ`, the
context handle) into band `bShoot`, the chain shooter `sh`, then the update of the running best
hit (`updI`).  `shotI_exec`: the running best then describes the first hit on the union with the
point set of the chain arc (`CArc`); the state of the chain survives (`CEnv`); the frame is that of
the interior oracles (`ioBands`).
-/

namespace Chazelle.Core.IOrc

open Machine Machine.Stmt Programs SignK WalkKey SweepPrim
open Chazelle.Visibility (rayPt)

@[expose] public section

/-! ## Frames of the interior oracles -/

variable {c c' : Config} {r u L : ℕ}

/-- **A register frame inside the adapter's bands is a frame of the interior oracles.** -/
theorem frameIO_of_frameB {B : ℕ → Bool} (hB : ∀ r, B r = true → bandOf r ∈ ioBands ∧ r ≠ ALLOC)
 (h : FrameB B c c') (k : ℕ) : Frame ioBands c c' k := by
  grind

/-- Registers of band `17` or of the kernel are in the adapter's bands. -/
theorem io_of_band (h : (170000 ≤ r ∧ r < 180000) ∨ (10000 ≤ r ∧ r < 10500) ∨
    (140000 ≤ r ∧ r < 150000)) : bandOf r ∈ ioBands ∧ r ≠ ALLOC := by
  grind

/-! ## The program -/

/-- The shooter's inputs other than the arc ends. -/
def shSetL : List (ℕ × ℕ) :=
  [(140000, 170078), (140005, 170020), (140006, 170021), (140007, 170022), (140008, 170008),
    (140009, 170009), (140013, 170013)]

/-- **One shot at a chain arc** (its ends in `140001 … 140004`). -/
def shotI (sh : Stmt) : Stmt := block (copies shSetL) ;; sh ;; updI

/-! ## Execution -/

section exec

variable {P : Polygon} {W : ℕ} {O : OracleIface} {s : Stat}

theorem shSet_exec (c : Config) (hw : WordsBounded W c) :
    ∃ c', Exec P W (block (copies shSetL)) c c' 7 ∧ c'.nreg 140000 = c.nreg 170078 ∧
      c'.nreg 140005 = c.nreg 170020 ∧ c'.nreg 140006 = c.nreg 170021 ∧
      c'.nreg 140007 = c.nreg 170022 ∧ c'.nreg 140008 = c.nreg 170008 ∧
      c'.nreg 140009 = c.nreg 170009 ∧ c'.nreg 140013 = c.nreg 170013 ∧
      (agreesOn r c' c, r ≠ 140000 → (r < 140005 ∨ 140009 < r) → r ≠ 140013) ∧
      c'.rreg = c.rreg ∧ c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  obtain ⟨c', e, h1, h2, h3, h4, h5, h6⟩ := copies_exec (P := P) shSetL c hw
    (by intro p hp q hq; simp only [shSetL, List.mem_cons, List.not_mem_nil, or_false] at hp hq
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        grind <;> simp)
    (by simp [shSetL])
  refine ⟨c', e, h1 (140000, 170078) (by simp [shSetL]), h1 (140005, 170020) (by simp [shSetL]),
    h1 (140006, 170021) (by simp [shSetL]), h1 (140007, 170022) (by simp [shSetL]),
    h1 (140008, 170008) (by simp [shSetL]), h1 (140009, 170009) (by simp [shSetL]),
    h1 (140013, 170013) (by simp [shSetL]), fun r r1 r2 r3 => h2 r ?_, h3, h4, h5, h6⟩
  simp only [shSetL, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- **The context of the up-phase data** at the allocator, from the static environment. -/
theorem SEnv.ctx (hS : SEnv P W O s c) :
    O.gradeCtx.holds P c.nmem s.h (c.nreg ALLOC) ∧
      s.γ ≤ O.gradeCtx.cap P c.nmem s.h := by
  refine ⟨O.gradeCtx.mono P _ _ _ _ (by have := hS.alloc; omega) (O.gradeCtx.local_ P s.m₀ c.nmem s.h s.A₀ (fun a ha => (hS.mem a ha).symm) hS.grade), ?_⟩
  have hh := (ShootCut.grade_low hS.grade).1
  show s.γ ≤ 2 ^ (c.nmem s.h - 1)
  rwd [hS.mem]
  exact hS.cap

/-- **One shot at a chain arc.** -/
theorem shotI_exec {sh : Stmt} {F : ℕ → ℕ}
    (hsh : ShooterOK sh oracleBands F O.gradeCtx OkModel) (c : Config) (hw : WordsBounded W c)
 {h1 : 1 ≤ L} {h2 : L + 1 ≤ P.sheared.n} (hC : CEnv P W O s u L h1 h2 c)
    {sa ea : WPos} {Ap Sp : Set Point}
    (ha1 : c.nreg 140001 = sa.edge) (ha2 : c.nreg 140002 = sa.hgt)
    (ha3 : c.nreg 140003 = ea.edge) (ha4 : c.nreg 140004 = ea.hgt)
    (harc : CArc P.sheared (ch P.sheared u L h1 h2) sa ea s.γ Ap)
    (hAC : Ap ⊆ (ch P.sheared u L h1 h2).set)
    (ho1 : |(s.o.eval P.sheared).1| ≤ P.sheared.coordBound)
    (ho2 : |(s.o.eval P.sheared).2| ≤ P.sheared.coordBound) (hol : s.o.Lt P.n)
    (hoA : s.o.eval P.sheared ∉ Ap)
    (hB : BestI P c Sp (s.o.eval P.sheared) (dirOf s.dir))
    (hroom : c.nreg ALLOC + F s.γ + 700 ≤ W) :
    ∃ c' k, Exec P W (shotI sh) c c' k ∧ k ≤ F s.γ + 700 ∧
      BestI P c' (Sp ∪ Ap) (s.o.eval P.sheared) (dirOf s.dir) ∧ CEnv P W O s u L h1 h2 c' ∧
      Frame ioBands c c' k ∧
      (agreesOn r c' c, 170000 ≤ r → r < 180000 → Bupd r = false) := by
  have hS := hC.env
  have_hQ_2
  have hW := hS.hW
  set_C
  -- the inputs
  obtain ⟨c₁, e₁, i0, i5, i6, i7, i8, i9, i13, r₁, rr₁, m₁, rm₁⟩ := shSet_exec (P := P) c hw
  have k₁ : agreesOn r c₁ c, 170000 ≤ r := fun r hr =>
    auto r₁ r
  have F₁ : Frame ioBands c c₁ 7 := by
    grind
  have_S₁_2
  have D₁ : DescOK P c₁.nmem (c₁.nreg 140000) C (c₁.nreg ALLOC) := by
    rwd [i0, m₁, r₁]; exact hC.desc
  obtain ⟨hMD, hMWF, hReg⟩ := D₁
  obtain ⟨hctx⟩ := S₁.ctx
  obtain ⟨sP, eP, sE, eE, sI', eI, hwt, hset⟩ := harc
  have horg : c₁.OriginIn (bandReg bShoot 5) (.sym s.o) := by
    exact auto NFLoc.symPtIn_copy hS.org
  have hinner :=
    innerPt_chain C (by rw [hCd, ch_P]; omega) (by rw [hCd, ch_P]; omega)
  have b1 : c₁.nreg 140001 = sa.edge := by grind
  have b2 : c₁.nreg 140002 = sa.hgt := by grind
  have b3 : c₁.nreg 140003 = ea.edge := by grind
  have b4 : c₁.nreg 140004 = ea.hgt := by grind
  have e1 : rd c₁ bShoot 1 = sa.edge := b1
  have e2 : rd c₁ bShoot 2 = sa.hgt := b2
  have e3 : rd c₁ bShoot 3 = ea.edge := b3
  have e4 : rd c₁ bShoot 4 = ea.hgt := b4
  have hsa : (⟨c₁.nreg 140001, c₁.nreg 140002⟩ : WPos) = sa := by rw [b1, b2]
  have hea : (⟨c₁.nreg 140003, c₁.nreg 140004⟩ : WPos) = ea := by rw [b3, b4]
  have h9 : c₁.nreg 140009 = s.γ := by rw [i9]; exact hS.r9
  have h13 : c₁.nreg 140013 = s.h := by rw [i13]; exact hS.r13
  have h8 : c₁.nreg 140008 = s.dir := by rw [i8]; exact hS.r8
  -- the chain shooter
  obtain ⟨c₂, k₂, e₂, hk₂, hpost, F₂⟩ := hsh P W c₁ e₁.wb_right ⟨hS.good, hW,
    by show O.gradeCtx.holds P c₁.nmem (c₁.nreg 140013) (c₁.nreg ALLOC); grind,
    by show c₁.nreg 140009 ≤ O.gradeCtx.cap P c₁.nmem (c₁.nreg 140013); grind,
    hMWF, hReg, C.model, hMD, okModel_sub hS.good,
    by grind,
    by grind,
    by omega,
    by omega,
    by grind,
    by grind,
    by show _ ≤ c₁.nreg 140009; grind,
    .sym s.o, hol, horg, Or.inr ⟨hinner, by grind⟩,
    by grind [Origin.eval]⟩
    (by show c₁.nreg ALLOC + F (c₁.nreg 140009) ≤ W
        grind)
  have hp := hpost C.model (.sym s.o) hMD horg
  have e8 : rd c₁ bShoot 8 = s.dir := h8
  rw [e1, e2, e3, e4, hset, e8] at hp
  obtain ⟨hhit, hno⟩ := hp
  have g₂ : agreesOn r c₂ c₁, 170000 ≤ r → r < 180000 := fun r h1 h2 =>
    auto F₂.1 r (by unfold bandOf; rw [show r / 10000 = 17 by omega]; decide)
  have C₂ := (hC.keep (by grind) (by grind)
      (by grind)).keep
    (fun r hr => auto g₂ r)
    F₂.2.2.1 F₂.2.2.2.2.2.1
  obtain ⟨c₃, k₃, e₃, hk₃, hB₃, F₃⟩ := auto updI_exec c₂ e₂.wb_right hS.good ⟨C₂.env.r10, C₂.env.r11, C₂.env.r12, C₂.r37,
      C₂.r38, C₂.r76, C₂.r79, C₂.r89, by rw [← qn']; exact cStart_lt (by rw [qn']; exact C₂.hu),
      by have := C.sideS_lt C.sideBeta; rw [hCd, ch_m] at this; omega, h1,
      by omega, by grind⟩ ch_P rfl ch_m rfl
    rfl rfl rfl
    (fun hf => by obtain ⟨_, _, _, hlt, _⟩ := hhit hf; rw [cm_n'] at hlt; exact hlt) (z := s.o.eval P.sheared) _ hAC
    (fun hf => by
      obtain ⟨t, hft, hpp, hlt, hpos⟩ := hhit hf
      exact ⟨t, hft, hpp, hpos⟩) hno (auto (hB.keep fun r h1 h2 =>
      auto k₁ r).keep)
  have hk₂' : k₂ ≤ F s.γ := by rwa [← h9]
  have F₃' := frameIO_of_frameB (fun r hr => io_of_band (by
    simp only [Bupd, Bk, Bool.or_eq_true, decide_eq_true_eq] at hr; omega)) F₃ k₃
  refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, by omega, hB₃, auto C₂.keep (fun r hr => F₃.1 r (by
      unfold CRegs at hr; simp only [Bupd, Bk, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega))
      fun a _ => by rw [F₃.2.2.1],
    auto ((F₁.trans (F₂.mono oracleBands_sub_io le_rfl)).trans F₃').mono (by simp), fun r h1 h2 hr => ?_⟩
  rw [F₃.1 r hr, g₂ r h1 h2, k₁ r h1]
