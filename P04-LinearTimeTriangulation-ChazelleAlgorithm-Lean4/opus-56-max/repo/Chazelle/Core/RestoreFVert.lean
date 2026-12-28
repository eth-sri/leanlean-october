module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreFHv
public import Chazelle.Core.RestoreSearchGood

/-!
# WP-E, the search on the RAM (`FindOK`), part 6: testing a walk vertex

`FWin E c`: the flag `81007` is a bit, and when it is set the triple `81008 … 81010` is a
splitting chord of the region (the soundness half of `FindOK`).  `tVert a`: test the walk vertex
in register `a` in both directions (candidate `81060 … 81063`, its height vertex by `fHv`).  When
the flag is clear and the vertex is a good candidate (`GoodCand`) in one of the directions, the
flag is set afterwards.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs
open Chazelle.Chain (sideLeft)
open Chazelle.Visibility (rayPt)

variable {B : Finset ℕ}

/-- **The result registers are sound.** -/
def FWin (E : FEnv) (c : Config) : Prop :=
  c.nreg 81007 ≤ 1 ∧ (c.nreg 81007 = 1 → ∀ reg, E.M.NFRegs E.P.sheared E.N reg →
    (recOf (c.nreg 81008, c.nreg 81009, c.nreg 81010)).Attached E.M E.P.sheared ∧
    c.nreg 81008 < E.P.sheared.n ∧
    (recOf (c.nreg 81008, c.nreg 81009, c.nreg 81010)).toSet E.M E.P.sheared ∈ E.M.Adm ∧
    SplitsWell E.M (E.N.F E.M E.P.sheared) (reg E.r)
      ((recOf (c.nreg 81008, c.nreg 81009, c.nreg 81010)).toSet E.M E.P.sheared))

/-- A good candidate at the walk vertex `v` in the direction of the bit `σb`. -/
def GoodAt (E : FEnv) (reg : ℕ → Set Point) (v σb : ℕ) : Prop :=
  ∃ T, GoodCand E.M E.P.sheared (E.N.F E.M E.P.sheared) (reg E.r) ⟨v, 0⟩ (dirOf σb) T

variable {E : FEnv} {c₀ c : Config}

section
variable (hE : FGood E c₀)
include hE

/-- **A test at a good candidate sets the flag.** -/
theorem TOut.good {c' : Config} (h : TOut E c c') {reg : ℕ → Set Point}
    (hregs : E.M.NFRegs E.P.sheared E.N reg) (hch : (E.N.region E.r).chords ≠ [])
    (hx1 : c.nreg 81061 = 0) (hg : GoodAt E reg (c.nreg 81060) (c.nreg 81063)) :
    c'.nreg 81007 = 1 := by
  obtain ⟨T, hx0, hxe, hσ, hT, hsec, hdom, hout, hadm, hsw⟩ := hg
  obtain ⟨-, -, hcl⟩ := h
  obtain ⟨-, hex, hcomp⟩ := hcl reg hregs
  rw [show (⟨c.nreg 81060, c.nreg 81061⟩ : WPos) = ⟨c.nreg 81060, 0⟩ by grind] at hex hcomp
  have hp0 : E.M.param E.P.sheared ⟨c.nreg 81060, 0⟩ = 0 := rfl
  obtain ⟨h10, h11⟩ := auto hcomp _ hch T hT hdom hout hadm hsw.1 hsw.2.1
  obtain ⟨T', hT', hstr, hposf, hfe, hfp, hadm', hA, hB, hiff⟩ := hex h10 h11
  have hM := walkAx_of_goodModel hE.hGM
  obtain rfl := exit_unique hT hT' hdom hout (fun t h0 h1 => (Chazelle.Chain.regionsIn_subset (hregs.1.1 _ hE.hr) (hstr t h0 h1)).1) (by
      rw [← hposf]
      exact hM.trace _ hfe _ hfp.1 hfp.2.1.le)
  refine hiff.2 ?_
  exact counts_of_splitsWell hM hE.hNF.1.2.1 hE.hNF.1.1 (hregs.1.1 _ hE.hr) hadm hA hB (by
      show E.M.pos E.P.sheared ⟨c.nreg 81060, 0⟩ ≠ E.M.pos E.P.sheared ⟨c'.nreg 83012, c'.nreg 83013⟩
      grind) hsw

/-- **The test call**, with the soundness of the result registers. -/
theorem tcall_win (hB : dBands ⊆ B)
    (hBT : restoreBands ∪ E.Bo ⊆ B) (hI : FInv E.W c₀ c) (hw : FWin E c)
    (hcand : c.nreg 81007 = 0 →
      CandOK E ⟨c.nreg 81060, c.nreg 81061⟩ (c.nreg 81062) (c.nreg 81063))
    (hroom : c.nreg ALLOC + tK E ≤ E.W) :
    FRS B E.P E.W c₀ (tcall E.sT) c (tK E) (fun c' => TKeep c c' ∧ FWin E c' ∧
      (c.nreg 81007 = 1 → c'.nreg 81007 = 1) ∧
      (∀ reg, E.M.NFRegs E.P.sheared E.N reg → (E.N.region E.r).chords ≠ [] →
        c.nreg 81061 = 0 → GoodAt E reg (c.nreg 81060) (c.nreg 81063) → c'.nreg 81007 = 1)) := by
  refine (tcall_fs hE hB hBT hI hw.1 hcand hroom).mono le_rfl fun c' ⟨hk, hfl, h1, h0⟩ => ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hw.1 with hz | ho
  · have hout := h0 hz
    refine ⟨hk, ⟨hfl, fun hf reg hregs => (hout.2.2 reg hregs).1 hf⟩, by omega,
      fun reg hregs hch hx1 hg => auto hout.good⟩
  · obtain ⟨f1, t8, t9, t10⟩ := h1 ho
    refine ⟨hk, ⟨hfl, fun _ reg hregs => ?_⟩, fun _ => f1, by omega⟩
    rw [t8, t9, t10]; exact hw.2 ho reg hregs

/-! ## Testing a walk vertex in both directions -/

/-- **Test the walk vertex in register `a`** in both directions. -/
def tVert (a : ℕ) (sT : Stmt) : Stmt :=
  Stmt.block [.copyN 81060 a, .constN 81061 0] ;; fHv 81060 ;;
    (Stmt.block [.constN 81063 0] ;; tcall sT) ;;
      Stmt.block [.constN 81063 1] ;; tcall sT

/-- The cost bound of `tVert`. -/
def tvK (E : FEnv) : ℕ := 2 * tK E + hvK + 4

/-- The registers `tVert` writes below the test's registers. -/
def VertW (q : ℕ) : Prop := 81060 ≤ q ∧ q ≤ 81064

attribute [grind =] VertW

/-- **Testing a walk vertex** as a run step of the search. -/
theorem tVert_fs (hB : dBands ⊆ B)
    (hBT : restoreBands ∪ E.Bo ⊆ B) (hI : FInv E.W c₀ c) (hw : FWin E c) {a : ℕ}
    (hv : c.nreg a < E.M.W.n)
    (hset : ∀ C : Chain, E.M = C.model → E.M.pos E.P.sheared ⟨c.nreg a, 0⟩ ∈ C.set)
    (hroom : c.nreg ALLOC + tvK E ≤ E.W) :
    FRS B E.P E.W c₀ (tVert a E.sT) c (tvK E) (fun c' => FWin E c' ∧
      (agreesOn q c' c, 81011 ≤ q → q < 83000 → ¬ VertW q) ∧
      (c.nreg 81007 = 1 → c'.nreg 81007 = 1) ∧
      (∀ reg, E.M.NFRegs E.P.sheared E.N reg → (E.N.region E.r).chords ≠ [] →
        ∀ σb, σb ≤ 1 → GoodAt E reg (c.nreg a) σb → c'.nreg 81007 = 1)) := by
  refine (FRS.seq (K₂ := 2 * tK E + hvK + 2) (FRS.block hB _ hI (by
      simp only [okB, okI]
      grind))
    fun c₁ hI₁ hA₁ h₁ => ?_).mono
    (by grind [tvK]) fun _ h => h
  have e₁ : ∀ q, c₁.nreg q = regB c.nmem [.copyN 81060 a, .constN 81061 0] c.nreg q :=
    fun q => by rw [h₁]
  have v60 : c₁.nreg 81060 = c.nreg a := by rw [e₁]; simp [regB, regI, upd]
  have v61 : c₁.nreg 81061 = 0 := by rw [e₁]; simp [regB, regI, upd]
  have f₁ : keeps c₁ c [81060, 81061] := fun q h1 h2 => by
    rw_e₁
  have hA₁' : c₁.nreg ALLOC = c.nreg ALLOC := auto f₁
  -- the height vertex
  refine (FRS.seq (K₂ := 2 * tK E + 2) (fHv_fs hE hB hI₁ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by omega) (by grind)
    (by rw [hA₁']; unfold tvK at hroom; omega)) fun c₂ hI₂ hA₂ ⟨hv2, hy2, fr2⟩ => ?_).mono
    (by omega) fun _ h => h
  have g₂ : agreesOn q c₂ c, 80000 ≤ q → q < 90000 → q ≠ 81060 → q ≠ 81061 → q ≠ 81062 → q ≠ 81064 := by grind
  have w60 : c₂.nreg 81060 = c.nreg a := by
    grind
  have w61 : c₂.nreg 81061 = 0 := by
    grind
  have hw₂ : FWin E c₂ := by
    unfold FWin
    rwd [g₂, g₂, g₂, g₂]
    exact hw
  have hA₂' : c₂.nreg ALLOC ≤ c.nreg ALLOC + hvK := by omega
  rw [v60] at hy2
  -- a direction bit and a test
  have dir : ∀ b cx, b ≤ 1 → FInv E.W c₀ cx → FWin E cx →
      cx.nreg 81060 = c.nreg a → cx.nreg 81061 = 0 → cx.nreg 81062 = c₂.nreg 81062 →
      cx.nreg ALLOC + tK E + 1 ≤ E.W →
      FRS B E.P E.W c₀ (Stmt.block [.constN 81063 b] ;; tcall E.sT) cx (tK E + 1)
        (fun c' => FWin E c' ∧ (agreesOn q c' cx, 81011 ≤ q → q < 83000 → q ≠ 81063) ∧
          (cx.nreg 81007 = 1 → c'.nreg 81007 = 1) ∧
          (∀ reg, E.M.NFRegs E.P.sheared E.N reg → (E.N.region E.r).chords ≠ [] →
            GoodAt E reg (c.nreg a) b → c'.nreg 81007 = 1)) := by
    intro b cx hb hIx hwx x60 x61 x62 hrx
    refine (FRS.seq (K₂ := tK E) (FRS.block hB _ hIx (by
        simp only [okB, okI]; grind)) fun cy hIy hAy hy => ?_).mono
      (by grind) fun _ h => h
    have ey : ∀ q, cy.nreg q = regB cx.nmem [.constN 81063 b] cx.nreg q := fun q => by rw [hy]
    have y63 : cy.nreg 81063 = b := by rw [ey]; simp [regB, regI, upd]
    have fy : keeps cy cx [81063] := fun q hq => by
      rw [ey]; simp [regB, regI, upd, hq]
    refine (auto tcall_win hE hB hBT hIy (by
        unfold FWin
        rwd [fy, fy, fy,
          fy]
        exact hwx) fun _ => (by
        rwd [fy, fy, fy, y63, x60, x61, x62]
        grind [CandOK, Core.Model.ProperPos, Model.param])).mono le_rfl
      fun c' ⟨hk, hw', hm, hg⟩ => ⟨hw', fun q h1 h2 h3 => by rw [hk q h1 h2, fy q h3], by grind⟩
  refine (FRS.seq (K₂ := tK E + 1)
    (auto dir 0 c₂ _ hI₂ hw₂ w60 w61 rfl (by unfold tvK at hroom; omega))
    fun c₄ hI₄ hA₄ ⟨hw₄, fr₄, hm₄, hg₄⟩ => ?_).mono (by omega) fun _ h => h
  refine (auto dir 1 c₄ le_rfl hI₄ hw₄ _
    _
    _
    (by unfold tvK at hroom; omega)).mono le_rfl
    fun c₆ ⟨hw₆, fr₆, hm₆, hg₆⟩ => ⟨hw₆, fun q h1 h2 hq => ?_, fun h => hm₆ (hm₄ ?_),
      fun reg hregs hch σb hσb hgd => ?_⟩
  · unfold VertW at hq
    rwd [fr₆, fr₄]
    exact g₂ q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rwa [g₂ 81007 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hσb with rfl | rfl
    all_goals grind
