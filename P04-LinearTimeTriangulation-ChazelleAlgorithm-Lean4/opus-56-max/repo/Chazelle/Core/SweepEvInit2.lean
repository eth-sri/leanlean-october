module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvInit

/-!
# The sweep (WP-D), stages 2–3: the initialisation, part 2 (the top of `C₁`, the descriptor)

* `symS`: the symbolic point of the top of `C₁` (`cT1 = sw 645 … 647`), by `callSym` on the
  descriptor of `C₁` (`sw 20`) at the walk position `(6, 0)` (a copy of the top);
* `md1S`: the model descriptor `MD₁` of `C₁` in fresh memory: `0`, then a copy of the five words of
  the chain descriptor at `sw 20`, with `CD₁ = MD₁ + 1`; the allocator moves by `6`.

Frames: `frame_of_irs` (a run step from its own start is a frame of the sweep and oracle bands),
`frame_regs` (a register-only step).
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo SweepPrim SweepRam

@[expose] public section

variable {W k r A S j : ℕ} {c c' c₁ : Config} {P : Polygon}

def iE : ℕ := sw 705
def iH : ℕ := sw 706
def iY : ℕ := sw 707
def iA : ℕ := sw 710
def iV : ℕ := sw 711

attribute [grind =] iE iH iY iA iV

set_option hygiene false in
/-- Register arithmetic on the named registers of the initialisation. -/
macro "swoInit2" : tactic => `(tactic| (simp (config := { failIfUnchanged := false }) only [iL, iT, iG, iE, iH, iY, iA, iV,
  iO, iB, MD₁, CD₁, K0, K1, K2, K3, K4, K5, K6, ALLOC, cT1, TBR, TLR, cTB, sw] at *; omega))

/-! ## Frames -/

/-- A run step from its own start is a frame of `ioBands`. -/
theorem frame_of_irs (hI : IInv W c c') (hf : IFr c c' k) :
    Frame ioBands c c' k :=
  ⟨hf.1, hf.2.1, hI.hm, hI.hrm, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2⟩

/-- A step changing only registers of `ioBands` (not the allocator) is a frame. -/
theorem frame_regs (k : ℕ) (hr : agreesOn r c' c, bandOf r ∉ ioBands)
    (hrr : c'.rreg = c.rreg) (hm : c'.nmem = c.nmem) (hrm : c'.rmem = c.rmem)
    (ho : c'.output = c.output) : Frame ioBands c c' k := by
  have hA := hr ALLOC alloc_not_io
  exact ⟨by grind, by grind, by grind,
    by grind, ho, by grind⟩

theorem frame_ioB {B : Finset ℕ} (h : Frame (B ∪ B) c c' k) :
    Frame B c c' k := by
  grind

/-- Registers of the sweep's band are in `ioBands`. -/
theorem sw_io (h1 : 240000 ≤ r) (h2 : r < 250000) : bandOf r ∈ ioBands := by
  grind

/-! ## The top of `C₁` -/

/-- The copy of the symbolic point. -/
def symCp : List Instr := [.copyN cT1 iY, .copyN (cT1 + 1) (iY + 1), .copyN (cT1 + 2) (iY + 2)]

/-- The symbolic point of the top of `C₁` into `cT1`. -/
def symS : Stmt :=
  block [.constN iE 6, .constN iH 0] ;; callSym (sw 20) iE iH iY ;; block symCp

set_option maxRecDepth 20000 in
/-- **The top of `C₁`**: a symbolic point in `cT1`; only the oracle bands, the allocator and
`sw 645 … 647`, `sw 705 … 709` change. -/
theorem symS_exec {J : Merge.Junction}
    (hw : WordsBounded W c) (hctx : ChainCtx P W c (sw 20) J.left)
    (hroom : c.nreg ALLOC + 31006 ≤ W) :
    ∃ c' k, Exec P W symS c c' k ∧ k ≤ 31011 ∧ Frame ioBands c c' k ∧
      (∃ s, c'.SymPtIn cT1 s ∧ s.Lt P.n ∧ s.eval P.sheared = J.left.top) ∧
      agreesOn r c' c, bandOf r ∉ oracleBands → r ≠ ALLOC → (r < sw 645 ∨ sw 647 < r) →
        (r < sw 705 ∨ sw 709 < r) := by
  have hW6 : 6 ≤ W := by omega
  have e₁ := exec_regB (P := P) [.constN iE 6, .constN iH 0] hw
    (by simp only [okW, okWI]; grind)
  set c₁ := { c with nreg := regB c.nmem [.constN iE 6, .constN iH 0] c.nreg } with hc₁
  have q1 : keeps c₁ c [iE, iH] := fun r h1 h2 => by
    simp only [hc₁, regB, regI]; grind
  have qE : c₁.nreg iE = 6 := by
    simp only [hc₁, regB, regI]; grind
  have qH : c₁.nreg iH = 0 := by simp only [hc₁, regB, regI]; grind
  have hctx₁ : ChainCtx P W c₁ (sw 20) J.left :=
    auto hctx.transport
  have hm1 := J.left.one_le
  have hpar : J.left.model.param P.sheared ⟨6, 0⟩ = 0 := rfl
  obtain ⟨c₂, k₂, e₂, hk₂, hI₂, hf₂, ⟨s, hs, hsl, hse⟩, hk2, -⟩ :=
    auto callSym_irs (re := iE) (rh := iH) (o := iY) ⟨e₁.wb_right, by omega, le_rfl, by omega, by grind⟩ hctx₁
      (by swoInit2) (by swoInit2) _
      _ (by grind [Core.Model.ProperPos])
  rw [qE, qH, show J.left.model.pos P.sheared ⟨6, 0⟩ = J.left.top by
      show Polygon.sidePt _ _ _ = _
      rw [hpar, Chazelle.Chain.sidePt_zero, walk_vtx_six]] at hse
  have e₃ := exec_regB (P := P) symCp e₂.wb_right (by simp only [symCp, okW, okWI]; grind)
  set c₃ := { c₂ with nreg := regB c₂.nmem symCp c₂.nreg } with hc₃
  have q3 : agreesOn r c₃ c₂, (r < sw 645 ∨ sw 647 < r) := fun r hr => by
    simp only [hc₃, symCp, regB, regI, cT1, sw] at hr ⊢
    rwd [upd_other, upd_other, upd_other]
  refine ⟨c₃, 2 + (k₂ + 3), e₁ ;; e₂ ;; e₃, by omega, ?_, ⟨s, ?_, hsl, hse⟩, ?_⟩
  · have f₁ := frame_regs 2 (fun r hr => auto q1 r)
      rfl rfl rfl rfl
    exact frame_ioB (frame_ioB (f₁.trans (auto (frame_of_irs hI₂ hf₂).trans)))
  · refine symPtIn_transport hs ?_ ?_ ?_ <;>
    simp only [hc₃, symCp, regB, regI, cT1, iY, sw, Nat.reduceAdd] <;>
    grind
  · intro r hr hrA h1 h2
    rw [q3 r h1, hk2 r hr (by swoInit2) hrA]
    exact q1 r (by swoInit2) (by swoInit2)

/-! ## The model descriptor of `C₁` -/


/-- The head: `MD₁ := ALLOC`, `CD₁ := ALLOC + 1`, `0` at `MD₁`. -/
def mdHead : List Instr := [.copyN MD₁ ALLOC, .addN CD₁ ALLOC K1, .storeN MD₁ K0]

/-- Copy word `k` of the descriptor at `sw 20` to `CD₁ + k`. -/
def mdCpW (k : ℕ) : List Instr := [.addN iA (sw 20) k, .loadN iV iA, .addN iA CD₁ k, .storeN iA iV]

/-- **The model descriptor of `C₁`.** -/
def md1S : Stmt :=
  block mdHead ;; block (mdCpW K0) ;; block (mdCpW K1) ;; block (mdCpW K2) ;;
    block (mdCpW K3) ;; block (mdCpW K4) ;; .instr (.addN ALLOC ALLOC K6)

/-- The state during the copy: `j` words copied. -/
def MdInv (c : Config) (A S j : ℕ) (c' : Config) : Prop :=
  c'.nreg MD₁ = A ∧ c'.nreg CD₁ = A + 1 ∧ c'.nmem A = 0 ∧
    (∀ i, i < j → c'.nmem (A + 1 + i) = c.nmem (S + i)) ∧
    sameBelow A c'.nmem c.nmem ∧
    keeps c' c [MD₁, CD₁, iA, iV] ∧
    c'.rreg = c.rreg ∧ c'.rmem = c.rmem ∧ c'.output = c.output

theorem mdCpW_step
    (hw : WordsBounded W c₁) (hI : MdInv c A S j c₁) (hS : c.nreg (sw 20) = S)
    (hSA : S + 5 ≤ A) (hAW : A + 6 ≤ W) (hj : j < 5) (hk : c.nreg k = j)
    (hk1 : k ≠ MD₁) (hk2 : k ≠ CD₁) (hk3 : k ≠ iA) (hk4 : k ≠ iV) :
    ∃ c₂, Exec P W (block (mdCpW k)) c₁ c₂ 4 ∧ MdInv c A S (j + 1) c₂ := by
  obtain ⟨h1⟩ := hI
  have n20 : c₁.nreg (sw 20) = S := by
    grind
  have nk : c₁.nreg k = j := by grind
  have e₁ := auto Exec.addN (P := P) hw iA (sw 20) k
  have e₂ := Exec.loadN (P := P) e₁.wb_right iV iA
  have e₃ := auto Exec.addN (P := P) e₂.wb_right iA CD₁ k
  have e₄ := Exec.storeN (P := P) e₃.wb_right iA iV
  refine ⟨_, Exec.block_cons e₁ (Exec.block_cons e₂ (Exec.block_cons e₃ (Exec.block_cons e₄
    (Exec.block_nil e₄.wb_right)))), ?_⟩
  simp only
  rw [show ∀ v, upd (upd (upd c₁.nreg iA (c₁.nreg (sw 20) + c₁.nreg k)) iV v) iA
      ((upd (upd c₁.nreg iA (c₁.nreg (sw 20) + c₁.nreg k)) iV v) CD₁ +
        (upd (upd c₁.nreg iA (c₁.nreg (sw 20) + c₁.nreg k)) iV v) k) iA = A + 1 + j by
      grind, show ∀ v, upd (upd (upd c₁.nreg iA (c₁.nreg (sw 20) + c₁.nreg k)) iV v) iA
      ((upd (upd c₁.nreg iA (c₁.nreg (sw 20) + c₁.nreg k)) iV v) CD₁ +
        (upd (upd c₁.nreg iA (c₁.nreg (sw 20) + c₁.nreg k)) iV v) k) iV = v by
      grind, upd_same, n20, nk]
  grind [MdInv]

section
variable (hw : WordsBounded W c)
include hw

set_option maxRecDepth 20000 in
theorem mdHead_exec
    (k0 : c.nreg K0 = 0) (k1 : c.nreg K1 = 1) (hW : c.nreg ALLOC + 6 ≤ W) :
    runsEq P W (block mdHead) c 3 c₁, MdInv c (c.nreg ALLOC) (c.nreg (sw 20)) 0 c₁ := by
  unfold mdHead MdInv
  simp only [MD₁, CD₁, K0, K1, ALLOC, iA, iV, sw, Nat.reduceAdd] at *
  exec_block
  all_goals grind

set_option maxRecDepth 20000 in
/-- **The model descriptor of `C₁`** at the allocator `A`: `0` at `A`, the five words of the
descriptor at `sw 20` at `A + 1 …`; `MD₁ = A`, `CD₁ = A + 1`, the allocator at `A + 6`. -/
theorem md1S_exec (hK : Consts c)
    (hS : c.nreg (sw 20) + 5 ≤ c.nreg ALLOC) (hW : c.nreg ALLOC + 6 ≤ W) :
    runsEq P W md1S c 24 c', c'.nreg ALLOC = c.nreg ALLOC + 6 ∧
      c'.nreg MD₁ = c.nreg ALLOC ∧ c'.nreg CD₁ = c.nreg ALLOC + 1 ∧ c'.nmem (c.nreg ALLOC) = 0 ∧
      (∀ i, i < 5 → c'.nmem (c.nreg ALLOC + 1 + i) = c.nmem (c.nreg (sw 20) + i)) ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      keeps c' c [ALLOC, MD₁, CD₁, iA, iV] ∧
      sameRest c' c := by
  obtain_k0
  set A := c.nreg ALLOC with hA
  set S := c.nreg (sw 20) with hSd
  obtain ⟨c₁, kH, eH, hkH, I₁⟩ := auto mdHead_exec (P := P)
  have hSA := hS
  obtain ⟨c₂, e₄, I₂⟩ := auto mdCpW_step (P := P) eH.wb_right I₁ rfl
  obtain ⟨c₃, e₅, I₃⟩ := auto mdCpW_step (P := P) e₄.wb_right I₂ rfl
  obtain ⟨c₄, e₆, I₄⟩ := auto mdCpW_step (P := P) e₅.wb_right I₃ rfl
  obtain ⟨c₅, e₇, I₅⟩ := auto mdCpW_step (P := P) e₆.wb_right I₄ rfl
  obtain ⟨c₆, e₈, I₆⟩ := auto mdCpW_step (P := P) e₇.wb_right I₅ rfl
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := I₆
  have gA : c₆.nreg ALLOC = A := by grind
  have g6' : c₆.nreg K6 = 6 := by
    grind
  refine ⟨_, _, eH ;; e₄ ;; e₅ ;; e₆ ;; e₇ ;; e₈ ;; auto Exec.addN e₈.wb_right ALLOC ALLOC K6, by omega, ?_, ?_, ?_,
    g3, g4, g5, by grind, g7, g8, g9⟩
  all_goals grind
