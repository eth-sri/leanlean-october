module

public import ThreeSumApsp.Lang.Compiler.Simulation
public import ThreeSumApsp.Lang.Compiler.StartUp

@[expose] public section

open ThreeSumApsp.WordRam

namespace Light.Compiler

open EndStatement (Instr exec)

variable {W : ℕ}

def _root_.Light.verdictOf (dec : Bool) (r : ℤ) : Bool := !dec || decide (0 < r)
def startCost (P : Program) (dec : Bool) : ℕ := dispPos P dec + frameSize P + 13
def _root_.Light.ramSteps (P : Program) (dec : Bool) (c : ℕ) : ℕ :=
  startCost P dec + stepsPerStep (dispPos P dec) * c
def stackCells (P : Program) (lim : Limits) : ℕ :=
  mainFrame + (frameSize P + 1) * (lim.depth + 1)
def lowCell (P : Program) (dec : Bool) (lim : Limits) : ℕ :=
  max (2 * stackCells P lim) (25 + 4 * dispPos P dec)

structure Holds (W : ℕ) (lim : Limits) (μ : ℕ → ℤ) (m : ℤ → BitVec W) : Prop where
  rep : ∀ a : ℕ, m (a : ℤ) = wd W (μ a)
  bounded : ∀ a, |μ a| ≤ lim.word

structure Input (lim : Limits) (μ : ℕ → ℤ) (i j : ℤ) (m : ℤ → BitVec W) : Prop
    extends Holds W lim μ m where
  arg1 : m cARG1 = wd W i
  arg2 : m cARG2 = wd W j
  arg1_le : |i| ≤ lim.word
  arg2_le : |j| ≤ lim.word

structure Outcome (lim : Limits) (P : Program) (dec : Bool) (m : ℤ → BitVec W) (σ' : State)
    (m' : ℤ → BitVec W) : Prop where
  holds : Holds W lim σ'.mem m'
  result : (m' cRESULT).toInt = σ'.loc 0
  arg1 : m' cARG1 = m cARG1
  arg2 : m' cARG2 = m cARG2
  far : ∀ a : ℤ, a < -(lowCell P dec lim : ℤ) ∨ (lim.space : ℤ) ≤ a → m' a = m a

theorem compileProgram_correct {lim : Limits} {P : Program} {p0 : ℕ} {dec : Bool} {μ : ℕ → ℤ}
    {i j : ℤ} {σ' : State} {c : ℕ} {m : ℤ → BitVec W}
    (h : Exec lim P 0 (mainStmt p0) ⟨frame [0, i, j], μ⟩ σ' c)
    (hfit : Fits W lim (dispPos P dec) (stackCells P lim)) (hm : Input lim μ i j m) :
    ∃ m' : ℤ → BitVec W, exec (compileProgram P p0 dec) (ramSteps P dec c) 0 m
        = some (verdictOf dec (σ'.loc 0), m') ∧ Outcome lim P dec m σ' m' := by
  have hF := three_le_frameSize P
  have hdisp := two_mul_frameSize_add_le_dispPos P dec
  have hframe : mainFrame + frameSize P + 1 ≤ stackCells P lim := by
    have := Nat.le_mul_of_pos_right (frameSize P + 1) (show 0 < lim.depth + 1 by omega)
    unfold stackCells; omega
  let S : Setting W :=
    { toCodeLayout := codeLayout P dec, lim := lim, Q := stackCells P lim, fits := hfit
      offsets_le := by simp only [codeLayout]; omega
      P := P, code := compileProgram P p0 dec
      bodyAt := codeAt_bodies (codeLayout P dec) P _ (codeAt_bodiesCode P p0 dec)
      dispatcherAt := codeAt_dispatcher_dispPos P p0 dec, width _ hb := width_le_frameSize hb }
  have hσ : State.Bounded lim ⟨frame [0, i, j], μ⟩ :=
    bounded_frame (by simp [hm.arg1_le, hm.arg2_le, (abs_nonneg i).trans hm.arg1_le]) hm.bounded
  have hσ' := h.bounded hσ
  have run₁ := steps_start P p0 dec S.inRange_neg_one m
  have keep₁ := agreeOutside_startMem hF (dispPos P dec) m
  obtain ⟨m', n, fin⟩ := sim S h mainPos mainFrame _
    ⟨⟨rel_startMem S.toSizes hF (by simp only [S, codeLayout, mainFrame]; omega)
        (fun a _ => hm.rep a) hm.arg1 hm.arg2, by decide, (Nat.le_succ _).trans hframe⟩,
      codeAt_mainStmt P p0 dec, by simp only [size_mainStmt, S, codeLayout, mainPos]; omega,
      (width_mainStmt p0).trans_le hF, hσ,
      by simp only [S, codeLayout, stackCells, Nat.sub_zero, Nat.mul_succ]; omega⟩
  have hn : n ≤ stepsPerStep (dispPos P dec) * c := fin.le
  have run₂ := fin.run.cast_pos (p' := tailPos (frameSize P))
    (by simp only [tailPos, size_mainStmt, S, codeLayout])
  -- tail
  have hcode := codeAt_tailCode P p0 dec
  have hres := fin.rel.loc 0 (show 0 < frameSize P by omega)
  have hzero := fin.rel.zero
  have hr : InRange W (-(σ'.loc 0)) := hfit.inRange (by rw [abs_neg]; exact hσ'.1 0)
  obtain ⟨k, cfg, hk, run₃, hverdict, hresult, htagree⟩ :
      ∃ (k : ℕ) (cfg : Cfg W), k ≤ 3 ∧ Steps (compileProgram P p0 dec) k ⟨tailPos (frameSize P), m'⟩ cfg ∧
        step (compileProgram P p0 dec) cfg = .inr (verdictOf dec (σ'.loc 0)) ∧
        cfg.mem cRESULT = wd W (σ'.loc 0) ∧ AgreeOutside {cRESULT, cD} m' cfg.mem := by
    have copy : Steps _ 1 ⟨tailPos (frameSize P), m'⟩ ⟨tailPos (frameSize P) + 1, Function.update m' cRESULT (wd W (σ'.loc 0))⟩ :=
      add_zero (σ'.loc 0) ▸ steps_add hcode hres hzero
    cases dec with
    | false =>
      exact ⟨1, _, by omega, copy, step_accept hcode.tail.head, Function.update_self cRESULT _ m',
        (AgreeOutside.refl _ m').update (by simp) _⟩
    | true =>
      have rest := hcode.tail
      have run := (copy.trans (steps_sub rest (by cell_read using hzero) (by cell_read using hres))).trans
        (steps_bltz rest.tail (Function.update_self ..) (by rwa [zero_sub]))
      have keep : AgreeOutside {cRESULT, cD} m' _ :=
        ((AgreeOutside.refl _ m').update (a := cRESULT) (by simp) (wd W (σ'.loc 0))).update (a := cD) (by simp) (wd W (0 - σ'.loc 0))
      by_cases hpos : 0 < σ'.loc 0
      · rw [if_pos (by omega)] at run
        exact ⟨3, _, le_rfl, run, (step_accept rest.tail.tail.tail.head).trans (by simp [verdictOf, hpos]), by dsimp; cell_read, keep⟩
      · rw [if_neg (by omega)] at run
        exact ⟨3, _, le_rfl, run, (step_reject rest.tail.tail.head).trans (by simp [verdictOf, hpos]), by dsimp; cell_read, keep⟩
  have keep := (keep₁.trans_union fin.agree).trans_union htagree
  have far (a : ℤ) (ha : a < -(lowCell P dec lim : ℤ) ∨ (lim.space : ℤ) ≤ a) : cfg.mem a = m a :=
    keep.cell (by
      have hstack : 2 * stackCells P lim ≤ lowCell P dec lim := le_max_left _ _
      have hpool : 25 + 4 * dispPos P dec ≤ lowCell P dec lim := le_max_right _ _
      simp only [Writable, S, codeLayout]; rcases ha with ha | ha <;> cells)
  refine ⟨cfg.mem, exec_mono (c := ⟨0, m⟩) (exec_of_steps ((run₁.trans run₂).trans run₃) hverdict)
      (by simp only [ramSteps, startCost]; omega),
    ⟨⟨fun a => ?_, hσ'.2⟩, hresult ▸ toInt_wd (hfit.inRange (hσ'.1 0)),
      keep.cell (by cells), keep.cell (by cells), far⟩⟩
  by_cases ha : a < lim.space
  · exact htagree.read (by cells) (fin.rel.mem a ha)
  · rw [far _ (Or.inr (by exact_mod_cast not_lt.1 ha)), h.mem_outside a (not_lt.1 ha)]; exact hm.rep a

end Light.Compiler
