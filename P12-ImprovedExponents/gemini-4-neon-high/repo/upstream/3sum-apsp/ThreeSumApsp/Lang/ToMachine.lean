module

public import ThreeSumApsp.Lang.Calls
public import ThreeSumApsp.Lang.Compiler.WholeProgram
public import ThreeSumApsp.Lang.WordSize
public import ThreeSumApsp.Machine.Solving
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Nat.Size

@[expose] public section

open ThreeSumApsp.WordRam

namespace Light

open ThreeSumApsp Compiler
open EndStatement (exec loadWords)

structure Small (s k : ℕ) (params : List ℕ) (lim : Limits) : Prop where
  nonneg : 0 ≤ lim.word
  word : lim.word ≤ (polyBound s k params : ℤ)
  space : lim.space ≤ polyBound s k params
  depth : lim.depth ≤ polyBound s k params

structure ProgramSolvesAt (prob : Problem) (P : Program) (p0 : ℕ) (dec : Bool) (s k : ℕ)
    (x : prob.Inst) (T : ℝ) (lim : Limits) (σ' : State) (c : ℕ) : Prop where
  run : Exec lim P 0 (mainStmt p0) ⟨frame [0, 0, 0], memOf (prob.input x)⟩ σ' c
  time : (c : ℝ) ≤ T
  input_fits : ∀ v ∈ prob.input x, |v| ≤ lim.word
  small : Small s k (prob.params x) lim
  answer : prob.IsAnswer x (verdictOf dec (σ'.loc 0)) fun i => σ'.mem ((prob.input x).length + i)

def ProgramSolves (prob : Problem) (P : Program) (p0 : ℕ) (dec : Bool) (s k : ℕ)
    (dom : prob.Inst → Prop) (T : prob.Inst → ℝ) : Prop :=
  ∀ x, dom x → ∃ (lim : Limits) (σ' : State) (c : ℕ),
    ProgramSolvesAt prob P p0 dec s k x (T x) lim σ' c

def textBound (P : Program) (dec : Bool) : ℕ := 32 + 8 * (frameSize P + 1) + 2 * dispPos P dec
def textBoundBits (P : Program) (dec : Bool) : ℕ := Nat.size (textBound P dec)
def slopeOf (P : Program) (dec : Bool) (s k r : ℕ) : ℕ := textBoundBits P dec + s + k * r + k
def timeConst (P : Program) (dec : Bool) : ℕ :=
  startCost P dec + stepsPerStep (dispPos P dec) + lowCell P dec ⟨0, 0, 0⟩

theorem solves_of_programSolves {prob : Problem} {P : Program} {p0 : ℕ} {dec : Bool} {s k r : ℕ}
    {dom : prob.Inst → Prop} {T : prob.Inst → ℝ} (h : ProgramSolves prob P p0 dec s k dom T)
    (hr : ∀ x, (prob.params x).length ≤ r) :
    Solves prob (compileProgram P p0 dec) (slopeOf P dec s k r) dom
      fun x => (timeConst P dec : ℝ) * T x + timeConst P dec := by
  intro x hx W hadm
  obtain ⟨lim, σ', c, h⟩ := h x hx
  have hfit : Fits W lim (dispPos P dec) (stackCells P lim) := by
    have hword := h.small.word; have hspace := h.small.space; have hdepth := h.small.depth
    set pb := polyBound s k (prob.params x) with hpb
    have hpb_pos : 1 ≤ pb := one_le_polyBound s k _
    have hB : 2 ^ textBoundBits P dec * pb ≤ 2 ^ W := by
      rw [hpb, polyBound_mul]
      exact polyBound_le hadm (hr x) (by unfold slopeOf; omega)
    have hB' : ((2 ^ textBoundBits P dec * pb : ℕ) : ℤ) ≤ (2 : ℤ) ^ W := by exact_mod_cast hB
    have hlt : textBound P dec * pb < 2 ^ textBoundBits P dec * pb :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) hpb_pos
    have htext : textBound P dec * pb =
        32 * pb + 8 * ((frameSize P + 1) * pb) + 2 * (dispPos P dec * pb) := by unfold textBound; ring
    have hstack : (frameSize P + 1) * (lim.depth + 1) ≤ 2 * ((frameSize P + 1) * pb) :=
      (Nat.mul_le_mul_left _ (by omega : lim.depth + 1 ≤ 2 * pb)).trans_eq (by ring)
    have hpool : dispPos P dec ≤ dispPos P dec * pb := Nat.le_mul_of_pos_right _ hpb_pos
    have h8 : ((8 * pb : ℕ) : ℤ) < ((2 ^ textBoundBits P dec * pb : ℕ) : ℤ) := by
      exact_mod_cast (by omega : 8 * pb < 2 ^ textBoundBits P dec * pb)
    exact ⟨by omega, by omega, by unfold stackCells mainFrame; omega, by omega⟩
  have hin : Input lim (memOf (prob.input x)) 0 0 (loadWords W (prob.input x)) :=
    ⟨⟨loadWords_mem_nat W _, AbsLe.abs_getD_le h.small.nonneg h.input_fits⟩,
      loadWords_mem_neg W _ (by decide), loadWords_mem_neg W _ (by decide),
      by simpa using h.small.nonneg, by simpa using h.small.nonneg⟩
  obtain ⟨cfg, hrun, out⟩ := compileProgram_correct h.run hfit hin
  have hsteps : (ramSteps P dec c : ℝ) ≤ (timeConst P dec : ℝ) * T x + timeConst P dec := by
    have hle : ramSteps P dec c ≤ timeConst P dec * c + timeConst P dec :=
      (Nat.add_comm _ _).trans_le (Nat.add_le_add
        (Nat.mul_le_mul_right c (by unfold timeConst; omega)) (by unfold timeConst; omega))
    exact (show (ramSteps P dec c : ℝ) ≤ (timeConst P dec : ℝ) * (c : ℝ) + timeConst P dec by
      exact_mod_cast hle).trans (by have := h.time; gcongr)
  refine ⟨_, _, cfg, hsteps, hrun, ?_⟩
  rw [show output cfg (prob.input x).length = fun i => σ'.mem ((prob.input x).length + i) from
    funext fun i => by rw [WordRam.output, ← Nat.cast_add, out.holds.rep]; exact toInt_wd (hfit.inRange (out.holds.bounded _))]
  exact h.answer

end Light
