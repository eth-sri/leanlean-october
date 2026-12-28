module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseOracleQPlan

/-!
# WP-M (E7-B, RAM part 12): the parameters of the sub-queries and the answer

* `setOne`, `setTwoA`, `setTwoB`: the parameters `u, sh, ee, eh, L` of the sub-queries
  (`170033 … 170037`) of `plan_one` and `plan_two`;
* `outI`: the answer of the interior shooter from the running best hit: the flag `140010`, and
  the interior-walk position `iPos` of the best hit's boundary symbolic point in `140011`,
  `140012` (`outI_exec`).
-/

namespace Chazelle.Core.IOrc

open Machine Machine.Stmt Programs SignK SweepPrim
open Chazelle.Visibility (rayPt)

@[expose] public section

/-! ## The programs -/

/-- One sub-query: the normalized query itself. -/
def setOne : Stmt :=
  block [.copyN 170033 170001, .copyN 170034 170002, .copyN 170035 170031, .copyN 170036 170030,
    .copyN 170037 170032]

/-- The first of two sub-queries: two edges from the start. -/
def setTwoA : Stmt :=
  block [.copyN 170033 170001, .copyN 170034 170002, .constN 170035 2, .constN 170036 0,
    .constN 170037 2]

/-- The second of two sub-queries: from the vertex `(e₁ + 2) mod n` to the end. -/
def setTwoB : Stmt :=
  block [.addN 170033 170001 170018, .constN 170034 0, .subN 170035 170031 170018,
      .copyN 170036 170030, .subN 170037 170032 170018] ;;
    .ifLtN 170033 170010 .skip (block [.subN 170033 170033 170010])

/-- The answer at a vertex. -/
def outV : Stmt :=
  block [.copyN 170095 170072] ;;
    ivF ;; block [.constN 140010 1, .copyN 140011 170096, .constN 140012 0]

/-- The answer on an edge. -/
def outE : Stmt :=
  block [.copyN 170095 170072] ;;
    iEdgeF ;; block [.constN 140010 1, .copyN 140011 170096, .addN 140012 170073 170011]

/-- **The answer.** -/
def outI : Stmt :=
  .ifLtN 170070 170011 (block [.constN 140010 0]) (.ifLtN 170071 170011 outV outE)

/-- The registers the parameter blocks write. -/
def Bset (r : ℕ) : Bool := decide (170033 ≤ r ∧ r < 170038)

attribute [grind =] Bset

theorem wr_setOne : wr Bset setOne = true := by decide
theorem wr_setTwoA : wr Bset setTwoA = true := by decide
theorem wr_setTwoB : wr Bset setTwoB = true := by decide

/-- The registers the answer writes. -/
def Bout (r : ℕ) : Bool :=
  decide (140010 ≤ r ∧ r < 140013) || decide (r = 170092 ∨ r = 170095 ∨ r = 170096)

attribute [grind =] Bout

theorem wr_outI : wr Bout outI = true := by decide

/-! ## Execution -/

section exec

variable {P : Polygon} {W : ℕ} {O : OracleIface} {s : Stat}

set_option hygiene false

local macro "obtain_c_11" : tactic => `(tactic| (
    obtain ⟨c', k, e, h1, h2, h3, h4, h5, h6⟩ := h))

section
variable (c : Config) (hw : WordsBounded W c)
include hw

theorem setOne_exec :
    runsEq P W setOne c 5 c', c'.nreg 170033 = c.nreg 170001 ∧
      c'.nreg 170034 = c.nreg 170002 ∧ c'.nreg 170035 = c.nreg 170031 ∧
      c'.nreg 170036 = c.nreg 170030 ∧ c'.nreg 170037 = c.nreg 170032 ∧ FrameB Bset c c' := by
  suffices h : ∃ c' k, Exec P W setOne c c' k ∧ k = 5 ∧ c'.nreg 170033 = c.nreg 170001 ∧
      c'.nreg 170034 = c.nreg 170002 ∧ c'.nreg 170035 = c.nreg 170031 ∧
      c'.nreg 170036 = c.nreg 170030 ∧ c'.nreg 170037 = c.nreg 170032 by
    obtain_c_11
    exact ⟨c', k, e, h1, h2, h3, h4, h5, h6, exec_frameB e wr_setOne⟩
  exec_block
  grind

theorem setTwoA_exec (hW : 2 ≤ W) :
    runsEq P W setTwoA c 5 c', c'.nreg 170033 = c.nreg 170001 ∧
      c'.nreg 170034 = c.nreg 170002 ∧ c'.nreg 170035 = 2 ∧ c'.nreg 170036 = 0 ∧
      c'.nreg 170037 = 2 ∧ FrameB Bset c c' := by
  suffices h : ∃ c' k, Exec P W setTwoA c c' k ∧ k = 5 ∧ c'.nreg 170033 = c.nreg 170001 ∧
      c'.nreg 170034 = c.nreg 170002 ∧ c'.nreg 170035 = 2 ∧ c'.nreg 170036 = 0 ∧
      c'.nreg 170037 = 2 by
    obtain_c_11
    exact ⟨c', k, e, h1, h2, h3, h4, h5, h6, exec_frameB e wr_setTwoA⟩
  exec_block
  all_goals grind

theorem setTwoB_exec (hS : SEnv P W O s c)
    (he1 : s.e₁ < P.n) :
    runs P W setTwoB c 8 c', c'.nreg 170033 = (s.e₁ + 2) % P.n ∧
      c'.nreg 170034 = 0 ∧ c'.nreg 170035 = c.nreg 170031 - 2 ∧
      c'.nreg 170036 = c.nreg 170030 ∧ c'.nreg 170037 = c.nreg 170032 - 2 ∧
      FrameB Bset c c' := by
  suffices h : ∃ c' k, Exec P W setTwoB c c' k ∧ k ≤ 8 ∧ c'.nreg 170033 = (s.e₁ + 2) % P.n ∧
      c'.nreg 170034 = 0 ∧ c'.nreg 170035 = c.nreg 170031 - 2 ∧
      c'.nreg 170036 = c.nreg 170030 ∧ c'.nreg 170037 = c.nreg 170032 - 2 by
    obtain_c_11
    exact ⟨c', k, e, h1, h2, h3, h4, h5, h6, exec_frameB e wr_setTwoB⟩
  have_hW
  have hn := hS.n3
  refine spec_seq ?_
  exec_block
  · rw [hS.r1, hS.r18]; omega
  · omega
  by_cases h : s.e₁ + 2 < P.n
  · refine spec_ifLtN_true (by config_simp; rw [hS.r1, hS.r18, hS.r10]; omega) ?_
    refine spec_skip ‹_› ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩ <;> config_simp
    · rw [hS.r1, hS.r18, Nat.mod_eq_of_lt h]
    · rw [hS.r18]
    · rw [hS.r18]
  · refine spec_ifLtN_false (by config_simp; rw [hS.r1, hS.r18, hS.r10]; omega) ?_
    exec_block
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩ <;> config_simp
    · rwd [hS.r1, hS.r18, hS.r10, Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt]
    · rw [hS.r18]
    · rw [hS.r18]

/-- **The answer of the interior shooter.** -/
theorem outI_exec (hS : SEnv P W O s c) {S : Set Point}
    {z : Point} {σ : ℝ} (hB : BestI P c S z σ) :
    runs P W outI c 20 c', (c'.nreg 140010 = 1 → ∃ t, FirstHit S z σ t ∧
        P.sheared.interiorModel.ProperPos P.sheared P.n ⟨c'.nreg 140011, c'.nreg 140012⟩ ∧
        c'.nreg 140011 < P.sheared.interiorModel.W.n ∧
        P.sheared.interiorModel.pos P.sheared ⟨c'.nreg 140011, c'.nreg 140012⟩ = rayPt z σ t) ∧
      (c'.nreg 140010 ≠ 1 → NoHit S z σ) ∧ FrameB Bout c c' := by
  have_hQ_2
  have hD : P.sheared.DistinctHeights := (goodShear_epsOf hS.good.2).2.1
  have hn := hS.n3
  have_hW
  suffices h : ∃ c' k, Exec P W outI c c' k ∧ k ≤ 20 ∧
      (c'.nreg 140010 = 1 → ∃ t, FirstHit S z σ t ∧
        P.sheared.interiorModel.ProperPos P.sheared P.n ⟨c'.nreg 140011, c'.nreg 140012⟩ ∧
        c'.nreg 140011 < P.sheared.interiorModel.W.n ∧
        P.sheared.interiorModel.pos P.sheared ⟨c'.nreg 140011, c'.nreg 140012⟩ = rayPt z σ t) ∧
      (c'.nreg 140010 ≠ 1 → NoHit S z σ) by
    obtain ⟨c', k, e, h1, h2, h3⟩ := h
    exact ⟨c', k, e, h1, h2, h3, exec_frameB e wr_outI⟩
  obtain ⟨hb1, hb2, hb3⟩ := hB
  unfold outI
  by_cases g : c.nreg 170070 < c.nreg 170011
  · refine spec_ifLtN_true g ?_
    exec_block
    · omega
    refine ⟨by omega, by grind, fun _ => hb3 (by rw [hS.r11] at g; omega)⟩
  refine spec_ifLtN_false g ?_
  obtain ⟨sb, t, hsb, hbs, hfh, hev⟩ := hb2 (by rw [hS.r11] at g; omega)
  have hbsQ := hbs
  rw [← hQ] at hn
  obtain ⟨hpp, hlt, hpos⟩ := auto iPos_spec
  rw [hev] at hpos
  cases sb with
  | vtx q =>
    obtain ⟨k0, kq⟩ := hsb
    refine spec_ifLtN_true (by rw [k0, hS.r11]; omega) ?_
    refine spec_seq ?_
    exec_block
    obtain ⟨c₂, k₂, e₂, hk₂, rfl⟩ := ivF_exec _ (‹WordsBounded W { c with nreg := upd c.nreg 170095 (c.nreg 170072) }›) (by exact hS.r11)
    refine spec_seq ⟨_, k₂, e₂, ?_⟩
    have w₂ := e₂.wb_right
    exec_block
    · omega
    · omega
    have hiv : ivV (c.nreg 170014) (c.nreg 170019) (c.nreg 170072) = iv P.sheared q := by
      rw [kq]; exact hS.ivv q
    refine ⟨by omega, fun _ => ⟨t, hfh, ?_, ?_, ?_⟩, by grind⟩
    · grind [iPos]
    · config_simp; rwa [hiv, mi_n]
    · config_simp; rwa [hiv]
  | onEdge e h =>
    obtain ⟨k0, ke, kh⟩ := hsb
    refine spec_ifLtN_false (by omega) ?_
    refine spec_seq ?_
    exec_block
    have he : e < P.n := by have := hbs.1; omega
    have hh : h < P.n := by have := hbs.2.1; omega
    obtain ⟨c₂, k₂, e₂, hk₂, i96, ir, -⟩ := auto iEdgeF_exec _ (‹WordsBounded W { c with nreg := upd c.nreg 170095 (c.nreg 170072) }›)
      (by exact hS.r11) (by exact hS.r10) (by exact hS.r19)
    refine spec_seq ⟨c₂, k₂, e₂, ?_⟩
    have w₂ := e₂.wb_right
    have b11 : c₂.nreg 170011 = 1 := by rwd [ir]; exact hS.r11
    have hie : c₂.nreg 170096 = iEdge P.sheared e := by
      rw [i96]; config_simp; rw [ke, ← hS.iev e]
    exec_block
    · omega
    · grind
    refine ⟨by omega, fun _ => ⟨t, hfh, ?_, ?_, ?_⟩, by grind⟩
    · grind [iPos]
    · config_simp; rw [hie, mi_n]; grind
    · config_simp; rwa [hie, show c₂.nreg 170073 = h by grind, b11]
