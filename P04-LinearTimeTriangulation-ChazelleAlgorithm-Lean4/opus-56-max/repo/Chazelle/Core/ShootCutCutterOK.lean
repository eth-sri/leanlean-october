module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutCutter2
public import Chazelle.Core.NFBuildMain

/-!
# WP-G, part 36: the arc-cutter meets `CutterOK`

`cutter_ok`: the arc-cutter `cutter` (the set-up, the core with `cutEmit`, the finish) meets
`CutterOK` for the grade-table context, with `G(γ) = κc (⌈log₂ γ⌉ + 1)` pieces and steps and
granularity `cutGran γ`.
-/

namespace Chazelle.Core.ShootCut

open Machine
open Chazelle.Chain (sideInArc)

@[expose] public section

variable {m : ℕ → ℕ} {B : ℕ} {Q : Polygon} {C C' : Chain}

/-- The registers the arc-cutter writes: bands `1, 5, 14, 15` and the allocator. -/
def Bcut (r : ℕ) : Bool :=
  decide (r / 10000 = 1) || decide (r / 10000 = 5) || decide (r / 10000 = 14) ||
    decide (r / 10000 = 15) || decide (r = 9999)

attribute [grind =] Bcut

theorem wrM_cutter : BuildRam.wrM Bcut cutter = true := by decide

/-- The real registers the arc-cutter writes: bands `1, 5, 14, 15`. -/
def BcutR (r : ℕ) : Bool :=
  decide (r / 10000 = 1) || decide (r / 10000 = 5) || decide (r / 10000 = 14) ||
    decide (r / 10000 = 15)

attribute [grind =] BcutR

theorem wrM2_cutter : BuildRam.wrM2 Bcut BcutR cutter = true := by decide

theorem chainModel_ne_interior' (C : Chain) (Q : Polygon) : C.model ≠ Q.interiorModel := by
  intro_h

/-- The model descriptor of a chain model holds a chain descriptor. -/
theorem modelDesc_chain {M : Model}
    (h : ModelDescAt m B Q M) (hM : M = C.model) :
    m B = 0 ∧ ∃ H C', ChainDescAt m (B + 1) Q H C' ∧ M = C'.model := by
  grind [ModelDescAt, chainModel_ne_interior']

/-- **A chain descriptor determines the chain.** -/
theorem chainDesc_unique {H H' : Host}
    (h : ChainDescAt m B Q H C) (h' : ChainDescAt m B Q H' C') : C = C' := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  obtain ⟨h1', h2', h3', h4', -⟩ := h'
  have hH := NFLoc.hostAt_unique h1 h1'
  subst hH
  obtain ⟨P⟩ := C
  obtain ⟨P'⟩ := C'
  grind

/-- The constant of the arc-cutter. -/
def κc : ℕ := 2500000

attribute [grind =] κc

/-- **The arc-cutter meets `CutterOK`.** -/
theorem cutter_ok (O : OracleIface) :
    CutterOK cutter oracleBands (fun γ => κc * (Nat.clog 2 γ + 1)) cutGran O.gradeCtx
      OkModel := by
  intro P W c hw hpre hcost
  obtain ⟨hG, hHW, hX, hcap, hMDWF, M, hMD, hOk, hsP, heP, hs1, he1, -, hin2, hwt⟩ := hpre
  -- the inputs
  set MD := c.nreg 150000 with hMDd
  set γ := c.nreg 150009 with hγd
  set h := c.nreg 150013 with hhd
  set A₀ := c.nreg ALLOC with hA₀
  set m₀ := c.nmem with hm₀
  set s : WPos := ⟨c.nreg 150001, c.nreg 150002⟩ with hsd
  set e : WPos := ⟨c.nreg 150003, c.nreg 150004⟩ with hed
  replace_hX
  replace_hMD
  replace he1 : e.edge < M.W.n := he1
  replace_hin2
  replace hcost : A₀ + κc * (Nat.clog 2 γ + 1) ≤ W := hcost
  -- the chain
  obtain_H₀
  obtain ⟨hD5, hwfC⟩ := hwf6 h0
  obtain ⟨hlen, hHwf, hHA, hsC⟩ := hwfC H C hD
  have hn3 := Chazelle.Jordan.simple_three_le hG.1
  have hAW : A₀ ≤ W := by omega
  have hnW := chainModel_n C
  rw_hnW
  have hlog := Nat.log_le_clog 2 γ
  obtain ⟨c₁, k₁, Nmax, e₁, hk₁, hI₁, hlt, fr₁, m₁⟩ := cutInit_exec (P := P) c hw (m₀ := m₀)
    (by grind) rfl rfl (by
      have hΛ := hX.holds.1
      have h2 : 2 ^ (m₀ h - 1) ≤ 2 ^ topGrade P.n := auto Nat.pow_le_pow_right
      have h3 := auto Setup.pow_topGrade_le (n := P.n)
      grind) (by grind)
  obtain ⟨c₂, k₂, ps, e₂, hk₂, hI₂, arc, hok, hl⟩ := auto core_exec S (cutEmit_ok S _) (mode := c.nreg 150020) hD
    _ rfl c₁ e₁.wb_right _ _
    _ _ _
    _ _ _
    _ hI₁ hsP heP hs1 he1 hin2 hwt
  rw [List.nil_append] at hI₂
  obtain ⟨c₃, k₃, e₃, hk₃, o10, om, omo, oA, oAk, -⟩ :=
    cutFin_exec (P := P) c₂ e₂.wb_right hI₂ (by linarith)
  have ex : Exec P W cutter c c₃ (k₁ + (k₂ + k₃)) := by
    exact e₁ ;; e₂ ;; e₃
  have fM := BuildRam.exec_frameM ex wrM_cutter
  have fR := BuildRam.exec_frameM2 ex wrM2_cutter
  have hA₂ := hI₂.alloc
  have hrec := hI₂.recs
  rw [List.take_of_length_le (by linarith)] at hrec
  have hne := arc.ne
  have hpos := List.length_pos_of_ne_nil hne
  refine ⟨c₃, k₁ + (k₂ + k₃), ex, ?_, ?_, ?_⟩
  · -- the cost
    show k₁ + (k₂ + k₃) ≤ κc * (Nat.clog 2 γ + 1)
    grind
  · -- the pieces
    intro M' hM'
    have hM'C : M' = C.model := by
      rcases (show ModelDescAt m₀ MD P.sheared M' from hM') with ⟨-, H'⟩ | ⟨h1, -⟩
      all_goals grind [chainDesc_unique]
    subst hM'C
    have hpc : ∀ a, A₀ < a → c₃.nmem a = c₂.nmem a := by grind
    have w0 : ∀ i hi, c₃.nmem (A₀ + 1 + 7 * i + 0) = (ps[i]'hi).s.edge :=
      fun i hi => by rwd [hpc, Nat.add_zero]; exact (hrec i hi).1
    have w1 : ∀ i hi, c₃.nmem (A₀ + 1 + 7 * i + 1) = (ps[i]'hi).s.hgt :=
      fun i hi => by rwd [hpc]; exact (hrec i hi).2.1
    have w2 : ∀ i hi, c₃.nmem (A₀ + 1 + 7 * i + 2) = (ps[i]'hi).e.edge :=
      fun i hi => by rwd [hpc]; exact (hrec i hi).2.2.1
    have w3 : ∀ i hi, c₃.nmem (A₀ + 1 + 7 * i + 3) = (ps[i]'hi).e.hgt :=
      fun i hi => by rwd [hpc]; exact (hrec i hi).2.2.2.1
    have w4 : ∀ i hi, c₃.nmem (A₀ + 1 + 7 * i + 4) = (ps[i]'hi).kind :=
      fun i hi => by rwd [hpc]; exact (hrec i hi).2.2.2.2.1
    have w56 : ∀ i hi, (ps[i]'hi).kind = 1 →
        c₃.nmem (A₀ + 1 + 7 * i + 5) = c₃.nmem (ps[i]'hi).entry ∧
        c₃.nmem (A₀ + 1 + 7 * i + 6) = c₃.nmem ((ps[i]'hi).entry + 1) := fun i hi hk => by
      have he := entry_lt S (hok _ (List.getElem_mem hi)) hk
      obtain ⟨b5⟩ := (hrec i hi).2.2.2.2.2 hk
      grind
    have kS : ∀ i hi, C.model.key P.sheared
        ⟨c₃.nmem (A₀ + 1 + 7 * i + 0), c₃.nmem (A₀ + 1 + 7 * i + 1)⟩ =
        C.model.key P.sheared (ps[i]'hi).s := fun i hi => by rw [w0 i hi, w1 i hi]
    have kE : ∀ i hi, C.model.key P.sheared
        ⟨c₃.nmem (A₀ + 1 + 7 * i + 2), c₃.nmem (A₀ + 1 + 7 * i + 3)⟩ =
        C.model.key P.sheared (ps[i]'hi).e := fun i hi => by rw [w2 i hi, w3 i hi]
    dsimp only
    rw [show rd c₃ bCut 10 = A₀ from o10, om]
    refine ⟨le_rfl, by omega, ?_, hpos, ?_, ?_, fun i hi => ?_, fun i hi => ?_,
      fun i hi hk => ?_, fun i hi hk => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · show ps.length ≤ κc * (Nat.clog 2 γ + 1)
      grind
    · rw [kS 0 hpos, (List.head_eq_getElem hne).symm, arc.hs]; rfl
    · rwd [kE, (List.getLast_eq_getElem hne).symm, arc.he]; rfl
    · rwd [kE, kS (i + 1) hi, arc.ch i hi]
    · rwd [kS, kE]
      exact arc.e6 i hi
    · rw [kS i hi, kE i hi]
      exact auto (hok _ (List.getElem_mem hi)).2.2.2.2.2.1
    · obtain ⟨b5, b6⟩ := auto w56 i
      rw [kS i hi, kE i hi, b5, b6, w0 i hi, w1 i hi, w2 i hi, w3 i hi]
      exact auto kind1_facts (hok _ (List.getElem_mem hi)) _ hX (show ∀ a, a < A₀ → c₃.nmem a = m₀ a by grind)
    · have hp := hok _ (List.getElem_mem hi)
      rw [w0 i hi, w1 i hi, w2 i hi, w3 i hi, hnW]
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
    · rw [w4 i hi]
      rcases (hok _ (List.getElem_mem hi)).2.2.2.2.1 with h | h <;> omega
  grind
