module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoLoopM

/-!
# The sweep RAM (WP-D), answers: the query loop (piece H)

`loopS qry sh`: allocate the `4 L` result words at `sw 11` (the allocator of `c₀`; `allocB`, four
words per step of four instructions), then for `j < L.length` (registers `pJ = j`,
`pA = sw 8 + 3 j`, `pR = sw 11 + 4 j`) the per-query procedure `qry sh` (`QrySpec`) and the step
(`incB`).

**`loopSpec_of : QrySpec Aux → TopCountSpec → LoopSpec Aux`**: the result list at `sw 11`, cost
`loopCost (5 κq + 21)` (at most five brute-force queries, `qCost_sum`).
-/

namespace Chazelle.Core.SweepIo

open Machine Machine.Stmt Programs SweepRam

@[expose] public section

/-! ## The program -/

variable {k n A₁ Fg T κ S : ℕ}

/-- Allocate four words (four instructions). -/
def allocB : Stmt :=
  block [.addN ALLOC ALLOC K4, .addN pJ pJ K1, .constN (sw 5003) 0, .constN (sw 5004) 0]

/-- The step of the query loop. -/
def incB : Stmt := block [.addN pJ pJ K1, .addN pA pA K3, .addN pR pR K4]

/-- **The query loop.** -/
def loopS (qry : Stmt → Stmt) (sh : Stmt) : Stmt :=
  block [.constN pJ 0] ;; .whileLtN pJ (sw 9) allocB ;;
    block [.constN pJ 0, .copyN pA (sw 8), .copyN pR (sw 11)] ;;
      .whileLtN pJ (sw 9) (qry sh ;; incB)

/-! ## Lemmas -/

theorem getD_snoc_lt {α : Type} {R : List α} {r d : α} (hk : k < R.length) :
    (R ++ [r]).getD k d = R.getD k d := by
  grind

theorem getD_snoc_eq {α : Type} {R : List α} {r d : α} : (R ++ [r]).getD R.length d = r := by
  grind

theorem loop_cost_le
    (hS : S ≤ n * (κ * (Fg + T + 1)) + 5 * (κ * (A₁ + 1) * (Fg + 1)) + 5 * n) :
    1 + (6 * n + 2 + (3 + (S + 2))) ≤
      (5 * κ + 21) * (n + 1) * (Fg + T + 1) + (5 * κ + 21) * (A₁ + 1) * (Fg + 1) := by
  grind

section exec

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

section
variable (hI : IInv W c₀ c) (hK : Consts c)
include hI hK

theorem allocB_irs (hroom : c.nreg ALLOC + 4 ≤ W)
    (hj : c.nreg pJ + 1 ≤ W) :
    IRS P W c₀ allocB c 4 (fun c' => c'.nreg ALLOC = c.nreg ALLOC + 4 ∧
      c'.nreg pJ = c.nreg pJ + 1 ∧
      (agreesOn r c' c, r ≠ ALLOC → r ≠ pJ → r ≠ sw 5003 → r ≠ sw 5004) ∧
      c'.nmem = c.nmem) := by
  have_k1_2
  have k4 : c.nreg 240613 = 4 := hK.2.2.2.1
  have hw := hI.hw
  have ex : runsEq P W (block [.addN 9999 9999 240613, .addN 245000 245000 240611,
      .constN 245003 0, .constN 245004 0]) c 4 c', c'.nreg 9999 = c.nreg 9999 + 4 ∧
      c'.nreg 245000 = c.nreg 245000 + 1 ∧
      keeps c' c [9999, 245000, 245003, 245004] ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
    exec_block
    all_goals grind
  obtain ⟨c', k, ex, hk, h1, h2, h3, h4, h5, h6, h7⟩ := ex
  refine IRS.ofExec hI ex (by omega) (fun r hr hra => h3 r hra ?_ ?_ ?_) h5
    (by grind) h6 h7 (by grind)
    (by grind) (by grind)
  all_goals grind

theorem incB_irs (h1 : c.nreg pJ + 1 ≤ W)
    (h2 : c.nreg pA + 3 ≤ W) (h3 : c.nreg pR + 4 ≤ W) :
    IRS P W c₀ incB c 3 (fun c' => c'.nreg pJ = c.nreg pJ + 1 ∧ c'.nreg pA = c.nreg pA + 3 ∧
      c'.nreg pR = c.nreg pR + 4 ∧
      keeps c' c [pJ, pA, pR] ∧ c'.nmem = c.nmem) := by
  have_k1_2
  have k3 : c.nreg 240616 = 3 := hK.2.2.2.2.2.2
  have k4 : c.nreg 240613 = 4 := hK.2.2.2.1
  have hw := hI.hw
  have ex : runsEq P W (block [.addN 245000 245000 240611, .addN 245001 245001 240616,
      .addN 245002 245002 240613]) c 3 c', c'.nreg 245000 = c.nreg 245000 + 1 ∧
      c'.nreg 245001 = c.nreg 245001 + 3 ∧ c'.nreg 245002 = c.nreg 245002 + 4 ∧
      keeps c' c [245000, 245001, 245002] ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
    exec_block
    all_goals grind
  obtain ⟨c', k, ex, hk, e1, e2, e3, e4, e5, e6, e7, e8⟩ := ex
  refine IRS.ofExec hI ex (by omega) (fun r hr hra => e4 r ?_ ?_ ?_) e6
    (by grind) e7 e8 (by grind)
    (by grind)
    (by grind)
  all_goals grind

end

end exec

/-! ## The loop -/

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
open Classical in
/-- **The query loop** from the per-query procedure (piece H). -/
theorem loopSpec_of {Aux : Polygon → Merge.Junction → NF → Config → Prop} (hq : QrySpec Aux)
    (hT : TopCountSpec) : LoopSpec Aux := by
  obtain ⟨qry, κq, hqry⟩ := hq
  refine ⟨loopS qry, fun D => 5 * κq D + 21, ?_⟩
  intro sh Bs F X Ok hsh hBs hXl P W c₀ J H N₁ N₂ E L i hB hroom
  have hI₀ : IInv W c₀ c₀ := ⟨hB.hw, by omega, le_rfl, by omega, by grind⟩
  set n := L.length with hn
  set f : ℕ → ℕ := fun j => qCost κq F c₀ J P N₁ N₂ L i j with hf
  have hcost := loop_cost_le (show ∑ j ∈ Finset.range n, (f j + 5) ≤
      n * (κq (c₀.nreg (sw 6)) * (F (c₀.nreg (sw 5)) + c₀.nreg TLR + 1)) +
        5 * (κq (c₀.nreg (sw 6)) * (N₁.arcs.length + 1) * (F (c₀.nreg (sw 5)) + 1)) + 5 * n by
      have hsum' : ∑ j ∈ Finset.range n, f j ≤
          n * (κq (c₀.nreg (sw 6)) * (F (c₀.nreg (sw 5)) + c₀.nreg TLR + 1)) +
            5 * (κq (c₀.nreg (sw 6)) * (N₁.arcs.length + 1) * (F (c₀.nreg (sw 5)) + 1)) := qCost_sum hT hB.hA.hG hB.hA.hP
          hB.hA.hNF₂ hB.hend
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
      omega)
  unfold loopCost at hroom ⊢
  beta_reduce at hroom ⊢
  rw [← hn] at hroom ⊢
  have hn9 : c₀.nreg (sw 9) = n := hB.hLn
  have hnW : n ≤ W := by omega
  have hAW : c₀.nreg ALLOC ≤ W := hB.hw.1 _
  have hLm := hB.hLm
  have h11 := hB.hres
  -- the cost of the whole loop
  refine (IRS.seq (K₁ := 1)
    ((IRS.block [.constN pJ 0] hI₀ ⟨⟨iscr_sw (by unfold pJ sw; omega) (by unfold pJ sw; omega),
      Nat.zero_le _⟩, trivial⟩).mono le_rfl fun _ h => h) ?_).mono hcost fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' hc₁
  have j1 : c₁.nreg pJ = 0 := by rw [hc₁]; simp [regB, regI]
  -- 1. the allocation
  let Ia : Config → Prop := fun c => c.nreg pJ ≤ n ∧ c.nreg ALLOC = c₀.nreg ALLOC + 4 * c.nreg pJ
  have hA1e : c₁.nreg ALLOC = c₀.nreg ALLOC := by
    rw [hc₁]; simp only [regB, regI]
    exact upd_other _ _ _ (by unfold ALLOC pJ sw; omega)
  refine IRS.seq
    ((IRS.whileP Ia (fun c => 6 * (n - c.nreg pJ))
      (fun c hI hc hlt hrm => ⟨4, (allocB_irs hI (hB.hA.hK.fix hI)
        (by omega)
        (by omega)).mono le_rfl
        fun c' h => by
          obtain ⟨a1, a2, -⟩ := h
          rw [hI.hin (sw 9) (by unfold IFix sw; omega), hn9] at hlt
          omega⟩)
      hI₁ (by omega) (by omega)).mono (by omega)
      fun _ h => h)
    ?_
  rintro c₂ hI₂ hA₂ hA₂' ⟨⟨ja⟩, hex⟩
  rw [hI₂.hin (sw 9) (by unfold IFix sw; omega), hn9] at hex
  refine IRS.seq
    ((IRS.block [.constN pJ 0, .copyN pA (sw 8), .copyN pR (sw 11)] hI₂
      ⟨⟨iscr_sw (by unfold pJ sw; omega) (by unfold pJ sw; omega), Nat.zero_le _⟩,
        iscr_sw (by unfold pA sw; omega) (by unfold pA sw; omega),
        iscr_sw (by unfold pR sw; omega) (by unfold pR sw; omega), trivial⟩).mono le_rfl
      fun _ h => h) ?_
  rintro c₃ hI₃ hA₃ hA₃' hc₃
  have v3 : c₃.nreg pJ = 0 ∧ c₃.nreg pA = c₀.nreg (sw 8) ∧ c₃.nreg pR = c₀.nreg (sw 11) ∧
      c₃.nreg ALLOC = c₂.nreg ALLOC ∧ c₃.nmem = c₂.nmem := by
    rw [hc₃]
    simp only [regB, regI, upd, pJ, pA, pR, sw,
      ALLOC]
    refine ⟨by simp, by exact hI₂.hin (sw 8) (by unfold IFix sw; omega),
      by exact hI₂.hin (sw 11) (by unfold IFix sw; omega), by simp, trivial⟩
  obtain ⟨j3, p3⟩ := v3
  -- 3. the queries
  let Iq : Config → Prop := fun c => ∃ j, c.nreg pJ = j ∧ j ≤ n ∧ c.nreg (sw 9) = n ∧
    c.nreg pA = c₀.nreg (sw 8) + 3 * j ∧ c.nreg pR = c₀.nreg (sw 11) + 4 * j ∧
    c₀.nreg (sw 11) + 4 * n ≤ c.nreg ALLOC ∧
    ∃ R : List (ℕ × ℕ × ℕ × ℕ), R.length = j ∧ ResultListAt c.nmem (c₀.nreg (sw 11)) R ∧
      ∀ j', j' < j → SeesInWhole J P.sheared i (L.getD j' (0, 0, 0)) (R.getD j' (0, 0, 0, 0))
  have hIq₃ : Iq c₃ := ⟨0, j3, Nat.zero_le _, by rw [hI₃.hin (sw 9) (by unfold IFix sw; omega), hn9],
    by omega, by omega,
    by omega, [], rfl, fun k hk => by simp at hk, by omega⟩
  have hΦ₃ : ∑ k ∈ Finset.Ico (c₃.nreg pJ) n, (f k + 5) = ∑ j ∈ Finset.range n, (f j + 5) := by
    rw [j3, Finset.range_eq_Ico]
  refine (IRS.whileP Iq
    (fun c => ∑ k ∈ Finset.Ico (c.nreg pJ) n, (f k + 5)) ?_ hI₃ hIq₃
    (by omega)).mono (by omega) ?_
  · -- one query
    rintro c hI ⟨j, hj, hjn, h9, hpA, hpR, hAl, R, hRl, hRat, hRs⟩ hlt hrm
    rw [h9, hj] at hlt
    have hsplit : ∑ k ∈ Finset.Ico (c.nreg pJ) n, (f k + 5) =
        (f j + 5) + ∑ k ∈ Finset.Ico (j + 1) n, (f k + 5) := by
      rw [hj, Finset.sum_eq_sum_Ico_succ_bot hlt]
    refine ⟨f j + 3, (IRS.seq (K₁ := f j) (auto hqry sh Bs F X Ok hsh hBs hXl P W c₀ c J H
      N₁ N₂ E L i j) ?_).mono le_rfl
      fun _ h => h⟩
    rintro c' hI' hA' hA'' ⟨⟨r, q0⟩, hmem, hreg, hAm⟩
    have cJ := (hreg pJ (by unfold pJ sw; omega) (by unfold pJ sw; omega)).trans hj
    have cA :=
      (hreg pA (by unfold pA sw; omega) (by unfold pA sw; omega)).trans hpA
    have cR :=
      (hreg pR (by unfold pR sw; omega) (by unfold pR sw; omega)).trans hpR
    refine (incB_irs hI' (hB.hA.hK.fix hI') (by omega) (by omega)
      (by omega)).mono le_rfl ?_
    rintro c'' ⟨e1, e2, e3, e4, e5⟩
    have hAc : c''.nreg ALLOC = c'.nreg ALLOC :=
      auto e4
    refine ⟨⟨j + 1, by omega, by omega, by
        rw [auto e4 _ _ (by unfold pA sw; omega) (by unfold pR sw; omega),
          hI'.hin (sw 9) (by unfold IFix sw; omega), hn9], by omega, by omega,
      by omega, R ++ [r], by simp [hRl], fun k hk => ?_, fun k hk => ?_⟩, ?_⟩
    · rw [e5]
      simp only [List.length_append, List.length_singleton] at hk
      rcases (show k < R.length ∨ k = R.length by omega) with hk' | hk'
      · rw [getD_snoc_lt hk']
        obtain ⟨b0⟩ := hRat k hk'
        have hb : c₀.nreg (sw 11) + 4 * k + 3 < c.nreg pR := by omega
        have hb' : c₀.nreg (sw 11) + 4 * k + 3 < c.nreg ALLOC := by omega
        refine_script_2
        all_goals grind
      · subst hk'
        rw [getD_snoc_eq]
        have hpos : c₀.nreg (sw 11) + 4 * R.length = c.nreg pR := by omega
        grind
    · rcases (show k < j ∨ k = j by omega) with hk' | hk'
      · rwd [getD_snoc_lt]; exact hRs k hk'
      · subst hk'
        rw [← hRl, getD_snoc_eq]; grind
    grind
  · -- the end
    rintro c' ⟨⟨j, hj, hjn, h9, -, -, hAl, R, hRl, hRat, hRs⟩, hex⟩
    rw [h9, hj] at hex
    have hjn' : j = n := by omega
    subst hjn'
    exact ⟨R, hRl, hAl, hRat, hRs⟩
