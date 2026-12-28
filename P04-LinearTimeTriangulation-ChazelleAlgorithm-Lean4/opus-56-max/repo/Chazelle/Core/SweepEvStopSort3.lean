module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStopSort2
public import Chazelle.Core.SweepEvInit3

/-!
# The sweep (WP-D), stage 2: sorting the raw stop records, part 3 (the dedupe pass)

After the sort, the sorted indices `L` lie at `srSB`.  The pass `ssDedup` walks `L`: the first
index is written; every later index is written iff its key differs from that of the previous one
(the comparator `ssCmp` on `(x, prev)` answers `KLe (key x) (key prev)`, i.e. equality of the keys
since `L` is sorted).  The invariant is `DInv` (`SweepEvStopL.lean`) plus the written records
(`SsDI`); main lemma `ssDedup_exec`.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo SweepRam Sweep SweepStop

@[expose] public section

/-! ## Lists -/

variable {m m' m₀ : ℕ → ℕ} {A W d2 RB S A₀ B1 r : ℕ} {O : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
  {x : ℕ × ℕ × ℕ × ℕ × ℕ} {J : Merge.Junction} {d d' : Config}

theorem ss_getD_snoc {α : Type} (l : List α) (x d : α) (i : ℕ) :
    (l ++ [x]).getD i d = if i < l.length then l.getD i d else if i = l.length then x else d := by
  grind

theorem KLe.antisymm' {a b : ℝ × ℕ} (h1 : KLe a b) (h2 : KLe b a) : a = b := by
  grind [KLe]

/-! ## The program of the pass -/

/-- Check the record of `srX` against the previous one (`srP`); write it unless the keys agree. -/
def ssChk : Stmt :=
  block [.copyN 30000 srX, .copyN 30001 srP] ;; ssCmp ;; .ifLtN K0 30002 .skip ssWr

/-- One step of the pass. -/
def ssBody : Stmt :=
  block [.addN srA srSB srJ, .loadN srX srA] ;;
    .ifLtN K0 srJ ssChk ssWr ;; block [.copyN srP srX, .addN srJ srJ K1]

/-- **The dedupe pass.** -/
def ssDedup : Stmt := .whileLtN srJ gRC ssBody

/-! ## Records -/

theorem stopRecs_snoc
    (h : StopRecsAt m A O)
    (hk : ∀ a, A ≤ a → a < A + 5 * O.length → m' a = m a)
    (hn : m' (A + 5 * O.length) = x.1 ∧ m' (A + 5 * O.length + 1) = x.2.1 ∧
      m' (A + 5 * O.length + 2) = x.2.2.1 ∧ m' (A + 5 * O.length + 3) = x.2.2.2.1 ∧
      m' (A + 5 * O.length + 4) = x.2.2.2.2) : StopRecsAt m' A (O ++ [x]) := by
  grind [StopRecsAt, ss_getD_snoc]

theorem auxRecs_snoc
    (h : AuxRecsAt m A O)
    (hk : ∀ a, A ≤ a → a < A + 5 * O.length → m' a = m a)
    (hn : m' (A + 5 * O.length) = x.1 ∧ m' (A + 5 * O.length + 1) = x.2.1 ∧
      m' (A + 5 * O.length + 2) = x.2.2.1 ∧ m' (A + 5 * O.length + 3) = x.2.2.2.1 ∧
      m' (A + 5 * O.length + 4) = x.2.2.2.2) : AuxRecsAt m' A (O ++ [x]) := by
  grind [AuxRecsAt, ss_getD_snoc]

/-! ## The invariant of the pass -/

/-- **The state of the pass after `j` indices** of `L` (from the entry configuration `d₀`). -/
structure SsDI (P : Polygon) (W : ℕ) (J : Merge.Junction) (d2 RB S A₀ : ℕ) (m₀ : ℕ → ℕ)
    (L : List ℕ) (SBv B1 : ℕ) (d₀ : Config) (j : ℕ) (d : Config) : Prop where
  wb : WordsBounded W d
  qj : d.nreg srJ = j
  ctx : SsCtx J d2 RB S A₀ m₀ d
  sb : d.nreg srSB = SBv
  b1 : d.nreg sB = B1
  b2 : d.nreg aB = B1 + 5 * S
  mem : ∀ a, a < B1 → d.nmem a = d₀.nmem a
  recs : ∃ O, DInv (ssKey P J m₀ RB) L j O ∧ d.nreg sC = O.length ∧ O.length ≤ j ∧
    (0 < j → ∃ x', L[j - 1]? = some x' ∧ d.nreg srP = x') ∧
    StopRecsAt d.nmem B1 (O.map (rawRec m₀ RB)) ∧ AuxRecsAt d.nmem (B1 + 5 * S) (O.map (rawAux m₀ RB))
  regs : ∀ r, bandOf r ∉ oracleBands → (r < sw 3003 ∨ sw 3016 < r) → r ≠ sC →
    d.nreg r = d₀.nreg r
  rr : ∀ r, bandOf r ∉ oracleBands → d.rreg r = d₀.rreg r
  rm : d.rmem = d₀.rmem
  out : d.output = d₀.output

set_option maxRecDepth 20000 in
/-- **Writing a record keeps the invariant** (the item `x = L[j]` with a new key). -/
theorem ssWr_step {P : Polygon}
 {O : List ℕ} {x : ℕ}
    (hw : WordsBounded W d) (hS : RB + 11 * S ≤ A₀) (hAB : A₀ ≤ B1) (hroom : B1 + 10 * S + 1 ≤ W)
    (hctx : SsCtx J d2 RB S A₀ m₀ d) (hb1 : d.nreg sB = B1) (hb2 : d.nreg aB = B1 + 5 * S)
    (hx : d.nreg srX = x) (hxS : x < S)
    (hC : d.nreg sC = O.length) (hO : O.length < S)
    (hst : StopRecsAt d.nmem B1 (O.map (rawRec m₀ RB)))
    (hax : AuxRecsAt d.nmem (B1 + 5 * S) (O.map (rawAux m₀ RB))) :
    runsEq P W ssWr d 53 d', d'.nreg sC = (O ++ [x]).length ∧
      StopRecsAt d'.nmem B1 ((O ++ [x]).map (rawRec m₀ RB)) ∧
      AuxRecsAt d'.nmem (B1 + 5 * S) ((O ++ [x]).map (rawAux m₀ RB)) ∧
      sameBelow B1 d'.nmem d.nmem ∧
      keeps d' d [sr1, sr2, sr3, sr4, srS, srD, srE, srV, sC] ∧ sameRest d' d := by
  obtain ⟨-, -, hRB, -, -, hK1, -, hm⟩ := hctx
  obtain ⟨d', k, ex, hk, hmem', hsC, hr, hrr, hrm, ho⟩ := auto ssWr_exec (P := P)
  rw [hRB, hx, hb1, hb2, hC] at hmem'
  have src : ∀ u, u < 11 → d.nmem (RB + 11 * x + u) = m₀ (RB + 11 * x + u) := by grind
  have wD : ∀ t, t < 5 → d'.nmem (B1 + 5 * O.length + t) = m₀ (RB + 11 * x + ssOff t) :=
    fun t ht => by
      rw [hmem']; grind [ssWM]
  have wE : ∀ t, t < 5 → d'.nmem (B1 + 5 * S + 5 * O.length + t) = m₀ (RB + 11 * x + 6 + t) :=
    fun t ht => by
      rw [hmem']; grind [ssWM]
  have kD : sameBelow (B1 + 5 * O.length) d'.nmem d.nmem := fun a ha => by
    rw [hmem']; grind [ssWM]
  have kE : ∀ a, a < B1 + 5 * S + 5 * O.length → (a < B1 + 5 * O.length ∨
      B1 + 5 * O.length + 5 ≤ a) → d'.nmem a = d.nmem a := fun a ha ha' => by
    rw [hmem']; grind [ssWM]
  refine ⟨d', k, ex, hk, by grind, ?_, ?_, by grind,
    hr, hrr, hrm, ho⟩
  · rw [List.map_append, List.map_singleton]
    refine stopRecs_snoc hst (by grind) ?_
    simp only [List.length_map, rawRec]
    refine_script_3
    · have := auto wD 0; grind
    · have := auto wD 1; simp only [ssOff] at this; simpa using this
    · have := auto wD 2; simp only [ssOff] at this; simpa using this
    · have := auto wD 3; simp only [ssOff] at this; simpa using this
    · have := auto wD 4; simp only [ssOff] at this; simpa using this
  · rw [List.map_append, List.map_singleton]
    refine auxRecs_snoc hax (by grind) ?_
    simp only [List.length_map, rawAux]
    refine_script_3
    · have := auto wE 0; omega
    · have := auto wE 1; omega
    · have := auto wE 2; omega
    · have := auto wE 3; omega
    · have := auto wE 4; omega

/-! ## One step of the pass -/

theorem ssCtx_keep
    (h : SsCtx J d2 RB S A₀ m₀ d)
    (hr : agreesOn r d' d, 240000 ≤ r → r < 250000 → (r < sw 3003 ∨ sw 3016 < r) → r ≠ sC)
    (hm : sameBelow A₀ d'.nmem d.nmem) : SsCtx J d2 RB S A₀ m₀ d' := by
  grind [SsCtx]

theorem ssBc_sub (h : bandOf r ∉ oracleBands) : bandOf r ∉ ssBc := by grind

/-- The read of the next index. -/
def ssRd : List Instr := [.addN srA srSB srJ, .loadN srX srA]

/-- The advance. -/
def ssAdv : List Instr := [.copyN srP srX, .addN srJ srJ K1]

set_option maxRecDepth 20000 in
theorem ssRd_val (m f : ℕ → ℕ) : regB m ssRd f srX = m (f srSB + f srJ) ∧
    ∀ r, r ≠ srA → r ≠ srX → regB m ssRd f r = f r := by
  refine ⟨?_, fun r h1 h2 => ?_⟩
  · simp only [ssRd, regB, regI, srA, srX, srSB, srJ, sw, Nat.reduceAdd, upd_same]
  · simp only [ssRd, regB, regI]; grind

set_option hygiene false

local macro "simp_ssAdv" : tactic => `(tactic| (
    simp only [ssAdv, regB, regI, srP, srX, srJ, K1, sw, Nat.reduceAdd, upd_same, ne_eq, upd_other,
      Nat.reduceEqDiff, not_false_eq_true]))

set_option maxRecDepth 20000 in
theorem ssAdv_val (m f : ℕ → ℕ) : regB m ssAdv f srP = f srX ∧ regB m ssAdv f srJ = f srJ + f K1 ∧
    ∀ r, r ≠ srP → r ≠ srJ → regB m ssAdv f r = f r := by
  refine ⟨?_, ?_, fun r h1 h2 => ?_⟩
  · simp_ssAdv
  · simp_ssAdv
  · simp only [ssAdv, regB, regI]; grind

set_option maxRecDepth 20000 in
theorem ssCp_val (m f : ℕ → ℕ) :
    regB m [.copyN 30000 srX, .copyN 30001 srP] f 30000 = f srX ∧
    regB m [.copyN 30000 srX, .copyN 30001 srP] f 30001 = f srP ∧
    ∀ r, r ≠ 30000 → r ≠ 30001 → regB m [.copyN 30000 srX, .copyN 30001 srP] f r = f r := by
  refine ⟨?_, ?_, fun r h1 h2 => ?_⟩
  · simp only [regB, regI, srP, srX, sw, Nat.reduceAdd, upd_same, ne_eq, upd_other,
      Nat.reduceEqDiff, not_false_eq_true]
  · simp only [regB, regI, srP, srX, sw, Nat.reduceAdd, upd_same]
    grind
  · simp_regB_2
