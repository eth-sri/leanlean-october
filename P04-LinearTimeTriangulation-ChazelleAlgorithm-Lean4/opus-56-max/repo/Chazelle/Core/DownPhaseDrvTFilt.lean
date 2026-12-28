module

public import Chazelle.Core.DownPhaseDrvTC0
public import Chazelle.Core.DownPhaseBaseLoop1

/-!
# Down-phase transition (D2), RAM part 3: the filter pass

`fLoop` runs over the `K₀` chord records of the normal form of the top chain (chord area at
`CB`, five words per record): it reads `(h, lp, rp)`, tests the two ends (`fTest`, the index
test `innerE`), maps them (`fMap`, `mapE`) and appends the mapped triple of a kept record
(`keepT`) at the write cursor (`fKeep`).  After `i` records the list area at `B'` holds the
first `rank i` triples of `transL` (`memT`).  Invariant `FInv`, loop lemma `fLoop_exec`.

Registers (band `19`): `190010 = m`, `190014 = c₀`, `190015 = c₀ + m`, `190016 = idxI 0`,
`190017 = 1`, `190018 = 0`, `190023 = K₀`; loop: `190030` record index, `190031` read cursor,
`190032 … 190034` the triple, `190035` write cursor, `190036` kept count, `190037` flag,
`190038, 190039` the mapped ends.
-/

namespace Chazelle.Core.DrvT

open Machine Machine.Stmt Programs BuildRam
open DownBase (rankF tw)

@[expose] public section

/-! ## The program -/

variable {li : Bool} {n c₀ i B' a p d w j : ℕ} {L₀ : List (ℕ × ℕ × ℕ)} {m₀ m : ℕ → ℕ}

/-- Load the triple of the record at the read cursor and advance it by `5`; clear the flag. -/
def fLoad : Stmt := block [.loadN 190032 190031, .addN 190031 190031 190017,
  .loadN 190033 190031, .addN 190031 190031 190017, .loadN 190034 190031,
  .addN 190031 190031 190017, .addN 190031 190031 190017, .addN 190031 190031 190017,
  .constN 190037 0]

/-- Raise the flag if the end in register `p` is inner. -/
def fTest (p : ℕ) : Stmt :=
  .ifLtN p 190014 .skip
    (.ifLtN p 190015
      (.ifLtN 190014 p (.instr (.constN 190037 1))
        (.ifLtN 190032 190016 (.instr (.constN 190037 1))
          (.ifLtN 190016 190032 (.instr (.constN 190037 1)) .skip)))
      .skip)

/-- Map the end in register `p` into register `d`. -/
def fMap (d p : ℕ) : Stmt :=
  .instr (.copyN d 190010) ;;
    .ifLtN p 190014 .skip (.ifLtN p 190015 (.instr (.subN d p 190014)) .skip)

/-- Append the mapped triple. -/
def fKeep : Stmt := block [.storeN 190035 190032, .addN 190035 190035 190017,
  .storeN 190035 190038, .addN 190035 190035 190017, .storeN 190035 190039,
  .addN 190035 190035 190017, .addN 190036 190036 190017]

/-- One record. -/
def fBody : Stmt :=
  fLoad ;; fTest 190033 ;; fTest 190034 ;; fMap 190038 190033 ;;
    fMap 190039 190034 ;; .ifLtN 190018 190037 fKeep .skip ;;
      .instr (.addN 190030 190030 190017)

/-- **The filter pass.** -/
def fLoop : Stmt := .whileLtN 190030 190023 fBody

/-! ## The memory of the pass -/

/-- The memory after `i` records: the kept triples so far at `B'`, mapped. -/
def memT (m₀ : ℕ → ℕ) (li : Bool) (n c₀ : ℕ) (L₀ : List (ℕ × ℕ × ℕ)) (B' i a : ℕ) : ℕ :=
  if B' ≤ a ∧ a < B' + 3 * rankF (keepT li n c₀) L₀ i then tw (transL li n c₀ L₀) (a - B')
  else m₀ a

/-- The kept triple of record `i` is entry `rank i` of the filtered list. -/
theorem getD_transL
    (hi : i < L₀.length) (hk : keepT li n c₀ (L₀.getD i (0, 0, 0)) = true) :
    (transL li n c₀ L₀).getD (rankF (keepT li n c₀) L₀ i) (0, 0, 0) =
      trT n c₀ (L₀.getD i (0, 0, 0)) := by
  have hlt := DownBase.rankF_lt_length (keepT li n c₀) (0, 0, 0) hi hk
  have hg := DownBase.getD_filter_rank (keepT li n c₀) (0, 0, 0) hi hk
  grind [transL]

/-- The memory step of a kept record. -/
theorem memT_keep
    (hm : ∀ a, m a = memT m₀ li n c₀ L₀ B' i a) (hi : i < L₀.length)
    (hk : keepT li n c₀ (L₀.getD i (0, 0, 0)) = true) (a : ℕ) :
    (if a = B' + 3 * rankF (keepT li n c₀) L₀ i + 2 then (trT n c₀ (L₀.getD i (0, 0, 0))).2.2
      else if a = B' + 3 * rankF (keepT li n c₀) L₀ i + 1 then
        (trT n c₀ (L₀.getD i (0, 0, 0))).2.1
      else if a = B' + 3 * rankF (keepT li n c₀) L₀ i then (trT n c₀ (L₀.getD i (0, 0, 0))).1
      else m a) = memT m₀ li n c₀ L₀ B' (i + 1) a := by
  have hr := DownBase.rankF_succ (keepT li n c₀) (0, 0, 0) hi
  rw [ite_eq_left hk] at hr
  set j := rankF (keepT li n c₀) L₀ i with hj
  have hg := getD_transL hi hk
  rw [← hj] at hg
  have htw : ∀ s, s < 3 → tw (transL li n c₀ L₀) (3 * j + s) =
      if s = 0 then (trT n c₀ (L₀.getD i (0, 0, 0))).1
      else if s = 1 then (trT n c₀ (L₀.getD i (0, 0, 0))).2.1
      else (trT n c₀ (L₀.getD i (0, 0, 0))).2.2 := fun s hs => by
    unfold tw
    rw [show (3 * j + s) % 3 = s by omega, show (3 * j + s) / 3 = j by omega, hg]
  rw [hm a]
  unfold memT
  rw [hr]
  by_cases h3 : a = B' + 3 * j + 2
  · subst h3
    rwd [ite_eq_left rfl, ite_eq_left, show B' + 3 * j + 2 - B' = 3 * j + 2 by omega,
      htw]
    grind
  by_cases h4 : a = B' + 3 * j + 1
  · subst h4
    rwd [ite_eq_right h3, ite_eq_left rfl, ite_eq_left, show B' + 3 * j + 1 - B' = 3 * j + 1 by omega,
      htw]
    grind
  by_cases h5 : a = B' + 3 * j
  · subst h5
    rwd [ite_eq_right h3, ite_eq_right h4, ite_eq_left rfl, ite_eq_left,
      show B' + 3 * j - B' = 3 * j + 0 by omega, htw]
    grind
  grind

/-- The memory of a dropped record does not change. -/
theorem memT_drop
    (hi : i < L₀.length) (hk : keepT li n c₀ (L₀.getD i (0, 0, 0)) = false) (a : ℕ) :
    memT m₀ li n c₀ L₀ B' i a = memT m₀ li n c₀ L₀ B' (i + 1) a := by
  have hr := DownBase.rankF_succ (keepT li n c₀) (0, 0, 0) hi
  grind [memT]

/-! ## The pieces of one record -/

section exec

variable {P : Polygon} {W : ℕ}

section
variable (c : Config) (hw : WordsBounded W c)
include hw

theorem fLoad_exec (h31 : c.nreg 190031 = a)
    (h17 : c.nreg 190017 = 1) (haW : a + 5 ≤ W) :
    runsEq P W fLoad c 9 c', c'.nreg 190032 = c.nmem a ∧
      c'.nreg 190033 = c.nmem (a + 1) ∧ c'.nreg 190034 = c.nmem (a + 2) ∧
      c'.nreg 190031 = a + 5 ∧ c'.nreg 190037 = 0 ∧
      keeps c' c [190031, 190032, 190033, 190034, 190037] ∧ c'.nmem = c.nmem ∧ sameRest c' c := by
  exec_block <;> config_simp <;> grind

/-- **The test of an end.** -/
theorem fTest_exec (hW : 1 ≤ W)
    (_hp : p ≠ 190037) (_hp1 : p ≠ 190014) (_hp2 : p ≠ 190015)
    (h14 : c.nreg 190014 = c₀) (h15 : c.nreg 190015 = c₀ + (n - 1))
    (h16 : c.nreg 190016 = idxI li n 0) :
    runs P W (fTest p) c 10 c',
      c'.nreg 190037 = (if innerE li n c₀ (c.nreg 190032) (c.nreg p) = true then 1
        else c.nreg 190037) ∧
      keeps c' c [190037] ∧ c'.nmem = c.nmem ∧ sameRest c' c := by
  have hset : runsEq P W (.instr (.constN 190037 1)) c 1 c',
    c'.nreg 190037 = 1 ∧ keeps c' c [190037] ∧ c'.nmem = c.nmem ∧
      sameRest c' c :=
    ⟨_, _, Exec.constN hw 190037 1 hW, rfl, by simp, by grind, rfl, rfl, rfl,
      rfl⟩
  obtain ⟨cs, ks, es, hks, vs, gs, ms, rrs, rms, os⟩ := hset
  unfold fTest innerE
  by_cases h1 : c.nreg p < c.nreg 190014
  · refine ⟨c, _, .ifLtN_true h1 (.skip hw), by omega, ?_, by omega, rfl, rfl, rfl, rfl⟩
    grind
  by_cases h2 : c.nreg p < c.nreg 190015
  · by_cases h3 : c.nreg 190014 < c.nreg p
    · refine ⟨cs, _, .ifLtN_false h1 (.ifLtN_true h2 (.ifLtN_true h3 es)), by omega, ?_, gs,
        ms, rrs, rms, os⟩
      grind
    · by_cases h4 : c.nreg 190032 < c.nreg 190016
      · refine ⟨cs, _, .ifLtN_false h1 (.ifLtN_true h2 (.ifLtN_false h3 (.ifLtN_true h4 es))),
          by omega, ?_, gs, ms, rrs, rms, os⟩
        grind
      · by_cases h5 : c.nreg 190016 < c.nreg 190032
        · refine ⟨cs, _, .ifLtN_false h1 (.ifLtN_true h2 (.ifLtN_false h3 (.ifLtN_false h4
            (.ifLtN_true h5 es)))), by omega, ?_, gs, ms, rrs, rms, os⟩
          grind
        · refine ⟨c, _, .ifLtN_false h1 (.ifLtN_true h2 (.ifLtN_false h3 (.ifLtN_false h4
            (.ifLtN_false h5 (.skip hw))))), by omega, ?_, by omega, rfl, rfl, rfl, rfl⟩
          grind
  · refine ⟨c, _, .ifLtN_false h1 (.ifLtN_false h2 (.skip hw)), by omega, ?_, by omega,
      rfl, rfl, rfl, rfl⟩
    grind

/-- **The map of an end.** -/
theorem fMap_exec
    (hd1 : d ≠ 190014) (hd2 : d ≠ 190015) (hdp : d ≠ p) (_hd3 : d ≠ 190010)
    (h10 : c.nreg 190010 = n - 1) (h14 : c.nreg 190014 = c₀)
    (h15 : c.nreg 190015 = c₀ + (n - 1)) :
    runs P W (fMap d p) c 6 c', c'.nreg d = mapE n c₀ (c.nreg p) ∧
      keeps c' c [d] ∧ c'.nmem = c.nmem ∧ sameRest c' c := by
  have e₁ := Exec.copyN (P := P) hw d 190010
  set c₁ := { c with nreg := upd c.nreg d (c.nreg 190010) } with hc₁
  unfold fMap mapE
  by_cases h1 : c₁.nreg p < c₁.nreg 190014
  · refine ⟨c₁, _, e₁ ;; .ifLtN_true h1 (.skip e₁.wb_right), by omega, ?_, by grind, rfl, rfl, rfl, rfl⟩
    grind
  by_cases h2 : c₁.nreg p < c₁.nreg 190015
  · refine ⟨_, _, e₁ ;; .ifLtN_false h1 (.ifLtN_true h2 (Exec.subN (P := P) e₁.wb_right d p 190014)), by omega, ?_,
      by grind, rfl, rfl, rfl, rfl⟩
    all_goals grind
  · refine ⟨c₁, _, e₁ ;; .ifLtN_false h1 (.ifLtN_false h2 (.skip e₁.wb_right)), by omega, ?_, by grind,
      rfl, rfl, rfl, rfl⟩
    grind

/-- **Append a triple.** -/
theorem fKeep_exec (h35 : c.nreg 190035 = w)
    (h36 : c.nreg 190036 = j) (h17 : c.nreg 190017 = 1) (hwW : w + 3 ≤ W) (hjW : j + 1 ≤ W) :
    runsEq P W fKeep c 7 c', c'.nreg 190035 = w + 3 ∧ c'.nreg 190036 = j + 1 ∧
      keeps c' c [190035, 190036] ∧
      (∀ a, c'.nmem a = if a = w + 2 then c.nreg 190039 else if a = w + 1 then c.nreg 190038
        else if a = w then c.nreg 190032 else c.nmem a) ∧
      sameRest c' c := by
  exec_block
  all_goals grind
