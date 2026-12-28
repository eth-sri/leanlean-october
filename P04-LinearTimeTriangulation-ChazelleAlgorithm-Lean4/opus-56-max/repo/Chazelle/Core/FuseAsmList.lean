module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FuseAsmQuery
public import Chazelle.Core.MergeAsmProg
public import Chazelle.Core.FuseAsmSet

/-!
# WP-F fusion assembly, part 3: writing the chord-end queries

`qlLoop` reads the `K` chord records at `CB` (five words each: `h, lp, rp, up, dn`) and appends
two queries per chord at the allocator: `(lp, h + 1, 1)` and `(rp, h + 1, 0)` (`endQL`), raising
the allocator by `6` per chord.  Registers (band `bFuse`):

| register | content |
|---|---|
| `70100` | number of chords `K` |
| `70101` | cursor in the chord area |
| `70102` | loop index |
| `70103`, `70104`, `70107` | scratch (`70104 = h + 1`) |
| `70105`, `70106`, `70108` | constants `1`, `5`, `0` |
-/

namespace Chazelle.Core.FuseAsm

open Machine Machine.Stmt Programs
open Chazelle.Merge (lend rend)

@[expose] public section

variable {W s a CB LB : ℕ}

/-- The query list of a list of chord records: two queries per record. -/
def endQL (cs : List CRec) : List (ℕ × ℕ × ℕ) :=
  (List.range (2 * cs.length)).map fun j =>
    let r := cs.getD (j / 2) ⟨0, 0, 0, 0, 0⟩
    if j % 2 = 0 then (r.lp, r.h + 1, 1) else (r.rp, r.h + 1, 0)

section
variable (cs : List CRec)

/-- The query list is the one of `SweepSpec` (finding S-1). -/
theorem endQL_eq : endQL cs = sweepEndQ cs := rfl

theorem endQL_length : (endQL cs).length = 2 * cs.length := by
  simp [endQL]

end

/-- One chord: two queries. -/
def qlBody : Stmt := block [.loadN 70103 70101, .addN 70104 70103 70105,
  .addN 70107 70101 70105, .loadN 70103 70107,
  .storeN ALLOC 70103, .addN ALLOC ALLOC 70105, .storeN ALLOC 70104, .addN ALLOC ALLOC 70105,
  .storeN ALLOC 70105, .addN ALLOC ALLOC 70105,
  .addN 70107 70107 70105, .loadN 70103 70107,
  .storeN ALLOC 70103, .addN ALLOC ALLOC 70105, .storeN ALLOC 70104, .addN ALLOC ALLOC 70105,
  .storeN ALLOC 70108, .addN ALLOC ALLOC 70105,
  .addN 70101 70101 70106, .addN 70102 70102 70105]

/-- The query loop. -/
def qlLoop : Stmt := .whileLtN 70102 70100 qlBody

set_option maxHeartbeats 4000000 in
theorem qlBody_exec {P : Polygon} (c : Config) (hw : WordsBounded W c)
    (h01 : c.nreg 70101 = s) (hA : c.nreg ALLOC = a) (h05 : c.nreg 70105 = 1)
    (h06 : c.nreg 70106 = 5) (h08 : c.nreg 70108 = 0) (hs : s + 5 ≤ W) (ha : a + 6 ≤ W)
    (hi : c.nreg 70102 + 1 ≤ W) (hh : c.nmem s + 1 ≤ W) (hsa : s + 2 < a) :
    runsEq P W qlBody c 20 c', c'.nreg 70101 = s + 5 ∧ c'.nreg ALLOC = a + 6 ∧
      c'.nreg 70102 = c.nreg 70102 + 1 ∧
      (∀ x, (x < a ∨ a + 6 ≤ x) → c'.nmem x = c.nmem x) ∧
      c'.nmem a = c.nmem (s + 1) ∧ c'.nmem (a + 1) = c.nmem s + 1 ∧ c'.nmem (a + 2) = 1 ∧
      c'.nmem (a + 3) = c.nmem (s + 2) ∧ c'.nmem (a + 4) = c.nmem s + 1 ∧ c'.nmem (a + 5) = 0 ∧
      keeps c' c [70101, 70102, 70103, 70104, 70107, ALLOC] ∧
      sameRest c' c := by
  unfold qlBody
  have hA' : c.nreg 9999 = a := hA
  exec_block
  all_goals try (simp (disch := omega) only [Machine.upd_same,
    Machine.upd_other, h01, hA', h05, h06, h08, ALLOC]; omega)
  refine ⟨rfl, ?_, ?_, ?_, fun x hx => ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun r a1 a2 a3 a4 a5 a6 => ?_, rfl, rfl, rfl⟩
  all_goals try (simp (disch := omega) only [Machine.upd_same,
    Machine.upd_other, h01, hA', h05, h06, h08, ALLOC])
  grind

/-- The invariant of the query loop. -/
structure QLI (W K CB LB : ℕ) (c₀ c : Config) : Prop where
  wb : WordsBounded W c
  i_le : c.nreg 70102 ≤ K
  cur : c.nreg 70101 = CB + 5 * c.nreg 70102
  alloc : c.nreg ALLOC = LB + 6 * c.nreg 70102
  regs : ∀ r, r ≠ 70101 → r ≠ 70102 → r ≠ 70103 → r ≠ 70104 → r ≠ 70107 → r ≠ ALLOC →
    c.nreg r = c₀.nreg r
  low : ∀ a, a < LB → c.nmem a = c₀.nmem a
  done : ∀ i, i < c.nreg 70102 →
    c.nmem (LB + 6 * i) = c₀.nmem (CB + 5 * i + 1) ∧
    c.nmem (LB + 6 * i + 1) = c₀.nmem (CB + 5 * i) + 1 ∧ c.nmem (LB + 6 * i + 2) = 1 ∧
    c.nmem (LB + 6 * i + 3) = c₀.nmem (CB + 5 * i + 2) ∧
    c.nmem (LB + 6 * i + 4) = c₀.nmem (CB + 5 * i) + 1 ∧ c.nmem (LB + 6 * i + 5) = 0
  rr : c.rreg = c₀.rreg
  rm : c.rmem = c₀.rmem
  out : c.output = c₀.output

/-- **The query loop.** -/
theorem qlLoop_exec {P : Polygon} {W K CB LB : ℕ} {c₀ : Config}
    (h05 : c₀.nreg 70105 = 1) (h06 : c₀.nreg 70106 = 5) (h08 : c₀.nreg 70108 = 0)
    (h00 : c₀.nreg 70100 = K) (hCB : ∀ i, i < K → CB + 5 * i + 4 < LB)
    (hh : ∀ i, i < K → c₀.nmem (CB + 5 * i) + 1 ≤ W) (hW : LB + 6 * K ≤ W) (hWK : K + 1 ≤ W) :
    ∀ (n : ℕ) (c : Config), QLI W K CB LB c₀ c → c.nreg 70102 + n = K →
      ∃ c' k, Exec P W qlLoop c c' k ∧ k ≤ 22 * n + 2 ∧ 6 * n ≤ k ∧ QLI W K CB LB c₀ c' ∧
        c'.nreg 70102 = K
  | 0, c, hI, hn => ⟨c, 2, .whileLtN_false (by grind [QLI.regs]) hI.wb, by omega, by omega, hI,
      by omega⟩
  | n + 1, c, hI, hn => by
    obtain ⟨i, hi⟩ : ∃ i, c.nreg 70102 = i := by grind
    have hiK : i < K := by omega
    have hCBi := hCB i hiK
    have hmem : c.nmem (CB + 5 * i) = c₀.nmem (CB + 5 * i) := auto hI.low
    obtain ⟨c', k, e, hk, v01, vA, v02, mo⟩ :=
      auto qlBody_exec (P := P) c hI.wb (by rw [hI.cur, hi]) (by rw [hI.alloc, hi])
        (by grind [QLI.regs])
        (by grind [QLI.regs])
        (by grind [QLI.regs])
    rw [hi] at v02
    have hI' : QLI W K CB LB c₀ c' := by
      refine ⟨e.wb_right, by omega, by omega, by omega,
        by grind [QLI.regs],
        fun a ha => by grind [QLI.low], fun i' hi' => ?_,
        by grind [QLI.rr], by grind [QLI.rm], by grind [QLI.out]⟩
      rcases Nat.lt_or_ge i' i with hlt | hge
      all_goals grind [QLI.done, QLI.low]
    obtain ⟨c'', k₂, e₂, hk₂, hk₂', hI'', hK⟩ := qlLoop_exec h05 h06 h08 h00 hCB hh hW hWK n c'
      hI' (by omega)
    exact ⟨c'', k + 2 + k₂, .whileLtN_true (by grind [QLI.regs]) e e₂, by omega, by omega, hI'', hK⟩

/-- **The written query list.** -/
theorem chordList_endQL {m m₀ : ℕ → ℕ} {cs : List CRec}
    (hcs : ∀ i, i < cs.length → m₀ (CB + 5 * i) = (cs.getD i ⟨0, 0, 0, 0, 0⟩).h ∧
      m₀ (CB + 5 * i + 1) = (cs.getD i ⟨0, 0, 0, 0, 0⟩).lp ∧
      m₀ (CB + 5 * i + 2) = (cs.getD i ⟨0, 0, 0, 0, 0⟩).rp)
    (hdone : ∀ i, i < cs.length →
      m (LB + 6 * i) = m₀ (CB + 5 * i + 1) ∧ m (LB + 6 * i + 1) = m₀ (CB + 5 * i) + 1 ∧
      m (LB + 6 * i + 2) = 1 ∧ m (LB + 6 * i + 3) = m₀ (CB + 5 * i + 2) ∧
      m (LB + 6 * i + 4) = m₀ (CB + 5 * i) + 1 ∧ m (LB + 6 * i + 5) = 0) :
    ChordListAt m LB (endQL cs) := by
  grind [ChordListAt, endQL]

/-- **The chord-end queries of a normal form** are valid and ask exactly the chord ends. -/
theorem endQL_ok (J : Merge.Junction) (Q : Polygon) (i : ℕ) {N : NF}
    (hN : (J.sideChain i).model.IsNF Q N) :
    (∀ q ∈ endQL N.chords, QueryOK J Q i q) ∧
      geoQ J Q i (endQL N.chords) = endQ (N.F (J.sideChain i).model Q) := by
  set M := (J.sideChain i).model
  obtain ⟨-, -, -, -, -, -, -, -, -, hhQ, -⟩ := id hN
  have memk : ∀ k, k < N.chords.length → N.chord k ∈ N.chords := fun k hk => by
    grind [NF.chord]
  have key : ∀ k, k < N.chords.length →
      QueryOK J Q i ((N.chord k).lp, (N.chord k).h + 1, 1) ∧
        QueryOK J Q i ((N.chord k).rp, (N.chord k).h + 1, 0) ∧
        M.pos Q (N.chord k).lpos = lend ((N.chord k).toSet M Q) ∧
        M.pos Q (N.chord k).rpos = rend ((N.chord k).toSet M Q) := fun k hk =>
    queryOK_ends J Q i (N.chord k) (hN.2.2.1 k hk)
      (hN.1.2.1 ⟨N.chord k, memk k hk, rfl⟩)
      (hhQ k hk)
  have mem : ∀ q, q ∈ endQL N.chords ↔ ∃ k, k < N.chords.length ∧
      (q = ((N.chord k).lp, (N.chord k).h + 1, 1) ∨ q = ((N.chord k).rp, (N.chord k).h + 1, 0)) := by
    intro q
    simp only [endQL, List.mem_map, List.mem_range, NF.chord]
    constructor
    · grind
    · rintro ⟨k, hk, rfl | rfl⟩
      · exact ⟨2 * k, by omega, by simp⟩
      · exact ⟨2 * k + 1, by omega, by
          grind⟩
  refine ⟨fun q hq => ?_, ?_⟩
  · obtain ⟨k, hk, rfl | rfl⟩ := (mem q).1 hq
    all_goals grind
  · ext x
    simp only [geoQ, endQ, NF.F, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · grind [CRec.rpos, dirOf, CRec.lpos]
    · rintro (⟨c, ⟨r, hr, rfl⟩, rfl⟩ | ⟨c, ⟨r, hr, rfl⟩, rfl⟩)
      · obtain_k_3
        refine ⟨_, (mem _).2 ⟨k, hk, Or.inl rfl⟩, ?_⟩
        show (lend (N.chords[k].toSet M Q), 1) = (M.pos Q (N.chord k).lpos, dirOf 1)
        rw [(key k hk).2.2.1, show N.chord k = N.chords[k] by grind [NF.chord]]; simp [dirOf]
      · obtain_k_3
        refine ⟨_, (mem _).2 ⟨k, hk, Or.inr rfl⟩, ?_⟩
        show (rend (N.chords[k].toSet M Q), -1) = (M.pos Q (N.chord k).rpos, dirOf 0)
        rw [(key k hk).2.2.2, show N.chord k = N.chords[k] by grind [NF.chord]]; simp [dirOf]
