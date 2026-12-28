module

public import Chazelle.Programs.Steps
public import Chazelle.Final.RamSplit
public import Chazelle.Core.SpecRam
public import Mathlib.Data.List.GetD

/-!
# Computing the diagonal list on the RAM

`diagStmt` computes, from the trapezoid table and the vertex-chord table in memory, a list `E`
of the inserted diagonals, each exactly once as an unordered pair (smaller index first), in time
linear in the sizes of the tables: `E` is a permutation of `diagList Q T C`
(`Chazelle.Final.Interface`).

## Deduplication without hashing

The candidate pairs (`trapPairs` followed by `chordPairs`) are normalised (`sortPair`) and
inserted one by one (`ins`): a pair `(lo, hi)` is appended to `E` unless it is already there.
Membership is tested by scanning the members of `E` with first entry `lo`, which are chained
through a sibling array from a head array indexed by vertex (`idx`).  By the degree bound
(`countP_diagList_le`, at most `10` inserted diagonals per vertex) a scan costs `O(1)`.

## Layout

Inputs (natural registers, never written): `nreg 200 = DB` (the output band: pair `j` at
`DB + 2j, DB + 2j + 1`), `nreg 201 = HB` (the head array, `n` cells), `nreg 202 = SB` (the
sibling array); the hand-off registers `9990 … 9993` (`Chazelle.Core.REG_TRAP` …).
Registers written: natural `203 … 227`; the number of pairs is left in `nreg 206`.
Memory written: `[DB, SB + |T| + |C|)`.
-/

namespace Chazelle.Final

open Machine Machine.Stmt Programs

@[expose] public section

/-! ### The abstract insertion -/

variable {E L : List (ℕ × ℕ)} {v j DB HB SB n lo hi a b M : ℕ} {T : TrapTable} {C : List ChordRec}
  {c₀ c : Config}

/-- Insert the normal form of `d` into `E` unless it is already a member. -/
def ins (E : List (ℕ × ℕ)) (d : ℕ × ℕ) : List (ℕ × ℕ) :=
  if sortPair d ∈ E then E else E ++ [sortPair d]

/-- The positions (offset by `o`, increasing) of the members of `E` with first entry `v`. -/
def idx : List (ℕ × ℕ) → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | e :: E, v, o => if e.1 = v then o :: idx E v (o + 1) else idx E v (o + 1)

/-- Appending a pair appends its position when its first entry is `v`. -/
theorem idx_append_single (E : List (ℕ × ℕ)) (p : ℕ × ℕ) (v o : ℕ) :
    idx (E ++ [p]) v o = idx E v o ++ (if p.1 = v then [o + E.length] else []) := by
  induction E generalizing o with
  | nil => simp [idx]
  | cons e E ih =>
    grind [idx]

/-- The positions listed by `idx E v o` are exactly the offset positions with first entry `v`. -/
theorem mem_idx (E : List (ℕ × ℕ)) (v : ℕ) : ∀ o j, j ∈ idx E v o ↔
    o ≤ j ∧ j < o + E.length ∧ (E.getD (j - o) (0, 0)).1 = v := by
  induction E with
  | nil => grind [idx]
  | cons e E ih =>
    intro o j
    simp only [idx, List.length_cons]
    have key : j ∈ idx E v (o + 1) ↔ o + 1 ≤ j ∧ j < o + (E.length + 1) ∧
        ((e :: E).getD (j - o) (0, 0)).1 = v := by
      rw [ih]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, by omega, ?_⟩
        grind
      · rintro_h1
        refine ⟨h1, by omega, ?_⟩
        grind
    split_ifs with he
    · rw [List.mem_cons, key]
      constructor
      · rintro (rfl | h)
        all_goals grind
      omega
    · rw [key]
      constructor
      · omega
      · rintro_h1
        refine ⟨?_, h2, h3⟩
        by_contra hj
        have : j = o := by omega
        subst this
        grind

/-- The number of positions with first entry `v` is the corresponding count. -/
theorem length_idx (E : List (ℕ × ℕ)) (v : ℕ) : ∀ o,
    (idx E v o).length = E.countP (fun e => decide (e.1 = v)) := by
  induction E with
  | nil => intro o; rfl
  | cons e E ih =>
    grind [idx]

/-- Listed positions are positions of the list. -/
theorem idx_lt (h : j ∈ idx E v 0) : j < E.length := by
  grind [mem_idx]

/-- A pair `(lo, hi)` is a member iff a position with first entry `lo` holds `hi`. -/
theorem mem_iff_idx (E : List (ℕ × ℕ)) (lo hi : ℕ) :
    (lo, hi) ∈ E ↔ ∃ j ∈ idx E lo 0, (E.getD j (0, 0)).2 = hi := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := List.getElem_of_mem h
    refine ⟨j, (mem_idx E lo 0 j).2 (by grind), ?_⟩
    all_goals grind
  grind [mem_idx]

/-! ### Properties of repeated insertion -/

theorem ins_nodup (h : E.Nodup) (d : ℕ × ℕ) : (ins E d).Nodup := by
  grind [ins]

/-- The members after an insertion. -/
theorem mem_ins {d x : ℕ × ℕ} : x ∈ ins E d ↔ x ∈ E ∨ x = sortPair d := by
  grind [ins]

/-- An insertion adds at most one member. -/
theorem length_ins_le (E : List (ℕ × ℕ)) (d : ℕ × ℕ) : (ins E d).length ≤ E.length + 1 := by
  grind [ins]

/-- Repeated insertion keeps a list duplicate-free. -/
theorem foldl_ins_nodup (L : List (ℕ × ℕ)) : ∀ E, E.Nodup →
    (L.foldl ins E).Nodup := by
  induction L with
  | nil => grind
  | cons d L ih => grind [ins_nodup]

/-- The members after repeated insertion: the old ones and the normal forms of the inserted pairs. -/
theorem mem_foldl_ins (L : List (ℕ × ℕ)) : ∀ E x,
    x ∈ L.foldl ins E ↔ x ∈ E ∨ ∃ e ∈ L, sortPair e = x := by
  induction L with
  | nil => grind
  | cons d L ih =>
    grind [mem_ins]

/-- Repeated insertion adds at most one member per inserted pair. -/
theorem length_foldl_ins_le (L : List (ℕ × ℕ)) : ∀ E,
    (L.foldl ins E).length ≤ E.length + L.length := by
  induction L with
  | nil => grind
  | cons d L ih =>
    grind [length_ins_le]

/-- **The result of the insertions is a permutation of `diagList`.** -/
theorem foldl_ins_perm {Q : Polygon} (T : TrapTable) (C : List ChordRec) :
    ((trapPairs Q T ++ chordPairs C).foldl ins []).Perm (diagList Q T C) := by
  rw [List.perm_ext_iff_of_nodup (foldl_ins_nodup _ _ List.nodup_nil) (diagList_nodup Q T C)]
  intro x
  rw [mem_foldl_ins, diagList, List.mem_dedup, List.mem_map]
  simp

/-- **Degree bound for partial insertions**: at most `10` members with first entry `v`. -/
theorem countP_foldl_ins_le {Q : Polygon} (hQ : Q.Simple)
    (hT : IsTrapTable Q T) (hC : IsVtxChordTable Q C)
    (hL : ∀ e ∈ L, e ∈ trapPairs Q T ++ chordPairs C) (v : ℕ) :
    (L.foldl ins []).countP (fun e => decide (e.1 = v)) ≤ 10 := by
  calc (L.foldl ins []).countP (fun e => decide (e.1 = v))
      ≤ (diagList Q T C).countP (fun e => decide (e.1 = v)) :=
        (List.subperm_of_subset (foldl_ins_nodup L [] List.nodup_nil) (by
      intro x hx
      rw [mem_foldl_ins] at hx
      rcases hx with hx | ⟨e, he, rfl⟩
      · grind
      · rw [diagList, List.mem_dedup, List.mem_map]
        grind)).countP_le _
    _ ≤ (diagList Q T C).countP (fun d => decide (d.1 = v ∨ d.2 = v)) :=
        List.countP_mono_left (by grind)
    _ ≤ 10 := countP_diagList_le hQ hT hC v

/-- The trapezoid pairs of a prefix grow by at most one pair per record. -/
theorem trapPairs_take_succ (Q : Polygon) (hj : j < T.length) :
    trapPairs Q (T.take (j + 1)) = trapPairs Q (T.take j) ++
      (if TrapRec.nonAdj Q.n T[j] then [(T[j].top, T[j].bot)] else []) := by
  unfold trapPairs
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.filter_append,
    List.map_append]
  grind

/-- The chord pairs of a prefix grow by one pair per record. -/
theorem chordPairs_take_succ (hj : j < C.length) :
    chordPairs (C.take (j + 1)) = chordPairs (C.take j) ++ [(C[j].src, C[j].dst)] := by
  unfold chordPairs
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.map_append]
  rfl

/-- The trapezoid pairs of a prefix are trapezoid pairs. -/
theorem trapPairs_sub (Q : Polygon) (T : TrapTable) (j : ℕ) :
    ∀ e ∈ trapPairs Q (T.take j), e ∈ trapPairs Q T := by
  grind [trapPairs]

/-- The chord pairs of a prefix are chord pairs. -/
theorem chordPairs_sub (C : List ChordRec) (j : ℕ) :
    ∀ e ∈ chordPairs (C.take j), e ∈ chordPairs C := by
  grind [chordPairs]

/-- A prefix of `j` records has at most `j` trapezoid pairs. -/
theorem length_trapPairs_take_le (Q : Polygon) (T : TrapTable) (j : ℕ) :
    (trapPairs Q (T.take j)).length ≤ j := by
  grind [trapPairs]

/-- A prefix of `j` records has at most `j` chord pairs. -/
theorem length_chordPairs_take_le (C : List ChordRec) (j : ℕ) :
    (chordPairs (C.take j)).length ≤ j := by
  grind [chordPairs]

/-! ### The memory relation -/

/-- `mem` holds `E`: pair `j` at `DB + 2j`, `DB + 2j + 1`, and for each vertex `v < n` the
positions of the members with first entry `v` (most recent first) chained through the sibling
array `SB` from the head `HB + v`. -/
structure DRel (mem : ℕ → ℕ) (DB HB SB n : ℕ) (E : List (ℕ × ℕ)) : Prop where
  band : ∀ j < E.length, mem (DB + 2 * j) = (E.getD j (0, 0)).1 ∧
    mem (DB + 2 * j + 1) = (E.getD j (0, 0)).2
  chain : ∀ v < n, Chain mem SB (mem (HB + v)) (idx E v 0).reverse

/-! ### The insertion on the RAM -/

/-- One step of the scan: `node := e - 1`; if `D[node].2 = hi` then `found := 1`;
`e := sib[node]`. -/
def scanBody : Stmt :=
  block [.subN 217 216 205, .addN 218 200 217, .addN 218 218 217, .addN 218 218 205,
      .loadN 219 218] ;;
    .ifLtN 219 214 .skip (.ifLtN 214 219 .skip (.instr (.constN 215 1))) ;;
      block [.addN 218 202 217, .loadN 216 218]

/-- The scan of the pairs with first entry `lo`. -/
def scanLoop : Stmt := .whileLtN 204 216 scanBody

/-- Append `(lo, hi)`: `D[ND] := (lo, hi)`, `sib[ND] := head[lo]`, `head[lo] := ND + 1`,
`ND := ND + 1`. -/
def emitBlock : Stmt :=
  block [.addN 218 200 206, .addN 218 218 206, .storeN 218 213, .addN 218 218 205,
    .storeN 218 214, .addN 218 201 213, .loadN 219 218, .addN 217 202 206, .storeN 217 219,
    .addN 219 206 205, .storeN 218 219, .copyN 206 219]

/-- **Insert** the pair `(a, b) = (nreg 211, nreg 212)`: normalise, scan, append if new. -/
def insStmt : Stmt :=
  block [.copyN 213 211, .copyN 214 212] ;;
    .ifLtN 212 211 (block [.copyN 213 212, .copyN 214 211]) .skip ;;
      block [.constN 215 0, .addN 218 201 213, .loadN 216 218] ;;
        scanLoop ;; .ifLtN 215 205 emitBlock .skip

section Ins

variable {P : Polygon} {W : ℕ}

/-- The invariant of the scan. -/
def ScanInvD (W _DB SB : ℕ) (E : List (ℕ × ℕ)) (lo hi : ℕ) (c₀ c : Config) : Prop :=
  WordsBounded W c ∧ (agreesOn r c c₀, (r < 215 ∨ 219 < r)) ∧ c.rreg = c₀.rreg ∧
    c.nmem = c₀.nmem ∧ c.rmem = c₀.rmem ∧ c.output = c₀.output ∧
    ∃ done rest, (idx E lo 0).reverse = done ++ rest ∧ Chain c.nmem SB (c.nreg 216) rest ∧
      (c.nreg 215 = 0 ∨ c.nreg 215 = 1) ∧
      (c.nreg 215 = 1 ↔ ∃ j ∈ done, (E.getD j (0, 0)).2 = hi)

/-- One iteration of the membership scan preserves `ScanInvD` and shortens the remaining chain. -/
theorem scanBody_inv
    (hD : DRel c₀.nmem DB HB SB n E) (h200 : c₀.nreg 200 = DB) (h202 : c₀.nreg 202 = SB)
    (h204 : c₀.nreg 204 = 0) (h205 : c₀.nreg 205 = 1) (h214 : c₀.nreg 214 = hi)
    (hW1 : DB + 2 * E.length ≤ W) (hW2 : SB + E.length ≤ W)
    (hI : ScanInvD W DB SB E lo hi c₀ c) (ht : c.nreg 204 < c.nreg 216) :
    ∃ c' k, Exec P W scanBody c c' k ∧ ScanInvD W DB SB E lo hi c₀ c' ∧ k ≤ 12 ∧
      chainLen c₀.nmem SB (c'.nreg 216) < chainLen c₀.nmem SB (c.nreg 216) := by
  obtain ⟨hw, hfn, hfr, hnm, hrm, hout, done, rest, hsplit, hchain, h01⟩ := hI
  have e200 : c.nreg 200 = DB := by grind
  have e202 : c.nreg 202 = SB := by grind
  have e205 : c.nreg 205 = 1 := by grind
  have e214 : c.nreg 214 = hi := by grind
  rw [show c.nreg 204 = 0 by grind] at ht
  obtain_z_3
  have hz : z < E.length := idx_lt (by rw [← List.mem_reverse, hsplit]; simp)
  have hb := hD.band z hz
  rw [← hnm] at hb
  have hnode : c.nreg 216 - c.nreg 205 = z := by omega
  refine spec_seq ?_
  exec_block
  · grind
  · grind
  · grind
  have ex : c.nmem (c.nreg 200 + (c.nreg 216 - c.nreg 205) + (c.nreg 216 - c.nreg 205) +
      c.nreg 205) = (E.getD z (0, 0)).2 := by
    grind
  -- the comparison
  refine spec_seq (spec_use ((show ∀ c₁ : Config, WordsBounded W c₁ →
      runs P W (.ifLtN 219 214 .skip (.ifLtN 214 219 .skip (.instr (.constN 215 1)))) c₁ 5 c₂,
        c₂.nreg 215 = (if c₁.nreg 219 = c₁.nreg 214 then 1 else c₁.nreg 215) ∧
        keeps c₂ c₁ [215] ∧ c₂.rreg = c₁.rreg ∧ c₂.nmem = c₁.nmem ∧
        c₂.rmem = c₁.rmem ∧ c₂.output = c₁.output by
      intro c₁ hw₁
      by_cases h1 : c₁.nreg 219 < c₁.nreg 214
      · refine spec_ifLtN_true h1 (spec_skip hw₁ ?_)
        grind
      · refine spec_ifLtN_false h1 ?_
        by_cases h2 : c₁.nreg 214 < c₁.nreg 219
        · refine spec_ifLtN_true h2 (spec_skip hw₁ ?_)
          grind
        · refine spec_ifLtN_false h2 (spec_instr (Exec.constN hw₁ 215 1 (by
            omega)) fun _ => ?_)
          grind) _ ‹_›) ?_)
  rintro c₂ k₂ hk₂ hw₂ ⟨h215₂, hfn₂, hfr₂, hnm₂, hrm₂, hout₂⟩
  have e202₂ : c₂.nreg 202 = SB := by grind
  have e217₂ : c₂.nreg 217 = z := by grind
  exec_block
  · omega
  refine ⟨⟨‹_›, fun r hr => ?_, ?_, ?_, ?_, ?_, done ++ [z], rest', by grind, ?_, ?_,
    ?_⟩, by omega, ?_⟩
  · config_simp
    rwd [Machine.upd_other, Machine.upd_other,
      hfn₂]
    config_simp
    rwd [Machine.upd_other, Machine.upd_other,
      Machine.upd_other, hfn r hr]
  · grind
  · grind
  · grind
  · grind
  · grind
  · grind
  · grind
  · config_simp
    rw [show c₂.nmem = c.nmem by omega, e202₂, e217₂]
    have e1 : chainLen c₀.nmem SB (c.nmem (SB + z)) = rest'.length :=
      chainLen_eq (by grind)
    have e2 : chainLen c₀.nmem SB (c.nreg 216) = rest'.length + 1 := by
      rw [chainLen_eq (l := z :: rest') (by grind [Chain])]; simp
    omega

/-- **Appending a new pair preserves the memory relation.** -/
theorem dRel_emit {mem : ℕ → ℕ}
    (hD : DRel mem DB HB SB n E) (hlo : lo < n) (hl1 : DB + 2 * (E.length + 1) ≤ HB)
    (hl2 : HB + n ≤ SB) :
    DRel (upd (upd (upd (upd mem (DB + E.length + E.length) lo) (DB + E.length + E.length + 1) hi)
      (SB + E.length) (mem (HB + lo))) (HB + lo) (E.length + 1)) DB HB SB n (E ++ [(lo, hi)]) := by
  set L := E.length with hL
  refine ⟨fun j hj => ?_, fun v hv => ?_⟩
  · simp only [Machine.upd_apply]
    by_cases hjL : j = L
    · grind
    · rw [List.getD_append _ _ _ _ (by grind)]
      grind [DRel.band]
  · have hc := chain_congr (show ∀ z ∈ (idx E v 0).reverse, upd (upd (upd (upd mem (DB + L + L) lo)
        (DB + L + L + 1) hi) (SB + L) (mem (HB + lo))) (HB + lo) (L + 1) (SB + z) =
        mem (SB + z) by
        intro z hz
        have := idx_lt (List.mem_reverse.1 hz)
        grind) (hD.chain v hv)
    grind [idx_append_single, Chain]

/-- **Spec of the append block.** -/
theorem emitBlock_exec (c : Config)
    (hc : WordsBounded W c) (h200 : c.nreg 200 = DB) (h201 : c.nreg 201 = HB)
    (h202 : c.nreg 202 = SB) (h205 : c.nreg 205 = 1) (h206 : c.nreg 206 = E.length)
    (h213 : c.nreg 213 = lo) (h214 : c.nreg 214 = hi) (hlo : lo < n)
    (hD : DRel c.nmem DB HB SB n E) (hl1 : DB + 2 * (E.length + 1) ≤ HB) (hl2 : HB + n ≤ SB)
    (hW : SB + E.length + 1 ≤ W) :
    runs P W emitBlock c 12 c', DRel c'.nmem DB HB SB n (E ++ [(lo, hi)]) ∧
      c'.nreg 206 = E.length + 1 ∧
      keeps c' c [206, 217, 218, 219] ∧ c'.rreg = c.rreg ∧
      (∀ t, (t < DB ∨ SB + E.length + 1 ≤ t) → c'.nmem t = c.nmem t) ∧ c'.rmem = c.rmem ∧
      c'.output = c.output := by
  exec_block
  all_goals first
    | (config_simp; simp only [h200, h201, h202, h205, h206, h213]; omega)
    | skip
  have hm : upd (upd (upd (upd c.nmem (DB + E.length + E.length) lo)
      (DB + E.length + E.length + 1) hi) (SB + E.length)
      (upd (upd c.nmem (DB + E.length + E.length) lo) (DB + E.length + E.length + 1) hi
        (HB + lo))) (HB + lo) (E.length + 1) =
      upd (upd (upd (upd c.nmem (DB + E.length + E.length) lo) (DB + E.length + E.length + 1) hi)
        (SB + E.length) (c.nmem (HB + lo))) (HB + lo) (E.length + 1) := by
    grind
  refine ⟨by omega, ?_, ?_, by grind, rfl, by grind, rfl, rfl⟩
  all_goals grind [dRel_emit]

/-- **Spec of the insertion.**  From a configuration holding `E` (`DRel`, `nreg 206 = |E|`)
and the pair `(a, b) = (nreg 211, nreg 212)` of vertices `< n`, `insStmt` leaves `ins E (a, b)`,
at cost `≤ 14 * (number of members of E with first entry min a b) + 26`. -/
theorem insStmt_exec (c : Config)
    (hc : WordsBounded W c) (h200 : c.nreg 200 = DB) (h201 : c.nreg 201 = HB)
    (h202 : c.nreg 202 = SB) (h204 : c.nreg 204 = 0) (h205 : c.nreg 205 = 1)
    (h206 : c.nreg 206 = E.length) (h211 : c.nreg 211 = a) (h212 : c.nreg 212 = b)
    (ha : a < n) (hb : b < n) (hD : DRel c.nmem DB HB SB n E)
    (hl1 : DB + 2 * (E.length + 1) ≤ HB) (hl2 : HB + n ≤ SB) (hW : SB + E.length + 1 ≤ W) :
    runs P W insStmt c (14 * E.countP (fun e => decide (e.1 = min a b)) + 26) c',
      DRel c'.nmem DB HB SB n (ins E (a, b)) ∧ c'.nreg 206 = (ins E (a, b)).length ∧
      (agreesOn r c' c, r ≠ 206 → (r < 213 ∨ 219 < r)) ∧ c'.rreg = c.rreg ∧
      (∀ t, (t < DB ∨ SB + E.length + 1 ≤ t) → c'.nmem t = c.nmem t) ∧ c'.rmem = c.rmem ∧
      c'.output = c.output := by
  unfold insStmt scanLoop
  refine spec_seq ?_
  exec_block
  -- normalise
  refine spec_seq (spec_use (show ∃ c₂ k₂, Exec P W (.ifLtN 212 211 (block [.copyN 213 212, .copyN 214 211]) .skip)
      { c with nreg := upd (upd c.nreg 213 (c.nreg 211)) 214 (c.nreg 212) } c₂ k₂ ∧ k₂ ≤ 3 ∧
      c₂.nreg 213 = min a b ∧ c₂.nreg 214 = max a b ∧
      keeps c₂ c [213, 214] ∧ c₂.rreg = c.rreg ∧ c₂.nmem = c.nmem ∧
      c₂.rmem = c.rmem ∧ c₂.output = c.output by
      by_cases hab : b < a
      · refine spec_ifLtN_true (by grind) ?_
        exec_block <;> config_simp <;> grind
      · refine spec_ifLtN_false (by grind) (spec_skip
          (by assumption) ?_)
        grind) ?_)
  rintro c₂ k₂ hk₂ hw₂ ⟨h213₂⟩
  set lo := min a b with hlo
  set hi := max a b with hhi
  refine spec_seq ?_
  exec_block
  · omega
  · grind
  refine spec_name fun c₃ hc₃ => ?_
  have hmem₃ : c₃.nmem = c.nmem := by grind
  have hreg₃ : keeps c₃ c [213, 214, 215, 216, 218] := by
    intro r a1 a2 a3 a4 a5
    rw [hc₃]; grind
  have e213 : c₃.nreg 213 = lo := by rw [hc₃]; grind
  have e214 : c₃.nreg 214 = hi := by rw [hc₃]; grind
  have hch₃ : Chain c₃.nmem SB (c₃.nreg 216) (idx E lo 0).reverse := by
    have := hD.chain lo (by omega)
    rw [hmem₃]
    have e : c₃.nreg 216 = c.nmem (HB + lo) := by
      rw [hc₃]; grind
    grind
  obtain ⟨c₄, k₄, ex₄, ⟨hw₄, hfn₄, hfr₄, hnm₄, hrm₄, hout₄, done, rest, hsplit⟩, hexit, hk₄⟩ := Exec.whileLtN_bounded (P := P) (ScanInvD W DB SB E lo hi c₃)
    (fun d => chainLen c₃.nmem SB (d.nreg 216)) 12 (fun _ h => h.1)
    (fun d hd ht => scanBody_inv (hmem₃ ▸ hD) (by grind) (by grind) (by grind) (by grind) e214 (by omega) (by omega) hd ht) (by
      refine ⟨by grind, by omega, rfl, rfl, rfl, rfl, [], (idx E lo 0).reverse, rfl, hch₃, ?_, ?_⟩
      · left; rw [hc₃]; config_simp
      · rw [hc₃]; grind)
  refine spec_seq ⟨c₄, k₄, ex₄, ?_⟩
  have hrest : rest = [] := by
    cases rest with
    | nil => rfl
    | cons z l => grind [Chain]
  have hμ : chainLen c₃.nmem SB (c₃.nreg 216) = E.countP (fun e => decide (e.1 = lo)) := by
    rw [chainLen_eq hch₃, List.length_reverse, length_idx E lo 0]
  have hmemb : c₄.nreg 215 = 1 ↔ (lo, hi) ∈ E := by
    grind [mem_iff_idx]
  have hsp : sortPair (a, b) = (lo, hi) := rfl
  by_cases hin : (lo, hi) ∈ E
  · -- already present: skip
    refine spec_ifLtN_false (by grind) (spec_skip hw₄ ?_)
    grind [ins]
  · refine spec_ifLtN_true (by grind) ?_
    refine spec_use (emitBlock_exec (lo := lo) (hi := hi) c₄ hw₄
      (by grind) (by grind)
      (by grind) (by grind)
      (by grind) (by grind)
      (by grind) (by omega) (by grind) hl1 hl2 hW) ?_
    grind [ins]

end Ins

/-! ### Small kernels -/

/-- `nreg r := 1` if `nreg a ≠ nreg b`, else `0`. -/
def neqFlag (r a b : ℕ) : Stmt :=
  .instr (.constN r 1) ;; .ifLtN a b .skip (.ifLtN b a .skip (.instr (.constN r 0)))

/-- `nreg r := 0` unless `nreg r < nreg m`. -/
def wrapZero (r m : ℕ) : Stmt := .ifLtN r m .skip (.instr (.constN r 0))

section Kernels

variable {P : Polygon} {W : ℕ}

/-- Spec of `neqFlag`: cost `≤ 6`, `nreg r = 0` iff `nreg a = nreg b` (else `1`). -/
theorem neqFlag_exec (r a b : ℕ) (hra : r ≠ a) (hrb : r ≠ b) (c : Config) (hc : WordsBounded W c)
    (hW : 1 ≤ W) :
    runs P W (neqFlag r a b) c 6 c', c'.nreg r = (if c.nreg a = c.nreg b then 0 else 1) ∧
      keeps c' c [r] ∧ c'.rreg = c.rreg ∧ c'.nmem = c.nmem ∧
      c'.rmem = c.rmem ∧ c'.output = c.output := by
  refine spec_seq (spec_instr (Exec.constN hc r 1 hW) fun hw₁ => ?_)
  by_cases_h1
  · refine spec_ifLtN_true (by grind)
      (spec_skip hw₁ ?_)
    grind
  · refine spec_ifLtN_false (by grind) ?_
    by_cases_h2
    · refine spec_ifLtN_true (by grind)
        (spec_skip hw₁ ?_)
      grind
    · refine spec_ifLtN_false (by grind)
        (spec_instr (Exec.constN hw₁ r 0 (Nat.zero_le _)) fun _ => ?_)
      grind

/-- Spec of `wrapZero`: cost `≤ 3`, `nreg r` is reset to `0` unless `nreg r < nreg m`. -/
theorem wrapZero_exec (r m : ℕ) (c : Config) (hc : WordsBounded W c) :
    runs P W (wrapZero r m) c 3 c', c'.nreg r = (if c.nreg r < c.nreg m then c.nreg r else 0) ∧
      keeps c' c [r] ∧ c'.rreg = c.rreg ∧ c'.nmem = c.nmem ∧
      c'.rmem = c.rmem ∧ c'.output = c.output := by
  unfold wrapZero
  by_cases h : c.nreg r < c.nreg m
  · refine spec_ifLtN_true h (spec_skip hc ?_)
    grind
  · refine spec_ifLtN_false h (spec_instr (Exec.constN hc r 0 (Nat.zero_le _)) fun _ => ?_)
    grind

end Kernels

/-! ### The loops over the tables -/

/-- One record of the trapezoid table (`ptr = nreg 208`): read `top`, `bot`; if they are not
adjacent, insert `(top, bot)`; advance. -/
def trapBody : Stmt :=
  block [.addN 218 208 224, .loadN 209 218, .addN 218 208 225, .loadN 210 218,
      .addN 220 209 205, .addN 221 210 205] ;;
    wrapZero 220 203 ;; wrapZero 221 203 ;; neqFlag 222 210 220 ;;
      neqFlag 227 209 221 ;;
        .ifLtN 204 222 (.ifLtN 204 227
            (block [.copyN 211 209, .copyN 212 210] ;; insStmt) .skip) .skip ;;
          block [.addN 208 208 226, .addN 207 207 205]

/-- One record of the vertex-chord table: insert `(src, dst)`; advance. -/
def chordBody : Stmt :=
  block [.loadN 211 208, .addN 218 208 224, .loadN 212 218] ;;
    insStmt ;; block [.addN 208 208 225, .addN 207 207 205]

/-- The state of the insertion: the pairs `L` inserted, and the constant registers. -/
def DState (DB HB SB n : ℕ) (L : List (ℕ × ℕ)) (c : Config) : Prop :=
  DRel c.nmem DB HB SB n (L.foldl ins []) ∧ c.nreg 206 = (L.foldl ins []).length ∧
    c.nreg 200 = DB ∧ c.nreg 201 = HB ∧ c.nreg 202 = SB ∧ c.nreg 203 = n ∧ c.nreg 204 = 0 ∧
    c.nreg 205 = 1 ∧ c.nreg 224 = 2 ∧ c.nreg 225 = 3 ∧ c.nreg 226 = 4

/-- The invariant of the loop over the trapezoid table. -/
def TrapInvD (P Q : Polygon) (T : TrapTable) (W DB HB SB M : ℕ) (c₀ c : Config) : Prop :=
  WordsBounded W c ∧ c.nreg 207 ≤ T.length ∧ c.nreg 208 = c₀.nreg 9990 + 4 * c.nreg 207 ∧
    DState DB HB SB P.n (trapPairs Q (T.take (c.nreg 207))) c ∧
    (agreesOn r c c₀, (r < 206 ∨ 227 < r)) ∧ c.rreg = c₀.rreg ∧
    (∀ t, (t < DB ∨ SB + M ≤ t) → c.nmem t = c₀.nmem t) ∧ c.rmem = c₀.rmem ∧
    c.output = c₀.output

set_option hygiene false

local macro "refine_rfl_4" : tactic => `(tactic| (
    refine ⟨by grind, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega, rfl,
      by omega, rfl, rfl⟩))

local macro "refine_x" : tactic => `(tactic| (
    refine ⟨⟨‹_›, ?_, ?_, ?_, fun x hx => ?_, ?_, fun t ht' => ?_, ?_, ?_⟩, by omega, ?_⟩))

section Loops

variable {P Q : Polygon} {W : ℕ}

section
variable (hQ : Q.Simple) (hQn : Q.n = P.n) (hT : IsTrapTable Q T) (hC : IsVtxChordTable Q C)
include hQ hQn hT hC

set_option maxHeartbeats 1000000 in
/-- One iteration of the loop over the trapezoid table. -/
theorem trapBody_inv
    (hTab : Core.TrapTableAt c₀.nmem (c₀.nreg 9990) T) (h9991 : c₀.nreg 9991 = T.length)
    (hTB : c₀.nreg 9990 + 4 * T.length ≤ DB) (hl1 : DB + 2 * M ≤ HB) (hl2 : HB + P.n ≤ SB)
    (hW : SB + M ≤ W) (hM : T.length + C.length ≤ M) (c : Config)
    (hI : TrapInvD P Q T W DB HB SB M c₀ c) (ht : c.nreg 207 < c.nreg 9991) :
    ∃ c' k, Exec P W trapBody c c' k ∧ TrapInvD P Q T W DB HB SB M c₀ c' ∧ k ≤ 200 ∧
      T.length - c'.nreg 207 < T.length - c.nreg 207 := by
  obtain ⟨hw, hj, hptr, ⟨hD, h206, h200, h201, h202, h203, h204, h205, h224, h225, h226⟩, hfn, hfr,
    hnm, hrm, hout⟩ := hI
  rw [show c.nreg 9991 = T.length by grind] at ht
  set j := c.nreg 207 with hjdef
  set TB := c₀.nreg 9990 with hTBdef
  set r := T[j] with hr
  have hgetD : T.getD j ⟨0, 0, 0, 0⟩ = r := by
    grind
  obtain ⟨Dt, hDt⟩ := hT.exists_of_mem (List.getElem_mem ht)
  have htop : r.top < P.n := by rw [← hQn, hr, ← hDt]; exact Dt.top_lt hQ
  have hbot : r.bot < P.n := by rw [← hQn, hr, ← hDt]; exact Dt.bot_lt hQ
  have hrd := hTab j ht
  set L := trapPairs Q (T.take j) with hL
  set E := L.foldl ins [] with hE
  have hELen : E.length ≤ j := (length_foldl_ins_le L []).trans (by grind [length_trapPairs_take_le])
  refine spec_seq ?_
  exec_block
  · omega
  · grind
  · grind
  · grind
  refine spec_name fun c₁ hc₁ => ?_
  have r1 : keeps c₁ c [209, 210, 218, 220, 221] := by
    intro x a1 a2 a3 a4 a5; rw [hc₁]; grind
  have e209 : c₁.nreg 209 = r.top := by
    rw [hc₁]; grind
  have e210 : c₁.nreg 210 = r.bot := by
    rw [hc₁]; grind
  refine spec_seq (spec_use (wrapZero_exec 220 203 c₁ (by grind)) ?_)
  rintro c₂ k₂ hk₂ hw₂ ⟨g220, gfn₂, gfr₂, gnm₂, grm₂, gout₂⟩
  refine spec_seq (spec_use (wrapZero_exec 221 203 c₂ hw₂) ?_)
  rintro c₃ k₃ hk₃ hw₃ ⟨g221, gfn₃, gfr₃, gnm₃, grm₃, gout₃⟩
  refine spec_seq (spec_use (neqFlag_exec 222 210 220 (by decide) (by decide) c₃ hw₃ (by omega))
    ?_)
  rintro c₄ k₄ hk₄ hw₄ ⟨g222, gfn₄, gfr₄, gnm₄, grm₄, gout₄⟩
  refine spec_seq (spec_use (neqFlag_exec 227 209 221 (by decide) (by decide) c₄ hw₄ (by omega))
    ?_)
  rintro c₅ k₅ hk₅ hw₅ ⟨g227, gfn₅, gfr₅, gnm₅, grm₅, gout₅⟩
  -- register bookkeeping through the kernels
  have R : keeps c₅ c₁ [220, 221, 222, 227] := by
    grind
  have hn₁ : c₁.nreg 203 = P.n := by grind
  have t1 : c₃.nreg 220 = (r.top + 1) % P.n := by
    rwd [gfn₃, g220, show c₁.nreg 220 = r.top + 1 by
        rw [hc₁]; grind, hn₁]
    split_ifs with h
    · rw [Nat.mod_eq_of_lt h]
    · rw [show r.top + 1 = P.n by omega, Nat.mod_self]
  have b1 : c₄.nreg 221 = (r.bot + 1) % P.n := by
    rwd [gfn₄, g221, gfn₂, show c₁.nreg 221 = r.bot + 1 by
        rw [hc₁]; grind, gfn₂, hn₁]
    split_ifs with h
    · rw [Nat.mod_eq_of_lt h]
    · rw [show r.bot + 1 = P.n by omega, Nat.mod_self]
  have f1 : c₅.nreg 222 = (if r.bot = (r.top + 1) % P.n then 0 else 1) := by
    grind
  have f2 : c₅.nreg 227 = (if r.top = (r.bot + 1) % P.n then 0 else 1) := by
    grind
  have e204₅ : c₅.nreg 204 = 0 := by
    grind
  have hlenLt : E.length + 1 ≤ M := by omega
  have hcond : runs P W (.ifLtN 204 222 (.ifLtN 204 227
      (block [.copyN 211 209, .copyN 212 210] ;; insStmt) .skip) .skip) c₅ 170 c₆,
    DState DB HB SB P.n (trapPairs Q (T.take (j + 1))) c₆ ∧
      (agreesOn x c₆ c₅, x ≠ 206 → (x < 211 ∨ 219 < x)) ∧ c₆.rreg = c₅.rreg ∧
      (∀ t, (t < DB ∨ SB + M ≤ t) → c₆.nmem t = c₅.nmem t) ∧ c₆.rmem = c₅.rmem ∧
      c₆.output = c₅.output := by
    have hstate : agreesOn x c₅ c, x = 200 ∨ x = 201 ∨ x = 202 ∨ x = 203 ∨ x = 204 ∨ x = 205 ∨ x = 206 ∨
        x = 224 ∨ x = 225 ∨ x = 226 := by
      grind
    unfold DState
    rw [show (trapPairs Q (T.take (j + 1))).foldl ins [] =
        if TrapRec.nonAdj Q.n r then ins E (r.top, r.bot) else E by
        rw [trapPairs_take_succ Q ht, List.foldl_append, ← hr]
        split_ifs <;> rfl]
    by_cases hnaj : TrapRec.nonAdj Q.n r = true
    · obtain ⟨p1, p2⟩ := (show TrapRec.nonAdj Q.n r = true ↔ (0 < c₅.nreg 222 ∧ 0 < c₅.nreg 227) by
          grind).1 hnaj
      rw [ite_eq_left hnaj]
      refine spec_ifLtN_true (by omega) (spec_ifLtN_true (by omega) ?_)
      refine spec_seq ?_
      exec_block
      refine spec_use (insStmt_exec (DB := DB) (E := E) _ ‹_›
        (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) htop hbot (by grind) (by omega) hl2 (by omega)) ?_
      rintro c₆ k₆ hk₆ hw₆ ⟨hD₆, h206₆, hfn₆, hfr₆, hnm₆, hrm₆, hout₆⟩
      have hcnt : E.countP (fun e => decide (e.1 = min r.top r.bot)) ≤ 10 :=
        countP_foldl_ins_le hQ hT hC
          (fun e he => List.mem_append_left _ (trapPairs_sub Q T j e he)) (min r.top r.bot)
      refine ⟨by omega, ⟨hD₆, h206₆, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun x h1 hx => ?_,
        by omega, fun t ht' => ?_, by omega, by omega⟩
      all_goals first
        | (rw [hfn₆ _ (by decide) (by omega)]; config_simp; rw [hstate _ (by simp)]; assumption)
        | skip
      · rwd [hfn₆]; config_simp
        rwd [Machine.upd_other, Machine.upd_other]
      grind
    · rw [ite_eq_right hnaj]
      have hDs : DState DB HB SB P.n L c₅ := by
        grind [DState]
      by_cases p1 : 0 < c₅.nreg 222
      · have p2 : ¬ 0 < c₅.nreg 227 := by grind
        refine spec_ifLtN_true (by omega)
          (spec_ifLtN_false (by omega) (spec_skip hw₅ ?_))
        exact ⟨by omega, hDs, by omega, rfl, by omega, rfl, rfl⟩
      · refine spec_ifLtN_false (by omega) (spec_skip hw₅ ?_)
        exact ⟨by omega, hDs, by omega, rfl, by omega, rfl, rfl⟩
  refine spec_seq (spec_use hcond ?_)
  rintro c₆ k₆ hk₆ hw₆ ⟨hDs₆, hfn₆, hfr₆⟩
  have e207 : c₆.nreg 207 = j := by
    grind
  exec_block
  · grind [DState]
  · grind [DState]
  refine_x
  · grind
  · grind
  · config_simp
    grind [DState]
  · config_simp
    rwd [Machine.upd_other, Machine.upd_other,
      hfn₆, R,
      r1, hfn x hx]
  · grind
  · grind
  · grind
  · grind
  · config_simp; rw [e207, hDs₆.2.2.2.2.2.2.2.1]; omega

/-- The invariant of the loop over the vertex-chord table. -/
def ChordInvD (P Q : Polygon) (T : TrapTable) (C : List ChordRec) (W DB HB SB M : ℕ)
    (c₀ c : Config) : Prop :=
  WordsBounded W c ∧ c.nreg 207 ≤ C.length ∧ c.nreg 208 = c₀.nreg 9992 + 3 * c.nreg 207 ∧
    DState DB HB SB P.n (trapPairs Q T ++ chordPairs (C.take (c.nreg 207))) c ∧
    (agreesOn r c c₀, (r < 206 ∨ 227 < r)) ∧ c.rreg = c₀.rreg ∧
    (∀ t, (t < DB ∨ SB + M ≤ t) → c.nmem t = c₀.nmem t) ∧ c.rmem = c₀.rmem ∧
    c.output = c₀.output

/-- One iteration of the loop over the vertex-chord table. -/
theorem chordBody_inv
    (hCab : Core.ChordTableAt c₀.nmem (c₀.nreg 9992) C) (h9993 : c₀.nreg 9993 = C.length)
    (hCB : c₀.nreg 9992 + 3 * C.length ≤ DB) (hl1 : DB + 2 * M ≤ HB) (hl2 : HB + P.n ≤ SB)
    (hW : SB + M ≤ W) (hM : T.length + C.length ≤ M) (c : Config)
    (hI : ChordInvD P Q T C W DB HB SB M c₀ c) (ht : c.nreg 207 < c.nreg 9993) :
    ∃ c' k, Exec P W chordBody c c' k ∧ ChordInvD P Q T C W DB HB SB M c₀ c' ∧ k ≤ 172 ∧
      C.length - c'.nreg 207 < C.length - c.nreg 207 := by
  obtain ⟨hw, hj, hptr, ⟨hD, h206, h200, h201, h202, h203, h204, h205, h224⟩, hfn⟩ := hI
  rw [show c.nreg 9993 = C.length by grind] at ht
  set j := c.nreg 207 with hjdef
  set CB := c₀.nreg 9992 with hCBdef
  set r := C[j] with hr
  have hgetD : C.getD j ⟨0, false, 0⟩ = r := by
    grind
  have hval := (hC.1 r).1 (List.getElem_mem ht)
  have hrd := hCab j ht
  set L := trapPairs Q T ++ chordPairs (C.take j) with hL
  set E := L.foldl ins [] with hE
  have hELen : E.length ≤ T.length + j := by grind [length_foldl_ins_le, trapPairs, length_chordPairs_take_le]
  refine spec_seq ?_
  exec_block
  · grind
  refine spec_name fun c₁ hc₁ => ?_
  have r1 : keeps c₁ c [211, 212, 218] := by
    intro x a1 a2 a3; rw [hc₁]; grind
  have hcnt : E.countP (fun e => decide (e.1 = min r.src r.dst)) ≤ 10 :=
    countP_foldl_ins_le hQ hT hC (by grind [chordPairs_sub]) (min r.src r.dst)
  refine spec_seq (spec_use (insStmt_exec (DB := DB)
    (E := E) c₁ (by grind) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by rw [← hQn]; exact hval.1) (by rw [← hQn]; exact hval.2.1) ?_ (by omega) hl2
    (by omega)) ?_)
  · grind
  · grind
  · grind
  · grind
  · grind
  · grind
  · rw [hc₁]; grind
  · rw [hc₁]; grind
  · grind
  rintro c₂ k₂ hk₂ hw₂ ⟨hD₂, h206₂, hfn₂, hfr₂, hnm₂, hrm₂⟩
  have R : agreesOn x c₂ c, x ≠ 206 → (x < 211 ∨ 219 < x) := by
    intro x a1 a2
    rwd [hfn₂, r1]
  have e207 : c₂.nreg 207 = j := by grind
  exec_block
  · grind
  · grind
  refine_x
  · grind
  · grind
  · config_simp
    rwd [e207, R, h205]
    grind [DState, chordPairs_take_succ]
  · grind
  · grind
  · rwd [hnm₂, hc₁]; grind
  all_goals grind

end

end Loops

/-! ### The whole program -/

/-- Clear one head cell: `head[i] := 0; i := i + 1`. -/
def headBody : Stmt := block [.addN 218 201 207, .storeN 218 204, .addN 207 207 205]

/-- Clear the head array. -/
def headLoop : Stmt := .whileLtN 207 203 headBody

/-- `n`, the constants `0, 1, 2, 3, 4`, `ND := 0`, `i := 0`. -/
def diagInit : Stmt :=
  block [.inputSize 203, .constN 204 0, .constN 205 1, .constN 224 2, .constN 225 3,
    .constN 226 4, .constN 206 0, .constN 207 0]

/-- The loop over the trapezoid table. -/
def trapLoop : Stmt := .whileLtN 207 9991 trapBody

/-- The loop over the vertex-chord table. -/
def chordLoop : Stmt := .whileLtN 207 9993 chordBody

/-- **The diagonal-list program.** -/
def diagStmt : Stmt :=
  diagInit ;; headLoop ;; block [.constN 207 0, .copyN 208 9990] ;;
    trapLoop ;; block [.constN 207 0, .copyN 208 9992] ;; chordLoop

section Whole

variable {P Q : Polygon} {W : ℕ}

/-- The invariant of the head-clearing loop. -/
def HeadInv (W HB n : ℕ) (c₀ c : Config) : Prop :=
  WordsBounded W c ∧ c.nreg 207 ≤ n ∧ (∀ v < c.nreg 207, c.nmem (HB + v) = 0) ∧
    keeps c c₀ [207, 218] ∧ c.rreg = c₀.rreg ∧
    (∀ t, (t < HB ∨ HB + n ≤ t) → c.nmem t = c₀.nmem t) ∧ c.rmem = c₀.rmem ∧
    c.output = c₀.output

/-- One iteration of the head-clearing loop. -/
theorem headBody_inv (h201 : c₀.nreg 201 = HB) (h203 : c₀.nreg 203 = n)
    (h204 : c₀.nreg 204 = 0) (h205 : c₀.nreg 205 = 1) (hW : HB + n ≤ W) (c : Config)
    (hI : HeadInv W HB n c₀ c) (ht : c.nreg 207 < c.nreg 203) :
    ∃ c' k, Exec P W headBody c c' k ∧ HeadInv W HB n c₀ c' ∧ k ≤ 3 ∧
      n - c'.nreg 207 < n - c.nreg 207 := by
  obtain ⟨hw⟩ := hI
  have e201 : c.nreg 201 = HB := by grind
  have e204 : c.nreg 204 = 0 := by grind
  have e205 : c.nreg 205 = 1 := by grind
  rw [show c.nreg 203 = n by grind] at ht
  exec_block
  all_goals grind [HeadInv]

set_option maxHeartbeats 1000000 in
/-- **Spec of the diagonal-list program.**  From the two tables of `Q` in memory (below `DB`)
and the layout `DB + 2 M ≤ HB`, `HB + n ≤ SB`, `SB + M ≤ W` with `M ≥ |T| + |C|`, `diagStmt`
leaves in the band at `DB` a list `E` of `nreg 206 = |E|` pairs which is a permutation of
`diagList Q T C`, at cost `≤ 202 |T| + 174 |C| + 5 n + 20`.  It writes only the natural
registers `203 … 227` and the memory `[DB, SB + M)`. -/
theorem diagStmt_exec (hQ : Q.Simple) (hQn : Q.n = P.n)
    (hT : IsTrapTable Q T) (hC : IsVtxChordTable Q C) (c : Config)
    (hc : WordsBounded W c) (h200 : c.nreg 200 = DB) (h201 : c.nreg 201 = HB)
    (h202 : c.nreg 202 = SB) (h9991 : c.nreg 9991 = T.length) (h9993 : c.nreg 9993 = C.length)
    (hTab : Core.TrapTableAt c.nmem (c.nreg 9990) T)
    (hCab : Core.ChordTableAt c.nmem (c.nreg 9992) C)
    (hTB : c.nreg 9990 + 4 * T.length ≤ DB) (hCB : c.nreg 9992 + 3 * C.length ≤ DB)
    (hl1 : DB + 2 * M ≤ HB) (hl2 : HB + P.n ≤ SB) (hW : SB + M ≤ W)
    (hM : T.length + C.length ≤ M) (h4 : 4 ≤ W) :
    runs P W diagStmt c (202 * T.length + 174 * C.length + 5 * P.n + 20) c',
      ∃ E : List (ℕ × ℕ), E.Perm (diagList Q T C) ∧ c'.nreg 206 = E.length ∧
        (∀ j < E.length, c'.nmem (DB + 2 * j) = (E.getD j (0, 0)).1 ∧
          c'.nmem (DB + 2 * j + 1) = (E.getD j (0, 0)).2) ∧
        (agreesOn r c' c, (r < 203 ∨ 227 < r)) ∧ c'.rreg = c.rreg ∧
        (∀ t, (t < DB ∨ SB + M ≤ t) → c'.nmem t = c.nmem t) ∧ c'.rmem = c.rmem ∧
        c'.output = c.output := by
  refine spec_seq ?_
  exec_block
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  refine spec_name fun c₁ hc₁ => ?_
  have r1 : agreesOn x c₁ c, (x < 203 ∨ (207 < x ∧ x < 224) ∨ 226 < x) := by
    intro x hx; rw [hc₁]; simp [show x ≠ 203 by omega, show x ≠ 204 by omega, show x ≠ 205 by omega,
      show x ≠ 206 by omega, show x ≠ 207 by omega, show x ≠ 224 by omega,
      show x ≠ 225 by omega, show x ≠ 226 by omega]
  have c203 : c₁.nreg 203 = P.n := by rw [hc₁]; config_simp
  have c204 : c₁.nreg 204 = 0 := by rw [hc₁]; config_simp
  have c205 : c₁.nreg 205 = 1 := by rw [hc₁]; config_simp
  have c206 : c₁.nreg 206 = 0 := by rw [hc₁]; config_simp
  have c207 : c₁.nreg 207 = 0 := by rw [hc₁]; config_simp
  have c224 : c₁.nreg 224 = 2 := by rw [hc₁]; config_simp
  have c225 : c₁.nreg 225 = 3 := by rw [hc₁]; config_simp
  have c226 : c₁.nreg 226 = 4 := by rw [hc₁]; config_simp
  obtain ⟨c₂, k₂, ex₂, ⟨hw₂, hle₂, hz₂, hfn₂, hfr₂, hnm₂, hrm₂⟩, hexit₂, hk₂⟩ :=
    Exec.whileLtN_bounded (P := P) (HeadInv W HB P.n c₁) (fun d => P.n - d.nreg 207) 3
      (fun _ h => h.1) (headBody_inv (by grind) c203 c204 c205 (by omega)) ⟨by grind, by omega, by omega, by omega, rfl,
        by omega, rfl, rfl⟩
  refine_spec_seq_5
  have e207₂ : c₂.nreg 207 = P.n := by
    grind
  have R2 := hfn₂
  -- the memory relation for the empty list
  have hD₀ : DRel c₂.nmem DB HB SB P.n [] := by
    refine ⟨by grind, fun v hv => ?_⟩
    grind [Chain, idx]
  have hmem₂ : ∀ t, (t < DB ∨ SB + M ≤ t) → c₂.nmem t = c.nmem t := by
    intro t ht
    rwd [hnm₂, hc₁]
  -- the trapezoid loop
  refine spec_seq ?_
  exec_block
  · omega
  refine spec_name fun c₃ hc₃ => ?_
  have R3 : keeps c₃ c₂ [207, 208] := by
    intro x a1 a2; rw [hc₃]; grind
  have g : agreesOn x c₃ c, (x < 203 ∨ 227 < x) := by
    grind
  have g' : agreesOn x c₃ c₁, x = 203 ∨ x = 204 ∨ x = 205 ∨ x = 206 ∨ x = 224 ∨ x = 225 ∨ x = 226 := by
    grind
  have hTI : TrapInvD P Q T W DB HB SB M c₃ c₃ := by
    refine_rfl_4
    · rw [hc₃]; grind
    · rw [hc₃]; grind
    · have e : c₃.nreg 207 = 0 := by rw [hc₃]; config_simp
      grind [trapPairs]
    · have e : c₃.nreg 207 = 0 := by rw [hc₃]; config_simp
      grind [trapPairs]
    · grind
    · grind
    · grind
    all_goals grind
  have hmem₃ : c₃.nmem = c₂.nmem := by grind
  obtain ⟨c₄, k₄, ex₄, ⟨hw₄, hj₄, hptr₄, hDs₄, hfn₄, hfr₄⟩, hexit₄, hk₄⟩ :=
    Exec.whileLtN_bounded (TrapInvD P Q T W DB HB SB M c₃)
      (fun d => T.length - d.nreg 207) 200 (fun _ h => h.1)
      (trapBody_inv hQ hQn hT hC (by grind [Core.TrapTableAt]) (by grind)
        (by grind) hl1 hl2 hW hM) hTI
  refine spec_seq ⟨c₄, k₄, ex₄, ?_⟩
  rw [show c₄.nreg 207 = T.length by
      grind, List.take_length] at hDs₄
  -- the chord loop
  refine spec_seq ?_
  exec_block
  · omega
  refine spec_name fun c₅ hc₅ => ?_
  have R5 : keeps c₅ c₄ [207, 208] := by
    intro x a1 a2; rw [hc₅]; grind
  have hCI : ChordInvD P Q T C W DB HB SB M c₅ c₅ := by
    obtain ⟨d1⟩ := hDs₄
    refine_rfl_4
    · rw [hc₅]; grind
    · rw [hc₅]; grind
    · have e : c₅.nreg 207 = 0 := by rw [hc₅]; config_simp
      grind [chordPairs]
    · have e : c₅.nreg 207 = 0 := by rw [hc₅]; config_simp
      grind [chordPairs]
    · grind
    · grind
    · grind
    all_goals grind
  have hmem₅ : ∀ t, (t < DB ∨ SB + M ≤ t) → c₅.nmem t = c.nmem t := by
    intro t ht
    have e : c₅.nmem = c₄.nmem := by grind
    grind
  obtain ⟨c₆, k₆, ex₆, ⟨hw₆, hj₆, hptr₆, hDs₆, hfn₆⟩, hexit₆, hk₆⟩ :=
    Exec.whileLtN_bounded (ChordInvD P Q T C W DB HB SB M c₅)
      (fun d => C.length - d.nreg 207) 172 (fun _ h => h.1)
      (chordBody_inv hQ hQn hT hC (by
      rw [(show ∀ x, (x < 203 ∨ 227 < x) → c₅.nreg x = c.nreg x by
          intro x hx
          rw [R5 x (by omega) (by omega), hfn₄ x (by omega), g x hx]) 9992 (by omega)]
      intro i hi
      rw [hmem₅ _ (by omega), hmem₅ _ (by omega), hmem₅ _ (by omega)]
      exact hCab i hi) (by grind)
        (by grind) hl1 hl2 hW hM) hCI
  refine ⟨c₆, k₆, ex₆, ?_⟩
  rw [show c₆.nreg 207 = C.length by
      grind, List.take_length] at hDs₆
  obtain ⟨d1, d2, -⟩ := hDs₆
  have c3_207 : c₃.nreg 207 = 0 := by rw [hc₃]; config_simp
  rw [show c₅.nreg 207 = 0 by rw [hc₅]; config_simp] at hk₆
  rw [c3_207] at hk₄
  grind [foldl_ins_perm, DRel.band]
