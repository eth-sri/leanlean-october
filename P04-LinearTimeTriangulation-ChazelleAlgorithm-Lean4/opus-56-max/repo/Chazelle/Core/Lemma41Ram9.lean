module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.Lemma41Ram8

/-!
# WP-J, part 17: the shapes of the next level, and the carry

* `pairUp ns t`: the shapes of the next level (neighbours merged with target `t`, an odd last node
  carried); its length, entries, consecutiveness and total length (`pairUp_length`,
  `nd_pairUp_merge`, `nd_pairUp_carry`, `consec_pairUp`, `pairUp_sum`);
* `CellSt`: the nodes of the next level as a back-linked list of cells `[descriptor, NF, prev]`;
* `carryS`: after the pair loop, an odd last node gets a cell too (`carryS_exec`).
-/

namespace Chazelle.Core.L41

open Machine Machine.Stmt Programs Finset

@[expose] public section

variable {l ns : List Shp} {t γ₀ E ptr prev j A0 B hp hX tgt : ℕ} {c c0 : Config}

/-- **The shapes of the next level.** -/
def pairUp : List Shp → ℕ → List Shp
  | a :: b :: rest, t => (a.1, a.2.1 + b.2.1, t) :: pairUp rest t
  | l, _ => l

theorem pairUp_length : ∀ (l : List Shp) (t : ℕ), (pairUp l t).length = (l.length + 1) / 2
  | [], _ => by simp [pairUp]
  | [_], _ => by simp [pairUp]
  | a :: b :: rest, t => by
    simp only [pairUp, List.length_cons, pairUp_length rest t]; omega

theorem nd_cons_succ (a : Shp) (l : List Shp) (k : ℕ) : nd (a :: l) (k + 1) = nd l k := by
  simp [nd]

theorem nd_cons_zero (a : Shp) (l : List Shp) : nd (a :: l) 0 = a := by simp [nd]

theorem nd_pairUp_merge : ∀ (l : List Shp) (t q : ℕ), q < l.length / 2 →
    nd (pairUp l t) q = ((nd l (2 * q)).1, (nd l (2 * q)).2.1 + (nd l (2 * q + 1)).2.1, t)
  | [], _, q, h => by grind
  | [_], _, q, h => by grind
  | a :: b :: rest, t, 0, _ => by
    grind [pairUp, nd]
  | a :: b :: rest, t, q + 1, h => by
    have ih := auto nd_pairUp_merge rest t q
    grind [pairUp, nd]

theorem nd_pairUp_carry : ∀ (l : List Shp) (t : ℕ), l.length % 2 = 1 →
    nd (pairUp l t) (l.length / 2) = nd l (l.length - 1)
  | [], _, h => by grind
  | [_], _, _ => by simp [pairUp]
  | a :: b :: rest, t, h => by
    simp only [List.length_cons] at h ⊢
    have ih := auto nd_pairUp_carry rest t
    grind [pairUp, nd]

theorem nd_pairUp_zero (l : List Shp) (t : ℕ) (h : 1 ≤ l.length) :
    (nd (pairUp l t) 0).1 = (nd l 0).1 := by
  grind [nd_pairUp_merge, nd_pairUp_carry]

/-- **The next level is consecutive.** -/
theorem consec_pairUp (t : ℕ) (h : Consec l) : Consec (pairUp l t) := by
  grind [Consec, nd_pairUp_merge, pairUp_length, nd_pairUp_carry]

theorem pairUp_sum : ∀ (l : List Shp) (t : ℕ),
    ((pairUp l t).map fun x => x.2.1).sum = (l.map fun x => x.2.1).sum
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, t => by
    simp only [pairUp, List.map_cons, List.sum_cons, pairUp_sum rest t]; ring

/-- The granularities of the next level are at most the target. -/
theorem pairUp_gran (hγ : ∀ k, k < l.length → (nd l k).2.2 ≤ γ₀)
    (ht : γ₀ ≤ t) : ∀ k, k < (pairUp l t).length → (nd (pairUp l t) k).2.2 ≤ t := by
  grind [nd_pairUp_merge, pairUp_length, nd_pairUp_carry]

theorem pairUp_gran_pos (hγ : ∀ k, k < l.length → 1 ≤ (nd l k).2.2)
    (ht : 1 ≤ t) : ∀ k, k < (pairUp l t).length → 1 ≤ (nd (pairUp l t) k).2.2 := by
  grind [nd_pairUp_merge, pairUp_length, nd_pairUp_carry]

/-- **The nodes of the next level as back-linked cells** `[descriptor, NF, prev]`. -/
def CellSt (P : Polygon) (m : ℕ → ℕ) (A hp : ℕ) (ns : List Shp) (e : ℕ → ℕ) : Prop :=
  ∀ q, q < ns.length → e q + 3 ≤ A ∧ (1 ≤ q → m (e q + 2) = e (q - 1)) ∧
    ∃ C : Chain, C.s = (nd ns q).1 ∧ C.m = (nd ns q).2.1 ∧
      NodeOK P m A hp (m (e q)) (m (e q + 1)) C (nd ns q).2.2

/-- The cell of a carried node. -/
def carryB : Stmt := block [.loadN 160035 160065, .addN 160093 160065 160024,
  .loadN 160090 160093, .copyN 160092 9999, .storeN 160092 160035, .addN 160093 160092 160024,
  .storeN 160093 160090, .addN 160093 160093 160024, .storeN 160093 160063, .copyN 160063 160092,
  .addN 9999 9999 160083, .addN 160064 160064 160024]

/-- **The carry** of an odd last node. -/
def carryS : Stmt := .ifLtN 160062 160014 carryB .skip

section proofs

variable {P : Polygon} {W : ℕ}

theorem carryB_exec (hw : WordsBounded W c)
    (hA : c.nreg ALLOC = E) (h65 : c.nreg 160065 = ptr) (h63 : c.nreg 160063 = prev)
    (h64 : c.nreg 160064 = j) (h24 : c.nreg 160024 = 1) (h83 : c.nreg 160083 = 3)
    (hW : E + 3 ≤ W) (hWp : ptr + 1 ≤ W) (hWj : j + 1 ≤ W) :
    runsEq P W carryB c 12 c', WordsBounded W c' ∧
      c'.nmem E = c.nmem ptr ∧ c'.nmem (E + 1) = c.nmem (ptr + 1) ∧ c'.nmem (E + 2) = prev ∧
      (∀ a, (a < E ∨ E + 3 ≤ a) → c'.nmem a = c.nmem a) ∧
      c'.nreg ALLOC = E + 3 ∧ c'.nreg 160063 = E ∧ c'.nreg 160064 = j + 1 ∧
      keeps c' c [160035, 160090, 160092, 160093, 160063, 160064, ALLOC] ∧
      sameRest c' c := by
  rw_ALLOC
  exec_block
  all_goals try (config_simp; (try simp only [hA, h65, h64, h24, h83]); omega)
  refine ⟨rfl, ‹_›, by grind, by grind, ?_, by grind, ?_, ?_, ?_,
    by grind, rfl, rfl, rfl⟩
  all_goals grind

set_option hygiene false

local macro "rw_auto_4" : tactic => `(tactic| (
    rw [auto cr _ (bandOK_l41 (by omega) (by omega))]))

set_option maxHeartbeats 16000000 in
/-- **The carry.** -/
theorem carryS_exec {X : MemCtx}
    {pcs : ℕ → ℕ} (hj : 1 ≤ ns.length)
    (hst : PairSt P W X c0 A0 B hp hX tgt ns pcs (ns.length / 2) c)
    (h14 : c0.nreg 160014 = ns.length) (h24 : c0.nreg 160024 = 1) (h83 : c0.nreg 160083 = 3)
    (hL : LevelAt P c0.nmem A0 B hp ns) (hB : B + 2 * ns.length ≤ A0)
    (hW : c.nreg ALLOC + 3 ≤ W) :
    ∃ c' k, Exec P W carryS c c' k ∧ k ≤ 14 ∧ WordsBounded W c' ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ c'.nreg ALLOC ≤ c.nreg ALLOC + k ∧
      c'.nreg ALLOC ≤ c.nreg ALLOC + 3 ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧ c'.rmem = c.rmem ∧
      c'.output = c.output ∧ c'.rreg = c.rreg ∧
      (agreesOn r c' c, ¬ PairRG r → r ≠ ALLOC) ∧
      c'.nreg 160064 = (pairUp ns tgt).length ∧
      ∃ e, CellSt P c'.nmem (c'.nreg ALLOC) hp (pairUp ns tgt) e ∧
        c'.nreg 160063 = e ((pairUp ns tgt).length - 1) ∧
        (∀ q, q < (pairUp ns tgt).length → A0 ≤ e q) := by
  obtain ⟨hwc, c62, c65, c64, cA0, -, cm, -, -, cr, -, -, -, ee, hee, hprev⟩ := hst
  set j := ns.length with hjdef
  set np := j / 2 with hnp
  have hlen' : (pairUp ns tgt).length = (j + 1) / 2 := pairUp_length ns tgt
  have c14 : c.nreg 160014 = j := by
    rw_auto_4
    omega
  have merged : ∀ m A, c.nreg ALLOC ≤ A →
      (sameBelow (c.nreg ALLOC) m c.nmem) → ∀ q, q < np →
      ee q + 3 ≤ A ∧ (1 ≤ q → m (ee q + 2) = ee (q - 1)) ∧
      ∃ C : Chain, C.s = (nd (pairUp ns tgt) q).1 ∧ C.m = (nd (pairUp ns tgt) q).2.1 ∧
        NodeOK P m A hp (m (ee q)) (m (ee q + 1)) C (nd (pairUp ns tgt) q).2.2 := by
    intro m A hA he q hq
    obtain ⟨a1, a2, a3, C, b1, b2, b3⟩ := hee q hq
    rw [nd_pairUp_merge ns tgt q hq]
    refine ⟨by omega, by grind, C, b1, b2, ?_⟩
    rwd [he, he]
    exact (b3.agree he).mono hA
  by_cases hodd : 2 * np < j
  · -- the carry
    obtain ⟨C, s1, m1, n1⟩ := auto hL (j - 1)
    obtain ⟨c', k, e, hk, hw', w0, w1, w2, hm', hA', q63, q64, fr', hrr', hrm', ho'⟩ :=
      auto carryB_exec (P := P) hwc rfl c65 rfl c64 (by
        rw_auto_4
        omega) (by
        rw_auto_4
        omega)
    refine ⟨c', k + 1, auto .ifLtN_true, by omega, hw',
      by omega, by omega, by omega, by grind, hrm', ho', hrr',
      by grind,
      by omega, fun q => if q = np then c.nreg ALLOC else ee q,
      fun q hq => ?_, ?_, fun q hq => ?_⟩
    · rw [hlen'] at hq
      rcases Nat.lt_or_ge q np with hq1 | hq1
      · simp only [show q ≠ np by omega, ite_false]
        obtain ⟨a1, a2, C', b1, b2, b3⟩ := auto merged c'.nmem (c'.nreg ALLOC) _
          _ q
        exact ⟨a1, fun h => by rw [a2 h]; simp [show q - 1 ≠ np by omega], C', b1, b2, b3⟩
      · have hq2 : q = np := by omega
        subst hq2
        simp only [ite_true]
        have hcarry := auto nd_pairUp_carry ns tgt
        rw [← hnp] at hcarry
        refine ⟨by omega, fun h => ?_, C, ?_, ?_, ?_⟩
        · simp only [show np - 1 ≠ np by omega, ite_false]
          omega
        · grind
        · grind
        · rwd [hcarry, w0, w1, hA', show B + 4 * np = B + 2 * (j - 1) by omega, cm, cm]
          exact auto (((n1.agree cm).mono cA0).agree (by grind)).mono
    · rw [q63, hlen']; simp [show (j + 1) / 2 - 1 = np by omega]
    · rw [hlen'] at hq
      rcases Nat.lt_or_ge q np with hq1 | hq1
      · grind
      · simp only [show q = np by omega, ite_true]; omega
  · -- nothing to carry
    refine ⟨c, 2, auto .ifLtN_false _ (.skip hwc), by omega, hwc,
      le_rfl, by omega, by omega, by omega, rfl, rfl, rfl, by omega,
      by omega, ee, fun q hq => ?_, ?_, fun q hq => ?_⟩
    · exact auto merged c.nmem (c.nreg ALLOC) le_rfl _ q
    · rwd [hprev, hlen']; congr 1; omega
    · exact (auto hee q).1
