module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FuseAsmColl
public import Chazelle.Core.FuseAsmHt

/-!
# WP-F fusion assembly, part 12: collecting the answers with the heights of their queries

`clqLoop` scans a query list (three words per query) and its result list (four words per
result) in parallel and appends, for every result with flag `1`, the triple
`(code - 1, lp, rp)` at the allocator (`collectQ`), counting the triples in `70110`.  Registers
(band `bFuse`):

| register | content |
|---|---|
| `70110` | number of triples written so far |
| `70111` | number of results |
| `70112` | loop index |
| `70113` | cursor in the result list |
| `70115` | cursor in the query list |
| `70114`, `70119` | scratch |
| `70105`, `70108`, `70116`, `70117`, `70118` | constants `1`, `0`, `3`, `4`, `2` |
-/

namespace Chazelle.Core.FuseAsm

open Machine Machine.Stmt Programs

@[expose] public section

variable {P : Polygon} {W s t a K QB RB LB : ℕ} {L pre : List (ℕ × ℕ × ℕ)}

/-- Copy the triple of the current result, with the height index of the current query. -/
def clqCopy : Stmt := block [.addN 70119 70115 70105, .loadN 70114 70119,
  .subN 70114 70114 70105, .storeN ALLOC 70114, .addN ALLOC ALLOC 70105,
  .addN 70119 70113 70118, .loadN 70114 70119, .storeN ALLOC 70114, .addN ALLOC ALLOC 70105,
  .addN 70119 70119 70105, .loadN 70114 70119, .storeN ALLOC 70114, .addN ALLOC ALLOC 70105,
  .addN 70110 70110 70105]

/-- One result. -/
def clqBody : Stmt :=
  block [.loadN 70114 70113] ;;
    .ifLtN 70108 70114 (.ifLtN 70114 70118 clqCopy .skip) .skip ;;
      block [.addN 70113 70113 70117, .addN 70115 70115 70116, .addN 70112 70112 70105]

/-- The collection loop. -/
def clqLoop : Stmt := .whileLtN 70112 70111 clqBody

theorem clqCopy_exec (c : Config) (hw : WordsBounded W c)
    (h13 : c.nreg 70113 = s) (h15 : c.nreg 70115 = t) (hA : c.nreg ALLOC = a)
    (h05 : c.nreg 70105 = 1) (h18 : c.nreg 70118 = 2) (h10 : c.nreg 70110 = K)
    (hs : s + 3 ≤ W) (ht : t + 1 ≤ W) (ha : a + 3 ≤ W) (hK : K + 1 ≤ W) (hsa : s + 3 < a)
    (_hta : t + 1 < a) :
    runsEq P W clqCopy c 14 c', c'.nreg ALLOC = a + 3 ∧
      (∀ x, (x < a ∨ a + 3 ≤ x) → c'.nmem x = c.nmem x) ∧
      c'.nmem a = c.nmem (t + 1) - 1 ∧ c'.nmem (a + 1) = c.nmem (s + 2) ∧
      c'.nmem (a + 2) = c.nmem (s + 3) ∧ c'.nreg 70110 = K + 1 ∧
      keeps c' c [70110, 70114, 70119, ALLOC] ∧
      sameRest c' c := by
  unfold clqCopy
  have hA' : c.nreg 9999 = a := hA
  exec_block
  all_goals try (simp (disch := omega) only [Machine.upd_same,
    Machine.upd_other, h13, h15, hA', h05, h18, h10, ALLOC]; omega)
  refine ⟨rfl, ?_, fun x hx => ?_, ?_, ?_, ?_, ?_, fun r a1 a2 a3 a4 => ?_, rfl, rfl, rfl⟩
  all_goals try (simp (disch := omega) only [Machine.upd_same,
    Machine.upd_other, h13, h15, hA', h05, h18, h10, ALLOC])
  · have a4' : r ≠ 9999 := a4
    simp_disch

/-- The invariant of the collection loop (`pre`: the triples written before the loop). -/
structure CLQI (W : ℕ) (L : List (ℕ × ℕ × ℕ)) (R : List (ℕ × ℕ × ℕ × ℕ)) (QB RB LB : ℕ)
    (pre : List (ℕ × ℕ × ℕ)) (c₀ c : Config) : Prop where
  wb : WordsBounded W c
  i_le : c.nreg 70112 ≤ R.length
  cur : c.nreg 70113 = RB + 4 * c.nreg 70112
  qcur : c.nreg 70115 = QB + 3 * c.nreg 70112
  alloc : c.nreg ALLOC = LB + 3 * (pre ++ collectQ (L.take (c.nreg 70112))
    (R.take (c.nreg 70112))).length
  cnt : c.nreg 70110 = (pre ++ collectQ (L.take (c.nreg 70112)) (R.take (c.nreg 70112))).length
  regs : ∀ r, r ≠ 70110 → r ≠ 70112 → r ≠ 70113 → r ≠ 70114 → r ≠ 70115 → r ≠ 70119 →
    r ≠ ALLOC → c.nreg r = c₀.nreg r
  low : ∀ a, a < LB + 3 * pre.length → c.nmem a = c₀.nmem a
  list : ChordListAt c.nmem LB (pre ++ collectQ (L.take (c.nreg 70112)) (R.take (c.nreg 70112)))
  rr : c.rreg = c₀.rreg
  rm : c.rmem = c₀.rmem
  out : c.output = c₀.output

set_option maxHeartbeats 8000000 in
theorem clqBody_step {R : List (ℕ × ℕ × ℕ × ℕ)}
 {c₀ c : Config}
    (hI : CLQI W L R QB RB LB pre c₀ c) (ht : c.nreg 70112 < R.length) (h05 : c₀.nreg 70105 = 1)
    (h08 : c₀.nreg 70108 = 0) (h16 : c₀.nreg 70116 = 3) (h17 : c₀.nreg 70117 = 4)
    (h18 : c₀.nreg 70118 = 2) (hLR : L.length = R.length)
    (hR : ResultListAt c₀.nmem RB R) (hQ : ChordListAt c₀.nmem QB L)
    (hRB : RB + 4 * R.length ≤ LB) (hQB : QB + 3 * L.length ≤ LB)
    (hW : LB + 3 * pre.length + 3 * R.length + 4 ≤ W) (hWK : pre.length + R.length + 1 ≤ W) :
    ∃ c' k, Exec P W clqBody c c' k ∧ CLQI W L R QB RB LB pre c₀ c' ∧ k ≤ 22 ∧ 4 ≤ k ∧
      c'.nreg 70112 = c.nreg 70112 + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, c.nreg 70112 = j := by grind
  rw [hj] at ht
  have hjL : j < L.length := by omega
  have hreg := hI.regs
  have r05 : c.nreg 70105 = 1 := by grind
  have r08 : c.nreg 70108 = 0 := by grind
  have hcur : c.nreg 70113 = RB + 4 * j := by grind [CLQI.cur]
  have hqcur : c.nreg 70115 = QB + 3 * j := by grind [CLQI.qcur]
  obtain ⟨q0, q1, q2, q3⟩ := hR j ht
  obtain ⟨p0, p1, p2⟩ := hQ j hjL
  set r := R.getD j (0, 0, 0, 0) with hr
  set q := L.getD j (0, 0, 0) with hq
  set C0 := pre ++ collectQ (L.take j) (R.take j) with hC0
  have hmem : ∀ k, k < 4 → c.nmem (RB + 4 * j + k) = c₀.nmem (RB + 4 * j + k) :=
    fun k hk => auto hI.low
  have hlenj : (collectQ (L.take j) (R.take j)).length ≤ j :=
    auto (collectQ_length_le _ _).trans
  have hlenC : C0.length ≤ pre.length + j := by grind
  -- the flag
  have e₁ := Exec.loadN (P := P) hI.wb 70114 70113
  set c₁ := { c with nreg := upd c.nreg 70114 (c.nmem (c.nreg 70113)) } with hc₁
  have v14 : c₁.nreg 70114 = r.1 := by
    rw [hc₁]; simp only [upd_same]; rw [hcur]
    have := auto hmem 0; grind
  have q₁ : keeps c₁ c [70114] := by grind
  have hw₁ := e₁.wb_right
  -- the copy (or not)
  obtain ⟨c₂, k₂, e₂, hk₂, a₂, n₂, m₂, l₂, q₂, rr₂, rm₂, o₂⟩ : runs P W (.ifLtN 70108 70114 (.ifLtN 70114 70118 clqCopy .skip) .skip) c₁ 16 c₂,
    c₂.nreg ALLOC = LB + 3 * (pre ++ collectQ (L.take (j + 1)) (R.take (j + 1))).length ∧
      c₂.nreg 70110 = (pre ++ collectQ (L.take (j + 1)) (R.take (j + 1))).length ∧
      sameBelow (LB + 3 * C0.length) c₂.nmem c.nmem ∧
      ChordListAt c₂.nmem LB (pre ++ collectQ (L.take (j + 1)) (R.take (j + 1))) ∧
      keeps c₂ c [70110, 70114, 70119, ALLOC] ∧
      sameRest c₂ c := by
    have hc0 : pre ++ collectQ (L.take (j + 1)) (R.take (j + 1)) = C0 ++
        (if r.1 = 1 then [(q.2.1 - 1, r.2.2.1, r.2.2.2)] else []) := by
      rw [show R.take (j + 1) = R.take j ++ [r] by
          rw [hr, getD_lt ht]; exact List.take_succ_eq_append_getElem ht, show L.take (j + 1) = L.take j ++ [q] by
          rw [hq, getD_lt hjL]; exact List.take_succ_eq_append_getElem hjL, collectQ_append (by grind), hC0, List.append_assoc]
    have hA0 : c.nreg ALLOC = LB + 3 * C0.length := by grind [CLQI.alloc]
    have h10 : c.nreg 70110 = C0.length := by grind [CLQI.cnt]
    by_cases hf : r.1 = 1
    · rw [ite_eq_left hf] at hc0
      set a := LB + 3 * C0.length
      obtain ⟨c₂, k₂, e₂, hk₂, a₂, mo, m0, m1, m2, n10, R₂, rr₂⟩ := auto clqCopy_exec (P := P)
        c₁ hw₁ (s := RB + 4 * j) (t := QB + 3 * j) (a := a) (K := C0.length)
      refine ⟨c₂, _, auto .ifLtN_true _ (auto .ifLtN_true), by omega, ?_, ?_, fun x hx => ?_,
        ?_, fun x a1 a2 a3 a4 => ?_, by grind⟩
      · grind
      · rw [n10, hc0]; simp only [hC0, List.length_append, List.length_singleton]
      · rw [mo x (Or.inl hx)]
      · rw [hc0]
        have hlist := hI.list
        rw [hj] at hlist
        refine chordListAt_append (fun i hi => by
            obtain ⟨b0, b1, b2⟩ := hlist i hi
            refine_script
            · rwa [mo _ (auto Or.inl)]
            · rwa [mo _ (auto Or.inl)]
            · rwa [mo _ (auto Or.inl)]) ?_ ?_ ?_
        · rwd [m0, hI.low, p1]
        · rwa [m1, auto hmem 2]
        · rwa [m2, auto hmem 3]
      · rw [auto R₂ x]
        exact q₁ x a2
    · rw [ite_eq_right hf, List.append_nil] at hc0
      refine ⟨c₁, _, (show Exec P W (.ifLtN 70108 70114 (.ifLtN 70114 70118 clqCopy .skip) .skip) c₁ c₁
          (if c₁.nreg 70108 < c₁.nreg 70114 then 0 + 2 + 1 else 0 + 2) by
          by_cases hlt1 : c₁.nreg 70108 < c₁.nreg 70114
          · rw [ite_eq_left hlt1]
            exact .ifLtN_true hlt1 (.ifLtN_false (by
                rw [v14, auto q₁, show c.nreg 70118 = 2 by grind]
                omega) (.skip hw₁))
          · rw [ite_eq_right hlt1]; exact .ifLtN_false hlt1 (.skip hw₁)), by split_ifs <;> omega, ?_, ?_, fun x _ => rfl, ?_,
        fun x _ a2 _ _ => q₁ x a2, rfl, rfl, rfl⟩
      · rwd [q₁, hA0, hc0]
      · rwd [q₁, h10, hc0]
      · rw [hc0]; have := hI.list; rw [hj] at this; exact this
  have hw₂ := e₂.wb_right
  have r12 : c₂.nreg 70112 = j := by rwd [q₂, hj]
  obtain ⟨c₃, k₃, e₃, hk₃, u13, u15, u12, u₃, um₃, urr₃, urm₃, uo₃⟩ : runsEq P W (block [.addN 70113 70113 70117, .addN 70115 70115 70116, .addN 70112 70112 70105]) c₂ 3 c₃,
    c₃.nreg 70113 = RB + 4 * (j + 1) ∧ c₃.nreg 70115 = QB + 3 * (j + 1) ∧
      c₃.nreg 70112 = j + 1 ∧
      keeps c₃ c₂ [70112, 70113, 70115] ∧ c₃.nmem = c₂.nmem ∧
      sameRest c₃ c₂ := by
    exec_block <;> grind
  refine ⟨c₃, _, (e₁ ;; .skip hw₁) ;; e₂ ;; e₃, ⟨e₃.wb_right, by omega, by rw [u13, u12], by rw [u15, u12],
    by rwa [u12, auto u₃],
    by rwa [u12, auto u₃],
    fun x a1 a2 a3 a4 a5 a6 a7 => ?_, fun a ha => ?_, by rwa [um₃, u12],
    by rw [urr₃, rr₂, hI.rr], by rw [urm₃, rm₂, hI.rm], by rw [uo₃, o₂, hI.out]⟩,
    by omega, by omega, by rw [u12, hj]⟩
  · rw [auto u₃ x, auto q₂ x, auto hreg x]
  · rw [um₃, auto m₂ a, hI.low a ha]

/-- **The collection loop.** -/
theorem clqLoop_exec {P : Polygon} {W : ℕ} {L : List (ℕ × ℕ × ℕ)} {R : List (ℕ × ℕ × ℕ × ℕ)}
    {QB RB LB : ℕ} {pre : List (ℕ × ℕ × ℕ)} {c₀ : Config}
    (h05 : c₀.nreg 70105 = 1) (h08 : c₀.nreg 70108 = 0) (h16 : c₀.nreg 70116 = 3)
    (h17 : c₀.nreg 70117 = 4) (h18 : c₀.nreg 70118 = 2) (h11 : c₀.nreg 70111 = R.length)
    (hLR : L.length = R.length)
    (hR : ResultListAt c₀.nmem RB R) (hQ : ChordListAt c₀.nmem QB L)
    (hRB : RB + 4 * R.length ≤ LB) (hQB : QB + 3 * L.length ≤ LB)
    (hW : LB + 3 * pre.length + 3 * R.length + 4 ≤ W) (hWK : pre.length + R.length + 1 ≤ W) :
    ∀ (n : ℕ) (c : Config), CLQI W L R QB RB LB pre c₀ c → c.nreg 70112 + n = R.length →
      ∃ c' k, Exec P W clqLoop c c' k ∧ k ≤ 24 * n + 2 ∧ 3 * n ≤ k ∧
        CLQI W L R QB RB LB pre c₀ c' ∧
        c'.nreg 70112 = R.length
  | 0, c, hI, hn => by
    have h11' : c.nreg 70111 = R.length := by
      grind [CLQI.regs]
    exact_c_11
  | n + 1, c, hI, hn => by
    obtain ⟨c', k, e, hI', hk⟩ := auto clqBody_step (P := P)
    obtain ⟨c'', k₂, e₂, hk₂, hk₂', hI'', hK⟩ := clqLoop_exec h05 h08 h16 h17 h18 h11 hLR hR hQ hRB hQB
      hW hWK n c' hI' (by omega)
    have h11' : c.nreg 70111 = R.length := by
      grind [CLQI.regs]
    exact ⟨c'', k + 2 + k₂, auto .whileLtN_true, by omega, by omega,
      hI'', hK⟩
