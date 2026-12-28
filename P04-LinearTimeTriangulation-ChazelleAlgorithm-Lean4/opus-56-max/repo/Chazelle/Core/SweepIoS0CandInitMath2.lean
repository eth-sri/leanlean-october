module

public import Chazelle.Auto
public import Chazelle.Core.SweepIoS0CandInitMath

/-!
# The sweep RAM (WP-D), answers: the slot table of the side-0 candidates (mathematics, 2)

`OD`: the outputs of stages 2 and 3 (stops, log, table) in a memory `m` at fixed bases, local
below a bound (`OD.congr`).  The steps of the initialisation:

* `OD.logW`, `OD.stopW`, `OD.tabW`, `OD.down`: the preconditions of the search;
* `stop_step`: a stop record, its origin position (`stopPos`) and the answer of the search give a
  good slot at a log record with its key;
* `valid_test`: the regular endpoint queries by an index test on the normalised end position;
* `tab_step`: the same for a regular table entry with flag `1`;
* `SInv`: the invariant of the slot table (`SInv.congr`, `SInv.store`).
-/

namespace Chazelle.Core.SweepIo

namespace S0C

open Set Programs SweepRam Sweep

@[expose] public section

variable {A A₀ j x G t k s B kk e h eV hV : ℕ}

/-- **The outputs of stages 2 and 3** in the memory `m`: `S` stop records at `AS`, `E` log
records at `AL`, the endpoint table at `AT`. -/
structure OD (P : Polygon) (J : Merge.Junction) (N : NF) (m : ℕ → ℕ) (AS S AL E AT : ℕ)
    (rs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (ls : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) : Prop where
  rl : rs.length = S
  rr : StopRecsAt m AS rs
  rok : StopsOK J (N.F J.right.model P.sheared) (stopsOf J P.sheared N rs)
  rw : ∀ r ∈ rs, P.PosW J r.1 r.2.1 ∧ r.2.2.1 ≤ 2 ∧ r.2.2.2.2 ≤ 1 ∧
      (r.2.2.1 = 1 → r.2.2.2.1 < N.nChords)
  ll : ls.length = E
  lr : LogRecsAt m AL ls
  lok : LogOK J (N.F J.right.model P.sheared) (logOf J P.sheared N ls)
  lw : ∀ r ∈ ls, P.PosW J r.1 r.2.1
  tok : TabOK J P.sheared N (tabOf J P.sheared m AT)
  tw : ∀ j, j < 2 * N.nChords → m (AT + 3 * j) ≤ 1 ∧
      (m (AT + 3 * j) = 1 → P.PosW J (m (AT + 3 * j + 1)) (m (AT + 3 * j + 2)))

/-- `OD` from `SweepEv.Out`. -/
theorem OD.of_out {P : Polygon} {J : Merge.Junction} {N : NF} {c : Config}
    (h : SweepEv.Out P J N c) : ∃ rs ls, OD P J N c.nmem (rd c bSweep 200) (rd c bSweep 201)
      (rd c bSweep 300) (rd c bSweep 301) (rd c bSweep 302) rs ls := by
  obtain ⟨rs, ls, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨rs, ls, h1, h2, h3, h4, h5, h6, h7, by grind, h9, h10⟩

theorem stopRecs_congr {m m' : ℕ → ℕ} {rs : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    (h : StopRecsAt m A rs) (hm : sameBelow (A + 5 * rs.length) m' m) :
    StopRecsAt m' A rs := by
  grind [StopRecsAt]

theorem logRecs_congr {m m' : ℕ → ℕ} {ls : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    (h : LogRecsAt m A ls) (hm : sameBelow (A + 7 * ls.length) m' m) :
    LogRecsAt m' A ls := by
  grind [LogRecsAt]

/-- **`OD` is local.** -/
theorem OD.congr {P : Polygon} {J : Merge.Junction} {N : NF} {m m' : ℕ → ℕ}
    {AS S AL E AT : ℕ} {rs : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {ls : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    (h : OD P J N m AS S AL E AT rs ls) (hm : sameBelow A₀ m' m)
    (hS : AS + 5 * S ≤ A₀) (hE : AL + 7 * E ≤ A₀) (hT : AT + 3 * (2 * N.nChords) ≤ A₀) :
    OD P J N m' AS S AL E AT rs ls := by
  refine ⟨h.rl, stopRecs_congr h.rr fun a ha => hm a (by grind [rl]), h.rok, h.rw,
    h.ll, logRecs_congr h.lr fun a ha => hm a (by grind [ll]), h.lok, h.lw,
    fun j hj => ?_, fun j hj => ?_⟩
  · rw [(show ∀ j, j < 2 * N.nChords → tabOf J P.sheared m' AT j = tabOf J P.sheared m AT j by
        grind [tabOf]) j hj]; exact h.tok j hj
  grind [tw]

set_option hygiene false

local macro "have_hti" : tactic => `(tactic| (
    have hti := (search_exact hG h.lr h.lok _).2 i hi e1 e2 t h1 (by grind [OD.ll])
    subst hti
    rw [h.ll] at hi
    refine ⟨hi, e1, e2, ?_⟩))

local macro "unfold_logPos" : tactic => `(tactic| (
    unfold logPos
    rw [slotW_other (by grind),
      slotW_other (by grind), hm _ (by omega), hm (AL + 7 * t + 1) (by omega)]))

section steps

variable {P : Polygon} {J : Merge.Junction} {N : NF} {m : ℕ → ℕ} {AS S AL E AT : ℕ}
  {rs : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {ls : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}

theorem OD.logW (h : OD P J N m AS S AL E AT rs ls) (hj : j < E) :
    P.PosW J (m (AL + 7 * j)) (m (AL + 7 * j + 1)) := by
  have hj' : j < ls.length := by grind [ll]
  obtain ⟨a1, a2, -⟩ := h.lr j hj'
  grind [lw]

theorem OD.stopR (h : OD P J N m AS S AL E AT rs ls) (hx : x < S) :
    P.PosW J (m (AS + 5 * x)) (m (AS + 5 * x + 1)) ∧ m (AS + 5 * x + 2) ≤ 2 ∧
      m (AS + 5 * x + 4) ≤ 1 ∧ (m (AS + 5 * x + 2) = 1 → m (AS + 5 * x + 3) < N.nChords) := by
  have hx' : x < rs.length := by grind [rl]
  obtain ⟨a1⟩ := h.rr x hx'
  grind [rw]

theorem OD.down (h : OD P J N m AS S AL E AT rs ls) (hG : G = gW J) (x : WPos) :
    ∀ a b, a ≤ b → b < E → lsPr P J m AL G x b → lsPr P J m AL G x a := by
  rw [← h.ll]; exact (search_exact hG h.lr h.lok x).1

/-- **A stop record**: the answer `t` of the search for its key is a log record with that key,
and its origin position is a good slot content for it. -/
theorem stop_step (h : OD P J N m AS S AL E AT rs ls) (hP : J.P.Simple)
    (hN : J.right.model.IsNF P.sheared N) (hG : G = gW J) (hx : x < S)
 (h1 : ∀ j, j < t → lsPr P J m AL G ⟨m (AS + 5 * x), m (AS + 5 * x + 1)⟩ j)
    (h2 : ∀ j, t ≤ j → j < E → ¬ lsPr P J m AL G ⟨m (AS + 5 * x), m (AS + 5 * x + 1)⟩ j) :
    t < E ∧ m (AL + 7 * t) = m (AS + 5 * x) ∧
      J.whole.model.param P.sheared (logPos m AL t) =
        J.whole.model.param P.sheared ⟨m (AS + 5 * x), m (AS + 5 * x + 1)⟩ ∧
      SlotVal P J (stopPos P J N (m (AS + 5 * x + 2)) (m (AS + 5 * x + 3)) (m (AS + 5 * x + 4)))
        (sOf (m (AS + 5 * x + 4))) (logPt P J m AL t) := by
  have hx' : x < rs.length := by grind [OD.rl]
  set r := rs[x] with hr
  have hmem : r ∈ rs := List.getElem_mem _
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.rr x hx'
  rw [auto List.getD_eq_getElem] at a1 a2 a3 a4 a5
  obtain ⟨-, hkind, -, hk⟩ := h.rw r hmem
  obtain ⟨hc, hF, hA, hL⟩ := auto stop_cand J hN h.rok
  obtain ⟨i, hi, e1, e2⟩ := auto attach_idx (x := ⟨r.1, r.2.1⟩) h.lr h.lok
  rw [← a1, ← a2] at e1 e2
  have_hti
  rw [a3, a4, a5]
  obtain ⟨s1, s2, s3⟩ := auto stopPos_facts (b := r.2.2.2.2)
  refine ⟨s1, s2, ?_⟩
  rw [s3, ini_dS_sOf]
  grind [logPt, logPos]

/-- **The regular endpoint queries** by an index test on the normalised end position. -/
theorem valid_test (hP : J.P.Simple) (hN : J.right.model.IsNF P.sheared N)
    (hk : k < N.nChords) (hs : s ≤ 1) :
    ValidO J P.sheared N (2 * k + s) ↔
      (6 ≤ (endPos N k s).edge ∧ (endPos N k s).edge ≤ 2 * J.right.m + 5 ∧
        (nhgt J.right.model P.sheared (endPos N k s) ≠ 0 ∨
          ((endPos N k s).edge ≠ 6 ∧ (endPos N k s).edge ≠ cstR J 1 ∧
            (endPos N k s).edge ≠ 6 + midT J.right))) := by
  obtain ⟨f1, f2, f3, f4⟩ := auto endPos_facts
  have hv := valid_iff J hP P.sheared
    (x := ⟨(endPos N k s).edge, nhgt J.right.model P.sheared (endPos N k s)⟩) f1 f2.1 f2.2.1 f4
  unfold ValidO
  grind [cstR]

/-- **A regular table entry with flag `1`**: the answer `t` of the search for its position is a
log record with that key, and the normalised end position is a good slot content for it. -/
theorem tab_step (h : OD P J N m AS S AL E AT rs ls) (hN : J.right.model.IsNF P.sheared N)
 (hG : G = gW J) (hk : k < N.nChords) (hs : s ≤ 1)
    (hv : ValidO J P.sheared N (2 * k + s)) (hf : m (AT + 3 * (2 * k + s)) = 1)
    (h1 : ∀ j, j < t → lsPr P J m AL G
      ⟨m (AT + 3 * (2 * k + s) + 1), m (AT + 3 * (2 * k + s) + 2)⟩ j)
    (h2 : ∀ j, t ≤ j → j < E → ¬ lsPr P J m AL G
      ⟨m (AT + 3 * (2 * k + s) + 1), m (AT + 3 * (2 * k + s) + 2)⟩ j) :
    t < E ∧ m (AL + 7 * t) = m (AT + 3 * (2 * k + s) + 1) ∧
      J.whole.model.param P.sheared (logPos m AL t) =
        J.whole.model.param P.sheared
          ⟨m (AT + 3 * (2 * k + s) + 1), m (AT + 3 * (2 * k + s) + 2)⟩ ∧
      SlotVal P J ⟨(endPos N k s).edge, nhgt J.right.model P.sheared (endPos N k s)⟩ s
        (logPt P J m AL t) := by
  set j := 2 * k + s with hjdef
  obtain ⟨hon, hsh, htop⟩ := hv
  obtain ⟨hc, hF, hA, hL⟩ := auto tab_cand J h.tok _ hon hsh htop (show tabOf J P.sheared m AT j =
      some (m (AT + 3 * j + 1), J.whole.model.param P.sheared
        ⟨m (AT + 3 * j + 1), m (AT + 3 * j + 2)⟩) by
      unfold tabOf; grind)
  obtain ⟨i, hi, e1, e2⟩ := auto attach_idx (x := ⟨m (AT + 3 * j + 1), m (AT + 3 * j + 2)⟩)
    h.lr h.lok
  have_hti
  obtain ⟨f1, f2, f3, -⟩ := auto endPos_facts
  refine ⟨f1, f2, ?_⟩
  rw [f3]
  have hd : dS s = endDir j := by
    unfold dS endDir
    grind
  grind [logPt, logPos]

end steps

/-! ## The invariant of the slot table -/

/-- **The slot table after `x` stop records and the table entries of the first `kk` chords.** -/
def SInv (P : Polygon) (J : Merge.Junction) (N : NF) (AS AL E AT B : ℕ) (m : ℕ → ℕ)
    (x kk : ℕ) : Prop :=
  (∀ i, i < E → ∀ s, s ≤ 1 → SlotOK P J m B AL i s) ∧
  (∀ y, y < x → ∃ i, i < E ∧ m (AL + 7 * i) = m (AS + 5 * y) ∧
    J.whole.model.param P.sheared (logPos m AL i) =
      J.whole.model.param P.sheared ⟨m (AS + 5 * y), m (AS + 5 * y + 1)⟩ ∧
    m (slotA B i (sOf (m (AS + 5 * y + 4)))) = 1) ∧
  (∀ j, j < kk → ValidO J P.sheared N j → m (AT + 3 * j) = 1 →
    ∃ i, i < E ∧ m (AL + 7 * i) = m (AT + 3 * j + 1) ∧
    J.whole.model.param P.sheared (logPos m AL i) =
      J.whole.model.param P.sheared ⟨m (AT + 3 * j + 1), m (AT + 3 * j + 2)⟩ ∧
    m (slotA B i (j % 2)) = 1)

/-- The invariant at the start: a zeroed slot table. -/
theorem SInv.zero {P : Polygon} {J : Merge.Junction} {N : NF} {AS AL E AT : ℕ} {m : ℕ → ℕ}
    (hz : ∀ a, B ≤ a → a < B + 6 * E → m a = 0) : SInv P J N AS AL E AT B m 0 0 := by
  grind [SInv, SlotOK]

/-- **The invariant is local** below the end of the slot table. -/
theorem SInv.congr {P : Polygon} {J : Merge.Junction} {N : NF} {AS AL E AT : ℕ}
    {m m' : ℕ → ℕ} (h : SInv P J N AS AL E AT B m x kk)
    (hm : sameBelow (B + 6 * E) m' m) (hS : AS + 5 * x ≤ B) (hE : AL + 7 * E ≤ B)
    (hT : AT + 3 * kk ≤ B) : SInv P J N AS AL E AT B m' x kk := by
  obtain ⟨h1, h2⟩ := h
  have hL : ∀ i, i < E → logPos m' AL i = logPos m AL i := by grind [logPos]
  have hL0 : ∀ i, i < E → m' (AL + 7 * i) = m (AL + 7 * i) := by grind
  have hB : ∀ i, i < E → ∀ s, s ≤ 1 → ∀ d, d < 3 → m' (slotA B i s + d) = m (slotA B i s + d) :=
    by grind
  refine ⟨fun i hi s hs => ?_, by grind⟩
  · unfold SlotOK logPt
    rwd [(show ∀ i, i < E → ∀ s, s ≤ 1 → m' (slotA B i s) = m (slotA B i s) by grind) i hi s hs, hB, hB, hL i hi]
    exact h1 i hi s hs
  all_goals grind

/-- **Writing a good slot keeps the invariant** (the records lie below the slot table). -/
theorem SInv.store {P : Polygon} {J : Merge.Junction} {N : NF} {AS AL E AT : ℕ}
    {m : ℕ → ℕ} (hI : SInv P J N AS AL E AT B m x kk)
    (hS : AS + 5 * x ≤ B) (hE : AL + 7 * E ≤ B) (hT : AT + 3 * kk ≤ B) (ht : t < E)
    (hs : s ≤ 1) (hv : SlotVal P J ⟨e, h⟩ s (logPt P J m AL t)) :
    SInv P J N AS AL E AT B (slotW m B t s e h) x kk ∧ slotW m B t s e h (slotA B t s) = 1 := by
  obtain ⟨h1, h2⟩ := hI
  have hlow : ∀ a, a < B → slotW m B t s e h a = m a :=
    fun a ha => auto slotW_other
  have hfl : ∀ i, i < E → ∀ s', s' ≤ 1 → m (slotA B i s') = 1 →
      slotW m B t s e h (slotA B i s') = 1 := by
    intro i hi s' hs' hf
    by_cases hit : i = t ∧ s' = s
    · obtain ⟨rfl, rfl⟩ := hit; exact slotW_flag
    · rw [auto slotW_other]; omega
  have hL : ∀ i, i < E → logPos (slotW m B t s e h) AL i = logPos m AL i := by grind [logPos]
  refine ⟨⟨slotOK_store hE ht hs h1 hv, by grind⟩, slotW_flag⟩
  all_goals grind

/-- One more stop record. -/
theorem SInv.extS {P : Polygon} {J : Merge.Junction} {N : NF} {AS AL E AT : ℕ}
    {m : ℕ → ℕ} (h : SInv P J N AS AL E AT B m x kk)
    (hx : ∃ i, i < E ∧ m (AL + 7 * i) = m (AS + 5 * x) ∧
      J.whole.model.param P.sheared (logPos m AL i) =
        J.whole.model.param P.sheared ⟨m (AS + 5 * x), m (AS + 5 * x + 1)⟩ ∧
      m (slotA B i (sOf (m (AS + 5 * x + 4)))) = 1) :
    SInv P J N AS AL E AT B m (x + 1) kk := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun y hy => ?_, h3⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hy with hy | rfl
  all_goals grind

/-- One more table entry. -/
theorem SInv.extT {P : Polygon} {J : Merge.Junction} {N : NF} {AS AL E AT : ℕ}
    {m : ℕ → ℕ} (h : SInv P J N AS AL E AT B m x kk)
    (hx : ValidO J P.sheared N kk → m (AT + 3 * kk) = 1 →
      ∃ i, i < E ∧ m (AL + 7 * i) = m (AT + 3 * kk + 1) ∧
      J.whole.model.param P.sheared (logPos m AL i) =
        J.whole.model.param P.sheared ⟨m (AT + 3 * kk + 1), m (AT + 3 * kk + 2)⟩ ∧
      m (slotA B i (kk % 2)) = 1) :
    SInv P J N AS AL E AT B m x (kk + 1) := by
  grind [SInv]

theorem logPt_congr {P : Polygon} {J : Merge.Junction} {m m' : ℕ → ℕ} {AL : ℕ}
    (hm : sameBelow B m' m) (ht : AL + 7 * t + 1 < B) :
    logPt P J m' AL t = logPt P J m AL t := by
  grind [logPt, logPos]

/-- **The step of a stop record**: a good slot written at the answer of the search. -/
theorem SInv.stopStep {P : Polygon} {J : Merge.Junction} {N : NF} {AS AL E AT : ℕ}
    {m m₂ : ℕ → ℕ} (hI : SInv P J N AS AL E AT B m x kk)
    (hm : sameBelow B m₂ m) (hS : AS + 5 * (x + 1) ≤ B) (hE : AL + 7 * E ≤ B)
    (hT : AT + 3 * kk ≤ B) (ht : t < E) (e1 : m₂ (AL + 7 * t) = m₂ (AS + 5 * x))
    (e2 : J.whole.model.param P.sheared (logPos m₂ AL t) =
      J.whole.model.param P.sheared ⟨m₂ (AS + 5 * x), m₂ (AS + 5 * x + 1)⟩)
    (hv : SlotVal P J ⟨eV, hV⟩ (sOf (m₂ (AS + 5 * x + 4))) (logPt P J m₂ AL t)) :
    SInv P J N AS AL E AT B (slotW m B t (sOf (m (AS + 5 * x + 4))) eV hV) (x + 1) kk := by
  rw [hm _ (by omega)] at hv
  rw [logPt_congr hm (by omega)] at hv
  obtain ⟨h1, h2⟩ := hI.store (by omega) hE hT ht (ini_sOf_le _) hv
  refine h1.extS ⟨t, ht, ?_, ?_, ?_⟩
  · rw [slotW_other (by grind),
      slotW_other (by grind), ← hm _ (by omega), ← hm (AS + 5 * x) (by omega)]
    omega
  · have hp : logPos (slotW m B t (sOf (m (AS + 5 * x + 4))) eV hV) AL t = logPos m₂ AL t := by
      unfold_logPos
    rw [hp, e2, slotW_other (by grind),
      slotW_other (by grind), hm _ (by omega), hm (AS + 5 * x + 1) (by omega)]
  · have h4 : slotW m B t (sOf (m (AS + 5 * x + 4))) eV hV (AS + 5 * x + 4) = m (AS + 5 * x + 4) :=
      slotW_other (by grind)
    grind

/-- **The step of a regular table entry with flag `1`.** -/
theorem SInv.tabStep {P : Polygon} {J : Merge.Junction} {N : NF} {AS AL E AT : ℕ}
    {m m₂ : ℕ → ℕ} (hI : SInv P J N AS AL E AT B m x kk)
    (hm : sameBelow B m₂ m) (hS : AS + 5 * x ≤ B) (hE : AL + 7 * E ≤ B)
    (hT : AT + 3 * (kk + 1) ≤ B) (ht : t < E) (e1 : m₂ (AL + 7 * t) = m₂ (AT + 3 * kk + 1))
    (e2 : J.whole.model.param P.sheared (logPos m₂ AL t) =
      J.whole.model.param P.sheared ⟨m₂ (AT + 3 * kk + 1), m₂ (AT + 3 * kk + 2)⟩)
    (hv : SlotVal P J ⟨eV, hV⟩ (kk % 2) (logPt P J m₂ AL t)) :
    SInv P J N AS AL E AT B (slotW m B t (kk % 2) eV hV) x (kk + 1) := by
  rw [logPt_congr hm (by omega)] at hv
  obtain ⟨h1, h2⟩ := hI.store hS hE (by omega) ht (by omega) hv
  refine h1.extT fun _ _ => ⟨t, ht, ?_, ?_, h2⟩
  · rw [slotW_other (by grind),
      slotW_other (by grind), ← hm _ (by omega),
      ← hm (AT + 3 * kk + 1) (by omega)]
    omega
  · have hp : logPos (slotW m B t (kk % 2) eV hV) AL t = logPos m₂ AL t := by
      unfold_logPos
    rw [hp, e2, slotW_other (by grind),
      slotW_other (by grind), hm (AT + 3 * kk + 1) (by omega),
      hm (AT + 3 * kk + 2) (by omega)]

/-- **A table entry without a slot**: not regular, or flag `0`. -/
theorem SInv.tabSkip {P : Polygon} {J : Merge.Junction} {N : NF} {AS AL E AT : ℕ}
    {m : ℕ → ℕ} (hI : SInv P J N AS AL E AT B m x kk)
    (h : ¬ (ValidO J P.sheared N kk ∧ m (AT + 3 * kk) = 1)) :
    SInv P J N AS AL E AT B m x (kk + 1) :=
  auto hI.extT
