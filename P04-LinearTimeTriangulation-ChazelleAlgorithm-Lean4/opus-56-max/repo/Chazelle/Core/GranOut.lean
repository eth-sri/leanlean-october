module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.GranInit

/-!
# WP-F, part 16: the chord list of the result

After the worklist, the chord triples `(h, lp, rp)` of the live chord records, in the order of
the records, are written to the list area (`outStmt`, `out_exec`): the list `outList N live K`.
Its chords are the current submap and satisfy `ChordTriplesOK` (`outList_ok`), the input of
normal-form construction (`BuildNFSpec`).
-/

namespace Chazelle.Core.Gran

open Machine Machine.Stmt Programs

@[expose] public section

/-! ## The list -/

variable {live m m' : ℕ → ℕ} {i u W A K CB LB0 b0 : ℕ} {P : Polygon} {L : List (ℕ × ℕ × ℕ)}
  {N : NF} {c₀ c : Config}

/-- The triple of a chord record. -/
def trip (N : NF) (u : ℕ) : ℕ × ℕ × ℕ := ((N.chord u).h, (N.chord u).lp, (N.chord u).rp)

/-- The live record indices below `i`. -/
def liveList (live : ℕ → ℕ) (i : ℕ) : List ℕ := (List.range i).filter fun u => live u == 1

/-- The triples of the live records below `i`. -/
def outList (N : NF) (live : ℕ → ℕ) (i : ℕ) : List (ℕ × ℕ × ℕ) := (liveList live i).map (trip N)

theorem liveList_succ (live : ℕ → ℕ) (i : ℕ) :
    liveList live (i + 1) = liveList live i ++ (if live i = 1 then [i] else []) := by
  unfold liveList
  rw [List.range_succ, List.filter_append]
  grind

theorem mem_liveList : u ∈ liveList live i ↔ u < i ∧ live u = 1 := by
  unfold liveList; simp

theorem liveList_nodup (live : ℕ → ℕ) (i : ℕ) : (liveList live i).Nodup :=
  (List.nodup_range).filter _

/-- **The list describes the current submap and is a valid input of the construction.** -/
theorem outList_ok {E : Env} {st : St} (hE : E.Good) :
    {c | ∃ x ∈ outList E.N st.live E.K, c = (recOf x).toSet E.M E.Q} = st.F E ∧
      E.M.ChordTriplesOK E.Q (outList E.N st.live E.K) := by
  have hF : {c | ∃ x ∈ outList E.N st.live E.K, c = (recOf x).toSet E.M E.Q} = st.F E := by
    ext c
    simp only [outList, List.mem_map, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨u, hu, rfl⟩, rfl⟩
      obtain ⟨h1, h2⟩ := mem_liveList.1 hu
      exact ⟨u, ⟨h1, h2⟩, h1, rfl⟩
    · rintro ⟨u, ⟨h1⟩, -, rfl⟩
      exact ⟨trip E.N u, ⟨u, auto mem_liveList.2, rfl⟩, rfl⟩
  refine ⟨hF, ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hF]; exact fam_chordFamily hE.hNF _
  · rw [outList, List.map_map]
    refine (liveList_nodup st.live E.K).map_on fun u hu v hv h => ?_
    exact cs_inj hE.hNF (mem_liveList.1 hu).1 (mem_liveList.1 hv).1 h
  · simp only [outList, List.mem_map] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    exact hE.hNF.2.2.1 u (mem_liveList.1 hu).1
  · simp only [outList, List.mem_map] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨-, -, -, -, -, -, -, -, -, hh, -⟩ := hE.hNF
    exact hh u (mem_liveList.1 hu).1

/-! ## The program -/

/-- Write the triple of record `r71` at `r96` (advanced by three) and count it in `r95`. -/
def writeT : Stmt := block [.loadN 90074 90071, .storeN 90096 90074, .addN 90096 90096 90019,
  .addN 90075 90071 90019, .loadN 90074 90075, .storeN 90096 90074, .addN 90096 90096 90019,
  .addN 90075 90071 90021, .loadN 90074 90075, .storeN 90096 90074, .addN 90096 90096 90019,
  .addN 90095 90095 90019]

/-- One record. -/
def outBody : Stmt :=
  block [.addN 90072 90030 90070, .loadN 90073 90072] ;;
    .ifLtN 90073 90019 .skip writeT ;; block [.addN 90071 90071 90076, .addN 90070 90070 90019]

/-- **The output of the chord list** at `r28`, its length in `r95`. -/
def outStmt : Stmt := block [.constN 90070 0, .copyN 90071 90013, .constN 90095 0,
  .copyN 90096 90028, .constN 90076 5] ;; .whileLtN 90070 90010 outBody

theorem wrS_outStmt : wrS Binit outStmt = true := by decide

theorem writeT_exec (c : Config) (hw : WordsBounded W c) {p q L : ℕ}
    (h71 : c.nreg 90071 = p) (h96 : c.nreg 90096 = q) (h95 : c.nreg 90095 = L)
    (h19 : c.nreg 90019 = 1) (h21 : c.nreg 90021 = 2) (hpq : p + 2 < q) (hq : q + 3 ≤ W)
    (hL : L + 1 ≤ W) :
    runsEq P W writeT c 12 c', c'.nreg 90096 = q + 3 ∧ c'.nreg 90095 = L + 1 ∧
      c'.nmem = upd (upd (upd c.nmem q (c.nmem p)) (q + 1) (c.nmem (p + 1))) (q + 2)
        (c.nmem (p + 2)) ∧
      keeps c' c [90074, 90075, 90095, 90096] := by
  exec_block
  all_goals try (simp (disch := omega) only [Machine.upd_same, Machine.upd_other,
    h71, h96, h95, h19, h21]; omega)
  refine ⟨rfl, ?_, ?_, ?_, fun r a1 a2 a3 a4 => ?_⟩ <;>
    simp (disch := omega) only [Machine.upd_same,
      Machine.upd_other, h71, h96, h95, h19, h21]

/-! ## Lists -/

theorem liveList_length_le (live : ℕ → ℕ) (i : ℕ) : (liveList live i).length ≤ i := by
  grind [liveList]

theorem outList_length_le (N : NF) (live : ℕ → ℕ) (i : ℕ) : (outList N live i).length ≤ i := by
  grind [liveList_length_le, outList]

theorem outList_succ (N : NF) (live : ℕ → ℕ) (i : ℕ) :
    outList N live (i + 1) = outList N live i ++ (if live i = 1 then [trip N i] else []) := by
  grind [outList, liveList_succ]

section
variable (h : ChordListAt m A L) (hm : ∀ a, A ≤ a → a < A + 3 * L.length → m' a = m a)
include h hm

theorem ChordListAt.congr : ChordListAt m' A L := by
  grind [ChordListAt]

theorem ChordListAt.snoc {x : ℕ × ℕ × ℕ}
    (h0 : m' (A + 3 * L.length) = x.1) (h1 : m' (A + 3 * L.length + 1) = x.2.1)
    (h2 : m' (A + 3 * L.length + 2) = x.2.2) : ChordListAt m' A (L ++ [x]) := by
  grind [ChordListAt]

end

/-! ## The loop -/

/-- The output-loop invariant. -/
structure OutI (W K CB LB0 : ℕ) (N : NF) (live : ℕ → ℕ) (c₀ c : Config) : Prop where
  wb : WordsBounded W c
  i_le : c.nreg 90070 ≤ K
  ptr : c.nreg 90071 = CB + 5 * c.nreg 90070
  c76 : c.nreg 90076 = 5
  cnt : c.nreg 90095 = (outList N live (c.nreg 90070)).length
  dst : c.nreg 90096 = LB0 + 3 * (outList N live (c.nreg 90070)).length
  regs : ∀ r, Binit r = false → c.nreg r = c₀.nreg r
  list : ChordListAt c.nmem LB0 (outList N live (c.nreg 90070))
  mem : ∀ a, (a < LB0 ∨ LB0 + 3 * K ≤ a) → c.nmem a = c₀.nmem a

theorem outHead_exec (c : Config) (hw : WordsBounded W c)
    (ha : c.nreg 90030 + c.nreg 90070 ≤ W) :
    runsEq P W (block [.addN 90072 90030 90070, .loadN 90073 90072]) c 2 c',
      c'.nreg 90073 = c.nmem (c.nreg 90030 + c.nreg 90070) ∧ c'.nmem = c.nmem ∧
      keeps c' c [90072, 90073] := by
  exec_block
  all_goals grind

theorem outTail_exec (c : Config) (hw : WordsBounded W c)
    (ha : c.nreg 90071 + c.nreg 90076 ≤ W) (hb : c.nreg 90070 + c.nreg 90019 ≤ W) :
    runsEq P W (block [.addN 90071 90071 90076, .addN 90070 90070 90019]) c 2 c',
      c'.nreg 90071 = c.nreg 90071 + c.nreg 90076 ∧
      c'.nreg 90070 = c.nreg 90070 + c.nreg 90019 ∧ c'.nmem = c.nmem ∧
      keeps c' c [90070, 90071] := by
  exec_block
  all_goals grind

/-- The fixed data of the output loop. -/
structure OutEnv (W K CB LB0 b0 : ℕ) (N : NF) (live : ℕ → ℕ) (c₀ : Config) : Prop where
  r30 : c₀.nreg 90030 = b0
  r19 : c₀.nreg 90019 = 1
  r21 : c₀.nreg 90021 = 2
  r10 : c₀.nreg 90010 = K
  hlive : ∀ u, u < K → c₀.nmem (b0 + u) = live u
  hl01 : ∀ u, u < K → live u ≤ 1
  hrec : ∀ u, u < K → c₀.nmem (CB + 5 * u) = (N.chord u).h ∧
    c₀.nmem (CB + 5 * u + 1) = (N.chord u).lp ∧ c₀.nmem (CB + 5 * u + 2) = (N.chord u).rp
  hCB : CB + 5 * K ≤ LB0
  hb0 : b0 + K ≤ LB0
  hW : LB0 + 3 * K ≤ W

theorem outBody_exec
    (hE : OutEnv W K CB LB0 b0 N live c₀) (hI : OutI W K CB LB0 N live c₀ c)
    (ht : c.nreg 90070 < K) :
    ∃ c' k, Exec P W outBody c c' k ∧ OutI W K CB LB0 N live c₀ c' ∧ k ≤ 19 ∧
      c'.nreg 90070 = c.nreg 90070 + 1 := by
  obtain ⟨hw, hi, hp, h76, hcnt, hdst, hr, hlist, hm⟩ := hI
  have c30 : c.nreg 90030 = b0 := by grind [OutEnv.r30]
  have hW := hE.hW
  have hCB := hE.hCB
  have hb0 := hE.hb0
  set i := c.nreg 90070 with hi_def
  set L := outList N live i with hL_def
  have hLi : L.length ≤ i := outList_length_le N live i
  obtain ⟨c₁, k₁, e₁, hk₁, r73, m₁, R₁⟩ := auto outHead_exec (P := P) c
  rw [c30, show c.nmem (b0 + i) = live i by grind [OutEnv.hlive]] at r73
  obtain ⟨c₂, k₂, e₂, hk₂, w₂, r95, r96, lst, mm, R₂⟩ : runs P W (.ifLtN 90073 90019 .skip writeT) c₁ 14 c₂,
    WordsBounded W c₂ ∧
      c₂.nreg 90095 = (outList N live (i + 1)).length ∧
      c₂.nreg 90096 = LB0 + 3 * (outList N live (i + 1)).length ∧
      ChordListAt c₂.nmem LB0 (outList N live (i + 1)) ∧
      (∀ a, (a < LB0 ∨ LB0 + 3 * K ≤ a) → c₂.nmem a = c₀.nmem a) ∧
      keeps c₂ c [90072, 90073, 90074, 90075, 90095, 90096] := by
    rw [outList_succ, ← hL_def]
    have h1 : c₁.nreg 90019 = 1 := by grind [OutEnv.r19]
    by_cases hl : live i = 1
    · simp only [hl, ite_true]
      have hrec := hE.hrec i ht
      obtain ⟨c₂, k₂, e₂, hk₂, r96', r95', m₂, R₂'⟩ := writeT_exec c₁ e₁.wb_right (p := CB + 5 * i)
        (q := LB0 + 3 * L.length) (L := L.length)
        (by grind) (by grind)
        (by grind) h1
        (by grind [OutEnv.r21]) (by omega) (by omega) (by omega)
      refine ⟨c₂, _, auto .ifLtN_false, by omega, e₂.wb_right, by grind, by grind,
        ?_, fun a ha => ?_, fun r a1 a2 a3 a4 a5 a6 => ?_⟩
      · refine ChordListAt.snoc hlist (fun a a1 a2 => ?_) ?_ ?_ ?_
        · rwd [m₂, Machine.upd_other, Machine.upd_other,
            Machine.upd_other, m₁]
        · rwd [m₂, Machine.upd_other, Machine.upd_other,
            Machine.upd_same, show c₁.nmem (CB + 5 * i) = (N.chord i).h by grind]; rfl
        · rwd [m₂, Machine.upd_other, Machine.upd_same, show c₁.nmem (CB + 5 * i + 1) = (N.chord i).lp by
              grind]; rfl
        · rw [m₂, Machine.upd_same, show c₁.nmem (CB + 5 * i + 2) = (N.chord i).rp by
              grind]; rfl
      · rwd [m₂, Machine.upd_other, Machine.upd_other,
          Machine.upd_other, m₁, hm a ha]
      · rw [auto R₂' r, R₁ r a1 a2]
    · have h0 : live i = 0 := by grind [OutEnv.hl01]
      refine ⟨c₁, _, auto .ifLtN_true _ (.skip e₁.wb_right), by omega, e₁.wb_right,
        by grind⟩
  have c71 : c₂.nreg 90071 = CB + 5 * i := by grind
  have c76 : c₂.nreg 90076 = 5 := by grind
  have c70 : c₂.nreg 90070 = i := by grind
  have d19 : c₂.nreg 90019 = 1 := by grind [OutEnv.r19]
  obtain ⟨c₃, k₃, e₃, hk₃, r71, r70, m₃, R₃⟩ := auto outTail_exec (P := P) c₂
  rw [c71, c76] at r71
  rw [c70, d19] at r70
  refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, ⟨e₃.wb_right, by omega, by omega, by
    grind, by grind,
    by grind, fun r hr' => ?_, by grind,
    by grind⟩, by omega, r70⟩
  rw [auto R₃ r, auto R₂ r, hr r hr']

/-- **The output loop** writes the triples of the live records to the list area. -/
theorem out_exec
    (hw : WordsBounded W c₀) (hE : OutEnv W K CB LB0 b0 N live c₀) (h13 : c₀.nreg 90013 = CB)
    (h28 : c₀.nreg 90028 = LB0) (hW5 : 5 ≤ W) :
    runs P W outStmt c₀ (21 * K + 7) c',
      c'.nreg 90095 = (outList N live K).length ∧ ChordListAt c'.nmem LB0 (outList N live K) ∧
      (∀ a, (a < LB0 ∨ LB0 + 3 * K ≤ a) → c'.nmem a = c₀.nmem a) ∧
      FrameS Binit c₀ c' := by
  suffices hh : ∃ c' k, Exec P W outStmt c₀ c' k ∧ k ≤ 21 * K + 7 ∧
      c'.nreg 90095 = (outList N live K).length ∧ ChordListAt c'.nmem LB0 (outList N live K) ∧
      (∀ a, (a < LB0 ∨ LB0 + 3 * K ≤ a) → c'.nmem a = c₀.nmem a) by
    obtain ⟨c', k, e, h1, h2, h3, h4⟩ := hh
    exact ⟨c', k, e, h1, h2, h3, h4, exec_frameS e wrS_outStmt⟩
  obtain ⟨c₁, k₁, e₁, hk₁, q⟩ : runsEq P W (block [.constN 90070 0, .copyN 90071 90013,
      .constN 90095 0, .copyN 90096 90028, .constN 90076 5]) c₀ 5 c₁,
    OutI W K CB LB0 N live c₀ c₁ ∧ c₁.nreg 90070 = 0 := by
    exec_block
    · omega
    · omega
    · omega
    · refine ⟨rfl, ⟨by assumption, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, ?_, by grind⟩, ?_⟩
      · grind
      · grind
      · config_simp
      · rfl
      · config_simp; rw [h28]; rfl
      · simp only [Binit, decide_eq_false_iff_not] at hr
        simp_upd
      · config_simp; intro i hi; simp [outList, liveList] at hi
      · config_simp
  obtain ⟨q, q0⟩ := q
  obtain ⟨c', k, e, I', hx, hk⟩ := Exec.whileLtN_bounded (P := P) (a := 90070)
    (body := outBody) (OutI W K CB LB0 N live c₀) (fun c => K - c.nreg 90070) 19
    (fun _ h => h.wb)
    (fun c I ht => by
      have t : c.nreg 90070 < K := by rw [auto I.regs 90010, hE.r10] at ht; omega
      obtain ⟨c'⟩ := auto outBody_exec (P := P)
      grind) q
  have hK' : c'.nreg 90070 = K := by
    rw [auto I'.regs 90010, hE.r10] at hx; have := I'.i_le; omega
  refine ⟨c', _, e₁ ;; e, ?_, by grind [OutI.cnt], by grind [OutI.list], I'.mem⟩
  omega
