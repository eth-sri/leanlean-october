module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OraclePrepHdr

/-!
# Lemma 3.6 (WP-H), preprocessing part 32: phase B composed

`phB := starStage; zipStage; dedupStage; setB`: from the state after phase A, the chord arrays of
the book `⟨A + 3, starList (rgi N) A, D⟩` (`D` the deduplicated zipper pairs), with `μ = A + 3` in
`60034`, the number of edges in `60037` and the number of inner chords in `60008`
(`phB_exec`).
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK WalkKey

@[expose] public section

variable {r a b W D NB A₀ A₁ : ℕ}

/-- `μ = A + 3` and `E = μ + |I| + |O|`. -/
def setB : Stmt :=
  block [.addN 60034 120030 120048, .addN 60034 60034 120011, .addN 60037 60034 60003]

/-- **Phase B.** -/
def phB : Stmt := starStage ;; zipStage ;; dedupStage ;; setB

/-- The bands of phase B. -/
def bBands : Finset ℕ := {bSign, bSort, bLocate, bDecomp, bOPrep, bOQuery}

attribute [grind =] bBands

section
variable (h1 : 120010 ≤ r) (h2 : r ≤ 120049)
include h1 h2

theorem BZS_const : BZS r = false := by
  grind

theorem BSP_const : BSP r = false := by
  grind

end

theorem sortCost_mono (κ : ℕ) (h : a ≤ b) : SortR.sortCost κ a ≤ SortR.sortCost κ b := by
  unfold SortR.sortCost
  gcongr

set_option maxHeartbeats 8000000 in
theorem phB_exec {P : Polygon} {c : Config} (hw : WordsBounded W c) (hG : P.GoodEnv)
    (hHW : hostWords P.n ≤ W) {H : Host} {C : Chain} {N : NF} {m₀ : ℕ → ℕ}
    (hCQ : C.P = P.sheared) (hsl : C.s < C.P.n)
    (hD : ChainDescAt m₀ D P.sheared H C) (hwf : ChainWF P A₀ m₀ D)
    (hNFw : NFWithin m₀ NB A₀ N) (hN : C.model.IsNF P.sheared N)
    (hagree : sameBelow A₀ c.nmem m₀)
    (PL : PLoaded P D NB C.s C.m C.topIdx (m₀ (D + 4)) N.arcs.length N.chords.length
      (m₀ (NB + 3)) (m₀ (NB + 4)) (m₀ (NB + 5)) (m₀ (NB + 6)) (m₀ (NB + 7)) c)
    (h205 : c.nreg 110205 = 3) (hpk : PosK P.n C.s C.m (C.sideS C.sideBeta) (OracleQ.rT C) c)
    (hMD0 : c.nmem (c.nreg 120040) = 0)
    (hmdc : ∀ i, i < 5 → c.nmem (c.nreg 120040 + 1 + i) = m₀ (D + i))
    (hA₀MD : A₀ ≤ c.nreg 120040) (hTB : c.nreg 120041 = c.nreg 120040 + 6)
    (htab : ∀ j, j < c.nreg 120042 → c.nmem (c.nreg 120041 + j) = 2 ^ j)
    (hAlt : N.arcs.length < 2 ^ c.nreg 120042) (hAl : c.nreg 9999 = A₁)
    (hTBA : c.nreg 120041 + c.nreg 120042 ≤ A₁)
    (hroom : A₁ + N.regions.length + 20 * N.arcs.length + 60 +
      SortR.sortCost 20 (2 * N.arcs.length + 5) ≤ W) :
    runs P W phB c (2 * N.arcs.length * (5500 * (c.nreg 120042 + 1) + 410) +
        3 * (5500 * (c.nreg 120042 + 1) + 262) + 150 * N.arcs.length + 600 +
        SortR.sortCost 20 (2 * N.arcs.length + 5)) c',
      GF bBands A₁ c c' ∧ (agreesOn r c' c, 120010 ≤ r → r ≤ 120049) ∧
      A₁ ≤ c'.nreg ALLOC ∧
      c'.nreg ALLOC ≤ A₁ + N.regions.length + 12 * N.arcs.length + 30 +
        SortR.sortCost 20 (2 * N.arcs.length + 5) ∧
      ∃ CH1 CH2, ∃ Dl,
        A₁ ≤ CH1 ∧ c'.nreg 60001 = CH1 ∧ c'.nreg 60002 = CH2 ∧
        c'.nreg 60008 = (starList N.rgi N.arcs.length).length ∧
        c'.nreg 60034 = N.arcs.length + 3 ∧
        c'.nreg 60037 = N.arcs.length + 3 + (starList N.rgi N.arcs.length ++ Dl).length ∧
        PairsAt c'.nmem CH1 CH2 (starList N.rgi N.arcs.length ++ Dl) ∧
        CH1 + (starList N.rgi N.arcs.length ++ Dl).length ≤ CH2 ∧
        CH2 + (starList N.rgi N.arcs.length ++ Dl).length ≤ c'.nreg ALLOC ∧
        Dl.Nodup ∧ (∀ x, x ∈ Dl ↔ x ∈ OracleQ.zipRaw C P.sheared N) ∧
        Dl.length ≤ 2 * N.arcs.length + 5 := by
  have_hAL
  have_hQn
  have_hsimp
  have hA0 := arcs_pos hsimp hN
  obtain ⟨hNB7, hABb, hSBb⟩ := auto NFLoc.nfWithin_bounds
  have hmn : C.m < P.n := by have := C.m_lt; grind
  have hm1 := C.one_le
  set MD := c.nreg 120040 with hMDdef
  set L := c.nreg 120042 with hLdef
  -- 1. the star chords
  have hM := rgMem_of (hNFw c.nmem hagree) hN
  rw [show c.nmem (NB + 4) = m₀ (NB + 4) by grind, show c.nmem (NB + 6) = m₀ (NB + 6) by grind] at hM
  obtain ⟨c₁, k₁, e₁, hk₁, F₁, a9₁, b72, b73, b74, pairs₁⟩ := auto starStage_exec (P := P) hw hM PL.rNB
    PL.two (hNFw c.nmem hagree).2.2.1 PL.rAB PL.rSB PL.rA PL.one hAl _ _ _ fun p hp => by
      obtain ⟨reg, -, hA, -⟩ := NFLoc.isNF_arcs hN
      exact (hA.1 _ (NFLoc.seq_lt hN hp)).1
  rw [show starList (fun q => (fun j => (N.arc j).reg) ((fun p => N.seq.getD p 0) q))
      N.arcs.length = starList N.rgi N.arcs.length from rfl] at b74 pairs₁
  have K₁ : agreesOn r c₁ c, (BFR r || BIS r) = false := F₁.1
  have k12₁ : agreesOn r c₁ c, 120010 ≤ r → r ≤ 120049 := by grind
  have PL₁ := PL.congr fun r hr => k12₁ r (by grind)
    (by grind)
  -- 2. the zipper
  have mem₁ := F₁.2.2.1
  set V := { c₁.qvOf with μ := N.arcs.length + 3 } with hV
  have hVL : V.L = L := k12₁ _ (by norm_num) (by norm_num)
  have hVA : V.A = N.arcs.length := PL₁.rA
  have hZ : ZEnv P W A₁ C N V c₁ :=
    { good := hG
      hW := by grind
      CQ := hCQ
      simple := hsimp
      s_lt := by grind
      isNF := hN
      loc := zloc_of hHW hsimp hD hwf hNFw hN
        (by grind)
        (by grind)
        (by grind) hA₀MD le_rfl
        (fun j hj => by grind) hAlt
        (by omega) (by omega) (k12₁ _ (by norm_num) (by norm_num)) PL₁.rNB (by show c₁.nreg 120041 = _; grind) hVL hVA PL₁.rAB PL₁.rSB (by grind)
      pk := auto hpk.congr
      rMD := rfl
      rNB := rfl
      rTB := rfl
      rL := rfl
      rA := rfl
      rAB := rfl
      rSB := rfl
      r3 := by grind }
  set A₃ := A₁ + N.regions.length + 2 * chCap N.arcs.length with hA₃
  obtain ⟨c₂, k₂, e₂, hk₂, F₂, a9₂, z93, z94, z95, pairsZ, -⟩ := auto zipStage_exec
    e₁.wb_right
  rw [hVA] at a9₂ z94 pairsZ hk₂
  rw [hVL] at hk₂
  have K₂ : agreesOn r c₂ c₁, (BZS r || BSP r) = false := F₂.1
  have k12₂ : agreesOn r c₂ c₁, 120010 ≤ r → r ≤ 120049 := fun r a b => K₂ r (by grind [BZS_const, BSP_const])
  have hnraw : (OracleQ.zipRaw C P.sheared N).length ≤ 2 * N.arcs.length + 5 := by
    unfold OracleQ.zipRaw
    have := emitted_length_le (OracleQ.zipSk C P.sheared N) N.arcs.length
    have := emitted_length_le (OracleQ.zipEk C P.sheared N) N.arcs.length
    have : (OracleQ.zipSp C P.sheared N).length ≤ 5 := by
      unfold OracleQ.zipSp OracleQ.zipSpO
      exact (List.length_filterMap_le _ _).trans (by simp)
    grind
  have hnI : (starList N.rgi N.arcs.length).length ≤ N.arcs.length := starList_length _ _
  -- 3. the deduplication
  set n := (OracleQ.zipRaw C P.sheared N).length with hn
  set nI := (starList N.rgi N.arcs.length).length with hnIdef
  set CH1 := A₁ + N.regions.length with hCH1
  set CH2 := A₁ + N.regions.length + chCap N.arcs.length with hCH2
  have hsc := sortCost_mono 20 hnraw
  have hchc : chCap N.arcs.length = 3 * N.arcs.length + 5 := rfl
  have hzc : zCap N.arcs.length = 2 * N.arcs.length + 5 := rfl
  obtain ⟨c₃, k₃, e₃, hk₃, r₃, rr₃, mem₃, rm₃, o₃, al3a, al3b, v1, v2, v8, Dl, cnt, hDl, pairsD,
      hnd, hmem⟩ := auto dedupStage_exec (P := P) e₂.wb_right (CH1 := CH1) (CH2 := CH2) (nI := nI)
    (by rw [auto K₂]; omega) (by rw [auto K₂]; omega)
    (by rw [auto K₂]; omega) z93 z94 z95
    (by rwd [k12₂]; exact PL₁.one)
    (by rwd [k12₂]; exact PL₁.zero)
  have k12₃ : agreesOn r c₃ c, 120010 ≤ r → r ≤ 120049 := fun r a b => by
    rw [auto r₃ r (by simp [dBands, bSort, bDecomp, bOPrep, bandOf]; omega),
      k12₂ r a b, k12₁ r a b]
  -- 4. the numbers of the book
  obtain ⟨c₄, k₄, e₄, hk₄, F₄, w34, w37⟩ : runsEq P W setB c₃ 3 c₄,
    FrameB (fun r => decide (r = 60034 ∨ r = 60037)) c₃ c₄ ∧
      c₄.nreg 60034 = N.arcs.length + 3 ∧ c₄.nreg 60037 = N.arcs.length + 3 + (nI + Dl.length) := by
    suffices H : ∃ c₄ k₄, Exec P W setB c₃ c₄ k₄ ∧ k₄ = 3 ∧ c₄.nreg 60034 = N.arcs.length + 3 ∧
        c₄.nreg 60037 = N.arcs.length + 3 + (nI + Dl.length) by
      obtain ⟨c₄, k₄, ex, hk, a, b⟩ := H
      exact ⟨c₄, k₄, ex, hk, auto exec_frameB, a, b⟩
    have w₃ := e₃.wb_right
    have g30 : c₃.nreg 120030 = N.arcs.length := by rwd [k12₃, PL.rA]
    have g48 : c₃.nreg 120048 = 2 := by rwd [k12₃, PL.two]
    have g11 : c₃.nreg 120011 = 1 := by rwd [k12₃, PL.one]
    exec_block
    · grind
    · grind
    · grind
    · exact ⟨rfl, by config_simp; omega, by grind⟩
  have hA₄ : A₃ + 2 * zCap N.arcs.length = A₃ + 4 * N.arcs.length + 10 := by grind
  refine ⟨c₄, _, e₁ ;; e₂ ;; e₃ ;; e₄, ?_, ?_, fun r a b => by
      rw [F₄.1 r (by simp only [decide_eq_false_iff_not]; omega), k12₃ r a b], ?_, ?_, CH1, CH2, Dl, by omega, by rwd [F₄.1, v1],
    by rwd [F₄.1, v2], by rwd [F₄.1, v8], w34,
    by grind, ?_, ?_, ?_, hnd, fun x => ?_, by omega⟩
  · omega
  · -- the frame
    have hband : ∀ r, (110000 ≤ r ∧ r < 130000) → bandOf r ∈ bBands := by
      intro r h; simp only [bBands, Finset.mem_insert, Finset.mem_singleton, bOPrep, bOQuery,
        bandOf]; omega
    have hrr₂ : ∀ r, Bk r = false → c₂.rreg r = c₁.rreg r := exec_rframeS e₂ (by decide)
    have G₂ : GF bBands A₁ c₁ c₂ :=
      ⟨fun r hr hra => F₂.1 r (by
          by_contra h'; simp only [Bool.not_eq_false] at h'
          simp only [BZS, BZB, BPR, BLS, BL, NFLoc.Bdir, NFLoc.Bloc, Bcmp, Bk, BSP, BSA, BKI, BLZ, BTS, BEm, BG,
            Bool.or_eq_true, decide_eq_true_eq] at h'
          apply hr
          simp only [bBands, Finset.mem_insert, Finset.mem_singleton, bSign, bLocate, bOPrep,
            bOQuery, bSort, bDecomp, bandOf]
          unfold ALLOC at hra
          omega),
        fun r hr => hrr₂ r (by
          simp only [Bk, decide_eq_false_iff_not]; intro h
          exact hr (by simp only [bBands, Finset.mem_insert, Finset.mem_singleton, bSign, bandOf]
                       omega)),
        fun a ha => auto F₂.2.2.1 a, fun a ha => auto F₂.2.2.2.1 a, F₂.2.2.2.2⟩
    have G₃ : GF bBands A₁ c₂ c₃ :=
      ⟨fun r hr hra => r₃ r (fun h => hr (by
          simp only [dBands, Finset.mem_insert, Finset.mem_singleton] at h
          simp only [bBands, Finset.mem_insert, Finset.mem_singleton]; tauto)) hra,
        fun r hr => rr₃ r fun h => hr (by
          simp only [dBands, Finset.mem_insert, Finset.mem_singleton] at h
          simp only [bBands, Finset.mem_insert, Finset.mem_singleton]; tauto),
        fun a ha => auto mem₃ a, fun a ha => auto rm₃ a, o₃⟩
    have hb6 : ∀ r, bandOf r ∉ bBands → (decide (r = 60034 ∨ r = 60037)) = false := by
      intro r hr
      have : bandOf r ≠ 6 := fun h => hr (by simp [bBands, bDecomp, h])
      unfold bandOf at this
      simp only [decide_eq_false_iff_not]; omega
    exact (PF.gf F₁ (fun r hr => by
          simp only [BFR, BIS, Bool.or_eq_true, decide_eq_true_eq] at hr
          by_cases h9 : r = 9999
          · omega
          · left; exact auto hband r)
        (fun r => auto exec_rframeS e₁ (B := fun _ => false) _ r rfl) le_rfl).trans (G₂.trans (G₃.trans ⟨fun r hr _ => F₄.1 r (hb6 r hr), fun r hr => F₄.2.1 r (hb6 r hr),
          fun a _ => by grind, fun a _ => by grind, F₄.2.2.2.2⟩))
  · rw [hAL] at al3a; rw [hAL, F₄.1 _ (by decide)]; omega
  · rw [hAL] at al3b; rw [hAL, F₄.1 _ (by decide)]; omega
  · refine PairsAt.append (fun t ht => ?_) ?_
    · rw [F₄.2.2.1, auto mem₃, auto mem₃, auto F₂.2.2.1, auto F₂.2.2.1]
      exact pairs₁ t ht
    grind
  · rw [List.length_append]; omega
  · rw [hAL] at al3a; rw [List.length_append, hAL, F₄.1 _ (by decide)]; omega
  · rw [hmem x]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨p1, p2⟩ := pairsZ i hi
      rw [z93, z94] at *
      rw [p1, p2]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact List.getElem_mem hi
    · intro hx
      obtain ⟨i, hi, e⟩ := List.getElem_of_mem hx
      refine_i_2
      obtain ⟨p1, p2⟩ := pairsZ i hi
      rw [p1, p2, NFLoc.getD_of_lt _ hi, e]
