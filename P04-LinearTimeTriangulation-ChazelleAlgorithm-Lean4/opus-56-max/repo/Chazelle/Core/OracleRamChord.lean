module

public import Chazelle.Auto
public import Chazelle.Core.OracleRamSearch

/-!
# Lemma 3.6 (WP-H), RAM part 10: the chords on the ray

The chords are stored sorted by height vertex, then by the abscissa of their left end (`CH`).
`chordSearchS` finds by binary search the partition point `t` of the predicate `chPr` (the chords
below the ray's height, or at it and not ahead of the origin); `chordPostS` reads the chord at
the ray's height next to the origin (`CH[t]` rightwards, `CH[t - 1]` leftwards), if any:

* `120140` found (`1`) or not;
* `120141`, `120142` the walk edges of its near and far ends;
* `120143` whether the origin lies on it (degenerate start: the near end is not ahead).
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK
@[expose] public section

variable {W i : ℕ}

/-- **The binary search over the sorted chords.** -/
def chordSearchS : Stmt :=
  block [.copyN 50103 120038, .copyN 50104 120039] ;; tsearch 120041 120042 chordPr

/-- The registers written by `chordSearchS`. -/
def BCS (r : ℕ) : Bool := BP r || decide (50100 ≤ r ∧ r ≤ 50116)

attribute [grind =] BCS

theorem wr_chordSearchS : wr BCS chordSearchS = true := by decide

/-- **The memory facts of the chord search.** -/
structure ChordMemOK (V : QV) (m : ℕ → ℕ) (W : ℕ) : Prop where
  tab : ∀ j, j < V.L → m (V.TB + j) = 2 ^ j
  K_lt : V.K < 2 ^ V.L
  CH_le : V.CH + V.K ≤ V.TB
  TB_le : V.TB + V.L ≤ W
  recs : ∀ i, i < V.K → V.CB + 5 * i + 2 < V.TB

open Classical in
/-- **The chord search.** -/
theorem chordSearch_exec {P : Polygon} (hG : P.GoodEnv) (hW : 8 * P.n + 32 ≤ W)
    {C : Chain} {V : QV} (hv : QVOK P C V) (htv : V.tv < P.n) (c : Config)
    (hw : WordsBounded W c) (hq : QConst P V c) (hm : ChordMemOK V c.nmem W)
    (hmono : ∀ i j, i ≤ j → j < V.K → chPr P C V c.nmem (chAt c.nmem V j) = true →
      chPr P C V c.nmem (chAt c.nmem V i) = true) :
    runs P W chordSearchS c (715 * V.L + 10) c', FrameB BCS c c' ∧
      c'.nreg 50105 ≤ V.K ∧
      (∀ j, j < c'.nreg 50105 → chPr P C V c.nmem (chAt c.nmem V j) = true) ∧
      (c'.nreg 50105 < V.K → chPr P C V c.nmem (chAt c.nmem V (c'.nreg 50105)) = false) := by
  obtain ⟨c₁, k₁, e₁, hk₁, v₁⟩ : runsEq P W (block [.copyN 50103 120038,
      .copyN 50104 120039]) c 2 c₁,
    (c₁.nreg 50103 = V.CH ∧ c₁.nreg 50104 = V.K ∧
        keeps c₁ c [50103, 50104]) ∧ c₁.nmem = c.nmem := by
    exec_block
    exact ⟨rfl, ⟨by exact hq.CH, by exact hq.K,
      by grind⟩, rfl⟩
  obtain ⟨x103, x104, r₁⟩ := v₁.1
  have hq₁ := hq.congr fun r h1 h2 => auto r₁ r
  obtain ⟨c₂, k₂, e₂, hk₂, hJ₂, -, m₂, -, ht₂, hpre, hpost⟩ := auto tsearch_exec (chordPr_ok hG hW hv htv hm.recs (by have := hm.TB_le; omega))
    (by simp [bLocate, bSign, bOQuery])
    _ _ e₁.wb_right
    ⟨hq₁, by grind⟩ (chJ_stable P V V.TB c.nmem) hq₁.TB hq₁.L
    (fun j hj => by grind [ChordMemOK.tab]) (by grind [ChordMemOK.K_lt])
    (by grind [ChordMemOK.CH_le]) hm.TB_le
    fun i j hij hj h => by
      rw [x104] at hj; rw [x103, v₁.2] at h ⊢; exact auto hmono i j
  rw [x104] at ht₂ hpost
  rw [x103, v₁.2] at hpre hpost
  refine ⟨c₂, _, e₁ ;; e₂, by omega, exec_frameB (e₁ ;; e₂) wr_chordSearchS, ht₂,
    hpre, hpost⟩

/-! ## The chord at the ray's height next to the origin -/

/-- Read the height of the chord record in `120145` (into `120147`). -/
def readRec : Stmt := t5 120146 120145 120043 ;; .instr (.loadN 120147 120146)

/-- The ends of the found chord, rightwards. -/
def foundPos : Stmt := block [.constN 120140 1, .addN 120146 120146 120011, .loadN 120141 120146,
  .addN 120146 120146 120011, .loadN 120142 120146, .copyN 120120 120141, .copyN 120121 120023]

/-- The ends of the found chord, leftwards. -/
def foundNeg : Stmt := block [.constN 120140 1, .addN 120146 120146 120011, .loadN 120142 120146,
  .addN 120146 120146 120011, .loadN 120141 120146, .copyN 120120 120141, .copyN 120121 120023]

/-- The found chord, rightwards. -/
def postPos : Stmt :=
  .ifLtN 50105 120039
    (block [.addN 120144 120038 50105, .loadN 120145 120144] ;;
      readRec ;;
        ifEq 120147 120023 (foundPos ;; gtZS ;; .instr (.subN 120143 120011 120128))
          .skip)
    .skip

/-- The found chord, leftwards. -/
def postNeg : Stmt :=
  .ifLtN 120012 50105
    (block [.subN 120148 50105 120011, .addN 120144 120038 120148, .loadN 120145 120144] ;;
      readRec ;;
        ifEq 120147 120023 (foundNeg ;; ltZS ;; .instr (.subN 120143 120011 120128))
          .skip)
    .skip

/-- **The chord at the ray's height next to the origin.** -/
def chordPostS : Stmt := .instr (.constN 120140 0) ;; .ifLtN 120024 120011 postNeg postPos

/-- The registers written by `chordPostS`. -/
def BCP (r : ℕ) : Bool := BX2 r || decide (120120 ≤ r ∧ r ≤ 120121) || decide (120140 ≤ r ∧ r ≤ 120148)

attribute [grind =] BCP

theorem wr_chordPostS : wr BCP chordPostS = true := by decide

section Post
variable (P : Polygon) (C : Chain) (V : QV) (m : ℕ → ℕ) (t : ℕ)

/-- The position of the chord next to the origin in the sorted table. -/
def jCOf : ℕ := if V.σb = 1 then t else t - 1

/-- The chord next to the origin exists and lies at the ray's height. -/
def FoundC : Prop :=
  (if V.σb = 1 then t < V.K else 0 < t) ∧ chH m V (chAt m V (jCOf V t)) = V.hz

/-- The near end of the chord next to the origin. -/
def nearC : ℕ := if V.σb = 1 then chL m V (chAt m V (jCOf V t)) else chR m V (chAt m V (jCOf V t))

/-- The far end of the chord next to the origin. -/
def farC : ℕ := if V.σb = 1 then chR m V (chAt m V (jCOf V t)) else chL m V (chAt m V (jCOf V t))

/-- The origin lies on the chord (its near end is not ahead). -/
def DegC : Prop :=
  ¬ (if V.σb = 1 then EndGtZ P C V (nearC V m t) V.hz else EndLtZ P C V (nearC V m t) V.hz)

end Post

/-- **The memory facts of the sorted chord table.** -/
structure ChordTabOK (V : QV) (m : ℕ → ℕ) (W : ℕ) : Prop where
  lt : ∀ q, q < V.K → chAt m V q < V.K
  CH_le : V.CH + V.K ≤ W
  rec_le : ∀ i, i < V.K → V.CB + 5 * i + 2 ≤ W

section
variable (c : Config) (hw : WordsBounded W c)
include hw

/-- Read the height of the chord record in `120145`. -/
theorem readRec_exec {P : Polygon} {V : QV}
    (hCB : c.nreg 120043 = V.CB) (hi : c.nreg 120145 = i) (hrec : V.CB + 5 * i + 2 ≤ W) :
    runsEq P W readRec c 5 c', c'.nreg 120146 = V.CB + 5 * i ∧ c'.nreg 120147 = chH c.nmem V i ∧
      keeps c' c [120146, 120147] ∧ c'.nmem = c.nmem := by
  unfold readRec
  obtain ⟨c₁, e₁, v₁, r₁, m₁, -⟩ := auto t5_exec (P := P) (rd := 120146) (rs := 120145)
    (rb := 120043) _ _ c
  rw [hi, hCB] at v₁
  refine ⟨_, _, e₁ ;; Exec.loadN e₁.wb_right 120147 120146, rfl, ?_, ?_, by grind,
    ?_⟩
  all_goals grind [chH]

/-- The found chord's ends, rightwards. -/
theorem foundPos_exec {P : Polygon} {V : QV}
    (hone : c.nreg 120011 = 1) (hhz : c.nreg 120023 = V.hz)
    (h46 : c.nreg 120146 = V.CB + 5 * i) (hrec : V.CB + 5 * i + 2 ≤ W) :
    runsEq P W foundPos c 7 c', c'.nreg 120140 = 1 ∧
      c'.nreg 120141 = chL c.nmem V i ∧ c'.nreg 120142 = chR c.nmem V i ∧
      c'.nreg 120120 = chL c.nmem V i ∧ c'.nreg 120121 = V.hz ∧
      keeps c' c [120140, 120146, 120141, 120142, 120120, 120121] ∧ c'.nmem = c.nmem := by
  first | unfold foundPos
  exec_block
  all_goals grind [chL, chR]

/-- The found chord's ends, leftwards. -/
theorem foundNeg_exec {P : Polygon} {V : QV}
    (hone : c.nreg 120011 = 1) (hhz : c.nreg 120023 = V.hz)
    (h46 : c.nreg 120146 = V.CB + 5 * i) (hrec : V.CB + 5 * i + 2 ≤ W) :
    runsEq P W foundNeg c 7 c', c'.nreg 120140 = 1 ∧
      c'.nreg 120141 = chR c.nmem V i ∧ c'.nreg 120142 = chL c.nmem V i ∧
      c'.nreg 120120 = chR c.nmem V i ∧ c'.nreg 120121 = V.hz ∧
      keeps c' c [120140, 120146, 120141, 120142, 120120, 120121] ∧ c'.nmem = c.nmem := by
  first | unfold foundPos | unfold foundNeg
  exec_block
  all_goals grind [chL, chR]

end

/-- **The chord at the ray's height next to the origin.** -/
theorem chordPost_exec {P : Polygon} (hG : P.GoodEnv) (hW : 8 * P.n + 32 ≤ W)
    {C : Chain} {V : QV} (hv : QVOK P C V) (htv : V.tv < P.n) (c : Config)
    (hw : WordsBounded W c) (hq : QConst P V c) (hT : ChordTabOK V c.nmem W)
    (ht : c.nreg 50105 ≤ V.K) :
    runs P W chordPostS c 360 c', FrameB BCP c c' ∧ c'.nreg 120140 ≤ 1 ∧
      (c'.nreg 120140 = 1 ↔ FoundC V c.nmem (c.nreg 50105)) ∧
      (FoundC V c.nmem (c.nreg 50105) → c'.nreg 120141 = nearC V c.nmem (c.nreg 50105) ∧
        c'.nreg 120142 = farC V c.nmem (c.nreg 50105) ∧ c'.nreg 120143 ≤ 1 ∧
        (c'.nreg 120143 = 1 ↔ DegC P C V c.nmem (c.nreg 50105))) := by
  obtain ⟨t, htd⟩ : ∃ t, c.nreg 50105 = t := by grind
  rw [htd] at ht ⊢
  suffices H : ∃ c' k, Exec P W chordPostS c c' k ∧ k ≤ 360 ∧ c'.nreg 120140 ≤ 1 ∧
      (c'.nreg 120140 = 1 ↔ FoundC V c.nmem t) ∧
      (FoundC V c.nmem t → c'.nreg 120141 = nearC V c.nmem t ∧ c'.nreg 120142 = farC V c.nmem t ∧
        c'.nreg 120143 ≤ 1 ∧ (c'.nreg 120143 = 1 ↔ DegC P C V c.nmem t)) by
    obtain ⟨c', k, ex, hk, h1, h2, h3⟩ := H
    exact ⟨c', k, ex, hk, exec_frameB ex wr_chordPostS, h1, h2, h3⟩
  obtain ⟨c₀, e₀, v₀⟩ := auto const_exec (P := P) hw 120140 0
  have hq₀ : QConst P V c₀ := auto hq.congr
  have m₀ :=
    (exec_frameB e₀ (B := fun r => decide (r = 120140)) (by decide)).2.2.1
  have w₀ := e₀.wb_right
  have t₀ : c₀.nreg 50105 = t := by grind
  -- the common tail: the chord at position `j`
  have tail : ∀ pos j, j < V.K → (pos = true ↔ V.σb = 1) →
      jCOf V t = j → ∀ d : Config, WordsBounded W d → QConst P V d → d.nmem = c.nmem →
      d.nreg 120140 = 0 → d.nreg 120145 = chAt c.nmem V j →
      ∃ d' k, Exec P W (readRec ;; ifEq 120147 120023
          ((if pos then foundPos else foundNeg) ;;
            (if pos then gtZS else ltZS) ;; .instr (.subN 120143 120011 120128)) .skip)
        d d' k ∧ k ≤ 340 ∧ d'.nreg 120140 ≤ 1 ∧
        (d'.nreg 120140 = 1 ↔ chH c.nmem V (chAt c.nmem V j) = V.hz) ∧
        (chH c.nmem V (chAt c.nmem V j) = V.hz → d'.nreg 120141 = nearC V c.nmem t ∧
          d'.nreg 120142 = farC V c.nmem t ∧ d'.nreg 120143 ≤ 1 ∧
          (d'.nreg 120143 = 1 ↔ DegC P C V c.nmem t)) := by
    intro pos j hj hpos hjc d hd hqd hmd h140 h145
    have hrec := hT.rec_le _ (hT.lt j hj)
    obtain ⟨d₁, k₁, e₁, hk₁, v146, v147, r₁, m₁⟩ := readRec_exec d hd hqd.CB h145
      hrec
    rw [hmd] at v147
    have hq₁ : QConst P V d₁ := auto hqd.congr
    by_cases heq : chH c.nmem V (chAt c.nmem V j) = V.hz
    · obtain ⟨d₂, k₂, e₂, hk₂, a140, a141, a142, a120, a121, r₂⟩ :
          runsEq P W (if pos then foundPos else foundNeg) d₁ 7 d₂,
            d₂.nreg 120140 = 1 ∧ d₂.nreg 120141 = nearC V c.nmem t ∧
            d₂.nreg 120142 = farC V c.nmem t ∧ d₂.nreg 120120 = nearC V c.nmem t ∧
            d₂.nreg 120121 = V.hz ∧
            keeps d₂ d₁ [120140, 120146, 120141, 120142, 120120, 120121] ∧ d₂.nmem = d₁.nmem := by
        cases pos
        · obtain ⟨d₂, k₂, e₂, hk₂, a1, a2, a3, a4, a5, a6, a7⟩ := foundNeg_exec
            d₁ e₁.wb_right hq₁.one hq₁.hz v146 hrec
          rw [m₁.trans hmd] at a2 a3 a4
          refine ⟨d₂, k₂, e₂, hk₂, a1, ?_, ?_, ?_, a5, a6, a7⟩ <;>
            simp only [nearC, farC, ite_eq_right (show V.σb ≠ 1 by grind), hjc] <;> assumption
        · obtain ⟨d₂, k₂, e₂, hk₂, a1, a2, a3, a4, a5, a6, a7⟩ := foundPos_exec
            d₁ e₁.wb_right hq₁.one hq₁.hz v146 hrec
          rw [m₁.trans hmd] at a2 a3 a4
          refine ⟨d₂, k₂, e₂, hk₂, a1, ?_, ?_, ?_, a5, a6, a7⟩ <;>
            simp only [nearC, farC, ite_eq_left (hpos.1 rfl), hjc] <;> assumption
      have hq₂ : QConst P V d₂ := auto hq₁.congr
      -- the comparison
      obtain ⟨d₃, k₃, e₃, hk₃, f₃, b₃⟩ : runs P W (if pos then gtZS else ltZS) d₂ 300 d₃,
        FrameB BX2 d₂ d₃ ∧ d₃.nreg 120128 ≤ 1 ∧
          (d₃.nreg 120128 = 1 ↔ (if V.σb = 1 then EndGtZ P C V (nearC V c.nmem t) V.hz
            else EndLtZ P C V (nearC V c.nmem t) V.hz)) := by
        cases pos
        · obtain ⟨d₃⟩ := auto ltZS_exec hG _ hv htv d₂
            e₂.wb_right hq₂ (by rw [a121]; exact hv.hz_lt)
          exact by grind
        · obtain ⟨d₃⟩ := auto gtZS_exec hG _ hv htv d₂
            e₂.wb_right hq₂ (by rw [a121]; exact hv.hz_lt)
          exact by grind
      have one₃ := (f₃.1 _ (by decide)).trans hq₂.one
      obtain ⟨d₄, e₄, v₄⟩ : ∃ d₄, Exec P W (.instr (.subN 120143 120011 120128)) d₃ d₄ 1 ∧
          d₄.nreg 120143 = d₃.nreg 120011 - d₃.nreg 120128 ∧
          keeps d₄ d₃ [120143] :=
        ⟨_, Exec.subN e₃.wb_right _ _ _, by config_simp, by grind⟩
      refine ⟨d₄, _, e₁ ;; ifEq_eq_exec (by rw [v147, hq₁.hz, heq]) (e₂ ;; e₃ ;; e₄), by omega, ?_, ?_, fun _ => ?_⟩
      all_goals grind [DegC]
    · have hq12 : d₁.nreg 120147 ≠ d₁.nreg 120023 := by rw [v147, hq₁.hz]; omega
      obtain ⟨k', ex', hk'⟩ := ifEq_ne_exec hq12
        (.skip e₁.wb_right)
      refine ⟨d₁, _, e₁ ;; ex', by omega, by grind,
        ?_, by omega⟩
      grind
  have hCH := hT.CH_le
  by_cases hσ : V.σb < 1
  · -- leftwards
    have hjc : jCOf V t = t - 1 := by grind [jCOf]
    by_cases ht0 : 0 < t
    · obtain ⟨d, k, e, hk, v⟩ : runsEq P W (block [.subN 120148 50105 120011,
          .addN 120144 120038 120148, .loadN 120145 120144]) c₀ 3 d,
      (d.nreg 120145 = chAt c.nmem V (t - 1) ∧
            keeps d c₀ [120148, 120144, 120145] ∧ d.nmem = c₀.nmem) := by
        exec_block
        · config_simp; rw [hq₀.CH, t₀, hq₀.one]; omega
        · refine ⟨rfl, ?_, by grind, rfl⟩
          config_simp; rw [hq₀.CH, t₀, hq₀.one, m₀]; rfl
      obtain ⟨v145, rd, md⟩ := v
      obtain ⟨d', k', e', hk', b', f'⟩ := auto tail false (t - 1) _
        _ hjc d e.wb_right (auto hq₀.congr) (md.trans m₀)
      refine ⟨d', _, e₀ ;; .ifLtN_true (by rw [hq₀.σb, hq₀.one]; omega)
        (.ifLtN_true (by rw [hq₀.zero, t₀]; omega) (e ;; e')), by omega, b', ?_, ?_⟩
      all_goals grind [FoundC]
    · refine ⟨c₀, _, e₀ ;; .ifLtN_true (by rw [hq₀.σb, hq₀.one]; omega)
        (auto .ifLtN_false _ (.skip w₀)), by omega,
        by omega, ?_, ?_⟩
      all_goals grind [FoundC]
  · -- rightwards
    have hσ' : V.σb = 1 := by have := hv.σb_le; omega
    have hjc : jCOf V t = t := by grind [jCOf]
    by_cases htK : t < V.K
    · obtain ⟨d, k, e, hk, v⟩ : runsEq P W (block [.addN 120144 120038 50105,
          .loadN 120145 120144]) c₀ 2 d,
      (d.nreg 120145 = chAt c.nmem V t ∧
            keeps d c₀ [120144, 120145] ∧ d.nmem = c₀.nmem) := by
        exec_block
        · rw [hq₀.CH, t₀]; omega
        · refine ⟨rfl, ?_, by grind, rfl⟩
          config_simp; rw [hq₀.CH, t₀, m₀]; rfl
      obtain ⟨v145, rd, md⟩ := v
      obtain ⟨d', k', e', hk', b', f'⟩ := auto tail true t htK
        _ hjc d e.wb_right (auto hq₀.congr) (md.trans m₀)
      refine ⟨d', _, e₀ ;; .ifLtN_false (by rw [hq₀.σb, hq₀.one]; omega)
        (.ifLtN_true (by rw [hq₀.K, t₀]; omega) (e ;; e')), by omega, b', ?_, ?_⟩
      all_goals grind [FoundC]
    · refine ⟨c₀, _, e₀ ;; .ifLtN_false (by rw [hq₀.σb, hq₀.one]; omega)
        (.ifLtN_false (by rw [hq₀.K, t₀]; omega) (.skip w₀)), by omega,
        by omega, ?_, ?_⟩
      all_goals grind [FoundC]
