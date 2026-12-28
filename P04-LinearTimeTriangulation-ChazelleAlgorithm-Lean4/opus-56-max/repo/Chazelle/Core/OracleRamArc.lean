module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OracleRamScan

/-!
# Lemma 3.6 (WP-H), RAM part 4: the scan of one arc

`arcScan` scans the arc record `j` (register `120080`) of the normal form: it reads the edges
`se`, `ee` of the ends of the arc (words `AB + 5 j + 1`, `AB + 5 j + 3`) and its spine position
`p` (word `POS + j`), computes the number `len + 1` of walk edges to scan
(`len = (p + 1 < A ? ee - se : ee + nW - se) + 2`, `nW = 2 m + 7`) and scans the walk edges
`(se + nW - 1 + k) mod nW`, `k ≤ len`, with `wstep`.

Registers written: those of `wstep` and `120070`, `120081 … 120088`.  Main result:
`arcScan_exec`.
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK OracleQ

@[expose] public section

variable {P : Polygon} {W se len ee p : ℕ} {C : Chain} {V : QV} {z : Point} {c₀ c : Config}
  {S : Set Point}

/-- Read the arc record and the spine position. -/
def arcHead : Stmt := block [.addN 120086 120080 120080, .addN 120086 120086 120086,
  .addN 120086 120086 120080, .addN 120086 120086 120044, .addN 120087 120086 120011,
  .loadN 120081 120087, .addN 120087 120087 120048, .loadN 120082 120087,
  .addN 120087 120031 120080, .loadN 120083 120087, .addN 120087 120083 120011]

/-- The number of scanned walk edges, minus three. -/
def arcLen : Stmt :=
  .ifLtN 120087 120030 (.instr (.subN 120084 120082 120081))
    (block [.addN 120084 120082 120020, .subN 120084 120084 120081])

/-- The first walk edge and the loop bound. -/
def arcInit : Stmt :=
  block [.addN 120084 120084 120048, .addN 120070 120081 120020, .subN 120070 120070 120011] ;;
    modSub 120070 120020 ;; block [.constN 120085 0, .addN 120088 120084 120011]

/-- One walk edge, then the next. -/
def arcBody : Stmt :=
  wstep ;; block [.addN 120085 120085 120011, .addN 120070 120070 120011] ;;
    .ifLtN 120070 120020 .skip (.instr (.constN 120070 0))

/-- **The scan of arc record `j`.** -/
def arcScan : Stmt := arcHead ;; arcLen ;; arcInit ;; .whileLtN 120085 120088 arcBody

/-- The registers written by `arcScan`. -/
def BA (r : ℕ) : Bool := BW r || decide (r = 120070) || decide (120081 ≤ r ∧ r ≤ 120088)

attribute [grind =] BA

theorem BA_const (r : ℕ) (h1 : 120010 ≤ r) (h2 : r ≤ 120049) : BA r = false := by
  grind

/-- The walk edges scanned for an arc starting on edge `se`. -/
def scanW (nW se k : ℕ) : ℕ := (se + nW - 1 + k) % nW

attribute [grind =] scanW

/-- The points scanned before step `t`. -/
def scanned (C : Chain) (nW se t : ℕ) : Set Point := {x | ∃ k, k < t ∧ x ∈ wseg C (scanW nW se k)}

theorem scanned_succ (C : Chain) (nW se t : ℕ) :
    scanned C nW se (t + 1) = scanned C nW se t ∪ wseg C (scanW nW se t) := by
  ext x
  grind [scanned]

/-- **The invariant of the loop of `arcScan`.** -/
structure AInv (P : Polygon) (W : ℕ) (C : Chain) (V : QV) (z : Point) (c₀ : Config) (S : Set Point)
    (se len : ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  q : QConst P V c
  b : BestOK P.n V.s V.m c
  t_le : c.nreg 120085 ≤ len + 1
  lim : c.nreg 120088 = len + 1
  w : c.nreg 120070 = scanW (2 * V.m + 7) se (c.nreg 120085)
  hit : Sweep.FirstHitOpt (S ∪ scanned C (2 * V.m + 7) se (c.nreg 120085)) z (sgnOf V.σb)
    (bestVal P.sheared V.s V.hz (sgnOf V.σb) z (bestOf c))
  fr : FrameB BA c₀ c

section
variable (hG : P.GoodEnv) (hW : 8 * P.n + 32 ≤ W) (hs : SemOK P C V z)
include hG hW hs

theorem arcBody_inv
    (h : AInv P W C V z c₀ S se len c)
    (ht : c.nreg 120085 < c.nreg 120088) :
    ∃ c' k, Exec P W arcBody c c' k ∧ AInv P W C V z c₀ S se len c' ∧ k ≤ 1130 ∧
      len + 1 - c'.nreg 120085 < len + 1 - c.nreg 120085 := by
  set t := c.nreg 120085 with ht_def
  obtain ⟨c₁, k₁, e₁, hk₁, f₁, hb₁, v₁⟩ := auto wstep_exec hG _ hs.hD hs.hv c h.wb h.q h.b
  have x85 : c₁.nreg 120085 = t := by grind
  have x70 : c₁.nreg 120070 = scanW (2 * V.m + 7) se t := (f₁.1 _ (by decide)).trans h.w
  have hq₁ := h.q.frame f₁ BW_const
  have hwn : scanW (2 * V.m + 7) se t < 2 * V.m + 7 := auto Nat.mod_lt
  obtain ⟨c₂, k₂, e₂, hk₂, v₂⟩ : runsEq P W (block [.addN 120085 120085 120011, .addN 120070 120070 120011]) c₁ 2 c₂,
    (c₂.nreg 120085 = t + 1 ∧ c₂.nreg 120070 = scanW (2 * V.m + 7) se t + 1 ∧
        keeps c₂ c₁ [120085, 120070] ∧ c₂.nmem = c₁.nmem ∧
        sameRest c₂ c₁) := by
    have w₁ := e₁.wb_right
    have hb1 : t + 1 ≤ W := by have := h.wb.1 120088; omega
    have hb2 : scanW (2 * V.m + 7) se t + 1 ≤ W := by
      have := h.wb.1 120020; rw [h.q.nW] at this; omega
    exec_block
    · rw [x85, hq₁.one]; omega
    · config_simp; rw [x70, hq₁.one]; omega
    · refine ⟨rfl, ?_, ?_, fun r h1 h2 => ?_, rfl, rfl, rfl, rfl⟩
      · config_simp; rw [x85, hq₁.one]
      · config_simp; rw [x70, hq₁.one]
      · upd_solve
  obtain ⟨v85, v70, r₂⟩ := v₂
  have hq₂ : QConst P V c₂ := auto hq₁.congr
  -- wrap around
  obtain ⟨c₃, k₃, e₃, hk₃, v₃, r₃, m₃⟩ : runs P W (.ifLtN 120070 120020 .skip (.instr (.constN 120070 0))) c₂ 3 c₃,
    c₃.nreg 120070 = scanW (2 * V.m + 7) se (t + 1) ∧
      keeps c₃ c₂ [120070] ∧ c₃.nmem = c₂.nmem ∧ sameRest c₃ c₂ := by
    have hsucc : scanW (2 * V.m + 7) se (t + 1) =
        (scanW (2 * V.m + 7) se t + 1) % (2 * V.m + 7) := by
      unfold scanW
      grind
    by_cases hlt : scanW (2 * V.m + 7) se t + 1 < 2 * V.m + 7
    · refine ⟨c₂, _, .ifLtN_true (by rw [v70, hq₂.nW]; omega) (.skip e₂.wb_right), by omega,
        ?_, by omega, rfl, rfl, rfl, rfl⟩
      rw [v70, hsucc, Nat.mod_eq_of_lt hlt]
    · refine ⟨_, _, .ifLtN_false (by rw [v70, hq₂.nW]; omega)
        (auto Exec.constN e₂.wb_right 120070 0), by omega, ?_, fun r hr => ?_, rfl, rfl,
        rfl, rfl⟩
      · config_simp
        rw [hsucc, show scanW (2 * V.m + 7) se t + 1 = 2 * V.m + 7 by omega, Nat.mod_self]
      · upd_solve
  refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, ⟨e₃.wb_right, auto hq₂.congr,
    ?_, ?_, ?_, ?_, ?_, h.fr.trans (auto (show FrameB BA c c₁ by
      grind).trans)⟩, by omega, ?_⟩
  · grind [BestOK]
  · grind [AInv.lim]
  · grind [AInv.lim]
  · grind
  · rwd [show bestOf c₃ = bestOf c₁ by
        grind [bestOf], v₁, r₃, v85, scanned_succ, ← Set.union_assoc, h.w]
    exact wupd_step hs h.hit _
  grind [AInv.lim]

/-- The number of scanned walk edges of an arc, minus one, as the program computes it. -/
def lenOf (A nW se ee p : ℕ) : ℕ := (if p + 1 < A then ee - se else ee + nW - se) + 2

attribute [grind =] lenOf

/-- **The scan of arc record `j`.** -/
theorem arcScan_exec
    (c : Config) (hw : WordsBounded W c)
    (hq : QConst P V c) (hb : BestOK P.n V.s V.m c)
    (hse : c.nmem (V.AB + 5 * c.nreg 120080 + 1) = se)
    (hee : c.nmem (V.AB + 5 * c.nreg 120080 + 3) = ee)
    (hp : c.nmem (V.POS + c.nreg 120080) = p) (hsen : se < 2 * V.m + 7)
    (heen : ee < 2 * V.m + 7) (hpA : p < V.A) (haddr : V.AB + 5 * c.nreg 120080 + 3 ≤ W)
    (hpos : V.POS + c.nreg 120080 ≤ W)
    (hS : Sweep.FirstHitOpt S z (sgnOf V.σb) (bestVal P.sheared V.s V.hz (sgnOf V.σb) z (bestOf c))) :
    runs P W arcScan c (1132 * (lenOf V.A (2 * V.m + 7) se ee p + 1) + 30) c',
      FrameB BA c c' ∧ BestOK P.n V.s V.m c' ∧
      Sweep.FirstHitOpt (S ∪ scanned C (2 * V.m + 7) se (lenOf V.A (2 * V.m + 7) se ee p + 1)) z
        (sgnOf V.σb) (bestVal P.sheared V.s V.hz (sgnOf V.σb) z (bestOf c')) := by
  have hv := hs.hv
  have_hmn
  have hVm := hv.m
  have hAW : V.A ≤ W := by have := hw.1 120030; rw [hq.A] at this; omega
  -- 1. the head
  obtain ⟨c₁, k₁, e₁, hk₁, v₁⟩ : runsEq P W arcHead c 11 c₁,
    (c₁.nreg 120081 = se ∧ c₁.nreg 120082 = ee ∧ c₁.nreg 120083 = p ∧
        c₁.nreg 120087 = p + 1 ∧
        keeps c₁ c [120081, 120082, 120083, 120086, 120087] ∧ c₁.nmem = c.nmem ∧ sameRest c₁ c) := by
    exec_block
    · omega
    · grind
    · grind
    · config_simp; rw [hq.AB]; omega
    · config_simp; rw [hq.AB, hq.one]; omega
    · config_simp; rw [hq.AB, hq.one, hq.two]; omega
    · config_simp; rw [hq.POS]; omega
    · config_simp; rw [hq.POS, hq.one]
      omega
    · refine ⟨rfl, ?_, ?_, ?_, ?_, fun r h1 h2 h3 h4 h5 => ?_, rfl, rfl, rfl, rfl⟩
      · config_simp; rw [hq.AB, hq.one, ← hse]; grind
      · config_simp; rw [hq.AB, hq.one, hq.two]
        grind
      · config_simp; rw [hq.POS]; omega
      · config_simp; rw [hq.POS, hq.one, hp]
      · upd_solve
  obtain ⟨x81, x82, -, x87, r₁, -⟩ := v₁
  have_hq₁
  have w₁ := e₁.wb_right
  -- 2. the length
  set L0 := (if p + 1 < V.A then ee - se else ee + (2 * V.m + 7) - se) with hL0
  obtain ⟨c₂, k₂, e₂, hk₂, v₂, r₂⟩ : runs P W arcLen c₁ 4 c₂,
    c₂.nreg 120084 = L0 ∧ keeps c₂ c₁ [120084] := by
    unfold arcLen
    by_cases hlt : p + 1 < V.A
    · refine ⟨_, _, .ifLtN_true (by rw [x87, hq₁.A]; omega) (auto Exec.subN), by omega,
        ?_, by grind⟩
      all_goals grind
    · obtain ⟨c₂, k₂, e₂, hk₂, v₂⟩ : runsEq P W (block [.addN 120084 120082 120020, .subN 120084 120084 120081]) c₁ 2 c₂,
      (c₂.nreg 120084 = ee + (2 * V.m + 7) - se ∧
            keeps c₂ c₁ [120084]) := by
        exec_block
        · rw [x82, hq₁.nW]; omega
        · refine_rfl
          · config_simp; rw [x82, hq₁.nW, x81]
          · upd_solve
      exact ⟨c₂, _, .ifLtN_false (by rw [x87, hq₁.A]; omega) e₂, by omega,
        by grind, v₂.2⟩
  have w₂ := e₂.wb_right
  have hq₂ : QConst P V c₂ := auto hq₁.congr
  have hL0le : L0 ≤ 2 * (2 * V.m + 7) := by grind
  -- 3. the initialisation
  obtain ⟨c₃, k₃, e₃, hk₃, v₃⟩ : runsEq P W (block [.addN 120084 120084 120048, .addN 120070 120081 120020, .subN 120070 120070 120011]) c₂ 3 c₃,
    (c₃.nreg 120084 = L0 + 2 ∧ c₃.nreg 120070 = se + (2 * V.m + 7) - 1 ∧
        keeps c₃ c₂ [120084, 120070]) := by
    exec_block
    · rw [v₂, hq₂.two]; omega
    · config_simp; rw [auto r₂, x81, hq₂.nW]; omega
    · refine ⟨rfl, ?_, ?_, fun r h1 h2 => ?_⟩
      · config_simp; rw [v₂, hq₂.two]
      · config_simp; rwd [r₂, x81, hq₂.nW, hq₂.one]
      · upd_solve
  obtain ⟨v84, v70, r₃⟩ := v₃
  have hq₃ : QConst P V c₃ := auto hq₂.congr
  obtain ⟨c₄, k₄, e₄, hk₄, v₄, r₄, -⟩ := auto modSub_exec (P := P) (r := 120070) (nr := 120020)
    _ c₃ e₃.wb_right (by rw [v70, hq₃.nW]; omega)
  rw [v70, hq₃.nW] at v₄
  have hq₄ : QConst P V c₄ := auto hq₃.congr
  obtain ⟨c₅, k₅, e₅, hk₅, v₅⟩ : runsEq P W (block [.constN 120085 0, .addN 120088 120084 120011]) c₄ 2 c₅,
    (c₅.nreg 120085 = 0 ∧ c₅.nreg 120088 = L0 + 2 + 1 ∧
        keeps c₅ c₄ [120085, 120088] ∧ c₅.nmem = c₄.nmem ∧
        sameRest c₅ c₄) := by
    have w₄ := e₄.wb_right
    exec_block
    · omega
    · config_simp; rw [auto r₄, v84, hq₄.one]; omega
    · refine ⟨rfl, by config_simp, ?_, fun r h1 h2 => ?_, rfl, rfl, rfl, rfl⟩
      · config_simp; rwd [r₄, v84, hq₄.one]
      · upd_solve
  obtain ⟨v85, v88, r₅, -⟩ := v₅
  have hlen : lenOf V.A (2 * V.m + 7) se ee p = L0 + 2 := rfl
  -- frames of the preparation
  have f₀' := auto exec_frameB (e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅) (B := fun r => decide (r = 120070) ||
    decide (120081 ≤ r ∧ r ≤ 120088))
  have f₀ : FrameB BA c c₅ := FrameB.mono f₀' fun r hr => by
    simp only [BA, Bool.or_eq_true, decide_eq_true_eq] at hr ⊢; tauto
  obtain ⟨c₆, k₆, e₆, I₆, hex, hk₆⟩ := Exec.whileLtN_bounded
    (AInv P W C V z c S se (L0 + 2)) (fun d => L0 + 2 + 1 - d.nreg 120085) 1130
    (fun _ h => h.wb)
    (fun d hd ht => by
      obtain ⟨d', k, e, I, hk, hi⟩ := arcBody_inv hG hW hs hd ht
      exact ⟨d', k, e, I, hk, hi⟩) (by
      refine ⟨e₅.wb_right, hq₄.congr fun r h1 h2 => auto r₅ r, ?_, by omega, v88,
        ?_, ?_, f₀⟩
      · unfold BestOK
        rwd [f₀'.1, f₀'.1, f₀'.1]
        exact hb
      · rwd [r₅, v₄, v85]; rfl
      · rw [show bestOf c₅ = bestOf c by
            unfold bestOf; rwd [f₀'.1, f₀'.1], v85, show scanned C (2 * V.m + 7) se 0 = ∅ by
            ext x; simp [scanned], Set.union_empty]; exact hS)
  refine ⟨c₆, _, e₁ ;; e₂ ;; (e₃ ;; e₄ ;; e₅) ;; e₆, ?_, I₆.fr, I₆.b, ?_⟩
  · omega
  · have := I₆.hit
    rw [show c₆.nreg 120085 = L0 + 2 + 1 by
        have := I₆.t_le; rw [I₆.lim] at hex; omega] at this
    exact this
