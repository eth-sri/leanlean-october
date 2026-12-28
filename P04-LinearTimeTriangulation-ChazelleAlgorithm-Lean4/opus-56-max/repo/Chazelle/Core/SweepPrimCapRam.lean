module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepPrimCap

/-!
# Sweep RAM primitives (WP-D2), part 15: `capPrim` (the cap data, for WP-F)

Registers: slots `50130` (`u`), `50133` (`v`), `50136` (`w`); comparison bits `50141 … 50152`
(`cmp4` of `u`/`v`, `w`/`v`, `u`/`w`); `near` in `50153`, `far` in `50156`, its height code in
`50159`; orientation bits `50160`, `50161`; formulas at `50162` (extremum), `50170` (nearer arm
`u`), `50182` (cap direction `+1`).  Outputs `50210 … 50213` (`CapOut`).
-/

namespace Chazelle.Core.SweepPrim

open Machine Machine.Stmt Programs SignK NFLoc

@[expose] public section

/-! ## The program -/

variable {P : Polygon} {W k r : ℕ} {H : Host} {C : Chain}

/-- The host points of `u, v, w`. -/
def capLoad : Stmt :=
  .instr (.subN 50120 50201 50032) ;; cvLoad 50130 ;;
    .instr (.copyN 50120 50201) ;; cvLoad 50133 ;;
      .instr (.addN 50120 50201 50032) ;; cvLoad 50136

/-- The height comparisons. -/
def capBits : Stmt :=
  cmp4 50130 50133 50141 ;; cmp4 50136 50133 50145 ;; cmp4 50130 50136 50149

/-- `v` below both neighbours. -/
def fBelow : BF := .and (.var 50142) (.var 50146)
/-- `v` above both neighbours. -/
def fAbove : BF := .and (.var 50141) (.var 50145)
/-- A local extremum. -/
def fExt : BF := .or fBelow fAbove
/-- The nearer arm is `u`. -/
def fNearU : BF := .or (.and fBelow (.var 50149)) (.and fAbove (.var 50150))
/-- The cap direction is `+1`. -/
def fPos : BF :=
  .not (.or (.and fBelow (.var 50160)) (.and fAbove (.and (.not (.var 50160)) (.not (.var 50161)))))

/-- Select `near` and `far`. -/
def capSel : Stmt :=
  .ifLtN 50170 50032
    (block (copies [(50153, 50136), (50154, 50137), (50155, 50138), (50156, 50130),
      (50157, 50131), (50158, 50132)]))
    (block (copies [(50153, 50130), (50154, 50131), (50155, 50132), (50156, 50136),
      (50157, 50137), (50158, 50138)]))

/-- The height code of `near`. -/
def capCode : Stmt :=
  .ifLtN 50153 50032 (.instr (.copyN 50159 50154)) (.instr (.copyN 50159 50155)) ;;
    .instr (.addN 50159 50159 50032)

/-- The orientation of `v`, `far`, `near`. -/
def capDet : Stmt := kbit 50133 50156 50153 2 50160 ;; kbit 50133 50156 50153 3 50161

/-- The outputs. -/
def capOutS : Stmt := block [.copyN 50210 50162, .copyN 50211 50170, .copyN 50212 50159,
  .copyN 50213 50182]

/-- The core. -/
def capCore : Stmt :=
  capLoad ;; capBits ;; fExt.compile 50162 ;; fNearU.compile 50170 ;;
    capSel ;; capCode ;; capDet ;; fPos.compile 50182 ;; capOutS

/-- **The primitive `capPrim`.** -/
def capPrim : Stmt := pHead ;; capCore

theorem wr_capPrim : wr Bprim capPrim = true := by decide

/-! ## The contract -/

/-- The input condition: an index with two neighbours on the chain. -/
def CapIn (_ : Polygon) (_ : ℕ) (C : Chain) (c : Config) : Prop :=
  1 ≤ c.nreg 50201 ∧ c.nreg 50201 + 1 ≤ C.m

/-- The output condition. -/
def CapOut (P : Polygon) (C : Chain) (c c' : Config) : Prop :=
  let k := c.nreg 50201
  let u := C.vertex (k - 1)
  let v := C.vertex k
  let w := C.vertex (k + 1)
  let nearU := |u.2 - v.2| < |w.2 - v.2|
  let near := if nearU then u else w
  let far := if nearU then w else u
  BitIs c' 50210 (0 < (u.2 - v.2) * (w.2 - v.2)) ∧
    (0 < (u.2 - v.2) * (w.2 - v.2) → BitIs c' 50211 nearU) ∧
    1 ≤ c'.nreg 50212 ∧ c'.nreg 50212 ≤ P.n ∧
    (0 < (u.2 - v.2) * (w.2 - v.2) → (P.sheared.vtx (c'.nreg 50212 - 1)).2 = near.2) ∧
    (0 < (u.2 - v.2) * (w.2 - v.2) → u.2 ≠ w.2 →
      BitIs c' 50213 (¬ near.1 < (Geometry.lerp v far ((near.2 - v.2) / (far.2 - v.2))).1))

/-! ## Real arithmetic of the tests -/

theorem ext_iff' (u v w : ℝ) : 0 < (u - v) * (w - v) ↔ (v < u ∧ v < w) ∨ (u < v ∧ w < v) := by
  constructor
  · intro h
    rcases lt_trichotomy u v with h1 | h1 | h1
    · right; refine ⟨h1, ?_⟩; by_contra h2; nlinarith
    · subst h1; grind
    · left; refine ⟨h1, ?_⟩; by_contra h2; nlinarith
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> nlinarith

theorem nearU_iff' {u v w : ℝ} (h : (v < u ∧ v < w) ∨ (u < v ∧ w < v)) :
    |u - v| < |w - v| ↔ ((v < u ∧ v < w) ∧ u < w) ∨ ((u < v ∧ w < v) ∧ w < u) := by
  grind

/-! ## Execution -/

/-- The host points of `u, v, w`. -/
theorem capLoad_exec (c : Config)
    (hE : CEnv P W H C c) (h201 : c.nreg 50201 = k) (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ C.m) :
    runs P W capLoad c (81 * H.length + 63) c', CEnv P W H C c' ∧
      (agreesOn r c' c, 50200 ≤ r) ∧
      ∃ su sv sw, c'.SymPtIn 50130 su ∧ c'.SymPtIn 50133 sv ∧ c'.SymPtIn 50136 sw ∧
        su.Lt P.n ∧ sv.Lt P.n ∧ sw.Lt P.n ∧ su.eval P.sheared = C.vertex (k - 1) ∧
        sv.eval P.sheared = C.vertex k ∧ sw.eval P.sheared = C.vertex (k + 1) := by
  have e₁ := Exec.subN (P := P) hE.wb 50120 50201 50032
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, hE₂, su, iu, lu⟩ := cvLoad_exec _ (hE.step e₁ (by decide)) (k := k - 1)
    (by simp [h201, hE.r32]) (by omega) (dst := 50130) (by norm_num)
  have e₃ := Exec.copyN (P := P) e₂.wb_right 50120 50201
  obtain ⟨c₄, k₄, e₄, hk₄, f₄, hE₄, sv, iv, lv⟩ := cvLoad_exec _ (hE₂.step e₃ (by decide)) (k := k)
    (by grind) (by omega)
    (dst := 50133) (by norm_num)
  have r₄ : agreesOn r c₄ c, 50200 ≤ r := by grind
  have e₅ := Exec.addN (P := P) e₄.wb_right 50120 50201 50032
    (by rwd [r₄, h201, hE₄.r32]; have := hE₄.NW; have := C.m_lt;
        have := hE₄.n_eq; omega)
  obtain ⟨c₆, k₆, e₆, hk₆, f₆, hE₆⟩ := cvLoad_exec _ (hE₄.step e₅ (by decide))
    (by simp only [upd_same]; rwd [r₄, h201, hE₄.r32])
    (by omega) (dst := 50136) (by norm_num)
  have iu₆ := symPtIn_keep (symPtIn_of_eq (symPtIn_keep (symPtIn_of_eq iu (by grind)) f₄ (by grind)) (by grind)) f₆ (by grind)
  have iv₆ := symPtIn_keep (symPtIn_of_eq iv (by grind)) f₆ (by grind)
  have ex : Exec P W capLoad c c₆ (1 + (k₂ + (1 + (k₄ + (1 + k₆))))) :=
    e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆
  grind

theorem BitIs.decEq {c : Config} {p : Prop} [Decidable p] (h : BitIs c r p) :
    decide (c.nreg r = 1) = decide p := by
  by_cases hp : p
  · rw [decide_eq_true hp]; exact decide_eq_true (h.2.2 hp)
  · rw [decide_eq_false hp]; exact decide_eq_false fun h' => hp (h.2.1 h')

set_option hygiene false

local macro "cases_sn" : tactic => `(tactic| (
    cases sn with
    | vtx i => simp only [shv, SymPt.Lt] at lsn ⊢; omega
    | onEdge e h => simp only [shv, SymPt.Lt] at lsn ⊢; omega))

local macro "have_hselE" : tactic => `(tactic| (
    have hselE : sel ↔ |U.2 - V.2| < |X.2 - V.2| := (nearU_iff' ((ext_iff' _ _ _).1 hext)).symm))

set_option maxHeartbeats 8000000 in
/-- The tests after the loads. -/
theorem capTail_exec (c : Config)
    (hE : CEnv P W H C c) {su sv sw : SymPt} (iu : c.SymPtIn 50130 su) (iv : c.SymPtIn 50133 sv)
    (iw : c.SymPtIn 50136 sw) (lu : su.Lt P.n) (lv : sv.Lt P.n) (lw : sw.Lt P.n) :
    ∃ c' k', Exec P W (capBits ;; fExt.compile 50162 ;; fNearU.compile 50170 ;;
        capSel ;; capCode ;; capDet ;; fPos.compile 50182 ;; capOutS) c c' k' ∧
      k' ≤ 4000 ∧
      let U := su.eval P.sheared
      let V := sv.eval P.sheared
      let X := sw.eval P.sheared
      let nearU := |U.2 - V.2| < |X.2 - V.2|
      let near := if nearU then U else X
      let far := if nearU then X else U
      BitIs c' 50210 (0 < (U.2 - V.2) * (X.2 - V.2)) ∧
        (0 < (U.2 - V.2) * (X.2 - V.2) → BitIs c' 50211 nearU) ∧
        1 ≤ c'.nreg 50212 ∧ c'.nreg 50212 ≤ P.n ∧
        (0 < (U.2 - V.2) * (X.2 - V.2) → (P.sheared.vtx (c'.nreg 50212 - 1)).2 = near.2) ∧
        (0 < (U.2 - V.2) * (X.2 - V.2) → U.2 ≠ X.2 →
          BitIs c' 50213 (¬ near.1 < (Geometry.lerp V far ((near.2 - V.2) / (far.2 - V.2))).1)) := by
  have hG := hE.hG
  have hW := hE.hW
  have hW2 : 2 ≤ W := by omega
  -- the comparison bits
  obtain ⟨c₁, k₁, e₁, hk₁, f₁, a1, a2, -⟩ := cmp4_exec (base := 50141) hG hW c hE.wb
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) lu lv iu iv
  have iv₁ := symPtIn_keep iv f₁ (by grind)
  have iw₁ := symPtIn_keep iw f₁ (by grind)
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, a5, a6, -⟩ := cmp4_exec (base := 50145) hG hW c₁ e₁.wb_right
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) lw lv iw₁ iv₁
  have iu₂ := symPtIn_keep (symPtIn_keep iu f₁ (by grind)) f₂ (by grind)
  have iw₂ := symPtIn_keep iw₁ f₂ (by grind)
  obtain ⟨c₃, k₃, e₃, hk₃, f₃, a9, a10, -⟩ := cmp4_exec (base := 50149) hG hW c₂ e₂.wb_right
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) lu lw iu₂ iw₂
  have b41 := (a1.keep f₂ (by decide)).keep f₃ (by decide)
  have b42 := (a2.keep f₂ (by decide)).keep f₃ (by decide)
  have b45 := a5.keep f₃ (by decide)
  have b46 := a6.keep f₃ (by decide)
  have b49 := a9
  have b50 := a10
  simp only [Ys] at b41 b42 b45 b46 b49 b50
  dsimp only
  generalize hU : su.eval P.sheared = U at b41 b42 b45 b46 b49 b50 ⊢
  generalize hV : sv.eval P.sheared = V at b41 b42 b45 b46 b49 b50 ⊢
  generalize hX : sw.eval P.sheared = X at b41 b42 b45 b46 b49 b50 ⊢
  -- the extremum
  have vars : ∀ r, r ∈ [50141, 50142, 50145, 50146, 50149, 50150] → c₃.nreg r ≤ 1 := by
    intro r hr
    simp_mem_cons_5
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [b41.1, b42.1, b45.1, b46.1, b49.1, b50.1]
  obtain ⟨c₄, k₄, e₄, hk₄, v₄, f₄⟩ := BF.compile_exec (P := P) hW2 fExt 50162 c₃ e₃.wb_right
    (by simp only [fExt, fBelow, fAbove, BF.VarsOK]
        grind)
  have k34 : agreesOn r c₄ c₃, r < 50162 := by grind
  obtain ⟨c₅, k₅, e₅, hk₅, v₅, f₅⟩ := BF.compile_exec (P := P) hW2 fNearU 50170 c₄ e₄.wb_right
    (by simp only [fNearU, fBelow, fAbove, BF.VarsOK]
        grind)
  have k45 : agreesOn r c₅ c₄, r < 50170 := by grind
  have k35 : agreesOn r c₅ c₃, r < 50162 := by grind
  have extE : fExt.eval (fun r => decide (c₃.nreg r = 1)) =
      decide ((V.2 < U.2 ∧ V.2 < X.2) ∨ (U.2 < V.2 ∧ X.2 < V.2)) := by
    simp only [fExt, fBelow, fAbove, BF.eval, b41.decEq, b42.decEq, b45.decEq, b46.decEq]
    grind
  have nearE : fNearU.eval (fun r => decide (c₄.nreg r = 1)) =
      decide (((V.2 < U.2 ∧ V.2 < X.2) ∧ U.2 < X.2) ∨ ((U.2 < V.2 ∧ X.2 < V.2) ∧ X.2 < U.2)) := by
    have e : ∀ r, r < 50162 → decide (c₄.nreg r = 1) = decide (c₃.nreg r = 1) := by grind
    simp only [fNearU, fBelow, fAbove, BF.eval, e _ (show 50141 < 50162 by norm_num),
      e _ (show 50142 < 50162 by norm_num), e _ (show 50145 < 50162 by norm_num),
      e _ (show 50146 < 50162 by norm_num), e _ (show 50149 < 50162 by norm_num),
      e _ (show 50150 < 50162 by norm_num), b41.decEq, b42.decEq, b45.decEq, b46.decEq,
      b49.decEq, b50.decEq]
    simp only [Bool.decide_and, Bool.decide_or]
  have ext_bit : BitIs c₅ 50162 (0 < (U.2 - V.2) * (X.2 - V.2)) := by
    grind [BitIs, ext_iff']
  have near_bit : BitIs c₅ 50170
      (((V.2 < U.2 ∧ V.2 < X.2) ∧ U.2 < X.2) ∨ ((U.2 < V.2 ∧ X.2 < V.2) ∧ X.2 < U.2)) := by
    refine BitIs.of_bf v₅ ?_
    grind
  -- the environment so far
  have hE₅ :=
    ((((hE.frame f₁ e₁.wb_right (by decide)).frame f₂ e₂.wb_right (by decide)).frame f₃
      e₃.wb_right (by decide)).frame f₄ e₄.wb_right (by decide)).frame f₅ e₅.wb_right (by decide)
  have iu₅ : c₅.SymPtIn 50130 su := symPtIn_of_eq (symPtIn_keep iu₂ f₃ (by grind)) (by grind)
  have iv₅ : c₅.SymPtIn 50133 sv := symPtIn_of_eq (symPtIn_keep (symPtIn_keep iv₁ f₂ (by grind)) f₃ (by grind)) (by grind)
  have iw₅ : c₅.SymPtIn 50136 sw := symPtIn_of_eq (symPtIn_keep iw₂ f₃ (by grind)) (by grind)
  -- the selection
  set sel := ((V.2 < U.2 ∧ V.2 < X.2) ∧ U.2 < X.2) ∨ ((U.2 < V.2 ∧ X.2 < V.2) ∧ X.2 < U.2)
    with hsel
  obtain ⟨c₆, k₆, e₆, hk₆, sn, sf, isn, isf, hsn, r₆, m₆, -⟩ : runs P W capSel c₅ 8 c₆,
    ∃ sn sf : SymPt, c₆.SymPtIn 50153 sn ∧
        c₆.SymPtIn 50156 sf ∧ (sn, sf) = (if sel then (su, sw) else (sw, su)) ∧
        (agreesOn r c₆ c₅, (r < 50153 ∨ 50158 < r)) ∧ c₆.nmem = c₅.nmem ∧
        sameRest c₆ c₅ := by
    have h32 := hE₅.r32
    have cp := fun (l : List (ℕ × ℕ)) => copies_exec (P := P) l c₅ e₅.wb_right
    by_cases hs : sel
    · have h1 := near_bit.2.2 hs
      obtain ⟨c₆, e, h3, h3', hrr, hm, hrm, ho⟩ := cp [(50153, 50130), (50154, 50131),
        (50155, 50132), (50156, 50136), (50157, 50137), (50158, 50138)] (by decide) (by decide)
      refine ⟨c₆, _, .ifLtN_false (by omega) e, by simp, su, sw, symPtIn_copy iu₅ (h3 (50153, 50130) (by simp)) (h3 (50154, 50131) (by simp))
          (h3 (50155, 50132) (by simp)), symPtIn_copy iw₅ (h3 (50156, 50136) (by simp)) (h3 (50157, 50137) (by simp))
          (h3 (50158, 50138) (by simp)),
        by grind, fun r hr => h3' r (by simp; omega), hm, hrr, hrm, ho⟩
    · have h0 : c₅.nreg 50170 = 0 := by
        grind
      obtain ⟨c₆, e, h3, h3', hrr, hm, hrm, ho⟩ := cp [(50153, 50136), (50154, 50137),
        (50155, 50138), (50156, 50130), (50157, 50131), (50158, 50132)] (by decide) (by decide)
      refine ⟨c₆, _, .ifLtN_true (by omega) e, by simp, sw, su, symPtIn_copy iw₅ (h3 (50153, 50136) (by simp)) (h3 (50154, 50137) (by simp))
          (h3 (50155, 50138) (by simp)), symPtIn_copy iu₅ (h3 (50156, 50130) (by simp)) (h3 (50157, 50131) (by simp))
          (h3 (50158, 50132) (by simp)),
        by simp [hs], fun r hr => h3' r (by simp; omega), hm, hrr, hrm, ho⟩
  have lsn : sn.Lt P.n := by
    grind
  have lsf : sf.Lt P.n := by
    grind
  -- the height code
  obtain ⟨c₇, k₇, e₇, hk₇, v59, r₇, m₇, -⟩ : runs P W capCode c₆ 4 c₇,
    c₇.nreg 50159 = shv sn + 1 ∧ keeps c₇ c₆ [50159] ∧
      c₇.nmem = c₆.nmem ∧ sameRest c₇ c₆ := by
    have h32 := (hE₅.keep e₆.wb_right m₆ fun r hr => r₆ r (by
        simp only [envRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; omega)).r32
    have hnW : shv sn + 1 ≤ W := by
      cases_sn
    cases sn with
    | vtx i =>
      obtain ⟨i0, i1⟩ := isn
      have e₁ := Exec.copyN (P := P) e₆.wb_right 50159 50154
      refine ⟨_, _, .ifLtN_true (by omega) e₁ ;; Exec.addN e₁.wb_right 50159 50159 50032 (by
          simp only [upd_same, upd_other _ _ _ (show 50032 ≠ 50159 by decide)]
          rw [i1, h32]; simp only [shv] at hnW; omega), by omega, ?_,
        by grind, rfl, rfl, rfl, rfl⟩
      grind [shv]
    | onEdge e h =>
      obtain ⟨i0, i1, i2⟩ := isn
      have e₁ := Exec.copyN (P := P) e₆.wb_right 50159 50155
      refine ⟨_, _, .ifLtN_false (by omega) e₁ ;; Exec.addN e₁.wb_right 50159 50159 50032 (by
          simp only [upd_same, upd_other _ _ _ (show 50032 ≠ 50159 by decide)]
          rw [i2, h32]; simp only [shv] at hnW; omega), by omega, ?_,
        by grind, rfl, rfl, rfl, rfl⟩
      grind [shv]
  have isn₇ : c₇.SymPtIn 50153 sn := symPtIn_of_eq isn (by grind)
  have isf₇ : c₇.SymPtIn 50156 sf := symPtIn_of_eq isf (by grind)
  have iv₇ : c₇.SymPtIn 50133 sv := symPtIn_of_eq iv₅ (by grind)
  -- the orientation bits
  obtain ⟨c₈, k₈, e₈, hk₈, f₈, d₈⟩ := kbit_exec (op := 2) (dst := 50160) hG hW c₇
    e₇.wb_right (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lv lsf lsn
    iv₇ isf₇ isn₇
  obtain ⟨c₉, k₉, e₉, hk₉⟩ := kbit_exec (op := 3) (dst := 50161) hG hW c₈
    e₈.wb_right (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lv lsf lsn
    (symPtIn_keep iv₇ f₈ (by grind)) (symPtIn_keep isf₇ f₈ (by grind)) (symPtIn_keep isn₇ f₈ (by grind))
  have b60 : BitIs c₉ 50160 (0 < det V (sf.eval P.sheared) (sn.eval P.sheared)) := by
    grind [SignTest, BitIs]
  have b61 : BitIs c₉ 50161 (det V (sf.eval P.sheared) (sn.eval P.sheared) = 0) := by
    grind [SignTest, BitIs]
  -- transport of the early bits to `c₉`
  have k59 : agreesOn r c₉ c₅, 50100 ≤ r → r < 50153 := by grind
  have g41 : BitIs c₉ 50141 (U.2 < V.2) := b41.of_eq (by grind)
  have g42 : BitIs c₉ 50142 (V.2 < U.2) := b42.of_eq (by grind)
  have g45 : BitIs c₉ 50145 (X.2 < V.2) := b45.of_eq (by grind)
  have g46 : BitIs c₉ 50146 (V.2 < X.2) := b46.of_eq (by grind)
  obtain ⟨c₁₀, k₁₀, e₁₀, hk₁₀, v₁₀, f₁₀⟩ := BF.compile_exec (P := P) hW2 fPos 50182 c₉ e₉.wb_right
    (by simp only [fPos, fBelow, fAbove, BF.VarsOK]
        grind)
  have k910 : agreesOn r c₁₀ c₉, r < 50182 := by grind
  set below := V.2 < U.2 ∧ V.2 < X.2 with hbelow
  set above := U.2 < V.2 ∧ X.2 < V.2 with habove
  set dt := det V (sf.eval P.sheared) (sn.eval P.sheared) with hdt
  have posE : fPos.eval (fun r => decide (c₉.nreg r = 1)) =
      decide (¬ ((below ∧ 0 < dt) ∨ (above ∧ ¬ 0 < dt ∧ ¬ dt = 0))) := by
    simp only [fPos, fBelow, fAbove, BF.eval, g41.decEq, g42.decEq, g45.decEq, g46.decEq,
      b60.decEq, b61.decEq]
    simp only [hbelow, habove, Bool.decide_and, Bool.decide_or, decide_not]
  obtain ⟨c₁₁, k₁₁, e₁₁, hk₁₁, q⟩ : runsEq P W capOutS c₁₀ 4 c₁₁,
    (c₁₁.nreg 50210 = c₁₀.nreg 50162 ∧ c₁₁.nreg 50211 = c₁₀.nreg 50170 ∧
        c₁₁.nreg 50212 = c₁₀.nreg 50159 ∧ c₁₁.nreg 50213 = c₁₀.nreg 50182) := by
    have hw := e₁₀.wb_right
    exec_block
    grind
  obtain ⟨q10, q11, q12, q13⟩ := q
  have hsz1 : fExt.size = 7 := rfl
  have hsz2 : fNearU.size = 11 := rfl
  have hsz3 : fPos.size = 16 := rfl
  -- values at the end
  have c59 : c₁₀.nreg 50159 = shv sn + 1 := by
    grind
  have hsnE : sn = if sel then su else sw := by
    grind
  have hsfE : sf = if sel then sw else su := by
    have := congrArg Prod.snd hsn; simp only at this; rw [this]; split_ifs <;> rfl
  refine ⟨c₁₁, _, (e₁ ;; e₂ ;; e₃) ;; e₄ ;; e₅ ;; e₆ ;; e₇ ;; (e₈ ;; e₉) ;;
        e₁₀ ;; e₁₁, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · grind [BitIs]
  · intro hext
    grind [BitIs, nearU_iff']
  · omega
  · rw [q12, c59]
    cases_sn
  · intro hext
    have_hselE
    rw [q12, c59, Nat.add_sub_cancel, ← eval_snd_shv, hsnE]
    by_cases hs : sel
    · grind
    · rw [ite_eq_right hs, ite_eq_right fun h => hs (hselE.2 h), hX]
  · intro hext hUX
    have_hselE
    refine ((BitIs.of_bf v₁₀
          (by rw [posE, decide_eq_true_iff])).of_eq (by omega)).congr ?_
    have hext' := (ext_iff' _ _ _).1 hext
    by_cases hs : sel
    · simp only [ite_eq_left (hselE.1 hs)]
      rw [hdt, hsnE, hsfE, ite_eq_left hs, ite_eq_left hs, hU, hX, capx_iff V X U (by grind)]
      grind
    · have hn : ¬ |U.2 - V.2| < |X.2 - V.2| := fun h => hs (hselE.2 h)
      simp only [ite_eq_right hn]
      rw [hdt, hsnE, hsfE, ite_eq_right hs, ite_eq_right hs, hU, hX, capx_iff V U X (by grind)]
      grind

/-- **Contract of `capPrim`** (at most `10100` steps). -/
theorem capPrim_meets : Meets capPrim primBands (PrimPre CapIn) (PrimPost CapOut)
    (fun _ _ => 10100) := by
  refine prim_meets (by grind) wr_capPrim ?_
  intro P W H C c₀ c _hC hE ⟨hk1, hk2⟩ hinp
  obtain ⟨c₁, k₁, e₁, hk₁, hE₁, -, su, sv, sw, iu, iv, iw, lu, lv, lw, vu⟩ :=
    auto capLoad_exec c hE _ hk1 hk2
  obtain ⟨c₂, k₂, e₂, hk₂⟩ := auto capTail_exec c₁
  have hlen := hE.hlen
  refine ⟨c₂, _, e₁ ;; e₂, by omega, ?_⟩
  grind [CapOut]

/-! ## The height index of a chain vertex -/

/-- The core of `hvPrim`: the height index of the host point of chain vertex `50201`. -/
def hvCore : Stmt :=
  .instr (.copyN 50120 50201) ;; cvLoad 50130 ;;
    .ifLtN 50130 50032 (.instr (.copyN 50210 50131)) (.instr (.copyN 50210 50132))

/-- **The primitive `hvPrim`.** -/
def hvPrim : Stmt := pHead ;; hvCore

theorem wr_hvPrim : wr Bprim hvPrim = true := by decide

/-- The input condition of `hvPrim`. -/
def HvIn (_ : Polygon) (_ : ℕ) (C : Chain) (c : Config) : Prop := c.nreg 50201 ≤ C.m

/-- The output condition of `hvPrim`: a vertex of `Q` at the height of the chain vertex. -/
def HvOut (P : Polygon) (C : Chain) (c c' : Config) : Prop :=
  c'.nreg 50210 < P.n ∧ (P.sheared.vtx (c'.nreg 50210)).2 = (C.vertex (c.nreg 50201)).2

/-- **Contract of `hvPrim`** (at most `3000` steps). -/
theorem hvPrim_meets : Meets hvPrim primBands (PrimPre HvIn) (PrimPost HvOut)
    (fun _ _ => 3000) := by
  refine prim_meets (by grind) wr_hvPrim ?_
  intro P W H C c₀ c _hC hE hk hinp
  have e₁ := Exec.copyN (P := P) hE.wb 50120 50201
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, hE₂, sp, isp, lsp, vsp⟩ := auto cvLoad_exec _ (auto hE.step)
    _ hk (dst := 50130)
  have h32 := hE₂.r32
  have hlen := hE.hlen
  have key : ∀ c₃ v, c₃.nreg 50210 = v → v = shv sp →
      HvOut P C c₀ c₃ := fun c₃ v h1 h2 => by
    refine ⟨by rw [h1, h2]; cases sp <;> simp only [shv, SymPt.Lt] at lsp ⊢ <;> omega, ?_⟩
    rw [h1, h2, ← eval_snd_shv, vsp]
  cases sp with
  | vtx i =>
    obtain ⟨i0, i1⟩ := isp
    exact ⟨_, _, e₁ ;; e₂ ;; auto .ifLtN_true _ (Exec.copyN e₂.wb_right 50210 50131), by omega,
      key _ (c₂.nreg 50131) (by simp) (by simp [i1, shv])⟩
  | onEdge e h =>
    obtain ⟨i0, i1, i2⟩ := isp
    exact ⟨_, _, e₁ ;; e₂ ;; auto .ifLtN_false _ (Exec.copyN e₂.wb_right 50210 50132), by omega,
      key _ (c₂.nreg 50132) (by simp) (by simp [i2, shv])⟩
