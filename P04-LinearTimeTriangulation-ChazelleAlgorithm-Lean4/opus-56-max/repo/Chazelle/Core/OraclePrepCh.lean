module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OraclePrepChCmp

/-!
# Lemma 3.6 (WP-H), preprocessing part 27: the chord table

`chSortS`: the chord records `0 … K - 1` sorted by `ChLe` (`chCmp`); the base of the sorted table
in `60120` (`chSort_exec`).
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK

@[expose] public section

variable {P : Polygon} {C : Chain} {i j W A₀ : ℕ}

theorem chLe_refl (P : Polygon) (C : Chain) (V : QV) (m : ℕ → ℕ) (a : ℕ) : ChLe P C V m a a :=
  auto Or.inr

theorem chLe_congr {V : QV} {m m' : ℕ → ℕ}
    (h : ∀ x, x = i ∨ x = j → m (V.CB + 5 * x) = m' (V.CB + 5 * x) ∧
      m (V.CB + 5 * x + 1) = m' (V.CB + 5 * x + 1)) :
    ChLe P C V m i j ↔ ChLe P C V m' i j := by
  grind [ChLe, chL, chH]

/-- **The chord table.** -/
def chSortS : Stmt :=
  block [.copyN 60006 120039, .copyN 116000 120043, .copyN 116001 120039] ;;
    itemS ;; .instr (.copyN 30004 60006) ;;
      SortR.sortStmt chCmp ;; .instr (.copyN 60120 30005)

/-- The bands of the chord table. -/
def chBands : Finset ℕ := {bSort, bSign, bDecomp, bOPrep, bOQuery}

attribute [grind =] chBands

set_option maxHeartbeats 4000000 in
theorem chSort_exec (hG : P.GoodEnv) (hW : 8 * P.n + 32 ≤ W)
    {c : Config} (hw : WordsBounded W c) (hv : QVOK P C c.qvOf)
    (hq : QConst P c.qvOf c) (hAl : c.nreg 9999 = A₀)
    (hrec : ∀ i, i < c.qvOf.K → c.qvOf.CB + 5 * i + 2 ≤ A₀)
    (hh : ∀ i, i < c.qvOf.K → c.nmem (c.qvOf.CB + 5 * i) < P.n)
    (htv : c.qvOf.tv < P.n) (hn : 0 < P.n)
    (hroom : A₀ + c.qvOf.K + SortR.sortCost 500 c.qvOf.K ≤ W) :
    runs P W chSortS c (7 * c.qvOf.K + SortR.sortCost 500 c.qvOf.K + 20) c',
      FrameN chBands c c' ∧ A₀ + c.qvOf.K ≤ c'.nreg ALLOC ∧
      c'.nreg ALLOC ≤ A₀ + c.qvOf.K + SortR.sortCost 500 c.qvOf.K ∧
      (agreesOn r c' c, bandOf r = 6 → r ≠ 60006 → r ≠ 60016 → r ≠ 60017 → r ≠ 60020 → r ≠ 60120) ∧
      (agreesOn r c' c, 120010 ≤ r → r ≤ 120049) ∧
      A₀ + c.qvOf.K ≤ c'.nreg 60120 ∧ c'.nreg 60120 + c.qvOf.K ≤ c'.nreg ALLOC ∧
      (∀ q, q < c.qvOf.K → c'.nmem (c'.nreg 60120 + q) < c.qvOf.K) ∧
      (∀ q q', q < c.qvOf.K → q' < c.qvOf.K →
        c'.nmem (c'.nreg 60120 + q) = c'.nmem (c'.nreg 60120 + q') → q = q') ∧
      (∀ q q', q ≤ q' → q' < c.qvOf.K →
        ChLe P C c.qvOf c.nmem (c'.nmem (c'.nreg 60120 + q)) (c'.nmem (c'.nreg 60120 + q'))) := by
  have_hAL
  set V := c.qvOf with hV
  set K := V.K with hKdef
  have hK : c.nreg 120039 = K := rfl
  have hCB : c.nreg 120043 = V.CB := rfl
  -- 1. the inputs
  obtain ⟨c₁, k₁, e₁, hk₁, F₁, a6⟩ : runsEq P W (block [.copyN 60006 120039, .copyN 116000 120043, .copyN 116001 120039]) c 3 c₁,
    FrameB (fun r => decide (r = 60006 ∨ r = 116000 ∨ r = 116001)) c c₁ ∧
      c₁.nreg 60006 = K ∧ c₁.nreg 116000 = V.CB ∧ c₁.nreg 116001 = K := by
    suffices H : ∃ c₁ k₁, Exec P W (block [.copyN 60006 120039, .copyN 116000 120043,
        .copyN 116001 120039]) c c₁ k₁ ∧ k₁ = 3 ∧
        c₁.nreg 60006 = K ∧ c₁.nreg 116000 = V.CB ∧ c₁.nreg 116001 = K by
      obtain ⟨c₁, k₁, ex, hk, a, b, d⟩ := H
      exact ⟨c₁, k₁, ex, hk, auto exec_frameB, a, b, d⟩
    exec_block
    grind
  have h1 := hq.one
  -- 2. the items
  obtain ⟨c₂, k₂, e₂, hk₂, n₂, m₂, rr₂, rm₂, o₂⟩ : runsEq P W (block [.copyN 30003 9999, .addN 9999 9999 60006]) c₁ 2 c₂,
    c₂.nreg = upd (upd c₁.nreg 30003 A₀) 9999 (A₀ + K) ∧ c₂.nmem = c₁.nmem ∧
      sameRest c₂ c₁ := by
    have w₁ := e₁.wb_right
    have a9 : c₁.nreg 9999 = A₀ := by grind
    exec_block
    all_goals grind
  have b30 : c₂.nreg 30003 = A₀ := by rw [n₂]; config_simp
  have b6 : c₂.nreg 60006 = K := by rw [n₂]; grind
  obtain ⟨c₃, k₃, e₃, hk₃, r₃, rr₃, mm₃, rm₃, o₃, -⟩ := scatS_exec
    (ri := 60020) (r1 := 120011)
    (B := fun r => decide (r = 60016 ∨ r = 60017)) (by decide) (by decide) (by decide) (by decide)
    (by decide) (JK c₂ (fun r => decide (r = 30003)) A₀) A₀
    (by grind [JK]) (κ := 2) (fun i => A₀ + i) (fun i => i) (by omega)
    (fun i d hi hJ hwd hri => by
      have g30 : d.nreg 30003 = A₀ := by rwd [hJ.1, b30]
      obtain_d
      exact ⟨d', k, e, by omega, auto exec_frameB, v1, v2⟩)
    e₂.wb_right (JK.refl _ _ _) b6 (by rw [n₂]; grind) (by omega)
  have_R₃
  -- 3. the count of the sort
  have e₄ := Exec.copyN (P := P) e₃.wb_right 30004 60006
  set c₄ := { c₃ with nreg := upd c₃.nreg 30004 (c₃.nreg 60006) } with hc₄
  have R₄ : keeps c₄ c₃ [30004] := by grind
  have hm₄ : c₄.nmem = c₃.nmem := rfl
  have g9 : c₄.nreg 9999 = A₀ + K := by
    rwd [R₄, R₃, n₂]; config_simp
  have g30 : c₄.nreg 30003 = A₀ := by
    grind
  have g304 : c₄.nreg 30004 = K := by
    grind
  have hmem₄ : sameBelow A₀ c₄.nmem c.nmem := fun a ha => by
    rw [hm₄, mm₃, auto scat_below _ ha, m₂, F₁.2.2.1]
  -- 4. the sort
  obtain ⟨c₅, k₅, e₅, hk₅, J₅, F₅, s₁, s₂, L', hseg, hperm, hpw⟩ := SortR.sortStmt_exec (chCmp_ok hG hW hv hq (m₀ := c₄.nmem) (A₀ := A₀ + K) (K := K)
      (by grind) (by omega)
      (by grind) htv hn) (by decide)
    (fun a b d h h' => auto chLeB_trans) (chLeB_total _ _ _ _ _)
    e₄.wb_right ⟨by rwd [R₄, R₃, n₂]; grind,
        by rwd [R₄, R₃, n₂]; grind,
        fun r a b => by
        rwd [R₄, R₃, n₂]
        grind, by omega⟩ (by rw [hAL, g9]; exact chCJ_stable _ _ _ _) (List.range K) (by
      rw [g30, List.length_range, hm₄, mm₃]
      unfold SortL.seg
      apply_ext_getElem
      exact auto scat_at)
    (by grind) (by grind)
    (by grind)
  rw [List.length_range] at hseg s₂ hk₅
  rw [hAL, g9] at s₁
  -- 5. the base of the table
  have e₆ := Exec.copyN (P := P) e₅.wb_right 60120 30005
  set c₆ := { c₅ with nreg := upd c₅.nreg 60120 (c₅.nreg 30005) } with hc₆
  have v120 : c₆.nreg 60120 = c₅.nreg 30005 := by grind
  have hsd : ∀ t, t < K → c₆.nmem (c₆.nreg 60120 + t) = L'.getD t 0 := fun t ht => by
    rw [show c₆.nmem = c₅.nmem from rfl, v120, ← hseg, SortL.seg_getD t ht]
  have hL'len : L'.length = K := by grind [SortL.seg]
  have hmemL : ∀ t, t < K → L'.getD t 0 < K := fun t ht => by
    have : L'.getD t 0 ∈ L' := by grind
    grind
  have hF5 : agreesOn r c₅ c₄, bandOf r = 6 := fun r hr =>
    auto F₅.1 r (by simp [hr, bSort, bSign, bOPrep, bOQuery])
  have hsurj : ∀ i, i < K → ∃ t, t < K ∧ L'.getD t 0 = i := fun i hi => by
    have : i ∈ L' := by grind
    obtain ⟨t, ht⟩ := List.getElem_of_mem this
    exact ⟨t, by grind⟩
  have hlt' : ∀ t, t < K → c₆.nmem (c₆.nreg 60120 + t) < K := by grind
  refine ⟨c₆, _, e₁ ;; (e₂ ;; e₃) ;; e₄ ;; e₅ ;; e₆, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlt', fun q q' hq hq' e =>
    auto inj_of_surj hlt' fun i hi => by
      obtain ⟨t⟩ := hsurj i hi; grind, ?_⟩
  · omega
  · have hAl' : c.nreg ALLOC = A₀ := hAl
    have g9' : c₄.nreg ALLOC = A₀ + K := g9
    exact ((show FrameN chBands c c₄ by
        refine PF.frameN (B := fun r => decide (r = 9999) || decide (60001 ≤ r ∧ r ≤ 60020) ||
          decide (116000 ≤ r ∧ r ≤ 116001) || decide (30003 ≤ r ∧ r ≤ 30004))
          ⟨fun r hr => ?_, fun r hr => ?_, fun a ha => ?_, fun a ha => ?_, ?_⟩ (fun r hr => ?_) ?_
        · simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hr
          rwd [R₄, R₃, n₂]
          simp only [upd]; split_ifs <;> first | omega | exact F₁.1 r (by simp only [decide_eq_false_iff_not]; omega)
        · simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hr
          rw [rr₃ r (by simp only [decide_eq_false_iff_not]; omega), rr₂,
            F₁.2.1 r (by simp only [decide_eq_false_iff_not]; omega)]
        · grind
        · grind
        · rw [o₃, o₂, F₁.2.2.2.2]
        · simp_or_eq_true
          · exact Or.inr h
          · left; simp [chBands, bDecomp, bandOf]; omega
          · left; simp [chBands, bOPrep, bandOf]; omega
          · left; simp [chBands, bSort, bandOf]; omega
        · rwd [rr₃, rr₂, F₁.2.1]).trans (auto FrameN.mono (Frame.toN F₅))
      (by omega)).trans (Frame.toN (auto NFLoc.frame_of_frameB (exec_frameB e₆ (B := fun r => decide (r = 60120))
          (by decide)) _ 1))
      (by grind)
  · grind
  · grind
  · intro r hr a b d e f
    rw [hc₆]; config_simp
    rw [auto upd_other, hF5 r hr, auto R₄ r,
      auto R₃ r, n₂]
    grind
  · intro r a b
    rw [hc₆]; config_simp; rwd [upd_other]; exact J₅.2.2.1 r a b
  · omega
  · grind
  · intro q q' hqq hq'
    rwd [hsd, hsd q' hq']
    have hconv : ∀ i j, i < K → j < K →
        (ChLe P C V c₄.nmem i j ↔ ChLe P C V c.nmem i j) := fun i j hi hj =>
      chLe_congr fun x hx => by
        grind
    rcases eq_or_lt_of_le hqq with h | h
    · grind [chLe_refl]
    · have := auto List.pairwise_iff_getElem.1 hpw q q'
      grind
