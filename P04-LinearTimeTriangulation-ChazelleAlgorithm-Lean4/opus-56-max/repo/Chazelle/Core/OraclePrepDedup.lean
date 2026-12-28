module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OraclePrepDedupMath

/-!
# Lemma 3.6 (WP-H), preprocessing part 16: sorting and deduplicating the raw pairs

`dS`: the handles are saved in band `bDecomp` (`60001 …`), an item array `0 … nZ - 1` is built,
sorted by the lexicographic order of the raw pairs (`SortR.sortStmt lexCmp`), and the pairs are
appended, without repetitions, to the chord arrays after the star chords (`dS_exec`).
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK
@[expose] public section

variable {P : Polygon} {W Sb Z1 Z2 n t CH1 CH2 nI A₀ : ℕ} {c : Config} {s P1 P2 : ℕ → ℕ}

/-- The dedup body: the pair at sorted position `t`, kept iff first or new. -/
def dBody : Stmt :=
  block [.addN 60015 60007 60010, .loadN 60015 60015, .addN 60016 60004 60015,
      .loadN 60012 60016, .addN 60016 60005 60015, .loadN 60013 60016] ;;
    .ifLtN 120012 60010
      (block [.subN 60015 60010 120011, .addN 60015 60007 60015, .loadN 60015 60015,
          .addN 60016 60004 60015, .loadN 60018 60016, .addN 60016 60005 60015,
          .loadN 60019 60016] ;;
        ifEq 60012 60018 (ifEq 60013 60019 (.instr (.constN 60011 0)) (.instr (.constN 60011 1)))
          (.instr (.constN 60011 1)))
      (.instr (.constN 60011 1))

/-- The registers written by `dBody`. -/
def BDB (r : ℕ) : Bool := decide (60011 ≤ r ∧ r ≤ 60019 ∧ r ≠ 60014 ∧ r ≠ 60017)

attribute [grind =] BDB

/-- The memory read by the dedup body. -/
structure DMem (m : ℕ → ℕ) (Sb Z1 Z2 n : ℕ) (s P1 P2 : ℕ → ℕ) : Prop where
  s_eq : ∀ t, t < n → m (Sb + t) = s t
  s_lt : ∀ t, t < n → s t < n
  p1 : ∀ i, i < n → m (Z1 + i) = P1 i
  p2 : ∀ i, i < n → m (Z2 + i) = P2 i

theorem dBody_exec (hw : WordsBounded W c)
 (hM : DMem c.nmem Sb Z1 Z2 n s P1 P2) (h7 : c.nreg 60007 = Sb)
    (h4 : c.nreg 60004 = Z1) (h5 : c.nreg 60005 = Z2) (h1 : c.nreg 120011 = 1)
    (h0 : c.nreg 120012 = 0) (ht : c.nreg 60010 = t) (htn : t < n) (hSW : Sb + n ≤ W)
    (hZW : Z1 + n ≤ W) (hZW' : Z2 + n ≤ W) (hW : 1 ≤ W) :
    runs P W dBody c 30 c', FrameB BDB c c' ∧
      (dedupF n (fun i => (P1 i, P2 i)) s t = none → c'.nreg 60011 = 0) ∧
      ∀ x, dedupF n (fun i => (P1 i, P2 i)) s t = some x →
        c'.nreg 60011 = 1 ∧ c'.nreg 60012 = x.1 ∧ c'.nreg 60013 = x.2 := by
  have hwr : wr BDB dBody = true := by decide
  have hs := hM.s_lt t htn
  obtain ⟨c₁, k₁, e₁, hk₁, n₁⟩ : runsEq P W (block [.addN 60015 60007 60010,
      .loadN 60015 60015, .addN 60016 60004 60015, .loadN 60012 60016, .addN 60016 60005 60015,
      .loadN 60013 60016]) c 6 c₁,
    c₁.nreg = upd (upd (upd (upd c.nreg 60015 (s t)) 60016 (Z2 + s t)) 60012 (P1 (s t))) 60013
        (P2 (s t)) := by
    exec_block
    · omega
    · grind [DMem.s_eq]
    · grind [DMem.s_eq]
    · refine ⟨rfl, ?_⟩
      config_simp; rw [h7, ht, h4, h5, hM.s_eq t htn, hM.p1 _ hs, hM.p2 _ hs]
      grind
  have w₁ := e₁.wb_right
  have R₁ : keeps c₁ c [60015, 60016, 60012, 60013] :=
    fun r a b c' d => by rw [n₁]; grind
  have x12 : c₁.nreg 60012 = P1 (s t) := by rw [n₁]; config_simp
  have x13 : c₁.nreg 60013 = P2 (s t) := by rw [n₁]; config_simp
  suffices H : ∃ c₂ k₂, Exec P W (.ifLtN 120012 60010
      (block [.subN 60015 60010 120011, .addN 60015 60007 60015, .loadN 60015 60015,
          .addN 60016 60004 60015, .loadN 60018 60016, .addN 60016 60005 60015,
          .loadN 60019 60016] ;;
        ifEq 60012 60018 (ifEq 60013 60019 (.instr (.constN 60011 0)) (.instr (.constN 60011 1)))
          (.instr (.constN 60011 1)))
      (.instr (.constN 60011 1))) c₁ c₂ k₂ ∧ k₂ ≤ 24 ∧
      c₂.nreg 60012 = P1 (s t) ∧ c₂.nreg 60013 = P2 (s t) ∧
      c₂.nreg 60011 = (if t = 0 ∨ (P1 (s t), P2 (s t)) ≠ (P1 (s (t - 1)), P2 (s (t - 1)))
        then 1 else 0) by
    obtain ⟨c₂, k₂, e₂, hk₂⟩ := H
    refine ⟨c₂, _, e₁ ;; e₂, by omega, exec_frameB (e₁ ;; e₂) hwr, fun hn => ?_, fun x hx => ?_⟩
    · unfold dedupF at hn
      grind
    · unfold dedupF at hx
      grind
  by_cases hz : t = 0
  · exact ⟨_, _, auto .ifLtN_false _ (Exec.constN w₁ 60011 1 hW), by grind⟩
  · have ht' : c₁.nreg 120012 < c₁.nreg 60010 := by
      grind
    have hs' := auto hM.s_lt (t - 1)
    obtain ⟨c₂, k₂, e₂, hk₂, n₂⟩ : runsEq P W (block [.subN 60015 60010 120011,
        .addN 60015 60007 60015, .loadN 60015 60015, .addN 60016 60004 60015, .loadN 60018 60016,
        .addN 60016 60005 60015, .loadN 60019 60016]) c₁ 7 c₂,
      c₂.nreg = upd (upd (upd (upd c₁.nreg 60015 (s (t - 1))) 60016 (Z2 + s (t - 1))) 60018
          (P1 (s (t - 1)))) 60019 (P2 (s (t - 1))) := by
      have a7 : c₁.nreg 60007 = Sb := by grind
      have a4 : c₁.nreg 60004 = Z1 := by grind
      have a5 : c₁.nreg 60005 = Z2 := by grind
      have a10 : c₁.nreg 60010 = t := by
        grind
      have a11 : c₁.nreg 120011 = 1 := by
        grind
      have hmem :=
        (auto exec_frameB e₁ (B := BDB)).2.2.1
      exec_block
      · grind
      · config_simp; rw [a7, a10, a11, a4, hmem, auto hM.s_eq]; omega
      · config_simp; rw [a7, a10, a11, a5, hmem, auto hM.s_eq]; omega
      · refine ⟨rfl, ?_⟩
        config_simp; rwd [a7, a10, a11, a4, a5, hmem, hM.s_eq, hM.p1 _ hs', hM.p2 _ hs']
        grind
    have w₂ := e₂.wb_right
    have y12 : c₂.nreg 60012 = P1 (s t) := by rw [n₂]; grind
    have y13 : c₂.nreg 60013 = P2 (s t) := by rw [n₂]; grind
    have y18 : c₂.nreg 60018 = P1 (s (t - 1)) := by rw [n₂]; config_simp
    have y19 : c₂.nreg 60019 = P2 (s (t - 1)) := by rw [n₂]; config_simp
    by_cases e1 : P1 (s t) = P1 (s (t - 1))
    · have q1 : c₂.nreg 60012 = c₂.nreg 60018 := by omega
      by_cases e2 : P2 (s t) = P2 (s (t - 1))
      · exact ⟨_, _, .ifLtN_true ht' (e₂ ;; ifEq_eq_exec q1 (auto ifEq_eq_exec _
          (Exec.constN w₂ 60011 0 (Nat.zero_le _)))), by omega, by grind,
          by grind, by
            grind⟩
      · have q2 : c₂.nreg 60013 ≠ c₂.nreg 60019 := by omega
        obtain ⟨k', e', hk'⟩ := ifEq_ne_exec (P := P) (S := .instr (.constN 60011 0)) q2
          (Exec.constN w₂ 60011 1 hW)
        exact ⟨_, _, .ifLtN_true ht' (e₂ ;; ifEq_eq_exec q1 e'), by omega,
          by grind, by grind, by
            grind⟩
    · have q1 : c₂.nreg 60012 ≠ c₂.nreg 60018 := by omega
      obtain ⟨k', e', hk'⟩ := ifEq_ne_exec (P := P)
        (S := ifEq 60013 60019 (.instr (.constN 60011 0)) (.instr (.constN 60011 1))) q1
        (Exec.constN w₂ 60011 1 hW)
      exact ⟨_, _, .ifLtN_true ht' (e₂ ;; e'), by omega, by grind,
        by grind, by
          grind⟩

/-! ## Saving the handles, the items, the sort -/

/-- Save the handles into band `bDecomp`. -/
def dSave : Stmt :=
  block [.copyN 60001 110072, .copyN 60002 110073, .copyN 60003 110074, .copyN 60004 110293,
    .copyN 60005 110294, .copyN 60006 110295]

/-- The item array `0 … n - 1` at the allocator (`30003`). -/
def itemS : Stmt :=
  block [.copyN 30003 9999, .addN 9999 9999 60006] ;;
    scatS 60020 60006 120011 60016 60017 (block [.addN 60016 30003 60020, .copyN 60017 60020])

/-- The inputs of the sort and of the comparator. -/
def sortSet : Stmt :=
  block [.copyN 30004 60006, .copyN 115000 60004, .copyN 115001 60005, .copyN 115005 60006]

/-- **Save, build the items, sort them by their raw pairs.** -/
def dSort : Stmt :=
  dSave ;; itemS ;; sortSet ;; SortR.sortStmt lexCmp ;;
    .instr (.copyN 60007 30005)

/-- The bands written by `dSort` (besides the allocator). -/
def dBands : Finset ℕ := {bSort, bDecomp, bOPrep}

attribute [grind =] dBands

set_option hygiene false

local macro "rwd_v" : tactic => `(tactic| (
    rwd [v, n₁]; config_simp))

section
variable (hw : WordsBounded W c)
include hw

theorem dSort_exec
    (h72 : c.nreg 110072 = CH1) (h73 : c.nreg 110073 = CH2)
    (h74 : c.nreg 110074 = nI) (h93 : c.nreg 110293 = Z1) (h94 : c.nreg 110294 = Z2)
    (h95 : c.nreg 110295 = n) (h1 : c.nreg 120011 = 1) (hAl : c.nreg 9999 = A₀)
    (hZ1 : Z1 + n ≤ A₀) (hZ2 : Z2 + n ≤ A₀)
    (hroom : A₀ + n + SortR.sortCost 20 n ≤ W) :
    runs P W dSort c (7 * n + SortR.sortCost 20 n + 20) c',
      FrameN dBands c c' ∧ A₀ + n ≤ c'.nreg ALLOC ∧
      c'.nreg ALLOC ≤ A₀ + n + SortR.sortCost 20 n ∧
      c'.nreg 60001 = CH1 ∧ c'.nreg 60002 = CH2 ∧ c'.nreg 60003 = nI ∧ c'.nreg 60004 = Z1 ∧
      c'.nreg 60005 = Z2 ∧ c'.nreg 60006 = n ∧
      A₀ + n ≤ c'.nreg 60007 ∧ c'.nreg 60007 + n ≤ c'.nreg 9999 ∧
      SortedSeq (fun i => (c.nmem (Z1 + i), c.nmem (Z2 + i))) (fun t => c'.nmem (c'.nreg 60007 + t)) n ∧
      (∀ i, i < n → ∃ t, t < n ∧ c'.nmem (c'.nreg 60007 + t) = i) ∧
      (∀ t, t < n → c'.nmem (c'.nreg 60007 + t) < n) := by
  -- 1. save
  obtain ⟨c₁, k₁, e₁, hk₁, n₁, m₁, rr₁, rm₁, o₁⟩ : runsEq P W dSave c 6 c₁,
    c₁.nreg = upd (upd (upd (upd (upd (upd c.nreg 60001 CH1) 60002 CH2) 60003 nI) 60004 Z1)
        60005 Z2) 60006 n ∧ c₁.nmem = c.nmem ∧ sameRest c₁ c := by
    exec_block
    grind
  -- 2. the items
  obtain ⟨c₂, k₂, e₂, hk₂, n₂, m₂, rr₂, rm₂, o₂⟩ : runsEq P W (block [.copyN 30003 9999, .addN 9999 9999 60006]) c₁ 2 c₂,
    c₂.nreg = upd (upd c₁.nreg 30003 A₀) 9999 (A₀ + n) ∧ c₂.nmem = c₁.nmem ∧
      sameRest c₂ c₁ := by
    have w₁ := e₁.wb_right
    have a9 : c₁.nreg 9999 = A₀ := by rw [n₁]; grind
    have a6 : c₁.nreg 60006 = n := by rw [n₁]; config_simp
    exec_block
    all_goals grind
  have a30 : c₂.nreg 30003 = A₀ := by rw [n₂]; config_simp
  have a6 : c₂.nreg 60006 = n := by rw [n₂]; config_simp; rw [n₁]; config_simp
  obtain ⟨c₃, k₃, e₃, hk₃, r₃, rr₃, mm₃, rm₃, o₃, -⟩ := scatS_exec
    (ri := 60020) (r1 := 120011)
    (B := fun r => decide (r = 60016 ∨ r = 60017)) (by decide) (by decide) (by decide) (by decide)
    (by decide) (JK c₂ (fun r => decide (r = 30003)) A₀) A₀
    (by grind [JK]) (κ := 2) (fun i => A₀ + i) (fun i => i) (by omega)
    (fun i d hi hJ hwd hri => by
      have g30 : d.nreg 30003 = A₀ := by rwd [hJ.1, a30]
      obtain_d
      exact ⟨d', k, e, by omega, auto exec_frameB, v1, v2⟩)
    e₂.wb_right (JK.refl _ _ _) a6 (by rw [n₂]; config_simp; rw [n₁]; grind) (by omega)
  have_R₃
  -- 3. the inputs of the sort
  obtain ⟨c₄, k₄, e₄, hk₄, n₄⟩ : runsEq P W sortSet c₃ 4 c₄,
    c₄.nreg = upd (upd (upd (upd c₃.nreg 30004 n) 115000 Z1) 115001 Z2) 115005 n := by
    have w₃ := e₃.wb_right
    have b6 : c₃.nreg 60006 = n := by grind
    have b4 : c₃.nreg 60004 = Z1 := by
      rwd [R₃, n₂]; config_simp; rw [n₁]; config_simp
    have b5 : c₃.nreg 60005 = Z2 := by
      rwd [R₃, n₂]; config_simp; rw [n₁]; config_simp
    exec_block
    grind
  have hm₄ :=
    (auto exec_frameB e₄ (B := fun r => decide (r = 30004 ∨ 115000 ≤ r ∧ r ≤ 115005))).2.2.1
  have_R₄
  have g9 : c₄.nreg 9999 = A₀ + n := by
    rwd [R₄, R₃, n₂]; config_simp
  have g30 : c₄.nreg 30003 = A₀ := by
    grind
  -- the items in memory
  have hmem₄ : sameBelow A₀ c₄.nmem c.nmem := fun a ha => by
    rw [hm₄, mm₃, auto scat_below _ ha, m₂, m₁]
  obtain ⟨c₅, k₅, e₅, hk₅, J₅, F₅, s₁, s₂, L', hseg, hperm, hpw⟩ := auto SortR.sortStmt_exec (P := P) (lexCmp_ok (m₀ := c₄.nmem) (A₀ := A₀ + n) (B1 := Z1) (B2 := Z2) (K := n)
      (by omega) (by omega) (by grind) (by omega)) _
    _ _
    e₄.wb_right ⟨by rw [n₄]; config_simp, by rw [n₄]; config_simp, by rw [n₄]; config_simp,
      by omega⟩ (by rw [show ALLOC = 9999 from rfl, g9]; exact lexJ_stable _ _ _ _ _) (List.range n) (by
      rw [g30, List.length_range, hm₄, mm₃]
      unfold SortL.seg
      apply_ext_getElem
      exact auto scat_at)
    (by rw [n₄]; grind)
  rw_length_range
  set c₆ := { c₅ with nreg := upd c₅.nreg 60007 (c₅.nreg 30005) } with hc₆
  have v : agreesOn r c₆ c₁, 60001 ≤ r → r ≤ 60006 := fun r a b => by
    rw [hc₆]; config_simp; rwd [upd_other, auto (show ∀ r, bandOf r = 6 → c₅.nreg r = c₄.nreg r by grind) r,
      R₄, R₃, n₂]
    grind
  have v7 : c₆.nreg 60007 = c₅.nreg 30005 := by grind
  have hsd : ∀ t, t < n → c₆.nmem (c₆.nreg 60007 + t) = L'.getD t 0 := fun t ht => by
    rw [show c₆.nmem = c₅.nmem from rfl, v7, ← hseg, SortL.seg_getD t ht]
  have_hL_3
  have hc5 : sameBelow (A₀ + n) c₅.nmem c₄.nmem := by grind
  have g9' : c₄.nreg ALLOC = A₀ + n := g9
  have hAl' : c.nreg ALLOC = A₀ := hAl
  refine ⟨c₆, _, e₁ ;; (e₂ ;; e₃) ;; e₄ ;; e₅ ;; e₆, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · -- the frame
    have F14 : FrameN dBands c c₄ := by
      refine_frameN
      · rw [auto R₄ r, auto R₃ r, n₂, n₁]
        simp only [upd]; grind
      · have := auto (auto exec_frameB e₄ (B := fun r => decide (r = 30004 ∨ 115000 ≤ r ∧ r ≤ 115005))).2.1 r
        grind
      · rw [hmem₄ a (by rw [hAl'] at ha; exact ha)]
      · rw [(auto exec_frameB e₄ (B := fun r => decide (r = 30004 ∨ 115000 ≤ r ∧ r ≤ 115005))).2.2.2.1, rm₃, rm₂, rm₁]
      · rw [(auto exec_frameB e₄ (B := fun r => decide (r = 30004 ∨ 115000 ≤ r ∧ r ≤ 115005))).2.2.2.2, o₃, o₂, o₁]
      · simp_or_eq_true
        · exact Or.inr h
        · left; simp [dBands, bDecomp, bandOf]; omega
        · left; simp [dBands, bSort, bandOf]; omega
        · left; simp [dBands, bOPrep, bandOf]; omega
      · have := auto (auto exec_frameB e₄ (B := fun r => decide (r = 30004 ∨ 115000 ≤ r ∧ r ≤ 115005))).2.1 ALLOC
        grind
    grind [FrameN]
  · grind
  · grind
  · rwd_v
  · rwd_v
  · rwd_v
  · rwd_v
  · rwd_v
  · grind
  · omega
  · grind
  · -- sorted
    intro t t' htt ht'
    beta_reduce
    rwd [hsd, hsd t' ht']
    have_hc4
    · grind [PLe]
    · have := auto List.pairwise_iff_getElem.1 hpw t t'
      grind [PLe]
  · intro i hi
    have : i ∈ L' := by grind
    obtain ⟨t⟩ := List.getElem_of_mem this
    grind
  grind

/-- **The dedup emission** into the chord arrays. -/
def dEmit : Stmt := emitS 60010 60006 120011 60011 60012 60013 60001 60002 60003 60014 dBody

/-- The environment of the dedup emission. -/
def DEnv (Sb Z1 Z2 n : ℕ) (s P1 P2 : ℕ → ℕ) (d : Config) : Prop :=
  d.nreg 60004 = Z1 ∧ d.nreg 60005 = Z2 ∧ d.nreg 60007 = Sb ∧ d.nreg 120011 = 1 ∧
    d.nreg 120012 = 0 ∧ DMem d.nmem Sb Z1 Z2 n s P1 P2

theorem dEmit_exec
    (hE : DEnv Sb Z1 Z2 n s P1 P2 c)
    (h1 : c.nreg 60001 = CH1) (h2 : c.nreg 60002 = CH2) (h3 : c.nreg 60003 = nI)
    (h6 : c.nreg 60006 = n) (hC : CH1 + nI + n ≤ CH2) (hZ : CH2 + nI + n ≤ Z1)
    (hZ12 : Z1 ≤ Z2) (hZS : Z2 ≤ Sb) (hSW : Sb + n ≤ W) :
    runs P W dEmit c (n * 40 + 3) c',
      (agreesOn r c' c, BDB r = false → r ≠ 60010 → r ≠ 60003 → r ≠ 60014) ∧
      (∀ r, BDB r = false → c'.rreg r = c.rreg r) ∧
      c'.nreg 60003 = nI + (emitted (dedupF n (fun i => (P1 i, P2 i)) s) n).length ∧
      PairsAt c'.nmem (CH1 + nI) (CH2 + nI) (emitted (dedupF n (fun i => (P1 i, P2 i)) s) n) ∧
      (∀ a, (a < CH1 + nI ∨ (CH1 + nI + (emitted (dedupF n (fun i => (P1 i, P2 i)) s) n).length ≤ a ∧
        a < CH2 + nI) ∨ CH2 + nI + (emitted (dedupF n (fun i => (P1 i, P2 i)) s) n).length ≤ a) →
        c'.nmem a = c.nmem a) ∧
      c'.rmem = c.rmem ∧ c'.output = c.output := by
  obtain ⟨c', k, ex, hk, r', rr', cnt, pr, mm, rm, o, -⟩ := auto emitS_exec (P := P) (W := W)
    (ri := 60010) (rn := 60006) (r1 := 120011) (rf := 60011) (rv1 := 60012) (rv2 := 60013)
    (rR1 := 60001) (rR2 := 60002) (rc := 60003) (rt := 60014) (body := dBody) (B := BDB)
    _ _ _ _ _ _ _
    (R1 := CH1) (R2 := CH2) (c₀ := nI) (n := n) (κ := 30) (DEnv Sb Z1 Z2 n s P1 P2)
    (fun d d' hJ hr hm => by
      obtain ⟨a4, a5, a7, a11, a12, hM⟩ := hJ
      refine ⟨by grind,
        by grind,
        by grind,
        by grind,
        by grind, ⟨fun t ht => ?_,
        hM.s_lt, fun i hi => ?_, fun i hi => ?_⟩⟩
      all_goals grind [DMem.p2, DMem.s_eq, DMem.p1])
    (dedupF n (fun i => (P1 i, P2 i)) s)
    (fun i d hi hJ hwd hri => by
      obtain ⟨a4, a5, a7, a11, a12, hM⟩ := hJ
      exact auto dBody_exec)
    hw hE h6 hE.2.2.2.1
  exact by grind [dEmit]
