module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OraclePrepDarts

/-!
# Lemma 3.6 (WP-H), preprocessing part 21: sorting items by pairs of arrays

`sortCore`: with `Z1` in `60004`, `Z2` in `60005`, `n` in `60006`, the item array `0 … n - 1` is
built at the allocator and sorted by the lexicographic order of `(m (Z1 + i), m (Z2 + i))`; the
base of the sorted items is left in `60007` (`sortCore_exec`).
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK
@[expose] public section

variable {W Z1 Z2 n A₀ : ℕ}

/-- **Build the items, sort them by the pairs of the two arrays.** -/
def sortCore : Stmt :=
  itemS ;; sortSet ;; SortR.sortStmt lexCmp ;; .instr (.copyN 60007 30005)

theorem sortCore_exec {P : Polygon} {c : Config} (hw : WordsBounded W c)
 (h4 : c.nreg 60004 = Z1) (h5 : c.nreg 60005 = Z2)
    (h6 : c.nreg 60006 = n) (h1 : c.nreg 120011 = 1) (hAl : c.nreg 9999 = A₀)
    (hZ1 : Z1 + n ≤ A₀) (hZ2 : Z2 + n ≤ A₀)
    (hroom : A₀ + n + SortR.sortCost 20 n ≤ W) :
    runs P W sortCore c (7 * n + SortR.sortCost 20 n + 20) c',
      FrameN dBands c c' ∧ A₀ + n ≤ c'.nreg ALLOC ∧
      c'.nreg ALLOC ≤ A₀ + n + SortR.sortCost 20 n ∧
      (agreesOn r c' c, bandOf r = 6 → r ≠ 60007 → r ≠ 60016 → r ≠ 60017 → r ≠ 60020) ∧
      A₀ + n ≤ c'.nreg 60007 ∧ c'.nreg 60007 + n ≤ c'.nreg 9999 ∧
      SortedSeq (fun i => (c.nmem (Z1 + i), c.nmem (Z2 + i))) (fun t => c'.nmem (c'.nreg 60007 + t)) n ∧
      (∀ i, i < n → ∃ t, t < n ∧ c'.nmem (c'.nreg 60007 + t) = i) ∧
      (∀ t, t < n → c'.nmem (c'.nreg 60007 + t) < n) := by
  -- 1. the items
  obtain ⟨c₂, k₂, e₂, hk₂, n₂, m₂, rr₂, rm₂, o₂⟩ : runsEq P W (block [.copyN 30003 9999, .addN 9999 9999 60006]) c 2 c₂,
    c₂.nreg = upd (upd c.nreg 30003 A₀) 9999 (A₀ + n) ∧ c₂.nmem = c.nmem ∧
      sameRest c₂ c := by
    exec_block
    all_goals grind
  have a30 : c₂.nreg 30003 = A₀ := by rw [n₂]; config_simp
  have a6 : c₂.nreg 60006 = n := by rw [n₂]; grind
  obtain ⟨c₃, k₃, e₃, hk₃, r₃, rr₃, mm₃, rm₃, o₃, -⟩ := scatS_exec
    (ri := 60020) (r1 := 120011)
    (B := fun r => decide (r = 60016 ∨ r = 60017)) (by decide) (by decide) (by decide) (by decide)
    (by decide) (JK c₂ (fun r => decide (r = 30003)) A₀) A₀
    (by grind [JK]) (κ := 2) (fun i => A₀ + i) (fun i => i) (by omega)
    (fun i d hi hJ hwd hri => by
      have g30 : d.nreg 30003 = A₀ := by rwd [hJ.1, a30]
      obtain_d
      exact ⟨d', k, e, by omega, auto exec_frameB, v1, v2⟩)
    e₂.wb_right (JK.refl _ _ _) a6 (by rw [n₂]; grind) (by omega)
  have_R₃
  -- 2. the inputs of the sort
  obtain ⟨c₄, k₄, e₄, hk₄, n₄⟩ : runsEq P W sortSet c₃ 4 c₄,
    c₄.nreg = upd (upd (upd (upd c₃.nreg 30004 n) 115000 Z1) 115001 Z2) 115005 n := by
    have w₃ := e₃.wb_right
    have b6 : c₃.nreg 60006 = n := by grind
    have b4 : c₃.nreg 60004 = Z1 := by
      rwd [R₃, n₂]; grind
    have b5 : c₃.nreg 60005 = Z2 := by
      rwd [R₃, n₂]; grind
    exec_block
    grind
  have hm₄ :=
    (auto exec_frameB e₄ (B := fun r => decide (r = 30004 ∨ 115000 ≤ r ∧ r ≤ 115005))).2.2.1
  have_R₄
  have g9 : c₄.nreg 9999 = A₀ + n := by
    rwd [R₄, R₃, n₂]; config_simp
  have g30 : c₄.nreg 30003 = A₀ := by
    grind
  have hmem₄ : sameBelow A₀ c₄.nmem c.nmem := fun a ha => by
    rw [hm₄, mm₃, auto scat_below _ ha, m₂]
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
  have v7 : c₆.nreg 60007 = c₅.nreg 30005 := by grind
  have hsd : ∀ t, t < n → c₆.nmem (c₆.nreg 60007 + t) = L'.getD t 0 := fun t ht => by
    rw [show c₆.nmem = c₅.nmem from rfl, v7, ← hseg, SortL.seg_getD t ht]
  have_hL_3
  have g9' : c₄.nreg ALLOC = A₀ + n := g9
  have hAl' : c.nreg ALLOC = A₀ := hAl
  refine ⟨c₆, _, (e₂ ;; e₃) ;; e₄ ;; e₅ ;; e₆, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · -- the frame
    have F14 : FrameN dBands c c₄ := by
      refine_frameN
      · rw [auto R₄ r, auto R₃ r, n₂]
        grind
      · have := auto (auto exec_frameB e₄ (B := fun r => decide (r = 30004 ∨ 115000 ≤ r ∧ r ≤ 115005))).2.1 r
        grind
      · rw [hmem₄ a (by rw [hAl'] at ha; exact ha)]
      · rw [(auto exec_frameB e₄ (B := fun r => decide (r = 30004 ∨ 115000 ≤ r ∧ r ≤ 115005))).2.2.2.1, rm₃, rm₂]
      · rw [(auto exec_frameB e₄ (B := fun r => decide (r = 30004 ∨ 115000 ≤ r ∧ r ≤ 115005))).2.2.2.2, o₃, o₂]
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
  · intro r hr a b c' d
    rw [hc₆]; config_simp
    rw [auto upd_other, (show ∀ r, bandOf r = 6 → c₅.nreg r = c₄.nreg r by grind) r hr, auto R₄ r, auto R₃ r, n₂]
    grind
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
