module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.NFBuildOut
public import Chazelle.Core.NFBuildPassMath

/-!
# WP-C (BuildNF), RAM part 19: the layout of `buildNF` from the tables

`nfAt_of_tables`: a memory holding the header, the chord table, the arc table, the region table,
the list table and the sequence table written by the machine (for `K > 0`) holds the normal form
`buildNF M Q L E` (`NFAt`).  Also the bounds of the region indices (`topR_le`, …) and the size of
the list table (`offF_le`).
-/

namespace Chazelle.Core.BuildNF

@[expose] public section

open List
open BuildRam (lstF cntF wmaxF lst2F cnt2F offF rtv hdrW)

variable {st u w : List ℕ} {x K i j H CT AT RT QT LT : ℕ}

variable {M : Model} {Q : Polygon} {L : List (ℕ × ℕ × ℕ)} {E : List ℕ}

/-! ## Region indices are at most `K` -/

theorem mem_foldl_step (h : x ∈ u.foldl BuildStack.step st) :
    x ∈ st ∨ x ∈ u := by
  induction u generalizing st with
  | nil => grind
  | cons y u ih =>
    rcases ih h with h' | h'
    · unfold BuildStack.step at h'
      split_ifs at h' with hy
      · rcases st with _ | ⟨z⟩
        all_goals grind
      grind
    grind

theorem ridx_label_le (hw : ∀ x ∈ w, x < K) (m : ℕ) :
    ridx (BuildStack.label w m) ≤ K := by
  unfold BuildStack.label
  rcases hh : (BuildStack.run (w.take m)).head? with _ | x
  · simp [ridx]
  · simp only [ridx]
    rcases mem_foldl_step (mem_of_mem_head? hh) with h' | h'
    all_goals grind

section
variable (h : Input M Q L E)
include h

theorem cw_lt : ∀ x ∈ cw E, x < L.length := by
  intro x hx
  unfold cw at hx
  obtain ⟨c, hc, rfl⟩ := mem_map.1 hx
  have := mem_range.1 (h.perm.mem_iff.1 hc)
  omega

theorem topR_le (m : ℕ) : topR E m ≤ L.length :=
  ridx_label_le (cw_lt h) m

theorem chordRec_up_le (hi : i < L.length) :
    (chordRec M Q L E i).up ≤ L.length ∧ (chordRec M Q L E i).dn ≤ L.length := by
  unfold chordRec outside
  rw [word_eq]
  have := ridx_label_le (w := E.map (· / 2)) (cw_lt h)
    ((evs M Q L E).idxOf (BuildRegions.e1 M Q L i))
  grind

/-- Every chord occurs in the word. -/
theorem mem_cw (hx : x < L.length) : x ∈ cw E := by
  exact mem_map.2 ⟨2 * x, auto h.perm.mem_iff.2, by omega⟩

end

/-! ## The machine functions -/

/-- The region of arc `j`. -/
noncomputable def keyA (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (E : List ℕ) (j : ℕ) : ℕ :=
  (arcRec M Q L E ((M.gapStarts Q L E).getD j 0)).reg

/-- The weight of arc `j`. -/
noncomputable def wA (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (E : List ℕ) (j : ℕ) : ℕ :=
  arcW M Q (arcRec M Q L E ((M.gapStarts Q L E).getD j 0))

/-- The region above chord `i`. -/
noncomputable def upC (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (E : List ℕ) (i : ℕ) : ℕ :=
  (chordRec M Q L E i).up

/-- The region below chord `i`. -/
noncomputable def dnC (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (E : List ℕ) (i : ℕ) : ℕ :=
  (chordRec M Q L E i).dn

section
variable (hK : L.length ≠ 0)
include hK

theorem arcList_pos :
    arcList M Q L E = (M.gapStarts Q L E).map (arcRec M Q L E) := by
  grind [arcList]

theorem arcList_getD (hj : j < (M.gapStarts Q L E).length) :
    (arcList M Q L E).getD j ⟨0, ⟨0, 0⟩, ⟨0, 0⟩⟩ = arcRec M Q L E ((M.gapStarts Q L E).getD j 0) := by
  grind [arcList]

theorem regArcs_eq (r : ℕ) :
    regArcs M Q L E r = lstF (keyA M Q L E) (M.gapStarts Q L E).length r := by
  unfold regArcs lstF
  rw [arcList_pos hK, length_map]
  apply filter_congr
  grind [keyA]

end

theorem regChords_eq (r : ℕ) :
    regChords M Q L E r = lst2F (upC M Q L E) (dnC M Q L E) L.length r := rfl

theorem regWt_eq (hK : L.length ≠ 0) (r : ℕ) :
    regWt M Q L E r = wmaxF (keyA M Q L E) (wA M Q L E) (M.gapStarts Q L E).length r := by
  unfold regWt wmaxF
  rw [← regArcs_eq hK]
  congr 1
  apply map_congr_left
  intro j hj
  rw [arcList_getD hK (by
      unfold regArcs at hj
      grind [arcList])]
  rfl

/-! ## The layout -/

/-- **The normal form from the tables** (`K > 0`). -/
theorem nfAt_of_tables (h : Input M Q L E) (hK : L.length ≠ 0) {m : ℕ → ℕ}
    (hH : ∀ f, f < 12 → m (H + f) = hdrW L.length (M.gapStarts Q L E).length (L.length + 1)
      CT AT RT QT LT H f)
    (hC : ∀ i, i < L.length → ∀ f, f < 5 → m (CT + 5 * i + f) = cf (chordRec M Q L E i) f)
    (hA : ∀ j, j < (M.gapStarts Q L E).length → ∀ f, f < 5 →
      m (AT + 5 * j + f) = af (arcRec M Q L E ((M.gapStarts Q L E).getD j 0)) f)
    (hR : ∀ r, r < L.length + 1 → ∀ f, f < 5 → m (RT + 5 * r + f) =
      rtv (cntF (keyA M Q L E) (M.gapStarts Q L E).length)
        (cnt2F (upC M Q L E) (dnC M Q L E) L.length)
        (wmaxF (keyA M Q L E) (wA M Q L E) (M.gapStarts Q L E).length) (5 * r + f))
    (hLa : ∀ r, r < L.length + 1 → ∀ t, t < cntF (keyA M Q L E) (M.gapStarts Q L E).length r →
      m (LT + offF (cntF (keyA M Q L E) (M.gapStarts Q L E).length)
        (cnt2F (upC M Q L E) (dnC M Q L E) L.length) r + t) =
        (lstF (keyA M Q L E) (M.gapStarts Q L E).length r).getD t 0)
    (hLc : ∀ r, r < L.length + 1 → ∀ t, t < cnt2F (upC M Q L E) (dnC M Q L E) L.length r →
      m (LT + (offF (cntF (keyA M Q L E) (M.gapStarts Q L E).length)
        (cnt2F (upC M Q L E) (dnC M Q L E) L.length) r +
          cntF (keyA M Q L E) (M.gapStarts Q L E).length r) + t) =
        (lst2F (upC M Q L E) (dnC M Q L E) L.length r).getD t 0)
    (hQ : ∀ j, j < (M.gapStarts Q L E).length → m (QT + j) = j) :
    NFAt m H (buildNF M Q L E) := by
  have hlenA : (buildNF M Q L E).arcs.length = (M.gapStarts Q L E).length := by
    grind [arcList_pos, buildNF]
  have h0 := auto hH 0; have h1 := auto hH 1; have h2 := auto hH 2
  have h3 := auto hH 3; have h4 := auto hH 4; have h5 := auto hH 5
  have h6 := auto hH 6; have h7 := auto hH 7; have h9 := auto hH 9
  have h11 := auto hH 11
  simp only [hdrW, Nat.add_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h9 h11
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h9 h11
  refine_i
  · grind [buildNF]
  · omega
  · grind [buildNF]
  · grind [buildNF]
  · grind [buildNF]
  · -- chords
    have hi' : i < L.length := by grind [buildNF]
    rw [h3, Input.chord_eq hi']
    have c0 := auto hC i hi' 0; have c1 := auto hC i hi' 1
    have c2 := auto hC i hi' 2; have c3 := auto hC i hi' 3
    have c4 := auto hC i hi' 4
    simp only [cf, Nat.add_zero] at c0 c1 c2 c3 c4
    exact ⟨c0, c1, c2, c3, c4⟩
  · -- arcs
    rw [hlenA] at hj
    rw [h4, show (buildNF M Q L E).arc j = arcRec M Q L E ((M.gapStarts Q L E).getD j 0) by
        exact arcList_getD hK hj]
    have c0 := auto hA j hj 0; have c1 := auto hA j hj 1
    have c2 := auto hA j hj 2; have c3 := auto hA j hj 3
    have c4 := auto hA j hj 4
    simp only [af, Nat.add_zero] at c0 c1 c2 c3 c4
    exact ⟨c0, c1, c2, c3, c4⟩
  · -- regions
    have hr' : r < L.length + 1 := by grind [buildNF]
    rw [h5, h.region_eq hr']
    simp only
    have c0 := auto hR r hr' 0; have c1 := auto hR r hr' 1
    have c2 := auto hR r hr' 2; have c3 := auto hR r hr' 3
    have c4 := auto hR r hr' 4
    rwd [BuildRam.rtv_eq] at c0 c1 c2 c3 c4
    norm_num at c0 c1 c2 c3 c4
    refine ⟨?_, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
    · grind [regArcs_eq, cntF]
    · rw [c2, regChords_eq]; rfl
    · rw [c4, regWt_eq hK]
    · rw [h7, c1]
      rw [regArcs_eq hK] at ht ⊢
      exact hLa r hr' t ht
    · rw [h7, c3]
      exact hLc r hr' t ht
  all_goals grind [buildNF]
