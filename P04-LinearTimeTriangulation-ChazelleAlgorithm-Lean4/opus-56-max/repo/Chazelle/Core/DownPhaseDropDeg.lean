module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDropWt

/-!
# WP-M (B3′, part 10): degrees after dropping a bottom block of chords

Finding M6: dropping the wall-to-wall chords of a chain normal form does not raise the degree
bound.  This file proves it in a slab form for any chord system in a box (`degLe_drop`).

The dropped chords lie at heights `≤ ys`, the kept chords at heights `≥ yp > ys`, and the open
slab `U = (-R, R) × (-R, yp)` lies in the domain.
* A region `W` of the kept chords missing `U` misses the dropped chords, so it is a region of all
  the chords with the same exits.
* A region `W` meeting `U` lies in `U ∪ X`, where `X` is the region of all the chords containing
  the thin slab `(-R, R) × (ys, yp)`.  Every kept exit of `W` is at height `≥ yp`, so it touches
  `X`.  Hence `deg W ≤ deg X`.
-/

namespace Chazelle.Core.BoxT

@[expose] public section

open Set
open Chazelle.Chain (ChordSystem freeIn regionsIn TouchesIn)

/-- **Dropping a bottom block of chords keeps the degree bound.** -/
theorem degLe_drop {D : Set Point} {F F' : Set (Set Point)} (hsys : ChordSystem D F)
    (hfin : F.Finite) (hsub : F' ⊆ F) {R ys yp : ℝ} (hR : 0 < R) (hys : -R ≤ ys) (hlt : ys < yp)
    (hDbox : ∀ z ∈ D, |z.1| < R ∧ |z.2| < R)
    (hUD : ∀ z, -R < z.1 → z.1 < R → -R < z.2 → z.2 < yp → z ∈ D)
    (hF' : ∀ c ∈ F', ∀ z ∈ c, yp ≤ z.2)
    (hW : ∀ c ∈ F, c ∉ F' → ∀ z ∈ c, z.2 ≤ ys)
    {d : ℕ} (hd : ∀ U ∈ regionsIn D F, {c | c ∈ F ∧ TouchesIn D c U}.ncard ≤ d) :
    ∀ W ∈ regionsIn D F', {c | c ∈ F' ∧ TouchesIn D c W}.ncard ≤ d := by
  set U : Set Point := Ioo (-R) R ×ˢ Ioo (-R) yp with hUdef
  set Up : Set Point := Ioo (-R) R ×ˢ Ioo ys yp with hUpdef
  have hUpF : Up ⊆ freeIn D F := by
    intro z hz
    refine ⟨by grind, ?_⟩
    grind
  set p0 : Point := (0, (ys + yp) / 2)
  set X := connectedComponentIn (freeIn D F) p0 with hXdef
  have hXr : X ∈ regionsIn D F := ⟨p0, hUpF (by grind), rfl⟩
  have hUpX : Up ⊆ X := auto (isPreconnected_Ioo.prod isPreconnected_Ioo).subset_connectedComponentIn
  -- points of the closure of `U` above `ys` are in the closure of `X`
  have hclU : ∀ z, z ∈ closure U → ys < z.2 → z ∈ closure X := by
    intro z hz hzy
    have hO : IsOpen {w : Point | ys < w.2} := isOpen_lt continuous_const continuous_snd
    have := hO.inter_closure ⟨hzy, hz⟩
    refine closure_mono ?_ this
    grind
  have hfreeX : ∀ w, w ∈ freeIn D F → w ∈ closure X → w ∈ X := by
    intro w hw hwc
    set Y := connectedComponentIn (freeIn D F) w
    have hYr : Y ∈ regionsIn D F := ⟨w, hw, rfl⟩
    have hwY : w ∈ Y := mem_connectedComponentIn hw
    obtain ⟨v⟩ := mem_closure_iff.1 hwc Y (hsys.regionsIn_open subset_rfl hYr) hwY
    rcases Chazelle.Chain.regionsIn_eq_or_disjoint hYr hXr with h | h
    all_goals grind
  intro W hWr
  have hWF' := Chazelle.Chain.regionsIn_subset hWr
  by_cases hWU : (W ∩ U).Nonempty
  · -- `W ⊆ U ∪ X`
    refine le_trans (Set.ncard_le_ncard ?_ (auto hfin.subset)) (hd X hXr)
    rintro c ⟨hc, z, ⟨hzc⟩, hzW⟩
    refine ⟨hsub hc, z, by grind, ?_⟩
    have hz := closure_mono (by
        refine (Chazelle.Chain.regionsIn_isPreconnected hWr).subset_of_closure_inter_subset
          ((isOpen_Ioo.prod isOpen_Ioo).union (hsys.regionsIn_open subset_rfl hXr)) (by obtain ⟨w, h1, h2⟩ := hWU; exact ⟨w, h1, Or.inl h2⟩) ?_
        rintro w ⟨hwc, hwW⟩
        obtain ⟨hb1, hb2⟩ := hDbox w ((hWF' hwW).1)
        rw [abs_lt] at hb1 hb2
        by_cases hwF : w ∈ ⋃₀ F
        · obtain ⟨c, hc⟩ := hwF
          have hc' : c ∉ F' := fun h => auto (hWF' hwW).2
          grind
        · have hwfree : w ∈ freeIn D F := ⟨(hWF' hwW).1, hwF⟩
          rw [closure_union] at hwc
          grind) hzW
    rw [closure_union] at hz
    grind
  · -- `W` misses the dropped chords: it is a region of `F`
    have hWF : W ⊆ freeIn D F := by
      intro w hw
      refine ⟨(hWF' hw).1, ?_⟩
      rintro ⟨c, hc, hwc⟩
      have hwy := hW c hc (fun h => auto (hWF' hw).2) w hwc
      obtain ⟨hb1, hb2⟩ := hDbox w (hWF' hw).1
      exact hWU ⟨w, hw, by grind⟩
    obtain ⟨w0, hw0⟩ := Chazelle.Chain.regionsIn_nonempty hWr
    refine le_trans (Set.ncard_le_ncard ?_ (auto hfin.subset)) (hd W ⟨w0, hWF hw0, by
          apply Subset.antisymm
          · exact (Chazelle.Chain.regionsIn_isPreconnected hWr).subset_connectedComponentIn hw0 hWF
          · rw [Chazelle.Chain.regionsIn_eq_component hWr hw0]
            exact connectedComponentIn_mono w0 (Chazelle.Chain.freeIn_anti D hsub)⟩)
    grind
