module

public import Chazelle.Auto
public import Chazelle.Core.SweepIoSpec
public import Chazelle.Core.SweepEvOrigin
public import Chazelle.Core.SweepEvCand3
public import Chazelle.Core.SweepMachine10
public import Chazelle.Core.SweepRamLog
public import Chazelle.Core.SweepWalk

/-!
# The side-0 answer cases (sweep, `Side0MathSpec`), part 1: tools

* `hPoly`, `chordFamily_hPoly`: a polygon carrying the heights of a finite family of augmented
  chords (so that the generic leave lemmas, stated for chord families, apply to `F₂⁺`);
* `left_pt_right_dom`: a point of `C₁` other than the shared vertex, not above the top of `C₂`,
  is in the domain of `C₂`;
* `left_hit_of`, `right_hit_of`: the first hit of `C` is the one of `C₁` unless its point is on
  `C₂` and off `C₁`; it is the one of `C₂` when its point is on `C₂`;
* `after_of_near`, `near_after`, `near_before`: regions faced just after a key, from a non-cut
  position facing it with no cut in between.
-/

namespace Chazelle.Core.S0Math

open Set Filter Topology Metric
open Chazelle.Chain (sideLeft sideInArc)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd hseg)
open WalkEmbed Sweep

@[expose] public section

/-! ## A polygon carrying the heights of a family -/

variable {F : Set (Set Point)} {z : Point} {σ ta u t ε : ℝ} {g pa q p : ℕ} {U : Set Point}

/-- A polygon whose vertices carry the heights of the chords of a finite family. -/
noncomputable def hPoly (F : Set (Set Point)) (hfin : F.Finite) : Polygon :=
  ⟨hfin.toFinset.toList.map fun c => (0, (Merge.lend c).2)⟩

theorem chordFamily_hPoly (C : Chain) (hfin : F.Finite)
    (hF : F ⊆ C.augChords) : C.model.ChordFamily (hPoly F hfin) F := by
  refine ⟨hfin, hF, fun c hc => ?_⟩
  obtain ⟨h, hh, he⟩ := List.mem_iff_getElem.1 (show (0, (Merge.lend c).2) ∈ (hPoly F hfin).vertices by
      exact List.mem_map.2 ⟨c, by simp [hc], rfl⟩)
  obtain ⟨y, a, b, -, -, hcd, hl, -⟩ := Merge.augChords_spec (hF hc)
  refine ⟨h, hh, a, b, ?_⟩
  grind [Polygon.vtx]

/-! ## The query point -/

variable (J : Merge.Junction)

/-- **A point of `C₁` other than the shared vertex, not above the top of `C₂`, is in the domain of
`C₂`.** -/
theorem left_pt_right_dom (hP : J.P.Simple) (hz : z ∈ J.left.set)
    (hzv : z ≠ J.shared) (hz2 : z.2 ≤ J.right.top.2) : z ∈ J.right.dom := by
  by_contra h
  rcases (Merge.not_mem_dom_iff J.right hz2).1 h with hb | hs
  · apply hb
    exact J.left.set_subset_box hz
  · have : z ∈ J.left.set ∩ J.right.set := by grind
    rw [J.left_inter_right hP] at this
    grind

/-- A point of `C₁` is strictly inside the box of `C`. -/
theorem left_pt_abs (hz : z ∈ J.left.set) : |z.2| < J.whole.radius := by
  exact (J.left.set_subset_box hz).2

/-- **The first hit of `C₁`**: unless the hit point of `C` is on `C₂` and off `C₁`, the first hit
of `C` is the first hit of `C₁`. -/
theorem left_hit_of (hz₁ : z.2 ≤ J.left.top.2) (hσ : σ = 1 ∨ σ = -1)
    (hfree : J.whole.FreeAt z σ)
    (hc : ¬ (rayPt z σ (J.whole.hitParam z σ) ∈ J.right.set ∧
      rayPt z σ (J.whole.hitParam z σ) ∉ J.left.set)) :
    J.left.hitParam z σ = J.whole.hitParam z σ := by
  have hz' : z.2 ≤ J.whole.top.2 := hz₁.trans J.left_top_le
  obtain ⟨hT, hwD, hdom⟩ := auto Merge.hit_of_freeAt J.whole
  set T := J.whole.hitParam z σ with hTdef
  obtain ⟨hT₁, hw₁D, hdom₁⟩ := Merge.hit_of_freeAt J.left hz₁ hσ (by
      filter_upwards [hfree] with t ht
      exact auto dom_left J)
  have hwD₁ : rayPt z σ T ∉ J.left.dom := by
    intro hmem
    rcases (Merge.not_mem_dom_iff J.whole (by grind)).1 hwD
      with h | h
    · apply h
      exact J.left.dom_subset_box hmem
    · rw [J.whole_set] at h
      rcases h with h | h
      · exact J.left.not_mem_set_of_mem_dom hmem h
      · exact hc ⟨h, J.left.not_mem_set_of_mem_dom hmem⟩
  rcases lt_trichotomy (J.left.hitParam z σ) T with h | h | h
  · exact absurd (auto dom_left J (auto hdom)) hw₁D
  all_goals grind

/-- **The first hit of `C₂`**: if the hit point of `C` is on `C₂` (and the query is not above the
top of `C₂`), the first hit of `C` is the first hit of `C₂`. -/
theorem right_hit_of (hz₂ : z.2 ≤ J.right.top.2) (hσ : σ = 1 ∨ σ = -1)
    (hfree : J.whole.FreeAt z σ) (hw : rayPt z σ (J.whole.hitParam z σ) ∈ J.right.set) :
    J.right.hitParam z σ = J.whole.hitParam z σ := by
  obtain ⟨hT, -, hdom⟩ := Merge.hit_of_freeAt J.whole (hz₂.trans J.right_top_le) hσ hfree
  set T := J.whole.hitParam z σ with hTdef
  obtain ⟨hT₂, hw₂D, hdom₂⟩ := Merge.hit_of_freeAt J.right hz₂ hσ (by
      filter_upwards [hfree] with t ht
      exact auto dom_right J)
  rcases lt_trichotomy (J.right.hitParam z σ) T with h | h | h
  · exact absurd (auto dom_right J (auto hdom)) hw₂D
  · omega
  · exact absurd hw (J.right.not_mem_set_of_mem_dom (hdom₂ T hT h))

/-! ## Regions faced near a key -/

section Gen

variable {M : Model}

section
variable (hM : WalkAx M) (hF : F ⊆ M.Adm) (hfin : F.Finite) (hg : g < M.W.n)
include hM hF hfin hg

/-- **The region faced just after a key**: a non-cut position inside a walk edge, after the key
with no cut in between, faces the region faced just after the key. -/
theorem after_of_near
    (hU : U ∈ M.regions F)
    (hpa : pa < M.W.n) (hta : 0 ≤ ta) (hq : q < M.W.n)
    (hu : u ∈ Ioo 0 1) (hqc : ¬ M.IsCut F (q + u)) (hqf : M.Faces q u U)
    (hlt : off M.W.n g (pa + ta) < off M.W.n g (q + u))
    (hgap : ∀ x, M.IsCut F x → 0 ≤ x → x < M.W.n →
      ¬ (off M.W.n g (pa + ta) < off M.W.n g x ∧ off M.W.n g x < off M.W.n g (q + u))) :
    AfterFaces M pa ta U := by
  obtain ⟨δ₁, hδ₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_not_cut_after hM hF hfin (pa + ta))
  set D := off M.W.n g (q + u) - off M.W.n g (pa + ta) with hD
  refine ⟨min δ₁ D, lt_min hδ₁ (by linarith), fun s hs0 hs1 hs2 => ?_⟩
  have hsD : s < D := by grind
  have hnc : ¬ M.IsCut F (pa + (ta + s)) := by
    have := hsub ⟨hs0, by grind⟩
    rwa [← add_assoc]
  obtain ⟨U', hU', hf'⟩ := auto hM.exists_faces_of_not_cut hF hfin hpa _ hnc
  have hoff :=
    off_add_small hg hpa hta hs0.le hs2
  have heq := auto same_region_of_gap hM hF hfin (Nat.cast_nonneg _) (by exact_mod_cast hg) hU' hU hpa hq _ hu hnc hqc hf' hqf
  grind

/-- **A region faced just after a position** is faced at a non-cut position of the same edge, at an
offset just after it. -/
theorem near_after
    (hp : p < M.W.n) (ht0 : 0 ≤ t) (ht1 : t < 1)
 (hW : AfterFaces M p t U) (hε : 0 < ε) :
    ∃ s, 0 < s ∧ s < ε ∧ t + s ∈ Ioo 0 1 ∧ ¬ M.IsCut F (p + (t + s)) ∧
      M.Faces p (t + s) U ∧
      off M.W.n g (p + (t + s)) = off M.W.n g (p + t) + s := by
  obtain ⟨s, hs0, hsε, hs1, hnc, hf⟩ := auto faces_near_after
  exact ⟨s, hs0, hsε, by grind, hnc, hf, off_add_small hg hp ht0 hs0.le hs1⟩
