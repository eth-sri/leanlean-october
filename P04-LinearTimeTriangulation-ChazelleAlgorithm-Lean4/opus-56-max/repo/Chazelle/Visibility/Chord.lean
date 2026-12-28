module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Visibility.Ray
public import Chazelle.Existence.Convex
public import Mathlib.Data.Set.Card

/-!
# Vertex chords of the horizontal visibility map

At a vertex `v = P.vtx i` and for a horizontal direction `σ ∈ {1, -1}` (`1` = right, `-1` =
left), the points `rayPt v σ t = (v.1 + σ t, v.2)` for all small `t > 0` are

* all interior (`DirInterior P i σ`), or
* all exterior (`DirExterior P i σ`), or
* all on the boundary (`DirBoundary P i σ`: an incident edge is horizontal and leaves `v` in
  direction `σ`),

and exactly one of the three holds (`dir_trichotomy`, `dirInterior_not_dirExterior`, ...).  The
third case is checkable with arithmetic (`dirBoundary_iff`).

When `DirInterior P i σ` holds, the **chord** of `v` in direction `σ` is the closed horizontal
segment from `v` to the first boundary point `chordEnd P i σ` of the open ray
(`chordParam P i σ = hitParam P (P.vtx i) σ`, see `Ray.lean`):

* `chord_spec`: `0 < chordParam`, `chordEnd ∈ P.boundary`, the open chord is interior;
* `chordParam_eq_of_first`: it is the unique such parameter;
* `chordEnd_vertex_or_unique_edge`: the far endpoint is a vertex or an interior point of a
  unique edge;
* `chordSet_inter`: **two chords are equal or meet only in endpoints of both**;
* `chords_ncard_le`: there are at most `2 n` chords.

The disjointness statement is proved for abstract horizontal chords (`IsHChord`: a horizontal
segment with boundary endpoints and interior open part, `hchord_inter`) and then transported to
`chordSet` through `chordSet_eq_hseg`.
-/

namespace Chazelle.Visibility

@[expose] public section

open Set Filter Topology Metric
/-! ### The three local possibilities at a vertex -/

variable {P : Polygon} {i j : ℕ} {σ t y a b y' a' b' τ : ℝ} {p : Point} {S : Set Point}

/-- The points just after `vtx i` in horizontal direction `σ` are interior. -/
def DirInterior (P : Polygon) (i : ℕ) (σ : ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] 0, rayPt (P.vtx i) σ t ∈ P.filled \ P.boundary

/-- A locally interior direction is nonzero. -/
theorem DirInterior.ne_zero (hi : i < P.n)
    (h : DirInterior P i σ) : σ ≠ 0 := by
  rintro rfl
  obtain ⟨t, ht⟩ := h.exists
  apply ht.2
  simp only [rayPt, zero_mul, add_zero]
  exact ⟨i, hi, Geometry.left_mem_segment _ _⟩

/-! ### The chord -/

/-- The parameter of the far endpoint of the chord of vertex `i` in direction `σ`. -/
noncomputable def chordParam (P : Polygon) (i : ℕ) (σ : ℝ) : ℝ := hitParam P (P.vtx i) σ

/-- The far endpoint of the chord of vertex `i` in direction `σ`. -/
noncomputable def chordEnd (P : Polygon) (i : ℕ) (σ : ℝ) : Point :=
  rayPt (P.vtx i) σ (chordParam P i σ)

/-- The closed chord of vertex `i` in direction `σ`. -/
noncomputable def chordSet (P : Polygon) (i : ℕ) (σ : ℝ) : Set Point :=
  Chazelle.segment (P.vtx i) (chordEnd P i σ)

/-- The open chord: the chord without its two endpoints. -/
noncomputable def openChordSet (P : Polygon) (i : ℕ) (σ : ℝ) : Set Point :=
  rayPt (P.vtx i) σ '' Ioo 0 (chordParam P i σ)

@[simp] theorem chordEnd_fst (P : Polygon) (i : ℕ) (σ : ℝ) :
    (chordEnd P i σ).1 = (P.vtx i).1 + σ * chordParam P i σ := rfl

@[simp] theorem chordEnd_snd (P : Polygon) (i : ℕ) (σ : ℝ) : (chordEnd P i σ).2 = (P.vtx i).2 :=
  rfl

section
variable (hP : P.Simple) (hi : i < P.n) (h : DirInterior P i σ)
include hP hi h

/-- **The chord exists.**  When direction `σ` at vertex `i` is locally interior: the chord
parameter is positive, the far endpoint is on the boundary, and every point of the open chord
is interior. -/
theorem chord_spec :
    0 < chordParam P i σ ∧ chordEnd P i σ ∈ P.boundary ∧
      ∀ t, 0 < t → t < chordParam P i σ → rayPt (P.vtx i) σ t ∈ P.filled \ P.boundary := by
  obtain_u_4
  rw [mem_Ioi] at hu
  obtain ⟨h1⟩ := hit_of_initial hP (h.ne_zero hi) hu fun t ht1 ht2 => hsub (by grind)
  grind [chordEnd, chordParam]

theorem chordParam_pos : 0 < chordParam P i σ :=
  (chord_spec hP hi h).1

theorem chordEnd_mem_boundary : chordEnd P i σ ∈ P.boundary :=
  (chord_spec hP hi h).2.1

/-- The open chord is interior. -/
theorem openChordSet_subset_interior : openChordSet P i σ ⊆ P.filled \ P.boundary := by
  grind [chord_spec, openChordSet]

/-- The far endpoint is not the vertex. -/
theorem chordEnd_ne_vtx : chordEnd P i σ ≠ P.vtx i := by
  grind [chordEnd, chordParam_pos, DirInterior.ne_zero]

end

/-- **Uniqueness of the chord.**  A boundary point of the open ray with no boundary point before
it is the far endpoint of the chord. -/
theorem chordParam_eq_of_first (P : Polygon) (i : ℕ) (σ : ℝ) (ht : 0 < t)
    (hmem : rayPt (P.vtx i) σ t ∈ P.boundary)
    (hfirst : ∀ s, 0 < s → s < t → rayPt (P.vtx i) σ s ∉ P.boundary) : chordParam P i σ = t :=
  hitParam_eq_of_first P (P.vtx i) σ ht hmem hfirst

section
variable (hP : P.Simple) (hi : i < P.n) (h : DirInterior P i σ)
include hP hi h

/-- The chord as the image of the closed parameter interval. -/
theorem chordSet_eq_image :
    chordSet P i σ = rayPt (P.vtx i) σ '' Icc 0 (chordParam P i σ) := by
  have hpos := auto chordParam_pos
  ext p
  unfold chordSet Chazelle.segment
  simp only [mem_ofPred_eq, mem_image, mem_Icc, chordEnd_fst, chordEnd_snd]
  constructor
  · rintro_t
    refine ⟨t * chordParam P i σ, ⟨mul_nonneg ht0 hpos.le, ?_⟩, ?_⟩
    · nlinarith
    grind
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    refine ⟨s / chordParam P i σ, div_nonneg hs0 hpos.le, (div_le_one hpos).2 hs1, ?_⟩
    grind

/-- The closed chord is the open chord with its two endpoints. -/
theorem chordSet_eq_openChordSet_union :
    chordSet P i σ = openChordSet P i σ ∪ {P.vtx i, chordEnd P i σ} := by
  rw [auto chordSet_eq_image]
  ext p
  simp only [openChordSet, mem_union, mem_image, mem_Icc, mem_Ioo, mem_insert_iff,
    mem_singleton_iff]
  grind [chordEnd, chordParam_pos]

/-- Points of the closed chord: the endpoints or interior points. -/
theorem mem_chordSet_cases
    (hp : p ∈ chordSet P i σ) :
    p = P.vtx i ∨ p = chordEnd P i σ ∨ p ∈ P.filled \ P.boundary := by
  grind [openChordSet_subset_interior, chordSet_eq_openChordSet_union]

/-- The chord meets the boundary exactly in its two endpoints. -/
theorem chordSet_inter_boundary :
    chordSet P i σ ∩ P.boundary = {P.vtx i, chordEnd P i σ} := by
  ext p
  simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hp, hb⟩
    rcases auto mem_chordSet_cases with h1 | h1 | h1
    all_goals grind
  · rintro (rfl | rfl)
    · exact ⟨Geometry.left_mem_segment _ _, i, hi, Geometry.left_mem_segment _ _⟩
    · exact ⟨Geometry.right_mem_segment _ _, auto chordEnd_mem_boundary⟩

end

/-! ### The right chord and the half-open scan -/

/-! ### Abstract horizontal chords and their intersections -/

/-- The closed horizontal segment at height `y` between abscissae `a` and `b`. -/
def hseg (y a b : ℝ) : Set Point := {p | p.2 = y ∧ a ≤ p.1 ∧ p.1 ≤ b}

/-- A horizontal chord of `P`: a horizontal segment `[a, b] × {y}` with `a < b`, both
endpoints on the boundary, and the open part interior. -/
structure IsHChord (P : Polygon) (y a b : ℝ) : Prop where
  lt : a < b
  left_mem : ((a, y) : Point) ∈ P.boundary
  right_mem : ((b, y) : Point) ∈ P.boundary
  open_int : ∀ x, a < x → x < b → ((x, y) : Point) ∈ P.filled \ P.boundary

/-- **Two horizontal chords are equal or meet only in common endpoints.** -/
theorem hchord_inter (h : IsHChord P y a b)
    (h' : IsHChord P y' a' b') (hp : p ∈ hseg y a b) (hp' : p ∈ hseg y' a' b') :
    (y = y' ∧ a = a' ∧ b = b') ∨
      ((p = (a, y) ∨ p = (b, y)) ∧ (p = (a', y') ∨ p = (b', y'))) := by
  obtain ⟨hpy, hpa, hpb⟩ := hp
  obtain ⟨hpy', hpa'⟩ := hp'
  have hyy := hpy.symm.trans hpy'
  subst hyy
  -- is `p` an endpoint of the first chord?
  by_cases hend : p.1 = a ∨ p.1 = b
  · -- then `p` is on the boundary, hence not in the open part of the second chord
    have hpb : p ∈ P.boundary := by
      grind [IsHChord.left_mem, IsHChord.right_mem]
    right
    refine ⟨?_, ?_⟩
    · grind
    · by_contra hne
      push Not at hne
      have := auto h'.open_int p.1
      grind
  · -- `p` is in the open part of the first chord, hence interior
    push Not at hend
    have ha : a < p.1 := by grind
    have hb : p.1 < b := lt_of_le_of_ne hpb hend.2
    have hint := h.open_int p.1 ha hb
    have ha' : a' < p.1 := by
      grind [IsHChord.left_mem]
    have hb' : p.1 < b' := by
      grind [IsHChord.right_mem]
    left
    refine_rfl_3
    · -- `a'` is not in the open part of the first chord, and `a' < p.1 < b`, so `a' ≤ a`;
      -- symmetrically `a ≤ a'`
      apply le_antisymm
      · by_contra hlt
        push Not at hlt
        exact (h'.open_int a hlt (ha.trans hb')).2 h.left_mem
      · by_contra hlt
        push Not at hlt
        exact (h.open_int a' hlt (ha'.trans hb)).2 h'.left_mem
    · apply le_antisymm
      · by_contra hlt
        push Not at hlt
        exact (h.open_int b' (ha.trans hb') hlt).2 h'.right_mem
      · by_contra hlt
        push Not at hlt
        exact (h'.open_int b (ha'.trans hb) hlt).2 h.right_mem

/-- A horizontal segment `segment a b` (with `a.2 = b.2`) is an `hseg`. -/
theorem segment_horizontal_eq_hseg {a b : Point} (hab : a.2 = b.2) :
    Chazelle.segment a b = hseg a.2 (min a.1 b.1) (max a.1 b.1) := by
  ext p
  unfold hseg Chazelle.segment
  simp only [mem_ofPred_eq]
  constructor
  · rintro_t
    simp only
    refine ⟨by grind, ?_, ?_⟩
    · rcases le_total a.1 b.1 with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; nlinarith
    · rcases le_total a.1 b.1 with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
  · rintro ⟨hy, h1, h2⟩
    by_cases heq : a.1 = b.1
    · refine ⟨0, le_rfl, zero_le_one, ?_⟩
      grind
    · refine ⟨(p.1 - a.1) / (b.1 - a.1), ?_, ?_, ?_⟩
      · rcases lt_or_gt_of_ne heq with h | h
        · rw [min_eq_left h.le] at h1
          exact div_nonneg (by linarith) (by linarith)
        · rw [max_eq_left h.le] at h2
          exact div_nonneg_of_nonpos (by linarith) (by linarith)
      · rcases lt_or_gt_of_ne heq with h | h
        · rw [max_eq_right h.le] at h2
          rw [div_le_one (by linarith)]; linarith
        · rw [div_le_one_of_neg (by linarith)]; grind
      grind

/-- The chord of a vertex, as a horizontal segment between its two abscissae. -/
theorem chordSet_eq_hseg (P : Polygon) (i : ℕ) (σ : ℝ) :
    chordSet P i σ = hseg (P.vtx i).2 (min (P.vtx i).1 (chordEnd P i σ).1)
      (max (P.vtx i).1 (chordEnd P i σ).1) :=
  segment_horizontal_eq_hseg (chordEnd_snd P i σ).symm

/-- **The chord of a vertex is a horizontal chord.** -/
theorem isHChord_chord (hP : P.Simple) (hi : i < P.n)
    (hσ : σ = 1 ∨ σ = -1) (h : DirInterior P i σ) :
    IsHChord P (P.vtx i).2 (min (P.vtx i).1 (chordEnd P i σ).1)
      (max (P.vtx i).1 (chordEnd P i σ).1) := by
  obtain ⟨hpos, hend, hint⟩ := auto chord_spec
  have hv : ((P.vtx i).1, (P.vtx i).2) = P.vtx i := rfl
  have he : ((chordEnd P i σ).1, (P.vtx i).2) = chordEnd P i σ := rfl
  have hvb : P.vtx i ∈ P.boundary := ⟨i, hi, Geometry.left_mem_segment _ _⟩
  rcases hσ with rfl | rfl
  · have hlt : (P.vtx i).1 < (chordEnd P i 1).1 := by grind [chordEnd]
    rw [min_eq_left hlt.le, max_eq_right hlt.le]
    refine ⟨hlt, hv ▸ hvb, he ▸ hend, fun x hx1 hx2 => ?_⟩
    have := hint (x - (P.vtx i).1) (by linarith) (by simp only [chordEnd_fst, one_mul] at hx2; linarith)
    simp only [rayPt, one_mul, add_sub_cancel] at this
    exact this
  · have hlt : (chordEnd P i (-1)).1 < (P.vtx i).1 := by
      grind [chordEnd]
    rw [min_eq_right hlt.le, max_eq_left hlt.le]
    refine ⟨hlt, he ▸ hend, hv ▸ hvb, fun x hx1 hx2 => ?_⟩
    have := hint ((P.vtx i).1 - x) (by linarith)
      (by simp only [chordEnd_fst, neg_one_mul] at hx1; linarith)
    simp only [rayPt, neg_one_mul, neg_sub, add_sub_cancel] at this
    exact this

/-- The endpoints of `chordSet`, seen through `hseg`. -/
theorem hseg_endpoints_eq (P : Polygon) (i : ℕ) (σ : ℝ) :
    ({((min (P.vtx i).1 (chordEnd P i σ).1), (P.vtx i).2),
        ((max (P.vtx i).1 (chordEnd P i σ).1), (P.vtx i).2)} : Set Point) =
      {P.vtx i, chordEnd P i σ} := by
  grind [chordEnd]

section
variable (hP : P.Simple) (hi : i < P.n) (hj : j < P.n) (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
  (hiσ : DirInterior P i σ) (hjτ : DirInterior P j τ)
include hP hi hj hσ hτ hiσ hjτ

/-- **Chord intersection.**  Two vertex chords (in locally interior directions) are equal as
sets, or every common point is an endpoint of both. -/
theorem chordSet_inter
    (hp : p ∈ chordSet P i σ ∩ chordSet P j τ) :
    chordSet P i σ = chordSet P j τ ∨
      (p ∈ ({P.vtx i, chordEnd P i σ} : Set Point) ∧
        p ∈ ({P.vtx j, chordEnd P j τ} : Set Point)) := by
  obtain ⟨hp1, hp2⟩ := hp
  rw [chordSet_eq_hseg] at hp1 hp2
  rcases hchord_inter (auto isHChord_chord) (auto isHChord_chord) hp1 hp2 with
    ⟨hy, ha, hb⟩ | ⟨h1, h2⟩
  all_goals grind [hseg_endpoints_eq, chordSet_eq_hseg]

/-- **Chord disjointness.**  Two distinct vertex chords meet only in points that are endpoints
of both. -/
theorem chord_inter
    (hne : chordSet P i σ ≠ chordSet P j τ) :
    chordSet P i σ ∩ chordSet P j τ ⊆
      ({P.vtx i, chordEnd P i σ} : Set Point) ∩ {P.vtx j, chordEnd P j τ} := by
  grind [chordSet_inter]

end

/-! ### The set of all chords -/

/-- The set of all vertex chords of `P` (in locally interior directions). -/
def chords (P : Polygon) : Set (Set Point) :=
  {S | ∃ i σ, i < P.n ∧ (σ = 1 ∨ σ = -1) ∧ DirInterior P i σ ∧ S = chordSet P i σ}

theorem chords_subset_image (P : Polygon) :
    chords P ⊆ (fun x => chordSet P x.1 x.2) ''
      ((↑(Finset.range P.n)) ×ˢ ({1, -1} : Set ℝ)) := by
  rintro S ⟨i, σ, hi, hσ, -, rfl⟩
  refine ⟨(i, σ), ⟨by simpa using hi, ?_⟩, rfl⟩
  exact hσ

theorem chords_finite (P : Polygon) : (chords P).Finite :=
  ((Finset.range P.n).finite_toSet.prod ((finite_singleton (-1 : ℝ)).insert 1)).image _
    |>.subset (chords_subset_image P)

/-- **At most `2 n` chords.** -/
theorem chords_ncard_le (P : Polygon) : (chords P).ncard ≤ 2 * P.n := by
  have hfin :=
    (Finset.range P.n).finite_toSet.prod ((finite_singleton (-1 : ℝ)).insert 1)
  calc (chords P).ncard
      ≤ ((fun x : ℕ × ℝ => chordSet P x.1 x.2) ''
          ((↑(Finset.range P.n)) ×ˢ ({1, -1} : Set ℝ))).ncard :=
        ncard_le_ncard (chords_subset_image P) (hfin.image _)
    _ ≤ ((↑(Finset.range P.n) : Set ℕ) ×ˢ ({1, -1} : Set ℝ)).ncard := ncard_image_le hfin
    _ = 2 * P.n := by
        rw [ncard_prod, ncard_coe_finset, Finset.card_range, auto ncard_pair, mul_comm]

/-- Every chord is a closed segment with boundary endpoints and interior open part. -/
theorem chords_spec (hP : P.Simple) (hS : S ∈ chords P) :
    ∃ i σ, i < P.n ∧ (σ = 1 ∨ σ = -1) ∧ DirInterior P i σ ∧ S = chordSet P i σ ∧
      IsHChord P (P.vtx i).2 (min (P.vtx i).1 (chordEnd P i σ).1)
        (max (P.vtx i).1 (chordEnd P i σ).1) := by
  grind [chords, isHChord_chord]

/-- Every chord is closed. -/
theorem chords_isClosed (hS : S ∈ chords P) : IsClosed S := by
  obtain ⟨i, σ, -, -, -, rfl⟩ := hS
  exact Geometry.isClosed_segment _ _
