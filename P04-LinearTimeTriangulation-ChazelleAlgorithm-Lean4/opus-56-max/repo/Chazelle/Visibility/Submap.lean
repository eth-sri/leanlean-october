module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Visibility.Map
public import Chazelle.Existence.Arc

/-!
# Submaps of the horizontal visibility map: chord separation and exact splitting

A *submap* is a set `S ⊆ chords P` of vertex chords of a simple polygon `P`.  Its free set
`freeOf P S` is the interior `P.filled \ P.boundary` minus the chords of `S`, and its
*regions* `regionsOf P S` are the connected components of the free set (so
`regions P = regionsOf P (chords P)`).

* `chord_separates` (Chazelle's Lemma 2.1, interior version): for `c ∈ S` and an interior
  point `z` of `c`, the points `z ± (0, ε)` lie in the free set of `S` and in *different*
  regions.  The proof builds the closed walk `arcPoly` from the chord and one boundary arc of
  `P` between its endpoints; its boundary lies in `P.boundary ∪ c`, so the crossing parity of
  this walk is constant on every region, while it flips across the chord (`parity_flip`).
* `regionsOf_insert` (exact splitting): adding a chord `c ∉ S` to `S` replaces the unique
  region `R` containing the open chord by exactly two regions `R₁ ≠ R₂` with
  `R₁ ∪ R₂ = R \ c`, and leaves the other regions unchanged.
* `ncard_regionsOf`: a submap with `k` chords has exactly `k + 1` regions; in particular
  `regions_ncard : (regions P).ncard = (chords P).ncard + 1 ≤ 2 n + 1`.
-/

namespace Chazelle.Visibility

@[expose] public section

open Set Filter Topology Metric Chazelle.Jordan

/-! ### Regions of a submap -/

variable {P : Polygon} {S T : Set (Set Point)} {z p q w w' z₀ u : Point} {C D c d U R : Set Point}
  {i m k : ℕ} {σ r τ s r' : ℝ}

/-- The free set of the submap `S`: the interior of `P` minus the chords of `S`. -/
def freeOf (P : Polygon) (S : Set (Set Point)) : Set Point :=
  (P.filled \ P.boundary) \ ⋃₀ S

/-- The regions of the submap `S`: the connected components of its free set. -/
def regionsOf (P : Polygon) (S : Set (Set Point)) : Set (Set Point) :=
  {C | ∃ z ∈ freeOf P S, C = connectedComponentIn (freeOf P S) z}

/-- The union of a set of chords is closed. -/
theorem isClosed_sUnion_of_subset_chords
    (hS : S ⊆ chords P) : IsClosed (⋃₀ S) :=
  ((chords_finite P).subset hS).isClosed_sUnion fun _ h => chords_isClosed (hS h)

/-- The free set of a submap is open. -/
theorem isOpen_freeOf (hP : P.Simple) (hS : S ⊆ chords P) :
    IsOpen (freeOf P S) :=
  (isOpen_filled_sdiff_boundary hP).sdiff (isClosed_sUnion_of_subset_chords hS)

theorem freeOf_anti (P : Polygon) (h : S ⊆ T) :
    freeOf P T ⊆ freeOf P S :=
  fun _ hp => ⟨hp.1, fun hm => hp.2 (sUnion_mono h hm)⟩

theorem freeOf_insert (P : Polygon) (c : Set Point) (S : Set (Set Point)) :
    freeOf P (insert c S) = freeOf P S \ c := by
  grind [freeOf]

theorem mem_regionsOf (hz : z ∈ freeOf P S) :
    connectedComponentIn (freeOf P S) z ∈ regionsOf P S := ⟨z, hz, rfl⟩

/-- Every region of a submap is open. -/
theorem regionsOf_open (hP : P.Simple) (hS : S ⊆ chords P)
 (hC : C ∈ regionsOf P S) : IsOpen C := by
  obtain_z_4
  exact (isOpen_freeOf hP hS).connectedComponentIn

section
variable (hC : C ∈ regionsOf P S)
include hC

/-- Every region of a submap is nonempty. -/
theorem regionsOf_nonempty : C.Nonempty := by
  obtain ⟨z, hz, rfl⟩ := hC
  exact ⟨z, mem_connectedComponentIn hz⟩

/-- Every region of a submap is preconnected. -/
theorem regionsOf_isPreconnected : IsPreconnected C := by
  obtain_z_4
  exact isPreconnected_connectedComponentIn

/-- Every region of a submap lies in the free set. -/
theorem regionsOf_subset : C ⊆ freeOf P S := by
  obtain_z_4
  exact connectedComponentIn_subset _ _

/-- A region is the component of each of its points. -/
theorem regionsOf_eq_component
    (hp : p ∈ C) :
    C = connectedComponentIn (freeOf P S) p := by
  obtain_z_4
  exact connectedComponentIn_eq hp

/-- Two regions of a submap are equal or disjoint. -/
theorem regionsOf_eq_or_disjoint
    (hD : D ∈ regionsOf P S) : C = D ∨ Disjoint C D := by
  by_cases h : Disjoint C D
  · grind
  · left
    obtain ⟨p, hpC, hpD⟩ := not_disjoint_iff.1 h
    rw [regionsOf_eq_component hC hpC, regionsOf_eq_component hD hpD]

/-- Two distinct regions of a submap are disjoint. -/
theorem regionsOf_disjoint_of_ne
    (hD : D ∈ regionsOf P S) (hne : C ≠ D) : Disjoint C D :=
  (regionsOf_eq_or_disjoint hC hD).resolve_left hne

end

/-- The empty submap has a single region, the whole interior. -/
theorem regionsOf_empty (hP : P.Simple) :
    regionsOf P ∅ = {P.filled \ P.boundary} := by
  ext C
  simp only [regionsOf, mem_ofPred_eq, mem_singleton_iff, show freeOf P ∅ = P.filled \ P.boundary by
      simp [freeOf]]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (filled_sdiff_boundary_connected hP).connectedComponentIn hz
  · rintro rfl
    obtain ⟨z, hz⟩ := filled_sdiff_boundary_nonempty hP
    exact ⟨z, hz, ((filled_sdiff_boundary_connected hP).connectedComponentIn hz).symm⟩

/-! ### Chords: elementary facts -/

/-- Every chord is horizontal: all its points share the ordinate of any of them. -/
theorem chords_snd_eq (hc : c ∈ chords P)
    (hp : p ∈ c) (hq : q ∈ c) : p.2 = q.2 := by
  obtain ⟨i, σ, -, -, -, rfl⟩ := hc
  rw [chordSet_eq_hseg] at hp hq
  rw [hp.1, hq.1]

section
variable (hP : P.Simple)
include hP

/-- A chord lies in the filled region. -/
theorem chords_subset_filled (hc : c ∈ chords P) :
    c ⊆ P.filled := by
  obtain ⟨i, σ, hi, -, h, rfl⟩ := hc
  exact auto chordSet_subset_filled

/-- Two distinct chords meet only in boundary points. -/
theorem chords_inter_subset_boundary
    (hc : c ∈ chords P) (hd : d ∈ chords P) (hne : c ≠ d) : c ∩ d ⊆ P.boundary := by
  obtain ⟨i, σ, hi, hσ, hiσ, rfl⟩ := hc
  obtain ⟨j, τ, hj, hτ, hjτ, rfl⟩ := hd
  intro p hp
  rcases chordSet_inter hP hi hj hσ hτ hiσ hjτ hp with h | ⟨h, -⟩
  · grind
  · rcases h with rfl | rfl
    · exact Existence.vtx_mem_boundary P hi
    · exact auto chordEnd_mem_boundary

/-- The interior part of a chord lies in the free set of every submap not containing it. -/
theorem chord_sdiff_subset_freeOf
    (hS : S ⊆ chords P) (hc : c ∈ chords P) (hcS : c ∉ S) :
    c \ P.boundary ⊆ freeOf P S := by
  rintro p ⟨hp, hpb⟩
  refine ⟨⟨chords_subset_filled hP hc hp, hpb⟩, ?_⟩
  rintro ⟨d, hd, hpd⟩
  exact hpb (chords_inter_subset_boundary hP hc (hS hd) (by grind) (by grind))

/-- The interior part of a chord is the open chord. -/
theorem chordSet_sdiff_boundary (hi : i < P.n)
    (h : DirInterior P i σ) : chordSet P i σ \ P.boundary = openChordSet P i σ := by
  ext p
  constructor
  · rintro ⟨hp, hpb⟩
    rw [auto chordSet_eq_openChordSet_union] at hp
    rcases hp with hp | hp
    · omega
    · exfalso
      rcases hp with rfl | rfl
      · exact hpb (Existence.vtx_mem_boundary P hi)
      · exact hpb (auto chordEnd_mem_boundary)
  · intro hp
    refine ⟨?_, (openChordSet_subset_interior hP hi h hp).2⟩
    rw [auto chordSet_eq_openChordSet_union]
    grind

end

/-- The open chord is preconnected. -/
theorem isPreconnected_openChordSet (P : Polygon) (i : ℕ) (σ : ℝ) :
    IsPreconnected (openChordSet P i σ) :=
  isPreconnected_Ioo.image _ (continuous_rayPt _ σ).continuousOn

/-- The open chord is nonempty. -/
theorem openChordSet_nonempty (hP : P.Simple) (hi : i < P.n)
    (h : DirInterior P i σ) : (openChordSet P i σ).Nonempty :=
  ⟨_, ⟨chordParam P i σ / 2, ⟨by linarith [auto chordParam_pos],
    by linarith [auto chordParam_pos]⟩, rfl⟩⟩

/-- The interior part of a chord is nonempty and preconnected. -/
theorem chord_sdiff_nonempty_isPreconnected (hP : P.Simple)
    (hc : c ∈ chords P) : (c \ P.boundary).Nonempty ∧ IsPreconnected (c \ P.boundary) := by
  grind [chordSet_sdiff_boundary, isPreconnected_openChordSet, chords, openChordSet_nonempty]

/-! ### The closed walk made of a chord and a boundary arc -/

/-- The closed walk with vertices `P.vtx i, P.vtx (i+1), …, P.vtx (i+m-1)` (indices mod `n`)
followed by the point `e`. -/
def arcPoly (P : Polygon) (i m : ℕ) (e : Point) : Polygon :=
  ⟨(List.range m).map (fun k => P.vtx ((i + k) % P.n)) ++ [e]⟩

@[simp] theorem arcPoly_n (P : Polygon) (i m : ℕ) (e : Point) : (arcPoly P i m e).n = m + 1 := by
  simp [arcPoly, Polygon.n]

theorem arcPoly_vtx_of_lt (P : Polygon) (i : ℕ) (e : Point) (hk : k < m) :
    (arcPoly P i m e).vtx k = P.vtx ((i + k) % P.n) := by
  grind [Polygon.vtx, arcPoly]

theorem arcPoly_vtx_last (P : Polygon) (i m : ℕ) (e : Point) : (arcPoly P i m e).vtx m = e := by
  grind [Polygon.vtx, arcPoly]

theorem arcPoly_edge_of_lt (P : Polygon) (i : ℕ) (e : Point) (hk : k + 1 < m) :
    (arcPoly P i m e).edge k = P.edge ((i + k) % P.n) := by
  unfold Polygon.edge
  rwd [arcPoly_n, Nat.mod_eq_of_lt (by omega : k + 1 < m + 1), arcPoly_vtx_of_lt,
    arcPoly_vtx_of_lt P i e hk, Existence.mod_add_one_mod]

theorem arcPoly_edge_pen (P : Polygon) (i : ℕ) (e : Point) (hm : 0 < m) :
    (arcPoly P i m e).edge (m - 1) = Chazelle.segment (P.vtx ((i + (m - 1)) % P.n)) e := by
  unfold Polygon.edge
  rwd [arcPoly_n, show m - 1 + 1 = m by omega, Nat.mod_eq_of_lt (by omega : m < m + 1),
    arcPoly_vtx_of_lt, arcPoly_vtx_last]

theorem arcPoly_edge_last (P : Polygon) (i : ℕ) (e : Point) (hm : 0 < m) :
    (arcPoly P i m e).edge m = Chazelle.segment e (P.vtx (i % P.n)) := by
  unfold Polygon.edge
  rw [arcPoly_n, Nat.mod_self, arcPoly_vtx_of_lt P i e hm, arcPoly_vtx_last, Nat.add_zero]

/-- Every edge of the walk other than the last lies in the boundary of `P`, provided the
penultimate edge does. -/
theorem arcPoly_edge_subset_boundary (P : Polygon) (hn : 0 < P.n) (i : ℕ) (e : Point)
    (hm : 0 < m) (hpen : Chazelle.segment (P.vtx ((i + (m - 1)) % P.n)) e ⊆ P.boundary)
    (hk : k < m) : (arcPoly P i m e).edge k ⊆ P.boundary := by
  rcases Nat.lt_or_ge (k + 1) m with h | h
  · rw [arcPoly_edge_of_lt P i e h]
    exact Existence.edge_subset_boundary P (Nat.mod_lt _ hn)
  · have : k = m - 1 := by omega
    subst this
    rw [arcPoly_edge_pen P i e hm]
    omega

/-- The boundary of the walk lies in the boundary of `P` together with the closing segment. -/
theorem arcPoly_boundary_subset (P : Polygon) (hn : 0 < P.n) (i : ℕ) (e : Point)
    (hm : 0 < m) (hpen : Chazelle.segment (P.vtx ((i + (m - 1)) % P.n)) e ⊆ P.boundary) :
    (arcPoly P i m e).boundary ⊆ P.boundary ∪ Chazelle.segment e (P.vtx (i % P.n)) := by
  rintro p ⟨k⟩
  grind [arcPoly_edge_subset_boundary, arcPoly_n, arcPoly_edge_last]

/-! ### Chord separation -/

/-- **The parity flip across a chord.**  For an interior point `z` of the chord of vertex `i`
in direction `σ`, there is a closed walk `Γ` whose boundary lies in `P.boundary ∪ chord`, such
that the points `z ± (0, ε)` (small `ε > 0`) are off the boundary of `Γ` and have different
crossing parities with respect to `Γ`. -/
theorem exists_walk_parity_flip (hP : P.Simple) (hi : i < P.n)
    (h : DirInterior P i σ) (hz : z ∈ chordSet P i σ)
    (hzb : z ∉ P.boundary) :
    ∃ Γ : Polygon, Γ.boundary ⊆ P.boundary ∪ chordSet P i σ ∧
      ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε < ε₀ →
        (z.1, z.2 + ε) ∉ Γ.boundary ∧ (z.1, z.2 - ε) ∉ Γ.boundary ∧
          parity Γ (z.1, z.2 + ε) ≠ parity Γ (z.1, z.2 - ε) := by
  obtain ⟨j, hj, hej⟩ := auto chordEnd_mem_boundary
  set e := chordEnd P i σ with he
  set m := (j + P.n - i) % P.n + 1 with hm
  have hpen : Chazelle.segment (P.vtx ((i + (m - 1)) % P.n)) e ⊆ P.boundary := by
    rw [show (i + (m - 1)) % P.n = j by
        rw [hm, Nat.add_sub_cancel, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show i + (j + P.n - i) = j + P.n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]]
    refine Subset.trans ?_ (Existence.edge_subset_boundary P hj)
    exact Geometry.segment_subset_of_convex (Geometry.segment_convex _ _)
      (Geometry.left_mem_segment _ _) hej
  have hii := Nat.mod_eq_of_lt hi
  refine ⟨arcPoly P i m e, ?_, ?_⟩
  · refine (auto arcPoly_boundary_subset P _ i e _ hpen).trans ?_
    rw [hii, Geometry.segment_comm]
    exact le_rfl
  · have hmn : m < (arcPoly P i m e).n := by grind [arcPoly_n]
    have hsucc : (m + 1) % (arcPoly P i m e).n = 0 := by rw [arcPoly_n, Nat.mod_self]
    have hv0 : (arcPoly P i m e).vtx 0 = P.vtx i := by
      grind [arcPoly_vtx_of_lt]
    exact parity_flip (arcPoly P i m e) hmn (by rwa [auto arcPoly_edge_last P i e, hii, Geometry.segment_comm]) (by
        rw [hsucc, hv0, arcPoly_vtx_last, he, chordEnd_fst]
        intro heq
        have hσ0 := h.ne_zero hi
        have hpos := chordParam_pos hP hi h
        grind) (by grind [arcPoly_vtx_last, Polygon.boundary]) (by
        rw [hsucc, hv0]
        rintro rfl
        exact hzb (Existence.vtx_mem_boundary P hi)) (by grind [arcPoly_edge_subset_boundary, arcPoly_n])

/-- **Chord separation** (Lemma 2.1, interior case).  Let `S ⊆ chords P`, `c ∈ S`, and let `z`
be an interior point of `c`.  Then for all small `ε > 0` the points `z ± (0, ε)` lie in the
free set of `S` and in different regions of `S`. -/
theorem chord_separates (hP : P.Simple) (hS : S ⊆ chords P)
 (hc : c ∈ S) (hz : z ∈ c) (hzb : z ∉ P.boundary) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      (z.1, z.2 + ε) ∈ freeOf P S ∧ (z.1, z.2 - ε) ∈ freeOf P S ∧
        connectedComponentIn (freeOf P S) (z.1, z.2 + ε) ≠
          connectedComponentIn (freeOf P S) (z.1, z.2 - ε) := by
  obtain ⟨i, σ, hi, hσ, h, rfl⟩ := hS hc
  obtain ⟨Γ, hΓ, ε₁, hε₁, hflip⟩ := auto exists_walk_parity_flip
  -- the two points are eventually in the free set
  have_hup
  have hint := (isOpen_filled_sdiff_boundary hP).mem_nhds ⟨chordSet_subset_filled hP hi h hz, hzb⟩
  -- the other chords: a closed set not containing `z`
  have hKn := (isClosed_sUnion_of_subset_chords fun _ hd => hS hd.1).isOpen_compl.mem_nhds (show z ∉ ⋃₀ (S \ {chordSet P i σ}) by
      rintro ⟨d, ⟨hdS, hdc⟩, hzd⟩
      exact hzb (chords_inter_subset_boundary hP (hS hc) (hS hdS) (Ne.symm hdc) (by grind)))
  have hfree : ∀ ε : ℝ, 0 < ε → ∀ p : Point, p.1 = z.1 → p.2 ≠ z.2 →
      p ∈ P.filled \ P.boundary → p ∉ ⋃₀ (S \ {chordSet P i σ}) → p ∈ freeOf P S := by
    intro ε hε p hp1 hp2 hpint hpK
    refine ⟨hpint, ?_⟩
    rintro ⟨d⟩
    grind [chords_snd_eq]
  obtain ⟨ε₀, hε₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (show ∀ᶠ ε in 𝓝[>] 0,
      (z.1, z.2 + ε) ∈ freeOf P S ∧ (z.1, z.2 - ε) ∈ freeOf P S ∧
        connectedComponentIn (freeOf P S) (z.1, z.2 + ε) ≠
          connectedComponentIn (freeOf P S) (z.1, z.2 - ε) by
      filter_upwards [hup.eventually hint, hdn.eventually hint, hup.eventually hKn,
        hdn.eventually hKn, self_mem_nhdsWithin, Ioo_mem_nhdsGT hε₁] with ε h1 h2 h3 h4 h5 h6
      have hp : (z.1, z.2 + ε) ∈ freeOf P S :=
        auto hfree ε h5 _ rfl
      refine ⟨hp, auto hfree ε h5 _ rfl, fun heq => ?_⟩
      obtain ⟨-, -, hpar⟩ := hflip ε h5 h6.2
      apply hpar
      exact parity_eq_of_isPreconnected Γ isPreconnected_connectedComponentIn
        ((connectedComponentIn_subset _ _).trans (by
          intro p hp hpΓ
          rcases hΓ hpΓ with hb | hcc
          · exact hp.1.2 hb
          · exact auto hp.2)) (mem_connectedComponentIn hp)
        (heq ▸ mem_connectedComponentIn (auto hfree ε h5 _ rfl)))
  exact_ε₀

/-! ### Half-disks -/

/-- The open half-disk (for the sup metric: half-square) of radius `r` around `w`, on the side
`τ` (`1` = above, `-1` = below). -/
def halfDisk (w : Point) (r τ : ℝ) : Set Point := ball w r ∩ {p | 0 < τ * (p.2 - w.2)}

theorem mem_halfDisk_iff :
    p ∈ halfDisk w r τ ↔ (|p.1 - w.1| < r ∧ |p.2 - w.2| < r) ∧ 0 < τ * (p.2 - w.2) := by
  simp only [halfDisk, mem_inter_iff, mem_ofPred_eq, mem_ball_iff_abs]

theorem halfDisk_subset_ball (w : Point) (r τ : ℝ) : halfDisk w r τ ⊆ ball w r :=
  inter_subset_left

theorem convex_halfDisk (w : Point) (r τ : ℝ) : Convex ℝ (halfDisk w r τ) := by
  refine (convex_ball w r).inter ?_
  intro_p
  rcases ha.lt_or_eq with ha' | ha'
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hp) (mul_nonneg hb hq.le)
  · rw [← ha', zero_add] at hab
    subst hab
    rw [← ha', zero_mul, zero_add, one_mul]
    omega

theorem isPreconnected_halfDisk (w : Point) (r τ : ℝ) : IsPreconnected (halfDisk w r τ) :=
  (convex_halfDisk w r τ).isPreconnected

/-- The point at signed vertical distance `s` from `w` lies in the half-disk. -/
theorem vert_mem_halfDisk (hτ : τ = 1 ∨ τ = -1) (hs0 : 0 < s)
    (hsr : s < r) : ((w.1, w.2 + τ * s)) ∈ halfDisk w r τ := by
  rw [mem_halfDisk_iff]
  simp only [sub_self, abs_zero, add_sub_cancel_left]
  rcases_hτ

/-- A half-disk around a point at the same height, inside the ball, is inside the half-disk. -/
theorem halfDisk_mono (hh : w'.2 = w.2) (hb : ball w' r' ⊆ ball w r) :
    halfDisk w' r' τ ⊆ halfDisk w r τ := by
  grind [halfDisk]

/-- Two half-disks on the same side, centred at the same height and at horizontal distance
less than the first radius, meet. -/
theorem halfDisk_inter_nonempty (hτ : τ = 1 ∨ τ = -1)
    (hh : w'.2 = w.2) (hx : |w'.1 - w.1| < r) (hr' : 0 < r') :
    (halfDisk w r τ ∩ halfDisk w' r' τ).Nonempty := by
  set_s

/-! ### Exact splitting -/

/-- A half-disk at a chord point, inside the free set of `S`, avoids the chord and so lies in
the free set of `insert c S`. -/
theorem halfDisk_subset_freeOf_insert
    (hc : c ∈ chords P) (hw : w ∈ c) (hball : ball w r ⊆ freeOf P S) :
    halfDisk w r τ ⊆ freeOf P (insert c S) := by
  rintro p ⟨hp1⟩
  grind [chords_snd_eq, freeOf]

/-- A preconnected subset of the free set meeting a region lies in it. -/
theorem subset_regionsOf_of_inter
    (hU : U ∈ regionsOf P S) {T : Set Point} (hT : IsPreconnected T) (hTS : T ⊆ freeOf P S)
    (hne : (T ∩ U).Nonempty) : T ⊆ U := by
  obtain ⟨q, hqT, hqU⟩ := hne
  rw [regionsOf_eq_component hU hqU]
  exact hT.subset_connectedComponentIn hqT hTS

section
variable (hP : P.Simple) (hc : c ∈ chords P) (hR : IsOpen R) (hcR : c \ P.boundary ⊆ R)
include hP hc hR hcR

/-- Around every interior point of a chord `c` inside an open set `R` there is a ball inside
`R` whose points at the height of the chord lie on `c`. -/
theorem exists_ball_chord
    (hw : w ∈ c \ P.boundary) :
    ∃ r > 0, ball w r ⊆ R ∧ ∀ p ∈ ball w r, p.2 = w.2 → p ∈ c := by
  obtain ⟨i, σ, hi, hσ, h, rfl⟩ := hc
  obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.1 hR w (hcR hw)
  rw [auto chordSet_sdiff_boundary] at hw
  obtain ⟨t, ⟨ht0⟩, rfl⟩ := hw
  refine ⟨min r₁ (min t (chordParam P i σ - t)), by grind,
    (ball_subset_ball (min_le_left _ _)).trans hball, fun p hp hp2 => ?_⟩
  rw [mem_ball_iff_abs] at hp
  have h1 : |p.1 - ((P.vtx i).1 + σ * t)| < t :=
    by grind
  have h2 : |p.1 - ((P.vtx i).1 + σ * t)| < chordParam P i σ - t :=
    by grind
  rw [abs_lt] at h1 h2
  have hσσ : σ * σ = 1 := by grind
  have hmem : p ∈ openChordSet P i σ := by
    refine ⟨t + σ * (p.1 - ((P.vtx i).1 + σ * t)), ⟨?_, ?_⟩, ?_⟩
    · rcases hσ with rfl | rfl <;> linarith
    · rcases hσ with rfl | rfl <;> linarith
    grind
  rw [auto chordSet_eq_openChordSet_union]
  grind

/-- **Half-disks on one side of a chord all lie in the same region.**  Let `R` be an open set
containing the interior part of the chord `c` and contained in the free set of `S`, and let
`U` be a region of `insert c S`.  If some half-disk (on side `τ`, inside `R`) at an interior
point of `c` lies in `U`, then every such half-disk does. -/
theorem halfDisk_all
    (hRS : R ⊆ freeOf P S) (hU : U ∈ regionsOf P (insert c S))
    (hτ : τ = 1 ∨ τ = -1)
    (hex : ∃ w ∈ c \ P.boundary, ∃ r > 0, ball w r ⊆ R ∧ halfDisk w r τ ⊆ U) :
    ∀ w ∈ c \ P.boundary, ∀ r > 0, ball w r ⊆ R → halfDisk w r τ ⊆ U := by
  -- a half-disk inside `R` meeting `U` lies in `U`
  have key : ∀ w ∈ c, ∀ r : ℝ, ball w r ⊆ R → (halfDisk w r τ ∩ U).Nonempty →
      halfDisk w r τ ⊆ U := by grind [subset_regionsOf_of_inter, isPreconnected_halfDisk, halfDisk_subset_freeOf_insert]
  obtain ⟨i, σ, hi, hσ, h, rfl⟩ := hc
  have hσ1 : |σ| = 1 := by grind
  rw [auto chordSet_sdiff_boundary] at hcR hex ⊢
  set v := P.vtx i
  set L := chordParam P i σ
  set T := {t | ∃ r > 0, ball (rayPt v σ t) r ⊆ R ∧ halfDisk (rayPt v σ t) r τ ⊆ U}
    with hT
  -- `T` is open
  have hTopen : IsOpen T := by
    rw [Metric.isOpen_iff]
    rintro t ⟨r, hr, hb, hU'⟩
    refine ⟨r / 2, half_pos hr, fun t' ht' => ?_⟩
    rw [mem_ball, Real.dist_eq] at ht'
    have hb' : ball (rayPt v σ t') (r / 2) ⊆ ball (rayPt v σ t) r := by
      intro p hp
      rw [mem_ball_iff_abs] at hp ⊢
      simp only [rayPt_fst, rayPt_snd] at hp ⊢
      refine ⟨?_, by grind⟩
      rw [show p.1 - (v.1 + σ * t) = (p.1 - (v.1 + σ * t')) + σ * (t' - t) by ring]
      calc |(p.1 - (v.1 + σ * t')) + σ * (t' - t)|
          ≤ |p.1 - (v.1 + σ * t')| + |σ * (t' - t)| := abs_add_le _ _
        _ < r / 2 + r / 2 := by
            grind
        _ = r := by ring
    exact ⟨r / 2, half_pos hr, hb'.trans hb,
      (halfDisk_mono (w := rayPt v σ t) (w' := rayPt v σ t') rfl hb').trans hU'⟩
  -- `T` is relatively closed in the parameter interval
  rintro w ⟨t, ht, rfl⟩ r hr hb
  obtain ⟨r₁, hr₁, -, hU'⟩ := (isPreconnected_Ioo.subset_of_closure_inter_subset hTopen (by
        obtain ⟨w, ⟨t, ht, rfl⟩, r, hr, hb, hU'⟩ := hex
        exact ⟨t, ht, r, hr, hb, hU'⟩) (by
        rintro t ⟨htc, ht⟩
        set w := rayPt v σ t with hw
        obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hR w (hcR ⟨t, ht, rfl⟩)
        obtain ⟨t', ht'T, htt'⟩ := Metric.mem_closure_iff.1 htc (r / 2) (half_pos hr)
        obtain ⟨r', hr', -, hU'⟩ := ht'T
        rw [Real.dist_eq] at htt'
        refine ⟨r, hr, hb, key w (by
            rw [auto chordSet_eq_image]
            grind) r hb ?_⟩
        · obtain ⟨p, hp1, hp2⟩ := auto halfDisk_inter_nonempty hτ _ (show |(rayPt v σ t').1 - w.1| < r by
              grind)
          exact ⟨p, hp1, hU' hp2⟩)) ht
  refine key _ (show rayPt v σ t ∈ chordSet P i σ by
      rw [auto chordSet_eq_image]
      grind) r hb ?_
  · obtain ⟨p, hp1, hp2⟩ := halfDisk_inter_nonempty hτ rfl (by simpa using hr) hr₁
    exact ⟨p, hp1, hU' hp2⟩

end

set_option hygiene false

local macro "have_hA_8" : tactic => `(tactic| (
    have hA'eq : A' = A \ c := freeOf_insert P c S
    have hcR : c \ P.boundary ⊆ R :=
      (chord_sdiff_nonempty_isPreconnected hP hc).2.subset_connectedComponentIn hz₀
        (auto chord_sdiff_subset_freeOf)
    have hRopen : IsOpen R := (isOpen_freeOf hP hS).connectedComponentIn))

section
variable (hP : P.Simple) (hS : S ⊆ chords P)
include hP hS

/-- **Every region of `insert c S` inside the region `R` of `c` contains a half-disk at an
interior point of `c`.** -/
theorem exists_halfDisk_subset
    (hc : c ∈ chords P) (hcS : c ∉ S)
    (hz₀ : z₀ ∈ c \ P.boundary) (hU : U ∈ regionsOf P (insert c S))
    (huU : u ∈ U) (huR : u ∈ connectedComponentIn (freeOf P S) z₀) :
    ∃ w ∈ c \ P.boundary, ∃ r > 0, ∃ τ, (τ = 1 ∨ τ = -1) ∧
      ball w r ⊆ connectedComponentIn (freeOf P S) z₀ ∧ halfDisk w r τ ⊆ U := by
  set A := freeOf P S with hA
  set A' := freeOf P (insert c S) with hA'
  set R := connectedComponentIn A z₀ with hR
  have_hA_8
  have hRA : R ⊆ A := connectedComponentIn_subset _ _
  have hUA' : U ⊆ A' := regionsOf_subset hU
  have hUeq : U = connectedComponentIn A' u := regionsOf_eq_component hU huU
  -- limit points of `U` in `A'` lie in `U`
  have hex : ∃ w ∈ c \ P.boundary, w ∈ closure U := by
    by_contra hno
    push Not at hno
    have hRU : R ⊆ U :=
      isPreconnected_connectedComponentIn.subset_of_closure_inter_subset (regionsOf_open hP (insert_subset hc hS) hU) ⟨u, huR, huU⟩ (by
        rintro p ⟨hpc, hpR⟩
        refine (show closure U ∩ A' ⊆ U by
            have := ((regionsOf_isPreconnected hU).subset_closure (subset_inter subset_closure hUA')
                  inter_subset_left).subset_connectedComponentIn ⟨subset_closure huU, hUA' huU⟩ inter_subset_right
            grind) ⟨hpc, ?_⟩
        rw [hA'eq]
        refine ⟨hRA hpR, fun hpcc => ?_⟩
        exact hno p ⟨hpcc, (hRA hpR).1.2⟩ hpc)
    grind
  obtain ⟨w, hw, hwc⟩ := hex
  obtain ⟨r, hr, hb, hline⟩ := auto exists_ball_chord
  obtain_q
  · grind
  · refine subset_regionsOf_of_inter hU (isPreconnected_halfDisk _ _ _)
      (halfDisk_subset_freeOf_insert hc hw.1 (hb.trans hRA)) ⟨q, ⟨hqb, ?_⟩, hqU⟩
    simp only [mem_ofPred_eq]
    rcases lt_or_gt_of_ne (show q.2 ≠ w.2 by grind) with hlt | hlt
    · rw [ite_eq_right (not_lt.2 hlt.le)]; linarith
    · rw [ite_eq_left hlt]; linarith

/-- **Exact splitting.**  Adding a chord `c ∉ S` to a submap `S ⊆ chords P` replaces the region
`R` of `S` containing the interior of `c` by exactly two regions `R₁ ≠ R₂` with
`R₁ ∪ R₂ = R \ c`, and leaves every other region unchanged. -/
theorem regionsOf_insert
    (hc : c ∈ chords P) (hcS : c ∉ S) :
    ∃ R ∈ regionsOf P S, c \ P.boundary ⊆ R ∧ ∃ R₁ R₂, R₁ ≠ R₂ ∧ R₁ ∪ R₂ = R \ c ∧
      R₁ ∈ regionsOf P (insert c S) ∧ R₂ ∈ regionsOf P (insert c S) ∧
      regionsOf P (insert c S) = (regionsOf P S \ {R}) ∪ {R₁, R₂} := by
  obtain ⟨z₀, hz₀⟩ := (chord_sdiff_nonempty_isPreconnected hP hc).1
  set A := freeOf P S with hA
  set A' := freeOf P (insert c S) with hA'
  set R := connectedComponentIn A z₀ with hR
  have hA'A : A' ⊆ A := freeOf_anti P (subset_insert c S)
  have_hA_8
  have_hRA
  have hhalf : ∀ τ, halfDisk z₀ r₀ τ ⊆ A' := fun τ =>
    halfDisk_subset_freeOf_insert hc hz₀.1 (hb₀.trans hRA)
  have hRτ : ∀ τ, (τ = 1 ∨ τ = -1) → connectedComponentIn A' (pt τ) ∈ regionsOf P (insert c S) :=
    fun τ hτ => mem_regionsOf ((show ∀ τ, (τ = 1 ∨ τ = -1) → pt τ ∈ A' by grind) τ hτ)
  have_hsubR
  -- every region of `insert c S` meeting `R` is one of the two
  have hcases : ∀ U ∈ regionsOf P (insert c S), (U ∩ R).Nonempty →
      U = connectedComponentIn A' (pt 1) ∨ U = connectedComponentIn A' (pt (-1)) := by
    intro U hU ⟨u, huU, huR⟩
    obtain ⟨w, hw, r, hr, τ, hτ, hb, hsub⟩ :=
      auto exists_halfDisk_subset
    have hUeq : U = connectedComponentIn A' (pt τ) := regionsOf_eq_component hU ((halfDisk_all hP hc hRopen hcR hRA hU hτ ⟨w, hw, r, hr, hb, hsub⟩ z₀ hz₀ r₀ hr₀ hb₀) (hpt τ hτ))
    rcases_hτ
  -- the two regions differ
  have hother : ∀ U ∈ regionsOf P S, U ≠ R → U ∈ regionsOf P (insert c S) := by
    intro U hU hUR
    rcases id hU with ⟨u, hu, rfl⟩
    have hdisj : Disjoint (connectedComponentIn A u) R := regionsOf_disjoint_of_ne hU (mem_regionsOf (chord_sdiff_subset_freeOf hP hS hc hcS hz₀)) hUR
    have hUA' : connectedComponentIn A u ⊆ A' := by
      intro p hp
      rw [hA'eq]
      refine ⟨connectedComponentIn_subset _ _ hp, fun hpc => ?_⟩
      have hpR := hcR ⟨hpc, (connectedComponentIn_subset _ _ hp).1.2⟩
      grind
    refine ⟨u, hUA' (mem_connectedComponentIn hu), ?_⟩
    apply Subset.antisymm
    · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hu) hUA'
    · exact connectedComponentIn_mono u hA'A
  refine ⟨R, mem_regionsOf (chord_sdiff_subset_freeOf hP hS hc hcS hz₀), hcR, connectedComponentIn A' (pt 1), connectedComponentIn A' (pt (-1)), by
      obtain ⟨ε₀, hε₀, hsep⟩ :=
        chord_separates hP (insert_subset hc hS) (mem_insert c S) hz₀.1 hz₀.2
      set ε := min ε₀ r₀ / 2 with hε
      have_hε0_2
      have hε2 : ε < r₀ := by grind
      obtain ⟨-, -, hdiff⟩ := auto hsep ε
      intro heq
      apply hdiff
      calc connectedComponentIn (freeOf P (insert c S)) (z₀.1, z₀.2 + ε)
          = connectedComponentIn A' (pt 1) := (connectedComponentIn_eq (by
          apply_τ_2
          grind)).symm
        _ = connectedComponentIn A' (pt (-1)) := heq
        _ = connectedComponentIn (freeOf P (insert c S)) (z₀.1, z₀.2 - ε) :=
            connectedComponentIn_eq (by
          apply_τ
          grind),
    ?_, hRτ 1 (Or.inl rfl), by grind, ?_⟩
  · apply Subset.antisymm
    · rintro p (hp | hp)
      · exact ⟨hRτR 1 (Or.inl rfl) hp, ((hA'eq ▸ connectedComponentIn_subset _ _ hp)).2⟩
      · exact ⟨by grind,
          ((hA'eq ▸ connectedComponentIn_subset _ _ hp)).2⟩
    · rintro p ⟨hpR, hpc⟩
      have hpA' : p ∈ A' := by grind
      rcases hcases _ (mem_regionsOf hpA') ⟨p, mem_connectedComponentIn hpA', hpR⟩ with h | h
      · exact Or.inl (h ▸ mem_connectedComponentIn hpA')
      · exact Or.inr (h ▸ mem_connectedComponentIn hpA')
  · ext U
    simp only [mem_union, Set.mem_sdiff, mem_singleton_iff, mem_insert_iff]
    constructor
    · intro hU
      obtain ⟨u, hu, rfl⟩ := hU
      have huA := hA'A hu
      by_cases huR : u ∈ R
      · exact Or.inr (hcases _ (mem_regionsOf hu) ⟨u, mem_connectedComponentIn hu, huR⟩)
      · left
        have hUmem : connectedComponentIn A u ∈ regionsOf P S := mem_regionsOf huA
        have_hUR
        grind
    · rintro (⟨hU⟩ | rfl | rfl)
      · grind
      · exact hRτ 1 (Or.inl rfl)
      grind

/-! ### Counting regions -/

/-- The region `R` split by `regionsOf_insert` is not one of the two new regions, and the two
new regions are not old regions other than `R`: bookkeeping for the count. -/
theorem ncard_regionsOf_insert
    (hc : c ∈ chords P) (hcS : c ∉ S)
    (hfin : (regionsOf P S).Finite) :
    (regionsOf P (insert c S)).Finite ∧
      (regionsOf P (insert c S)).ncard = (regionsOf P S).ncard + 1 := by
  obtain ⟨R, hR, -, R₁, R₂, hne, hunion, hR₁, hR₂, heq⟩ := auto regionsOf_insert
  have hnew : ∀ U, U ∈ regionsOf P (insert c S) → U ⊆ R → U ∉ regionsOf P S \ {R} := by
    rintro U hU hUR ⟨hUS, hUne⟩
    rw [mem_singleton_iff] at hUne
    obtain ⟨p, hp⟩ := regionsOf_nonempty hU
    exact (regionsOf_disjoint_of_ne hUS hR hUne).notMem_of_mem_left hp (hUR hp)
  have_hR₁R
  rw_heq_2

/-- **Region count.**  A submap with `k` chords has exactly `k + 1` regions (and finitely
many). -/
theorem regionsOf_finite_ncard :
    (regionsOf P S).Finite ∧ (regionsOf P S).ncard = S.ncard + 1 := by
  have hfin := (chords_finite P).subset hS
  induction S, hfin using Set.Finite.induction_on with
  | empty =>
    rw [regionsOf_empty hP]
    simp
  | @insert c S hcS hSfin ih =>
    obtain ⟨hfin', hcard⟩ := auto ih
    obtain ⟨hfin'', hcard''⟩ := auto ncard_regionsOf_insert hP _ _ hcS hfin'
    refine ⟨hfin'', ?_⟩
    rw [hcard'', hcard, ncard_insert_of_notMem hcS hSfin]

/-- A submap with `k` chords has exactly `k + 1` regions. -/
theorem ncard_regionsOf : (regionsOf P S).ncard = S.ncard + 1 :=
  (regionsOf_finite_ncard hP hS).2

/-- The regions of a submap form a finite set. -/
theorem regionsOf_finite : (regionsOf P S).Finite :=
  (regionsOf_finite_ncard hP hS).1

end

section
variable (hP : P.Simple)
include hP

/-- **The visibility map of a simple polygon has exactly one more region than it has chords.** -/
theorem regions_ncard :
    (regions P).ncard = (chords P).ncard + 1 :=
  ncard_regionsOf hP (subset_refl _)

/-- The visibility map has at most `2 n + 1` regions. -/
theorem regions_ncard_le : (regions P).ncard ≤ 2 * P.n + 1 := by
  rw [regions_ncard hP]
  exact Nat.add_le_add_right (chords_ncard_le P) 1

/-- The regions of the visibility map form a finite set. -/
theorem regions_finite : (regions P).Finite :=
  regionsOf_finite hP (subset_refl _)
