module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Chain.Separation

/-!
# Submaps of a domain cut by horizontal chords: exact splitting and region count

This file is the **domain-parametrised** version of `Chazelle/Visibility/Submap.lean`.  A
`ChordSystem D F` packages what that file uses about the interior of a simple polygon and its
vertex chords:

* `D` is open;
* `F` is a finite family of horizontal chords of `D` (`IsHChordIn D y a b`: endpoints off `D`,
  open part inside `D`);
* every chord of `F` closes to a polygonal walk `Γ` with boundary in `Dᶜ ∪ c` whose crossing
  parity flips across the chord (this is the only place where the geometry of the ambient
  domain enters: `Visibility.exists_walk_parity_flip` for the interior of a polygon,
  `Chain.exists_walk_parity_flip_chord` for the box domain of a chain).

For a submap `S ⊆ F` the free set is `freeIn D S = D \ ⋃₀ S` and the regions `regionsIn D S`
are its connected components.  Main results, with the same proofs as in the interior theory:

* `chord_separates_in` (Lemma 2.1): a chord of `S` has the two sides of any of its interior
  points in different regions;
* `regionsIn_insert` (exact splitting): adding a chord `c ∉ S` replaces the region containing
  the open chord by exactly two regions and leaves the others unchanged;
* `ncard_regionsIn`: if moreover `D` is connected and nonempty, a submap with `k` chords has
  exactly `k + 1` regions.

The chain instance is `Chain.chordSystem`, giving `Chain.ncard_regionsOf`.  The interior
theory (`Visibility.regionsOf_insert`, `Visibility.ncard_regionsOf`) is the instance
`D = P.filled \ P.boundary`, `F = chords P` (not re-derived here to avoid touching those files).
-/

namespace Chazelle.Chain

@[expose] public section

open Set Filter Topology Metric Chazelle.Jordan
open Chazelle.Visibility (hseg)

/-! ### Horizontal segments -/

variable {y a b r τ s r' : ℝ} {p q z w w' z₀ u : Point} {c U V d R : Set Point}
  {S T : Set (Set Point)}

theorem isClosed_hseg (y a b : ℝ) : IsClosed (hseg y a b) := by
  have : hseg y a b = {p : Point | p.2 = y} ∩ ({p | a ≤ p.1} ∩ {p | p.1 ≤ b}) := by
    ext p; simp [hseg]
  exact (isClosed_eq continuous_snd continuous_const).inter
    ((isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_fst continuous_const))

/-- The open horizontal segment at height `y` between abscissae `a` and `b`. -/
def openHSeg (y a b : ℝ) : Set Point := (fun x => ((x, y))) '' Ioo a b

theorem mem_openHSeg_iff :
    p ∈ openHSeg y a b ↔ p.2 = y ∧ a < p.1 ∧ p.1 < b := by
  grind [openHSeg]

theorem isPreconnected_openHSeg (y a b : ℝ) : IsPreconnected (openHSeg y a b) :=
  isPreconnected_Ioo.image _ (by fun_prop : Continuous fun x : ℝ => ((x, y) : Point)).continuousOn

theorem openHSeg_nonempty (h : a < b) : (openHSeg y a b).Nonempty :=
  ⟨_, ⟨(a + b) / 2, by grind, rfl⟩⟩

/-- The part of a horizontal chord inside the domain is its open part. -/
theorem hseg_inter_eq_openHSeg {D : Set Point} (h : IsHChordIn D y a b) :
    hseg y a b ∩ D = openHSeg y a b := by
  ext p
  rw [mem_openHSeg_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, hpD⟩
    refine ⟨h1, lt_of_le_of_ne h2 fun e => ?_, lt_of_le_of_ne h3 fun e => ?_⟩
    · apply h.left_not
      grind
    · apply h.right_not
      grind
  · rintro_h1
    refine ⟨⟨h1, h2.le, h3.le⟩, ?_⟩
    have := h.open_mem p.1 h2 h3
    grind

theorem hseg_snd_eq (hp : p ∈ hseg y a b) (hq : q ∈ hseg y a b) :
    p.2 = q.2 := by
  rw [hp.1, hq.1]

/-! ### Chord systems -/

/-- A finite family `F` of horizontal chords of the open domain `D`, each of which closes to a
walk with boundary in `Dᶜ ∪ c` whose parity flips across `c`. -/
structure ChordSystem (D : Set Point) (F : Set (Set Point)) : Prop where
  isOpen : IsOpen D
  finite : F.Finite
  hchord : ∀ c ∈ F, ∃ y a b : ℝ, IsHChordIn D y a b ∧ c = hseg y a b
  walk : ∀ c ∈ F, ∀ z ∈ c, z ∈ D →
    ∃ Γ : Polygon, Γ.boundary ⊆ Dᶜ ∪ c ∧
      ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε < ε₀ →
        (z.1, z.2 + ε) ∉ Γ.boundary ∧ (z.1, z.2 - ε) ∉ Γ.boundary ∧
          parity Γ (z.1, z.2 + ε) ≠ parity Γ (z.1, z.2 - ε)

/-- The free set of the submap `S` of the domain `D`. -/
def freeIn (D : Set Point) (S : Set (Set Point)) : Set Point := D \ ⋃₀ S

/-- The regions of the submap `S` of the domain `D`: the components of its free set. -/
def regionsIn (D : Set Point) (S : Set (Set Point)) : Set (Set Point) :=
  {U | ∃ z ∈ freeIn D S, U = connectedComponentIn (freeIn D S) z}

variable {D : Set Point} {F : Set (Set Point)}

theorem ChordSystem.isClosed_chord (hF : ChordSystem D F) (hc : c ∈ F) :
    IsClosed c := by
  grind [isClosed_hseg, hchord]

theorem ChordSystem.isClosed_sUnion (hF : ChordSystem D F) {S : Set (Set Point)} (hS : S ⊆ F) :
    IsClosed (⋃₀ S) :=
  (hF.finite.subset hS).isClosed_sUnion fun _ h => hF.isClosed_chord (hS h)

theorem ChordSystem.isOpen_freeIn (hF : ChordSystem D F) (hS : S ⊆ F) :
    IsOpen (freeIn D S) :=
  hF.isOpen.sdiff (hF.isClosed_sUnion hS)

theorem freeIn_anti (D : Set Point) (h : S ⊆ T) :
    freeIn D T ⊆ freeIn D S :=
  fun _ hp => ⟨hp.1, fun hm => hp.2 (sUnion_mono h hm)⟩

theorem freeIn_insert (D : Set Point) (c : Set Point) (S : Set (Set Point)) :
    freeIn D (insert c S) = freeIn D S \ c := by
  grind [freeIn]

theorem freeIn_empty (D : Set Point) : freeIn D ∅ = D := by simp [freeIn]

theorem mem_regionsIn (hz : z ∈ freeIn D S) :
    connectedComponentIn (freeIn D S) z ∈ regionsIn D S := ⟨z, hz, rfl⟩

theorem ChordSystem.regionsIn_open (hF : ChordSystem D F) (hS : S ⊆ F)
 (hU : U ∈ regionsIn D S) : IsOpen U := by
  obtain ⟨z, -, rfl⟩ := hU
  exact (hF.isOpen_freeIn hS).connectedComponentIn

section
variable (hU : U ∈ regionsIn D S)
include hU

theorem regionsIn_nonempty :
    U.Nonempty := by
  obtain ⟨z, hz, rfl⟩ := hU
  exact ⟨z, mem_connectedComponentIn hz⟩

theorem regionsIn_isPreconnected :
    IsPreconnected U := by
  obtain ⟨z, -, rfl⟩ := hU
  exact isPreconnected_connectedComponentIn

theorem regionsIn_subset :
    U ⊆ freeIn D S := by
  obtain ⟨z, -, rfl⟩ := hU
  exact connectedComponentIn_subset _ _

theorem regionsIn_eq_component
    (hp : p ∈ U) : U = connectedComponentIn (freeIn D S) p := by
  obtain ⟨z, -, rfl⟩ := hU
  exact connectedComponentIn_eq hp

theorem regionsIn_eq_or_disjoint
    (hV : V ∈ regionsIn D S) : U = V ∨ Disjoint U V := by
  by_cases h : Disjoint U V
  · grind
  · left
    obtain ⟨p, hpU, hpV⟩ := not_disjoint_iff.1 h
    rw [regionsIn_eq_component hU hpU, regionsIn_eq_component hV hpV]

theorem regionsIn_disjoint_of_ne
    (hV : V ∈ regionsIn D S) (hne : U ≠ V) : Disjoint U V :=
  (regionsIn_eq_or_disjoint hU hV).resolve_left hne

end

/-- The empty submap of a connected nonempty domain has a single region. -/
theorem regionsIn_empty (hD : IsPreconnected D) (hne : D.Nonempty) : regionsIn D ∅ = {D} := by
  ext U
  simp only [regionsIn, mem_ofPred_eq, mem_singleton_iff, freeIn_empty]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hD.connectedComponentIn hz
  · rintro rfl
    obtain ⟨z, hz⟩ := hne
    exact ⟨z, hz, (hD.connectedComponentIn hz).symm⟩

/-! ### Chords: elementary facts -/

theorem ChordSystem.snd_eq (hF : ChordSystem D F) (hc : c ∈ F)
    (hp : p ∈ c) (hq : q ∈ c) : p.2 = q.2 := by
  grind [hchord, hseg_snd_eq]

set_option hygiene false

local macro "obtain_y_5" : tactic => `(tactic| (
    obtain ⟨y, a, b, h, rfl⟩ := hF.hchord c hc))

local macro "have_hA_8" : tactic => `(tactic| (
    have hA'eq : A' = A \ c := freeIn_insert D c S
    have hcR : c ∩ D ⊆ R :=
      (hF.chord_inter_nonempty_isPreconnected hc).2.subset_connectedComponentIn hz₀
        (auto hF.chord_inter_subset_freeIn)
    have hRopen : IsOpen R := (hF.isOpen_freeIn hS).connectedComponentIn))

section
variable (hF : ChordSystem D F)
include hF

/-- Two distinct chords meet only outside the domain. -/
theorem ChordSystem.inter_subset_compl (hc : c ∈ F)
    (hd : d ∈ F) (hne : c ≠ d) : c ∩ d ⊆ Dᶜ := by
  obtain_y_5
  obtain ⟨y', a', b', h', rfl⟩ := hF.hchord d hd
  intro p hp
  rcases hchordIn_inter h h' hp.1 hp.2 with ⟨rfl, rfl, rfl⟩ | ⟨h1, -⟩
  · grind
  · rcases h1 with rfl | rfl
    · exact h.left_not
    · exact h.right_not

/-- The part of a chord in the domain lies in the free set of every submap not containing it. -/
theorem ChordSystem.chord_inter_subset_freeIn
    (hS : S ⊆ F) (hc : c ∈ F) (hcS : c ∉ S) : c ∩ D ⊆ freeIn D S := by
  rintro p ⟨hp, hpD⟩
  refine ⟨hpD, ?_⟩
  rintro ⟨d, hd, hpd⟩
  exact auto hF.inter_subset_compl hc (hS hd) _ _ hpD

/-- The part of a chord in the domain is nonempty and preconnected. -/
theorem ChordSystem.chord_inter_nonempty_isPreconnected
    (hc : c ∈ F) : (c ∩ D).Nonempty ∧ IsPreconnected (c ∩ D) := by
  obtain_y_5
  rw [hseg_inter_eq_openHSeg h]
  exact ⟨openHSeg_nonempty h.lt, isPreconnected_openHSeg y a b⟩

/-! ### Chord separation -/

/-- **Chord separation** (Lemma 2.1 for a chord system).  Let `S ⊆ F`, `c ∈ S`, and let `z` be
a point of `c` in the domain.  Then for all small `ε > 0` the points `z ± (0, ε)` lie in the
free set of `S` and in different regions of `S`. -/
theorem ChordSystem.chord_separates_in (hS : S ⊆ F)
 (hc : c ∈ S) (hz : z ∈ c) (hzD : z ∈ D) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      (z.1, z.2 + ε) ∈ freeIn D S ∧ (z.1, z.2 - ε) ∈ freeIn D S ∧
        connectedComponentIn (freeIn D S) (z.1, z.2 + ε) ≠
          connectedComponentIn (freeIn D S) (z.1, z.2 - ε) := by
  obtain ⟨Γ, hΓ, ε₁, hε₁, hflip⟩ := hF.walk c (hS hc) z hz hzD
  have_hup
  have hint := hF.isOpen.mem_nhds hzD
  have hKn := (hF.isClosed_sUnion (by grind)).isOpen_compl.mem_nhds (show z ∉ ⋃₀ (S \ {c}) by
      rintro ⟨d, ⟨hdS, hdc⟩, hzd'⟩
      exact auto hF.inter_subset_compl (hS hc) (hS hdS) (Ne.symm hdc) _ hzD)
  have hfree : ∀ p : Point, p.2 ≠ z.2 → p ∈ D → p ∉ ⋃₀ (S \ {c}) → p ∈ freeIn D S := by
    intro p hp2 hpd hpK
    refine ⟨hpd, ?_⟩
    grind [snd_eq]
  obtain ⟨ε₀, hε₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (show ∀ᶠ ε in 𝓝[>] 0,
      (z.1, z.2 + ε) ∈ freeIn D S ∧ (z.1, z.2 - ε) ∈ freeIn D S ∧
        connectedComponentIn (freeIn D S) (z.1, z.2 + ε) ≠
          connectedComponentIn (freeIn D S) (z.1, z.2 - ε) by
      filter_upwards [hup.eventually hint, hdn.eventually hint, hup.eventually hKn,
        hdn.eventually hKn, self_mem_nhdsWithin, Ioo_mem_nhdsGT hε₁] with ε h1 h2 h3 h4 h5 h6
      refine ⟨auto hfree, auto hfree, fun heq => ?_⟩
      obtain ⟨-, -, hpar⟩ := hflip ε h5 h6.2
      apply hpar
      exact parity_eq_of_isPreconnected Γ isPreconnected_connectedComponentIn
        ((connectedComponentIn_subset _ _).trans (by
          grind [freeIn])) (mem_connectedComponentIn (auto hfree))
        (heq ▸ mem_connectedComponentIn (auto hfree)))
  exact_ε₀

end

/-! ### Half-disks (as in `Visibility/Submap.lean`) -/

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

theorem vert_mem_halfDisk (hτ : τ = 1 ∨ τ = -1) (hs0 : 0 < s)
    (hsr : s < r) : ((w.1, w.2 + τ * s)) ∈ halfDisk w r τ := by
  rw [mem_halfDisk_iff]
  simp only [sub_self, abs_zero, add_sub_cancel_left]
  rcases_hτ

theorem halfDisk_mono (hh : w'.2 = w.2) (hb : ball w' r' ⊆ ball w r) :
    halfDisk w' r' τ ⊆ halfDisk w r τ := by
  grind [halfDisk]

theorem halfDisk_inter_nonempty (hτ : τ = 1 ∨ τ = -1)
    (hh : w'.2 = w.2) (hx : |w'.1 - w.1| < r) (hr' : 0 < r') :
    (halfDisk w r τ ∩ halfDisk w' r' τ).Nonempty := by
  set_s

/-! ### Exact splitting -/

/-- A half-disk at a chord point, inside the free set of `S`, avoids the chord and so lies in
the free set of `insert c S`. -/
theorem ChordSystem.halfDisk_subset_freeIn_insert (hF : ChordSystem D F)
 (hc : c ∈ F) (hw : w ∈ c)
    (hball : ball w r ⊆ freeIn D S) : halfDisk w r τ ⊆ freeIn D (insert c S) := by
  rintro p ⟨hp1⟩
  grind [snd_eq, freeIn]

/-- A preconnected subset of the free set meeting a region lies in it. -/
theorem subset_regionsIn_of_inter (hU : U ∈ regionsIn D S)
    {T : Set Point} (hT : IsPreconnected T) (hTS : T ⊆ freeIn D S) (hne : (T ∩ U).Nonempty) :
    T ⊆ U := by
  obtain ⟨q, hqT, hqU⟩ := hne
  rw [regionsIn_eq_component hU hqU]
  exact hT.subset_connectedComponentIn hqT hTS

section
variable (hF : ChordSystem D F)
include hF

/-- Around every interior point of a chord `c` inside an open set `R` there is a ball inside
`R` whose points at the height of the chord lie on `c`. -/
theorem ChordSystem.exists_ball_chord (hc : c ∈ F)
 (hR : IsOpen R) (hcR : c ∩ D ⊆ R) (hw : w ∈ c ∩ D) :
    ∃ r > 0, ball w r ⊆ R ∧ ∀ p ∈ ball w r, p.2 = w.2 → p ∈ c := by
  obtain_y_5
  obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.1 hR w (hcR hw)
  rw [hseg_inter_eq_openHSeg h, mem_openHSeg_iff] at hw
  obtain ⟨hwy, hwa⟩ := hw
  refine ⟨min r₁ (min (w.1 - a) (b - w.1)), by grind,
    (ball_subset_ball (min_le_left _ _)).trans hball, fun p hp hp2 => ?_⟩
  rw [mem_ball_iff_abs] at hp
  have h1 : |p.1 - w.1| < w.1 - a :=
    by grind
  have h2 : |p.1 - w.1| < b - w.1 :=
    by grind
  rw [abs_lt] at h1 h2
  exact ⟨hp2.trans hwy, by linarith, by linarith⟩

/-- **Half-disks on one side of a chord all lie in the same region.** -/
theorem ChordSystem.halfDisk_all
    (hc : c ∈ F) (hR : IsOpen R) (hcR : c ∩ D ⊆ R) (hRS : R ⊆ freeIn D S)
 (hU : U ∈ regionsIn D (insert c S)) (hτ : τ = 1 ∨ τ = -1)
    (hex : ∃ w ∈ c ∩ D, ∃ r > 0, ball w r ⊆ R ∧ halfDisk w r τ ⊆ U) :
    ∀ w ∈ c ∩ D, ∀ r > 0, ball w r ⊆ R → halfDisk w r τ ⊆ U := by
  have key : ∀ w ∈ c, ∀ r : ℝ, ball w r ⊆ R → (halfDisk w r τ ∩ U).Nonempty →
      halfDisk w r τ ⊆ U := by grind [subset_regionsIn_of_inter, isPreconnected_halfDisk, halfDisk_subset_freeIn_insert]
  obtain_y_5
  rw [hseg_inter_eq_openHSeg h] at hcR hex ⊢
  set T := {x | ∃ r > 0, ball ((x, y) : Point) r ⊆ R ∧ halfDisk (x, y) r τ ⊆ U}
    with hT
  -- `T` is open
  have hTopen : IsOpen T := by
    rw [Metric.isOpen_iff]
    rintro x ⟨r, hr, hb⟩
    refine ⟨r / 2, half_pos hr, fun x' hx' => ?_⟩
    rw [mem_ball, Real.dist_eq] at hx'
    have hb' : ball ((x', y) : Point) (r / 2) ⊆ ball (x, y) r := by
      intro p hp
      rw [mem_ball_iff_abs] at hp ⊢
      grind
    grind [halfDisk]
  -- `T` is relatively closed in the parameter interval
  rintro w ⟨x, hx, rfl⟩ r hr hb
  obtain ⟨r₁, hr₁, -, hU'⟩ := (isPreconnected_Ioo.subset_of_closure_inter_subset hTopen (by
        obtain ⟨w, ⟨x, hx, rfl⟩, r, hr, hb, hU'⟩ := hex
        exact ⟨x, hx, r, hr, hb, hU'⟩) (by
        rintro x ⟨hxc, hx⟩
        set w : Point := (x, y) with hw
        obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hR w (hcR ⟨x, hx, rfl⟩)
        obtain ⟨x', hx'T, hxx'⟩ := Metric.mem_closure_iff.1 hxc (r / 2) (half_pos hr)
        obtain ⟨r', hr', -, hU'⟩ := hx'T
        rw [Real.dist_eq] at hxx'
        refine ⟨r, hr, hb, key w ⟨rfl, hx.1.le, hx.2.le⟩ r hb ?_⟩
        obtain ⟨p, hp1, hp2⟩ := auto halfDisk_inter_nonempty hτ _ (show |((x', y) : Point).1 - w.1| < r by
            simp only [hw]
            rw [abs_sub_comm]; linarith)
        exact ⟨p, hp1, hU' hp2⟩)) hx
  have hwc : ((x, y) : Point) ∈ hseg y a b := ⟨rfl, hx.1.le, hx.2.le⟩
  refine key _ hwc r hb ?_
  obtain ⟨p, hp1, hp2⟩ := halfDisk_inter_nonempty hτ rfl (by simpa using hr) hr₁
  exact ⟨p, hp1, hU' hp2⟩

/-- **Every region of `insert c S` inside the region `R` of `c` contains a half-disk at an
interior point of `c`.** -/
theorem ChordSystem.exists_halfDisk_subset (hS : S ⊆ F)
 (hc : c ∈ F) (hcS : c ∉ S) (hz₀ : z₀ ∈ c ∩ D)
    (hU : U ∈ regionsIn D (insert c S)) (huU : u ∈ U)
    (huR : u ∈ connectedComponentIn (freeIn D S) z₀) :
    ∃ w ∈ c ∩ D, ∃ r > 0, ∃ τ, (τ = 1 ∨ τ = -1) ∧
      ball w r ⊆ connectedComponentIn (freeIn D S) z₀ ∧ halfDisk w r τ ⊆ U := by
  set_A_2
  set R := connectedComponentIn A z₀ with hR
  have_hA_8
  have hRA : R ⊆ A := connectedComponentIn_subset _ _
  have hUA' : U ⊆ A' := regionsIn_subset hU
  have hUeq : U = connectedComponentIn A' u := regionsIn_eq_component hU huU
  have hex : ∃ w ∈ c ∩ D, w ∈ closure U := by
    by_contra hno
    push Not at hno
    have hRU : R ⊆ U :=
      isPreconnected_connectedComponentIn.subset_of_closure_inter_subset (hF.regionsIn_open (insert_subset hc hS) hU) ⟨u, huR, huU⟩ (by
        rintro p ⟨hpc, hpR⟩
        refine (show closure U ∩ A' ⊆ U by
            have := ((regionsIn_isPreconnected hU).subset_closure (subset_inter subset_closure hUA')
                  inter_subset_left).subset_connectedComponentIn ⟨subset_closure huU, hUA' huU⟩ inter_subset_right
            grind) ⟨hpc, ?_⟩
        rw [hA'eq]
        refine ⟨hRA hpR, fun hpcc => ?_⟩
        exact hno p ⟨hpcc, (hRA hpR).1⟩ hpc)
    grind
  obtain ⟨w, hw, hwc⟩ := hex
  obtain ⟨r, hr, hb, hline⟩ := auto hF.exists_ball_chord
  obtain_q
  · grind
  · refine subset_regionsIn_of_inter hU (isPreconnected_halfDisk _ _ _)
      (hF.halfDisk_subset_freeIn_insert hc hw.1 (hb.trans hRA)) ⟨q, ⟨hqb, ?_⟩, hqU⟩
    simp only [mem_ofPred_eq]
    rcases lt_or_gt_of_ne (show q.2 ≠ w.2 by grind) with hlt | hlt
    · rw [ite_eq_right (not_lt.2 hlt.le)]; linarith
    · rw [ite_eq_left hlt]; linarith

/-- **Exact splitting.**  Adding a chord `c ∉ S` to a submap `S ⊆ F` replaces the region `R` of
`S` containing the interior of `c` by exactly two regions `R₁ ≠ R₂` with `R₁ ∪ R₂ = R \ c`, and
leaves every other region unchanged. -/
theorem ChordSystem.regionsIn_insert (hS : S ⊆ F)
 (hc : c ∈ F) (hcS : c ∉ S) :
    ∃ R ∈ regionsIn D S, c ∩ D ⊆ R ∧ ∃ R₁ R₂, R₁ ≠ R₂ ∧ R₁ ∪ R₂ = R \ c ∧
      R₁ ∈ regionsIn D (insert c S) ∧ R₂ ∈ regionsIn D (insert c S) ∧
      regionsIn D (insert c S) = (regionsIn D S \ {R}) ∪ {R₁, R₂} := by
  obtain ⟨z₀, hz₀⟩ := (hF.chord_inter_nonempty_isPreconnected hc).1
  set_A_2
  set R := connectedComponentIn A z₀ with hR
  have hA'A : A' ⊆ A := freeIn_anti D (subset_insert c S)
  have_hA_8
  have_hRA
  have hhalf : ∀ τ, halfDisk z₀ r₀ τ ⊆ A' := fun τ =>
    hF.halfDisk_subset_freeIn_insert hc hz₀.1 (hb₀.trans hRA)
  have hRτ : ∀ τ, (τ = 1 ∨ τ = -1) → connectedComponentIn A' (pt τ) ∈ regionsIn D (insert c S) :=
    fun τ hτ => mem_regionsIn ((show ∀ τ, (τ = 1 ∨ τ = -1) → pt τ ∈ A' by grind) τ hτ)
  have_hsubR
  have hcases : ∀ U ∈ regionsIn D (insert c S), (U ∩ R).Nonempty →
      U = connectedComponentIn A' (pt 1) ∨ U = connectedComponentIn A' (pt (-1)) := by
    intro U hU ⟨u, huU, huR⟩
    obtain ⟨w, hw, r, hr, τ, hτ, hb, hsub⟩ :=
      auto hF.exists_halfDisk_subset
    have hUeq : U = connectedComponentIn A' (pt τ) := regionsIn_eq_component hU ((hF.halfDisk_all hc hRopen hcR hRA hU hτ ⟨w, hw, r, hr, hb, hsub⟩ z₀ hz₀ r₀ hr₀ hb₀) (hpt τ hτ))
    rcases_hτ
  have hother : ∀ U ∈ regionsIn D S, U ≠ R → U ∈ regionsIn D (insert c S) := by
    intro U hU hUR
    rcases id hU with ⟨u, hu, rfl⟩
    have hdisj : Disjoint (connectedComponentIn A u) R := regionsIn_disjoint_of_ne hU (mem_regionsIn (hF.chord_inter_subset_freeIn hS hc hcS hz₀)) hUR
    have hUA' : connectedComponentIn A u ⊆ A' := by
      intro p hp
      rw [hA'eq]
      refine ⟨connectedComponentIn_subset _ _ hp, fun hpc => ?_⟩
      have hpR : p ∈ R := hcR ⟨hpc, (connectedComponentIn_subset _ _ hp).1⟩
      grind
    refine ⟨u, hUA' (mem_connectedComponentIn hu), ?_⟩
    apply Subset.antisymm
    · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hu) hUA'
    · exact connectedComponentIn_mono u hA'A
  refine ⟨R, mem_regionsIn (hF.chord_inter_subset_freeIn hS hc hcS hz₀), hcR, connectedComponentIn A' (pt 1), connectedComponentIn A' (pt (-1)), by
      obtain ⟨ε₀, hε₀, hsep⟩ := hF.chord_separates_in (insert_subset hc hS) (mem_insert c S) hz₀.1 hz₀.2
      set ε := min ε₀ r₀ / 2 with hε
      have_hε0_2
      have hε2 : ε < r₀ := by grind
      obtain ⟨-, -, hdiff⟩ := auto hsep ε
      intro heq
      apply hdiff
      calc connectedComponentIn (freeIn D (insert c S)) (z₀.1, z₀.2 + ε)
          = connectedComponentIn A' (pt 1) := (connectedComponentIn_eq (by
          apply_τ_2
          grind)).symm
        _ = connectedComponentIn A' (pt (-1)) := heq
        _ = connectedComponentIn (freeIn D (insert c S)) (z₀.1, z₀.2 - ε) :=
            connectedComponentIn_eq (by
          apply_τ
          grind),
    ?_, hRτ 1 (Or.inl rfl), by grind, ?_⟩
  · apply Subset.antisymm
    · rintro p (hp | hp)
      · exact ⟨hRτR 1 (Or.inl rfl) hp, ((hA'eq ▸ connectedComponentIn_subset _ _ hp) : p ∈ A \ c).2⟩
      · exact ⟨by grind,
          ((hA'eq ▸ connectedComponentIn_subset _ _ hp) : p ∈ A \ c).2⟩
    · rintro p ⟨hpR, hpc⟩
      have hpA' : p ∈ A' := by grind
      rcases hcases _ (mem_regionsIn hpA') ⟨p, mem_connectedComponentIn hpA', hpR⟩ with h | h
      · exact Or.inl (h ▸ mem_connectedComponentIn hpA')
      · exact Or.inr (h ▸ mem_connectedComponentIn hpA')
  · ext U
    simp only [mem_union, Set.mem_sdiff, mem_singleton_iff, mem_insert_iff]
    constructor
    · intro hU
      obtain ⟨u, hu, rfl⟩ := hU
      have huA : u ∈ A := hA'A hu
      by_cases huR : u ∈ R
      · exact Or.inr (hcases _ (mem_regionsIn hu) ⟨u, mem_connectedComponentIn hu, huR⟩)
      · left
        have hUmem : connectedComponentIn A u ∈ regionsIn D S := mem_regionsIn huA
        have_hUR
        grind
    · rintro (⟨hU⟩ | rfl | rfl)
      · grind
      · exact hRτ 1 (Or.inl rfl)
      grind

/-! ### Counting regions -/

theorem ChordSystem.ncard_regionsIn_insert (hS : S ⊆ F)
 (hc : c ∈ F) (hcS : c ∉ S) (hfin : (regionsIn D S).Finite) :
    (regionsIn D (insert c S)).Finite ∧
      (regionsIn D (insert c S)).ncard = (regionsIn D S).ncard + 1 := by
  obtain ⟨R, hR, -, R₁, R₂, hne, hunion, hR₁, hR₂, heq⟩ := auto hF.regionsIn_insert
  have hnew : ∀ U, U ∈ regionsIn D (insert c S) → U ⊆ R → U ∉ regionsIn D S \ {R} := by
    rintro U hU hUR ⟨hUS, hUne⟩
    rw [mem_singleton_iff] at hUne
    obtain ⟨p, hp⟩ := regionsIn_nonempty hU
    exact (regionsIn_disjoint_of_ne hUS hR hUne).notMem_of_mem_left hp (hUR hp)
  have_hR₁R
  rw_heq_2

/-- **Region count.**  For a connected nonempty domain, a submap with `k` chords has exactly
`k + 1` regions (and finitely many). -/
theorem ChordSystem.regionsIn_finite_ncard (hD : IsPreconnected D)
    (hne : D.Nonempty) (hS : S ⊆ F) :
    (regionsIn D S).Finite ∧ (regionsIn D S).ncard = S.ncard + 1 := by
  have hfin := hF.finite.subset hS
  induction S, hfin using Set.Finite.induction_on with
  | empty =>
    rw [regionsIn_empty hD hne]
    simp
  | @insert c S hcS hSfin ih =>
    obtain ⟨hfin', hcard⟩ := auto ih
    obtain ⟨hfin'', hcard''⟩ := auto hF.ncard_regionsIn_insert _ _ hcS hfin'
    refine ⟨hfin'', ?_⟩
    rw [hcard'', hcard, ncard_insert_of_notMem hcS hSfin]

theorem ChordSystem.ncard_regionsIn (hD : IsPreconnected D)
    (hne : D.Nonempty) (hS : S ⊆ F) :
    (regionsIn D S).ncard = S.ncard + 1 :=
  (hF.regionsIn_finite_ncard hD hne hS).2

theorem ChordSystem.regionsIn_finite (hD : IsPreconnected D)
    (hne : D.Nonempty) (hS : S ⊆ F) : (regionsIn D S).Finite :=
  (hF.regionsIn_finite_ncard hD hne hS).1

end

/-! ### The chain instance -/

variable (C : Chain)
