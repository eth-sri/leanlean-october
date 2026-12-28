module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SpecFacts

/-!
# WP-B, part 1: the cut structure of a disk model from walk axioms

This file isolates what the combinatorial Lemmas 2.1–2.2 (`CutStructureSpec`) need to know about
a disk model `M` into a structure of **walk axioms** `WalkAx M`, and proves the cut structure
from them.  The two good models (`chainModel C`, `interiorModel Q`) satisfy the axioms
(`Chazelle.Core.FactsChain`, `Chazelle.Core.FactsInterior`).

## The walk axioms (`WalkAx`)

* the domain is open, preconnected and nonempty;
* the walk edges are nondegenerate, the walk avoids the domain, and every position is *clean*
  (`SideClean`: near its point, the open left sector lies in the domain);
* every finite admissible family is a `ChordSystem` of the domain (Lemma 2.1 in its Euclidean
  form is available for it);
* every admissible chord is a horizontal segment `[a, b]`, `a ≠ b`, with open part in the domain,
  attached to the walk at each endpoint, and two distinct positions at an endpoint have disjoint
  left sectors near it (`WalkEnd`);
* **reach**: from a point of the domain at a height that is not the height of a walk vertex, the
  horizontal ray to the east stays in the domain until it hits the walk at a point inside an
  edge that goes up (so that the domain is on its left, i.e. to the west).

## Results

* `WalkAx.faces_existsUnique` (part 1 of `CutStructureSpec`): at a non-cut position inside a walk
  edge, the walk faces exactly one region;
* `WalkAx.exists_faces` (part 2): every region is faced at some position inside a walk edge;
* `WalkAx.eq_iff_not_separates` (part 3, **for non-cut positions**): two non-cut positions face
  the same region iff no chord separates their keys.

The original part 3 of `CutStructureSpec` (without non-cut hypotheses) was false for positions
whose key is a cut (review finding B1): such a position faces a region, but its key is on neither
side of the chord in the sense of `sideInArc`.  `CutStructureSpec` now carries the two non-cut
hypotheses; `CutStructureSpecNC` (same statement) is kept for reference, and
`Chazelle.Core.cutStructure` proves the spec.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft SideClean SideSectorIn ChordSystem freeIn regionsIn sideLeft_edge sideKey_inj sideInArc_swap sideArc_split)
open Chazelle.Jordan (offset nrm sqLen sqLen_pos det_offset eventually_offset_mem convex_det_pos)
open Chazelle.Geometry (lerp lerp_fst lerp_snd point_ext lerp_mem_segment)

/-! ## The walk axioms -/

variable {p pa pb p' : ℕ} {t r ta tb t' : ℝ} {K U D c U' d : Set Point} {a b k : Point}
  {F S : Set (Set Point)}

/-- The endpoint condition for a chord `c` at its endpoint `a`: `c` is attached to the walk at a
position of point `a`, and two distinct positions of point `a` have disjoint left sectors near
`a`. -/
def WalkEnd (W : Polygon) (c : Set Point) (a : Point) : Prop :=
  (∃ p t, W.SideAttach c p t ∧ W.sidePt p t = a) ∧
    ∀ p p' t t', p < W.n → 0 ≤ t → t < 1 → p' < W.n → 0 ≤ t' → t' < 1 →
      (p = p' → t ≠ t') → W.sidePt p t = a → W.sidePt p' t' = a →
        ∃ r > 0, ∀ x ∈ ball a r, sideLeft W p t x → ¬ sideLeft W p' t' x

/-- **The walk axioms** of a disk model (see the module docstring). -/
structure WalkAx (M : Model) : Prop where
  isOpen : IsOpen M.D
  preconn : IsPreconnected M.D
  nonempty : M.D.Nonempty
  nd : ∀ p < M.W.n, M.W.vtx p ≠ M.W.vtx ((p + 1) % M.W.n)
  trace : ∀ p < M.W.n, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → M.W.sidePt p t ∉ M.D
  clean : ∀ p < M.W.n, ∀ t : ℝ, 0 ≤ t → t < 1 → SideClean M.W M.D p t
  sys : ∀ F, F ⊆ M.Adm → F.Finite → ChordSystem M.D F
  ends : ∀ c ∈ M.Adm, ∃ a b : Point, a ≠ b ∧ c = Chazelle.segment a b ∧ a.2 = b.2 ∧
    (∀ s ∈ Ioo (0 : ℝ) 1, lerp a b s ∈ M.D) ∧ WalkEnd M.W c a ∧ WalkEnd M.W c b
  reach : ∀ z ∈ M.D, (∀ i < M.W.n, z.2 ≠ (M.W.vtx i).2) →
    ∃ s > (0 : ℝ), (∀ s' ∈ Ico (0 : ℝ) s, ((z.1 + s', z.2) : Point) ∈ M.D) ∧
      ∃ p < M.W.n, ∃ t ∈ Ioo (0 : ℝ) 1, M.W.sidePt p t = ((z.1 + s, z.2) : Point) ∧
        (M.W.vtx p).2 < (M.W.vtx ((p + 1) % M.W.n)).2

/-- **Corrected cut structure** (`CutStructureSpec` with part 3 restricted to non-cut
positions). -/
def CutStructureSpecNC : Prop :=
  CutStructureSpec

attribute [grind =] CutStructureSpecNC 

namespace WalkAx

variable {M : Model}

/-! ## Elementary consequences -/

theorem wa_eq (p : ℕ) : M.wa p = M.W.vtx p := rfl

theorem wb_eq (p : ℕ) : M.wb p = M.W.vtx ((p + 1) % M.W.n) := rfl

section
variable (hM : WalkAx M) (hp : p < M.W.n) (ht : t ∈ Ioo 0 1)
include hM hp ht

/-- The offsets of a position inside an edge are eventually in any ball around its point and in
its left sector. -/
theorem eventually_offset_left
    (hr : 0 < r) :
    ∀ᶠ δ in 𝓝[>] 0, offset (M.wa p) (M.wb p) t δ ∈ ball (M.W.sidePt p t) r ∧
      sideLeft M.W p t (offset (M.wa p) (M.wb p) t δ) := by
  have hne := hM.nd p hp
  filter_upwards [eventually_offset_mem 1 isOpen_ball (mem_ball_self hr), self_mem_nhdsWithin]
    with δ hδ hδ0
  rw [one_mul] at hδ
  refine ⟨hδ, ?_⟩
  rw [sideLeft_edge hne ht, ← wa_eq, ← wb_eq, det_offset]
  exact mul_pos hδ0 (sqLen_pos hne)

/-- A position inside an edge whose small left sector lies in `K` faces only sets meeting `K`. -/
theorem faces_meets
    (hK : SideSectorIn M.W K p t) (hU : M.Faces p t U) : (U ∩ K).Nonempty := by
  obtain ⟨r, hr, hsec⟩ := hK
  obtain ⟨δ, h1, h2⟩ := (hU.and (auto hM.eventually_offset_left)).exists
  exact ⟨_, h1, hsec _ h2.1 h2.2⟩

end

/-- A point of an attached set is its endpoint when the set is a segment with open part in the
domain. -/
theorem attach_endpoint (hM : WalkAx M)
    (hopen : ∀ s ∈ Ioo 0 1, lerp a b s ∈ M.D)
    (h : M.W.SideAttach (Chazelle.segment a b) p t) : M.W.sidePt p t = a ∨ M.W.sidePt p t = b := by
  obtain ⟨hp, ht, ht1, hmem, -⟩ := h
  have hnd := hM.trace p hp t ht ht1.le
  obtain ⟨s, hs0, hs1, he⟩ := Geometry.mem_segment_iff_lerp.1 hmem
  rw [he] at hnd ⊢
  rcases hs0.lt_or_eq with hs0 | hs0
  · grind
  · left; rw [← hs0, Geometry.lerp_zero]

/-- The open part of a reversed segment. -/
theorem open_rev (hopen : ∀ s ∈ Ioo 0 1, lerp a b s ∈ D) :
    ∀ s ∈ Ioo 0 1, lerp b a s ∈ D := by
  intro s hs
  have e : lerp b a s = lerp a b (1 - s) := by
    grind
  grind

/-- **Two attachments with distinct points** of an admissible chord: the chord is the segment
between their points, horizontal, with open part in the domain, and the endpoint conditions hold
at both points. -/
theorem attach_seg (hM : WalkAx M) (hc : c ∈ M.Adm)
    (hA : M.W.SideAttach c pa ta) (hB : M.W.SideAttach c pb tb)
    (hAB : M.W.sidePt pa ta ≠ M.W.sidePt pb tb) :
    c = Chazelle.segment (M.W.sidePt pa ta) (M.W.sidePt pb tb) ∧
      (M.W.sidePt pa ta).2 = (M.W.sidePt pb tb).2 ∧
      (∀ s ∈ Ioo 0 1, lerp (M.W.sidePt pa ta) (M.W.sidePt pb tb) s ∈ M.D) ∧
      WalkEnd M.W c (M.W.sidePt pa ta) ∧ WalkEnd M.W c (M.W.sidePt pb tb) := by
  obtain ⟨a, b, hab, rfl, hy, hopen, ha, hb⟩ := hM.ends c hc
  rcases hM.attach_endpoint hopen hA with h1 | h1 <;>
    rcases hM.attach_endpoint hopen hB with h2 | h2 <;> rw [h1, h2] at hAB ⊢
  · grind
  · grind
  · exact ⟨Geometry.segment_comm _ _, hy.symm, open_rev hopen, hb, ha⟩
  grind

/-- **The two sides of an admissible chord** lie in different components of the domain minus
the chord (from the chord system `{c}`, Lemma 2.1). -/
theorem hsep (hM : WalkAx M) {c : Set Point} (hc : c ∈ M.Adm) {a b : Point}
    (hcab : c = Chazelle.segment a b) (hab : a ≠ b) (hy : a.2 = b.2)
    (hopen : ∀ s ∈ Ioo 0 1, lerp a b s ∈ M.D) :
    ∀ᶠ δ in 𝓝[>] 0,
      connectedComponentIn (M.D \ Chazelle.segment a b) (offset a b (1 / 2) δ) ≠
        connectedComponentIn (M.D \ Chazelle.segment a b) (offset b a (1 / 2) δ) := by
  have hmc : lerp a b (1 / 2) ∈ c := by
    grind [segment]
  obtain ⟨ε₀, hε₀, hsep⟩ := (hM.sys {c} (singleton_subset_iff.2 hc) (finite_singleton c)).chord_separates_in subset_rfl (mem_singleton c) hmc (hopen (1 / 2) ⟨by norm_num, by norm_num⟩)
  have hfree : freeIn M.D {c} = M.D \ Chazelle.segment a b := by
    rw [freeIn, sUnion_singleton, hcab]
  have hdpos : 0 < |b.1 - a.1| := auto abs_pos.2
  filter_upwards [Ioo_mem_nhdsGT (div_pos hε₀ hdpos)] with δ hδ
  have hε : 0 < δ * |b.1 - a.1| := mul_pos hδ.1 hdpos
  have hε' : δ * |b.1 - a.1| < ε₀ := by
    have := hδ.2; rw [lt_div_iff₀ hdpos] at this; omega
  have e1 : offset a b (1 / 2) δ =
      ((lerp a b (1 / 2)).1, (lerp a b (1 / 2)).2 + δ * (b.1 - a.1)) := by
    apply point_ext <;> simp [offset, nrm, lerp, hy]
  have e2 : offset b a (1 / 2) δ =
      ((lerp a b (1 / 2)).1, (lerp a b (1 / 2)).2 - δ * (b.1 - a.1)) := by
    apply point_ext <;> simp [offset, nrm, lerp, hy] <;> ring
  grind [segment]

/-- **The split of the walk by an admissible chord** (the side-aware Lemma 2.1, from the generic
`sideArc_split`): for two attachments `A`, `B` of `c ∈ Adm` with distinct points, there are two
distinct components `K₁ ≠ K₂` of `D \ c` such that positions strictly between `A` and `B` have
their small left sector in `K₁`, and positions strictly between `B` and `A` in `K₂`. -/
theorem split (hM : WalkAx M) (hc : c ∈ M.Adm)
    (hA : M.W.SideAttach c pa ta) (hB : M.W.SideAttach c pb tb)
    (hAB : M.W.sidePt pa ta ≠ M.W.sidePt pb tb) :
    ∃ K₁ K₂, K₁ ≠ K₂ ∧
      (∃ c₁, K₁ = connectedComponentIn (M.D \ c) c₁) ∧
      (∃ c₂, K₂ = connectedComponentIn (M.D \ c) c₂) ∧
      (∀ p < M.W.n, ∀ t, 0 ≤ t → t < 1 → sideInArc (pa + ta) (pb + tb) (p + t) →
        SideSectorIn M.W K₁ p t) ∧
      (∀ p < M.W.n, ∀ t, 0 ≤ t → t < 1 → sideInArc (pb + tb) (pa + ta) (p + t) →
        SideSectorIn M.W K₂ p t) := by
  obtain ⟨hcab, hy, hopen, hEA, hEB⟩ := hM.attach_seg hc hA hB hAB
  have hA' := hA
  have hB' := hB
  rw [hcab] at hA' hB'
  obtain ⟨hpa, hta, hta1, -⟩ := hA
  obtain ⟨hpb, htb, htb1, -⟩ := hB
  obtain ⟨K₁, K₂, hne, h₁, h₂, hK₁, hK₂, -⟩ := sideArc_split M.W hM.isOpen hAB hM.nd hM.trace
    hM.clean hopen hA' rfl hB' rfl
    (fun p hp t ht ht1 hne' heq => auto hEA.2 pa p ta t hpa hta hta1 hp ht ht1
      _ rfl)
    (fun p hp t ht ht1 hne' heq => auto hEB.2 pb p tb t hpb htb htb1 hp ht ht1
      _ rfl)
    (auto hM.hsep)
  grind

/-! ## Part 1: a non-cut position faces exactly one region -/

/-- Two regions faced at the same position are equal. -/
theorem faces_unique
    (hU : U ∈ M.regions F) (hU' : U' ∈ M.regions F) (h : M.Faces p t U) (h' : M.Faces p t U') :
    U = U' := by
  obtain ⟨δ⟩ := (h.and h').exists
  rcases Chazelle.Chain.regionsIn_eq_or_disjoint hU hU' with heq | hdisj
  all_goals grind

section
variable (hM : WalkAx M) (hF : F ⊆ M.Adm)
include hM hF

/-- At a non-cut position inside a walk edge, the left offsets eventually avoid every chord of
a finite admissible family. -/
theorem eventually_offset_not_mem
    (hp : p < M.W.n) (ht : t ∈ Ioo 0 1) (hcut : ¬ M.IsCut F (p + t))
 (hc : c ∈ F) :
    ∀ᶠ δ in 𝓝[>] 0, offset (M.wa p) (M.wb p) t δ ∉ c := by
  obtain_a_2
  set q := M.W.sidePt p t with hq
  have hne := hM.nd p hp
  by_cases hqc : q ∈ c
  · -- `q` is an endpoint of `c`
    have hqD : q ∉ M.D := hM.trace p hp t ht.1.le ht.2.le
    obtain ⟨q', hcq⟩ : ∃ q', c = Chazelle.segment q q' := by
      rw [hcab] at hqc ⊢
      obtain ⟨s, hs0, hs1, he⟩ := Geometry.mem_segment_iff_lerp.1 hqc
      rcases hs0.lt_or_eq with hs0 | hs0
      · rcases hs1.lt_or_eq with hs1 | hs1
        · grind
        · refine ⟨a, ?_⟩
          rw [he, hs1, Geometry.lerp_one, Geometry.segment_comm]
      grind [segment]
    -- the chord does not go into the open left half-plane
    have hq0 : det (M.wa p) (M.wb p) q = 0 := by
      grind_wa
    have hle : det (M.wa p) (M.wb p) q' ≤ 0 := by
      by_contra hpos
      apply hcut
      refine ⟨c, hc, p, t, ⟨hp, ht.1.le, ht.2, ?_, 1, one_pos, fun x hx hxq _ => ?_⟩, rfl⟩
      · omega
      · rw [hcq] at hx
        obtain ⟨s, hs0, -, rfl⟩ := Geometry.mem_segment_iff_lerp.1 hx
        have hs : 0 < s := by
          grind
        rw [sideLeft_edge hne ht, ← wa_eq, ← wb_eq, Geometry.det_lerp, hq0]
        nlinarith
    filter_upwards [self_mem_nhdsWithin] with δ hδ hmem
    rw [hcq] at hmem
    obtain ⟨s, hs0, hs1, he⟩ := Geometry.mem_segment_iff_lerp.1 hmem
    have h1 := det_offset (M.wa p) (M.wb p) t δ
    rw [he, Geometry.det_lerp, hq0] at h1
    have hδ' : 0 < δ := hδ
    have hsq : 0 < sqLen (M.wa p) (M.wb p) := sqLen_pos hne
    nlinarith [mul_nonneg hs0 (neg_nonneg.2 hle)]
  · have := eventually_offset_mem 1 (show IsClosed c by rw [hcab]; exact Geometry.isClosed_segment _ _).isOpen_compl (u := M.wa p) (v := M.wb p) hqc
    exact by grind

/-- **Part 1 (existence).**  At a non-cut position inside a walk edge the walk faces some
region. -/
theorem exists_faces_of_not_cut
    (hfin : F.Finite) (hp : p < M.W.n) (ht : t ∈ Ioo 0 1)
    (hcut : ¬ M.IsCut F (p + t)) : ∃ U ∈ M.regions F, M.Faces p t U := by
  obtain ⟨r, hr, hcl⟩ := hM.clean p hp t ht.1.le ht.2
  obtain ⟨δ₀, hδ₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (show ∀ᶠ δ in 𝓝[>] 0, offset (M.wa p) (M.wb p) t δ ∈ freeIn M.D F by
      filter_upwards [((hfin.eventually_all).2
          fun c hc => auto hM.eventually_offset_not_mem), auto hM.eventually_offset_left] with δ hδ1 hδ2
      refine ⟨?_, by grind⟩
      grind)
  rw [mem_Ioi] at hδ₀
  set L := (offset (M.wa p) (M.wb p) t) '' Ioo 0 δ₀ with hL
  have hLF : L ⊆ freeIn M.D F := by
    grind
  set z := offset (M.wa p) (M.wb p) t (δ₀ / 2) with hz
  refine ⟨connectedComponentIn (freeIn M.D F) z, ⟨z, hLF (by grind), rfl⟩, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  exact (isPreconnected_Ioo.image _ (Chazelle.Jordan.continuous_offset _ _ _).continuousOn).subset_connectedComponentIn (by grind) hLF (by grind)

/-- **Part 1.**  At a non-cut position inside a walk edge the walk faces exactly one region. -/
theorem faces_existsUnique
    (hfin : F.Finite) (hp : p < M.W.n) (ht : t ∈ Ioo 0 1)
    (hcut : ¬ M.IsCut F (p + t)) : ∃! U, U ∈ M.regions F ∧ M.Faces p t U := by
  obtain ⟨U, hU, hf⟩ := auto hM.exists_faces_of_not_cut
  exact ⟨U, by grind, fun U' ⟨hU', hf'⟩ => auto faces_unique⟩

end

/-! ## Part 2: every region is faced -/

/-- The heights of the points of a finite chord family form a finite set. -/
theorem finite_chord_heights (hF : ChordSystem M.D F) :
    {y : ℝ | ∃ c ∈ F, ∃ x ∈ c, x.2 = y}.Finite := by
  have : {y : ℝ | ∃ c ∈ F, ∃ x ∈ c, x.2 = y} ⊆ ⋃ c ∈ F, Prod.snd '' c := by
    rintro y ⟨c, hc, x, hx, rfl⟩
    simp only [mem_iUnion]
    grind
  refine Set.Finite.subset (hF.finite.biUnion fun c hc => ?_) this
  obtain ⟨y, a, b, -, rfl⟩ := hF.hchord c hc
  refine (finite_singleton y).subset ?_
  grind [Visibility.hseg]

/-- **Part 2.**  Every region of a finite admissible family is faced at some position inside a
walk edge. -/
theorem exists_faces (hM : WalkAx M) (hF : F ⊆ M.Adm) (hfin : F.Finite)
 (hU : U ∈ M.regions F) :
    ∃ p t, p < M.W.n ∧ 0 < t ∧ t < 1 ∧ M.Faces p t U := by
  have_hsys
  obtain_y_3
  set_z
  obtain_s
  obtain_r₂
  have_hne
  set ε := min (min r₁ r₂) s / 2 with hε
  have_hε0
  refine ⟨p, t, hp, ht.1, ht.2, ?_⟩
  filter_upwards_eventually_offset_l
  rw [← sideLeft_edge hne ht]
  grind

/-! ## Part 3: the parenthesis structure -/

/-- **Separation by a single chord** (generic): in a chord system of a preconnected domain, two
free points of a submap `S` that no chord of `S` separates (they lie in the same component of
`D \ c` for every `c ∈ S`) lie in the same region of `S`. -/
theorem sameComp_of_forall (hF : ChordSystem D F)
    (hD : IsPreconnected D) (hS : S ⊆ F) :
    ∀ {u u' : Point}, u ∈ freeIn D S → u' ∈ freeIn D S →
      (∀ c ∈ S, connectedComponentIn (D \ c) u = connectedComponentIn (D \ c) u') →
        connectedComponentIn (freeIn D S) u = connectedComponentIn (freeIn D S) u' := by
  have hfin := hF.finite.subset hS
  induction S, hfin using Set.Finite.induction_on with
  | empty =>
    intro u u' hu hu' _
    rw [Chazelle.Chain.freeIn_empty] at hu hu' ⊢
    rw [hD.connectedComponentIn hu, hD.connectedComponentIn hu']
  | @insert c S hcS hSfin ih =>
    intro u u' hu hu' h
    have hS' : S ⊆ F := by grind
    have hc : c ∈ F := by grind
    set_A_2
    have hA'eq : A' = A \ c := Chazelle.Chain.freeIn_insert D c S
    have hu'A : u' ∈ A := by grind
    have hIH : connectedComponentIn A u = connectedComponentIn A u' :=
      by grind
    obtain_R
    -- the region of `u` in `insert c S`
    set V := connectedComponentIn A' u with hV
    have hVmem : V ∈ regionsIn D (insert c S) := ⟨u, hu, rfl⟩
    have huV : u ∈ V := mem_connectedComponentIn hu
    have hfin_eq : ∀ {x : Point} {X : Set Point}, X ∈ regionsIn D (insert c S) → x ∈ X →
        X = connectedComponentIn A' x := fun hX hx => Chazelle.Chain.regionsIn_eq_component hX hx
    rw [heq] at hVmem
    rcases hVmem with ⟨hVS, hVR⟩ | hVR₁₂
    · -- `V` is an old region
      have hu'V : u' ∈ V := by rw [Chazelle.Chain.regionsIn_eq_component hVS huV, hIH]; exact mem_connectedComponentIn hu'A
      grind
    · -- `V` is one of the two new regions
      have hVR : V ⊆ R \ c := by
        grind
      have hu'R : u' ∈ R := by rw [show R = connectedComponentIn A u from auto Chazelle.Chain.regionsIn_eq_component, hIH]; exact mem_connectedComponentIn hu'A
      obtain ⟨w, hwc, hwD⟩ := (hF.chord_inter_nonempty_isPreconnected hc).1
      obtain ⟨r, hr, hball⟩ := auto Metric.isOpen_iff.1 (hF.regionsIn_open hS' hR) w
      obtain ⟨ε₁, hε₁, hs₁⟩ := hF.chord_separates_in (insert_subset hc hS') (mem_insert c S) hwc hwD
      obtain ⟨ε₂, hε₂, hs₂⟩ := hF.chord_separates_in (singleton_subset_iff.2 hc)
        (mem_singleton c) hwc hwD
      set ε := min (min ε₁ ε₂) r / 2 with hε
      have hε0 : 0 < ε := by rw [hε]; have := lt_min (lt_min hε₁ hε₂) hr; linarith
      have hεm : ε < min (min ε₁ ε₂) r := by grind
      have hεr : ε < r := hεm.trans_le (min_le_right _ _)
      obtain ⟨hp₁⟩ := hs₁ ε hε0 (hεm.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      obtain ⟨-, -, hne₂⟩ := hs₂ ε hε0 (hεm.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      have hfc : freeIn D {c} = D \ c := by rw [Chazelle.Chain.freeIn, sUnion_singleton]
      rw [hfc] at hne₂
      set wp : Point := (w.1, w.2 + ε) with hwp
      set wm : Point := (w.1, w.2 - ε) with hwm
      have hwpR : wp ∈ R := hball (by
        rw_mem_ball
        simp only [hwp, sub_self, abs_zero, add_sub_cancel_left, abs_of_pos hε0]
        grind)
      have hwmR : wm ∈ R := hball (by
        rw_mem_ball
        simp only [hwm, sub_self, abs_zero, sub_sub_cancel_left, abs_neg, abs_of_pos hε0]
        grind)
      -- the region of every point of `R \ c` is `R₁` or `R₂`
      have hin12 : ∀ x ∈ R \ c, connectedComponentIn A' x = R₁ ∨ connectedComponentIn A' x = R₂ := by
        grind
      have hwpc : wp ∉ c := by
        grind
      have hwmc : wm ∉ c := by
        grind
      -- the component of a free point of `insert c S` in `D \ c`
      have hcomp : ∀ x w0 : Point, w0 ∈ A' → x ∈ connectedComponentIn A' w0 →
          connectedComponentIn (D \ c) x = connectedComponentIn (D \ c) w0 := by
        intro x w0 hw0 hx
        have := isPreconnected_connectedComponentIn.subset_connectedComponentIn hx (show connectedComponentIn A' w0 ⊆ D \ c by
            rw [← hfc]
            exact (connectedComponentIn_subset _ _).trans
              (Chazelle.Chain.freeIn_anti D (singleton_subset_iff.2 (mem_insert c S))))
        exact connectedComponentIn_eq (this (mem_connectedComponentIn hw0))
      by_contra hfalse
      rcases auto hin12 wp with hp | hp <;> rcases auto hin12 wm with hm | hm <;>
        rcases auto hin12 u with hU | hU <;>
        rcases auto hin12 u' with hU' | hU'
      all_goals first
        | exact by grind
        | exact by grind
        | skip
      all_goals grind

/-- A region faced at a position whose small left sector lies in a component `K` of `D \ c`
(`c ∈ F`) is contained in `K`. -/
theorem region_subset_of_sector (hM : WalkAx M)
    (hc : c ∈ F) (hU : U ∈ M.regions F) (hp : p < M.W.n)
    (ht : t ∈ Ioo 0 1) (hf : M.Faces p t U)
    (hK : SideSectorIn M.W (connectedComponentIn (M.D \ c) k) p t) :
    U ⊆ connectedComponentIn (M.D \ c) k := by
  obtain ⟨x, hxU, hxK⟩ := auto hM.faces_meets
  rw [connectedComponentIn_eq hxK]
  exact (Chazelle.Chain.regionsIn_isPreconnected hU).subset_connectedComponentIn hxU fun y hy =>
      ⟨(Chazelle.Chain.regionsIn_subset hU hy).1,
        fun hyc => auto (Chazelle.Chain.regionsIn_subset hU hy).2⟩

/-- The key of a non-cut position differs from the key of every attachment of a chord of `F`. -/
theorem key_ne_of_not_cut (hc : c ∈ F)
 (hcut : ¬ M.IsCut F (p + t)) (hA : M.W.SideAttach c pa ta) :
    p + t ≠ pa + ta := fun h => hcut ⟨c, hc, pa, ta, hA, h⟩

/-- Two attachments with distinct points have distinct keys. -/
theorem key_ne_of_pt_ne (hA : M.W.SideAttach c pa ta)
    (hB : M.W.SideAttach d pb tb) (hAB : M.W.sidePt pa ta ≠ M.W.sidePt pb tb) :
    pa + ta ≠ pb + tb := by
  intro h
  obtain ⟨rfl, rfl⟩ := sideKey_inj hA.2.1 hA.2.2.1 hB.2.1 hB.2.2.1 h
  grind

/-- **Part 3 (for non-cut positions).**  Two non-cut positions inside walk edges face the same
region iff no chord of `F` separates their keys. -/
theorem eq_iff_not_separates (hM : WalkAx M) (hF : F ⊆ M.Adm)
    (hfin : F.Finite) (hU : U ∈ M.regions F)
    (hU' : U' ∈ M.regions F) (hp : p < M.W.n) (hp' : p' < M.W.n) (ht : t ∈ Ioo 0 1)
    (ht' : t' ∈ Ioo 0 1) (hcut : ¬ M.IsCut F (p + t)) (hcut' : ¬ M.IsCut F (p' + t'))
    (hf : M.Faces p t U) (hf' : M.Faces p' t' U') :
    U = U' ↔ ∀ c ∈ F, ¬ M.Separates c (p + t) (p' + t') := by
  -- the two arcs of a chord
  have harcs : ∀ c ∈ F, ∀ {pa pb : ℕ} {ta tb : ℝ}, M.W.SideAttach c pa ta →
      M.W.SideAttach c pb tb → M.W.sidePt pa ta ≠ M.W.sidePt pb tb →
      ∃ k₁ k₂ : Point, connectedComponentIn (M.D \ c) k₁ ≠ connectedComponentIn (M.D \ c) k₂ ∧
        (sideInArc (pa + ta) (pb + tb) (p + t) → U ⊆ connectedComponentIn (M.D \ c) k₁) ∧
        (¬ sideInArc (pa + ta) (pb + tb) (p + t) → U ⊆ connectedComponentIn (M.D \ c) k₂) ∧
        (sideInArc (pa + ta) (pb + tb) (p' + t') → U' ⊆ connectedComponentIn (M.D \ c) k₁) ∧
        (¬ sideInArc (pa + ta) (pb + tb) (p' + t') →
          U' ⊆ connectedComponentIn (M.D \ c) k₂) := by
    intro c hc pa pb ta tb hA hB hAB
    obtain ⟨K₁, K₂, hne, ⟨k₁, rfl⟩, ⟨k₂, rfl⟩, h₁⟩ := hM.split (hF hc) hA hB hAB
    have hkAB := key_ne_of_pt_ne hA hB hAB
    refine ⟨k₁, k₂, hne, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · grind [region_subset_of_sector]
    · have h' := (sideInArc_swap hkAB (key_ne_of_not_cut hc hcut hA)
        (key_ne_of_not_cut hc hcut hB)).2
      grind [region_subset_of_sector]
    · grind [region_subset_of_sector]
    · have h' := (sideInArc_swap hkAB (key_ne_of_not_cut hc hcut' hA)
        (key_ne_of_not_cut hc hcut' hB)).2
      grind [region_subset_of_sector]
  obtain_u_5
  obtain ⟨u', hu'⟩ := Chazelle.Chain.regionsIn_nonempty hU'
  constructor
  · rintro rfl c hc ⟨pa, pb, ta, tb, hA, hB, hAB, hiff⟩
    obtain ⟨k₁, k₂, hne, h1, h2, h1', h2'⟩ := harcs c hc hA hB hAB
    by_cases hx : sideInArc (pa + ta) (pb + tb) (p + t)
    · exact hne ((connectedComponentIn_eq (h1 hx hu)).trans (connectedComponentIn_eq (h2' (hiff.1 hx) hu)).symm)
    · exact hne ((connectedComponentIn_eq (auto h1' _ hu)).trans (connectedComponentIn_eq (h2 hx hu)).symm)
  · intro hno
    by_contra hUU
    have hcomp : connectedComponentIn (freeIn M.D F) u ≠ connectedComponentIn (freeIn M.D F) u' := by
      rw [← Chazelle.Chain.regionsIn_eq_component hU hu,
        ← Chazelle.Chain.regionsIn_eq_component hU' hu']
      omega
    have hex : ∃ c ∈ F, connectedComponentIn (M.D \ c) u ≠ connectedComponentIn (M.D \ c) u' := by
      by_contra hall
      push Not at hall
      exact hcomp (sameComp_of_forall (hM.sys F hF hfin) hM.preconn subset_rfl
        (Chazelle.Chain.regionsIn_subset hU hu) (Chazelle.Chain.regionsIn_subset hU' hu') hall)
    obtain ⟨c, hc, hcne⟩ := hex
    obtain_a
    have hAB : M.W.sidePt pa ta ≠ M.W.sidePt pb tb := by grind
    obtain ⟨k₁, k₂, -, h1, h2, h1', h2'⟩ := harcs c hc hA hB hAB
    apply hno c hc
    refine ⟨pa, pb, ta, tb, hA, hB, hAB, ?_⟩
    by_cases hx : sideInArc (pa + ta) (pb + tb) (p + t) <;>
      by_cases hx' : sideInArc (pa + ta) (pb + tb) (p' + t')
    · exact absurd ((connectedComponentIn_eq (h1 hx hu)).symm.trans
        (connectedComponentIn_eq (h1' hx' hu'))) hcne
    · grind
    · grind
    · exact absurd ((connectedComponentIn_eq (h2 hx hu)).symm.trans
        (connectedComponentIn_eq (h2' hx' hu'))) hcne
