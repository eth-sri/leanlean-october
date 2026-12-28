module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Chain.Submap
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The dual graph of a submap of a chord system is a tree

Domain-parametrised version of the first part of `Chazelle/Visibility/DualTree.lean` (up to
`dual_isTree`), for a `ChordSystem D F`.  For a submap `S ⊆ F` the *dual graph* has the regions
of `S` as vertices, two distinct regions being adjacent when some chord of `S` *touches* both
(`TouchesIn D c U`: a point of `c ∩ D` lies in the closure of `U`).

* `ChordSystem.touches_iff`: every chord of `S` touches exactly two regions of `S`;
* `ChordSystem.dualGraph_reachable`: the dual graph is connected (induction on `S`);
* `ChordSystem.dual_isTree`: for a connected nonempty domain the dual graph on the regions
  (`dualTreeIn D S`) is a tree (Chazelle's Lemma 2.2, tree part);
* `ChordSystem.dualTree_card_edgeSet`: it has exactly `S.ncard` edges.

The chain instance is at the end (`Chain.dual_isTree`).  The contraction part of the interior
file (`SameRegion`, `sameRegion_iff_reflTransGen`) is not ported here.
-/

namespace Chazelle.Chain

@[expose] public section

open Set Filter Topology Metric
variable {S : Set (Set Point)} {c R U R₁ R₂ c' V : Set Point}

variable {D : Set Point} {F : Set (Set Point)}

/-! ### Touching -/

/-- A chord `c` *touches* a set `U`: some interior point of `c` lies in the closure of `U`. -/
def TouchesIn (D : Set Point) (c U : Set Point) : Prop := ∃ z ∈ c ∩ D, z ∈ closure U

/-- The centre of a half-disk is in its closure. -/
theorem mem_closure_halfDisk {w : Point} {r τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (hr : 0 < r) :
    w ∈ closure (halfDisk w r τ) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  set s := min ε r / 2 with hs
  have_hs0
  refine ⟨(w.1, w.2 + τ * s), auto vert_mem_halfDisk, ?_⟩
  rw [dist_comm, dist_eq_norm, Prod.norm_def]
  simp only [Geometry.sub_fst, Geometry.sub_snd, sub_self, norm_zero, add_sub_cancel_left,
    Real.norm_eq_abs, abs_mul, abs_of_pos hs0]
  rcases hτ with rfl | rfl <;> simp [show s < ε by grind, hε]

section
variable (hF : ChordSystem D F) (hS : S ⊆ F) (hc : c ∈ F) (hcS : c ∉ S) (hR : R ∈ regionsIn D S)
  (hcR : c ∩ D ⊆ R)
include hF hS hc hcS hR hcR

/-- Both regions produced by splitting along `c` are touched by `c`. -/
theorem ChordSystem.touches_of_subset_split
    (hU : U ∈ regionsIn D (insert c S)) (hUR : U ⊆ R) : TouchesIn D c U := by
  obtain ⟨z₀, hz₀⟩ := (hF.chord_inter_nonempty_isPreconnected hc).1
  obtain ⟨u, hu⟩ := regionsIn_nonempty hU
  obtain ⟨w, hw, r, hr, τ, hτ, -, hsub⟩ := hF.exists_halfDisk_subset hS hc hcS hz₀ hU hu ((regionsIn_eq_component hR (hcR hz₀)) ▸ hUR hu)
  exact ⟨w, hw, closure_mono hsub (mem_closure_halfDisk hτ hr)⟩

/-- **A chord touches exactly the two regions it separates.**  With the data of
`regionsIn_insert`, a region of `insert c S` is touched by `c` iff it is `R₁` or `R₂`. -/
theorem ChordSystem.touches_iff_of_split
    (hunion : R₁ ∪ R₂ = R \ c) (hR₁ : R₁ ∈ regionsIn D (insert c S))
    (hR₂ : R₂ ∈ regionsIn D (insert c S))
    (heq : regionsIn D (insert c S) = (regionsIn D S \ {R}) ∪ {R₁, R₂}) :
    ∀ W ∈ regionsIn D (insert c S), TouchesIn D c W ↔ W = R₁ ∨ W = R₂ := by
  have_hR₁R
  intro W hW
  constructor
  · rintro ⟨z⟩
    by_contra hnot
    have hW' : W ∈ regionsIn D S \ {R} := by
      grind
    rw [Set.mem_sdiff, mem_singleton_iff] at hW'
    have hdisj : Disjoint (closure W) R :=
      (regionsIn_disjoint_of_ne hW'.1 hR hW'.2).closure_left (hF.regionsIn_open hS hR)
    grind
  grind [touches_of_subset_split]

end

section
variable (hF : ChordSystem D F)
include hF

/-- Every chord of a submap touches exactly two regions of it, and they are distinct. -/
theorem ChordSystem.touches_iff (hS : S ⊆ F)
 (hc : c ∈ S) :
    ∃ R₁ R₂, R₁ ≠ R₂ ∧ ∀ W ∈ regionsIn D S, TouchesIn D c W ↔ W = R₁ ∨ W = R₂ := by
  have hS' : S \ {c} ⊆ F := by grind
  have hins : insert c (S \ {c}) = S := by grind
  obtain ⟨R, hR, hcR, R₁, R₂, hne, hunion⟩ :=
    auto hF.regionsIn_insert hS' (hS hc)
  refine ⟨R₁, R₂, hne, ?_⟩
  grind [touches_iff_of_split]

/-- If a chord `c' ≠ c` touches `R` and `R₁ ∪ R₂ = R \ c`, then it touches `R₁` or `R₂`. -/
theorem ChordSystem.touches_split_or (hc : c ∈ F)
    (hc' : c' ∈ F) (hne : c ≠ c') (hunion : R₁ ∪ R₂ = R \ c)
    (h : TouchesIn D c' R) : TouchesIn D c' R₁ ∨ TouchesIn D c' R₂ := by
  obtain ⟨z, hz, hzR⟩ := h
  rcases (show closure R ⊆ closure R₁ ∪ closure R₂ ∪ c by
      refine (closure_mono (show R ⊆ R₁ ∪ R₂ ∪ c by
          grind)).trans ?_
      rw [closure_union, closure_union, (hF.isClosed_chord hc).closure_eq]) hzR with (h1 | h2) | h3
  · grind [TouchesIn]
  · grind [TouchesIn]
  · exact absurd hz.2 (hF.inter_subset_compl hc hc' hne (by grind))

end

/-! ### The dual graph -/

/-- Adjacency of the dual graph of `S`: two distinct regions of `S` touched by a common chord
of `S`. -/
def DualAdjIn (D : Set Point) (S : Set (Set Point)) (U V : Set Point) : Prop :=
  U ∈ regionsIn D S ∧ V ∈ regionsIn D S ∧ U ≠ V ∧ ∃ c ∈ S, TouchesIn D c U ∧ TouchesIn D c V

theorem DualAdjIn.symm (h : DualAdjIn D S U V) :
    DualAdjIn D S V U := by
  grind [DualAdjIn]

/-- The dual graph of the submap `S`, on the ambient type `Set Point`: vertices outside
`regionsIn D S` are isolated. -/
def dualGraphIn (D : Set Point) (S : Set (Set Point)) : SimpleGraph (Set Point) where
  Adj := DualAdjIn D S
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

/-- The dual graph on the regions of `S`: the induced subgraph of `dualGraphIn D S` on
`regionsIn D S`. -/
abbrev dualTreeIn (D : Set Point) (S : Set (Set Point)) : SimpleGraph (regionsIn D S) :=
  (dualGraphIn D S).induce (regionsIn D S)

/-- The two regions touched by a chord are adjacent in the dual graph. -/
theorem dualGraphIn_adj_of_touches (hc : c ∈ S)
 (hU : U ∈ regionsIn D S) (hV : V ∈ regionsIn D S) (hne : U ≠ V)
    (h1 : TouchesIn D c U) (h2 : TouchesIn D c V) : (dualGraphIn D S).Adj U V :=
  ⟨hU, hV, hne, c, hc, h1, h2⟩

/-! ### Connectivity -/

section
variable (hF : ChordSystem D F)
include hF

/-- The inductive step of connectivity: if the dual graph of `S` is connected on its regions,
so is the dual graph of `insert c S`. -/
theorem ChordSystem.dualGraph_reachable_insert
    (hS : S ⊆ F) (hc : c ∈ F) (hcS : c ∉ S)
    (ih : ∀ U ∈ regionsIn D S, ∀ V ∈ regionsIn D S, (dualGraphIn D S).Reachable U V) :
    ∀ U ∈ regionsIn D (insert c S), ∀ V ∈ regionsIn D (insert c S),
      (dualGraphIn D (insert c S)).Reachable U V := by
  obtain_R
  have htouch := hF.touches_iff_of_split hS hc hcS hR hcR hunion hR₁ hR₂ heq
  set G' := dualGraphIn D (insert c S) with hG'
  have_hR₁R
  have hadj12 : G'.Adj R₁ R₂ :=
    (by grind [dualGraphIn_adj_of_touches])
  -- old regions other than `R` differ from the two new ones
  have hold : ∀ V ∈ regionsIn D S, V ≠ R → V ∈ regionsIn D (insert c S) := by
    grind
  -- the map from old regions to new regions
  let φ : Set Point → Set Point := fun U => if U = R then R₁ else U
  have hφR : φ R = R₁ := by grind
  have hφ : ∀ U, U ≠ R → φ U = U := by grind
  -- an old edge at `R` becomes an edge at `R₁` or `R₂`
  have hedgeR : ∀ V ∈ regionsIn D S, V ≠ R → ∀ c' ∈ S, TouchesIn D c' R → TouchesIn D c' V →
      G'.Reachable R₁ V := by
    intro V hV hVR c' hc' hR' hV'
    have hV'' := hold V hV hVR
    have hne' := (show ∀ V ∈ regionsIn D S, V ≠ R → V ≠ R₁ ∧ V ≠ R₂ by
        intro V hV hVR
        have hdisj := regionsIn_disjoint_of_ne hV hR hVR
        constructor
        · rintro rfl
          obtain ⟨p⟩ := regionsIn_nonempty hR₁
          grind
        · rintro rfl
          obtain ⟨p⟩ := regionsIn_nonempty hR₂
          grind) V hV hVR
    rcases auto hF.touches_split_or hc (hS hc') with h1 | h2
    · exact (dualGraphIn_adj_of_touches (mem_insert_of_mem c hc') hR₁ hV'' hne'.1.symm h1
        hV').reachable
    · exact hadj12.reachable.trans
        (dualGraphIn_adj_of_touches (mem_insert_of_mem c hc') hR₂ hV'' hne'.2.symm h2 hV').reachable
  have hlift : ∀ U V, (dualGraphIn D S).Adj U V → G'.Reachable (φ U) (φ V) := by
    intro U V hUV
    obtain ⟨hU, hV, hUV', c', hc', hU', hV'⟩ := hUV
    by_cases hUR : U = R
    · grind
    · by_cases hVR : V = R
      · subst hVR
        rw [hφR, hφ U hUR]
        exact (auto hedgeR U hU hUR c').symm
      · rw [hφ U hUR, hφ V hVR]
        exact (auto dualGraphIn_adj_of_touches (mem_insert_of_mem c hc') (hold U hU hUR) (hold V hV hVR)).reachable
  have hreach : ∀ U V, (dualGraphIn D S).Reachable U V → G'.Reachable (φ U) (φ V) := by
    intro U V h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hab ih' => exact ih'.trans (auto hlift)
  -- every new region reaches `R₁`
  have hcover : ∀ U ∈ regionsIn D (insert c S), G'.Reachable U R₁ := by
    intro U hU
    rw [heq] at hU
    rcases hU with ⟨hU, hUR⟩ | hU
    · grind
    · rcases hU with rfl | rfl
      · grind
      · exact hadj12.reachable.symm
  intro U hU V hV
  exact (hcover U hU).trans (hcover V hV).symm

/-- **The dual graph is connected**: any two regions of a submap are joined by a walk. -/
theorem ChordSystem.dualGraph_reachable (hD : IsPreconnected D)
    (hne : D.Nonempty) (hS : S ⊆ F) :
    ∀ U ∈ regionsIn D S, ∀ V ∈ regionsIn D S, (dualGraphIn D S).Reachable U V := by
  induction S, (hF.finite.subset hS) using Set.Finite.induction_on with
  | empty =>
    intro U hU V hV
    rw [regionsIn_empty hD hne, mem_singleton_iff] at hU hV
    rw [hU, hV]
  | @insert c S hcS hSfin ih =>
    grind [dualGraph_reachable_insert]

/-- The regions of a submap form a nonempty set. -/
theorem ChordSystem.regionsIn_nonempty_set (hD : IsPreconnected D)
    (hne : D.Nonempty) (hS : S ⊆ F) : (regionsIn D S).Nonempty :=
  nonempty_of_ncard_ne_zero (by rw [auto hF.ncard_regionsIn]; omega)

/-- The dual graph on the regions is connected. -/
theorem ChordSystem.dualTree_connected (hD : IsPreconnected D)
    (hne : D.Nonempty) (hS : S ⊆ F) : (dualTreeIn D S).Connected := by
  have := (auto hF.regionsIn_nonempty_set).to_subtype
  refine ⟨fun u v => ?_⟩
  have h := hF.dualGraph_reachable hD hne hS u u.2 v v.2
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  have key : ∀ W (_ : Relation.ReflTransGen (dualGraphIn D S).Adj u W),
      ∀ hW : W ∈ regionsIn D S, (dualTreeIn D S).Reachable u ⟨W, hW⟩ := by
    intro W h
    induction h with
    | refl => intro hW; exact SimpleGraph.Reachable.refl _
    | @tail W V _ hWV ih =>
      intro hV
      have hW := hWV.1
      have hadj : (dualTreeIn D S).Adj ⟨W, hW⟩ ⟨V, hV⟩ := hWV
      exact (ih hW).trans hadj.reachable
  grind

/-! ### Counting edges -/

open Classical in
/-- The edge of the dual graph contributed by a chord `c ∈ S`: the (unordered) pair of the two
regions it touches.  (Junk value for a chord touching fewer or more regions.) -/
noncomputable def edgeOfIn (D : Set Point) (S : Set (Set Point)) (c : Set Point) :
    Sym2 (Set Point) :=
  if h : ∃ R₁ R₂ : Set Point, R₁ ≠ R₂ ∧ ∀ W ∈ regionsIn D S, TouchesIn D c W ↔ W = R₁ ∨ W = R₂
  then s(Classical.choose h, Classical.choose (Classical.choose_spec h))
  else s(∅, ∅)

/-- Every edge of the dual graph is the edge of one of its chords. -/
theorem ChordSystem.edge_eq_edgeOf (hS : S ⊆ F)
 (hUV : (dualGraphIn D S).Adj U V) : ∃ c ∈ S, s(U, V) = edgeOfIn D S c := by
  obtain ⟨hU, hV, hne, c, hc, hU'⟩ := hUV
  refine ⟨c, hc, ?_⟩
  have h := hF.touches_iff hS hc
  unfold edgeOfIn
  rw [dite_eq_left h]
  grind

/-- The edge set of the dual graph is contained in the image of `S` under `edgeOf`. -/
theorem ChordSystem.dualGraph_edgeSet_subset
    (hS : S ⊆ F) : (dualGraphIn D S).edgeSet ⊆ edgeOfIn D S '' S := by
  intro e he
  induction e using Sym2.ind with
  | h U V =>
    rw [SimpleGraph.mem_edgeSet] at he
    grind [edge_eq_edgeOf]

/-- The dual graph has at most `S.ncard` edges. -/
theorem ChordSystem.dualGraph_card_edgeSet_le
    (hS : S ⊆ F) : Nat.card (dualGraphIn D S).edgeSet ≤ S.ncard := by
  have hfin := hF.finite.subset hS
  calc (dualGraphIn D S).edgeSet.ncard
      ≤ (edgeOfIn D S '' S).ncard := ncard_le_ncard (hF.dualGraph_edgeSet_subset hS) (hfin.image _)
    _ ≤ S.ncard := ncard_image_le hfin

/-- The dual graph on the regions has at most `S.ncard` edges. -/
theorem ChordSystem.dualTree_card_edgeSet_le
    (hS : S ⊆ F) : Nat.card (dualTreeIn D S).edgeSet ≤ S.ncard := by
  have :=
    (((hF.finite.subset hS).image _).subset (hF.dualGraph_edgeSet_subset hS)).to_subtype
  calc Nat.card (dualTreeIn D S).edgeSet
      ≤ Nat.card (dualGraphIn D S).edgeSet :=
        Nat.card_le_card_of_injective _
          (SimpleGraph.Embedding.mapEdgeSet (SimpleGraph.Embedding.induce (regionsIn D S))).injective
    _ ≤ S.ncard := hF.dualGraph_card_edgeSet_le hS

/-! ### The tree -/

/-- **The dual graph of a submap is a tree** (Chazelle's Lemma 2.2, interior version): the graph
on the regions of `S ⊆ chords P` in which two regions are adjacent when a chord of `S` touches
both is connected and acyclic. -/
theorem ChordSystem.dual_isTree (hD : IsPreconnected D)
    (hne : D.Nonempty) (hS : S ⊆ F) :
    (dualTreeIn D S).IsTree := by
  have := (auto hF.regionsIn_finite).to_subtype
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hconn := auto hF.dualTree_connected
  refine ⟨hconn, ?_⟩
  have h1 := hconn.card_vert_le_card_edgeSet_add_one
  have h2 := hF.dualTree_card_edgeSet_le hS
  have h3 : Nat.card (regionsIn D S) = S.ncard + 1 := by
    rw [Nat.card_coe_set_eq, auto hF.ncard_regionsIn]
  omega

/-- The dual tree has exactly `S.ncard` edges. -/
theorem ChordSystem.dualTree_card_edgeSet (hD : IsPreconnected D)
    (hne : D.Nonempty) (hS : S ⊆ F) : Nat.card (dualTreeIn D S).edgeSet = S.ncard := by
  have h1 := (auto hF.dualTree_connected).card_vert_le_card_edgeSet_add_one
  have h2 := hF.dualTree_card_edgeSet_le hS
  have h3 : Nat.card (regionsIn D S) = S.ncard + 1 := by
    rw [Nat.card_coe_set_eq, auto hF.ncard_regionsIn]
  omega

end

/-! ### The chain instance -/

variable (C : Chain)
