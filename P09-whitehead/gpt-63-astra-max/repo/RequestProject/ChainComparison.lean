module

public import RequestProject.PresentationDisks

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical

namespace FiniteChains.ClassicalCW.ChainWords

open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment
open Set Topology
variable (K : Whitehead.TwoComplex) {n : ℕ}
  (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set K)) (hC : Monotone C)
  (hconn : ∀ i, ConnectedSpace (C i : Set K)) [Choices C]

/-! Connectedness and compatible spanning trees for the simultaneous
original-cell models. -/

/-- A relative construction can fix the tree on its original graph.
The unseeded construction obtains one from connectedness. -/
class TreeChoice where
  initial : Option (Comb.SpanningTree (subcomplexGraph (C 0)))

variable [TreeChoice K C]

section

omit [TreeChoice K C]

include hconn in
theorem wordDisk_connected i :
    ConnectedSpace (DiskAttachment (wordAttaching C hC i)) := Whitehead.connectedSpace_of_homotopyEquiv (wordDiskEquiv K C hC i).symm

include hC hconn

theorem graph_connected i : Comb.IsConnected (subcomplexGraph (C i)) := by
  letI := subcomplexZeroSkeleton_discrete (C i)
  letI : ConnectedSpace (DiskAttachment
      (boundaryWordsAttaching (skeletonAttachingMap (C i : Set K) 1) (word C hC i))) :=
    wordDisk_connected K C hC hconn i
  exact graphCx_isConnected_of_wordDisks (skeletonAttachingMap (C i : Set K) 1) (word C hC i)

theorem graph_nonempty i : Nonempty (subcomplexGraph (C i)).V := by
  letI := subcomplexZeroSkeleton_discrete (C i)
  letI : ConnectedSpace (DiskAttachment
      (boundaryWordsAttaching (skeletonAttachingMap (C i : Set K) 1) (word C hC i))) :=
    wordDisk_connected K C hC hconn i
  exact graph_vertices_nonempty_of_wordDisks (V := SkeletonCarrier (C i : Set K) 1)
    (skeletonAttachingMap (C i : Set K) 1) (word C hC i)

end

def boundedStage (n r : ℕ) : Fin (n + 1) :=
  ⟨min r n, Nat.lt_succ_of_le (Nat.min_le_right ..)⟩

theorem boundedStage_monotone n : Monotone (boundedStage n) :=
  fun _ _ h => min_le_min h le_rfl

def boundedGraph r := subcomplexGraph (C (boundedStage n r))

def boundedGraphInclusion r :=
  subcomplexGraphInclusion (hC (boundedStage_monotone n (Nat.le_succ r)))

include hconn in
theorem boundedGraphs_have_compatible_trees :
    ∃ T : ∀ r, Comb.SpanningTree (boundedGraph K C r),
      (∀ S, TreeChoice.initial = some S → T 0 = S) ∧
      ∀ r e, (T (r + 1)).isTree ((boundedGraphInclusion K C hC r).onE e) ↔ (T r).isTree e := by
  letI : Nonempty (boundedGraph K C 0).V := graph_nonempty K C hC hconn (boundedStage n 0)
  let v : (boundedGraph K C 0).V := Classical.choice inferInstance
  obtain ⟨R₀, hroot⟩ := Comb.SpanningTree.exists_of_isConnected
    (graph_connected K C hC hconn (boundedStage n 0)) v
  let T₀ :=
    TreeChoice.initial.getD R₀
  have hseed : ∀ S, TreeChoice.initial = some S → T₀ = S := by
    intro S hS
    dsimp only [T₀]
    rw [hS]
    rfl
  obtain ⟨T, hT₀, hT⟩ := Comb.SpanningTree.exists_compatible_trees
    (boundedGraph K C) (boundedGraphInclusion K C hC)
    (fun r => graph_connected K C hC hconn (boundedStage n r))
    (fun r => subcomplexGraphInclusion_injective_V _)
    (fun r => subcomplexGraphInclusion_injective_E _) T₀
  exact ⟨T, fun S hS => hT₀.trans (hseed S hS), hT⟩

end FiniteChains.ClassicalCW.ChainWords

namespace FiniteChains.ClassicalCW

open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment
open Set Topology
variable (K : Whitehead.TwoComplex)

/-! The coherent word-disk models form actual commuting squares with
the original subcomplex inclusions. -/

theorem subcomplexAsDiskAttachment_natural
    {C D : CWComplex.Subcomplex Set.univ} h
    x :
    subcomplexAsDiskAttachment K D (Set.inclusion h x) =
      subcomplexDiskMap h 2 (subcomplexAsDiskAttachment K C x) := by
  apply (skeletonAttachmentHomeomorph (D : Set K) 2).injective
  rw [subcomplexDiskMap_skeleton]
  change (skeletonAttachmentHomeomorph (D : Set K) 2)
      ((skeletonAttachmentHomeomorph (D : Set K) 2).symm _) =
    subcomplexSkeletonInclusion h 3
      ((skeletonAttachmentHomeomorph (C : Set K) 2)
        ((skeletonAttachmentHomeomorph (C : Set K) 2).symm _))
  rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  rfl

namespace ChainWords

variable {n : ℕ} (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set K)) (hC : Monotone C)
  [Choices C]

omit [Choices C] in
theorem rawAttaching_natural {i k : Fin (n + 1)} hik
    j a :
    subcomplexGraphDiskMap (hC hik) (rawAttaching C i ⟨j, a⟩) =
      rawAttaching C k ⟨subcomplexCellInclusion (hC hik) 2 j, a⟩ :=
  congrArg (fun f => f a) (subcomplexCellBoundary_natural (hC hik) j)

theorem wordAttaching_natural {i k : Fin (n + 1)} hik
    j a :
    subcomplexGraphDiskMap (hC hik) (wordAttaching C hC i ⟨j, a⟩) =
      wordAttaching C hC k ⟨subcomplexCellInclusion (hC hik) 2 j, a⟩ := by
  change subcomplexGraphDiskMap _ ((word C hC i j).boundaryMap a) =
    (word C hC k _).boundaryMap a
  rw [word_natural C hC hik]
  exact congrArg (fun f => f a) (subcomplexBoundaryWord_map (hC hik) (word C hC i j))

def rawDiskInclusion {i k : Fin (n + 1)} hik :=
  diskFamilyMap (rawAttaching C i) (rawAttaching C k) (subcomplexGraphDiskMap (hC hik))
    (subcomplexCellInclusion (hC hik) 2) (rawAttaching_natural K C hC hik)

def wordDiskInclusion {i k : Fin (n + 1)} hik :=
  diskFamilyMap (wordAttaching C hC i) (wordAttaching C hC k)
    (subcomplexGraphDiskMap (hC hik)) (subcomplexCellInclusion (hC hik) 2)
    (wordAttaching_natural K C hC hik)

theorem wordDiskChange_natural {i k : Fin (n + 1)} hik :
    (wordDiskInclusion K C hC hik).comp (wordDiskChange C hC i).toFun =
      (wordDiskChange C hC k).toFun.comp (rawDiskInclusion K C hC hik) :=
  naturalDiskAttachingEquiv_natural _ _ (attachingHomotopy C hC i)
    _ _ (attachingHomotopy C hC k) (subcomplexGraphDiskMap (hC hik))
    (subcomplexCellInclusion (hC hik) 2) (rawAttaching_natural K C hC hik)
    (wordAttaching_natural K C hC hik)
    fun t j a => (attachingHomotopy_natural C hC hik j t a).symm

def rawBaseChange i :=
  diskAttachmentBaseChangeHomotopyEquiv (skeletonAttachingMap (C i : Set K) 2)
    (skeletonAsDiskAttachment (C i : Set K) 1).toHomotopyEquiv

section

omit [Choices C]

theorem rawBaseChange_natural {i k : Fin (n + 1)} hik :
    (rawDiskInclusion K C hC hik).comp (rawBaseChange K C i).toFun =
      (rawBaseChange K C k).toFun.comp (subcomplexDiskMap (hC hik) 2) := by
  apply hom_ext (skeletonAttachingMap (C i : Set K) 2)
    (boundaryFamilyInclusion (RelCWComplex.cell (C i : Set K) 2) (Fin 2 → ℝ))
  · intro x
    change rawDiskInclusion K C hC hik
      (diskAttachmentBaseChangeHomotopyEquiv (skeletonAttachingMap (C i : Set K) 2)
        (skeletonAsDiskAttachment (C i : Set K) 1).toHomotopyEquiv
        (old (skeletonAttachingMap (C i : Set K) 2)
          (boundaryFamilyInclusion (RelCWComplex.cell (C i : Set K) 2) (Fin 2 → ℝ)) x)) = _
    rw [diskAttachmentBaseChangeHomotopyEquiv_old]
    change diskFamilyMap _ _ _ _ _ (old _ _ _) =
      diskAttachmentBaseChangeHomotopyEquiv _ _ (subcomplexDiskMap _ 2 (old _ _ x))
    rw [diskFamilyMap_old, subcomplexDiskMap_old, diskAttachmentBaseChangeHomotopyEquiv_old]
    congr 1
    change (skeletonAttachmentHomeomorph (C k : Set K) 1).symm
      (subcomplexSkeletonInclusion (hC hik) 2
        ((skeletonAttachmentHomeomorph (C i : Set K) 1)
          ((skeletonAttachmentHomeomorph (C i : Set K) 1).symm x))) = _
    rw [Homeomorph.apply_symm_apply]
    rfl
  · rintro ⟨j, x⟩
    change rawDiskInclusion K C hC hik (diskAttachmentBaseChangeHomotopyEquiv _ _ (cell _ _ ⟨j, x⟩)) = _
    rw [diskAttachmentBaseChangeHomotopyEquiv_cell]
    change diskFamilyMap _ _ _ _ _ (cell _ _ _) =
      diskAttachmentBaseChangeHomotopyEquiv _ _ (subcomplexDiskMap _ 2 (cell _ _ ⟨j, x⟩))
    rw [diskFamilyMap_cell, subcomplexDiskMap_cell, diskAttachmentBaseChangeHomotopyEquiv_cell]
    rfl

theorem rawDiskEquiv_natural {i k : Fin (n + 1)} hik x :
    rawDiskInclusion K C hC hik (rawDiskEquiv K C i x) =
      rawDiskEquiv K C k (Set.inclusion (hC hik) x) := by
  change rawDiskInclusion K C hC hik
      (rawBaseChange K C i (subcomplexAsDiskAttachment K (C i) x)) =
    rawBaseChange K C k (subcomplexAsDiskAttachment K (C k) (Set.inclusion (hC hik) x))
  rw [subcomplexAsDiskAttachment_natural K (hC hik) x]
  exact congrArg (fun f => f (subcomplexAsDiskAttachment K (C i) x))
    (rawBaseChange_natural K C hC hik)

end

theorem wordDiskEquiv_natural {i k : Fin (n + 1)} hik :
    (wordDiskInclusion K C hC hik).comp (wordDiskEquiv K C hC i).toFun =
      (wordDiskEquiv K C hC k).toFun.comp
        ⟨Set.inclusion (hC hik), continuous_inclusion (hC hik)⟩ := by
  ext x
  change wordDiskInclusion K C hC hik (wordDiskChange C hC i (rawDiskEquiv K C i x)) = _
  have h := congrArg (fun f => f (rawDiskEquiv K C i x)) (wordDiskChange_natural K C hC hik)
  change wordDiskInclusion K C hC hik (wordDiskChange C hC i (rawDiskEquiv K C i x)) =
    wordDiskChange C hC k (rawDiskInclusion K C hC hik (rawDiskEquiv K C i x)) at h
  rw [h, rawDiskEquiv_natural]
  rfl

theorem wordDiskInclusion_killsPi2_iff {i k : Fin (n + 1)} hik :
    Whitehead.KillsPi2 (wordDiskInclusion K C hC hik) ↔
      Whitehead.KillsPi2 (⟨Set.inclusion (hC hik), continuous_inclusion (hC hik)⟩ :
        C((C i : Set K), (C k : Set K))) := by
  apply Whitehead.killsPi2_homotopyEquiv_square_iff
    (wordDiskEquiv K C hC i) (wordDiskEquiv K C hC k)
  rw [wordDiskEquiv_natural]

end ChainWords

end FiniteChains.ClassicalCW

namespace FiniteChains.ClassicalCW.ChainWords

section

open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment
open Set Topology
open scoped ContinuousMap
variable (K : Whitehead.TwoComplex) {n : ℕ}
  (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set K)) (hC : Monotone C)
  (hconn : ∀ i, ConnectedSpace (C i : Set K)) [Choices C] [TreeChoice K C]

/-! A simultaneous tree collapse of the actual graph-and-disk models. -/

omit [Choices C] [TreeChoice K C] in
theorem boundedTrees_compatible
    (T : ∀ r, Comb.SpanningTree (boundedGraph K C r))
    (hT : ∀ r e, (T (r + 1)).isTree ((boundedGraphInclusion K C hC r).onE e) ↔
      (T r).isTree e) {r s : ℕ} hrs
    e :
    (T s).isTree ((subcomplexGraphInclusion (hC (boundedStage_monotone n hrs))).onE e) ↔
      (T r).isTree e := by
  induction s, hrs using Nat.le_induction with
  | base => rfl
  | succ s hrs ih =>
      exact (hT s ((subcomplexGraphInclusion
        (hC (boundedStage_monotone n hrs))).onE e)).trans ih

include hconn in
theorem finiteGraphs_have_compatible_trees :
    ∃ T : ∀ i, Comb.SpanningTree (subcomplexGraph (C i)),
      (∀ S, TreeChoice.initial = some S → T 0 = S) ∧
      ∀ {i k : Fin (n + 1)} hik e,
        (T k).isTree ((subcomplexGraphInclusion (hC hik)).onE e) ↔ (T i).isTree e := by
  obtain ⟨T, hT₀, hT⟩ := boundedGraphs_have_compatible_trees K C hC hconn
  have hs i : boundedStage n i.val = i := by
    apply Fin.ext
    exact Nat.min_eq_left (Nat.le_of_lt_succ i.isLt)
  let U i : Comb.SpanningTree (subcomplexGraph (C i)) := (hs i) ▸ T i.val
  have transport a b (hab : a ≤ b) i k
      (ha : boundedStage n a = i) (hb : boundedStage n b = k) hik :
      ∀ e : (subcomplexGraph (C i)).E,
        (show Comb.SpanningTree (subcomplexGraph (C k)) from hb ▸ T b).isTree
            ((subcomplexGraphInclusion (hC hik)).onE e) ↔
          (show Comb.SpanningTree (subcomplexGraph (C i)) from ha ▸ T a).isTree e := by
    subst i
    subst k
    exact boundedTrees_compatible K C hC T hT hab
  refine ⟨U, ?_, ?_⟩
  · intro S hS
    exact hT₀ S hS
  · intro i k hik e
    exact transport i.val k.val (show i.val ≤ k.val from hik) i k (hs i) (hs k) hik e

def chainTree i :=
  Classical.choose (finiteGraphs_have_compatible_trees K C hC hconn) i

theorem chainTree_zero S
    (hS : TreeChoice.initial = some S) :
    chainTree K C hC hconn 0 = S :=
  (Classical.choose_spec (finiteGraphs_have_compatible_trees K C hC hconn)).1 S hS

theorem chainTree_compatible {i k : Fin (n + 1)} hik
    e :
    (chainTree K C hC hconn k).isTree ((subcomplexGraphInclusion (hC hik)).onE e) ↔
      (chainTree K C hC hconn i).isTree e :=
  (Classical.choose_spec (finiteGraphs_have_compatible_trees K C hC hconn)).2 hik e

abbrev RoseGen i :=
  {e : (subcomplexGraph (C i)).E // ¬(chainTree K C hC hconn i).isTree e}

def roseGenInclusion {i k : Fin (n + 1)} (hik : i ≤ k) :
    RoseGen K C hC hconn i ↪ RoseGen K C hC hconn k where
  toFun e := ⟨(subcomplexGraphInclusion (hC hik)).onE e.val,
    fun ht => e.property ((chainTree_compatible K C hC hconn hik e.val).mp ht)⟩
  inj' := by
    intro e f hef
    apply Subtype.ext
    exact subcomplexGraphInclusion_injective_E (hC hik) (congrArg Subtype.val hef)

def graphCollapse i :
    DiskAttachment (skeletonAttachingMap (C i : Set K) 1) ≃ₕ
      ClassicalGraphModel.Rose (RoseGen K C hC hconn i) := by
  letI := subcomplexZeroSkeleton_discrete (C i)
  exact graphRoseHomotopyEquiv (skeletonAttachingMap (C i : Set K) 1)
    (skeletonAttachingMap (C i : Set K) 1).continuous (chainTree K C hC hconn i)

theorem graphCollapse_natural {i k : Fin (n + 1)} hik :
    (diskRoseMap (roseGenInclusion K C hC hconn hik)).comp
        (graphCollapse K C hC hconn i).toFun =
      (graphCollapse K C hC hconn k).toFun.comp (subcomplexGraphDiskMap (hC hik)) := by
  letI := subcomplexZeroSkeleton_discrete (C i)
  letI := subcomplexZeroSkeleton_discrete (C k)
  have H := graphRoseHomotopyEquiv_natural
    (skeletonAttachingMap (C i : Set K) 1) (skeletonAttachingMap (C i : Set K) 1).continuous
    (skeletonAttachingMap (C k : Set K) 1) (skeletonAttachingMap (C k : Set K) 1).continuous
    (chainTree K C hC hconn i) (chainTree K C hC hconn k)
    (subcomplexGraphInclusion (hC hik)) (chainTree_compatible K C hC hconn hik)
    (subcomplexGraphDiskMap (hC hik)) (subcomplexGraphDiskMap_old (hC hik))
    fun j x => subcomplexDiskMap_cell (hC hik) 1 j x
  assumption

def collapsedAttaching i :=
  (graphCollapse K C hC hconn i).toFun.comp (wordAttaching C hC i)

theorem collapsedAttaching_natural {i k : Fin (n + 1)} hik
    j a :
    diskRoseMap (roseGenInclusion K C hC hconn hik) (collapsedAttaching K C hC hconn i ⟨j, a⟩) =
      collapsedAttaching K C hC hconn k ⟨subcomplexCellInclusion (hC hik) 2 j, a⟩ := by
  have H := congrArg (fun f => f (wordAttaching C hC i ⟨j, a⟩))
    (graphCollapse_natural K C hC hconn hik)
  change _ = graphCollapse K C hC hconn k
    (subcomplexGraphDiskMap (hC hik) (wordAttaching C hC i ⟨j, a⟩)) at H
  erw [wordAttaching_natural] at H
  exact H

def collapsedDiskInclusion {i k : Fin (n + 1)} hik :=
  diskFamilyMap (collapsedAttaching K C hC hconn i) (collapsedAttaching K C hC hconn k)
    (diskRoseMap (roseGenInclusion K C hC hconn hik))
    (subcomplexCellInclusion (hC hik) 2) (collapsedAttaching_natural K C hC hconn hik)

def collapsedDiskChange i :=
  diskAttachmentBaseChangeHomotopyEquiv (wordAttaching C hC i) (graphCollapse K C hC hconn i)

theorem collapsedDiskChange_natural {i k : Fin (n + 1)} hik :
    (collapsedDiskInclusion K C hC hconn hik).comp (collapsedDiskChange K C hC hconn i).toFun =
      (collapsedDiskChange K C hC hconn k).toFun.comp (wordDiskInclusion K C hC hik) := by
  apply hom_ext (wordAttaching C hC i)
    (boundaryFamilyInclusion (RelCWComplex.cell (C i : Set K) 2) (Fin 2 → ℝ))
  · intro x
    have hleft := (congrArg (collapsedDiskInclusion K C hC hconn hik)
      (diskAttachmentBaseChangeHomotopyEquiv_old (wordAttaching C hC i)
        (graphCollapse K C hC hconn i) x)).trans
      (diskFamilyMap_old (collapsedAttaching K C hC hconn i) (collapsedAttaching K C hC hconn k)
        (diskRoseMap (roseGenInclusion K C hC hconn hik)) (subcomplexCellInclusion (hC hik) 2)
        (collapsedAttaching_natural K C hC hconn hik) (graphCollapse K C hC hconn i x))
    have hright := (congrArg (collapsedDiskChange K C hC hconn k)
      (diskFamilyMap_old (wordAttaching C hC i) (wordAttaching C hC k)
        (subcomplexGraphDiskMap (hC hik)) (subcomplexCellInclusion (hC hik) 2)
        (wordAttaching_natural K C hC hik) x)).trans
      (diskAttachmentBaseChangeHomotopyEquiv_old (wordAttaching C hC k)
        (graphCollapse K C hC hconn k) (subcomplexGraphDiskMap (hC hik) x))
    have hmid := congrArg (old (collapsedAttaching K C hC hconn k)
      (boundaryFamilyInclusion (RelCWComplex.cell (C k : Set K) 2) (Fin 2 → ℝ)))
      (congrArg (fun f => f x) (graphCollapse_natural K C hC hconn hik))
    exact hleft.trans (hmid.trans hright.symm)
  · rintro ⟨j, x⟩
    have hleft := (congrArg (collapsedDiskInclusion K C hC hconn hik)
      (diskAttachmentBaseChangeHomotopyEquiv_cell (wordAttaching C hC i)
        (graphCollapse K C hC hconn i) ⟨j, x⟩)).trans
      (diskFamilyMap_cell (collapsedAttaching K C hC hconn i) (collapsedAttaching K C hC hconn k)
        (diskRoseMap (roseGenInclusion K C hC hconn hik)) (subcomplexCellInclusion (hC hik) 2)
        (collapsedAttaching_natural K C hC hconn hik) j x)
    have hright := (congrArg (collapsedDiskChange K C hC hconn k)
      (diskFamilyMap_cell (wordAttaching C hC i) (wordAttaching C hC k)
        (subcomplexGraphDiskMap (hC hik)) (subcomplexCellInclusion (hC hik) 2)
        (wordAttaching_natural K C hC hik) j x)).trans
      (diskAttachmentBaseChangeHomotopyEquiv_cell (wordAttaching C hC k)
        (graphCollapse K C hC hconn k) ⟨subcomplexCellInclusion (hC hik) 2 j, x⟩)
    exact hleft.trans hright.symm

theorem collapsedDiskInclusion_killsPi2_iff {i k : Fin (n + 1)} hik :
    Whitehead.KillsPi2 (collapsedDiskInclusion K C hC hconn hik) ↔
      Whitehead.KillsPi2 (⟨Set.inclusion (hC hik), continuous_inclusion (hC hik)⟩ :
        C((C i : Set K), (C k : Set K))) := by
  erw [← wordDiskInclusion_killsPi2_iff]
  apply Whitehead.killsPi2_homotopyEquiv_square_iff
    (collapsedDiskChange K C hC hconn i) (collapsedDiskChange K C hC hconn k)
  erw [collapsedDiskChange_natural]

end

open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment PresModel
open Set Topology

section
variable (K : Whitehead.TwoComplex) {n : ℕ}
  (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set K)) (hC : Monotone C)
  (hconn : ∀ i, ConnectedSpace (C i : Set K)) [Choices C] [TreeChoice K C]

/-! Nonempty canonical presentation words for the entire original CW
filtration. -/

def roseWord i j := (word C hC i j).eraseTree (skeletonAttachingMap (C i : Set K) 1) (chainTree K C hC hconn i)

theorem roseWord_loop_natural {i k : Fin (n + 1)} hik
    j :
    (roseWord K C hC hconn k (subcomplexCellInclusion (hC hik) 2 j)).loopWord =
      (roseWord K C hC hconn i j).loopWord.map
        fun p => (roseGenInclusion K C hC hconn hik p.1, p.2) := by
  letI := subcomplexZeroSkeleton_discrete (C i)
  letI := subcomplexZeroSkeleton_discrete (C k)
  unfold roseWord
  erw [word_natural C hC hik j]
  exact BoundaryWords.eraseTree_loop_natural _ _ _ _
    (subcomplexGraphInclusion (hC hik)) (chainTree_compatible K C hC hconn hik) _

abbrev CanonicalGen i := RoseGen K C hC hconn i ⊕ PUnit.{1}

abbrev CanonicalRel i := RelCWComplex.cell (C i : Set K) 2 ⊕ PUnit.{1}

def canonicalGenInclusion {i k : Fin (n + 1)} (hik : i ≤ k) :
    CanonicalGen K C hC hconn i ↪ CanonicalGen K C hC hconn k :=
  StabilizedDiskPresentation.withDummy (roseGenInclusion K C hC hconn hik)

def canonicalCellInclusion {i k : Fin (n + 1)} (hik : i ≤ k) :
    CanonicalRel K C i ↪ CanonicalRel K C k :=
  StabilizedDiskPresentation.withDummy (subcomplexCellInclusion (hC hik) 2)

theorem canonicalGenInclusion_comp {i k l : Fin (n + 1)} (hik : i ≤ k) (hkl : k ≤ l)
    a :
    canonicalGenInclusion K C hC hconn hkl (canonicalGenInclusion K C hC hconn hik a) =
      canonicalGenInclusion K C hC hconn (hik.trans hkl) a := by
  cases a <;> rfl

def canonicalRelators i :
    CanonicalRel K C i → FreeGroup (CanonicalGen K C hC hconn i)
  | .inl j => FreeGroup.map Sum.inl (FreeGroup.mk (roseWord K C hC hconn i j).loopWord)
  | .inr _ => FreeGroup.of (Sum.inr PUnit.unit)

theorem canonicalRelators_natural {i k : Fin (n + 1)} hik
    j :
    canonicalRelators K C hC hconn k (canonicalCellInclusion K C hC hik j) =
      FreeGroup.map (canonicalGenInclusion K C hC hconn hik) (canonicalRelators K C hC hconn i j) := by
  cases j with
  | inl j =>
      simp only [canonicalRelators, canonicalCellInclusion, StabilizedDiskPresentation.withDummy,
        Function.Embedding.coeFn_mk, Sum.map_inl]
      erw [roseWord_loop_natural]
      simp only [FreeGroup.map.mk, List.map_map]
      rfl
  | inr u =>
      rfl

def canonicalWords i :=
  presCanonicalWords (canonicalRelators K C hC hconn i) (Sum.inr PUnit.unit)

theorem canonicalWords_ne_nil i j :
    canonicalWords K C hC hconn i j ≠ [] := presCanonicalWords_ne_nil _ _ _

theorem canonicalWords_mk i j :
    FreeGroup.mk (canonicalWords K C hC hconn i j) = canonicalRelators K C hC hconn i j :=
  mk_presCanonicalWords ..

def canonicalWordEmbedding {i k : Fin (n + 1)} (hik : i ≤ k) :=
  canonicalPresWordEmbedding _ _ (canonicalGenInclusion K C hC hconn hik)
    (canonicalCellInclusion K C hC hik) (canonicalRelators_natural K C hC hconn hik)
    (Sum.inr PUnit.unit)

def stabilizedAttaching i :=
  StabilizedDiskPresentation.attaching (collapsedAttaching K C hC hconn i)

def stabilizedCellBoundary i j :=
  (stabilizedAttaching K C hC hconn i).comp
    ⟨fun a => ⟨j, a⟩, by
        exact continuous_sigmaMk (σ := fun _ : CanonicalRel K C i => UnitBoundary (Fin 2 → ℝ)) (i := j)⟩

theorem stabilizedCellBoundary_natural {i k : Fin (n + 1)} hik
    j :
    (diskRoseMap (canonicalGenInclusion K C hC hconn hik)).comp
        (stabilizedCellBoundary K C hC hconn i j) =
      stabilizedCellBoundary K C hC hconn k (canonicalCellInclusion K C hC hik j) := by
  ext a
  exact StabilizedDiskPresentation.attaching_natural
    (roseGenInclusion K C hC hconn hik) (subcomplexCellInclusion (hC hik) 2)
    (collapsedAttaching K C hC hconn i) (collapsedAttaching K C hC hconn k)
    (fun z => collapsedAttaching_natural K C hC hconn hik z.1 z.2) ⟨j, a⟩

theorem stabilizedCellBoundary_homotopic i j :
    (stabilizedCellBoundary K C hC hconn i j).Homotopic
      (classicalPresCellBoundary (canonicalWords K C hC hconn i) j
        (canonicalWords_ne_nil K C hC hconn i)) := by
  cases j with
  | inl j =>
      letI := subcomplexZeroSkeleton_discrete (C i)
      have H₀ := (word C hC i j).collapse_homotopic_eraseTree
        (skeletonAttachingMap (C i : Set K) 1) (skeletonAttachingMap (C i : Set K) 1).continuous
        (chainTree K C hC hconn i)
      have H₁ := H₀.trans (boundaryWords_homotopic_classicalWord (roseWord K C hC hconn i j))
      have H := (ContinuousMap.Homotopic.refl (diskRoseMap
        (Sum.inl : RoseGen K C hC hconn i → CanonicalGen K C hC hconn i))).comp H₁
      erw [classicalRoseWordBoundary_map] at H
      have he : FreeGroup.mk ((roseWord K C hC hconn i j).loopWord.map
          fun p => (Sum.inl p.1, p.2)) =
          FreeGroup.mk (canonicalWords K C hC hconn i (Sum.inl j)) := by
        erw [canonicalWords_mk]
        rfl
      exact H.trans ((classicalRoseWordBoundary_homotopic_of_mk_eq he).trans
        (classicalPresWordAttaching_homotopic_read (canonicalWords K C hC hconn i)
          (Sum.inl j) (canonicalWords_ne_nil K C hC hconn i)).symm)
  | inr u =>
      cases u
      have H := (ContinuousMap.Homotopic.refl (diskRoseMap
        (Sum.inr : PUnit → CanonicalGen K C hC hconn i))).comp
          dummyCircleBoundaryHomeomorph_homotopic_word
      erw [classicalRoseWordBoundary_map] at H
      have he :=
        (canonicalWords_mk K C hC hconn i (Sum.inr PUnit.unit)).symm
      exact H.trans ((classicalRoseWordBoundary_homotopic_of_mk_eq he).trans
        (classicalPresWordAttaching_homotopic_read (canonicalWords K C hC hconn i)
          (Sum.inr PUnit.unit) (canonicalWords_ne_nil K C hC hconn i)).symm)

end

open scoped unitInterval ContinuousMap
variable (K : Whitehead.TwoComplex) {n : ℕ}
  (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set K)) (hC : Monotone C)
  (hconn : ∀ i, ConnectedSpace (C i : Set K)) [Choices C] [TreeChoice K C]

/-! Canonical attaching homotopies are chosen once, when a cell first
appears, and pushed through the later generator inclusions. -/

def canonicalCellBoundary i j :=
  classicalPresCellBoundary (canonicalWords K C hC hconn i) j
    (canonicalWords_ne_nil K C hC hconn i)

theorem canonicalCellBoundary_natural {i k : Fin (n + 1)} hik
    j :
    (diskRoseMap (canonicalGenInclusion K C hC hconn hik)).comp
        (canonicalCellBoundary K C hC hconn i j) =
      canonicalCellBoundary K C hC hconn k (canonicalCellInclusion K C hC hik j) := by
  ext a
  exact (canonicalWordEmbedding K C hC hconn hik).classicalPresWordAttaching_natural
    (canonicalWords_ne_nil K C hC hconn i) (canonicalWords_ne_nil K C hC hconn k) ⟨j, a⟩

abbrev CanonicalTopCell := TopCell C ⊕ PUnit.{1}

def canonicalTopCell i : CanonicalRel K C i → CanonicalTopCell K C
  | .inl j => .inl (topCell C hC i j)
  | .inr u => .inr u

def canonicalBirth : CanonicalTopCell K C → Fin (n + 1)
  | .inl j => birth C j
  | .inr _ => 0

def canonicalBirthCell j : CanonicalRel K C (canonicalBirth K C j) :=
  match j with
  | .inl j => .inl (birthCell C j)
  | .inr u => .inr u

section

omit [Choices C] [TreeChoice K C]

theorem canonicalBirth_le i j :
    canonicalBirth K C (canonicalTopCell K C hC i j) ≤ i := by
  cases j with
  | inl j => exact birth_le C (topCell C hC i j) i j.property
  | inr u => exact Fin.zero_le _

theorem canonicalBirthCell_image i j :
    canonicalCellInclusion K C hC (canonicalBirth_le K C hC i j)
      (canonicalBirthCell K C (canonicalTopCell K C hC i j)) = j := by
  cases j <;> rfl

end

def canonicalBirthHomotopy j :=
  Classical.choice (stabilizedCellBoundary_homotopic K C hC hconn
    (canonicalBirth K C j) (canonicalBirthCell K C j))

def canonicalCellHomotopy i j :
    (stabilizedCellBoundary K C hC hconn i j).Homotopy
      (canonicalCellBoundary K C hC hconn i j) where
  toContinuousMap := (diskRoseMap
    (canonicalGenInclusion K C hC hconn (canonicalBirth_le K C hC i j))).comp
      (canonicalBirthHomotopy K C hC hconn (canonicalTopCell K C hC i j)).toContinuousMap
  map_zero_left a := by
    change diskRoseMap _ (canonicalBirthHomotopy K C hC hconn _ (0, a)) = _
    erw [(canonicalBirthHomotopy K C hC hconn _).apply_zero]
    have H := congrArg (fun f => f a) (stabilizedCellBoundary_natural K C hC hconn
      (canonicalBirth_le K C hC i j) (canonicalBirthCell K C (canonicalTopCell K C hC i j)))
    simp_all [canonicalBirthCell_image]
  map_one_left a := by
    change diskRoseMap _ (canonicalBirthHomotopy K C hC hconn _ (1, a)) = _
    erw [(canonicalBirthHomotopy K C hC hconn _).apply_one]
    have H := congrArg (fun f => f a) (canonicalCellBoundary_natural K C hC hconn
      (canonicalBirth_le K C hC i j) (canonicalBirthCell K C (canonicalTopCell K C hC i j)))
    simpa [canonicalBirthCell_image] using! H

theorem canonicalCellHomotopy_natural {i k : Fin (n + 1)} hik
    j t a :
    diskRoseMap (canonicalGenInclusion K C hC hconn hik)
        (canonicalCellHomotopy K C hC hconn i j (t, a)) =
      canonicalCellHomotopy K C hC hconn k (canonicalCellInclusion K C hC hik j) (t, a) := by
  change diskRoseMap _ (diskRoseMap _
      (canonicalBirthHomotopy K C hC hconn (canonicalTopCell K C hC i j) (t, a))) =
    diskRoseMap _ (canonicalBirthHomotopy K C hC hconn
      (canonicalTopCell K C hC k (canonicalCellInclusion K C hC hik j)) (t, a))
  have he : (canonicalGenInclusion K C hC hconn hik ∘
      canonicalGenInclusion K C hC hconn (canonicalBirth_le K C hC i j)) =
      canonicalGenInclusion K C hC hconn ((canonicalBirth_le K C hC i j).trans hik) := by
    funext b
    exact canonicalGenInclusion_comp K C hC hconn _ _ b
  have H := congrArg (fun f => f (canonicalBirthHomotopy K C hC hconn
    (canonicalTopCell K C hC i j) (t, a)))
      ((diskRoseMap_comp ..).trans (congrArg diskRoseMap he))
  cases j with
  | inl j => exact H
  | inr u => exact H

def canonicalAttaching i :=
  classicalPresWordAttaching (canonicalWords K C hC hconn i) (canonicalWords_ne_nil K C hC hconn i)

def canonicalAttachingHomotopy i :
    (stabilizedAttaching K C hC hconn i).Homotopy (canonicalAttaching K C hC hconn i) := by
  let H j := canonicalCellHomotopy K C hC hconn i j
  let F : C(BoundaryFamily (CanonicalRel K C i) (Fin 2 → ℝ),
      C(I, ClassicalGraphModel.Rose (CanonicalGen K C hC hconn i))) :=
    ⟨fun a => ((H a.1).toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry a.2,
      continuous_sigma fun j =>
        ((H j).toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry.continuous⟩
  exact {
    toContinuousMap := F.uncurry.comp ⟨Prod.swap, continuous_swap⟩
    map_zero_left := fun a => (H a.1).apply_zero a.2
    map_one_left := fun a => (H a.1).apply_one a.2 }

def canonicalDiskChange i :=
  naturalDiskAttachingEquiv _ _ (canonicalAttachingHomotopy K C hC hconn i)

def stabilizedDiskInclusion {i k : Fin (n + 1)} hik :=
  StabilizedDiskPresentation.map (roseGenInclusion K C hC hconn hik)
    (subcomplexCellInclusion (hC hik) 2)
    (collapsedAttaching K C hC hconn i) (collapsedAttaching K C hC hconn k)
    fun z => collapsedAttaching_natural K C hC hconn hik z.1 z.2

def canonicalDiskInclusion {i k : Fin (n + 1)} hik :=
  (canonicalWordEmbedding K C hC hconn hik).classicalWordDiskMap
    (canonicalWords_ne_nil K C hC hconn i) (canonicalWords_ne_nil K C hC hconn k)

theorem canonicalDiskChange_natural {i k : Fin (n + 1)} hik :
    (canonicalDiskInclusion K C hC hconn hik).comp (canonicalDiskChange K C hC hconn i).toFun =
      (canonicalDiskChange K C hC hconn k).toFun.comp (stabilizedDiskInclusion K C hC hconn hik) := by
  have H := naturalDiskAttachingEquiv_natural
    (stabilizedAttaching K C hC hconn i) (canonicalAttaching K C hC hconn i)
    (canonicalAttachingHomotopy K C hC hconn i)
    (stabilizedAttaching K C hC hconn k) (canonicalAttaching K C hC hconn k)
    (canonicalAttachingHomotopy K C hC hconn k)
    (diskRoseMap (canonicalGenInclusion K C hC hconn hik))
    (canonicalCellInclusion K C hC hik)
    (fun j a => congrArg (fun f => f a) (stabilizedCellBoundary_natural K C hC hconn hik j))
    (fun j a => congrArg (fun f => f a) (canonicalCellBoundary_natural K C hC hconn hik j))
    fun t j a => canonicalCellHomotopy_natural K C hC hconn hik j t a
  assumption

theorem canonicalDiskInclusion_killsPi2_iff {i k : Fin (n + 1)} hik :
    Whitehead.KillsPi2 (canonicalDiskInclusion K C hC hconn hik) ↔
      Whitehead.KillsPi2 (⟨Set.inclusion (hC hik), continuous_inclusion (hC hik)⟩ :
        C((C i : Set K), (C k : Set K))) := by
  have h₁ : Whitehead.KillsPi2 (canonicalDiskInclusion K C hC hconn hik) ↔
      Whitehead.KillsPi2 (stabilizedDiskInclusion K C hC hconn hik) := by
    apply Whitehead.killsPi2_homotopyEquiv_square_iff
      (canonicalDiskChange K C hC hconn i) (canonicalDiskChange K C hC hconn k)
    erw [canonicalDiskChange_natural]
  have he : DiskPresentationExtension.sourceMap (roseGenInclusion K C hC hconn hik)
      (subcomplexCellInclusion (hC hik) 2) (collapsedAttaching K C hC hconn i)
      (collapsedAttaching K C hC hconn k)
      (fun z => collapsedAttaching_natural K C hC hconn hik z.1 z.2) =
      collapsedDiskInclusion K C hC hconn hik := rfl
  exact h₁.trans ((StabilizedDiskPresentation.map_killsPi2_iff ..).trans
    (he ▸ collapsedDiskInclusion_killsPi2_iff K C hC hconn hik))

end FiniteChains.ClassicalCW.ChainWords

namespace Whitehead.CWCellEmbedding

open Set Topology
open FiniteChains FiniteChains.ClassicalCW FiniteChains.ClassicalGraphModel
open FiniteChains.ClassicalSkeletonAttachment FiniteChains.RelativeAttachment
variable {K L : TwoComplex} (e : CWCellEmbedding K L)

/-! An embedding preserving characteristic maps identifies the literal
old graph, its intervals, and every original two-cell boundary with the
corresponding subcomplex data. -/

theorem skeleton_image (n : ℕ) :
    e.map '' (CWComplex.skeletonLT (Set.univ : Set K) (n : ℕ∞)) =
      (CWComplex.skeletonLT (e.imageSubcomplex : Set L) (n : ℕ∞)) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at hx ⊢
    obtain ⟨m, hm, j, hj⟩ := by simpa only [Set.mem_iUnion] using hx
    apply Set.mem_iUnion.mpr
    refine ⟨m, Set.mem_iUnion.mpr ⟨hm, Set.mem_iUnion.mpr ⟨e.imageCellEquiv m j, ?_⟩⟩⟩
    erw [← e.openCell_image]
    exact ⟨x, hj, rfl⟩
  · intro hy
    rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at hy
    obtain ⟨m, hm, j, hj⟩ := by simpa only [Set.mem_iUnion] using hy
    obtain ⟨a, ha⟩ := j.property
    change y ∈ CWComplex.openCell m j.val at hj
    rw [← ha, ← e.openCell_image] at hj
    obtain ⟨x, hx, rfl⟩ := hj
    refine ⟨x, ?_, rfl⟩
    rw [← CWComplex.iUnion_openCell_eq_skeletonLT]
    exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hm, Set.mem_iUnion.mpr ⟨a, hx⟩⟩⟩

theorem skeletonMap_mem n (x : SkeletonCarrier Set.univ n) :
    e.map x.val ∈ (CWComplex.skeletonLT (e.imageSubcomplex : Set L) (n : ℕ∞)) :=
  (skeleton_image e n).subset ⟨x.val, x.property, rfl⟩

def skeletonMap n :
    C(SkeletonCarrier (Set.univ : Set K) n, SkeletonCarrier (e.imageSubcomplex : Set L) n) where
  toFun x := ⟨e.map x.val, skeletonMap_mem e n x⟩
  continuous_toFun := (e.map.continuous.comp continuous_subtype_val).subtype_mk _

theorem skeletonMap_isEmbedding n : IsEmbedding (skeletonMap e n) := by
  apply IsEmbedding.subtypeVal.of_comp_iff.mp
  exact e.closedEmbedding.isEmbedding.comp IsEmbedding.subtypeVal

theorem skeletonMap_surjective n : Function.Surjective (skeletonMap e n) := by
  intro y
  have hy : y.val ∈ (CWComplex.skeletonLT (e.imageSubcomplex : Set L) (n : ℕ∞) : Set L) := y.property
  rw [← skeleton_image] at hy
  obtain ⟨x, hx, hxy⟩ := hy
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

def skeletonHomeomorph n :=
  (skeletonMap_isEmbedding e n).toHomeomorphOfSurjective (skeletonMap_surjective e n)

variable (hchart : ∀ n (j : RelCWComplex.cell (Set.univ : Set K) n) (x : Fin n → ℝ),
  RelCWComplex.map (C := (Set.univ : Set L)) n (e.cellIndex n j) x =
    e.map (RelCWComplex.map (C := (Set.univ : Set K)) n j x))

def graphHom : Comb.Hom (originalGraph K) (subcomplexGraph e.imageSubcomplex) where
  onV := skeletonMap e 1
  onE := e.imageCellEquiv 1
  onF := Empty.elim
  src_onE j := Subtype.ext (hchart 1 j _)
  tgt_onE j := Subtype.ext (hchart 1 j _)
  base_onF f := nomatch f
  att_onF f := nomatch f

theorem graphHom_injective_V : Function.Injective (graphHom e hchart).onV :=
  (skeletonMap_isEmbedding e 1).injective

theorem graphHom_injective_E : Function.Injective (graphHom e hchart).onE :=
  (e.imageCellEquiv 1).injective

def graphDiskHomeomorph :=
  ((skeletonAttachmentHomeomorph Set.univ 1).trans (skeletonHomeomorph e 2)).trans
    (skeletonAsDiskAttachment (e.imageSubcomplex : Set L) 1)

theorem graphDiskHomeomorph_skeleton x :
    skeletonAttachmentHomeomorph (e.imageSubcomplex : Set L) 1 (graphDiskHomeomorph e x) =
      skeletonMap e 2 (skeletonAttachmentHomeomorph (Set.univ : Set K) 1 x) :=
  (skeletonAttachmentHomeomorph (e.imageSubcomplex : Set L) 1).apply_symm_apply _

theorem graphDiskHomeomorph_old v :
    graphDiskHomeomorph e (old (originalGraphAttaching K) _ v) =
      old (skeletonAttachingMap (e.imageSubcomplex : Set L) 1) _ ((graphHom e hchart).onV v) := by
  apply (skeletonAttachmentHomeomorph (e.imageSubcomplex : Set L) 1).injective
  rw [graphDiskHomeomorph_skeleton]
  apply Subtype.ext
  rfl

theorem graphDiskHomeomorph_cell j x :
    graphDiskHomeomorph e (cell (originalGraphAttaching K) _ ⟨j, x⟩) =
      cell (skeletonAttachingMap (e.imageSubcomplex : Set L) 1) _ ⟨(graphHom e hchart).onE j, x⟩ := by
  apply (skeletonAttachmentHomeomorph (e.imageSubcomplex : Set L) 1).injective
  rw [graphDiskHomeomorph_skeleton]
  apply Subtype.ext
  change e.map (skeletonAttachmentHomeomorph Set.univ 1 (cell _ _ ⟨j, x⟩)).val =
    (skeletonAttachmentHomeomorph e.imageSubcomplex 1 (cell _ _ ⟨e.imageCellEquiv 1 j, x⟩)).val
  rw [skeletonAttachmentHomeomorph_cell, skeletonAttachmentHomeomorph_cell]
  exact (hchart 1 j x.val).symm

theorem graphDiskHomeomorph_edge j t :
    graphDiskHomeomorph e (graphEdgePath (originalGraphAttaching K) j t) =
      graphEdgePath (skeletonAttachingMap (e.imageSubcomplex : Set L) 1)
        ((graphHom e hchart).onE j) t :=
  graphDiskHomeomorph_cell e hchart j (ClassicalGraphModel.graphDiskHomeomorph t)

end Whitehead.CWCellEmbedding

namespace FiniteChains.ClassicalCW

open Set Topology
open ClassicalGraphModel ClassicalSkeletonAttachment RelativeAttachment

def originalGraphCellBoundary (K : Whitehead.TwoComplex)
    j :=
  (skeletonAsDiskAttachment Set.univ 1).toContinuousMap.comp
    ((skeletonAttachingMap (Set.univ : Set K) 2).comp ⟨fun a => ⟨j, a⟩, by
      exact continuous_sigmaMk (σ := fun _ : RelCWComplex.cell (Set.univ : Set K) 2 => UnitBoundary (Fin 2 → ℝ))⟩)

theorem originalGraphCellBoundary_word_exists K
    j :
    ∃ W : BoundaryWords (originalGraphAttaching K),
      (originalGraphCellBoundary K j).Homotopic W.boundaryMap := by
  letI := zeroSkeleton_discrete (X := K)
  exact boundaryMap_homotopic_boundaryWords (originalGraphAttaching K)
    (originalGraphAttaching K).continuous (originalGraphCellBoundary K j)

def fixedGraphWord K j :=
  Classical.choose (originalGraphCellBoundary_word_exists K j)

theorem fixedGraphWord_spec K
    j :
    (originalGraphCellBoundary K j).Homotopic (fixedGraphWord K j).boundaryMap :=
  Classical.choose_spec (originalGraphCellBoundary_word_exists K j)

end FiniteChains.ClassicalCW

namespace Whitehead.CWCellEmbedding

open Set Topology
open FiniteChains FiniteChains.ClassicalCW FiniteChains.ClassicalGraphModel
open FiniteChains.ClassicalSkeletonAttachment FiniteChains.RelativeAttachment
variable {K L : TwoComplex} (e : CWCellEmbedding K L)
  (hchart : ∀ n (j : RelCWComplex.cell (Set.univ : Set K) n) (x : Fin n → ℝ),
    RelCWComplex.map (C := (Set.univ : Set L)) n (e.cellIndex n j) x =
      e.map (RelCWComplex.map (C := (Set.univ : Set K)) n j x))

include hchart in
theorem originalGraphCellBoundary_natural j :
    (graphDiskHomeomorph e).toContinuousMap.comp (originalGraphCellBoundary K j) =
      subcomplexCellBoundary e.imageSubcomplex (e.imageCellEquiv 2 j) := by
  ext a
  apply (skeletonAttachmentHomeomorph (e.imageSubcomplex : Set L) 1).injective
  change skeletonAttachmentHomeomorph (e.imageSubcomplex : Set L) 1
    (graphDiskHomeomorph e (originalGraphCellBoundary K j a)) = _
  rw [graphDiskHomeomorph_skeleton]
  change skeletonMap e 2
      (skeletonAttachmentHomeomorph (Set.univ : Set K) 1
        ((skeletonAttachmentHomeomorph (Set.univ : Set K) 1).symm _)) =
    skeletonAttachmentHomeomorph (e.imageSubcomplex : Set L) 1
      ((skeletonAttachmentHomeomorph (e.imageSubcomplex : Set L) 1).symm _)
  rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  apply Subtype.ext
  exact (hchart 2 j a.val).symm

theorem fixedGraphWord_transport j :
    (subcomplexCellBoundary e.imageSubcomplex (e.imageCellEquiv 2 j)).Homotopic
      ((fixedGraphWord K j).map (graphHom e hchart)).boundaryMap := by
  letI := zeroSkeleton_discrete (X := K)
  letI := subcomplexZeroSkeleton_discrete e.imageSubcomplex
  have H := (ContinuousMap.Homotopic.refl (graphDiskHomeomorph e).toContinuousMap).comp
    (fixedGraphWord_spec K j)
  rw [originalGraphCellBoundary_natural e hchart] at H
  have he := BoundaryWords.boundaryMap_map (graphHom e hchart)
    (graphDiskHomeomorph e).toContinuousMap (graphDiskHomeomorph_old e hchart)
    (graphDiskHomeomorph_edge e hchart) (fixedGraphWord K j)
  simp_all

end Whitehead.CWCellEmbedding

namespace FiniteChains.ClassicalCW.ChainWords

open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment PresModel
open Set Topology
variable (K : Whitehead.TwoComplex) {n : ℕ}
  (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set K)) (hC : Monotone C)

/-! Prescribed original graph words are retained at stage zero. -/

def seededChoices
    (W : ∀ _j : RelCWComplex.cell (C 0 : Set K) 2,
      BoundaryWords (skeletonAttachingMap (C 0 : Set K) 1))
    (hW : ∀ j, (subcomplexCellBoundary (C 0) j).Homotopic (W j).boundaryMap) : Choices C where
  cellWord i j := if hi : i = 0 then by subst i; exact W j
    else Classical.choose (subcomplexCellBoundary_word_exists (C i) j)
  cellWord_spec i j := by
    split_ifs with hi
    · subst i
      exact hW j
    · exact Classical.choose_spec (subcomplexCellBoundary_word_exists (C i) j)

theorem seededChoices_zero
    W
    hW
    j :
    Choices.cellWord (self := seededChoices K C W hW) 0 j = W j := rfl

theorem word_zero [Choices C] j :
    word C hC 0 j = Choices.cellWord 0 j := by
  have hh a ha hj :
      (Choices.cellWord a ⟨j.val, hj⟩).map (subcomplexGraphInclusion (hC ha)) =
        Choices.cellWord 0 j := by
    have hz := le_antisymm ha (Fin.zero_le _)
    subst a
    have he : subcomplexGraphInclusion (hC ha) = Comb.Hom.id (subcomplexGraph (C 0)) := by
      apply Comb.Hom.ext'
      · rfl
      · rfl
      · funext f
        exact Empty.elim f
    rw [he]
    change (Choices.cellWord 0 j).map (Comb.Hom.id (subcomplexGraph (C 0))) = Choices.cellWord 0 j
    cases Choices.cellWord 0 j
    simp [BoundaryWords.map, Comb.Hom.id, Comb.mapPath]
  exact hh (birth C (topCell C hC 0 j))
    (birth_le C (topCell C hC 0 j) 0 j.property) (birth_mem C (topCell C hC 0 j))

def seededTreeChoice (T : Comb.SpanningTree (subcomplexGraph (C 0))) : TreeChoice K C := ⟨some T⟩

end FiniteChains.ClassicalCW.ChainWords

namespace FiniteChains.ClassicalCW

section

open ClassicalGraphModel Comb Topology
variable (K : Whitehead.TwoComplex) (T : SpanningTree (originalGraph K))

abbrev FixedGen := SpanningTree.NonTree T ⊕ PUnit.{1}

abbrev FixedRel := RelCWComplex.cell (Set.univ : Set K) 2 ⊕ PUnit.{1}

def fixedRelators : FixedRel K → FreeGroup (FixedGen K T)
  | .inl j => FreeGroup.map Sum.inl (SpanningTree.pathWord T (fixedGraphWord K j).loopWord)
  | .inr _ => FreeGroup.of (Sum.inr PUnit.unit)

end

open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment PresModel
open Set Topology
open scoped unitInterval ContinuousMap
variable (K : Whitehead.TwoComplex) (T : Comb.SpanningTree (originalGraph K))

/-! The fixed presentation used for necessity has an actual homotopy
equivalence with the original CW space. -/

def fixedGraphAttaching :=
  (skeletonAsDiskAttachment Set.univ 1).toContinuousMap.comp
    (skeletonAttachingMap (Set.univ : Set K) 2)

def fixedGraphWordAttaching :
    C(BoundaryFamily (RelCWComplex.cell (Set.univ : Set K) 2) (Fin 2 → ℝ),
      DiskAttachment (originalGraphAttaching K)) :=
  ⟨fun a => (fixedGraphWord K a.1).boundaryMap a.2,
    continuous_sigma fun j => (fixedGraphWord K j).boundaryMap.continuous⟩

def fixedGraphAttachingHomotopy : (fixedGraphAttaching K).Homotopy (fixedGraphWordAttaching K) := by
  let H j := Classical.choice (fixedGraphWord_spec K j)
  let F : C(BoundaryFamily (RelCWComplex.cell Set.univ 2) (Fin 2 → ℝ),
      C(I, DiskAttachment (originalGraphAttaching K))) :=
    ⟨fun a => ((H a.1).toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry a.2,
      continuous_sigma fun j =>
        ((H j).toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry.continuous⟩
  exact {
    toContinuousMap := F.uncurry.comp ⟨Prod.swap, continuous_swap⟩
    map_zero_left := fun a => (H a.1).apply_zero a.2
    map_one_left := fun a => (H a.1).apply_one a.2 }

def fixedGraphWordDiskEquiv :=
  ((originalAsDiskAttachment K).toHomotopyEquiv.trans
    (diskAttachmentBaseChangeHomotopyEquiv (skeletonAttachingMap Set.univ 2)
      (skeletonAsDiskAttachment Set.univ 1).toHomotopyEquiv)).trans
        (diskAttachingHomotopyEquiv _ _ (fixedGraphAttachingHomotopy K))

def fixedGraphCollapse : DiskAttachment (originalGraphAttaching K) ≃ₕ
    ClassicalGraphModel.Rose (Comb.SpanningTree.NonTree T) := by
  letI := zeroSkeleton_discrete (X := K)
  exact graphRoseHomotopyEquiv (originalGraphAttaching K) (originalGraphAttaching K).continuous T

def fixedRoseAttaching :=
  (fixedGraphCollapse K T).toFun.comp (fixedGraphWordAttaching K)

def fixedRoseDiskEquiv :=
  (fixedGraphWordDiskEquiv K).trans
    (diskAttachmentBaseChangeHomotopyEquiv (fixedGraphWordAttaching K) (fixedGraphCollapse K T))

def fixedCanonicalWords :=
  presCanonicalWords (fixedRelators K T) (Sum.inr PUnit.unit)

theorem fixedCanonicalWords_ne_nil j : fixedCanonicalWords K T j ≠ [] :=
  presCanonicalWords_ne_nil _ _ _

theorem fixedCanonicalWords_mk j :
    FreeGroup.mk (fixedCanonicalWords K T j) = fixedRelators K T j := mk_presCanonicalWords ..

def fixedStabilizedBoundary j :=
  (StabilizedDiskPresentation.attaching (fixedRoseAttaching K T)).comp
    ⟨fun a => ⟨j, a⟩, by
      exact continuous_sigmaMk («σ» := fun _ : FixedRel K => UnitBoundary (Fin 2 → ℝ)) (i := j)⟩

theorem fixedStabilizedBoundary_homotopic j :
    (fixedStabilizedBoundary K T j).Homotopic
      (classicalPresCellBoundary (fixedCanonicalWords K T) j (fixedCanonicalWords_ne_nil K T)) := by
  cases j with
  | inl j =>
      letI := zeroSkeleton_discrete (X := K)
      let W := (fixedGraphWord K j).eraseTree (originalGraphAttaching K) T
      have H₀ := (fixedGraphWord K j).collapse_homotopic_eraseTree
        (originalGraphAttaching K) (originalGraphAttaching K).continuous T
      have H₁ := H₀.trans (boundaryWords_homotopic_classicalWord W)
      have H := (ContinuousMap.Homotopic.refl (diskRoseMap
        (Sum.inl : Comb.SpanningTree.NonTree T → FixedGen K T))).comp H₁
      erw [classicalRoseWordBoundary_map] at H
      have he : FreeGroup.mk (W.loopWord.map fun p => ((Sum.inl p.1), p.2)) =
          FreeGroup.mk (fixedCanonicalWords K T (Sum.inl j)) := by
        erw [fixedCanonicalWords_mk]
        change FreeGroup.map Sum.inl (FreeGroup.mk W.loopWord) = _
        erw [BoundaryWords.eraseTree_mk]
        rfl
      exact H.trans ((classicalRoseWordBoundary_homotopic_of_mk_eq he).trans
        (classicalPresWordAttaching_homotopic_read (fixedCanonicalWords K T) (Sum.inl j)
          (fixedCanonicalWords_ne_nil K T)).symm)
  | inr u =>
      cases u
      have H := (ContinuousMap.Homotopic.refl (diskRoseMap
        (Sum.inr : PUnit → FixedGen K T))).comp dummyCircleBoundaryHomeomorph_homotopic_word
      erw [classicalRoseWordBoundary_map] at H
      have he :=
        (fixedCanonicalWords_mk K T (Sum.inr PUnit.unit)).symm
      exact H.trans ((classicalRoseWordBoundary_homotopic_of_mk_eq he).trans
        (classicalPresWordAttaching_homotopic_read (fixedCanonicalWords K T) (Sum.inr PUnit.unit)
          (fixedCanonicalWords_ne_nil K T)).symm)

def fixedCanonicalAttachingHomotopy :
    (StabilizedDiskPresentation.attaching (fixedRoseAttaching K T)).Homotopy
      (classicalPresWordAttaching (fixedCanonicalWords K T) (fixedCanonicalWords_ne_nil K T)) := by
  let H j := Classical.choice (fixedStabilizedBoundary_homotopic K T j)
  let F : C(BoundaryFamily (FixedRel K) (Fin 2 → ℝ), C(I, ClassicalGraphModel.Rose (FixedGen K T))) :=
    ⟨fun a => ((H a.1).toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry a.2,
      continuous_sigma fun j =>
        ((H j).toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry.continuous⟩
  exact {
    toContinuousMap := F.uncurry.comp ⟨Prod.swap, continuous_swap⟩
    map_zero_left := fun a => (H a.1).apply_zero a.2
    map_one_left := fun a => (H a.1).apply_one a.2 }

def fixedClassicalPresWordDiskEquiv :=
  ((fixedRoseDiskEquiv K T).trans (StabilizedDiskPresentation.homotopyEquiv (fixedRoseAttaching K T))).trans
    (diskAttachingHomotopyEquiv _ _ (fixedCanonicalAttachingHomotopy K T))

def fixedCanonicalRealizationEquiv :=
  (fixedClassicalPresWordDiskEquiv K T).trans
    (presClassicalDiskComparison (fixedCanonicalWords K T) (fixedCanonicalWords_ne_nil K T)).symm

end FiniteChains.ClassicalCW
