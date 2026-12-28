module

public import RequestProject.GenusQuotientAttachingFilling
public import RequestProject.ClassicalCWWordDiskModel
public import RequestProject.FinitePosetCycleNaturality
public import RequestProject.TopologicalOrderCoverStarLift

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
namespace FiniteChains.ClassicalCW.ChainWords
open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment Set Topology
open scoped Classical
section
/-! Connectedness and compatible spanning trees for the simultaneous
original-cell models. The input is exactly connectedness of the given
CW subcomplexes. Unverified source. -/

variable (K : Whitehead.TwoComplex) {n : ℕ}
  (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set K))
  (hC : Monotone C) (hconn : ∀ i, ConnectedSpace (C i : Set K))
  [Choices C]

/-- A relative construction can fix the tree on its original graph.
The unseeded construction obtains one from connectedness. -/
class TreeChoice where
  initial : Option (Comb.SpanningTree (subcomplexGraph (C 0)))

instance (priority := low) defaultTreeChoice : TreeChoice K C := ⟨none⟩

variable [TreeChoice K C]

omit [TreeChoice K C] in
include hconn in
theorem wordDisk_connected (i : Fin (n + 1)) :
    ConnectedSpace (DiskAttachment (wordAttaching C hC i)) := Whitehead.connectedSpace_of_homotopyEquiv (wordDiskEquiv K C hC i).symm

omit [TreeChoice K C] in
include hC hconn in
theorem graph_connected (i : Fin (n + 1)) : Comb.IsConnected (subcomplexGraph (C i)) := by
  letI := subcomplexZeroSkeleton_discrete (C i)
  letI : ConnectedSpace (DiskAttachment
      (boundaryWordsAttaching _ _)) :=
    wordDisk_connected K C hC hconn i
  exact graphCx_isConnected_of_wordDisks _ (word C hC i)

def boundedStage (n r : ℕ) : Fin (n + 1) :=
  ⟨min r n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

theorem boundedStage_monotone (n : ℕ) : Monotone (boundedStage n) :=
  fun _ _ h => min_le_min h le_rfl

def boundedGraph (r : ℕ) := subcomplexGraph (C (boundedStage n r))

def boundedGraphInclusion (r : ℕ) :
    Comb.Hom (boundedGraph K C r) (boundedGraph K C (r + 1)) :=
  subcomplexGraphInclusion (hC (boundedStage_monotone n (Nat.le_succ r)))

end
end FiniteChains.ClassicalCW.ChainWords
namespace FiniteChains.PresModel
open Comb RelativeAttachment ClassicalGraphModel
open scoped Classical unitInterval
/-! The actual arbitrary order rose is homeomorphic to the actual bouquet
of one-dimensional disks. The four-edge generator orientation is retained. -/

def roseRank : Rose PUnit → ℕ
  | .base => 0
  | .mid _ => 0
  | .edg _ _ => 1

def roseFourCycle : FinitePosetCycle (Rose PUnit) 2 where
  positive := by decide
  vertex := roseFourVertexEquiv
  consecutive i := by
    change Rose.le (roseFourVertex i.castSucc) (roseFourVertex i.succ) ∨
      Rose.le (roseFourVertex i.succ) (roseFourVertex i.castSucc)
    fin_cases i <;> simp [roseFourVertex, Rose.le]
  closing := by
    simp [roseFourVertex, roseFourVertexEquiv]
  edges a b hne hab := by
    obtain ⟨i, rfl⟩ := roseFourVertex_surjective a
    obtain ⟨j, rfl⟩ := roseFourVertex_surjective b
    change Rose.le _ _ ∨
      Rose.le _ _ at hab
    fin_cases i <;> fin_cases j <;>
      simp_all [roseFourVertexEquiv, roseFourVertex, Rose.le, Fin.exists_fin_succ]
  height := roseRank
  height_strict := by
    intro p q hpq
    have hl := hpq.le
    change Rose.le p q at hl
    cases p <;> cases q <;> simp_all [Rose.le, roseRank]
  height_le p := by cases p <;> simp [roseRank]

def orderRoseTraversal : Path (orderRoseBase PUnit) (orderRoseBase PUnit) :=
  roseFourCycle.traversal

theorem orderRoseTraversal_surjective : Function.Surjective orderRoseTraversal :=
  roseFourCycle.traversal_surjective

theorem orderRoseTraversal_fiber (s t : I) (h : orderRoseTraversal s = orderRoseTraversal t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) :=
  roseFourCycle.traversal_fiber s t h

/-- No extra traversal, injectivity, or topology premise remains in this map. -/
def orderRoseRealizationHomeomorph (α : Type) :
    orderNerveRealization (Rose α) ≃ₜ ClassicalGraphModel.Rose α :=
  (diskRoseOrderHomeomorphOfTraversal α orderRoseTraversal
    orderRoseTraversal_surjective orderRoseTraversal_fiber).symm

@[simp] theorem orderRoseRealizationHomeomorph_base (α : Type) :
    orderRoseRealizationHomeomorph α (orderRoseBase α) = roseVertex α := by
  apply (orderRoseRealizationHomeomorph α).symm.injective
  aesop

theorem orderRoseRealizationHomeomorph_interval {α : Type} (a : α) (t : I) :
    orderRoseRealizationHomeomorph α (roseCopyRealization a (orderRoseTraversal t)) =
      cell (roseAttaching α) (boundaryFamilyInclusion α _) ⟨a, graphDiskHomeomorph t⟩ := by
  apply (orderRoseRealizationHomeomorph α).symm.injective
  rw [Homeomorph.symm_apply_apply]
  exact (diskRoseOrderHomeomorphOfTraversal_interval α orderRoseTraversal
    orderRoseTraversal_surjective orderRoseTraversal_fiber a t).symm

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb
open scoped Classical
/-! Exact enumeration of the actual circle edges as the four edges of each
successive letter. This is a list identity, including the final closing
edge, not merely an equality of free-group elements. Pending verification. -/

variable {A J : Type} (w : J → List (A × Bool)) (j : J)

def circleSegmentGerm (k : Fin (w j).length) (t : Fin 4) :
    (orderCx (TCirc w)).E × Bool :=
  ![ordPos (TCirc.cor_le_cedgL w k.isLt),
    ordNeg (TCirc.cmid_le_cedgL w k.isLt),
    ordPos (TCirc.cmid_le_cedgR w k.isLt),
    ordNeg (TCirc.cor_csucc_le_cedgR w k.isLt)] t

def circleIndexedGerm (i : Fin ((w j).length * 4)) : (orderCx (TCirc w)).E × Bool :=
  circleSegmentGerm w j (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

@[simp] theorem circleIndexedGerm_pair (k : Fin (w j).length) (t : Fin 4) :
    circleIndexedGerm w j (finProdFinEquiv (k, t)) = circleSegmentGerm w j k t := by
  simp [circleIndexedGerm]

theorem circleIndexedGerm_src (i : Fin ((w j).length * 4)) :
    germSrc (orderCx (TCirc w)).src (orderCx (TCirc w)).tgt (circleIndexedGerm w j i) =
      ((relatorCircleIndexEquiv w j).symm i).val := by
  obtain ⟨⟨k, t⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [circleIndexedGerm_pair, relatorCircleIndex_symm_pair]
  fin_cases t <;> rfl

theorem circleIndexedGerm_tgt (hn : 0 < (w j).length) (i : Fin ((w j).length * 4)) :
    germTgt (orderCx (TCirc w)).src (orderCx (TCirc w)).tgt (circleIndexedGerm w j i) =
      (relatorCircleSuccessor w j hn ((relatorCircleIndexEquiv w j).symm i)).val := by
  obtain ⟨⟨k, t⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [circleIndexedGerm_pair, relatorCircleIndex_symm_pair]
  fin_cases t <;> rfl

theorem circleSegments_flatten (m : ℕ) :
    (List.ofFn (fun k : Fin m => segAt w j k.val)).flatten = circPath w j m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append]
    simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, circPath, Fin.val_castSucc, Fin.val_last] using
      congrArg (fun l => l ++ segAt w j m) ih

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb RelativeAttachment
open scoped Classical
/-! The actual closed lower ideal of a nonempty relator apex is a genuine
two-dimensional disk. Its strict lower interval is precisely the norm-one
boundary, with the fixed relator-circle parametrization. -/

variable {α J : Type} (w : J → List (α × Bool)) (j : J)
    (hn : 0 < (w j).length)

instance relatorCircle_fintype : Fintype (RelatorCircle w j) :=
  Fintype.ofFinite _

def presConeBallHomeomorph :
    orderNerveRealization (Set.Iic (apexOf w j)) ≃ₜ ClosedUnitBall (Fin 2 → ℝ) := by
  letI : Nonempty (RelatorCircle w j) := relatorCircle_nonempty w j (List.ne_nil_of_length_pos hn)
  exact lowerConeBallHomeomorph (apexOf w j) (relatorCircleOrderIso w j)
    (relatorCircleBoundaryHomeomorph w j hn)

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb RelativeAttachment
open scoped Topology
/-! A presentation realization and a literal bouquet of interval circles
with genuine two-disks have a constructed homotopy equivalence. All cone,
circle and bouquet identifications are instantiated by explicit maps. -/

variable {A J : Type} (w : J → List (A × Bool)) (hw : ∀ j, w j ≠ [])

def classicalPresWordAttaching :
    C(BoundaryFamily J (Fin 2 → ℝ), ClassicalGraphModel.Rose A) :=
  (orderRoseRealizationHomeomorph A).toContinuousMap.comp (actualPresWordAttaching w hw)

abbrev ClassicalPresWordDisks := DiskAttachment (classicalPresWordAttaching w hw)

def presClassicalDiskComparison :
    ContinuousMap.HomotopyEquiv (orderNerveRealization (PresPos w)) (ClassicalPresWordDisks w hw) :=
  (actualPresWordDiskComparison w hw).trans
    (diskAttachmentBaseChangeHomotopyEquiv (actualPresWordAttaching w hw)
      (orderRoseRealizationHomeomorph A).toHomotopyEquiv)

theorem classicalPresWordAttaching_link (j : J) (x : orderNerveRealization (RelatorCircle w j)) :
    classicalPresWordAttaching w hw ⟨j, presCircleBoundaryHomeomorph w hw j x⟩ =
      orderRoseRealizationHomeomorph A (presCircleWordMap w j x) := by
  change orderRoseRealizationHomeomorph A
    _ = _
  rw [actualPresWordAttaching_link]

@[simp] theorem presClassicalDiskComparison_old
    (x : orderNerveRealization (ConeAdjBase (circSet w))) :
    presClassicalDiskComparison w hw (coneAdjRealizationOld (circSet w) x) =
      old (classicalPresWordAttaching w hw) (boundaryFamilyInclusion J (Fin 2 → ℝ))
        (orderRoseRealizationHomeomorph A (presOldRoseHomotopyEquiv w x)) := by
  change diskAttachmentBaseChangeHomotopyEquiv _ _
    _ = _
  aesop

end FiniteChains.PresModel
section
/-! Literal generator maps of disk roses, and exact naturality of the
order-rose homeomorphism for generator embeddings. -/

noncomputable section
namespace FiniteChains.ClassicalGraphModel
open RelativeAttachment
open scoped Classical unitInterval

variable {A B : Type} (f : A → B)

def diskRoseMap : C(Rose A, Rose B) :=
  desc (roseAttaching A) (boundaryFamilyInclusion A (Fin 1 → ℝ))
    (ContinuousMap.const _ (roseVertex B))
    ⟨fun d => cell (roseAttaching B) (boundaryFamilyInclusion B _) ⟨f d.1, d.2⟩,
      continuous_sigma (fun a => (cell_continuous _ _).comp
        (continuous_sigmaMk («σ» := fun _ : B => ClosedUnitBall (Fin 1 → ℝ)) (i := f a)))⟩
    (fun a => (cell_boundary (roseAttaching B) _
      (boundaryFamilyInclusion_isClosedEmbedding B _).injective ⟨f a.1, a.2⟩).symm)

@[simp] theorem diskRoseMap_vertex : diskRoseMap f (roseVertex A) = roseVertex B := rfl

@[simp] theorem diskRoseMap_cell (d : DiskFamily A (Fin 1 → ℝ)) :
    diskRoseMap f (cell (roseAttaching A) (boundaryFamilyInclusion A _) d) =
      cell (roseAttaching B) (boundaryFamilyInclusion B _) ⟨f d.1, d.2⟩ := desc_cell ..

end FiniteChains.ClassicalGraphModel

namespace FiniteChains.PresModel
open Comb ClassicalGraphModel RelativeAttachment
open scoped Classical unitInterval

variable {A B J K : Type} {w : J → List (A × Bool)} {v : K → List (B × Bool)}
    (h : PresWordEmbedding w v)

theorem roseMapRealization_copy (a : A) (x : orderNerveRealization (Rose PUnit)) :
    orderNerveRealizationMap h.roseMap h.roseMap.monotone (roseCopyRealization a x) =
      roseCopyRealization (h.gen a) x := by
  change orderNerveRealizationMap h.roseMap h.roseMap.monotone
    (orderNerveRealizationMap _ (roseCopy a).monotone x) = _
  rw [orderNerveRealizationMap_comp]
  have he : h.roseMap ∘ roseCopy a = roseCopy (h.gen a) := by
    funext p
    cases p <;> rfl
  aesop

theorem orderRoseRealizationHomeomorph_natural (x : orderNerveRealization (Rose A)) :
    orderRoseRealizationHomeomorph B (orderNerveRealizationMap h.roseMap h.roseMap.monotone x) =
      diskRoseMap h.gen (orderRoseRealizationHomeomorph A x) := by
  rcases orderRoseRealization_cases x with rfl | ⟨a, u, rfl⟩
  · change orderRoseRealizationHomeomorph B
        (orderNerveRealizationMap h.roseMap h.roseMap.monotone
          (orderNerveRealizationVertex Rose.base)) = _
    rw [Comb.orderNerveRealizationMap_vertex]
    change orderRoseRealizationHomeomorph B (orderRoseBase B) = _
    simp
  · obtain ⟨t, rfl⟩ := orderRoseTraversal_surjective u
    rw [roseMapRealization_copy, orderRoseRealizationHomeomorph_interval,
      orderRoseRealizationHomeomorph_interval, diskRoseMap_cell]

end FiniteChains.PresModel

end
end
namespace FiniteChains.ClassicalCW.ChainWords
open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment Set Topology
open scoped Classical ContinuousMap
section
/-! A simultaneous tree collapse of the actual graph-and-disk models.
The original two-cell labels and disk parameters are retained. Compatible
trees are constructed from connectedness, not supplied as a new input.
Unverified source. -/

variable (K : Whitehead.TwoComplex) {n : ℕ}
  (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set K))
  (hC : Monotone C) (hconn : ∀ i, ConnectedSpace (C i : Set K))
  [Choices C]
  [TreeChoice K C]

omit [Choices C] [TreeChoice K C] in
theorem boundedTrees_compatible
    (T : ∀ r, Comb.SpanningTree (boundedGraph K C r))
    (hT : ∀ r e, (T (r + 1)).isTree ((boundedGraphInclusion K C hC r).onE e) ↔
      (T r).isTree e) {r s : ℕ} (hrs : r ≤ s)
    (e : (boundedGraph K C r).E) :
    (T s).isTree ((subcomplexGraphInclusion (hC (boundedStage_monotone n hrs))).onE e) ↔
      (T r).isTree e := by
  induction s, hrs using Nat.le_induction with
  | base => rfl
  | succ s hrs ih =>
      exact (hT s _).trans ih

include hconn in
theorem finiteGraphs_have_compatible_trees :
    ∃ T : ∀ i, Comb.SpanningTree (subcomplexGraph (C i)),
      (∀ S, TreeChoice.initial (K := K) (C := C) = some S → T 0 = S) ∧
      ∀ {i k : Fin (n + 1)} (hik : i ≤ k) e,
        (T k).isTree ((subcomplexGraphInclusion (hC hik)).onE e) ↔ (T i).isTree e := by
  obtain ⟨T, hT₀, hT⟩ := (by
    letI : Nonempty (boundedGraph K C 0).V := by
      letI : ConnectedSpace (DiskAttachment
          (boundaryWordsAttaching _ _)) :=
        wordDisk_connected K C hC hconn (boundedStage n 0)
      exact graph_vertices_nonempty_of_wordDisks (V := SkeletonCarrier _ 1)
        _ (word C hC (boundedStage n 0))
    let v : (boundedGraph K C 0).V := Classical.choice inferInstance
    obtain ⟨R₀, hroot⟩ := Comb.SpanningTree.exists_of_isConnected
      (graph_connected K C hC hconn (boundedStage n 0)) v
    let T₀ : Comb.SpanningTree (boundedGraph K C 0) :=
      (TreeChoice.initial (K := K) (C := C)).getD R₀
    have hseed : ∀ S, TreeChoice.initial (K := K) (C := C) = some S → T₀ = S := by
      intro S hS
      dsimp only [T₀]
      rw [hS]
      rfl
    obtain ⟨T, hT₀, hT⟩ := Comb.SpanningTree.exists_compatible_trees
      (boundedGraph K C) (boundedGraphInclusion K C hC)
      (fun r => graph_connected K C hC hconn (boundedStage n r))
      (fun r => subcomplexGraphInclusion_injective_V _)
      (fun r => subcomplexGraphInclusion_injective_E _) T₀
    exact ⟨T, fun S hS => hT₀.trans (hseed S hS), hT⟩ : ∃ T : ∀ r, Comb.SpanningTree (boundedGraph K C r),
      (∀ S, TreeChoice.initial (K := K) (C := C) = some S → T 0 = S) ∧
      ∀ r e, (T (r + 1)).isTree ((boundedGraphInclusion K C hC r).onE e) ↔ (T r).isTree e)
  have hs i : boundedStage n i.val = i := by
    grind [boundedStage]
  let U i : Comb.SpanningTree (subcomplexGraph (C i)) := (hs i) ▸ T i.val
  have transport a b (hab : a ≤ b) i k
      (ha : boundedStage n a = i) (hb : boundedStage n b = k) (hik : i ≤ k) :
      ∀ e ,
        (show Comb.SpanningTree _ from hb ▸ T b).isTree
            ((subcomplexGraphInclusion (hC hik)).onE e) ↔
          (show Comb.SpanningTree (subcomplexGraph (C i)) from ha ▸ T a).isTree e := by
    subst i
    subst k
    simp_all [boundedTrees_compatible]
  refine ⟨U, ?_, ?_⟩
  · grind
  grind

def chainTree (i : Fin (n + 1)) : Comb.SpanningTree (subcomplexGraph (C i)) :=
  Classical.choose (finiteGraphs_have_compatible_trees K C hC hconn) i

theorem chainTree_zero (S : Comb.SpanningTree (subcomplexGraph (C 0)))
    (hS : TreeChoice.initial (K := K) (C := C) = some S) :
    chainTree K C hC hconn 0 = S :=
  (Classical.choose_spec (finiteGraphs_have_compatible_trees K C hC hconn)).1 S hS

theorem chainTree_compatible {i k : Fin (n + 1)} (hik : i ≤ k)
    (e : (subcomplexGraph (C i)).E) :
    (chainTree K C hC hconn k).isTree ((subcomplexGraphInclusion (hC hik)).onE e) ↔
      (chainTree K C hC hconn i).isTree e :=
  (Classical.choose_spec (finiteGraphs_have_compatible_trees K C hC hconn)).2 hik e

abbrev RoseGen (i : Fin (n + 1)) :=
  {e : (subcomplexGraph (C i)).E // ¬(chainTree K C hC hconn i).isTree e}

def roseGenInclusion {i k : Fin (n + 1)} (hik : i ≤ k) :
    RoseGen K C hC hconn i ↪ RoseGen K C hC hconn k where
  toFun e := ⟨(subcomplexGraphInclusion (hC hik)).onE e.val,
    fun ht => e.property ((chainTree_compatible K C hC hconn hik e.val).mp ht)⟩
  inj' := by
    intro e f hef
    apply Subtype.ext
    exact subcomplexGraphInclusion_injective_E (hC hik) (congrArg Subtype.val hef)

def graphCollapse (i : Fin (n + 1)) :
    DiskAttachment (skeletonAttachingMap (C i : Set K) 1) ≃ₕ
      ClassicalGraphModel.Rose (RoseGen K C hC hconn i) := by
  letI := subcomplexZeroSkeleton_discrete (C i)
  exact graphRoseHomotopyEquiv (skeletonAttachingMap (C i : Set K) 1)
    (skeletonAttachingMap (C i : Set K) 1).continuous (chainTree K C hC hconn i)

theorem graphCollapse_natural {i k : Fin (n + 1)} (hik : i ≤ k) :
    (diskRoseMap (roseGenInclusion K C hC hconn hik)).comp
        (graphCollapse K C hC hconn i).toFun =
      (graphCollapse K C hC hconn k).toFun.comp (subcomplexGraphDiskMap (hC hik)) := by
  letI := subcomplexZeroSkeleton_discrete (C i)
  letI := subcomplexZeroSkeleton_discrete (C k)
  have H := graphRoseHomotopyEquiv_natural
    _ (skeletonAttachingMap _ 1).continuous
    _ (skeletonAttachingMap _ 1).continuous
    _ _
    _ (chainTree_compatible K C hC hconn hik)
    _ (subcomplexGraphDiskMap_old _)
    (fun j x => subcomplexDiskMap_cell _ 1 j x)
  aesop

def collapsedAttaching (i : Fin (n + 1)) :
    C(BoundaryFamily (RelCWComplex.cell (C i : Set K) 2) (Fin 2 → ℝ),
      ClassicalGraphModel.Rose (RoseGen K C hC hconn i)) :=
  (graphCollapse K C hC hconn i).toFun.comp (wordAttaching C hC i)

theorem collapsedAttaching_natural {i k : Fin (n + 1)} (hik : i ≤ k)
    (j : RelCWComplex.cell (C i : Set K) 2) (a : UnitBoundary (Fin 2 → ℝ)) :
    diskRoseMap (roseGenInclusion K C hC hconn hik) (collapsedAttaching K C hC hconn i ⟨j, a⟩) =
      collapsedAttaching K C hC hconn k ⟨subcomplexCellInclusion (hC hik) 2 j, a⟩ := by
  have H := congrArg (fun f => f (wordAttaching C hC i ⟨j, a⟩))
    (graphCollapse_natural K C hC hconn hik)
  change _ = graphCollapse K C hC hconn k
    _ at H
  erw [wordAttaching_natural] at H
  exact H

def collapsedDiskInclusion {i k : Fin (n + 1)} (hik : i ≤ k) :=
  diskFamilyMap (collapsedAttaching K C hC hconn i) (collapsedAttaching K C hC hconn k)
    (diskRoseMap (roseGenInclusion K C hC hconn hik))
    (subcomplexCellInclusion (hC hik) 2) (collapsedAttaching_natural K C hC hconn hik)

def collapsedDiskChange (i : Fin (n + 1)) :=
  diskAttachmentBaseChangeHomotopyEquiv (wordAttaching C hC i) (graphCollapse K C hC hconn i)

theorem collapsedDiskChange_natural {i k : Fin (n + 1)} (hik : i ≤ k) :
    (collapsedDiskInclusion K C hC hconn hik).comp (collapsedDiskChange K C hC hconn i).toFun =
      (collapsedDiskChange K C hC hconn k).toFun.comp (wordDiskInclusion K C hC hik) := by
  apply hom_ext _
    _
  · intro x
    have hmid := congrArg (old (collapsedAttaching K C hC hconn k)
      (boundaryFamilyInclusion _ _))
      (congrArg (fun f => f x) (graphCollapse_natural K C hC hconn hik))
    exact ((congrArg _
      (diskAttachmentBaseChangeHomotopyEquiv_old _
        _ x)).trans
      (diskFamilyMap_old _ _
        _ _
        (collapsedAttaching_natural K C hC hconn hik) (graphCollapse K C hC hconn i x))).trans (hmid.trans ((congrArg _
      (diskFamilyMap_old _ _
        _ _
        _ x)).trans
      (diskAttachmentBaseChangeHomotopyEquiv_old _
        (graphCollapse K C hC hconn k) _)).symm)
  · rintro ⟨j, x⟩
    exact ((congrArg _
      (diskAttachmentBaseChangeHomotopyEquiv_cell _
        _ ⟨j, x⟩)).trans
      (diskFamilyMap_cell _ _
        _ _
        (collapsedAttaching_natural K C hC hconn hik) j x)).trans ((congrArg _
      (diskFamilyMap_cell _ _
        _ _
        _ j x)).trans
      (diskAttachmentBaseChangeHomotopyEquiv_cell _
        _ ⟨_, x⟩)).symm

theorem collapsedDiskInclusion_killsPi2_iff {i k : Fin (n + 1)} (hik : i ≤ k) :
    Whitehead.KillsPi2 (collapsedDiskInclusion K C hC hconn hik) ↔
      Whitehead.KillsPi2 (⟨Set.inclusion (hC hik), continuous_inclusion (hC hik)⟩ :
        C((C i : Set K), (C k : Set K))) := by
  erw [← wordDiskInclusion_killsPi2_iff K C hC hik]
  apply Whitehead.killsPi2_homotopyEquiv_square_iff
    _ _
  erw [collapsedDiskChange_natural]

end
end FiniteChains.ClassicalCW.ChainWords
namespace FiniteChains.ClassicalGraphModel
open RelativeAttachment
open scoped Topology
/-! Adding one dummy loop and its filling disk is a genuine homotopy
equivalence on an arbitrary old space. The equivalence's forward map is
exactly the composite of the two old-space inclusions. -/

/-- An actual parametrized circle, including the direction of its
once-around traversal. It is not a chosen homotopy-type comparison. -/
def dummyCircleBoundaryHomeomorph : UnitBoundary (Fin 2 → ℝ) ≃ₜ Rose PUnit :=
  PresModel.roseFourCycle.boundaryHomeomorph.symm.trans
    (PresModel.orderRoseRealizationHomeomorph PUnit)

variable {X : Type} [TopologicalSpace X] (x : X)

def dummyOneAttaching : C(BoundaryFamily PUnit (Fin 1 → ℝ), X) :=
  ContinuousMap.const _ x

def dummyLoopMap : C(Rose PUnit, DiskAttachment (dummyOneAttaching x)) :=
  singletonAttachmentInto x (boundaryFamilyInclusion PUnit (Fin 1 → ℝ))
    (boundaryFamilyInclusion_isClosedEmbedding PUnit (Fin 1 → ℝ)).injective

def dummyFillingBoundary : C(UnitBoundary (Fin 2 → ℝ), DiskAttachment (dummyOneAttaching x)) :=
  (dummyLoopMap x).comp dummyCircleBoundaryHomeomorph.toContinuousMap

def dummyTwoAttaching :
    C(BoundaryFamily PUnit (Fin 2 → ℝ), DiskAttachment (dummyOneAttaching x)) :=
  singletonDiskAttaching (dummyFillingBoundary x)

abbrev DummyLoopFilled := DiskAttachment (dummyTwoAttaching x)

def dummyLoopPointHomeomorph :
    PointAttachment x (roseVertex PUnit) ≃ₜ DiskAttachment (dummyOneAttaching x) :=
  pointAttachmentBaseChangeHomeomorph x (boundaryFamilyInclusion PUnit (Fin 1 → ℝ))
    (boundaryFamilyInclusion_isClosedEmbedding PUnit (Fin 1 → ℝ)).injective

@[simp] theorem dummyLoopPointHomeomorph_old (y : X) :
    dummyLoopPointHomeomorph x (pointOld x (roseVertex PUnit) y) =
      old (dummyOneAttaching x) (boundaryFamilyInclusion PUnit (Fin 1 → ℝ)) y :=
  pointAttachmentBaseChangeHomeomorph_old ..

@[simp] theorem dummyLoopPointHomeomorph_cell (y : Rose PUnit) :
    dummyLoopPointHomeomorph x (pointCell x (roseVertex PUnit) y) = dummyLoopMap x y :=
  pointAttachmentBaseChangeHomeomorph_cell ..

def dummyPointFillingHomeomorph :
    FilledPointAttachment x (roseVertex PUnit) dummyCircleBoundaryHomeomorph
        (unitBoundaryInclusion (Fin 2 → ℝ)) ≃ₜ
      Space (dummyFillingBoundary x) (unitBoundaryInclusion (Fin 2 → ℝ)) :=
  attachmentDiagramHomeomorph
    (pointFillAttaching x (roseVertex PUnit) dummyCircleBoundaryHomeomorph)
    (unitBoundaryInclusion (Fin 2 → ℝ))
    (dummyFillingBoundary x) (unitBoundaryInclusion (Fin 2 → ℝ))
    (Equiv.refl _) (dummyLoopPointHomeomorph x) (Homeomorph.refl _)
    (fun a => dummyLoopPointHomeomorph_cell x (dummyCircleBoundaryHomeomorph a))
    (fun _ => rfl)
    (fun _ _ h => Subtype.ext (congrArg (fun z : ClosedUnitBall (Fin 2 → ℝ) => z.val) h))
    (fun _ _ h => Subtype.ext (congrArg (fun z : ClosedUnitBall (Fin 2 → ℝ) => z.val) h))

def dummyLoopFillingHomotopyEquiv : ContinuousMap.HomotopyEquiv X (DummyLoopFilled x) :=
  ((pointBoundaryFillingHomotopyEquiv x (roseVertex PUnit) dummyCircleBoundaryHomeomorph).trans
    (dummyPointFillingHomeomorph x).toHomotopyEquiv).trans
      (singletonDiskAttachmentHomeomorph (dummyFillingBoundary x)).symm.toHomotopyEquiv

end FiniteChains.ClassicalGraphModel
namespace FiniteChains.Comb
open ContinuousEdgeWords CategoryTheory Simplicial
open scoped Classical unitInterval Topology
/-! Actual affine realization of composable order-edge words, with exact
monotone-map naturality. Pending Lean verification. -/

variable {P : Type} [PartialOrder P]

def affineOrderWordPath (l : List ((orderCx P).E × Bool)) {a b : P}
    (hl : IsPath (orderCx P).src (orderCx P).tgt l a b) :
    Path (orderNerveRealizationVertex a) (orderNerveRealizationVertex b) :=
  realize (orderCx P).src (orderCx P).tgt (orderNerveRealizationVertex (P := P))
    (fun e => orderNerveAffineEdgePath (P := P) e.property) l hl

theorem affineGermPath_coordinates (g : (orderCx P).E × Bool) (t : I) (p : P) :
    orderNerveRealizationCoordinates P
      (germPath (orderCx P).src (orderCx P).tgt (orderNerveRealizationVertex (P := P))
        (fun e => orderNerveAffineEdgePath (P := P) e.property) g t) p =
      (1 - (t : ℝ)) * (if germSrc (orderCx P).src (orderCx P).tgt g = p then 1 else 0) +
        (t : ℝ) * (if germTgt (orderCx P).src (orderCx P).tgt g = p then 1 else 0) := by
  rcases g with ⟨e, b⟩
  cases b
  · simp  [germPath, orderNerveAffineEdgePath_coordinates]
    ring
  · exact orderNerveAffineEdgePath_coordinates e.property t p

theorem comparablePath_homotopic_single {a b : P} (h : a ≤ b ∨ b ≤ a)
    (g : (orderCx P).E × Bool)
    (hs : a = germSrc (orderCx P).src (orderCx P).tgt g)
    (ht : germTgt (orderCx P).src (orderCx P).tgt g = b) :
    (orderNerveComparablePath h).Homotopic (affineOrderWordPath [g] ⟨hs, ht⟩) := by
  subst a
  subst b
  erw [(by
    apply Path.ext
    funext t
    apply orderNerveRealizationCoordinates_injective P
    funext p
    erw [orderNerveComparablePath_coordinates, affineGermPath_coordinates] : orderNerveComparablePath h =
      germPath _ _ _
        (fun e => orderNerveAffineEdgePath  e.property) g)]
  exact (Path.Homotopic.trans_refl _).symm

theorem affineGermPath_map {Q : Type} [PartialOrder Q]
    (f : P → Q) (hf : Monotone f) (g : (orderCx P).E × Bool) (t : I) :
    orderNerveRealizationMap f hf
      (germPath (orderCx P).src (orderCx P).tgt (orderNerveRealizationVertex (P := P))
        (fun e => orderNerveAffineEdgePath (P := P) e.property) g t) =
      germPath (orderCx Q).src (orderCx Q).tgt (orderNerveRealizationVertex (P := Q))
        (fun e => orderNerveAffineEdgePath (P := Q) e.property)
        ((orderCxMap f hf).onE g.1, g.2) t := by
  rcases g with ⟨e, b⟩
  cases b
  · change orderNerveRealizationMap f hf
      (orderNerveAffineEdgePath e.property _) =
        orderNerveAffineEdgePath _ _
    simpa  [orderNerveComparablePath, dif_pos e.property, dif_pos (hf e.property)] using
      orderNerveComparablePath_natural f hf (Or.inl e.property)
        (Or.inl (hf e.property)) _
  · change orderNerveRealizationMap f hf (orderNerveAffineEdgePath e.property t) =
      orderNerveAffineEdgePath _ t
    simpa  [orderNerveComparablePath, dif_pos e.property, dif_pos (hf e.property)] using
      orderNerveComparablePath_natural f hf (Or.inl e.property) (Or.inl (hf e.property)) t

theorem affineOrderWordPath_map {Q : Type} [PartialOrder Q]
    (f : P → Q) (hf : Monotone f) (l : List ((orderCx P).E × Bool)) {a b : P}
    (hl : IsPath (orderCx P).src (orderCx P).tgt l a b) (t : I) :
    orderNerveRealizationMap f hf (affineOrderWordPath l hl t) =
      affineOrderWordPath (mapPath (orderCxMap f hf) l)
        (isPath_mapPath (orderCxMap f hf) hl) t := by
  induction l generalizing a t with
  | nil =>
    cases hl
    exact Comb.orderNerveRealizationMap_vertex f hf b
  | cons g l ih =>
    obtain ⟨rfl, ht⟩ := hl
    simp only [affineOrderWordPath, realize, mapPath, List.map_cons, Path.trans_apply, Path.cast_coe]
    split_ifs with hhalf
    · grind [affineGermPath_map]
    · rcases g with ⟨e, direction⟩
      cases direction <;> exact
        ih ht ⟨2 * (t : ℝ) - 1, by grind⟩

end FiniteChains.Comb
namespace FiniteChains.Comb.FinitePosetCycle
open RelativeAttachment ContinuousEdgeWords
open scoped Classical unitInterval Topology
/-! A monotone image of an explicit cycle reads its ordered edge word by
an actual endpoint-preserving path homotopy. Pending Lean verification. -/

variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {n : ℕ}
  (C : FinitePosetCycle P n) (f : P → Q) (hf : Monotone f)

def mappedEdge (i : Fin (n + 1)) :=
  orderNerveComparablePath ((C.consecutive i).imp (fun h => hf h) (fun h => hf h))

def mappedLastEdge := orderNerveComparablePath (C.closing.imp (fun h => hf h) (fun h => hf h))

def mappedLoop : Path (orderNerveRealizationVertex (f (C.vertex 0)))
    (orderNerveRealizationVertex (f (C.vertex 0))) :=
  (arcConcat n (fun i => orderNerveRealizationVertex (f (C.vertex i)))
    (C.mappedEdge f hf)).trans (C.mappedLastEdge f hf)

theorem mappedLoop_apply (t : I) :
    C.mappedLoop f hf t = orderNerveRealizationMap f hf (C.traversal t) := by
  simp only [mappedLoop, traversal, Path.trans_apply]
  split_ifs
  · exact ((arcConcat_natural _ n
    (orderNerveRealizationVertex ∘ C.vertex)
    (fun i => orderNerveRealizationVertex (f _)) C.edge _
    (fun i s => orderNerveComparablePath_natural f hf
      _ _ s)) _).symm
  · exact (orderNerveComparablePath_natural f hf C.closing
      _ _).symm

variable (g : Fin (n + 2) → (orderCx Q).E × Bool)
  (hs : ∀ i, f (C.vertex i) = germSrc (orderCx Q).src (orderCx Q).tgt (g i))
  (ht : ∀ i : Fin (n + 1), germTgt (orderCx Q).src (orderCx Q).tgt (g i.castSucc) =
    f (C.vertex i.succ))
  (hclose : germTgt (orderCx Q).src (orderCx Q).tgt (g (Fin.last (n + 1))) = f (C.vertex 0))

def mappedWordValid : IsPath (orderCx Q).src (orderCx Q).tgt (List.ofFn g)
    (f (C.vertex 0)) (f (C.vertex 0)) := by
  rw [List.ofFn_succ', List.concat_eq_append]
  exact (isPath_ofFn _ _ _ (f ∘ C.vertex) _
    (fun i => hs i.castSucc) ht).append ⟨hs _, hclose⟩

theorem mappedLoop_homotopic_word :
    (C.mappedLoop f hf).Homotopic
      (affineOrderWordPath (List.ofFn g) (C.mappedWordValid f g hs ht hclose)) := by
  have H := (((arcConcat_homotopic_concat n
      _ _).trans
    (concat_homotopic_realize_ofFn _ _
      _ _
      _ (f ∘ C.vertex) _ (fun i => hs i.castSucc) ht
      _ (fun i => comparablePath_homotopic_single
        ((C.consecutive i).imp (fun h => hf h) (fun h => hf h)) _ (hs i.castSucc) (ht i)))).hcomp (comparablePath_homotopic_single
    (C.closing.imp (fun h => hf h) (fun h => hf h)) _
    (hs _) hclose)).trans
    (realize_append _ _ _
      _
      _ [_]
      _ ⟨hs _, hclose⟩)
  have he  := by simpa using (List.ofFn_succ' g).symm
  aesop

end FiniteChains.Comb.FinitePosetCycle
namespace FiniteChains.PresModel
open Comb RelativeAttachment ContinuousEdgeWords ClassicalGraphModel
open scoped Classical unitInterval Topology
/-! The literal four-edge rose word and its actual continuous reading.
The positive generator is the specified once-around interval loop.
Pending Lean verification. -/

variable {A J : Type}

def roseGeneratorWord (a : A) : List ((orderCx (Rose A)).E × Bool) :=
  [ordPos (Rose.base_le_edg a false), ordNeg (Rose.mid_le_edg a false),
    ordPos (Rose.mid_le_edg a true), ordNeg (Rose.base_le_edg a true)]

theorem roseGeneratorWord_valid (a : A) :
    IsPath (orderCx (Rose A)).src (orderCx (Rose A)).tgt (roseGeneratorWord a) .base .base :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

def roseLetterWord (p : A × Bool) : List ((orderCx (Rose A)).E × Bool) :=
  if p.2 then roseGeneratorWord p.1 else revPath (X := orderCx (Rose A)) (roseGeneratorWord p.1)

def roseWord (l : List (A × Bool)) : List ((orderCx (Rose A)).E × Bool) := l.flatMap roseLetterWord

theorem roseLetterWord_valid (p : A × Bool) :
    IsPath (orderCx (Rose A)).src (orderCx (Rose A)).tgt (roseLetterWord p) .base .base := by
  rcases p with ⟨a, b⟩
  cases b
  · exact isPath_revPath (roseGeneratorWord_valid a)
  · trivial

theorem roseWord_valid (l : List (A × Bool)) :
    IsPath (orderCx (Rose A)).src (orderCx (Rose A)).tgt (roseWord l) .base .base := by
  induction l with
  | nil => rfl
  | cons p l ih => exact (roseLetterWord_valid p).append ih

def roseGeneratorPath (a : A) : Path (orderRoseBase A) (orderRoseBase A) :=
  roseFourCycle.mappedLoop (roseCopy a) (roseCopy a).monotone

theorem roseGeneratorPath_apply (a : A) (t : I) :
    roseGeneratorPath a t = roseCopyRealization a (orderRoseTraversal t) :=
  roseFourCycle.mappedLoop_apply _ _ t

theorem roseGeneratorPath_homotopic_word (a : A) :
    (roseGeneratorPath a).Homotopic (affineOrderWordPath (roseGeneratorWord a) (roseGeneratorWord_valid a)) := by
  let g  :=
    ![ordPos (Rose.base_le_edg a false), ordNeg (Rose.mid_le_edg a false),
      ordPos (Rose.mid_le_edg a true), ordNeg (Rose.base_le_edg a true)]
  have H := roseFourCycle.mappedLoop_homotopic_word _ (roseCopy a).monotone g (by
    intro i
    fin_cases i <;> rfl) (by
    intro i
    fin_cases i <;> rfl) rfl
  aesop

def orderRoseRead : List (A × Bool) → Path (orderRoseBase A) (orderRoseBase A)
  | [] => Path.refl _
  | (a, b) :: l => (if b then roseGeneratorPath a else (roseGeneratorPath a).symm).trans (orderRoseRead l)

theorem roseWord_homotopic_read (l : List (A × Bool)) :
    (affineOrderWordPath (roseWord l) (roseWord_valid l)).Homotopic (orderRoseRead l) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    exact (realize_append _ _
      _
      _
      _ _ _ _).symm.trans
      ((by
        rcases p with ⟨a, b⟩
        cases b
        · exact (realize_revPath  _
            _ _
            _).symm.trans (roseGeneratorPath_homotopic_word a).symm.symm₂
        · exact (roseGeneratorPath_homotopic_word a).symm : (affineOrderWordPath (roseLetterWord p) (roseLetterWord_valid p)).Homotopic
      (if p.2 then roseGeneratorPath p.1 else (roseGeneratorPath p.1).symm)).hcomp ih)

def classicalRoseRead : List (A × Bool) → Path (roseVertex A) (roseVertex A)
  | [] => Path.refl _
  | (a, b) :: l =>
      (if b then graphEdgePath (roseAttaching A) a else (graphEdgePath (roseAttaching A) a).symm).trans
        (classicalRoseRead l)

theorem orderRoseRead_classical (l : List (A × Bool)) (t : I) :
    orderRoseRealizationHomeomorph A (orderRoseRead l t) = classicalRoseRead l t := by
  induction l generalizing t with
  | nil => exact orderRoseRealizationHomeomorph_base A
  | cons p l ih =>
    rcases p with ⟨a, b⟩
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · simp only [orderRoseRead, classicalRoseRead, Path.trans_apply, dif_pos ht]
      cases b <;> simp  [roseGeneratorPath_apply, orderRoseRealizationHomeomorph_interval]
      all_goals rfl
    · simp only [orderRoseRead, classicalRoseRead, Path.trans_apply, dif_neg ht]
      exact ih _

theorem classicalRoseRead_eq_realize (l : List (A × Bool))
    (hl : IsPath (graphSrc (roseAttaching A)) (graphTgt (roseAttaching A)) l PUnit.unit PUnit.unit) :
    classicalRoseRead l = realize (graphSrc (roseAttaching A)) (graphTgt (roseAttaching A))
      (old (roseAttaching A) (boundaryFamilyInclusion A (Fin 1 → ℝ)))
      (graphEdgePath (roseAttaching A)) l hl := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨a, b⟩
    cases b <;> simp  [classicalRoseRead]
    all_goals congr 1; exact ih _

variable (w : J → List (A × Bool))

theorem mapPath_aFun_segAt (j : J) {k : ℕ} (hk : k < (w j).length) :
    mapPath (orderCxMap (aFun w) (aFun_monotone w)) (segAt w j k) = roseLetterWord (w j)[k] := by
  have hmid : aFun w (TCirc.pt w j k CPos.cmid) = Rose.mid (w j)[k].1 := by
    simp_all [aFun]
  have hL : aFun w (TCirc.pt w j k CPos.cedgL) = Rose.edg (w j)[k].1 (!(w j)[k].2) := by
    simp_all [aFun]
  have hR : aFun w (TCirc.pt w j k CPos.cedgR) = Rose.edg (w j)[k].1 (w j)[k].2 := by
    simp_all [aFun]
  rw [segAt, dif_pos hk]
  change [ordPos ((aFun_monotone w) (TCirc.cor_le_cedgL w hk)),
    ordNeg ((aFun_monotone w) (TCirc.cmid_le_cedgL w hk)),
    ordPos ((aFun_monotone w) (TCirc.cmid_le_cedgR w hk)),
    ordNeg ((aFun_monotone w) (TCirc.cor_csucc_le_cedgR w hk))] = _
  rcases he : _[k] with ⟨a, b⟩
  cases b <;> aesop

theorem mapPath_aFun_circPath (j : J) : ∀ {m : ℕ}, m ≤ (w j).length →
    mapPath (orderCxMap (aFun w) (aFun_monotone w)) (circPath w j m) = roseWord ((w j).take m) := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have hsplit : (w j).take (m + 1) = (w j).take m ++ [(w j)[m]] := by
      simp
    grind [mapPath, circPath, mapPath_aFun_segAt, roseWord]

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open ClassicalGraphModel RelativeAttachment
open scoped Classical unitInterval Topology
/-! Free reduction and insertion of a cancelling pair give actual based
path homotopies in the literal disk rose, and hence actual homotopies of
disk attaching maps. Pending Lean verification. -/

variable {A : Type}

theorem classicalRoseRead_append (l m : List (A × Bool)) :
    ((classicalRoseRead l).trans (classicalRoseRead m)).Homotopic (classicalRoseRead (l ++ m)) := by
  induction l with
  | nil => exact Path.Homotopic.refl_trans _
  | cons p l ih =>
    rcases p with ⟨a, b⟩
    exact (Path.Homotopic.trans_assoc _ _ _).trans ((Path.Homotopic.refl _).hcomp ih)

theorem classicalRoseRead_cancelPair (l r : List (A × Bool)) (a : A) (b : Bool) :
    (classicalRoseRead (l ++ (a, b) :: (a, !b) :: r)).Homotopic (classicalRoseRead (l ++ r)) :=
  (classicalRoseRead_append l _).symm.trans
    (((Path.Homotopic.refl _).hcomp (by
      cases b
      · exact (Path.Homotopic.trans_assoc _ _ _).symm.trans
          (((Path.Homotopic.symm_trans _).hcomp (Path.Homotopic.refl _)).trans
            (Path.Homotopic.refl_trans _))
      · exact (Path.Homotopic.trans_assoc _ _ _).symm.trans
          (((Path.Homotopic.trans_symm _).hcomp (Path.Homotopic.refl _)).trans
            (Path.Homotopic.refl_trans _)))).trans
      (classicalRoseRead_append l r))

theorem classicalRoseRead_homotopic_of_step {l m : List (A × Bool)} (h : FreeGroup.Red.Step l m) :
    (classicalRoseRead l).Homotopic (classicalRoseRead m) := by
  cases h <;> grind [classicalRoseRead_cancelPair]

theorem classicalRoseRead_homotopic_of_red {l m : List (A × Bool)} (h : FreeGroup.Red l m) :
    (classicalRoseRead l).Homotopic (classicalRoseRead m) := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (classicalRoseRead_homotopic_of_step hstep)

def classicalRoseWordBoundary (l : List (A × Bool)) :
    C(UnitBoundary (Fin 2 → ℝ), ClassicalGraphModel.Rose A) :=
  (squareLoopDesc (classicalRoseRead l)).comp unitBoundarySquareHomeomorph.toContinuousMap

theorem classicalRoseWordBoundary_homotopic_of_mk_eq {l m : List (A × Bool)}
    (h : FreeGroup.mk l = FreeGroup.mk m) :
    (classicalRoseWordBoundary l).Homotopic (classicalRoseWordBoundary m) :=
  (squareLoopDesc_homotopic (by
    obtain ⟨r, hl, hm⟩ := FreeGroup.Red.exact.mp h
    exact (classicalRoseRead_homotopic_of_red hl).trans (classicalRoseRead_homotopic_of_red hm).symm)).comp
      (ContinuousMap.Homotopic.refl unitBoundarySquareHomeomorph.toContinuousMap)

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb RelativeAttachment ContinuousEdgeWords
open scoped Classical unitInterval Topology
/-! The explicit once-around circle traversal represents its literal
four-edges-per-letter word as an actual based path homotopy.
Pending Lean verification. -/

variable {A J : Type} (w : J → List (A × Bool)) (j : J) (hn : 0 < (w j).length)

def circleWordVertex (i : Fin (relatorCircleSize w j + 2)) : TCirc w :=
  (relatorCircleEnumeration w j hn i).val

def circleWordGerm (i : Fin (relatorCircleSize w j + 2)) : (orderCx (TCirc w)).E × Bool :=
  circleIndexedGerm w j (Fin.cast (relatorCircleSize_add_two w j hn) i)

theorem circleWordGerm_src (i : Fin (relatorCircleSize w j + 2)) :
    circleWordVertex w j hn i =
      germSrc (orderCx (TCirc w)).src (orderCx (TCirc w)).tgt (circleWordGerm w j hn i) := by
  rw [circleWordGerm, circleIndexedGerm_src]
  rfl

theorem circleWordGerm_tgt (i : Fin (relatorCircleSize w j + 1)) :
    germTgt (orderCx (TCirc w)).src (orderCx (TCirc w)).tgt
      (circleWordGerm w j hn i.castSucc) = circleWordVertex w j hn i.succ := by
  rw [circleWordGerm, circleIndexedGerm_tgt w j hn]
  exact congrArg Subtype.val (relatorCircleEnumeration_next w j hn i)

theorem circleWordGerm_last_tgt :
    germTgt (orderCx (TCirc w)).src (orderCx (TCirc w)).tgt
      (circleWordGerm w j hn (Fin.last (relatorCircleSize w j + 1))) =
        circleWordVertex w j hn 0 := by
  rw [circleWordGerm, circleIndexedGerm_tgt w j hn]
  exact congrArg Subtype.val (relatorCircleEnumeration_last_next w j hn)

theorem circleWordGerms_eq : List.ofFn (circleWordGerm w j hn) = circLoop w j := by
  rw [List.ofFn_congr (relatorCircleSize_add_two w j hn), (by
    rfl : (fun i => _) = circleIndexedGerm w j), (by
      rw [List.ofFn_mul]
      have hblock (k : Fin (w j).length) :
          List.ofFn (fun t : Fin 4 => circleIndexedGerm w j
            ⟨k.val * 4 + t.val, by omega⟩) = segAt w j k.val := by
        have he t :
            (⟨k.val * 4 + t.val, by omega⟩ : Fin (_ * 4)) =
              finProdFinEquiv (k, t) := by
          apply Fin.ext
          change k.val * 4 + t.val = t.val + 4 * k.val
          omega
        simp_rw [he, circleIndexedGerm_pair]
        simp [segAt, circleSegmentGerm]
      simp_rw [hblock]
      exact circleSegments_flatten w j _ : List.ofFn (circleIndexedGerm w j) = circLoop w j)]

def circleWordEdge (i : Fin (relatorCircleSize w j + 1)) :
    Path (orderNerveRealizationVertex (circleWordVertex w j hn i.castSucc))
      (orderNerveRealizationVertex (circleWordVertex w j hn i.succ)) :=
  orderNerveComparablePath (P := TCirc w) ((relatorCircleCycle w j hn).consecutive i)

def circleWordLastEdge :
    Path (orderNerveRealizationVertex
      (circleWordVertex w j hn (Fin.last (relatorCircleSize w j + 1))))
        (orderNerveRealizationVertex (circleWordVertex w j hn 0)) :=
  orderNerveComparablePath (P := TCirc w) (relatorCircleCycle w j hn).closing

def circleFullLoop :
    Path (orderNerveRealizationVertex (circleWordVertex w j hn 0))
      (orderNerveRealizationVertex (circleWordVertex w j hn 0)) :=
  (arcConcat (relatorCircleSize w j)
    (orderNerveRealizationVertex ∘ circleWordVertex w j hn) (circleWordEdge w j hn)).trans
      (circleWordLastEdge w j hn)

theorem circleTraversal_to_full (t : I) :
    orderNerveRealizationMap (Subtype.val : RelatorCircle w j → TCirc w) (fun _ _ h => h)
      (relatorCircleTraversal w j hn t) = circleFullLoop w j hn t := by
  have he i s :
      orderNerveRealizationMap (Subtype.val : RelatorCircle w j → TCirc w) _
        ((relatorCircleCycle w j hn).edge i s) = circleWordEdge w j hn i s :=
    orderNerveComparablePath_natural Subtype.val (fun _ _ h => h)
      _
      _ s
  change orderNerveRealizationMap Subtype.val (fun _ _ h => h)
    (((relatorCircleCycle w j hn).prefix.trans (relatorCircleCycle w j hn).lastEdge) t) = _
  simp only [circleFullLoop, Path.trans_apply]
  split_ifs
  · exact (arcConcat_natural
    _
    _
    (orderNerveRealizationVertex ∘ _)
    _
    _ _ he) _
  · exact orderNerveComparablePath_natural Subtype.val _
      _ _ _

def circleWordIndexedValid :
    IsPath (orderCx (TCirc w)).src (orderCx (TCirc w)).tgt
      (List.ofFn (circleWordGerm w j hn)) (circleWordVertex w j hn 0) (circleWordVertex w j hn 0) := by
  rw [List.ofFn_succ', List.concat_eq_append]
  exact (isPath_ofFn _ _ _ _
    _
    (fun i => circleWordGerm_src w j hn i.castSucc) (circleWordGerm_tgt w j hn)).append
    ⟨circleWordGerm_src w j hn _, circleWordGerm_last_tgt w j hn⟩

def circleWordValid : IsPath (orderCx (TCirc w)).src (orderCx (TCirc w)).tgt
    (circLoop w j) (circleWordVertex w j hn 0) (circleWordVertex w j hn 0) := by
  rw [← circleWordGerms_eq w j hn]
  exact circleWordIndexedValid w j hn

open ClassicalGraphModel
/-! Match the canonical relator-circle parametrization with the actual
finite edge-word attaching loop. Both sides are maps of the genuine disk
boundary and the comparison is an actual homotopy. Pending verification. -/

def presReadTraversal : Path (orderRoseBase A) (orderRoseBase A) where
  toFun t := presCircleWordMap w j (relatorCircleTraversal w j hn t)
  continuous_toFun := (presCircleWordMap w j).continuous.comp
    (relatorCircleTraversal w j hn).continuous
  source' := by
    erw [(relatorCircleTraversal w j hn).source]
    exact Comb.orderNerveRealizationMap_vertex _
      _ _
  target' := by
    erw [(relatorCircleTraversal w j hn).target]
    exact Comb.orderNerveRealizationMap_vertex _
      _ _

def classicalPresReadTraversal : Path (roseVertex A) (roseVertex A) :=
  ((presReadTraversal w j hn).map (orderRoseRealizationHomeomorph A).continuous).cast
    (orderRoseRealizationHomeomorph_base A).symm (orderRoseRealizationHomeomorph_base A).symm

theorem classicalPresReadTraversal_homotopic_word :
    (classicalPresReadTraversal w j hn).Homotopic (classicalRoseRead (w j)) := by
  have H := ((by
    let f  :=
      (orderNerveRealizationMap _ (aFun_monotone w)).hom
    have hb : orderRoseBase A = f _ :=
      (Comb.orderNerveRealizationMap_vertex _ (aFun_monotone w) (circleWordVertex w j hn 0)).symm
    have H := ((by
      have H := (((arcConcat_homotopic_concat _
          _ _).trans
        (concat_homotopic_realize_ofFn _ _
          _
          _
          _ _
          _
          (fun i => circleWordGerm_src w j hn i.castSucc) (circleWordGerm_tgt w j hn)
          _ (fun i => comparablePath_homotopic_single (P := TCirc w)
            ((relatorCircleCycle w j hn).consecutive i) _
            (circleWordGerm_src w j hn i.castSucc) (circleWordGerm_tgt w j hn i)))).hcomp (comparablePath_homotopic_single (P := TCirc w) (relatorCircleCycle w j hn).closing
        _
        (circleWordGerm_src w j hn _) (circleWordGerm_last_tgt w j hn))).trans
        (realize_append _ _
          _
          _
          _
          [_]
          (isPath_ofFn _ _ (relatorCircleSize w j + 1) (circleWordVertex w j hn)
            (fun i => circleWordGerm w j hn i.castSucc)
            (fun i => circleWordGerm_src w j hn i.castSucc) (circleWordGerm_tgt w j hn))
          ⟨circleWordGerm_src w j hn _, circleWordGerm_last_tgt w j hn⟩)
      have hw : List.ofFn (fun i => circleWordGerm w j hn i.castSucc) ++
          [circleWordGerm w j hn (Fin.last _)] = circLoop w j := by
        rw [← List.concat_eq_append, ← List.ofFn_succ', circleWordGerms_eq]
      aesop : (circleFullLoop w j hn).Homotopic
        (affineOrderWordPath (circLoop w j) (circleWordValid w j hn))).map f).pathCast hb hb
    erw [(by
      apply Path.ext
      funext t
      change orderNerveRealizationMap _ _ _ = _
      erw [← circleTraversal_to_full, orderNerveRealizationMap_comp]
      rfl : ((circleFullLoop w j hn).map f.continuous).cast hb hb =
        presReadTraversal w j hn), (by
      apply Path.ext
      funext t
      erw [affineOrderWordPath_map]
      have wordEq {l m : _} {a b : Rose A}
          (hl : IsPath _ _ l a b)
          (hm : IsPath _ _ m a b) (he : l = m) :
          affineOrderWordPath l hl t = affineOrderWordPath m hm t := by
        subst m
        rfl
      exact wordEq _ _ (by
        grind [circLoop, mapPath_aFun_circPath]) : ((affineOrderWordPath _ _).map f.continuous).cast hb hb =
        affineOrderWordPath _ (roseWord_valid (w j)))] at H
    exact H.trans (roseWord_homotopic_read _) : (presReadTraversal w j hn).Homotopic (orderRoseRead (w j))).map
    (orderRoseRealizationHomeomorph A).toContinuousMap).pathCast
    (orderRoseRealizationHomeomorph_base A).symm (orderRoseRealizationHomeomorph_base A).symm
  have he : ((orderRoseRead (w j)).map (orderRoseRealizationHomeomorph A).continuous).cast
      (orderRoseRealizationHomeomorph_base A).symm (orderRoseRealizationHomeomorph_base A).symm =
        classicalRoseRead (w j) := by
    apply Path.ext
    funext t
    exact orderRoseRead_classical _ t
  aesop

variable (hw : ∀ j, w j ≠ [])

def classicalPresCellBoundary : C(UnitBoundary (Fin 2 → ℝ), ClassicalGraphModel.Rose A) :=
  (classicalPresWordAttaching w hw).comp
    (⟨fun z : UnitBoundary (Fin 2 → ℝ) => ⟨j, z⟩, by
      exact continuous_sigmaMk («σ» := fun _  => _) (i := j)⟩ :
        C(UnitBoundary (Fin 2 → ℝ), BoundaryFamily J (Fin 2 → ℝ)))

/-- The actual canonical disk attaching map reads exactly its word,
up to endpoint-preserving reparametrization of the traversal. -/
theorem classicalPresWordAttaching_homotopic_read :
    (classicalPresCellBoundary w j hw).Homotopic
      ((squareLoopDesc (classicalRoseRead (w j))).comp unitBoundarySquareHomeomorph.toContinuousMap) := by
  have H := squareLoopDesc_homotopic
    (classicalPresReadTraversal_homotopic_word w j (List.length_pos_of_ne_nil (hw j)))
  erw [(by
    ext z
    obtain ⟨t, rfl⟩ := squareBoundaryTraversal_surjective z
    erw [squareLoopDesc_traversal]
    change _ =
        classicalPresWordAttaching w hw
          ⟨j, _⟩
    erw [← ((relatorCircleCycle w j _).boundaryHomeomorph_traversal t)]
    exact (classicalPresWordAttaching_link w hw j _).symm : squareLoopDesc (classicalPresReadTraversal w j (List.length_pos_of_ne_nil (hw j))) =
      (classicalPresCellBoundary w j hw).comp unitBoundarySquareHomeomorph.symm.toContinuousMap)] at H
  have H' := H.comp (ContinuousMap.Homotopic.refl unitBoundarySquareHomeomorph.toContinuousMap)
  simp_all

end FiniteChains.PresModel
namespace FiniteChains.PresModel.PresWordEmbedding
open Comb RelativeAttachment ClassicalGraphModel
open scoped Topology
/-! The actual attaching maps and disk-model maps commute with literal
presentation-word embeddings. Circle-coordinate compatibility is proved
by the explicit traversal, rather than supplied as an extra hypothesis. -/

variable {A B J K : Type} {w : J → List (A × Bool)} {v : K → List (B × Bool)}
  (h : PresWordEmbedding w v) (hw : ∀ j, w j ≠ []) (hv : ∀ k, v k ≠ [])

theorem actualPresWordAttaching_natural (z : BoundaryFamily J (Fin 2 → ℝ)) :
    orderNerveRealizationMap h.roseMap h.roseMap.monotone (actualPresWordAttaching w hw z) =
      actualPresWordAttaching v hv ⟨h.cell z.1, z.2⟩ := by
  rcases z with ⟨j, a⟩
  rw [actualPresWordAttaching_apply, actualPresWordAttaching_apply]
  have hs := h.relatorCircleBoundaryHomeomorph_symm_natural j
    (List.length_pos_of_ne_nil (hw j)) (List.length_pos_of_ne_nil (hv _)) a
  change _ =
    (presCircleBoundaryHomeomorph v hv _).symm a at hs
  rw [← hs]
  exact h.presCircleWordMap_natural j _

theorem classicalPresWordAttaching_natural (z : BoundaryFamily J (Fin 2 → ℝ)) :
    diskRoseMap h.gen (classicalPresWordAttaching w hw z) =
      classicalPresWordAttaching v hv ⟨h.cell z.1, z.2⟩ := by
  change diskRoseMap h.gen (orderRoseRealizationHomeomorph A _) =
    orderRoseRealizationHomeomorph B _
  rw [← orderRoseRealizationHomeomorph_natural h, h.actualPresWordAttaching_natural hw hv z]

def orderRoseMapContinuous : C(orderNerveRealization (PresModel.Rose A),
    orderNerveRealization (PresModel.Rose B)) :=
  (orderNerveRealizationMap h.roseMap h.roseMap.monotone).hom

def wordDiskCellMap : C(DiskFamily J (Fin 2 → ℝ), ActualPresWordDisks v hv) :=
  (⟨RelativeAttachment.cell (actualPresWordAttaching v hv) (boundaryFamilyInclusion K (Fin 2 → ℝ)),
    cell_continuous _ _⟩ : C(DiskFamily K (Fin 2 → ℝ), _)).comp
      ⟨fun d => ⟨h.cell d.1, d.2⟩, continuous_sigma (fun j => continuous_sigmaMk
          (σ := fun _ : K => ClosedUnitBall (Fin 2 → ℝ)) (i := h.cell j))⟩

def wordDiskMap : C(ActualPresWordDisks w hw, ActualPresWordDisks v hv) :=
  desc (actualPresWordAttaching w hw) (boundaryFamilyInclusion J (Fin 2 → ℝ))
    ((⟨old (actualPresWordAttaching v hv) (boundaryFamilyInclusion K (Fin 2 → ℝ)),
      old_continuous _ _⟩ : C(orderNerveRealization (PresModel.Rose B), _)).comp
        h.orderRoseMapContinuous)
    (h.wordDiskCellMap hv)
    (fun a => by
      change old _ _
        (orderNerveRealizationMap h.roseMap h.roseMap.monotone
        _) =
          RelativeAttachment.cell _ _ (boundaryFamilyInclusion K _ ⟨h.cell a.1, a.2⟩)
      rw [cell_boundary _ _ (boundaryFamilyInclusion_isClosedEmbedding K _).injective,
        h.actualPresWordAttaching_natural hw hv])

@[simp] theorem wordDiskMap_old (x : orderNerveRealization (PresModel.Rose A)) :
    h.wordDiskMap hw hv (old (actualPresWordAttaching w hw) (boundaryFamilyInclusion J (Fin 2 → ℝ)) x) =
      old (actualPresWordAttaching v hv) (boundaryFamilyInclusion K (Fin 2 → ℝ))
        (orderNerveRealizationMap h.roseMap h.roseMap.monotone x) := rfl

@[simp] theorem wordDiskMap_cell (d : DiskFamily J (Fin 2 → ℝ)) :
    h.wordDiskMap hw hv (RelativeAttachment.cell (actualPresWordAttaching w hw) (boundaryFamilyInclusion J (Fin 2 → ℝ)) d) =
      RelativeAttachment.cell (actualPresWordAttaching v hv) (boundaryFamilyInclusion K (Fin 2 → ℝ))
        ⟨h.cell d.1, d.2⟩ := desc_cell ..

def classicalWordDiskMap : C(ClassicalPresWordDisks w hw, ClassicalPresWordDisks v hv) :=
  desc (classicalPresWordAttaching w hw) (boundaryFamilyInclusion J (Fin 2 → ℝ))
    ((⟨old (classicalPresWordAttaching v hv) (boundaryFamilyInclusion K (Fin 2 → ℝ)),
      old_continuous _ _⟩ : C(ClassicalGraphModel.Rose B, _)).comp (diskRoseMap h.gen))
    ((⟨RelativeAttachment.cell (classicalPresWordAttaching v hv) (boundaryFamilyInclusion K (Fin 2 → ℝ)),
      cell_continuous _ _⟩ : C(DiskFamily K (Fin 2 → ℝ), _)).comp
        ⟨fun d => ⟨h.cell d.1, d.2⟩, continuous_sigma (fun j => continuous_sigmaMk
          (σ := fun _ : K => ClosedUnitBall (Fin 2 → ℝ)) (i := h.cell j))⟩)
    (fun a => by
      change old _ _
        _ =
        RelativeAttachment.cell _ _ (boundaryFamilyInclusion K _ ⟨h.cell a.1, a.2⟩)
      rw [cell_boundary _ _ (boundaryFamilyInclusion_isClosedEmbedding K _).injective,
        h.classicalPresWordAttaching_natural hw hv])

@[simp] theorem classicalWordDiskMap_old (x : ClassicalGraphModel.Rose A) :
    h.classicalWordDiskMap hw hv
      (old (classicalPresWordAttaching w hw) (boundaryFamilyInclusion J (Fin 2 → ℝ)) x) =
      old (classicalPresWordAttaching v hv) (boundaryFamilyInclusion K (Fin 2 → ℝ))
        (diskRoseMap h.gen x) := rfl

@[simp] theorem classicalWordDiskMap_cell (d : DiskFamily J (Fin 2 → ℝ)) :
    h.classicalWordDiskMap hw hv
      (RelativeAttachment.cell (classicalPresWordAttaching w hw) (boundaryFamilyInclusion J (Fin 2 → ℝ)) d) =
      RelativeAttachment.cell (classicalPresWordAttaching v hv) (boundaryFamilyInclusion K (Fin 2 → ℝ))
        ⟨h.cell d.1, d.2⟩ := desc_cell ..

end FiniteChains.PresModel.PresWordEmbedding
namespace FiniteChains.PresModel.PresWordEmbedding
open Comb RelativeAttachment
open scoped Classical
section
/-! A literal presentation embedding preserves the actual parameters of
each old cone disk as soon as its circle parametrization is preserved. -/

variable {A B J K : Type} {w : J → List (A × Bool)} {v : K → List (B × Bool)}
  (h : PresWordEmbedding w v) (j : J)

def coneLowerMap : Set.Iic (apexOf w j) ↪o Set.Iic (apexOf v (h.cell j)) where
  toFun x := ⟨h.posMap x.val, h.posMap.monotone x.property⟩
  inj' := fun _ _ he => Subtype.ext (h.posMap.injective (congrArg Subtype.val he))
  map_rel_iff' := h.posMap.le_iff_le

theorem coneLowerMap_withTop (p : WithTop (RelatorCircle w j)) :
    h.coneLowerMap j (lowerConeOrderIso (apexOf w j) (PresModel.relatorCircleOrderIso w j) p) =
      lowerConeOrderIso (apexOf v (h.cell j)) (PresModel.relatorCircleOrderIso v (h.cell j))
        ((h.relatorCircleOrderIso j).withTopCongr p) := by
  induction p <;> rfl

theorem coneLowerMap_realization_withTop (x : orderNerveRealization (WithTop (RelatorCircle w j))) :
    orderNerveRealizationMap (h.coneLowerMap j) (h.coneLowerMap j).monotone
      (orderNerveRealizationOrderIso
        (lowerConeOrderIso (apexOf w j) (PresModel.relatorCircleOrderIso w j)) x) =
      orderNerveRealizationOrderIso
        (lowerConeOrderIso (apexOf v (h.cell j)) (PresModel.relatorCircleOrderIso v (h.cell j)))
        (orderNerveRealizationOrderIso (h.relatorCircleOrderIso j).withTopCongr x) := by
  change orderNerveRealizationMap _ _ (orderNerveRealizationMap _ _ x) =
    orderNerveRealizationMap _ _ (orderNerveRealizationMap _ _ x)
  rw [orderNerveRealizationMap_comp, orderNerveRealizationMap_comp]
  have hf : (h.coneLowerMap j ∘
      _) =
      (_ ∘
        _) :=
    funext (h.coneLowerMap_withTop j)
  grind

variable (hn : 0 < (w j).length) (hn' : 0 < (v (h.cell j)).length)

local instance sourceCircleFintype : Fintype (RelatorCircle w j) := Fintype.ofFinite _
local instance targetCircleFintype : Fintype (RelatorCircle v (h.cell j)) := Fintype.ofFinite _

theorem presConeBallHomeomorph_natural_of_boundary
    (hb : ∀ x, relatorCircleBoundaryHomeomorph v (h.cell j) hn'
      (h.relatorCircleRealizationMap j x) = relatorCircleBoundaryHomeomorph w j hn x)
    (x : orderNerveRealization (Set.Iic (apexOf w j))) :
    presConeBallHomeomorph v (h.cell j) hn'
      (orderNerveRealizationMap (h.coneLowerMap j) (h.coneLowerMap j).monotone x) =
      presConeBallHomeomorph w j hn x := by
  letI  := relatorCircle_nonempty w j (List.ne_nil_of_length_pos hn)
  letI  :=
    relatorCircle_nonempty v _ (List.ne_nil_of_length_pos hn')
  let e₀ := orderNerveRealizationOrderIso
    (lowerConeOrderIso _ (PresModel.relatorCircleOrderIso w j))
  obtain ⟨y, rfl⟩ := e₀.surjective x
  rw [coneLowerMap_realization_withTop]
  change orderNerveWithTopBallHomeomorph _
      ((orderNerveRealizationOrderIso
        _).symm
        _) =
    orderNerveWithTopBallHomeomorph _ (e₀.symm _)
  rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  exact orderNerveWithTopBallHomeomorph_natural _
    _ _ hb y

end
end FiniteChains.PresModel.PresWordEmbedding
namespace FiniteChains.PresModel
open Comb RelativeAttachment
open scoped Topology
/-! Naturality of the entire presentation-to-disk-model comparison.
The proof uses the actual old/cone quotient cover and the actual radial
disk coordinates; no relative-model comparison is assumed. -/

variable {A B J K : Type} {w : J → List (A × Bool)} {v : K → List (B × Bool)}

theorem actualPresWordDiskComparison_cone (hw : ∀ j, w j ≠ []) (j : J)
    (x : orderNerveRealization (Set.Iic (apexOf w j))) :
    actualPresWordDiskComparison w hw (coneAdjRealizationCell (circSet w) ⟨j, x⟩) =
      RelativeAttachment.cell (actualPresWordAttaching w hw) (boundaryFamilyInclusion J (Fin 2 → ℝ))
        ⟨j, presConeBallHomeomorph w j (List.length_pos_of_ne_nil (hw j)) x⟩ := by
  change diskAttachmentBaseChangeHomotopyEquiv _ _
    _ = _
  erw [coneAdjRealizationDiskHomeomorph_cell, diskAttachmentBaseChangeHomotopyEquiv_cell]
  rfl

namespace PresWordEmbedding
variable (h : PresWordEmbedding w v)

def cylinderMap : CylBase w →o CylBase v where
  toFun
    | .inl r => .inl (h.roseMap r)
    | .inr c => .inr (h.circleMap c)
  monotone' := by
    intro p q hpq
    have H := h.posMap.monotone (show ConeAdj.inc p ≤ ConeAdj.inc q from hpq)
    cases p <;> cases q <;> exact H

theorem cylinderMap_inc (p : CylBase w) :
    ConeAdj.inc (h.cylinderMap p) = h.posMap (ConeAdj.inc p) := by
  cases p <;> rfl

theorem cylinderRetr_natural (p : CylBase w) :
    cylRetr (aHom v) (h.cylinderMap p) = h.roseMap (cylRetr (aHom w) p) := by
  cases p with
  | inl r => rfl
  | inr c => exact h.attaching_map c

def oldPartMap : ConeAdjBase (circSet w) →o ConeAdjBase (circSet v) where
  toFun x := ⟨h.posMap x.val, by
    obtain ⟨p, hp⟩ := x.property
    erw [← hp]
    exact ⟨h.cylinderMap p, h.cylinderMap_inc p⟩⟩
  monotone' := fun _ _ hxy => h.posMap.monotone hxy

theorem oldPartMap_baseOrderIso (x : ConeAdjBase (circSet w)) :
    coneAdjBaseOrderIso (h.oldPartMap x) = h.cylinderMap (coneAdjBaseOrderIso x) := by
  apply ConeAdj.inc_injective 
  erw [h.cylinderMap_inc]
  exact (Classical.choose_spec (h.oldPartMap x).property).trans
    (congrArg h.posMap (Classical.choose_spec x.property)).symm

theorem realization_old_natural (x : orderNerveRealization (ConeAdjBase (circSet w))) :
    orderNerveRealizationMap h.posMap h.posMap.monotone (coneAdjRealizationOld (circSet w) x) =
      coneAdjRealizationOld (circSet v)
        (orderNerveRealizationMap h.oldPartMap h.oldPartMap.monotone x) := by
  erw [orderNerveRealizationMap_comp, orderNerveRealizationMap_comp]
  rfl

theorem oldRoseCollapse_natural (x : orderNerveRealization (ConeAdjBase (circSet w))) :
    presOldRoseHomotopyEquiv v (orderNerveRealizationMap h.oldPartMap h.oldPartMap.monotone x) =
      orderNerveRealizationMap h.roseMap h.roseMap.monotone (presOldRoseHomotopyEquiv w x) := by
  change orderNerveRealizationMap _ (cylRetr_monotone (aHom v))
      (orderNerveRealizationMap (coneAdjBaseOrderIso )
        (coneAdjBaseOrderIso (S := circSet v)).monotone
        _) =
    orderNerveRealizationMap h.roseMap h.roseMap.monotone
      (orderNerveRealizationMap _ (cylRetr_monotone (aHom w))
        (orderNerveRealizationMap (coneAdjBaseOrderIso )
          (coneAdjBaseOrderIso (S := circSet w)).monotone x))
  simp  [orderNerveRealizationMap_comp]
  have hf : (cylRetr _ ∘ coneAdjBaseOrderIso ∘ h.oldPartMap) =
      (h.roseMap ∘ cylRetr _ ∘ coneAdjBaseOrderIso) := by
    funext p
    change cylRetr _ (coneAdjBaseOrderIso _) = _
    erw [h.oldPartMap_baseOrderIso, h.cylinderRetr_natural]
    rfl
  grind

theorem realization_cone_natural (j : J) (x : orderNerveRealization (Set.Iic (apexOf w j))) :
    orderNerveRealizationMap h.posMap h.posMap.monotone (coneAdjRealizationCell (circSet w) ⟨j, x⟩) =
      coneAdjRealizationCell (circSet v)
        ⟨h.cell j, orderNerveRealizationMap (h.coneLowerMap j) (h.coneLowerMap j).monotone x⟩ := by
  erw [orderNerveRealizationMap_comp, orderNerveRealizationMap_comp]
  rfl

variable (hw : ∀ j, w j ≠ []) (hv : ∀ k, v k ≠ [])

theorem actualPresWordDiskComparison_natural (x : orderNerveRealization (PresPos w)) :
    actualPresWordDiskComparison v hv (orderNerveRealizationMap h.posMap h.posMap.monotone x) =
      h.wordDiskMap hw hv (actualPresWordDiskComparison w hw x) := by
  obtain ⟨z, rfl⟩ := (coneAdjRealization_piece_isQuotientMap _).surjective x
  cases z with
  | inl x =>
      erw [h.realization_old_natural, actualPresWordDiskComparison_old,
        actualPresWordDiskComparison_old, h.wordDiskMap_old, h.oldRoseCollapse_natural]
  | inr z =>
      rcases z with ⟨j, x⟩
      erw [h.realization_cone_natural, actualPresWordDiskComparison_cone,
        actualPresWordDiskComparison_cone, h.wordDiskMap_cell, fun j hn hn' x => h.presConeBallHomeomorph_natural_of_boundary j hn hn'
            (h.relatorCircleBoundaryHomeomorph_natural j hn hn') x]

theorem diskRoseBaseChange_natural (x : ActualPresWordDisks w hw) :
    diskAttachmentBaseChangeHomotopyEquiv (actualPresWordAttaching v hv)
        (orderRoseRealizationHomeomorph B).toHomotopyEquiv (h.wordDiskMap hw hv x) =
      h.classicalWordDiskMap hw hv
        (diskAttachmentBaseChangeHomotopyEquiv (actualPresWordAttaching w hw)
          (orderRoseRealizationHomeomorph A).toHomotopyEquiv x) := by
  obtain ⟨z, rfl⟩ := quotientMap_surjective _
    _ x
  cases z with
  | inl x =>
      exact (congrArg
        _
        (orderRoseRealizationHomeomorph_natural h x)).trans
          (h.classicalWordDiskMap_old hw hv _).symm
  | inr d =>
      erw [h.wordDiskMap_cell, diskAttachmentBaseChangeHomotopyEquiv_cell,
        diskAttachmentBaseChangeHomotopyEquiv_cell]
      exact (h.classicalWordDiskMap_cell hw hv d).symm

theorem classicalWordDiskMap_killsPi2_iff :
    Whitehead.KillsPi2 (h.classicalWordDiskMap hw hv) ↔
      Whitehead.KillsPi2 (orderNerveRealizationMap h.posMap h.posMap.monotone).hom := by
  apply Whitehead.killsPi2_homotopyEquiv_square_iff
    (presClassicalDiskComparison w hw) _
  have hs : (h.classicalWordDiskMap hw hv).comp (presClassicalDiskComparison w hw).toFun =
      (presClassicalDiskComparison v hv).toFun.comp
        (orderNerveRealizationMap h.posMap h.posMap.monotone).hom := by
    apply ContinuousMap.ext
    exact fun x => (by
      change diskAttachmentBaseChangeHomotopyEquiv _ _
        _ = _
      erw [h.actualPresWordDiskComparison_natural hw hv, h.diskRoseBaseChange_natural hw hv]
      rfl : presClassicalDiskComparison v hv (orderNerveRealizationMap h.posMap h.posMap.monotone x) =
      h.classicalWordDiskMap hw hv (presClassicalDiskComparison w hw x)).symm
  aesop

end PresWordEmbedding
end FiniteChains.PresModel
namespace FiniteChains.Comb.TopologicalOrderCover
open CategoryTheory Simplicial Topology
open scoped Classical
section
/-! The reconstructed poset covering has exactly the original covering
space as its actual geometric realization. No connectedness assumption
is needed for this identification. Unverified source. -/

variable {P : Type} [PartialOrder P] {E : Type} [TopologicalSpace E]
  (p : C(E, orderNerveRealization P)) (hp : IsCoveringMap p) (hs : Function.Surjective p)

include hs in
theorem realizedProjection_isCoveringMap : IsCoveringMap (realizedProjection p hp) :=
  (projection_isPosetCover p hp hs).realizationMap_isCoveringMap

include hs in
theorem realizedProjection_vertex_fibre (q : P)
    (x : orderNerveRealization (Cover p hp))
    (hx : realizedProjection p hp x = orderNerveRealizationVertex q) :
    ∃ v : Cover p hp, v.1 = q ∧ x = orderNerveRealizationVertex v := by
  let hf := projection_isPosetCover p hp hs
  obtain ⟨v, hxv⟩ := orderNerveRealizationOpenStar_cover _ x
  have himg : realizedProjection p hp x ∈ orderNerveRealizationOpenStar P v.1 :=
    (orderNerveRealizationMap_mem_openStar_iff _
      _ x v.1).mpr ⟨v, rfl, hxv⟩
  have hvq : v.1 = q := by
    rw [hx] at himg
    by_contra h
    simp  [orderNerveRealizationOpenStar, orderNerveRealizationCoordinates_vertex] at himg
    grind
  refine ⟨v, hvq, hf.realizationMap_injOn_openStar v hxv ?_ ?_⟩
  · simp [orderNerveRealizationOpenStar, orderNerveRealizationCoordinates_vertex]
  · rw [orderNerveRealizationMap_vertex]
    aesop

def realizationHomeomorph : orderNerveRealization (Cover p hp) ≃ₜ E :=
  CoveringComparison.homeomorphOfFibrewise (realizedProjection p hp) p
    (realizedProjection_isCoveringMap p hp hs) hp (realizationComparison p hp)
    (realizationComparison_projection p hp) fun x => by
      obtain ⟨n, s, z, hz⟩ := orderNerveRealizationSimplex_jointly_surjective P x
      have hj := orderNerveRealizationSimplex_joined_vertex s z 0
      rw [hz] at hj
      exact CoveringComparison.fibreMap_bijective_of_joined _ p
        (realizedProjection_isCoveringMap p hp hs) hp _
        _ hj
        (by
          constructor
          · intro x y hxy
            obtain ⟨v, hv, hx⟩ := realizedProjection_vertex_fibre p hp hs (s.obj 0) x.val x.property
            obtain ⟨w, hw, hy⟩ := realizedProjection_vertex_fibre p hp hs (s.obj 0) y.val y.property
            have hpoint  := by
              have h := congrArg Subtype.val hxy
              change realizationComparison p hp x.val = realizationComparison p hp y.val at h
              simpa  [hx, hy, realizationComparison_vertex] using h
            have hvw : v = w := by
              cases v with
              | mk a e =>
                cases w with
                | mk b e' =>
                  dsimp at hv hw
                  have hab  := hv.trans hw.symm
                  clear hv hw
                  subst b
                  refine Sigma.ext rfl ?_
                  exact heq_of_eq (Subtype.ext hpoint)
            grind
          · intro e
            let v : Cover p hp := ⟨(s.obj 0), e⟩
            refine ⟨⟨orderNerveRealizationVertex v, ?_⟩, ?_⟩
            · exact orderNerveRealizationMap_vertex _ _ v
            · apply Subtype.ext
              exact realizationComparison_vertex p hp v)

end
end FiniteChains.Comb.TopologicalOrderCover
section
/-!
Reverse comparison for the actual lifted attaching surface. The six-triangle
subdivision and the interval-lift carrier give an explicit old three-boundary
whenever the normalized last-vertex image of a two-cycle is zero. Equal
boundaries and equal polygon images therefore imply equality modulo genuine
old three-boundaries, with no subdivision-equivalence hypothesis.

Written proof terms; not compiled under the current workflow.
-/

noncomputable section
open scoped Classical
namespace FiniteChains.Davis
open RACG Mirror Comb
variable {P X : Type u} [PartialOrder P] [DecidableEq P]
  [PartialOrder X] (g : P →o X)
  (a : Qpos (cmpRel P) X (nerveAtt g))
  (hc : IsConnected (orderCx (Qpos (cmpRel P) X (nerveAtt g))))

/-- Lift an actual simplex in the surface cover to its barycentric pullback.
The top vertex fixes the sheet and all other vertices remain in that sheet. -/
def surfaceBarycentricToSubdivision
    (σ : NeSpx (cmpRel (AttachingSurfaceCover g a))) : AttachingSurfaceSubdivision g a :=
  ⟨((chainMax σ).1.1,
      barycentricMap (attachingSurfaceProjection g a) (posetPullbackProjection_monotone _ _) σ), by
    change _ =
      qNew  (g (chainMax
        (barycentricMap _
          (posetPullbackProjection_monotone _ _) σ)))
    erw [chainMax_barycentricMap]
    exact (chainMax σ).2⟩

def surfaceBarycentricReverse : NeSpx (cmpRel (AttachingSurfaceCover g a)) →
    QLiftedAttaching a :=
  (surfaceSubdivisionToAttaching g a hc) ∘ (surfaceBarycentricToSubdivision g a)

theorem attachingSurface_nerve_cycle_reflection_homogeneous
    (c : Nerve.Ch (QLiftedAttaching a)) (hinc : c ∈ Nerve.Inc (QLiftedAttaching a))
    (hdegree : Nerve.lengthProjection 3 c = c) (hcycle : Nerve.bdry c = 0)
    (hzero : normalizeOrdChain2 (chain2
      (orderCxMap (attachingToSurfaceCover g a hc)
        (attachingToSurfaceCover_monotone g a hc)) (decodeOrdNerve2 c)) = 0) :
    ∃ b ∈ Nerve.Inc (QLiftedAttaching a),
      Nerve.lengthProjection 4 b = b ∧ Nerve.bdry b = c := by
  obtain ⟨b, hb, hdb⟩ := (by
    have he  :=
      (ordNerveChain2_decode hinc).trans hdegree
    obtain ⟨b, hb⟩ := (by
      let F := attachingToSurfaceCover g a hc
      let hF := attachingToSurfaceCover_monotone g a hc
      let R := surfaceBarycentricReverse g a hc
      let hR := ((surfaceSubdivisionToAttaching_monotone g a hc).comp
          fun σ τ h => ⟨(chainMax_monotone h).1,
              barycentricMap_monotone _ (posetPullbackProjection_monotone _ _) h⟩ : Monotone (surfaceBarycentricReverse g a hc))
      let H := R ∘ barycentricMap F hF
      have hH : Monotone H := hR.comp (barycentricMap_monotone F hF)
      have hle : ∀ σ, H σ ≤ chainMax σ := fun σ => by
        let F := attachingToSurfaceCover g a hc
        let hF := attachingToSurfaceCover_monotone g a hc
        let s := surfaceBarycentricToSubdivision g a (barycentricMap F hF σ)
        have hb : s.1.1 = attachingSurfaceLowerLift g a hc (chainMax σ) := by
          change (chainMax (barycentricMap F hF σ)).1.1 = _
          erw [chainMax_barycentricMap]
          rfl
        have hs : s.1.2 ≤ qAttachingCoverEnd a (chainMax σ) := by
          intro p hp
          obtain ⟨d, hd, he⟩ := (@Finset.mem_image _ P (Classical.decEq P) _ _ _).mp hp
          obtain ⟨e, heσ, hed⟩ := Finset.mem_image.mp hd
          subst d
          erw [← he]
          change chainMax (qAttachingCoverEnd a e) ∈ (qAttachingCoverEnd a (chainMax σ)).1
          exact (qAttachingCoverEnd_monotone g a (le_chainMax σ heσ))
            (chainMax_mem (qAttachingCoverEnd a e))
        have hsold : qOldIncl (att := nerveAtt g) (posQCube s.1.2) ≤
            uOrderEnd (chainMax σ).1 := by
          erw [← Davis.qAttachingCoverEnd_spec a (chainMax σ)]
          exact qOldIncl_monotone ⟨hs, fun _ _ => rfl⟩
        have hlo : s.1.1 ≤ (chainMax σ).1 := by
          erw [hb]
          exact (attachingSurfaceLowerLift_spec g a hc (chainMax σ)).1
        obtain ⟨v, hvlo, hvhi, hvend⟩ := (uOrderEnd_isPosetCover hc).exists_interval_lift hlo
          (qOldIncl (att := nerveAtt g) (posQCube s.1.2))
          (surfaceSubdivision_upper_comparison g a s) hsold
        have hu := surfaceSubdivisionUpperLift_spec g a hc s
        have heq : v = surfaceSubdivisionUpperLift g a hc s :=
          (uOrderEnd_isPosetCover hc).up_inj hvlo hu.1 (hvend.trans hu.2.symm)
        change surfaceSubdivisionUpperLift g a hc s ≤ (chainMax σ).1
        exact heq ▸ hvhi
      let s := barycentricChain2 (decodeOrdNerve2 c)
      have hsc : Comb.bdry2 (orderCx _) s = 0 := by
        erw [barycentricChain2_boundary, ((ordNerveChain2_cycle_iff (decodeOrdNerve2 c)).mp (by simp_all)), map_zero]
      have hnatural : chain2 (orderCxMap H hH) s =
          chain2 (orderCxMap R hR) (barycentricChain2 (chain2 (orderCxMap F hF) (decodeOrdNerve2 c))) := by
        change Finsupp.mapDomain
          ((orderCxMap R hR).onF ∘
            (orderCxMap _ (barycentricMap_monotone F hF)).onF) s = _
        erw [Finsupp.mapDomain_comp]
        erw [show Finsupp.mapDomain
            _ s =
          _ from
            barycentricChain2_natural F hF (decodeOrdNerve2 c)]
        rfl
      have hz : barycentricChain2 (chain2 (orderCxMap F hF) (decodeOrdNerve2 c)) = 0 := by
        erw [barycentricChain2_normalization, hzero, map_zero]
      let l := chain2 (orderCxMap _ chainMax_monotone) s
      let p := ordMapPrism2 H chainMax hH chainMax_monotone hle s
      refine ⟨ordNormalizationHomotopy2 (decodeOrdNerve2 c) - ordNormalizationHomotopy2 l + p, ?_⟩
      erw [map_add, map_sub, ← ordNormalization_cycle_boundary (decodeOrdNerve2 c) ((ordNerveChain2_cycle_iff (decodeOrdNerve2 c)).mp (by simp_all)),
        ← ordNormalization_cycle_boundary l (by
        erw [bdry2_chain2, hsc, map_zero]), (by
        have h := ordMapPrism_cycle H chainMax hH chainMax_monotone hle s hsc
        aesop : ordBoundary3 p = l), (barycentricChain2_lastVertex (decodeOrdNerve2 c))]
      simp : ∃ b : OrdTet (QLiftedAttaching a) →₀ ℤ, ordBoundary3 b = (decodeOrdNerve2 c))
    refine ⟨ordNerveChain3 b, ordNerveChain3_mem_inc b, ?_⟩
    erw [← ordNerveChain2_ordBoundary3, hb, he] : ∃ b ∈ Nerve.Inc (QLiftedAttaching a), Nerve.bdry b = c)
  refine ⟨Nerve.lengthProjection 4 b, Nerve.lengthProjection_mem_inc _ hb,
    Nerve.lengthProjection_idempotent _ _, ?_⟩
  erw [← Nerve.lengthProjection_bdry 3, hdb, hdegree]

/-- Exact homogeneous relative-chain comparison; the boundary itself is
retained, not merely its augmentation or its homology class. -/
theorem attachingSurface_nerve_relative_comparison
    (c d : Nerve.Ch (QLiftedAttaching a))
    (hcinc : c ∈ Nerve.Inc (QLiftedAttaching a))
    (hdinc : d ∈ Nerve.Inc (QLiftedAttaching a))
    (hcdegree : Nerve.lengthProjection 3 c = c)
    (hddegree : Nerve.lengthProjection 3 d = d)
    (hboundary : Nerve.bdry c = Nerve.bdry d)
    (himage : normalizeOrdChain2 (chain2
      (orderCxMap (attachingToSurfaceCover g a hc)
        (attachingToSurfaceCover_monotone g a hc)) (decodeOrdNerve2 c)) =
      normalizeOrdChain2 (chain2
        (orderCxMap (attachingToSurfaceCover g a hc)
          (attachingToSurfaceCover_monotone g a hc)) (decodeOrdNerve2 d))) :
    ∃ b ∈ Nerve.Inc (QLiftedAttaching a),
      Nerve.lengthProjection 4 b = b ∧ c - d = Nerve.bdry b := by
  obtain ⟨b, hb, hdeg, he⟩ := attachingSurface_nerve_cycle_reflection_homogeneous g a hc
    (c - d) (AddSubgroup.sub_mem _ hcinc hdinc)
    (by grind)
    (by grind)
    (by erw [map_sub, map_sub, map_sub, himage, sub_self])
  grind

end FiniteChains.Davis

namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel BlockFamily
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (q : ℕ) [NeZero q] (u : Fin q × Bool → FreeGroup α)

end FiniteChains.Davis.Genus

end
end
section
/-! The constructed two-chain comparison from the genuine capped tree cover. -/
namespace FiniteChains.Comb
variable {X Y : Complex2.{u}}
end FiniteChains.Comb

namespace FiniteChains.Davis.Genus
open RACG Mirror Comb
open scoped Classical
variable (q : ℕ) [NeZero q]

abbrev rootedFullCover := uCover (orderCx (QCube (cmpRel (GenusVertex q))))
  ((markedSpineToFullCube q).onV (markedSpineTree q).root)
abbrev cappedTreeCover := SpanningTree.treeCover (cappedSpineTree q)
  (relSub (cappedSpinePresentation q)) (by
    intro f
    rw [cappedSpineTree_rel]
    exact rel_mem_relSub _ f)

def rootedOldFace (g : PresGroup (cappedSpinePresentation q))
    (f : (markedSpineCx q).F) : (rootedFullCover q).F :=
  ⟨(rootedCappedFullVertex q g ((markedSpineCx q).base f),
    (markedSpineToFullCube q).onF f), by
      rw [rootedCappedFullVertex_end, (markedSpineToFullCube q).base_onF]⟩

def rootedCoverChain1 :
    ((cappedTreeCover q).E →₀ ℤ) →ₗ[ℤ] ((rootedFullCover q).E →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (fun ge => rootedCappedFullEdge q ge.1 ge.2)

def rootedBaseCapFilling (x : Fin q × Bool) : (rootedFullCover q).F →₀ ℤ :=
  fullCubeCoverCapChain q x
    (SpanningTree.mappedTreeReference (markedSpineTree q) (markedSpineToFullCube q)
      (markedSpineBase q))
    (SpanningTree.mappedTreeReference_end _ _ _)

def rootedCapFilling (g : PresGroup (cappedSpinePresentation q))
    (x : Fin q × Bool) : (rootedFullCover q).F →₀ ℤ :=
  (univDeck _ ((markedSpineToFullCube q).onV (markedSpineTree q).root)).faceChains
    (cappedPresentationToFullCube q g) (rootedBaseCapFilling q x)

def rootedFaceComparison (gf : (cappedTreeCover q).F) :
    (rootedFullCover q).F →₀ ℤ :=
  match gf.2 with
  | .inl f => Finsupp.single (rootedOldFace q gf.1 f) 1
  | .inr x => rootedCapFilling q gf.1 x

def rootedCoverChain2 :
    ((cappedTreeCover q).F →₀ ℤ) →ₗ[ℤ] ((rootedFullCover q).F →₀ ℤ) :=
  Finsupp.linearCombination ℤ (rootedFaceComparison q)

/-- The constructed comparison commutes with the boundary on every actual cover two-chain. -/
theorem rootedCoverChain2_boundary (c : (cappedTreeCover q).F →₀ ℤ) :
    Comb.bdry2 _ (rootedCoverChain2 q c) = rootedCoverChain1 q (Comb.bdry2 _ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => grind
  | single gf n =>
      have hb : Comb.bdry2 _ (rootedFaceComparison q gf) =
          rootedCoverChain1 q (Comb.bdry2 _ (Finsupp.single gf 1)) := by
        obtain ⟨g, f | x⟩ := gf
        · exact (by
          rw [bdry2_single, one_smul, bdry2_single, one_smul]
          change pathChain (uLiftPath ((orderCx _).att
            ((markedSpineToFullCube q).onF f))
            (rootedCappedFullVertex q g _)) =
              Finsupp.mapDomain (fun ge => rootedCappedFullEdge q ge.1 ge.2)
                (pathChain (SpanningTree.liftK (cappedSpineTree q)
                  (relSub _) ((markedSpineCx q).att f) g))
          rw [(markedSpineToFullCube q).att_onF]
          have hp := rootedCapped_liftPath q g ((markedSpineCx q).att_isLoop f)
          simp  [mapPath] at hp
          rw [← hp]
          exact Comb.pathChain_map (X := cappedTreeCover q) (Y := rootedFullCover q)
            (fun ge => rootedCappedFullEdge q ge.1 ge.2) _ : Comb.bdry2 _ (Finsupp.single (rootedOldFace q g f) 1) =
      rootedCoverChain1 q (Comb.bdry2 _ (Finsupp.single (g, Sum.inl f) 1)))
        · exact (by
          have ht := (univDeck _ _).transport_filling
            (cappedPresentationToFullCube q g) (rootedBaseCapFilling q x) _ (fullCubeCoverCapChain_boundary q x
            _ _)
          change Comb.bdry2 _ (rootedCapFilling q g x) = pathChain
            ((uLiftPath _
              _).map
              (fun Eb => (deckE _ Eb.1, Eb.2))) at ht
          rw [← (uLiftPath_deckV _
            _
            _ _
            (by rw [SpanningTree.mappedTreeReference_end]
                exact isPath_mapPath _ (markedSpineLoop q x).2))] at ht
          rw [ht, bdry2_single, one_smul]
          change pathChain (uLiftPath _
            (rootedCappedFullVertex q g _)) =
              _
          rw [← rootedCapped_liftPath q g (markedSpineLoop q x).2]
          exact Comb.pathChain_map (X := cappedTreeCover q) (Y := rootedFullCover q)
            (fun ge => rootedCappedFullEdge q ge.1 ge.2) _ : Comb.bdry2 _ (rootedCapFilling q g x) =
      rootedCoverChain1 q (Comb.bdry2 _ (Finsupp.single (g, Sum.inr x) 1)))
      simp_all [rootedCoverChain2]

end FiniteChains.Davis.Genus

end
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb
open scoped Classical
/-! The exact deck-forgetting formula for the constructed capped-cover comparison. -/
variable (q : ℕ) [NeZero q]

def rootedAugmentedFace : (cappedSpineCx q).F →
    (orderCx (QCube (cmpRel (GenusVertex q)))).F →₀ ℤ
  | .inl f => Finsupp.single ((markedSpineToFullCube q).onF f) 1
  | .inr x => hurewicz _ ((markedSpineToFullCube q).onV (markedSpineTree q).root)
      (rootedBaseCapFilling q x)

def rootedAugmentedChain2 :
    ((cappedSpineCx q).F →₀ ℤ) →ₗ[ℤ]
      ((orderCx (QCube (cmpRel (GenusVertex q)))).F →₀ ℤ) :=
  Finsupp.linearCombination ℤ (rootedAugmentedFace q)

/-- The constructed full comparison commutes with forgetting the actual deck coordinate. -/
theorem rootedCoverChain2_hurewicz (c : (cappedTreeCover q).F →₀ ℤ) :
    hurewicz _ ((markedSpineToFullCube q).onV (markedSpineTree q).root)
      (rootedCoverChain2 q c) = rootedAugmentedChain2 q (Finsupp.mapDomain Prod.snd c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
      erw [map_add, map_add, hc, hd, Finsupp.mapDomain_add, map_add]
  | single gf n =>
      erw [Finsupp.linearCombination_single, map_smul,
        Finsupp.mapDomain_single, Finsupp.linearCombination_single]
      congr 1
      obtain ⟨g, f | x⟩ := gf
      · change Finsupp.mapDomain _
          (Finsupp.single _ 1) =
          _
        aesop
      · exact hurewicz_deck_faceChains _ _ _

/-- The augmented comparison of a genuine capped-cover cycle is an actual three-boundary. -/
theorem rootedAugmentedCycle_boundary3 (c : (cappedTreeCover q).F →₀ ℤ)
    (hc : Comb.bdry2 (cappedTreeCover q) c = 0) :
    ∃ y : OrdTet (QCube (cmpRel (GenusVertex q))) →₀ ℤ,
      ordBoundary3 y = rootedAugmentedChain2 q (Finsupp.mapDomain Prod.snd c) := by
  obtain ⟨z, hz⟩ := (by
    apply exists_universal_bdry3_of_cycle_qCube
    grind [rootedCoverChain2_boundary] : ∃ y : UOrdTet (QCube (cmpRel (GenusVertex q)))
        ((markedSpineToFullCube q).onV (markedSpineTree q).root) →₀ ℤ,
      uOrdBoundary3 y = rootedCoverChain2 q c)
  refine ⟨Finsupp.mapDomain (fun t => t.1.2) z, ?_⟩
  erw [← hurewicz_uOrdBoundary3, hz, rootedCoverChain2_hurewicz]

end FiniteChains.Davis.Genus
section
end
