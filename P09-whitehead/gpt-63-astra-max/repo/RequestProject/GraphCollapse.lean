module

public import RequestProject.GraphWords

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical

namespace FiniteChains.ClassicalGraphModel

section

open RelativeAttachment

section

open scoped unitInterval Topology

section
variable {V J : Type} [TopologicalSpace V] (r : BoundaryFamily J (Fin 1 → ℝ) → V)

section
variable (root : V)
  (Q : ∀ a : V, Path ((old r (boundaryFamilyInclusion J (Fin 1 → ℝ))) a) ((old r (boundaryFamilyInclusion J (Fin 1 → ℝ))) root))
  (hQ : ∀ j : J,
    Q (graphSrc r j) = (graphEdgePath r j).trans (Q (graphTgt r j)) ∨
    Q (graphTgt r j) = (graphEdgePath r j).symm.trans (Q (graphSrc r j)))

/-! Cellwise contraction of an arbitrary disk graph from compatible vertex
paths. Compactness is used only for the homotopy time parameter. -/

include hQ in
theorem graphEdgeContraction_exists j : ∃ H : C(I × I, (DiskAttachment r)),
    (∀ s, H (0, s) = graphEdgePath r j s) ∧
    (∀ s, H (1, s) = (old r (boundaryFamilyInclusion J (Fin 1 → ℝ))) root) ∧
    (∀ t, H (t, 0) = Q (graphSrc r j) t) ∧
    (∀ t, H (t, 1) = Q (graphTgt r j) t) := by
  rcases hQ j with hj | hj
  · let H := (Path.tailContraction (graphEdgePath r j).symm (Q (graphTgt r j))).comp
      ⟨fun ts : I × I => (ts.1, unitInterval.symm ts.2),
        continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)⟩
    refine ⟨H, ?_, ?_, ?_, ?_⟩
    · intro s
      change Path.tailContraction _ _ (0, unitInterval.symm s) = _
      simp only [Path.tailContraction_zero, Path.symm_apply, Function.comp_apply,
        unitInterval.symm_symm]
    · intro s
      exact Path.tailContraction_one ..
    · intro t
      change Path.tailContraction _ _ (t, unitInterval.symm 0) = _
      rw [unitInterval.symm_zero, Path.tailContraction_right, Path.symm_symm, ← hj]
    · intro t
      change Path.tailContraction _ _ (t, unitInterval.symm 1) = _
      rw [unitInterval.symm_one, Path.tailContraction_left]
  · refine ⟨Path.tailContraction (graphEdgePath r j) (Q (graphSrc r j)),
      Path.tailContraction_zero _ _, Path.tailContraction_one _ _,
      Path.tailContraction_left _ _, ?_⟩
    intro t
    rw [Path.tailContraction_right, ← hj]

def graphEdgeContraction j :=
  Classical.choose (graphEdgeContraction_exists r root Q hQ j)

theorem graphEdgeContraction_spec j :
    (∀ s, graphEdgeContraction r root Q hQ j (0, s) = graphEdgePath r j s) ∧
    (∀ s, graphEdgeContraction r root Q hQ j (1, s) = (old r (boundaryFamilyInclusion J (Fin 1 → ℝ))) root) ∧
    (∀ t, graphEdgeContraction r root Q hQ j (t, 0) = Q (graphSrc r j) t) ∧
    (∀ t, graphEdgeContraction r root Q hQ j (t, 1) = Q (graphTgt r j) t) :=
  Classical.choose_spec (graphEdgeContraction_exists r root Q hQ j)

variable [DiscreteTopology V]

def graphVertexContraction :=
  (⟨fun a => (Q a).toContinuousMap, continuous_of_discreteTopology⟩ : C(V, C(I, (DiskAttachment r)))).uncurry.comp
    ⟨Prod.swap, continuous_swap⟩

def graphDiskContraction (j : J) : C(I × ClosedUnitBall (Fin 1 → ℝ), (DiskAttachment r)) :=
  (graphEdgeContraction r root Q hQ j).comp
    ⟨fun td => (td.1, graphDiskHomeomorph.symm td.2),
      continuous_fst.prodMk (graphDiskHomeomorph.symm.continuous.comp continuous_snd)⟩

def graphDiskFamilyContraction :=
  let F : C(DiskFamily J (Fin 1 → ℝ), C(I, (DiskAttachment r))) := {
    toFun := fun d => ((graphDiskContraction r root Q hQ d.1).comp
      ⟨Prod.swap, continuous_swap⟩).curry d.2
    continuous_toFun := continuous_sigma fun j =>
      ((graphDiskContraction r root Q hQ j).comp ⟨Prod.swap, continuous_swap⟩).curry.continuous }
  F.uncurry.comp ⟨Prod.swap, continuous_swap⟩

theorem graphContraction_compatible t a :
    graphVertexContraction r root Q (t, r a) =
      graphDiskFamilyContraction r root Q hQ (t, boundaryFamilyInclusion J _ a) := by
  rcases a with ⟨j, a⟩
  rcases graphBoundary_cases a with rfl | rfl
  · change Q (graphSrc r j) t =
      graphEdgeContraction r root Q hQ j
        (t, graphDiskHomeomorph.symm (unitBoundaryInclusion _ graphBoundaryNeg))
    simpa using ((graphEdgeContraction_spec r root Q hQ j).2.2.1 t).symm
  · change Q (graphTgt r j) t =
      graphEdgeContraction r root Q hQ j
        (t, graphDiskHomeomorph.symm (unitBoundaryInclusion _ graphBoundaryPos))
    simpa using ((graphEdgeContraction_spec r root Q hQ j).2.2.2 t).symm

/-- Compatible vertex paths and edge recursions contract the actual quotient
topology of the graph. Neither the vertex set nor the edge set is finite. -/
def graphContraction : ContinuousMap.Homotopy (ContinuousMap.id (DiskAttachment r))
    (ContinuousMap.const (DiskAttachment r) ((old r (boundaryFamilyInclusion J (Fin 1 → ℝ))) root)) where
  toContinuousMap := attachmentHomotopyPasting r (boundaryFamilyInclusion J _)
    (graphVertexContraction r root Q) (graphDiskFamilyContraction r root Q hQ)
    (graphContraction_compatible r root Q hQ)
  map_zero_left z := by
    obtain ⟨w, rfl⟩ := quotientMap_surjective r (boundaryFamilyInclusion J _) z
    cases w with
    | inl a => exact (Q a).source
    | inr d =>
        change attachmentHomotopyPasting r (boundaryFamilyInclusion J (Fin 1 → ℝ))
          (graphVertexContraction r root Q) (graphDiskFamilyContraction r root Q hQ)
          (graphContraction_compatible r root Q hQ)
          (0, cell r (boundaryFamilyInclusion J (Fin 1 → ℝ)) d) = _
        rw [attachmentHomotopyPasting_cell]
        erw [(graphEdgeContraction_spec r root Q hQ d.1).1]
        change cell r (boundaryFamilyInclusion J (Fin 1 → ℝ))
          ⟨d.1, graphDiskHomeomorph (graphDiskHomeomorph.symm d.2)⟩ = _
        exact congrArg (fun x : ClosedUnitBall (Fin 1 → ℝ) =>
          cell r (boundaryFamilyInclusion J (Fin 1 → ℝ)) ⟨d.1, x⟩)
          (graphDiskHomeomorph.apply_symm_apply d.2)
  map_one_left z := by
    obtain ⟨w, rfl⟩ := quotientMap_surjective r (boundaryFamilyInclusion J _) z
    cases w with
    | inl a => exact (Q a).target
    | inr d =>
        change attachmentHomotopyPasting r (boundaryFamilyInclusion J (Fin 1 → ℝ))
          (graphVertexContraction r root Q) (graphDiskFamilyContraction r root Q hQ)
          (graphContraction_compatible r root Q hQ)
          (1, cell r (boundaryFamilyInclusion J (Fin 1 → ℝ)) d) = _
        rw [attachmentHomotopyPasting_cell]
        exact (graphEdgeContraction_spec r root Q hQ d.1).2.1 _

end

variable (T : Comb.SpanningTree (graphCx r))

/-! A genuine continuous contraction of the disk realization of an arbitrary
spanning tree. Only each vertex's natural-number height is finite. -/

def treeAttaching : BoundaryFamily {j : J // T.isTree j} (Fin 1 → ℝ) → V :=
  fun a => r ⟨a.1.val, a.2⟩

abbrev TreeSpace := DiskAttachment (treeAttaching r T)

def treeVertex a :=
  old (treeAttaching r T) (boundaryFamilyInclusion {j : J // T.isTree j} _) a

def treeUpPath a ha :=
  (graphGermPath (treeAttaching r T)
    (⟨(T.up a ha).1, T.isTree_up ha⟩, (T.up a ha).2)).cast
      (congrArg (treeVertex r T) (T.up_src a ha).symm) rfl

/-- Follow the finitely many chosen parent edges to the root. -/
def treeRootPath a :=
  if ha : a = T.root then
    (Path.refl (treeVertex r T T.root)).cast (congrArg (treeVertex r T) ha) rfl
  else (treeUpPath r T a ha).trans (treeRootPath (T.parent a ha))
  termination_by T.ht a
  decreasing_by
    have h := T.ht_parent ha
    omega

theorem treeRootPath_of_ne {a : V} ha :
    treeRootPath r T a = (treeUpPath r T a ha).trans (treeRootPath r T (T.parent a ha)) := by
  rw [treeRootPath, dif_neg]

/-- Every retained edge is a chosen parent edge, so the actual vertex paths
have precisely the compatibility used by the cellwise contraction. -/
theorem treeRootPath_edge j :
    treeRootPath r T (graphSrc (treeAttaching r T) j) =
      (graphEdgePath (treeAttaching r T) j).trans
        (treeRootPath r T (graphTgt (treeAttaching r T) j)) ∨
    treeRootPath r T (graphTgt (treeAttaching r T) j) =
      (graphEdgePath (treeAttaching r T) j).symm.trans
        (treeRootPath r T (graphSrc (treeAttaching r T) j)) := by
  obtain ⟨a, ha, he⟩ := (T.isTree_iff j.val).mp j.property
  cases hb : (T.up a ha).2 with
  | false =>
      have hg : T.up a ha = (j.val, false) := Prod.ext he hb
      have ha' : a = graphTgt (treeAttaching r T) j := by
        simpa [hg, Comb.germSrc_false, graphTgt, graphCx, treeAttaching] using (T.up_src a ha).symm
      have hp : T.parent a ha = graphSrc (treeAttaching r T) j := by
        simp only [Comb.SpanningTree.parent, hg, Comb.germTgt_false]
        rfl
      right
      apply Path.ext
      funext t
      have h := congrArg (fun p => p t) (treeRootPath_of_ne r T ha)
      have hu : ∀ s, treeUpPath r T a ha s = (graphEdgePath (treeAttaching r T) j).symm s := by
        intro s
        change graphGermPath (treeAttaching r T)
          (⟨(T.up a ha).1, T.isTree_up ha⟩, (T.up a ha).2) s = _
        have hpair :
            (⟨(T.up a ha).1, T.isTree_up ha⟩, (T.up a ha).2) = (j, false) := by
          apply Prod.ext
          · exact Subtype.ext he
          · exact hb
        exact congrArg
          (fun g : {j : J // T.isTree j} × Bool => graphGermPath (treeAttaching r T) g s)
          hpair
      calc
        treeRootPath r T (graphTgt (treeAttaching r T) j) t = treeRootPath r T a t :=
          congrArg (fun v => treeRootPath r T v t) ha'.symm
        _ = ((treeUpPath r T a ha).trans (treeRootPath r T (T.parent a ha))) t := h
        _ = _ := by
          simp only [Path.trans_apply]
          split_ifs
          · exact hu _
          · exact congrArg (fun v => treeRootPath r T v _) hp
  | true =>
      have hg : T.up a ha = (j.val, true) := Prod.ext he hb
      have ha' : a = graphSrc (treeAttaching r T) j := by
        simpa [hg, Comb.germSrc_true, graphSrc, graphCx, treeAttaching] using (T.up_src a ha).symm
      have hp : T.parent a ha = graphTgt (treeAttaching r T) j := by
        simp only [Comb.SpanningTree.parent, hg, Comb.germTgt_true]
        rfl
      left
      apply Path.ext
      funext t
      have h := congrArg (fun p => p t) (treeRootPath_of_ne r T ha)
      have hu : ∀ s, treeUpPath r T a ha s = graphEdgePath (treeAttaching r T) j s := by
        intro s
        change graphGermPath (treeAttaching r T)
          (⟨(T.up a ha).1, T.isTree_up ha⟩, (T.up a ha).2) s = _
        have hpair :
            (⟨(T.up a ha).1, T.isTree_up ha⟩, (T.up a ha).2) = (j, true) := by
          apply Prod.ext
          · exact Subtype.ext he
          · exact hb
        exact congrArg
          (fun g : {j : J // T.isTree j} × Bool => graphGermPath (treeAttaching r T) g s)
          hpair
      calc
        treeRootPath r T (graphSrc (treeAttaching r T) j) t = treeRootPath r T a t :=
          congrArg (fun v => treeRootPath r T v t) ha'.symm
        _ = ((treeUpPath r T a ha).trans (treeRootPath r T (T.parent a ha))) t := h
        _ = _ := by
          simp only [Path.trans_apply]
          split_ifs
          · exact hu _
          · exact congrArg (fun v => treeRootPath r T v _) hp

variable [DiscreteTopology V]

/-- The actual spanning-tree disk attachment is contracted to its literal
old root vertex. The entire tree may have arbitrarily many edges. -/
def treeContraction :=
  graphContraction (treeAttaching r T) T.root (treeRootPath r T) (treeRootPath_edge r T)

/-- The same specified collapse, with the universe-polymorphic singleton. -/
def treeHomotopyEquivPUnit : ContinuousMap.HomotopyEquiv (TreeSpace r T) PUnit where
  toFun := ContinuousMap.const _ PUnit.unit
  invFun := ContinuousMap.const _ (treeVertex r T T.root)
  left_inv := ⟨(treeContraction r T).symm⟩
  right_inv := by
    have he : (ContinuousMap.const PUnit PUnit.unit) = ContinuousMap.id PUnit := by
      ext x
    change ContinuousMap.Homotopic (ContinuousMap.const PUnit PUnit.unit) (ContinuousMap.id PUnit)
    rw [he]

end

/-! Collapse an actual arbitrary spanning tree in a disk graph. The forward
map collapses all vertices and tree disks, and retains every other disk
with its original interval parameter. -/

def roseAttaching A : C(BoundaryFamily A (Fin 1 → ℝ), PUnit) :=
  ContinuousMap.const _ PUnit.unit

abbrev Rose A := DiskAttachment (roseAttaching A)

def roseVertex A :=
  old (roseAttaching A) (boundaryFamilyInclusion A _) PUnit.unit

variable {V J : Type} [TopologicalSpace V] [DiscreteTopology V]
  (r : BoundaryFamily J (Fin 1 → ℝ) → V) (hr : Continuous r) (T : Comb.SpanningTree (graphCx r))

def nonTreeAttaching : C(BoundaryFamily {j : J // ¬T.isTree j} (Fin 1 → ℝ), TreeSpace r T) :=
  ⟨partitionRestAttaching r T.isTree, partitionRestAttaching_continuous r T.isTree hr⟩

/-- The concrete graph-to-rose equivalence. Its only combinatorial input is
the genuine spanning tree, whose contraction is constructed above. -/
def graphRoseHomotopyEquiv :=
  (diskAttachmentPartitionHomeomorph r T.isTree).toHomotopyEquiv.trans
    (diskAttachmentBaseChangeHomotopyEquiv (nonTreeAttaching r hr T) (treeHomotopyEquivPUnit r T))

@[simp] theorem graphRoseHomotopyEquiv_old v :
    graphRoseHomotopyEquiv r hr T (old r (boundaryFamilyInclusion J _) v) =
      roseVertex {j : J // ¬T.isTree j} := rfl

@[simp] theorem graphRoseHomotopyEquiv_treeCell
    (d : DiskFamily {j : J // T.isTree j} (Fin 1 → ℝ)) :
    graphRoseHomotopyEquiv r hr T
      (cell r (boundaryFamilyInclusion J _) ⟨d.1.val, d.2⟩) =
      roseVertex {j : J // ¬T.isTree j} := by
  change diskAttachmentBaseChangeHomotopyEquiv (nonTreeAttaching r hr T)
      (treeHomotopyEquivPUnit r T)
      (partitionRegroup r T.isTree (cell r (boundaryFamilyInclusion J _) ⟨d.1.val, d.2⟩)) = _
  rw [partitionRegroup_firstCell]
  exact diskAttachmentBaseChangeHomotopyEquiv_old (nonTreeAttaching r hr T)
    (treeHomotopyEquivPUnit r T)
    (cell (partitionFirstAttaching r T.isTree)
      (boundaryFamilyInclusion {j : J // T.isTree j} (Fin 1 → ℝ)) d)

@[simp] theorem graphRoseHomotopyEquiv_nonTreeCell
    d :
    graphRoseHomotopyEquiv r hr T
      (cell r (boundaryFamilyInclusion J _) ⟨d.1.val, d.2⟩) =
      cell (roseAttaching {j : J // ¬T.isTree j})
        (boundaryFamilyInclusion {j : J // ¬T.isTree j} _) d := by
  change diskAttachmentBaseChangeHomotopyEquiv (nonTreeAttaching r hr T)
      (treeHomotopyEquivPUnit r T)
      (partitionRegroup r T.isTree (cell r (boundaryFamilyInclusion J _) ⟨d.1.val, d.2⟩)) = _
  rw [partitionRegroup_restCell]
  exact diskAttachmentBaseChangeHomotopyEquiv_cell (nonTreeAttaching r hr T)
    (treeHomotopyEquivPUnit r T) d

theorem graphRoseHomotopyEquiv_treePath (j : {j : J // T.isTree j}) t :
    graphRoseHomotopyEquiv r hr T (graphEdgePath r j.val t) =
      roseVertex {j : J // ¬T.isTree j} :=
  graphRoseHomotopyEquiv_treeCell r hr T ⟨j, graphDiskHomeomorph t⟩

end

variable {V W J K : Type} [TopologicalSpace V] [TopologicalSpace W] [DiscreteTopology V]
  [DiscreteTopology W] (r : BoundaryFamily J (Fin 1 → ℝ) → V) (hr : Continuous r)
  (s : BoundaryFamily K (Fin 1 → ℝ) → W) (hs : Continuous s) (T : Comb.SpanningTree (graphCx r))
  (U : Comb.SpanningTree (graphCx s)) (h : Comb.Hom (graphCx r) (graphCx s))
  (ht : ∀ j, U.isTree (h.onE j) ↔ T.isTree j)

/-! Compatible spanning trees give an actual commuting graph-to-rose
square. -/

def graphNonTreeMap : {j : J // ¬T.isTree j} → {k : K // ¬U.isTree k} :=
  fun j => ⟨h.onE j.val, fun hu => j.property ((ht j.val).mp hu)⟩

def graphRoseCombinatorialMap :
    Comb.Hom (graphCx (roseAttaching {j : J // ¬T.isTree j}))
      (graphCx (roseAttaching {k : K // ¬U.isTree k})) where
  onV := id
  onE := graphNonTreeMap r s T U h ht
  onF := Empty.elim
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF f := Empty.elim f
  att_onF f := Empty.elim f

def graphRoseMap :=
  diskFamilyMap (roseAttaching _) (roseAttaching _) (ContinuousMap.id PUnit)
    (graphNonTreeMap r s T U h ht) fun _ _ => rfl

theorem graphRoseHomotopyEquiv_natural f
    (hv : ∀ v, f (old r (boundaryFamilyInclusion J _) v) =
      old s (boundaryFamilyInclusion K _) (h.onV v))
    (he : ∀ j x, f (cell r (boundaryFamilyInclusion J _) ⟨j, x⟩) =
      cell s (boundaryFamilyInclusion K _) ⟨h.onE j, x⟩) :
    (graphRoseMap r s T U h ht).comp (graphRoseHomotopyEquiv r hr T).toFun =
      (graphRoseHomotopyEquiv s hs U).toFun.comp f := by
  apply hom_ext r (boundaryFamilyInclusion J (Fin 1 → ℝ))
  · intro v
    change graphRoseMap r s T U h ht (graphRoseHomotopyEquiv r hr T (old _ _ v)) =
      graphRoseHomotopyEquiv s hs U (f (old _ _ v))
    rw [graphRoseHomotopyEquiv_old, hv]
    change _ = graphRoseHomotopyEquiv s hs U (old s _ (h.onV v))
    rw [graphRoseHomotopyEquiv_old]
    rfl
  · rintro ⟨j, x⟩
    change graphRoseMap r s T U h ht (graphRoseHomotopyEquiv r hr T (cell _ _ ⟨j, x⟩)) =
      graphRoseHomotopyEquiv s hs U (f (cell _ _ ⟨j, x⟩))
    rw [he]
    by_cases hj : T.isTree j
    · have hk := (ht j).mpr hj
      rw [graphRoseHomotopyEquiv_treeCell r hr T ⟨⟨j, hj⟩, x⟩,
        graphRoseHomotopyEquiv_treeCell s hs U ⟨⟨h.onE j, hk⟩, x⟩]
      rfl
    · have hk := fun hk => hj ((ht j).mp hk)
      rw [graphRoseHomotopyEquiv_nonTreeCell r hr T ⟨⟨j, hj⟩, x⟩,
        graphRoseHomotopyEquiv_nonTreeCell s hs U ⟨⟨h.onE j, hk⟩, x⟩]
      exact diskFamilyMap_cell (roseAttaching _) (roseAttaching _) (ContinuousMap.id PUnit)
        (graphNonTreeMap r s T U h ht) (fun _ _ => rfl) ⟨j, hj⟩ x

end

section

open RelativeAttachment ContinuousEdgeWords
open scoped unitInterval
variable {V J : Type} [TopologicalSpace V] [DiscreteTopology V]
  (r : BoundaryFamily J (Fin 1 → ℝ) → V) (hr : Continuous r) (T : Comb.SpanningTree (graphCx r))

/-! The exact finite word read by collapsing a spanning tree. -/

def treeLetters : List (J × Bool) → List ({j : J // ¬T.isTree j} × Bool)
  | [] => []
  | g :: l => if h : T.isTree g.1 then treeLetters l
      else (⟨g.1, h⟩, g.2) :: treeLetters l

section

omit [TopologicalSpace V] [DiscreteTopology V]

theorem treeLetters_append l m :
    treeLetters r T (l ++ m) = treeLetters r T l ++ treeLetters r T m := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    by_cases h : T.isTree g.1 <;> simp_all [treeLetters, dite_true, dite_false]

theorem treeLetters_revPath l :
    treeLetters r T (Comb.revPath (X := graphCx r) l) =
      Comb.revPath (X := graphCx (roseAttaching {j : J // ¬T.isTree j})) (treeLetters r T l) := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [Comb.revPath_cons]
    rw [treeLetters_append, ih]
    by_cases h : T.isTree g.1 <;> simp_all [treeLetters, Comb.revGerm, dite_true, dite_false, Comb.revPath]

theorem treeLetters_mk l :
    FreeGroup.mk (treeLetters r T l) = Comb.SpanningTree.pathWord T l := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    by_cases h : T.isTree g.1
    · rw [treeLetters, dif_pos h, Comb.SpanningTree.pathWord_cons,
        Comb.SpanningTree.germWord_of_isTree T h, one_mul, ih]
    · rw [treeLetters, dif_neg, Comb.SpanningTree.pathWord_cons]
      change FreeGroup.mk ([(⟨g.1, h⟩, g.2)] ++ treeLetters r T l) = _
      rw [← FreeGroup.mul_mk, ih]
      congr 1
      cases g with
      | mk j o => cases o <;> simp only [Comb.SpanningTree.germWord, dif_neg h] <;> rfl

end

theorem rose_word_isPath {A : Type} l :
    Comb.IsPath (graphCx (roseAttaching A)).src (graphCx (roseAttaching A)).tgt l
      PUnit.unit PUnit.unit := by
  induction l <;> aesop

def treeRoseWordPath l :=
  realize _ _ (old (roseAttaching _) _) (graphEdgePath (roseAttaching _))
    (treeLetters r T l) (rose_word_isPath _)

def collapsedWordPath l {a b : V}
    hl :=
  ((realize _ _ (old r _) (graphEdgePath r) l hl).map
    (graphRoseHomotopyEquiv r hr T).continuous).cast
      (graphRoseHomotopyEquiv_old r hr T a).symm
      (graphRoseHomotopyEquiv_old r hr T b).symm

def collapsedGermPath g :=
  ((graphGermPath r g).map (graphRoseHomotopyEquiv r hr T).continuous).cast
    (graphRoseHomotopyEquiv_old r hr T _).symm
    (graphRoseHomotopyEquiv_old r hr T _).symm

theorem collapsedGermPath_tree g (h : T.isTree g.1) :
    collapsedGermPath r hr T g = Path.refl _ := by
  apply Path.ext
  funext t
  cases g with
  | mk j o =>
    cases o <;> exact graphRoseHomotopyEquiv_treePath r hr T ⟨j, h⟩ _

theorem collapsedGermPath_nonTree g h :
    collapsedGermPath r hr T g =
      germPath (graphSrc (roseAttaching _)) (graphTgt (roseAttaching _))
        (old (roseAttaching _) _) (graphEdgePath (roseAttaching _)) (⟨g.1, h⟩, g.2) := by
  apply Path.ext
  funext t
  cases g with
  | mk j o =>
    cases o <;> exact graphRoseHomotopyEquiv_nonTreeCell r hr T ⟨⟨j, h⟩, graphDiskHomeomorph _⟩

theorem collapsedWordPath_cons g l {a b : V}
    (hl : Comb.IsPath (graphSrc r) (graphTgt r) (g :: l) a b) :
    collapsedWordPath r hr T (g :: l) hl =
      (collapsedGermPath r hr T g).trans (collapsedWordPath r hr T l hl.2) := by
  apply Path.ext
  funext t
  simp only [collapsedWordPath, collapsedGermPath, realize, Path.cast_coe,
    Path.map_coe, Function.comp_apply, Path.trans_apply]
  split_ifs
  · cases g with | mk j o => cases o <;> rfl
  · rfl

theorem collapsedWordPath_homotopic_treeWord (l : List (J × Bool)) {a b : V}
    (hl : Comb.IsPath (graphSrc r) (graphTgt r) l a b) :
    (collapsedWordPath r hr T l hl).Homotopic (treeRoseWordPath r T l) := by
  induction l generalizing a with
  | nil => exact Path.Homotopic.refl _
  | cons g l ih =>
    rw [collapsedWordPath_cons]
    by_cases hg : T.isTree g.1
    · rw [collapsedGermPath_tree r hr T g hg]
      have ht : treeRoseWordPath r T (g :: l) = treeRoseWordPath r T l := by
        simp only [treeRoseWordPath, treeLetters, dif_pos hg]
      rw [ht]
      exact ((Path.Homotopic.refl _).hcomp (ih hl.2)).trans (Path.Homotopic.refl_trans _)
    · rw [collapsedGermPath_nonTree r hr T g hg]
      have ht : treeRoseWordPath r T (g :: l) =
          (germPath (graphSrc (roseAttaching _)) (graphTgt (roseAttaching _))
            (old (roseAttaching _) _) (graphEdgePath (roseAttaching _))
              (⟨g.1, hg⟩, g.2)).trans (treeRoseWordPath r T l) := by
        simp only [treeRoseWordPath, treeLetters, dif_neg hg, realize]
        rfl
      rw [ht]
      exact (Path.Homotopic.refl _).hcomp (ih hl.2)

end

open RelativeAttachment

section

open scoped unitInterval
variable {V J : Type} [TopologicalSpace V] [DiscreteTopology V]
  (r : BoundaryFamily J (Fin 1 → ℝ) → V) (hr : Continuous r) (T : Comb.SpanningTree (graphCx r))

/-! Collapsing the graph's spanning tree changes the actual boundary
map to the word obtained by deleting tree letters. -/

def BoundaryWords.eraseTree (W : BoundaryWords r) :
    BoundaryWords (roseAttaching {j : J // ¬T.isTree j}) where
  vertex := fun _ => PUnit.unit
  word s := treeLetters r T (W.word s)
  isPath _ := rose_word_isPath _

section

omit [TopologicalSpace V] [DiscreteTopology V]

theorem BoundaryWords.eraseTree_loopWord (W : BoundaryWords r) :
    (W.eraseTree r T).loopWord = treeLetters r T W.loopWord := by
  simp [BoundaryWords.loopWord, BoundaryWords.eraseTree, treeLetters_append, treeLetters_revPath]

theorem BoundaryWords.eraseTree_mk (W : BoundaryWords r) :
    FreeGroup.mk (W.eraseTree r T).loopWord = Comb.SpanningTree.pathWord T W.loopWord := by
  rw [W.eraseTree_loopWord, treeLetters_mk]

end

theorem BoundaryWords.collapse_homotopic_eraseTree (W : BoundaryWords r) :
    ((graphRoseHomotopyEquiv r hr T).toFun.comp W.boundaryMap).Homotopic
      (W.eraseTree r T).boundaryMap := by
  let W' := W.eraseTree r T
  let H s := Classical.choice
    (collapsedWordPath_homotopic_treeWord r hr T (W.word s) (W.isPath s))
  have hend : ∀ s t u, u = 0 ∨ u = 1 →
      H s (t, u) = roseVertex {j : J // ¬T.isTree j} := by
    intro s t u hu
    rcases hu with rfl | rfl
    · exact (H s).source t
    · exact (H s).target t
  let G := squareBoundaryHomotopyPasting (fun s => (H s).toHomotopy.toContinuousMap)
    (fun _ _ => roseVertex {j : J // ¬T.isTree j}) hend
  let HG : ((graphRoseHomotopyEquiv r hr T).toFun.comp W.squareMap).Homotopy W'.squareMap := {
    toContinuousMap := G
    map_zero_left := by
      intro z
      obtain ⟨⟨s, u⟩, rfl⟩ := squareSideQuotient_surjective z
      change squareBoundaryHomotopyPasting _ _ hend (0, squareSideMap s u) = _
      rw [squareBoundaryHomotopyPasting_side]
      change H s (0, u) = graphRoseHomotopyEquiv r hr T (W.squareMap (squareSideMap s u))
      rw [(H s).apply_zero, W.squareMap_side]
      rfl
    map_one_left := by
      intro z
      obtain ⟨⟨s, u⟩, rfl⟩ := squareSideQuotient_surjective z
      change squareBoundaryHomotopyPasting _ _ hend (1, squareSideMap s u) = _
      rw [squareBoundaryHomotopyPasting_side]
      erw [(H s).apply_one, W'.squareMap_side]
      rfl }
  exact ⟨HG.compContinuousMap unitBoundarySquareHomeomorph.toContinuousMap⟩

end

variable {V W J K : Type} (r : BoundaryFamily J (Fin 1 → ℝ) → V)
  (s : BoundaryFamily K (Fin 1 → ℝ) → W) (T : Comb.SpanningTree (graphCx r))
  (U : Comb.SpanningTree (graphCx s)) (h : Comb.Hom (graphCx r) (graphCx s))
  (ht : ∀ j, U.isTree (h.onE j) ↔ T.isTree j)

/-! Tree deletion commutes literally with compatible graph inclusions. -/

theorem treeLetters_map l :
    treeLetters s U (Comb.mapPath h l) =
      (treeLetters r T l).map fun g => (graphNonTreeMap r s T U h ht g.1, g.2) := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    change treeLetters s U ((h.onE g.1, g.2) :: Comb.mapPath h l) = _
    by_cases hg : T.isTree g.1
    · simp_all [treeLetters]
    · have hu := fun hu => hg ((ht g.1).mp hu)
      simp only [treeLetters, dif_neg hg, dif_neg hu, List.map_cons]
      rw [ih]
      rfl

theorem BoundaryWords.eraseTree_natural (b : BoundaryWords r) :
    (b.map h).eraseTree s U =
      (b.eraseTree r T).map (graphRoseCombinatorialMap r s T U h ht) := by
  have hw :=
    fun i => treeLetters_map r s T U h ht (b.word i)
  have extWords (x y : BoundaryWords (roseAttaching {k : K // ¬U.isTree k}))
      (hv : x.vertex = y.vertex) (hw : x.word = y.word) : x = y := by
    cases x <;> simp_all
  apply extWords
  · rfl
  · exact funext hw

theorem BoundaryWords.eraseTree_loop_natural (b : BoundaryWords r) :
    ((b.map h).eraseTree s U).loopWord =
      (b.eraseTree r T).loopWord.map
        fun g => (graphNonTreeMap r s T U h ht g.1, g.2) := by
  rw [BoundaryWords.eraseTree_natural]
  exact BoundaryWords.loopWord_map (graphRoseCombinatorialMap r s T U h ht) (b.eraseTree r T)

end FiniteChains.ClassicalGraphModel

namespace FiniteChains.ClassicalCW

open scoped unitInterval ContinuousMap
open Set Topology
open ClassicalSkeletonAttachment RelativeAttachment ClassicalGraphModel
variable (K : Whitehead.TwoComplex)

/-! A genuine homotopy equivalence from the given original two-dimensional
CW complex to a rose with word disks. -/

def originalGraphRoot :=
  zeroCellPoint (pointVertex (Classical.choice (inferInstance : Nonempty K)))

def originalGraphTree :=
  Classical.choose (originalGraph_exists_spanningTree K (originalGraphRoot K))

abbrev OriginalRoseGen :=
  {j : RelCWComplex.cell Set.univ 1 // ¬(originalGraphTree K).isTree j}

abbrev OriginalRoseRel := RelCWComplex.cell (Set.univ : Set K) 2

def originalOneSkeletonRoseEquiv : OneSkeleton K ≃ₕ Rose (OriginalRoseGen K) := by
  letI := zeroSkeleton_discrete (X := K)
  exact (skeletonAsDiskAttachment Set.univ 1).toHomotopyEquiv.trans
    (graphRoseHomotopyEquiv (originalGraphAttaching K)
      (originalGraphAttaching K).continuous (originalGraphTree K))

def originalTopSkeletonHomeomorph : K ≃ₜ SkeletonCarrier (Set.univ : Set K) 3 where
  toFun x := ⟨x, twoComplex_mem_skeleton_three K x⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun := continuous_id.subtype_mk _
  continuous_invFun := continuous_subtype_val

/-- Literal original characteristic disks, prior to any graph collapse. -/
def originalAsDiskAttachment :=
  (originalTopSkeletonHomeomorph K).trans
    (skeletonAsDiskAttachment Set.univ 2)

def originalRoseAttaching :=
  (originalOneSkeletonRoseEquiv K).toFun.comp (skeletonAttachingMap Set.univ 2)

def originalRoseDiskEquiv :=
  (originalAsDiskAttachment K).toHomotopyEquiv.trans
    (diskAttachmentBaseChangeHomotopyEquiv (skeletonAttachingMap Set.univ 2)
      (originalOneSkeletonRoseEquiv K))

theorem originalRoseWords_exists j :
    ∃ W : BoundaryWords (roseAttaching (OriginalRoseGen K)),
      ((originalRoseAttaching K).comp
        ⟨fun a => ⟨j, a⟩, by
          exact continuous_sigmaMk («σ» := fun _ : OriginalRoseRel K => UnitBoundary (Fin 2 → ℝ)) (i := j)⟩).Homotopic W.boundaryMap :=
  boundaryMap_homotopic_boundaryWords (roseAttaching (OriginalRoseGen K))
    (roseAttaching (OriginalRoseGen K)).continuous _

def originalRoseWords j :=
  Classical.choose (originalRoseWords_exists K j)

theorem originalRoseWords_spec j :
    ((originalRoseAttaching K).comp
      ⟨fun a => ⟨j, a⟩, by
          exact continuous_sigmaMk («σ» := fun _ : OriginalRoseRel K => UnitBoundary (Fin 2 → ℝ)) (i := j)⟩).Homotopic
      (originalRoseWords K j).boundaryMap :=
  Classical.choose_spec (originalRoseWords_exists K j)

def originalRoseWordAttaching :
    C(BoundaryFamily (OriginalRoseRel K) (Fin 2 → ℝ), Rose (OriginalRoseGen K)) :=
  ⟨fun a => (originalRoseWords K a.1).boundaryMap a.2,
    continuous_sigma fun j => (originalRoseWords K j).boundaryMap.continuous⟩

/-- The cellwise homotopies are jointly continuous for arbitrary disk
families, using their disjoint union topology. -/
def originalRoseAttachingHomotopy :
    (originalRoseAttaching K).Homotopy (originalRoseWordAttaching K) := by
  let H j := Classical.choice (originalRoseWords_spec K j)
  let F : C(BoundaryFamily (OriginalRoseRel K) (Fin 2 → ℝ), C(I, Rose (OriginalRoseGen K))) :=
    ⟨fun a => ((H a.1).toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry a.2,
      continuous_sigma fun j =>
        ((H j).toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry.continuous⟩
  exact {
    toContinuousMap := F.uncurry.comp ⟨Prod.swap, continuous_swap⟩
    map_zero_left := fun a => (H a.1).apply_zero a.2
    map_one_left := fun a => (H a.1).apply_one a.2 }

abbrev OriginalWordDiskModel := DiskAttachment (originalRoseWordAttaching K)

/-- This is an actual homotopy equivalence with the given original K.
The endpoint is a rose plus one genuine normed disk per original two-cell. -/
def originalWordDiskHomotopyEquiv :=
  (originalRoseDiskEquiv K).trans
    (diskAttachingHomotopyEquiv (originalRoseAttaching K) (originalRoseWordAttaching K)
      (originalRoseAttachingHomotopy K))

def originalRelatorWords j :=
  (originalRoseWords K j).loopWord

def originalRelators j :=
  FreeGroup.mk (originalRelatorWords K j)

theorem originalRoseGen_finite (hK : Whitehead.FiniteCells K) : Finite (OriginalRoseGen K) := by
  letI : Finite (Σ n, RelCWComplex.cell (Set.univ : Set K) n) := hK
  letI : Finite (RelCWComplex.cell (Set.univ : Set K) 1) :=
    Finite.of_injective (Sigma.mk 1) fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2
  infer_instance

theorem originalRoseRel_finite (hK : Whitehead.FiniteCells K) : Finite (OriginalRoseRel K) := by
  letI : Finite (Σ n, RelCWComplex.cell (Set.univ : Set K) n) := hK
  exact Finite.of_injective (Sigma.mk 2) fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2

end FiniteChains.ClassicalCW
