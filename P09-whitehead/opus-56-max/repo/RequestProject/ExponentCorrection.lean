module

public import RequestProject.HomeomorphContinuousMap
public import RequestProject.HomotopyEquivCancellation
public import RequestProject.TopologicalSingular.MathlibComparison

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w x
namespace FiniteChains.ClassicalGraphModel
open RelativeAttachment
open scoped unitInterval Topology Classical
/-! The literal one-dimensional disk attachment and its oriented graph.
The interval parametrization uses the original sup-norm characteristic disks. -/

theorem finOne_norm (x : Fin 1 → ℝ) : ‖x‖ = |x 0| := by
  simp [norm]

def graphBoundaryNeg : UnitBoundary (Fin 1 → ℝ) :=
  ⟨fun _ => -1, by simp⟩

def graphBoundaryPos : UnitBoundary (Fin 1 → ℝ) :=
  ⟨fun _ => 1, by simp⟩

theorem graphBoundary_cases (a : UnitBoundary (Fin 1 → ℝ)) :
    a = graphBoundaryNeg ∨ a = graphBoundaryPos := by
  have ha  := (finOne_norm a.val).symm.trans a.property
  by_cases h : 0 ≤ a.val 0
  · right
    apply Subtype.ext
    funext i
    rw [show i = 0 from Subsingleton.elim _ _]
    grind [graphBoundaryPos]
  · left
    have hn : a.val 0 = -1 := by
      grind
    apply Subtype.ext
    funext i
    rwa [show i = 0 from Subsingleton.elim _ _]

def graphDiskHomeomorph : I ≃ₜ ClosedUnitBall (Fin 1 → ℝ) where
  toFun s := ⟨fun _ => 2 * (s : ℝ) - 1, by
    rw [pi_norm_const, Real.norm_eq_abs]
    grind⟩
  invFun d := ⟨(d.val 0 + 1) / 2, by
    grind [finOne_norm]⟩
  left_inv s := by
    simp
  right_inv d := by
    apply Subtype.ext
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (((continuous_apply 0).comp continuous_subtype_val).add continuous_const).div_const 2

@[simp] theorem graphDiskHomeomorph_zero :
    graphDiskHomeomorph 0 = unitBoundaryInclusion (Fin 1 → ℝ) graphBoundaryNeg := by
  simp [graphDiskHomeomorph, graphBoundaryNeg, unitBoundaryInclusion]

@[simp] theorem graphDiskHomeomorph_one :
    graphDiskHomeomorph 1 = unitBoundaryInclusion (Fin 1 → ℝ) graphBoundaryPos := by
  apply Subtype.ext
  norm_num [graphDiskHomeomorph, graphBoundaryPos, unitBoundaryInclusion]

@[simp] theorem graphDiskHomeomorph_symm_neg :
    graphDiskHomeomorph.symm (unitBoundaryInclusion (Fin 1 → ℝ) graphBoundaryNeg) = 0 := by
  rw [← graphDiskHomeomorph_zero, graphDiskHomeomorph.symm_apply_apply]

@[simp] theorem graphDiskHomeomorph_symm_pos :
    graphDiskHomeomorph.symm (unitBoundaryInclusion (Fin 1 → ℝ) graphBoundaryPos) = 1 := by
  rw [← graphDiskHomeomorph_one, graphDiskHomeomorph.symm_apply_apply]

variable {V J : Type} [TopologicalSpace V]
  (r : BoundaryFamily J (Fin 1 → ℝ) → V)

def graphSrc (j : J) : V := r ⟨j, graphBoundaryNeg⟩
def graphTgt (j : J) : V := r ⟨j, graphBoundaryPos⟩

def graphCx : Comb.Complex2 where
  V := V
  E := J
  F := Empty
  src := graphSrc r
  tgt := graphTgt r
  base := Empty.elim
  att := Empty.elim
  att_isLoop f := Empty.elim f

def graphEdgePath (j : J) :
    Path (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)) (graphSrc r j))
      (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)) (graphTgt r j)) where
  toFun s := cell r (boundaryFamilyInclusion J (Fin 1 → ℝ)) ⟨j, graphDiskHomeomorph s⟩
  continuous_toFun := (cell_continuous r _).comp
    (continuous_sigmaMk.comp graphDiskHomeomorph.continuous)
  source' := by
    rw [graphDiskHomeomorph_zero]
    exact cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J _).injective
      ⟨j, graphBoundaryNeg⟩
  target' := by
    rw [graphDiskHomeomorph_one]
    exact cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J _).injective
      ⟨j, graphBoundaryPos⟩

def graphGermPath (g : J × Bool) :
    Path (old r (boundaryFamilyInclusion J (Fin 1 → ℝ))
      (Comb.germSrc (graphSrc r) (graphTgt r) g))
      (old r (boundaryFamilyInclusion J (Fin 1 → ℝ))
        (Comb.germTgt (graphSrc r) (graphTgt r) g)) := by
  rcases g with ⟨j, b⟩
  cases b
  · exact (graphEdgePath r j).symm
  · exact graphEdgePath r j

end FiniteChains.ClassicalGraphModel
namespace FiniteChains.ClassicalGraphModel
open RelativeAttachment
open scoped unitInterval Topology Classical
section
/-! Cellwise contraction of an arbitrary disk graph from compatible vertex
paths. Compactness is used only for the homotopy time parameter. -/

variable {V J : Type} [TopologicalSpace V]
  (r : BoundaryFamily J (Fin 1 → ℝ) → V) (root : V)

variable (Q : ∀ a : V, Path ((old r (boundaryFamilyInclusion J (Fin 1 → ℝ))) a) ((old r (boundaryFamilyInclusion J (Fin 1 → ℝ))) root))
  (hQ : ∀ j : J,
    Q (graphSrc r j) = (graphEdgePath r j).trans (Q (graphTgt r j)) ∨
    Q (graphTgt r j) = (graphEdgePath r j).symm.trans (Q (graphSrc r j)))

include hQ in
theorem graphEdgeContraction_exists (j : J) : ∃ H : C(I × I, (DiskAttachment r)),
    (∀ s, H (0, s) = graphEdgePath r j s) ∧
    (∀ s, H (1, s) = (old r (boundaryFamilyInclusion J (Fin 1 → ℝ))) root) ∧
    (∀ t, H (t, 0) = Q (graphSrc r j) t) ∧
    (∀ t, H (t, 1) = Q (graphTgt r j) t) := by
  rcases hQ j with hj | hj
  · let H := (Path.tailContraction (graphEdgePath r j).symm (Q _)).comp
      ⟨_,
        continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)⟩
    refine ⟨H, ?_, ?_, ?_, ?_⟩
    all_goals aesop
  · refine ⟨_,
      Path.tailContraction_zero _ _, Path.tailContraction_one _ _,
      Path.tailContraction_left _ _, ?_⟩
    simp_all

def graphEdgeContraction (j : J) : C(I × I, (DiskAttachment r)) :=
  Classical.choose (graphEdgeContraction_exists r root Q hQ j)

theorem graphEdgeContraction_spec (j : J) :
    (∀ s, graphEdgeContraction r root Q hQ j (0, s) = graphEdgePath r j s) ∧
    (∀ s, graphEdgeContraction r root Q hQ j (1, s) = (old r (boundaryFamilyInclusion J (Fin 1 → ℝ))) root) ∧
    (∀ t, graphEdgeContraction r root Q hQ j (t, 0) = Q (graphSrc r j) t) ∧
    (∀ t, graphEdgeContraction r root Q hQ j (t, 1) = Q (graphTgt r j) t) :=
  Classical.choose_spec (graphEdgeContraction_exists r root Q hQ j)

variable [DiscreteTopology V]

def graphVertexContraction : C(I × V, (DiskAttachment r)) :=
  (⟨fun a => (Q a).toContinuousMap, continuous_of_discreteTopology⟩ : C(V, C(I, (DiskAttachment r)))).uncurry.comp
    ⟨Prod.swap, continuous_swap⟩

def graphDiskContraction (j : J) : C(I × ClosedUnitBall (Fin 1 → ℝ), (DiskAttachment r)) :=
  (graphEdgeContraction r root Q hQ j).comp
    ⟨fun td => (td.1, graphDiskHomeomorph.symm td.2),
      continuous_fst.prodMk (graphDiskHomeomorph.symm.continuous.comp continuous_snd)⟩

def graphDiskFamilyContraction : C(I × DiskFamily J (Fin 1 → ℝ), (DiskAttachment r)) :=
  let F : C(DiskFamily J (Fin 1 → ℝ), C(I, (DiskAttachment r))) := {
    toFun := fun d => ((graphDiskContraction r root Q hQ d.1).comp
      ⟨Prod.swap, continuous_swap⟩).curry d.2
    continuous_toFun := continuous_sigma (fun j =>
      ((graphDiskContraction r root Q hQ j).comp ⟨Prod.swap, continuous_swap⟩).curry.continuous) }
  F.uncurry.comp ⟨Prod.swap, continuous_swap⟩

theorem graphContraction_compatible (t : I) (a : BoundaryFamily J (Fin 1 → ℝ)) :
    graphVertexContraction r root Q (t, r a) =
      graphDiskFamilyContraction r root Q hQ (t, boundaryFamilyInclusion J _ a) := by
  rcases a with ⟨j, a⟩
  rcases graphBoundary_cases a with rfl | rfl
  · change Q (graphSrc r j) t =
      graphEdgeContraction r root Q hQ j
        (t, graphDiskHomeomorph.symm (unitBoundaryInclusion _ graphBoundaryNeg))
    simp [graphEdgeContraction_spec]
  · change Q (graphTgt r j) t =
      graphEdgeContraction r root Q hQ j
        (t, graphDiskHomeomorph.symm (unitBoundaryInclusion _ graphBoundaryPos))
    simp [graphEdgeContraction_spec]

/-- Compatible vertex paths and edge recursions contract the actual quotient
topology of the graph. Neither the vertex set nor the edge set is finite. -/
def graphContraction : ContinuousMap.Homotopy (ContinuousMap.id (DiskAttachment r))
    (ContinuousMap.const (DiskAttachment r) ((old r (boundaryFamilyInclusion J (Fin 1 → ℝ))) root)) where
  toContinuousMap := attachmentHomotopyPasting r (boundaryFamilyInclusion J _)
    (graphVertexContraction r root Q) (graphDiskFamilyContraction r root Q hQ)
    (graphContraction_compatible r root Q hQ)
  map_zero_left z := by
    obtain ⟨w, rfl⟩ := quotientMap_surjective r _ z
    cases w with
    | inl a => exact (Q a).source
    | inr d =>
        change attachmentHomotopyPasting r _
          _ _
          _
          (0, cell r _ d) = _
        rw [attachmentHomotopyPasting_cell]
        change graphEdgeContraction r root Q hQ d.1 (0, graphDiskHomeomorph.symm d.2) = _
        rw [(graphEdgeContraction_spec r root Q hQ d.1).1]
        change cell r (boundaryFamilyInclusion J _)
          ⟨d.1, _⟩ = _
        apply congrArg <;> simp
  map_one_left z := by
    obtain ⟨w, rfl⟩ := quotientMap_surjective r _ z
    cases w with
    | inl a => exact (Q a).target
    | inr d =>
        change attachmentHomotopyPasting r _
          _ _
          _
          (1, cell r _ d) = _
        rw [attachmentHomotopyPasting_cell]
        exact (graphEdgeContraction_spec r root Q hQ d.1).2.1 _

@[simp] theorem graphContraction_old (t : I) (a : V) :
    graphContraction r root Q hQ (t, (old r (boundaryFamilyInclusion J (Fin 1 → ℝ))) a) = Q a t := rfl

end
/-! A genuine continuous contraction of the disk realization of an arbitrary
spanning tree. Only each vertex's natural-number height is finite. -/

variable {V J : Type} [TopologicalSpace V]
  (r : BoundaryFamily J (Fin 1 → ℝ) → V) (T : Comb.SpanningTree (graphCx r))

def treeAttaching : BoundaryFamily {j : J // T.isTree j} (Fin 1 → ℝ) → V :=
  fun a => r ⟨a.1.val, a.2⟩

abbrev TreeSpace := DiskAttachment (treeAttaching r T)

def treeVertex (a : V) : TreeSpace r T :=
  old (treeAttaching r T) (boundaryFamilyInclusion {j : J // T.isTree j} _) a

def treeUpPath (a : V) (ha : a ≠ T.root) :
    Path (treeVertex r T a) (treeVertex r T (T.parent a ha)) :=
  (graphGermPath (treeAttaching r T)
    (⟨(T.up a ha).1, T.isTree_up ha⟩, (T.up a ha).2)).cast
      (congrArg (treeVertex r T) (T.up_src a ha).symm) rfl

/-- Follow the finitely many chosen parent edges to the root. -/
def treeRootPath (a : V) : Path (treeVertex r T a) (treeVertex r T T.root) :=
  if ha : a = T.root then
    (Path.refl (treeVertex r T T.root)).cast (congrArg (treeVertex r T) ha) rfl
  else (treeUpPath r T a ha).trans (treeRootPath (T.parent a ha))
  termination_by T.ht a
  decreasing_by
    have h := T.ht_parent ha
    omega

@[simp] theorem treeRootPath_root :
    treeRootPath r T T.root = Path.refl (treeVertex r T T.root) := by
  simp [treeRootPath]

theorem treeRootPath_of_ne {a : V} (ha : a ≠ T.root) :
    treeRootPath r T a = (treeUpPath r T a ha).trans (treeRootPath r T (T.parent a ha)) := by
  grind [treeRootPath]

variable [DiscreteTopology V]

/-- The actual spanning-tree disk attachment is contracted to its literal
old root vertex. The entire tree may have arbitrarily many edges. -/
def treeContraction : ContinuousMap.Homotopy (ContinuousMap.id (TreeSpace r T))
    (ContinuousMap.const (TreeSpace r T) (treeVertex r T T.root)) :=
  graphContraction (treeAttaching r T) T.root (treeRootPath r T) fun j => by
    obtain ⟨a, ha, he⟩ := (T.isTree_iff j.val).mp j.property
    cases hb : (T.up a ha).2 with
    | false =>
        have hg : T.up a ha = (j.val, false) := Prod.ext he hb
        right
        apply Path.ext
        funext t
        calc
          _ = _ :=
            congrArg (fun v => treeRootPath r T v t) (by
          simpa [hg, graphTgt, graphCx, treeAttaching] using (T.up_src a ha).symm : a = graphTgt (treeAttaching r T) j).symm
          _ = _ := (congrArg (fun p => p t) (treeRootPath_of_ne r T ha))
          _ = _ := by
            simp only [Path.trans_apply]
            split_ifs
            · exact (by
          intro s
          exact congrArg
            (fun g  => graphGermPath _ g s)
            (by
            all_goals grind : (⟨(T.up a ha).1, T.isTree_up ha⟩, (T.up a ha).2) = (j, false)) : ∀ s, treeUpPath r T a ha s = (graphEdgePath (treeAttaching r T) j).symm s) _
            · exact congrArg (fun v => treeRootPath r T v _) (by
          simp  [Comb.SpanningTree.parent, hg]
          rfl)
    | true =>
        have hg : T.up a ha = (j.val, true) := Prod.ext he hb
        left
        apply Path.ext
        funext t
        calc
          _ = _ :=
            congrArg (fun v => treeRootPath r T v t) (by
          simpa [hg, graphSrc, graphCx, treeAttaching] using (T.up_src a ha).symm : a = graphSrc (treeAttaching r T) j).symm
          _ = _ := (congrArg (fun p => p t) (treeRootPath_of_ne r T ha))
          _ = _ := by
            simp only [Path.trans_apply]
            split_ifs
            · exact (by
          intro s
          exact congrArg
            (fun g  => graphGermPath _ g s)
            (by
            all_goals grind : (⟨(T.up a ha).1, T.isTree_up ha⟩, (T.up a ha).2) = (j, true)) : ∀ s, treeUpPath r T a ha s = graphEdgePath (treeAttaching r T) j s) _
            · exact congrArg (fun v => treeRootPath r T v _) (by
          simp  [Comb.SpanningTree.parent, hg]
          rfl)

@[simp] theorem treeContraction_vertex (t : I) (a : V) :
    treeContraction r T (t, treeVertex r T a) = treeRootPath r T a t := rfl

@[simp] theorem treeContraction_root (t : I) :
    treeContraction r T (t, treeVertex r T T.root) = treeVertex r T T.root := by
  simp

/-- The same specified collapse, with the universe-polymorphic singleton. -/
def treeHomotopyEquivPUnit : ContinuousMap.HomotopyEquiv (TreeSpace r T) PUnit where
  toFun := ContinuousMap.const _ PUnit.unit
  invFun := ContinuousMap.const _ (treeVertex r T T.root)
  left_inv := ⟨(treeContraction r T).symm⟩
  right_inv := by
    rfl

end FiniteChains.ClassicalGraphModel
namespace FiniteChains.ContinuousEdgeWords
open Set
open scoped Classical unitInterval
/-! Actual continuous realizations of finite oriented edge words. The open
cover criterion retains a finite word, not merely a replacement continuous
path. Pending Lean verification. -/

variable {V E X : Type} [TopologicalSpace X]
  (src tgt : E → V) (v : V → X) (edge : ∀ e, Path (v (src e)) (v (tgt e)))

def germPath (g : E × Bool) : Path (v (Comb.germSrc src tgt g))
    (v (Comb.germTgt src tgt g)) :=
  match g with
  | (e, true) => edge e
  | (e, false) => (edge e).symm

/-- Read a genuinely composable finite list as a continuous path. -/
def realize : (l : List (E × Bool)) → {a b : V} →
    Comb.IsPath src tgt l a b → Path (v a) (v b)
  | [], a, _, h => (Path.refl (v a)).cast rfl (congrArg v h.symm)
  | g :: l, _, _, h =>
      ((germPath src tgt v edge g).cast (congrArg v h.1) rfl).trans
        (realize l h.2)

@[simp] theorem realize_nil (a : V) : realize src tgt v edge [] (a := a) rfl = Path.refl (v a) := rfl

theorem realize_append (l m : List (E × Bool)) {a b c : V}
    (hl : Comb.IsPath src tgt l a b) (hm : Comb.IsPath src tgt m b c) :
    Path.Homotopic
      ((realize src tgt v edge l hl).trans (realize src tgt v edge m hm))
      (realize src tgt v edge (l ++ m) (hl.append hm)) := by
  induction l generalizing a with
  | nil =>
    subst b
    exact Path.Homotopic.refl_trans _
  | cons g l ih =>
    exact (Path.Homotopic.trans_assoc _ _ _).trans
      ((Path.Homotopic.refl _).hcomp (ih hl.2))

def IsWord {a b : V} (p : Path (v a) (v b)) : Prop :=
  ∃ l : List (E × Bool), ∃ hl : Comb.IsPath src tgt l a b,
    Path.Homotopic p (realize src tgt v edge l hl)

variable {src tgt v edge} in
theorem IsWord.trans {a b c : V} {p : Path (v a) (v b)} {q : Path (v b) (v c)}
    (hp : IsWord src tgt v edge p) (hq : IsWord src tgt v edge q) :
    IsWord src tgt v edge (p.trans q) := by
  obtain ⟨l, hl, hpl⟩ := hp
  obtain ⟨m, hm, hqm⟩ := hq
  exact ⟨l ++ m, hl.append hm,
    (hpl.hcomp hqm).trans (realize_append src tgt v edge l m hl hm)⟩

variable {src tgt v edge} in
theorem IsWord.of_homotopic {a b : V} {p q : Path (v a) (v b)}
    (hq : IsWord src tgt v edge q) (hpq : Path.Homotopic p q) :
    IsWord src tgt v edge p := by
  obtain ⟨l, hl, hq⟩ := hq
  exact ⟨l, hl, hpq.trans hq⟩

/-- An open-cover subdivision yields a finite edge word. Local connectors
may move subdivision points to vertices; no finiteness of the graph is used. -/
theorem isWord_of_open_cover {ι : Type} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : Set.univ ⊆ ⋃ i, U i)
    (a : X → V) (C : ∀ x, Path x (v (a x)))
    (hlocal : ∀ i {x y : X} (p : Path x y), Set.range p ⊆ U i →
      IsWord src tgt v edge (((C x).symm.trans p).trans (C y)))
    {x y : X} (p : Path x y) :
    IsWord src tgt v edge (((C x).symm.trans p).trans (C y)) :=
  OpenCoverPaths.path_induction U hU (fun x => Set.mem_iUnion.1 (hcover (Set.mem_univ x)))
    (fun {x y} p => IsWord src tgt v edge (((C x).symm.trans p).trans (C y)))
    (fun _ _ hp hq => (hp.trans hq).of_homotopic (OpenCoverPaths.conjugate_trans ..).symm)
    (fun h hp => hp.of_homotopic (((Path.Homotopic.refl _).hcomp h.symm).hcomp (.refl _)))
    (fun p ⟨i, hi⟩ => hlocal i p hi) p

end FiniteChains.ContinuousEdgeWords
namespace FiniteChains.RelativeAttachment
open Topology
open scoped unitInterval Classical
/-! The four closed sides give an actual compact quotient presentation
of the square boundary. Maps and homotopies on the sides descend whenever
their values agree at the corners. -/

abbrev SquareSide := Fin 2 × Bool
abbrev SquareBoundary := (Cube.boundary (Fin 2) : Set (Fin 2 → I))

def boolEndpoint (b : Bool) : I := if b then 1 else 0

theorem boolEndpoint_injective : Function.Injective boolEndpoint := by
  simp [boolEndpoint]

theorem boolEndpoint_zero_or_one (b : Bool) : boolEndpoint b = 0 ∨ boolEndpoint b = 1 := by
  simp [boolEndpoint]

def squareSideMap (s : SquareSide) : C(I, SquareBoundary) where
  toFun t := ⟨Whitehead.squareEdge s.1 (boolEndpoint s.2) t, s.1, by
    all_goals simp [Whitehead.squareEdge, boolEndpoint]⟩
  continuous_toFun := (Whitehead.squareEdge_continuous _ _).subtype_mk _

def squareSideQuotient : C((Σ _ : SquareSide, I), SquareBoundary) :=
  ⟨fun st => squareSideMap st.1 st.2, continuous_sigma (fun s => (squareSideMap s).continuous)⟩

theorem squareSideQuotient_surjective : Function.Surjective squareSideQuotient := by
  intro x
  obtain ⟨i, hi⟩ := x.property
  rcases hi with hi | hi
  · refine ⟨⟨(i, false), x.val (if i = 0 then 1 else 0)⟩, ?_⟩
    apply Subtype.ext
    funext j
    fin_cases i <;> fin_cases j <;> simp_all [squareSideQuotient, squareSideMap,
      Whitehead.squareEdge, boolEndpoint]
  · refine ⟨⟨(i, true), x.val (if i = 0 then 1 else 0)⟩, ?_⟩
    apply Subtype.ext
    funext j
    fin_cases i <;> fin_cases j <;> simp_all [squareSideQuotient, squareSideMap,
      Whitehead.squareEdge, boolEndpoint]

/-- Two different sides meet only at their prescribed endpoints. -/
theorem squareSideMap_fiber {s r : SquareSide} {t u : I}
    (h : squareSideMap s t = squareSideMap r u) :
    (s = r ∧ t = u) ∨ (t = boolEndpoint r.2 ∧ u = boolEndpoint s.2) := by
  have hv : Whitehead.squareEdge s.1 _ t =
      Whitehead.squareEdge r.1 _ u := congrArg Subtype.val h
  by_cases hi : s.1 = r.1
  · have hs  := Prod.ext hi (boolEndpoint_injective (by
      have he := congrFun hv s.1
      simp_all [Whitehead.squareEdge]))
    have ht : t = u := by
      have he := congrFun hv (if s.1 = 0 then 1 else 0)
      grind [Whitehead.squareEdge]
    grind
  · refine Or.inr ⟨?_, ?_⟩
    · have he := congrFun hv r.1
      grind [Whitehead.squareEdge]
    · have he := congrFun hv s.1
      simp_all [Whitehead.squareEdge]

variable {X : Type} [TopologicalSpace X]

def squareBoundaryDesc (f : C((Σ _ : SquareSide, I), X))
    (hf : ∀ a b, squareSideQuotient a = squareSideQuotient b → f a = f b) :
    C(SquareBoundary, X) where
  toFun x := f (Function.surjInv squareSideQuotient_surjective x)
  continuous_toFun := by
    apply (squareSideQuotient.continuous.isClosedMap.isQuotientMap
        squareSideQuotient.continuous squareSideQuotient_surjective).continuous_iff.mpr
    rw [(by
      funext a
      exact hf _ a (Function.surjInv_eq squareSideQuotient_surjective _) : _ ∘
        squareSideQuotient = f)]
    exact f.continuous

@[simp] theorem squareBoundaryDesc_side (f : C((Σ _ : SquareSide, I), X))
    (hf : ∀ a b, squareSideQuotient a = squareSideQuotient b → f a = f b)
    (s : SquareSide) (t : I) :
    squareBoundaryDesc f hf (squareSideMap s t) = f ⟨s, t⟩ :=
  hf _ _ (Function.surjInv_eq squareSideQuotient_surjective _)

def squareBoundaryPasting (f : SquareSide → C(I, X))
    (V : SquareBoundary → X)
    (hV : ∀ s t, t = 0 ∨ t = 1 → f s t = V (squareSideMap s t)) :
    C(SquareBoundary, X) := by
  let F : C((Σ _ : SquareSide, I), X) :=
    ⟨fun st => f st.1 st.2, continuous_sigma (fun s => (f s).continuous)⟩
  apply squareBoundaryDesc F
  rintro ⟨s, t⟩ ⟨r, u⟩ he
  change f s t = f r u
  rcases squareSideMap_fiber he with ⟨rfl, rfl⟩ | ⟨ht, hu⟩
  · rfl
  · rw [hV s t (by simp_all [boolEndpoint_zero_or_one]),
      hV r u (by simp_all [boolEndpoint_zero_or_one])]
    exact congrArg V he

@[simp] theorem squareBoundaryPasting_side (f : SquareSide → C(I, X))
    (V : SquareBoundary → X)
    (hV : ∀ s t, t = 0 ∨ t = 1 → f s t = V (squareSideMap s t))
    (s : SquareSide) (t : I) :
    squareBoundaryPasting f V hV (squareSideMap s t) = f s t := by
  unfold squareBoundaryPasting
  simp

/-- Jointly continuous side homotopies paste to a jointly continuous
boundary homotopy. Only corner values of `V` are used, so no continuity
of a chosen family of vertex paths over the whole boundary is required. -/
def squareBoundaryHomotopyPasting (H : SquareSide → C(I × I, X))
    (V : I → SquareBoundary → X)
    (hV : ∀ s τ t, t = 0 ∨ t = 1 → H s (τ, t) = V τ (squareSideMap s t)) :
    C(I × SquareBoundary, X) := by
  let F : C((Σ _ : SquareSide, I), C(I, X)) :=
    ⟨fun st => ((H st.1).comp ⟨Prod.swap, continuous_swap⟩).curry st.2,
      continuous_sigma (fun s => ((H s).comp ⟨Prod.swap, continuous_swap⟩).curry.continuous)⟩
  have hF : ∀ a b, squareSideQuotient a = squareSideQuotient b → F a = F b := by
    rintro ⟨s, t⟩ ⟨r, u⟩ he
    ext τ
    change H s (τ, t) = H r (τ, u)
    rcases squareSideMap_fiber he with ⟨rfl, rfl⟩ | ⟨ht, hu⟩
    · rfl
    · rw [hV s τ t (by simp_all [boolEndpoint_zero_or_one]),
        hV r τ u (by simp_all [boolEndpoint_zero_or_one])]
      exact congrArg _ he
  exact (squareBoundaryDesc F hF).uncurry.comp ⟨Prod.swap, continuous_swap⟩

@[simp] theorem squareBoundaryHomotopyPasting_side
    (H : SquareSide → C(I × I, X)) (V : I → SquareBoundary → X)
    (hV : ∀ s τ t, t = 0 ∨ t = 1 → H s (τ, t) = V τ (squareSideMap s t))
    (s : SquareSide) (τ t : I) :
    squareBoundaryHomotopyPasting H V hV (τ, squareSideMap s t) = H s (τ, t) := by
  dsimp  [squareBoundaryHomotopyPasting]
  simp

end FiniteChains.RelativeAttachment
namespace FiniteChains.RelativeAttachment
open Set Topology
open scoped Classical unitInterval
/-! A genuine once-around interval parametrization of the square boundary.
Its only repeated point is the pair of interval endpoints, so based loop
homotopies descend to homotopies of attaching-circle maps.
Pending Lean verification. -/

def squareCorner00 : SquareBoundary := squareSideMap (0, false) 0
def squareCorner01 : SquareBoundary := squareSideMap (0, false) 1
def squareCorner11 : SquareBoundary := squareSideMap (0, true) 1
def squareCorner10 : SquareBoundary := squareSideMap (0, true) 0

def squareTraversalLeft : Path squareCorner00 squareCorner01 where
  toContinuousMap := squareSideMap (0, false)
  source' := rfl
  target' := rfl

def squareTraversalTop : Path squareCorner01 squareCorner11 where
  toContinuousMap := squareSideMap (1, true)
  source' := by apply Subtype.ext; funext i; fin_cases i <;> rfl
  target' := by apply Subtype.ext; funext i; fin_cases i <;> rfl

def squareTraversalRight : Path squareCorner11 squareCorner10 :=
  ({ toContinuousMap := squareSideMap (0, true)
     source' := rfl
     target' := rfl } : Path squareCorner10 squareCorner11).symm

def squareTraversalBottom : Path squareCorner10 squareCorner00 :=
  ({ toContinuousMap := squareSideMap (1, false)
     source' := by apply Subtype.ext; funext i; fin_cases i <;> rfl
     target' := by apply Subtype.ext; funext i; fin_cases i <;> rfl } :
      Path squareCorner00 squareCorner10).symm

/-- The balanced concatenation allocates one quarter of the interval to
each side, in positive once-around order. -/
def squareBoundaryTraversal : Path squareCorner00 squareCorner00 :=
  (squareTraversalLeft.trans squareTraversalTop).trans
    (squareTraversalRight.trans squareTraversalBottom)

theorem squareBoundaryTraversal_surjective : Function.Surjective squareBoundaryTraversal := by
  intro z
  obtain ⟨⟨s, t⟩, rfl⟩ := squareSideQuotient_surjective z
  change squareSideMap s t ∈ Set.range squareBoundaryTraversal
  simp only [squareBoundaryTraversal, Path.trans_range]
  rcases s with ⟨i, b⟩
  fin_cases i <;> cases b
  · simp [squareTraversalLeft]
  · simp [squareTraversalRight]
  · simp [squareTraversalBottom]
  · exact Or.inl (Or.inr ⟨t, rfl⟩)

/-- There is no hidden multiple traversal: only zero and one coincide. -/
theorem squareBoundaryTraversal_fiber {s t : I}
    (h : squareBoundaryTraversal s = squareBoundaryTraversal t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  have coords (u : I) :
      (((squareBoundaryTraversal u).val 0 : ℝ), ((squareBoundaryTraversal u).val 1 : ℝ)) =
        if (u : ℝ) ≤ 1 / 2 then
          if 2 * (u : ℝ) ≤ 1 / 2 then (0, 4 * (u : ℝ)) else (4 * (u : ℝ) - 1, 1)
        else if 2 * (u : ℝ) - 1 ≤ 1 / 2 then (1, 3 - 4 * (u : ℝ))
        else (4 - 4 * (u : ℝ), 0) := by
    simp only [squareBoundaryTraversal, Path.trans_apply]
    by_cases hu : (u : ℝ) ≤ 1 / 2
    · rw [dif_pos hu, if_pos hu]
      by_cases hv : 2 * (u : ℝ) ≤ 1 / 2
      · rw [dif_pos hv, if_pos hv]
        simp [squareTraversalLeft, squareSideMap, Whitehead.squareEdge, boolEndpoint]
        ring
      · rw [dif_neg hv, if_neg hv]
        simp [squareTraversalTop, squareSideMap, Whitehead.squareEdge, boolEndpoint]
        ring
    · rw [dif_neg hu, if_neg hu]
      by_cases hv : 2 * (u : ℝ) - 1 ≤ 1 / 2
      · rw [dif_pos hv, if_pos hv]
        simp [squareTraversalRight, squareSideMap, Whitehead.squareEdge, boolEndpoint,
          unitInterval.coe_symm_eq]
        ring
      · rw [dif_neg hv, if_neg hv]
        simp [squareTraversalBottom, squareSideMap, Whitehead.squareEdge, boolEndpoint,
          unitInterval.coe_symm_eq]
        ring
  have he := (coords s).symm.trans
    ((congrArg (fun z  => ((z.val 0 : ℝ), (z.val 1 : ℝ))) h).trans (coords t))
  split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> rcases he with ⟨h₀, h₁⟩ <;>
    first
    | exact Or.inl (Subtype.ext (by linarith))
    | exact Or.inr (Or.inl ⟨Subtype.ext (show (s : ℝ) = 0 by linarith),
        Subtype.ext (show (t : ℝ) = 1 by linarith)⟩)
    | grind

theorem squareBoundaryTraversal_isQuotientMap : IsQuotientMap squareBoundaryTraversal :=
  squareBoundaryTraversal.continuous.isClosedMap.isQuotientMap
    squareBoundaryTraversal.continuous squareBoundaryTraversal_surjective

variable {X : Type} [TopologicalSpace X]

def squareLoopDesc {x : X} (p : Path x x) : C(SquareBoundary, X) where
  toFun z := p (Function.surjInv squareBoundaryTraversal_surjective z)
  continuous_toFun := by
    apply squareBoundaryTraversal_isQuotientMap.continuous_iff.mpr
    rw [(by
      funext t
      have h := Function.surjInv_eq squareBoundaryTraversal_surjective (squareBoundaryTraversal t)
      grind [squareBoundaryTraversal_fiber] : _ ∘
        squareBoundaryTraversal = p)]
    exact p.continuous

@[simp] theorem squareLoopDesc_traversal {x : X} (p : Path x x) (t : I) :
    squareLoopDesc p (squareBoundaryTraversal t) = p t := by
  have h := Function.surjInv_eq squareBoundaryTraversal_surjective (squareBoundaryTraversal t)
  rcases squareBoundaryTraversal_fiber h with h | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  all_goals simp_all [squareLoopDesc]

theorem squareLoopDesc_map (f : C(SquareBoundary, X)) :
    squareLoopDesc (squareBoundaryTraversal.map f.continuous) = f := by
  ext z
  obtain ⟨t, rfl⟩ := squareBoundaryTraversal_surjective z <;> simp

/-- A homotopy of based traversal loops gives a homotopy of the actual
attaching maps; equality of group words is never used as a substitute. -/
def squareLoopDescHomotopy {x : X} {p q : Path x x} (H : p.Homotopy q) :
    (squareLoopDesc p).Homotopy (squareLoopDesc q) := by
  let F : C(I, C(I, X)) := (H.toHomotopy.toContinuousMap.comp
    ⟨Prod.swap, continuous_swap⟩).curry
  let D : C(SquareBoundary, C(I, X)) := {
    toFun z := F (Function.surjInv squareBoundaryTraversal_surjective z)
    continuous_toFun := by
      apply squareBoundaryTraversal_isQuotientMap.continuous_iff.mpr
      rw [(by
        funext s
        have hs := Function.surjInv_eq squareBoundaryTraversal_surjective (squareBoundaryTraversal s)
        rcases squareBoundaryTraversal_fiber hs with hs | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
        · grind
        all_goals aesop : (fun z => F (Function.surjInv squareBoundaryTraversal_surjective z)) ∘
          squareBoundaryTraversal = F)]
      exact F.continuous }
  exact {
    toContinuousMap := D.uncurry.comp ⟨Prod.swap, continuous_swap⟩
    map_zero_left := fun z => H.apply_zero _
    map_one_left := fun z => H.apply_one _ }

theorem squareLoopDesc_homotopic {x : X} {p q : Path x x} (H : p.Homotopic q) :
    (squareLoopDesc p).Homotopic (squareLoopDesc q) :=
  Nonempty.map squareLoopDescHomotopy H

end FiniteChains.RelativeAttachment
namespace FiniteChains.RelativeAttachment
open scoped Topology unitInterval Classical
/-! Affine coordinates identify the actual sup-norm disk boundary with
the square boundary, and the one-dimensional disk with the unit interval. -/

theorem norm_coordinate_bounds {n : ℕ} (x : Fin n → ℝ)
    (hx : ‖x‖ ≤ 1) (i : Fin n) : -1 ≤ x i ∧ x i ≤ 1 := abs_le.mp ((Real.norm_eq_abs _) ▸ (norm_le_pi_norm x i).trans hx)

theorem norm_one_coordinate {n : ℕ} (x : Fin n → ℝ) (hx : ‖x‖ = 1) :
    ∃ i, x i = 1 ∨ x i = -1 := by
  by_contra! h
  have hl : ‖x‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr (fun i => by
    apply lt_of_le_of_ne ((norm_le_pi_norm x i).trans hx.le)
    intro he
    have hi  := (abs_eq zero_le_one).mp
      (by omega)
    grind)
  grind

def unitBoundarySquareHomeomorph : UnitBoundary (Fin 2 → ℝ) ≃ₜ SquareBoundary where
  toFun x := ⟨fun i => ⟨(x.val i + 1) / 2, by
      have hi := norm_coordinate_bounds x.val x.property.le i
      constructor <;> linarith⟩, by
    obtain ⟨i, hi | hi⟩ := norm_one_coordinate x.val x.property
    · exact ⟨i, Or.inr (Subtype.ext (by simp_all))⟩
    · exact ⟨i, Or.inl (Subtype.ext (by simp_all))⟩⟩
  invFun x := ⟨fun i => 2 * (x.val i : ℝ) - 1, by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      rw [Real.norm_eq_abs]
      grind
    · obtain ⟨i, hi | hi⟩ := x.property
      · have h := norm_le_pi_norm (fun j => 2 * (x.val j : ℝ) - 1) i
        simp_all
      · have h := norm_le_pi_norm (fun j => 2 * (x.val j : ℝ) - 1) i
        norm_num only [hi, Set.Icc.coe_one, norm_one] at h
        exact h⟩
  left_inv x := by
    ring
  right_inv x := by
    simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    exact (((continuous_apply i).comp continuous_subtype_val).add continuous_const).div_const 2
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_const.mul
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val))).sub
        continuous_const

def oneBallIntervalHomeomorph : ClosedUnitBall (Fin 1 → ℝ) ≃ₜ I where
  toFun x := ⟨(x.val 0 + 1) / 2, by
    have hi := norm_coordinate_bounds x.val x.property 0
    constructor <;> linarith⟩
  invFun t := ⟨fun _ => 2 * (t : ℝ) - 1, by
    rw [pi_norm_const, Real.norm_eq_abs]
    grind⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    ring
  right_inv t := by
    simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (((continuous_apply 0).comp continuous_subtype_val).add continuous_const).div_const 2
  continuous_invFun := by
    apply Continuous.subtype_mk
    fun_prop

def oneBoundaryPoint (b : Bool) : UnitBoundary (Fin 1 → ℝ) :=
  ⟨fun _ => if b then 1 else -1, by aesop⟩

@[simp] theorem oneBallIntervalHomeomorph_boundary (b : Bool) :
    oneBallIntervalHomeomorph (unitBoundaryInclusion _ (oneBoundaryPoint b)) =
      boolEndpoint b := by
  apply Subtype.ext
  cases b <;> norm_num [oneBallIntervalHomeomorph, unitBoundaryInclusion,
    oneBoundaryPoint, boolEndpoint]

/-! Move both endpoints of a path along prescribed paths, extending the
motion continuously over the whole interval by the actual disk HEP. -/

variable {X : Type} [TopologicalSpace X]

structure IntervalEndpointExtension (f : C(I, X)) {x₀ x₁ : X}
    (p₀ : Path (f 0) x₀) (p₁ : Path (f 1) x₁) where
  map : C(I × I, X)
  zero : ∀ t, map (0, t) = f t
  side_zero : ∀ τ, map (τ, 0) = p₀ τ
  side_one : ∀ τ, map (τ, 1) = p₁ τ

def intervalEndpointExtension (f : C(I, X)) {x₀ x₁ : X}
    (p₀ : Path (f 0) x₀) (p₁ : Path (f 1) x₁) :
    IntervalEndpointExtension f p₀ p₁ := by
  let e := oneBallIntervalHomeomorph
  let P : C(UnitBoundary (Fin 1 → ℝ), C(I, X)) :=
    ⟨fun a => if a.val 0 = -1 then p₀.toContinuousMap else p₁.toContinuousMap,
      continuous_of_discreteTopology⟩
  have hP₀ : P (oneBoundaryPoint false) = p₀.toContinuousMap := by
    simp [P, oneBoundaryPoint]
  have hP₁ : P (oneBoundaryPoint true) = p₁.toContinuousMap := by
    norm_num [P, oneBoundaryPoint]
  let H : C(I × UnitBoundary (Fin 1 → ℝ), X) :=
    P.uncurry.comp ⟨Prod.swap, continuous_swap⟩
  let F := f.comp e.toContinuousMap
  have h₀ : ∀ a, H (0, a) = F (unitBoundaryInclusion _ a) := by
    intro a
    rcases (by
      obtain ⟨i, hi | hi⟩ := norm_one_coordinate a.val a.property
      · apply Or.inr
        apply Subtype.ext
        funext j
        have hj : j = i := Subsingleton.elim _ _
        aesop
      · apply Or.inl
        apply Subtype.ext
        funext j
        have hj : j = i := Subsingleton.elim _ _
        aesop : a = oneBoundaryPoint false ∨ a = oneBoundaryPoint true) with rfl | rfl
    all_goals aesop
  let G := ballHomotopyExtension F H h₀
  have he (b : Bool) : e.symm (boolEndpoint b) =
      unitBoundaryInclusion _ (oneBoundaryPoint b) := by
    apply e.injective
    aesop
  refine {
    map := G.comp ⟨fun z => (z.1, e.symm z.2),
      continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)⟩
    zero := ?_
    side_zero := ?_
    side_one := ?_ }
  · aesop
  · intro τ
    change G (τ, e.symm (boolEndpoint false)) = p₀ τ
    aesop
  · intro τ
    change G (τ, e.symm (boolEndpoint true)) = p₁ τ
    aesop

/-! A map on the square boundary can be deformed side by side: move the corners along given paths
and replace every resulting side by a homotopic path of the desired kind. -/

theorem path_endpoints {X : Type*} [TopologicalSpace X] {v : SquareBoundary → X} {s : SquareSide}
    (l : Path (v (squareSideMap s 0)) (v (squareSideMap s 1))) (t : I) (ht : t = 0 ∨ t = 1) :
    l t = v (squareSideMap s t) := by
  rcases ht with rfl | rfl <;> simp

theorem squareBoundary_homotopic_pasting {X : Type} [TopologicalSpace X] (r : C(SquareBoundary, X))
    {v : SquareBoundary → X} (p : ∀ z, Path (r z) (v z))
    {q : ∀ s, Path (v (squareSideMap s 0)) (v (squareSideMap s 1)) → Prop}
    (hq : ∀ s (l : Path (v (squareSideMap s 0)) (v (squareSideMap s 1))), ∃ l', q s l' ∧ l.Homotopic l') :
    ∃ l : ∀ s, Path (v (squareSideMap s 0)) (v (squareSideMap s 1)), (∀ s, q s (l s)) ∧
      r.Homotopic (squareBoundaryPasting (fun s => (l s).toContinuousMap) v
        fun s => path_endpoints (l s)) := by
  let E (s : SquareSide) := intervalEndpointExtension (r.comp (squareSideMap s))
    (p (squareSideMap s 0)) (p (squareSideMap s 1))
  have hE : ∀ s τ t, t = 0 ∨ t = 1 → (E s).map (τ, t) = p (squareSideMap s t) τ := by
    rintro s τ t (rfl | rfl)
    · exact (E s).side_zero τ
    · exact (E s).side_one τ
  choose l hl H using fun s => hq s {
    toFun := fun t => (E s).map (1, t)
    continuous_toFun := (E s).map.continuous.comp (continuous_const.prodMk continuous_id)
    source' := ((E s).side_zero 1).trans (p _).target
    target' := ((E s).side_one 1).trans (p _).target }
  let H (s : SquareSide) := (H s).some
  have hH : ∀ s τ t, t = 0 ∨ t = 1 → H s (τ, t) = v (squareSideMap s t) := by
    rintro s τ t (rfl | rfl)
    · exact (H s).source τ
    · exact (H s).target τ
  let G := squareBoundaryHomotopyPasting (fun s => (E s).map) (fun τ z => p z τ) hE
  let G₁ := squareBoundaryHomotopyPasting (fun s => (H s).toHomotopy.toContinuousMap)
    (fun _ z => v z) hH
  refine ⟨l, hl, ContinuousMap.Homotopic.trans
    (g := G.comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩)
    ⟨⟨G, fun z => ?_, fun _ => rfl⟩⟩ ⟨⟨G₁, fun z => ?_, fun z => ?_⟩⟩⟩ <;>
    obtain ⟨⟨s, t⟩, rfl⟩ := squareSideQuotient_surjective z
  · exact (squareBoundaryHomotopyPasting_side ..).trans ((E s).zero t)
  · change G₁ (0, squareSideMap s t) = G (1, squareSideMap s t)
    rw [squareBoundaryHomotopyPasting_side, squareBoundaryHomotopyPasting_side]
    exact (H s).apply_zero t
  · change G₁ (1, squareSideMap s t) = squareBoundaryPasting _ _ _ (squareSideMap s t)
    rw [squareBoundaryHomotopyPasting_side, squareBoundaryPasting_side]
    exact (H s).apply_one t

theorem homotopic_comp_homeomorph {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (e : X ≃ₜ Y) {f : C(X, Z)} {g : C(Y, Z)}
    (h : (f.comp (e.symm : C(Y, X))).Homotopic g) : f.Homotopic (g.comp (e : C(X, Y))) := by
  simpa [ContinuousMap.comp_assoc] using h.comp (.refl (e : C(X, Y)))

end FiniteChains.RelativeAttachment
namespace FiniteChains.RelativeAttachment
open scoped unitInterval Topology Classical
/-! Disk and cylinder homotopy extension for arbitrary disjoint families.
The construction never puts a finiteness condition on the family. -/

variable {J : Type u} {D : J → Type u} [∀ j, TopologicalSpace (D j)]

def sigmaCylinderHomeomorph : (Σ j, I × D j) ≃ₜ I × (Σ j, D j) where
  toFun z := (z.2.1, ⟨z.1, z.2.2⟩)
  invFun z := ⟨z.2.1, (z.1, z.2.2)⟩
  left_inv z := by rfl
  right_inv z := by rfl
  continuous_toFun := continuous_sigma (fun _ =>
    continuous_fst.prodMk (continuous_sigmaMk.comp continuous_snd))
  continuous_invFun := by
    let swapFibres : (Σ j, D j × I) → Σ j, I × D j := fun z => ⟨z.1, (z.2.2, z.2.1)⟩
    exact (continuous_sigma (fun _ =>
      continuous_sigmaMk.comp continuous_swap) : Continuous swapFibres).comp ((Homeomorph.sigmaProdDistrib  ).continuous.comp continuous_swap)

def SigmaSubspace (S : ∀ j, Set (D j)) : Set (Σ j, D j) := {d | d.2 ∈ S d.1}

theorem sigmaSubspace_isClosed (S : ∀ j, Set (D j)) (hS : ∀ j, IsClosed (S j)) :
    IsClosed (SigmaSubspace S) :=
  isClosed_sigma_iff.mpr hS

theorem sigmaSubspace_hasHomotopyExtension (S : ∀ j, Set (D j))
    (h : ∀ j, HasHomotopyExtension (Subtype.val : S j → D j)) :
    HasHomotopyExtension (Subtype.val : SigmaSubspace S → Σ j, D j) := by
  intro Z _ f H h₀
  have hex j : ∃ G : C(I × D j, Z),
      (∀ d, G (0, d) = f ⟨j, d⟩) ∧
      ∀ t (a : S j), G (t, a.val) = H (t, ⟨⟨j, a.val⟩, a.property⟩) := by
    let k : C(S j, SigmaSubspace S) :=
      ⟨fun a => ⟨⟨j, a.val⟩, a.property⟩,
        (continuous_sigmaMk.comp continuous_subtype_val).subtype_mk _⟩
    exact h j Z (f.comp ⟨Sigma.mk j, continuous_sigmaMk⟩)
      (H.comp ⟨_,
        continuous_fst.prodMk (k.continuous.comp continuous_snd)⟩)
      (fun a => h₀ _)
  choose G hG₀ hGA using hex
  let F : C((Σ j, D j), _) := {
    toFun := fun d => ((G d.1).comp ⟨Prod.swap, continuous_swap⟩).curry d.2
    continuous_toFun := continuous_sigma (fun j =>
      ((G j).comp ⟨Prod.swap, continuous_swap⟩).curry.continuous) }
  let L  := F.uncurry.comp ⟨Prod.swap, continuous_swap⟩
  refine ⟨L, ?_, ?_⟩
  · rintro ⟨j, d⟩
    exact hG₀ j d
  · intro t ⟨⟨j, d⟩, hd⟩
    exact hGA j t ⟨d, hd⟩

theorem sigmaFullCylinder_hasHomotopyExtension (S : ∀ j, Set (D j))
    (h : ∀ j, HasHomotopyExtension
      (Subtype.val : FullCylinderBoundary (S j) → I × D j)) :
    HasHomotopyExtension
      (Subtype.val : FullCylinderBoundary (SigmaSubspace S) → I × (Σ j, D j)) := by
  intro Z _ f H h₀
  have hex (j : J) : ∃ G : C(I × (I × D j), Z),
      (∀ td, G (0, td) = f (td.1, ⟨j, td.2⟩)) ∧
      ∀ (s : I) (b : FullCylinderBoundary (S j)),
        G (s, b.val) = H (s, ⟨(b.val.1, ⟨j, b.val.2⟩), b.property⟩) := by
    let k : C(I × D j, _) :=
      ⟨_,
        continuous_fst.prodMk (continuous_sigmaMk.comp continuous_snd)⟩
    let kb : C(FullCylinderBoundary (S j), FullCylinderBoundary (SigmaSubspace S)) :=
      ⟨fun b => ⟨k b.val, b.property⟩, (k.continuous.comp continuous_subtype_val).subtype_mk _⟩
    exact h j Z (f.comp k)
      (H.comp ⟨_,
        continuous_fst.prodMk (kb.continuous.comp continuous_snd)⟩)
      (fun b => h₀ _)
  choose G hG₀ hGA using hex
  let F : C((Σ j, I × D j), _) := {
    toFun := fun d => ((G d.1).comp ⟨Prod.swap, continuous_swap⟩).curry d.2
    continuous_toFun := continuous_sigma (fun j =>
      ((G j).comp ⟨Prod.swap, continuous_swap⟩).curry.continuous) }
  let L : C(I × _, Z) := F.uncurry.comp
    ⟨fun s_td => ((sigmaCylinderHomeomorph ).symm s_td.2, s_td.1),
      ((sigmaCylinderHomeomorph ).symm.continuous.comp continuous_snd).prodMk
        continuous_fst⟩
  refine ⟨L, ?_, ?_⟩
  · rintro ⟨t, ⟨j, d⟩⟩
    exact hG₀ j (t, d)
  · intro s ⟨⟨t, ⟨j, d⟩⟩, hb⟩
    exact hGA j s ⟨(t, d), hb⟩

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]

def unitBoundarySubspaceHomeomorph :
    UnitBoundary E ≃ₜ {d : ClosedUnitBall E // ‖d.val‖ = 1} where
  toFun d := ⟨unitBoundaryInclusion E d, d.property⟩
  invFun d := ⟨d.val.val, d.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (unitBoundaryInclusion E).continuous.subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem diskFamilySubspace_hasHomotopyExtension (J : Type u) :
    HasHomotopyExtension
      (Subtype.val : SigmaSubspace (fun _ : J => {d : ClosedUnitBall E | ‖d.val‖ = 1}) →
        Σ _ : J, ClosedUnitBall E) :=
  by simp [sigmaSubspace_hasHomotopyExtension, (unitBoundary_hasHomotopyExtension E).homeomorph
      (unitBoundarySubspaceHomeomorph E) (Homeomorph.refl _) Subtype.val (fun _ => rfl)]

theorem diskFamilyFullCylinder_hasHomotopyExtension (J : Type u) :
    HasHomotopyExtension (Subtype.val :
      FullCylinderBoundary (SigmaSubspace (fun _ : J => {d : ClosedUnitBall E | ‖d.val‖ = 1})) →
        I × (Σ _ : J, ClosedUnitBall E)) :=
  by simp [sigmaFullCylinder_hasHomotopyExtension, fullBallCylinderBoundary_hasHomotopyExtension]

end FiniteChains.RelativeAttachment
namespace FiniteChains.RelativeAttachment
open scoped unitInterval Topology Classical
/-! Homotopy invariance of actual cell attachments under change of their
base. Both required homotopy extension properties are supplied for disks
by the explicit ball constructions. No equivalence of the pushout is
assumed in the conclusion's construction. -/

variable {D P K : Type u} [TopologicalSpace D] [TopologicalSpace P] [TopologicalSpace K]

def attachmentBaseMapEquivOfHomotopicId (S : Set D) (hS : IsClosed S)
    (hext : HasHomotopyExtension (Subtype.val : S → D))
    (hfull : HasHomotopyExtension (Subtype.val : FullCylinderBoundary S → I × D))
    (a : C(S, P)) (h : C(P, P))
    (H : ContinuousMap.Homotopy (ContinuousMap.id P) h) :
    ContinuousMap.HomotopyEquiv (Space a Subtype.val) (Space (h ∘ a) Subtype.val) := by
  let Hatt : a.Homotopy (h.comp a) := H.compContinuousMap a
  let C := (attachingHomotopyEquiv S hS hext hfull a (h.comp a) Hatt).symm
  let F := attachmentBaseMap a Subtype.val Subtype.val_injective h
  let L := attachingDiskExtension S hext a (h.comp a) Hatt
  let HOld : C(I × P, Space a Subtype.val) :=
    ⟨fun tp => old a Subtype.val (H tp), (old_continuous _ _).comp H.continuous⟩
  have hcompat : ∀ t b, HOld (t, a b) = L (t, b.val) := by
    intro t b
    exact (attachingDiskExtension_side S hext a _ Hatt t b).symm
  let T := attachmentHomotopyPasting a Subtype.val HOld L hcompat
  have HT : ContinuousMap.Homotopy (ContinuousMap.id (Space a Subtype.val))
      (C.toFun.comp F) := {
    toContinuousMap := T
    map_zero_left := by
      intro z
      obtain ⟨w, rfl⟩ := quotientMap_surjective a Subtype.val z
      cases w with
      | inl p => exact congrArg _ (H.apply_zero p)
      | inr d =>
        exact (attachmentHomotopyPasting_cell a Subtype.val HOld L hcompat 0 d).trans
          (attachingDiskExtension_zero S hext a _ Hatt d)
    map_one_left := by
      intro z
      obtain ⟨w, rfl⟩ := quotientMap_surjective a Subtype.val z
      cases w with
      | inl p =>
        change old a Subtype.val _ = old a Subtype.val _
        simp
      | inr d =>
        change T (1, cell a Subtype.val d) =
          attachingBackwardMap S hext a _ Hatt (F (cell a Subtype.val d))
        rw [attachmentHomotopyPasting_cell, attachmentBaseMap_cell]
        exact (attachingBackwardMap_cell S hext a _ Hatt d).symm }
  exact ContinuousMap.HomotopyEquiv.ofHomotopicSection C F ⟨HT.symm⟩

@[simp] theorem attachmentBaseMapEquivOfHomotopicId_toFun (S : Set D) (hS : IsClosed S)
    (hext : HasHomotopyExtension (Subtype.val : S → D))
    (hfull : HasHomotopyExtension (Subtype.val : FullCylinderBoundary S → I × D))
    (a : C(S, P)) (h : C(P, P))
    (H : ContinuousMap.Homotopy (ContinuousMap.id P) h) :
    (attachmentBaseMapEquivOfHomotopicId S hS hext hfull a h H).toFun =
      attachmentBaseMap a Subtype.val Subtype.val_injective h := rfl

/-- Change of the base by an actual homotopy equivalence induces an actual
homotopy equivalence on the attached spaces. Its forward map is precisely
the universal pushout map extending the original base map and disk maps. -/
def attachmentBaseChangeHomotopyEquiv (S : Set D) (hS : IsClosed S)
    (hext : HasHomotopyExtension (Subtype.val : S → D))
    (hfull : HasHomotopyExtension (Subtype.val : FullCylinderBoundary S → I × D))
    (a : C(S, P)) (e : ContinuousMap.HomotopyEquiv P K) :
    ContinuousMap.HomotopyEquiv (Space a Subtype.val) (Space (e.toFun ∘ a) Subtype.val) := by
  let f := attachmentBaseMap a Subtype.val Subtype.val_injective e.toFun
  let g := attachmentBaseMap (e.toFun ∘ a) Subtype.val Subtype.val_injective e.invFun
  let h := attachmentBaseMap (e.invFun ∘ e.toFun ∘ a) Subtype.val
    Subtype.val_injective e.toFun
  let E := attachmentBaseMapEquivOfHomotopicId S hS hext hfull a
    (e.invFun.comp e.toFun) (Classical.choice e.left_inv).symm
  let D := attachmentBaseMapEquivOfHomotopicId S hS hext hfull (e.toFun.comp a)
    (e.toFun.comp e.invFun) (Classical.choice e.right_inv).symm
  have hE : E.toFun = g.comp f :=
    (attachmentBaseMap_comp a Subtype.val Subtype.val_injective e.toFun e.invFun).symm
  have hD : D.toFun = h.comp g :=
    (attachmentBaseMap_comp (e.toFun ∘ a) Subtype.val
      Subtype.val_injective e.invFun e.toFun).symm
  exact ContinuousMap.HomotopyEquiv.twoOfSixLeft f g h E hE D hD

@[simp] theorem attachmentBaseChangeHomotopyEquiv_toFun (S : Set D) (hS : IsClosed S)
    (hext : HasHomotopyExtension (Subtype.val : S → D))
    (hfull : HasHomotopyExtension (Subtype.val : FullCylinderBoundary S → I × D))
    (a : C(S, P)) (e : ContinuousMap.HomotopyEquiv P K) :
    (attachmentBaseChangeHomotopyEquiv S hS hext hfull a e).toFun =
      attachmentBaseMap a Subtype.val Subtype.val_injective e.toFun := rfl

@[simp] theorem attachmentBaseChangeHomotopyEquiv_old (S : Set D) (hS : IsClosed S)
    (hext : HasHomotopyExtension (Subtype.val : S → D))
    (hfull : HasHomotopyExtension (Subtype.val : FullCylinderBoundary S → I × D))
    (a : C(S, P)) (e : ContinuousMap.HomotopyEquiv P K) (p : P) :
    attachmentBaseChangeHomotopyEquiv S hS hext hfull a e (old a Subtype.val p) =
      old (e.toFun ∘ a) Subtype.val (e p) := rfl

end FiniteChains.RelativeAttachment
namespace FiniteChains.RelativeAttachment
open Set Topology
open scoped Classical unitInterval
/-! Elementary simple-arc gluing and an explicit homeomorphism from the
actual normed-circle boundary onto a once-traversed Hausdorff simple loop.
The proof uses the concrete interval quotient, not a classification theorem.
Pending Lean verification. -/

variable {X : Type} [TopologicalSpace X]

theorem path_trans_injective {a b c : X} (p : Path a b) (q : Path b c)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hmeet : ∀ s t : I, p s = q t → p s = b) : Function.Injective (p.trans q) := by
  intro s t h
  by_cases hs : (s : ℝ) ≤ 1 / 2 <;> by_cases ht : (t : ℝ) ≤ 1 / 2
  · grind
  · rw [Path.trans_apply, Path.trans_apply, dif_pos hs, dif_neg ht] at h
    have hb := hmeet _ _ h
    have hv := congrArg (fun z : I => (z : ℝ)) (hp (hb.trans p.target.symm))
    have hw := congrArg (fun z : I => (z : ℝ)) (hq ((h.symm.trans hb).trans q.source.symm))
    apply Subtype.ext
    dsimp at hv hw
    linarith
  · rw [Path.trans_apply, Path.trans_apply, dif_neg hs, dif_pos ht] at h
    have hb := hmeet _ _ h.symm
    have hv := congrArg (fun z : I => (z : ℝ)) (hp (hb.trans p.target.symm))
    have hw := congrArg (fun z : I => (z : ℝ)) (hq ((h.trans hb).trans q.source.symm))
    apply Subtype.ext
    dsimp at hv hw
    linarith
  grind

/-- Two arcs meeting only at their endpoints form a loop with exactly the
expected endpoint identification. -/
theorem path_trans_loop_fiber {a b : X} (p : Path a b) (q : Path b a)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hmeet : ∀ s t : I, p s = q t → p s = a ∨ p s = b)
    {s t : I} (h : (p.trans q) s = (p.trans q) t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  by_cases hs : (s : ℝ) ≤ 1 / 2 <;> by_cases ht : (t : ℝ) ≤ 1 / 2
  · grind
  · rw [Path.trans_apply, Path.trans_apply, dif_pos hs, dif_neg ht] at h
    rcases hmeet _ _ h with ha | hb
    · have hv := congrArg (fun z : I => (z : ℝ)) (hp (ha.trans p.source.symm))
      have hw := congrArg (fun z : I => (z : ℝ)) (hq ((h.symm.trans ha).trans q.target.symm))
      exact Or.inr (Or.inl ⟨Subtype.ext (by simp_all),
        Subtype.ext (by change _ = 1
                        dsimp at hw
                        linarith)⟩)
    · have hv := congrArg (fun z  => z) (hp (hb.trans p.target.symm))
      have hw := congrArg (fun z : I => (z : ℝ)) (hq ((h.symm.trans hb).trans q.source.symm))
      exact Or.inl (Subtype.ext (by dsimp at hv hw; linarith))
  · rw [Path.trans_apply, Path.trans_apply, dif_neg hs, dif_pos ht] at h
    rcases hmeet _ _ h.symm with ha | hb
    · have hv := congrArg (fun z : I => (z : ℝ)) (hp (ha.trans p.source.symm))
      have hw := congrArg (fun z : I => (z : ℝ)) (hq ((h.trans ha).trans q.target.symm))
      exact Or.inr (Or.inr ⟨Subtype.ext (by change _ = 1
                                            dsimp at hw
                                            linarith),
        Subtype.ext (by simp_all)⟩)
    · have hv := congrArg (fun z  => z) (hp (hb.trans p.target.symm))
      have hw := congrArg (fun z : I => (z : ℝ)) (hq ((h.trans hb).trans q.source.symm))
      exact Or.inl (Subtype.ext (by dsimp at hv hw; linarith))
  grind

def simpleLoopSquareHomeomorph [T2Space X] {a : X} (p : Path a a)
    (hsur : Function.Surjective p)
    (hfiber : ∀ s t : I, p s = p t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) :
    SquareBoundary ≃ₜ X := by
  letI : CompactSpace SquareBoundary := ⟨by
    simpa  [Set.range_eq_univ.mpr squareBoundaryTraversal_surjective] using
      (isCompact_range squareBoundaryTraversal.continuous)⟩
  exact Continuous.homeoOfEquivCompactToT2 (f :=
    Equiv.ofBijective (squareLoopDesc p) (by
      constructor
      · intro x y h
        obtain ⟨s, rfl⟩ := squareBoundaryTraversal_surjective x
        obtain ⟨t, rfl⟩ := squareBoundaryTraversal_surjective y
        rw [squareLoopDesc_traversal, squareLoopDesc_traversal] at h
        grind
      · intro x
        obtain ⟨t, rfl⟩ := hsur x
        exact ⟨squareBoundaryTraversal t, squareLoopDesc_traversal p t⟩))
    (squareLoopDesc p).continuous

def simpleLoopBoundaryHomeomorph [T2Space X] {a : X} (p : Path a a)
    (hsur : Function.Surjective p)
    (hfiber : ∀ s t : I, p s = p t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) :
    UnitBoundary (Fin 2 → ℝ) ≃ₜ X :=
  unitBoundarySquareHomeomorph.trans (simpleLoopSquareHomeomorph p hsur hfiber)

@[simp] theorem simpleLoopSquareHomeomorph_traversal [T2Space X] {a : X} (p : Path a a)
    (hsur : Function.Surjective p)
    (hfiber : ∀ s t : I, p s = p t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) (t : I) :
    simpleLoopSquareHomeomorph p hsur hfiber (squareBoundaryTraversal t) = p t :=
  squareLoopDesc_traversal p t

end FiniteChains.RelativeAttachment
namespace FiniteChains.RelativeAttachment
open Set
open scoped Classical unitInterval
/-! Nonempty finite concatenation without an inserted constant initial or
terminal segment. It preserves injectivity when different arcs only meet
at consecutive endpoints. This is the parameter used for actual finite
circle homeomorphisms. Pending Lean verification. -/

variable {X : Type} [TopologicalSpace X]

/-- `n+1` arcs, with no artificial stationary part. -/
def arcConcat : (n : ℕ) → (v : Fin (n + 2) → X) →
    (∀ i : Fin (n + 1), Path (v i.castSucc) (v i.succ)) → Path (v 0) (v (Fin.last (n + 1)))
  | 0, _, F => F 0
  | n + 1, v, F =>
      (arcConcat n (v ∘ Fin.castSucc) (fun i => F i.castSucc)).trans (F (Fin.last (n + 1)))

theorem arcConcat_homotopic_concat (n : ℕ) (v : Fin (n + 2) → X)
    (F : ∀ i : Fin (n + 1), Path (v i.castSucc) (v i.succ)) :
    (arcConcat n v F).Homotopic (Path.concat v F) := by
  induction n with
  | zero =>
    rw [Path.concat_succ, Path.concat_zero]
    exact (Path.Homotopic.refl_trans _).symm
  | succ n ih =>
    rw [Path.concat_succ]
    exact (ih _ _).hcomp
      (Path.Homotopic.refl _)

theorem arcConcat_range (n : ℕ) (v : Fin (n + 2) → X)
    (F : ∀ i : Fin (n + 1), Path (v i.castSucc) (v i.succ)) (x : X) :
    x ∈ Set.range (arcConcat n v F) ↔ ∃ i, x ∈ Set.range (F i) := by
  induction n with
  | zero =>
    all_goals simp [arcConcat]
  | succ n ih =>
    change x ∈ Set.range
      ((arcConcat n (v ∘ Fin.castSucc) _).trans (F _)) ↔ _
    rw [Path.trans_range, Set.mem_union, ih]
    constructor
    · rintro (⟨i, hi⟩ | hlast)
      · exact ⟨i.castSucc, hi⟩
      · exact ⟨_, hlast⟩
    · rintro ⟨i, hi⟩
      refine Fin.lastCases (fun hi => Or.inr hi)
        (fun j hj => Or.inl ⟨j, hj⟩) i hi

theorem arcConcat_injective (n : ℕ) (v : Fin (n + 2) → X)
    (F : ∀ i : Fin (n + 1), Path (v i.castSucc) (v i.succ))
    (hF : ∀ i, Function.Injective (F i))
    (hmeet : ∀ i j : Fin (n + 1), i < j → ∀ s t : I,
      F i s = F j t → s = 1 ∧ t = 0) : Function.Injective (arcConcat n v F) := by
  induction n with
  | zero => exact hF 0
  | succ n ih =>
    apply path_trans_injective
    · exact ih _ _
        (fun i => hF i.castSucc)
        (fun i j hij s t h => hmeet i.castSucc j.castSucc hij s t h)
    · exact hF _
    · intro s t h
      obtain ⟨i, u, hu⟩ := (arcConcat_range n (v ∘ Fin.castSucc)
        _ _).mp ⟨s, rfl⟩
      rw [((hmeet i.castSucc _
        (by simp) u t (hu.trans h)).2), (F _).source] at h
      exact h

end FiniteChains.RelativeAttachment
section
/-! Endpoint-preserving reversal and naturality for actual finite edge-word
paths. These statements concern continuous paths, not only their fundamental
group classes. Pending Lean verification. -/

noncomputable section
open scoped Classical unitInterval Topology

namespace FiniteChains.ContinuousEdgeWords

theorem realize_congr_list {V E X : Type} [TopologicalSpace X]
    (src tgt : E → V) (v : V → X) (edge : ∀ e, Path (v (src e)) (v (tgt e)))
    {l m : List (E × Bool)} {a b : V}
    (hl : Comb.IsPath src tgt l a b) (hm : Comb.IsPath src tgt m a b) (he : l = m) :
    realize src tgt v edge l hl = realize src tgt v edge m hm := by
  subst m
  rfl

variable {K : Comb.Complex2} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (v : K.V → X) (edge : ∀ e, Path (v (K.src e)) (v (K.tgt e)))

theorem realize_revPath (l : List (K.E × Bool)) {a b : K.V}
    (hl : Comb.IsPath K.src K.tgt l a b) :
    (realize K.src K.tgt v edge l hl).symm.Homotopic
      (realize K.src K.tgt v edge (Comb.revPath (X := K) l) (Comb.isPath_revPath hl)) := by
  induction l generalizing a with
  | nil =>
    cases hl
    rfl
  | cons g l ih =>
    obtain ⟨rfl, ht⟩ := hl
    rw [realize_congr_list K.src K.tgt v edge
      _
      ((Comb.isPath_revPath ht).append (by simp)) (Comb.revPath_cons g l)]
    change ((germPath K.src K.tgt v edge g).trans
      _).symm.Homotopic _
    rw [Path.trans_symm]
    exact ((ih ht).hcomp (by
      rcases g with ⟨e, b⟩
      cases b
      · simpa [germPath, Comb.revGerm, Bool.not, realize] using (Path.Homotopic.trans_refl _).symm
      · exact (Path.Homotopic.trans_refl _).symm : (germPath K.src K.tgt v edge g).symm.Homotopic
      (realize K.src K.tgt v edge [Comb.revGerm (X := K) g]
        (by simp [Comb.IsPath])))).trans
      (realize_append K.src K.tgt v edge _ [Comb.revGerm g]
        _ _)

end FiniteChains.ContinuousEdgeWords

namespace FiniteChains.Comb

theorem isPath_ofFn {V E : Type} (src tgt : E → V) (n : ℕ)
    (a : Fin (n + 1) → V) (g : Fin n → E × Bool)
    (hs : ∀ i, a i.castSucc = germSrc src tgt (g i))
    (ht : ∀ i, germTgt src tgt (g i) = a i.succ) :
    IsPath src tgt (List.ofFn g) (a 0) (a (Fin.last n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append]
    exact (ih (a ∘ Fin.castSucc) _
      (fun i => hs i.castSucc) (fun i => ht i.castSucc)).append
      ⟨hs _, ht _⟩

end FiniteChains.Comb

namespace FiniteChains.ContinuousEdgeWords

variable {V E X : Type} [TopologicalSpace X]
  (src tgt : E → V) (v : V → X) (edge : ∀ e, Path (v (src e)) (v (tgt e)))

theorem concat_homotopic_realize_ofFn (n : ℕ)
    (a : Fin (n + 1) → V) (g : Fin n → E × Bool)
    (hs : ∀ i, a i.castSucc = Comb.germSrc src tgt (g i))
    (ht : ∀ i, Comb.germTgt src tgt (g i) = a i.succ)
    (F : ∀ i : Fin n, Path (v (a i.castSucc)) (v (a i.succ)))
    (hF : ∀ i, (F i).Homotopic
      (realize src tgt v edge [g i] ⟨hs i, ht i⟩)) :
    (Path.concat (v ∘ a) F).Homotopic
      (realize src tgt v edge (List.ofFn g) (Comb.isPath_ofFn src tgt n a g hs ht)) := by
  induction n with
  | zero =>
    aesop
  | succ n ih =>
    rw [Path.concat_succ, realize_congr_list src tgt v edge _
      ((Comb.isPath_ofFn src tgt n _ _
        (fun i => hs i.castSucc) (fun i => ht i.castSucc)).append
          (show Comb.IsPath src tgt [_]
            ((a ∘ Fin.castSucc) _) _ from
              ⟨hs _, ht _⟩)) (by
      ext
      grind)]
    exact ((ih _ _
      (fun i => hs i.castSucc) (fun i => ht i.castSucc)
      _ (fun i => hF i.castSucc)).hcomp (hF _)).trans
      (realize_append src tgt v edge
        _ [_]
        _
        ⟨hs _, ht _⟩)

end FiniteChains.ContinuousEdgeWords

end
end
namespace FiniteChains.VertexChains
open CategoryTheory AlgebraicTopology
/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/

/-! # Integral chains of ordered vertex lists

These auxiliary chains will be realized as affine singular simplices.
Repeated vertices are allowed. The cone and its boundary are explicit;
no acyclicity or subdivision identity is assumed.
-/

abbrev Vertices (V : Type u) (n : ℕ) := Fin (n + 1) → V
abbrev Chain (V : Type u) (n : ℕ) := Vertices V n →₀ ℤ

def simplices (V : Type u) : SimplicialObject (Type u) where
  obj n := Vertices V n.unop.len
  map f := TypeCat.ofHom (fun v => v ∘ f.unop.toOrderHom)

def modules (V : Type u) := simplices V ⋙ TopologicalSingular.freeZ

variable {V : Type u} {W : Type v}

theorem linearMap_ext_basis {ι M : Type*} [AddCommGroup M] [Module ℤ M]
    {f g : (ι →₀ ℤ) →ₗ[ℤ] M} (h : ∀ v, f (Finsupp.single v 1) = g (Finsupp.single v 1)) : f = g := by
  apply Finsupp.lhom_ext
  intro v r
  have he : Finsupp.single v r = r • Finsupp.single v 1 := by simp
  grind

def face {n : ℕ} (i : Fin (n + 2)) (v : Vertices V (n + 1)) : Vertices V n :=
  v ∘ i.succAbove

def boundary (n : ℕ) : Chain V (n + 1) →ₗ[ℤ] Chain V n :=
  (AlternatingFaceMapComplex.objD (modules V) n).hom

theorem boundary_eq_sum (n : ℕ) :
    boundary (V := V) n = ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Finsupp.lmapDomain ℤ ℤ (face i) := by
  simp  [boundary]
  rfl

theorem boundary_single (n : ℕ) (v : Vertices V (n + 1)) (r : ℤ) :
    boundary n (Finsupp.single v r) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Finsupp.single (face i v) r := by
  rw [boundary_eq_sum]
  simp

theorem boundary_boundary (n : ℕ) (c : Chain V (n + 2)) : boundary n (boundary (n + 1) c) = 0 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (AlternatingFaceMapComplex.d_squared (modules V) n)) c

def augmentation : Chain V 0 →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ (fun _ : Vertices V 0 => 1)

@[simp] theorem augmentation_single (v : Vertices V 0) (r : ℤ) :
    augmentation (Finsupp.single v r) = r := by simp [augmentation]

theorem augmentation_boundary (c : Chain V 1) : augmentation (boundary 0 c) = 0 := by
  have he : augmentation.comp (boundary (V := V) 0) = 0 := by
    apply Finsupp.lhom_ext
    intro v r
    change augmentation _ = 0
    rw [boundary_single, Fin.sum_univ_two]
    simp
  exact DFunLike.congr_fun he c

def map (f : V → W) (n : ℕ) : Chain V n →ₗ[ℤ] Chain W n :=
  Finsupp.lmapDomain ℤ ℤ (fun v => f ∘ v)

@[simp] theorem map_single (f : V → W) (n : ℕ) (v : Vertices V n) (r : ℤ) :
    map f n (Finsupp.single v r) = Finsupp.single (f ∘ v) r := Finsupp.mapDomain_single

theorem map_boundary (f : V → W) (n : ℕ) (c : Chain V (n + 1)) :
    map f n (boundary n c) = boundary n (map f (n + 1) c) := DFunLike.congr_fun (by
    apply Finsupp.lhom_ext
    intro v r
    simp only [LinearMap.comp_apply, boundary_single, map_single, map_sum, map_zsmul]
    rfl : (map f n).comp (boundary n) = (boundary n).comp (map f _)) c

def cone (p : V) (n : ℕ) : Chain V n →ₗ[ℤ] Chain V (n + 1) :=
  Finsupp.lmapDomain ℤ ℤ (fun v : Vertices V n => Fin.cons p v)

@[simp] theorem cone_single (p : V) (n : ℕ) (v : Vertices V n) (r : ℤ) :
    cone p n (Finsupp.single v r) = Finsupp.single (Fin.cons p v) r := Finsupp.mapDomain_single

theorem face_cone_zero (p : V) {n : ℕ} (v : Vertices V n) : face 0 (Fin.cons p v) = v := by
  rfl

theorem face_cone_succ (p : V) {n : ℕ} (v : Vertices V (n + 1)) (i : Fin (n + 2)) :
    face i.succ (Fin.cons p v) = Fin.cons p (face i v) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  all_goals simp [face]

theorem face_cone_one (p : V) (v : Vertices V 0) :
    face 1 (Fin.cons p v) = fun _ => p := by
  funext j
  have hj : j = 0 := by omega
  subst j
  rfl

theorem boundary_cone_zero_single (p : V) (v : Vertices V 0) (r : ℤ) :
    boundary 0 (cone p 0 (Finsupp.single v r)) =
      Finsupp.single v r - r • Finsupp.single (fun _ : Fin 1 => p) 1 := by
  rw [cone_single, boundary_single, Fin.sum_univ_two, face_cone_one]
  aesop

theorem boundary_cone_zero (p : V) (c : Chain V 0) :
    boundary 0 (cone p 0 c) = c - augmentation c • Finsupp.single (fun _ : Fin 1 => p) 1 := by
  induction c using Finsupp.induction with
  | zero => simp
  | single_add v r c _ _ ih =>
    rw [map_add, map_add, boundary_cone_zero_single, ih, map_add, augmentation_single, add_smul]
    abel

theorem boundary_cone_single (p : V) (n : ℕ) (v : Vertices V (n + 1)) (r : ℤ) :
    boundary (n + 1) (cone p (n + 1) (Finsupp.single v r)) =
      Finsupp.single v r - cone p n (boundary n (Finsupp.single v r)) := by
  rw [cone_single, boundary_single, Fin.sum_univ_succ, face_cone_zero, boundary_single]
  simp only [Fin.val_zero, pow_zero, one_smul, face_cone_succ, Fin.val_succ, pow_succ,
    mul_neg_one, neg_smul, Finset.sum_neg_distrib, map_sum, map_zsmul, cone_single, sub_eq_add_neg]

theorem boundary_cone (p : V) (n : ℕ) (c : Chain V (n + 1)) :
    boundary (n + 1) (cone p (n + 1) c) = c - cone p n (boundary n c) := DFunLike.congr_fun (by
    apply Finsupp.lhom_ext
    exact boundary_cone_single p n : (boundary _).comp (cone p _) =
      LinearMap.id - (cone p n).comp (boundary n)) c

theorem map_cone (f : V → W) (p : V) (n : ℕ) (c : Chain V n) :
    map f (n + 1) (cone p n c) = cone (f p) n (map f n c) := DFunLike.congr_fun (by
    apply Finsupp.lhom_ext
    intro v r
    simp  
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i : (map f _).comp _ = (cone _ n).comp _) c

end FiniteChains.VertexChains
namespace FiniteChains.VertexChains
/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/

/-! # Recursive subdivision of vertex chains

The boundary identity is valid for any chosen center of every simplex.
Barycenters will be used for the geometric specialization. Naturality
requires that the vertex map carry the chosen centers to chosen centers.
-/

variable {V : Type u} {W : Type v}
variable (center : ∀ n, Vertices V n → V)

def subdivide : (n : ℕ) → Chain V n →ₗ[ℤ] Chain V n
  | 0 => LinearMap.id
  | n + 1 => Finsupp.linearCombination ℤ (fun v : Vertices V (n + 1) =>
      cone (center (n + 1) v) n (subdivide n (boundary n (Finsupp.single v 1))))

theorem subdivide_zero (c : Chain V 0) : subdivide center 0 c = c := rfl

theorem subdivide_succ_single (n : ℕ) (v : Vertices V (n + 1)) (r : ℤ) :
    subdivide center (n + 1) (Finsupp.single v r) =
      r • cone (center (n + 1) v) n (subdivide center n (boundary n (Finsupp.single v 1))) := by
  simp [subdivide]

theorem boundary_subdivide (n : ℕ) :
    (boundary n).comp (subdivide center (n + 1)) = (subdivide center n).comp (boundary n) := by
  induction n with
  | zero =>
    ext v
    simp  [subdivide_succ_single, subdivide_zero]
    rw [boundary_cone_zero, augmentation_boundary, zero_smul, sub_zero]
  | succ n ih =>
    ext v
    simp  [subdivide_succ_single]
    rw [boundary_cone]
    have hz : boundary n (subdivide center _
        (boundary _ (Finsupp.single v 1))) = 0 := by
      rw [← LinearMap.comp_apply, ih, LinearMap.comp_apply, boundary_boundary, map_zero]
    simp_all

theorem subdivide_boundary (n : ℕ) (c : Chain V (n + 1)) :
    subdivide center n (boundary n c) = boundary n (subdivide center (n + 1) c) :=
  (DFunLike.congr_fun (boundary_subdivide center n) c).symm

theorem subdivide_naturality (other : ∀ n, Vertices W n → W) (f : V → W)
    (hf : ∀ n v, f (center n v) = other n (f ∘ v)) (n : ℕ) :
    (map f n).comp (subdivide center n) = (subdivide other n).comp (map f n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext v
    simp  [subdivide_succ_single]
    rw [map_cone, hf]
    have he := DFunLike.congr_fun ih (boundary n (Finsupp.single v 1))
    dsimp   at he
    rw [he, map_boundary, map_single]

end FiniteChains.VertexChains
namespace FiniteChains.AffineVertexChains
open Set Topology VertexChains
/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/

/-! # Realization of vertex chains as affine singular simplices

All vertices lie in an actual convex subspace of a real normed space.
The realization is continuous, respects every face, and carries the
formal boundary to the actual singular boundary. The chosen centers are
the genuine equally weighted barycenters.
-/

variable {E : Type u} {F : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Set E} {B : Set F} (hA : Convex ℝ A) (hB : Convex ℝ B)

def affineEval {n : ℕ} (v : Vertices A n) : TopologicalSingular.Simplex A n :=
  ⟨fun z => ⟨∑ i, z.val i • (v i).val,
    hA.sum_mem (fun i _ => z.property.1 i) z.property.2 (fun i _ => (v i).property)⟩, by
    apply Continuous.subtype_mk
    apply continuous_finset_sum
    intro i _
    exact ((continuous_apply i).comp continuous_subtype_val).smul continuous_const⟩

theorem affineEval_apply {n : ℕ} (v : Vertices A n) (z : TopologicalSingular.Domain n) :
    (affineEval hA v z).val = ∑ i, z.val i • (v i).val := rfl

theorem face_affineEval {n : ℕ} (i : Fin (n + 2)) (v : Vertices A (n + 1)) :
    TopologicalSingular.face i (affineEval hA v) = affineEval hA (face i v) := by
  apply ContinuousMap.ext
  intro z
  exact (by
    classical
    apply Subtype.ext
    change _ = ∑ j, _ • (v j).val
    symm
    calc
      _ = ∑ j, ∑ i ∈ _, _ := by
        apply Finset.sum_congr rfl
        intro j _
        change (FunOnFinite.linearMap ℝ ℝ i.succAbove z.val) j • _ = _
        rw [FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
        apply Finset.sum_congr rfl
        grind
      _ = _ := Finset.sum_fiberwise Finset.univ i.succAbove _ : affineEval hA (v ∘ i.succAbove) z = affineEval hA v (stdSimplex.map i.succAbove z)).symm

def realize (n : ℕ) : VertexChains.Chain A n →ₗ[ℤ] TopologicalSingular.Chain A n :=
  Finsupp.lmapDomain ℤ ℤ (affineEval hA)

@[simp] theorem realize_single (n : ℕ) (v : Vertices A n) (r : ℤ) :
    realize hA n (Finsupp.single v r) = Finsupp.single (affineEval hA v) r :=
  Finsupp.mapDomain_single

theorem realize_boundary (n : ℕ) (c : VertexChains.Chain A (n + 1)) :
    realize hA n (VertexChains.boundary n c) = TopologicalSingular.boundary n (realize hA (n + 1) c) := by
  have he : (realize hA n).comp (VertexChains.boundary n) =
      (TopologicalSingular.boundary n).comp (realize hA _) := by
    apply Finsupp.lhom_ext
    intro v r
    simp only [LinearMap.comp_apply, VertexChains.boundary_single, realize_single,
      TopologicalSingular.boundary_single, map_sum, map_zsmul, face_affineEval]
  exact DFunLike.congr_fun he c

def center (n : ℕ) (v : Vertices A n) : A := affineEval hA v stdSimplex.barycenter

theorem center_val (n : ℕ) (v : Vertices A n) :
    (center hA n v).val = ∑ i, ((n + 1 : ℕ) : ℝ)⁻¹ • (v i).val := by
  simp [center, affineEval_apply]

def restriction (f : E →L[ℝ] F) (hf : MapsTo f A B) : C(A, B) :=
  ⟨fun a => ⟨f a.val, hf a.property⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem affineEval_naturality (f : E →L[ℝ] F) (hf : MapsTo f A B) {n : ℕ} (v : Vertices A n) :
    TopologicalSingular.simplexMap (restriction f hf) n (affineEval hA v) =
      affineEval hB (restriction f hf ∘ v) := by
  apply ContinuousMap.ext
  simp [restriction, affineEval]

theorem center_naturality (f : E →L[ℝ] F) (hf : MapsTo f A B) (n : ℕ) (v : Vertices A n) :
    restriction f hf (center hA n v) = center hB n (restriction f hf ∘ v) :=
  DFunLike.congr_fun (affineEval_naturality hA hB f hf v) stdSimplex.barycenter

theorem realize_naturality (f : E →L[ℝ] F) (hf : MapsTo f A B) (n : ℕ)
    (c : VertexChains.Chain A n) :
    TopologicalSingular.map (restriction f hf) n (realize hA n c) =
      realize hB n (VertexChains.map (restriction f hf) n c) := DFunLike.congr_fun (by
    apply Finsupp.lhom_ext
    simp_all [affineEval_naturality] : (TopologicalSingular.map _ n).comp _ =
      (realize hB n).comp _) c

def standardVertices (d : ℕ) : Vertices (TopologicalSingular.Domain d) d :=
  fun i => stdSimplex.vertex i

theorem affineEval_standardVertices (d : ℕ) :
    affineEval (convex_stdSimplex ℝ (Fin (d + 1))) (standardVertices d) =
      ContinuousMap.id (TopologicalSingular.Domain d) := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  funext j
  simp [affineEval, standardVertices, Pi.single_apply]

end FiniteChains.AffineVertexChains
section
end
namespace FiniteChains.AffineVertexChains
open Set Topology VertexChains
/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/

/-! # Naturality of affine subdivision and its homotopy -/

variable {E : Type u} {F : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Set E} {B : Set F} (hA : Convex ℝ A) (hB : Convex ℝ B)

theorem realize_subdivide_naturality (f : E →L[ℝ] F) (hf : MapsTo f A B) (n : ℕ)
    (c : VertexChains.Chain A n) :
    TopologicalSingular.map (restriction f hf) n (realize hA n (subdivide (center hA) n c)) =
      realize hB n (subdivide (center hB) n (VertexChains.map (restriction f hf) n c)) := by
  rw [realize_naturality hA hB]
  have he := DFunLike.congr_fun
    (subdivide_naturality _ _ _
      (center_naturality hA hB f hf) n) c
  simp_all

def standardMap {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    C(TopologicalSingular.Domain m, TopologicalSingular.Domain n) :=
  ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩

def standardLinearMap {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    (Fin (m + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ⟨FunOnFinite.linearMap ℝ ℝ f, FunOnFinite.continuous_linearMap ℝ ℝ f⟩

theorem standardLinearMap_mapsTo {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    MapsTo (standardLinearMap f) (TopologicalSingular.Domain m) (TopologicalSingular.Domain n) := fun z hz => (stdSimplex.map f ⟨z, hz⟩).property

theorem standardMap_vertices {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    standardMap f ∘ standardVertices m = standardVertices n ∘ f := by
  funext i
  exact stdSimplex.map_vertex f i

theorem realize_standard_subdivide_naturality {d e k : ℕ}
    (f : Fin (d + 1) → Fin (e + 1)) (c : VertexChains.Chain (TopologicalSingular.Domain d) k) :
    TopologicalSingular.map (standardMap f) k
        (realize (convex_stdSimplex ℝ (Fin (d + 1))) k
          (subdivide (center (convex_stdSimplex ℝ (Fin (d + 1)))) k c)) =
      realize (convex_stdSimplex ℝ (Fin (e + 1))) k
        (subdivide (center (convex_stdSimplex ℝ (Fin (e + 1)))) k
          (VertexChains.map (standardMap f) k c)) :=
  realize_subdivide_naturality _ _ _ (standardLinearMap_mapsTo f) k c

end FiniteChains.AffineVertexChains
namespace FiniteChains.SingularSubdivision
open AffineVertexChains
/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/

/-! # The universal singular chains for barycentric subdivision -/

def generator (n : ℕ) : VertexChains.Chain (TopologicalSingular.Domain n) n :=
  Finsupp.single (standardVertices n) 1

def model (n : ℕ) : TopologicalSingular.Chain (TopologicalSingular.Domain n) n :=
  realize (convex_stdSimplex ℝ (Fin (n + 1))) n
    (VertexChains.subdivide (center (convex_stdSimplex ℝ (Fin (n + 1)))) n (generator n))

theorem boundary_model (n : ℕ) :
    TopologicalSingular.boundary n (model (n + 1)) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        TopologicalSingular.map (standardMap i.succAbove) n (model n) := by
  rw [model, ← realize_boundary, ← VertexChains.subdivide_boundary, generator,
    VertexChains.boundary_single]
  simp only [map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  exact (by
    simpa  [standardMap_vertices, VertexChains.face, model, generator]
      using (realize_standard_subdivide_naturality i.succAbove
        (Finsupp.single (standardVertices n) 1)).symm)

open TopologicalSingular
/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/

/-! # Barycentric subdivision of actual singular chains

The universal affine chains are pushed forward by each continuous
singular simplex. The operator commutes with boundary and is naturally
chain homotopic to the identity. No mesh or excision conclusion is assumed.
-/

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

def fromModel {k l : ℕ} (m : Chain (Domain k) l) : Chain X k →ₗ[ℤ] Chain X l :=
  Finsupp.linearCombination ℤ (fun σ : Simplex X k => TopologicalSingular.map σ l m)

theorem fromModel_single {k l : ℕ} (m : Chain (Domain k) l) (σ : Simplex X k) (r : ℤ) :
    fromModel m (Finsupp.single σ r) = r • TopologicalSingular.map σ l m :=
  Finsupp.linearCombination_single ℤ r σ

theorem fromModel_naturality {k l : ℕ} (m : Chain (Domain k) l) (f : C(X, Y)) (c : Chain X k) :
    TopologicalSingular.map f l (fromModel m c) = fromModel m (TopologicalSingular.map f k c) := DFunLike.congr_fun (by
    apply VertexChains.linearMap_ext_basis
    intro σ
    simp  [fromModel_single]
    exact (DFunLike.congr_fun (map_comp σ f l) m).symm : (TopologicalSingular.map f l).comp _ =
      (fromModel m).comp _) c

def subdivide (n : ℕ) : Chain X n →ₗ[ℤ] Chain X n := fromModel (model n)

theorem subdivide_single (n : ℕ) (σ : Simplex X n) (r : ℤ) :
    subdivide n (Finsupp.single σ r) = r • TopologicalSingular.map σ n (model n) := fromModel_single _ _ _

theorem push_face {n k : ℕ} (σ : Simplex X (n + 1)) (i : Fin (n + 2)) (c : Chain (Domain n) k) :
    TopologicalSingular.map σ k (TopologicalSingular.map (standardMap i.succAbove) k c) =
      TopologicalSingular.map (face i σ) k c :=
  (DFunLike.congr_fun (map_comp _ σ k) c).symm

theorem subdivide_boundary (n : ℕ) (c : Chain X (n + 1)) :
    subdivide n (boundary n c) = boundary n (subdivide (n + 1) c) := by
  have he : (subdivide n).comp (boundary n) = (boundary n).comp (subdivide (X := X) _) := by
    ext σ
    simp  [boundary_single, subdivide_single]
    rw [← map_boundary, boundary_model]
    simp  [push_face]
  exact DFunLike.congr_fun he c

theorem subdivide_naturality (f : C(X, Y)) (n : ℕ) (c : Chain X n) :
    TopologicalSingular.map f n (subdivide n c) = subdivide n (TopologicalSingular.map f n c) :=
  fromModel_naturality _ f c

theorem subdivide_zero (c : Chain X 0) : subdivide 0 c = c := by
  have : model 0 = Finsupp.single (ContinuousMap.id (Domain 0)) 1 := by
    simp [model, generator, VertexChains.subdivide, affineEval_standardVertices]
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, hc, hd]
  | single σ r => simp [subdivide_single, this, simplexMap]

/-- A homotopy on the models gives one on all chains. -/
theorem model_identity {n : ℕ} {T : Chain (Domain n) (n + 1)} {T' : Chain (Domain (n + 1)) (n + 2)}
    (h : boundary (n + 1) T' = subdivide (n + 1) (Finsupp.single (.id _) 1) - Finsupp.single (.id _) 1 -
      fromModel T (boundary n (Finsupp.single (.id _) 1))) (c : Chain X (n + 1)) :
    boundary (n + 1) (fromModel T' c) = subdivide (n + 1) c - c - fromModel T (boundary n c) := by
  refine DFunLike.congr_fun (f := (boundary _).comp (fromModel T'))
    (g := subdivide _ - LinearMap.id - (fromModel T).comp (boundary n))
    (VertexChains.linearMap_ext_basis fun σ => ?_) c
  have := congrArg (TopologicalSingular.map σ _) h
  simpa [fromModel_single, map_boundary, subdivide_naturality, fromModel_naturality, simplexMap] using this

theorem exists_filling {n : ℕ} {T : Chain (Domain n) (n + 1)} (hT : ∀ c : Chain (Domain (n + 1)) (n + 1),
    boundary n (fromModel T (boundary n c)) = subdivide n (boundary n c) - boundary n c) :
    ∃ T' : Chain (Domain (n + 1)) (n + 2), boundary (n + 1) T' =
      subdivide (n + 1) (Finsupp.single (.id _) 1) - Finsupp.single (.id _) 1 -
        fromModel T (boundary n (Finsupp.single (.id _) 1)) :=
  have := (convex_stdSimplex ℝ (Fin (n + 1 + 1))).contractibleSpace ⟨_, stdSimplex.barycenter.2⟩
  contractible_cycle_bounds n _ (by rw [map_sub, map_sub, hT, subdivide_boundary, sub_self])

/-- The homotopy between subdivision and the identity, filled in on the models one degree at a
time. -/
def homotopyModel : (n : ℕ) → {T : Chain (Domain n) (n + 1) //
    ∀ c : Chain (Domain (n + 1)) (n + 1),
      boundary n (fromModel T (boundary n c)) = subdivide n (boundary n c) - boundary n c}
  | 0 => ⟨0, fun c => by simp [fromModel, subdivide_zero, Finsupp.linearCombination_apply]⟩
  | n + 1 => ⟨(exists_filling (homotopyModel n).2).choose, fun c => by
      rw [model_identity (exists_filling (homotopyModel n).2).choose_spec, boundary_boundary]; simp⟩

def homotopy (n : ℕ) : Chain X n →ₗ[ℤ] Chain X (n + 1) := fromModel (homotopyModel n).1

theorem homotopy_identity_succ (n : ℕ) (c : Chain X (n + 1)) :
    boundary (n + 1) (homotopy (n + 1) c) + homotopy n (boundary n c) = subdivide (n + 1) c - c :=
  eq_sub_iff_add_eq.1 (model_identity (exists_filling (homotopyModel n).2).choose_spec c)

end FiniteChains.SingularSubdivision
section
/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/

/-! # Iterated subdivision agrees with the explicit affine models -/

namespace FiniteChains.AffineVertexChains

open Set Topology VertexChains

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : Set E} (hA : Convex ℝ A)

def simplexLinearMap {n : ℕ} (v : Vertices A n) : (Fin (n + 1) → ℝ) →L[ℝ] E :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (v i).val

theorem simplexLinearMap_apply {n : ℕ} (v : Vertices A n) (z : Fin (n + 1) → ℝ) :
    simplexLinearMap v z = ∑ i, z i • (v i).val := by
  simp [simplexLinearMap]

include hA in
theorem simplexLinearMap_mapsTo {n : ℕ} (v : Vertices A n) :
    MapsTo (simplexLinearMap v) (TopologicalSingular.Domain n) A := by
  intro z hz
  rw [simplexLinearMap_apply]
  exact (affineEval hA v ⟨z, hz⟩).property

theorem restriction_simplexLinearMap {n : ℕ} (v : Vertices A n) :
    restriction (simplexLinearMap v) (simplexLinearMap_mapsTo hA v) = affineEval hA v := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  exact simplexLinearMap_apply v z.val

theorem affineEval_vertex {n : ℕ} (v : Vertices A n) (i : Fin (n + 1)) :
    affineEval hA v (stdSimplex.vertex i) = v i := by
  simp [affineEval]

theorem affineEval_vertices {n : ℕ} (v : Vertices A n) : affineEval hA v ∘ standardVertices n = v := by
  grind [affineEval_vertex, standardVertices]

theorem subdivide_realize (n : ℕ) (c : VertexChains.Chain A n) :
    SingularSubdivision.subdivide n (realize hA n c) = realize hA n (subdivide (center hA) n c) := DFunLike.congr_fun (by
    apply VertexChains.linearMap_ext_basis
    intro v
    simp  [SingularSubdivision.subdivide_single]
    have hn := realize_subdivide_naturality (convex_stdSimplex ℝ _) hA
      _ (simplexLinearMap_mapsTo hA v) n (Finsupp.single (standardVertices n) 1)
    rw [restriction_simplexLinearMap, VertexChains.map_single, affineEval_vertices] at hn
    exact hn : (SingularSubdivision.subdivide n).comp _ =
      (realize hA n).comp _) c

theorem iterated_subdivide_realize (k n : ℕ) (c : VertexChains.Chain A n) :
    ((SingularSubdivision.subdivide n)^[k]) (realize hA n c) =
      realize hA n (((subdivide (center hA) n)^[k]) c) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, subdivide_realize]

end FiniteChains.AffineVertexChains

namespace FiniteChains.SingularSubdivision

open TopologicalSingular AffineVertexChains

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

theorem iterated_subdivide_naturality (f : C(X, Y)) (k n : ℕ) (c : Chain X n) :
    TopologicalSingular.map f n (((subdivide n)^[k]) c) =
      ((subdivide n)^[k]) (TopologicalSingular.map f n c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, subdivide_naturality]

theorem iterated_subdivide_single_model (k n : ℕ) (σ : Simplex X n) :
    ((subdivide n)^[k]) (Finsupp.single σ 1) =
      TopologicalSingular.map σ n
        (realize (convex_stdSimplex ℝ (Fin (n + 1))) n
          (((VertexChains.subdivide (center (convex_stdSimplex ℝ (Fin (n + 1)))) n)^[k]) (generator n))) := by
  conv_lhs => rw [(by
    rw [generator, realize_single, affineEval_standardVertices, map_single]
    rfl : Finsupp.single σ 1 =
      TopologicalSingular.map σ n (realize (convex_stdSimplex ℝ _) n (generator n)))]
  rw [← iterated_subdivide_naturality, iterated_subdivide_realize]

end FiniteChains.SingularSubdivision

end
namespace FiniteChains.VertexChains
section
/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/

/-! # Carrier control for subdivision and its homotopy -/

variable {V : Type u}

theorem map_mem_of_supported {ι M : Type*} [AddCommGroup M] [Module ℤ M]
    (S : Set ι) (T : Submodule ℤ M) (L : (ι →₀ ℤ) →ₗ[ℤ] M)
    (hL : ∀ v ∈ S, L (Finsupp.single v 1) ∈ T)
    {c : ι →₀ ℤ} (hc : c ∈ Finsupp.supported ℤ ℤ S) : L c ∈ T := (by
    rw [Finsupp.supported_eq_span_single]
    apply Submodule.span_le.mpr
    aesop : Finsupp.supported ℤ ℤ S ≤ T.comap L) hc

def carried (S : Set V) (n : ℕ) : Submodule ℤ (Chain V n) :=
  Finsupp.supported ℤ ℤ {v | ∀ i, v i ∈ S}

theorem single_mem_carried (S : Set V) {n : ℕ} (v : Vertices V n) (r : ℤ) (hv : ∀ i, v i ∈ S) :
    Finsupp.single v r ∈ carried S n := Finsupp.single_mem_supported ℤ r hv

theorem boundary_mem_carried (S : Set V) (n : ℕ) {c : Chain V (n + 1)}
    (hc : c ∈ carried S (n + 1)) : boundary n c ∈ carried S n := by
  apply map_mem_of_supported _ _ _ ?_ hc
  intro v hv
  rw [boundary_single]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact single_mem_carried S _ 1 (fun j => hv _)

theorem cone_mem_carried (S : Set V) (p : V) (hp : p ∈ S) (n : ℕ) {c : Chain V n}
    (hc : c ∈ carried S n) : cone p n c ∈ carried S (n + 1) := by
  apply map_mem_of_supported _ _ _ ?_ hc
  intro v hv
  rw [cone_single]
  apply single_mem_carried
  intro i
  exact Fin.cases hp (fun j => hv j) i

variable (center : ∀ n, Vertices V n → V) (S : Set V)
variable (hcenter : ∀ n v, (∀ i, v i ∈ S) → center n v ∈ S)

include hcenter in
theorem subdivide_mem_carried (n : ℕ) {c : Chain V n} (hc : c ∈ carried S n) :
    subdivide center n c ∈ carried S n := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    apply map_mem_of_supported _ _ _ ?_ hc
    intro v hv
    rw [subdivide_succ_single, one_smul]
    grind [cone_mem_carried, boundary_mem_carried, single_mem_carried]

end
end FiniteChains.VertexChains
namespace FiniteChains.AffineVertexChains
open Set Topology VertexChains
/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/

/-! # Convex carriers and barycenter distance estimates

Subdivision and its chain homotopy stay in the original convex hull.
The barycenter of n+1 vertices is at distance at most n/(n+1) times their
diameter bound from every point of that hull. No excision is assumed.
-/

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : Set E} (hA : Convex ℝ A)

theorem affineEval_mem_of_vertices {S : Set E} (hS : Convex ℝ S) {n : ℕ}
    (v : Vertices A n) (hv : ∀ i, (v i).val ∈ S) (z : TopologicalSingular.Domain n) :
    (affineEval hA v z).val ∈ S :=
  hS.sum_mem (fun i _ => z.property.1 i) z.property.2 (fun i _ => hv i)

theorem subdivide_mem_convex_carrier {S : Set E} (hS : Convex ℝ S) (n : ℕ)
    {c : VertexChains.Chain A n} (hc : c ∈ carried {x : A | x.val ∈ S} n) :
    subdivide (center hA) n c ∈ carried {x : A | x.val ∈ S} n :=
  subdivide_mem_carried _ _ (fun n v hv => affineEval_mem_of_vertices hA hS v hv stdSimplex.barycenter) n hc

def shrink (n : ℕ) : ℝ := (n : ℝ) / (n + 1)

theorem shrink_nonneg (n : ℕ) : 0 ≤ shrink n := by unfold shrink; positivity

theorem center_dist_convexHull_le {n : ℕ} (v : Vertices A n) (D : ℝ)
    (hD : ∀ i j, dist (v i).val (v j).val ≤ D) {x : E}
    (hx : x ∈ convexHull ℝ (Set.range (fun j => (v j).val))) :
    dist (center hA n v).val x ≤ shrink n * D := by
  obtain ⟨y, ⟨j, rfl⟩, hj⟩ := convexHull_exists_dist_ge hx _
  rw [dist_comm] 
  exact hj.trans (by simpa  [dist_comm] using (by
    classical
    let a  := ((n + 1 : ℕ) : ℝ)⁻¹
    have ha : 0 ≤ a := by positivity
    rw [dist_eq_norm, (by
      rw [center_val]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, (by
      simp  
      grind : ∑ i : Fin (n + 1), a = 1), one_smul]
      rfl : (center hA n v).val - (v j).val = ∑ i, a • ((v i).val - (v j).val))]
    calc
      _ ≤ ∑ i, ‖a • ((v i).val - (v j).val)‖ := norm_sum_le _ _
      _ = a * ∑ i, dist (v i).val (v j).val := by
        simp  [norm_smul, abs_of_nonneg ha, ← dist_eq_norm, Finset.mul_sum]
      _ ≤ a * ((n : ℝ) * D) := mul_le_mul_of_nonneg_left (by
      calc
        _ = ∑ i ∈ Finset.univ.erase j, _ := by
          simp
        _ ≤ ∑ _i ∈ Finset.univ.erase j, D := Finset.sum_le_sum (fun i _ => hD i j)
        _ = _ := by simp) ha
      _ = shrink n * D := by grind [shrink] : dist (center hA n v).val (v j).val ≤ shrink n * D))

theorem affineEval_dist_le {n : ℕ} (v : Vertices A n) (D : ℝ)
    (hD : ∀ i j, dist (v i).val (v j).val ≤ D) (z w : TopologicalSingular.Domain n) :
    dist (affineEval hA v z).val (affineEval hA v w).val ≤ D := by
  have hm t  :=
    affineEval_mem_of_vertices hA (convex_convexHull ℝ (Set.range _)) v
      (fun j => subset_convexHull ℝ _ ⟨j, rfl⟩) t
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hij⟩ := convexHull_exists_dist_ge2 (hm z) (hm w) <;> grind

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/

/-! # Barycentric subdivision strictly decreases mesh

Every vertex tuple in the support has the proved smaller diameter bound.
The estimate includes cancellations, repeated vertices and degree zero.
-/

def MeshBound {n : ℕ} (v : Vertices A n) (D : ℝ) : Prop :=
  ∀ i j, dist (v i).val (v j).val ≤ D

def meshChains (n : ℕ) (D : ℝ) : Submodule ℤ (VertexChains.Chain A n) :=
  Finsupp.supported ℤ ℤ {v | MeshBound v D}

theorem subdivide_single_mem_mesh (n : ℕ) (v : Vertices A n) (D : ℝ) (hD₀ : 0 ≤ D)
    (hD : MeshBound v D) :
    subdivide (center hA) n (Finsupp.single v 1) ∈ meshChains n (shrink n * D) := by
  induction n generalizing D with
  | zero =>
    refine Finsupp.single_mem_supported ℤ 1 ?_
    simp [shrink, MeshBound]
  | succ n ih =>
    rw [subdivide_succ_single, one_smul, VertexChains.boundary_single]
    simp only [map_sum, map_zsmul]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    apply map_mem_of_supported
      {w : Vertices A n | (∀ j, (w j).val ∈ convexHull ℝ (Set.range (fun j => (v j).val))) ∧
        MeshBound w (shrink n * D)} _ _ ?_ ?_
    · intro w hw
      rw [cone_single]
      refine Finsupp.single_mem_supported ℤ 1 ?_
      intro a b
      refine Fin.cases ?_ (fun a => ?_) a
      · refine Fin.cases ?_ (fun b => ?_) b
        · simpa using mul_nonneg (shrink_nonneg _) hD₀
        · exact center_dist_convexHull_le hA v D hD (hw.1 b)
      · refine Fin.cases ?_ (fun b => ?_) b
        · rw [dist_comm]
          exact center_dist_convexHull_le hA v D hD (hw.1 a)
        · exact (hw.2 a b).trans (mul_le_mul_of_nonneg_right (by
          simp  [shrink]
          apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          nlinarith) hD₀)
    · intro w hw
      refine ⟨?_, (ih _ D hD₀ (fun a b => hD _ _)) hw⟩
      intro j
      apply convexHull_mono ?_ ((subdivide_mem_convex_carrier hA (convex_convexHull ℝ _) n
          (single_mem_carried {x : A | x.val ∈ convexHull ℝ (Set.range _)} (face i v) 1
            (fun j => subset_convexHull ℝ _ ⟨j, rfl⟩))) hw j)
      rintro x ⟨k, rfl⟩
      simp [face]

theorem iterated_subdivide_mem_mesh (k n : ℕ) (D : ℝ) (hD₀ : 0 ≤ D) {c : VertexChains.Chain A n}
    (hc : c ∈ meshChains n D) :
    ((subdivide (center hA) n)^[k]) c ∈ meshChains n ((shrink n) ^ k * D) := by
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have he := map_mem_of_supported _ _ _
        (fun v hv => subdivide_single_mem_mesh hA n v (shrink n ^ k * D) (mul_nonneg (pow_nonneg (shrink_nonneg n) k) hD₀) hv) ih
    grind

end FiniteChains.AffineVertexChains
namespace FiniteChains.SingularSubdivision
open Set Topology TopologicalSingular AffineVertexChains
/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/

/-! # Sufficient subdivision makes every singular chain small

Small means that every simplex in the support is contained in one member
of the given cover. Compactness of the standard simplex and the proved
mesh estimate supply a finite subdivision exponent. No excision premise
is introduced.
-/

variable {X : Type u} [TopologicalSpace X] {ι : Type v}

def smallChains (U : ι → Set X) (n : ℕ) : Submodule ℤ (Chain X n) :=
  Finsupp.supported ℤ ℤ {σ | ∃ i, ∀ z, σ z ∈ U i}

theorem single_mem_small (U : ι → Set X) (n : ℕ) (σ : Simplex X n) (r : ℤ)
    (hσ : ∃ i, ∀ z, σ z ∈ U i) : Finsupp.single σ r ∈ smallChains U n :=
  Finsupp.single_mem_supported ℤ r hσ

theorem boundary_mem_small (U : ι → Set X) (n : ℕ) {c : Chain X (n + 1)}
    (hc : c ∈ smallChains U (n + 1)) : boundary n c ∈ smallChains U n := by
  apply VertexChains.map_mem_of_supported _ _ _ ?_ hc
  rintro σ ⟨j, hj⟩
  rw [boundary_single]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact single_mem_small U n _ 1 ⟨j, fun z => hj _⟩

theorem push_mem_small (U : ι → Set X) {k : ℕ} (σ : Simplex X k)
    (hσ : ∃ i, ∀ z, σ z ∈ U i) (l : ℕ) (c : Chain (Domain k) l) :
    TopologicalSingular.map σ l c ∈ smallChains U l := by
  obtain ⟨j, hj⟩ := hσ
  induction c using Finsupp.induction with
  | zero => simp
  | single_add τ r c _ _ ih =>
    rw [map_add, map_single]
    exact Submodule.add_mem _ (single_mem_small U l _ r ⟨j, fun z => hj _⟩) ih

theorem fromModel_mem_small (U : ι → Set X) {k l : ℕ} (m : Chain (Domain k) l)
    {c : Chain X k} (hc : c ∈ smallChains U k) : fromModel m c ∈ smallChains U l := by
  apply VertexChains.map_mem_of_supported _ _ _ ?_ hc
  intro σ hσ
  rw [fromModel_single, one_smul]
  apply push_mem_small <;> assumption

theorem subdivide_mem_small (U : ι → Set X) (n : ℕ) {c : Chain X n}
    (hc : c ∈ smallChains U n) : subdivide n c ∈ smallChains U n :=
  fromModel_mem_small U _ hc

theorem homotopy_mem_small (U : ι → Set X) (n : ℕ) {c : Chain X n}
    (hc : c ∈ smallChains U n) : homotopy n c ∈ smallChains U (n + 1) :=
  fromModel_mem_small U _ hc

theorem iterated_subdivide_mem_small (U : ι → Set X) (k n : ℕ) {c : Chain X n}
    (hc : c ∈ smallChains U n) : ((subdivide n)^[k]) c ∈ smallChains U n := by
  induction k with
  | zero => exact hc
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    grind [subdivide_mem_small]

theorem iterated_subdivide_small_of_le (U : ι → Set X) {k l : ℕ} (hkl : k ≤ l)
    (n : ℕ) {c : Chain X n} (hc : ((subdivide n)^[k]) c ∈ smallChains U n) :
    ((subdivide n)^[l]) c ∈ smallChains U n := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [Nat.add_comm k a, Function.iterate_add_apply]
  apply iterated_subdivide_mem_small <;> assumption

theorem exists_subdivision_small (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) (n : ℕ) (c : Chain X n) :
    ∃ k, ((subdivide n)^[k]) c ∈ smallChains U n := by
  classical
  choose K hK using fun σ : Simplex X n => (by
    classical
    obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric
      (isCompact_univ : IsCompact (Set.univ : Set (Domain n)))
      (fun i => (hU i).preimage σ.continuous)
      (by
        intro z _
        obtain ⟨i, hi⟩ := (fun z => hcover (σ z)) z
        exact Set.mem_iUnion.mpr ⟨i, hi⟩)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (show shrink n < 1 from (div_lt_one (by positivity)).mpr (by linarith))
    refine ⟨k, ?_⟩
    rw [iterated_subdivide_single_model]
    apply VertexChains.map_mem_of_supported {v | MeshBound v ((shrink n) ^ k * 1)} (smallChains U n)
      ((TopologicalSingular.map σ n).comp (realize (convex_stdSimplex ℝ (Fin (n + 1))) n)) ?_ ?_
    · intro v hv
      rw [LinearMap.comp_apply, realize_single, map_single]
      obtain ⟨i, hi⟩ := hball (affineEval (convex_stdSimplex ℝ (Fin (n + 1))) v (stdSimplex.vertex 0))
        (Set.mem_univ _)
      apply single_mem_small
      refine ⟨i, fun z => hi ?_⟩
      change dist (affineEval (convex_stdSimplex ℝ (Fin (n + 1))) v z)
        (affineEval (convex_stdSimplex ℝ (Fin (n + 1))) v (stdSimplex.vertex 0)) < δ
      exact (affineEval_dist_le _ v _ hv z (stdSimplex.vertex 0)).trans_lt (by simpa using hk)
    · exact iterated_subdivide_mem_mesh (convex_stdSimplex ℝ (Fin (n + 1))) k n 1 zero_le_one
        (Finsupp.single_mem_supported ℤ 1 fun i j => (Metric.dist_le_diam_of_mem (bounded_stdSimplex _)
            (standardVertices n i).property (standardVertices n j).property).trans diam_stdSimplex_le) : ∃ k, ((subdivide n)^[k]) (Finsupp.single σ 1) ∈ smallChains U n)
  let N := c.support.sup K
  refine ⟨N, ?_⟩
  rw [← Module.End.pow_apply]
  apply VertexChains.map_mem_of_supported (c.support : Set (Simplex X n)) (smallChains U n)
    ((subdivide n) ^ N) ?_ (fun _ h => h)
  intro σ hσ
  rw [Module.End.pow_apply]
  exact iterated_subdivide_small_of_le U (Finset.le_sup hσ) n (hK σ)

end FiniteChains.SingularSubdivision
section
end
namespace FiniteChains
open scoped commutatorElement
/-!
# Words with vanishing exponent sums are products of commutators

Rule 3 of Section 3.4 factors a word `r⁰` with zero exponent sums in every
generator as a product `∏_{h=1}^q [u_h, v_h]`, padding with `[1,1]` until
`q ≥ 2`.  The paper gives an explicit sorting algorithm; what the construction
actually uses is the existence of such a factorization, i.e. that the kernel of
the exponent-sum homomorphism on a free group is its commutator subgroup.
-/

variable {α : Type*} [DecidableEq α]

/-- The total exponent-sum homomorphism of a free group. -/
def expSumTotal : FreeGroup α →* Multiplicative (α →₀ ℤ) :=
  FreeGroup.lift fun k => Multiplicative.ofAdd (Finsupp.single k (1 : ℤ))

theorem expSumTotal_apply (w : FreeGroup α) (i : α) :
    Multiplicative.toAdd (expSumTotal w) i = Multiplicative.toAdd (expSum i w) := by
  induction w using FreeGroup.induction_on with
  | one => rfl
  | of k =>
      simp [expSumTotal, Finsupp.single_apply, eq_comm]
  | inv_of k h =>
      simp_all
  | mul u v hu hv =>
      simp_all

/-- **Rule 3 of Section 3.4.**  A word with vanishing exponent sums in every generator is a
product of `q ≥ 2` commutators, as required before substituting a block `B_q`. -/
theorem exists_commutator_factorization (w : FreeGroup α)
    (h : ∀ i : α, Multiplicative.toAdd (expSum i w) = 0) :
    ∃ (q : ℕ) (u v : Fin q → FreeGroup α), 2 ≤ q ∧
      w = (List.ofFn fun j : Fin q => ⁅u j, v j⁆).prod := by
  classical
  have hw  := by
    classical
    have hw : expSumTotal w = 1 := by
      have h0 : Multiplicative.toAdd (expSumTotal w) = 0 := by
        grind [expSumTotal_apply]
      trivial
    set psi : Multiplicative (α →₀ ℤ) →* _ :=
      MonoidHom.mk' (fun x => Additive.toMul
          (Finsupp.liftAddHom
            (fun k => (zmultiplesHom _)
              (Additive.ofMul (Abelianization.of (FreeGroup.of k))))
            (Multiplicative.toAdd x)))
        (fun x y => by simp) with hpsi
    set phi : _ →* Multiplicative (α →₀ ℤ) :=
      Abelianization.lift expSumTotal with hphi
    have hof : Abelianization.of w = 1 := by
      have h1 : phi (Abelianization.of w) = 1 := by simp_all
      calc Abelianization.of w
          = psi (phi (Abelianization.of w)) := by
            rw [← MonoidHom.comp_apply, (by
      refine Abelianization.hom_ext _ _ (FreeGroup.ext_hom _ _ fun k => ?_)
      simp_all [expSumTotal] : psi.comp phi = MonoidHom.id _), MonoidHom.id_apply]
        _ = 1 := by grind
    rwa [show Abelianization.of w = QuotientGroup.mk' _ w from rfl,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hof
  obtain ⟨l, hl, hlp⟩ := Submonoid.exists_list_of_mem_closure (by
    have h1 : w ∈ Submonoid.closure
        (commutatorSet _ ∪ (commutatorSet _)⁻¹) := by
      rw [← Subgroup.closure_toSubmonoid]
      rwa [commutator_eq_closure] at hw
    have h2 : (commutatorSet _ ∪ (commutatorSet _)⁻¹)
        = commutatorSet (FreeGroup α) := by
      ext x
      constructor
      · rintro (hx | hx)
        · exact hx
        · obtain ⟨a, b, hab⟩ := hx
          exact ⟨b, a, by rw [← commutatorElement_inv, hab, inv_inv]⟩
      grind
    grind : w ∈ Submonoid.closure (commutatorSet (FreeGroup α)))
  set l' : _ := l ++ [1, 1] with hl'
  choose ab hab using (by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨a, b, hab⟩ := hl x hx <;> aesop
    · exact ⟨(1, 1), by simp_all⟩ : ∀ x ∈ l', ∃ ab : FreeGroup α × FreeGroup α, x = ⁅ab.1, ab.2⁆)
  refine ⟨l'.length, fun j => (ab _ (List.getElem_mem j.2)).1,
    fun j => (ab _ (List.getElem_mem j.2)).2, ?_, ?_⟩
  · grind
  · rw [(by
      rw [funext fun j => (hab _ _).symm]
      exact List.ofFn_getElem : (List.ofFn fun j : Fin l'.length =>
        ⁅(ab l'[(j : ℕ)] (List.getElem_mem j.2)).1,
          (ab l'[(j : ℕ)] (List.getElem_mem j.2)).2⁆) = l'), List.prod_append, hlp]
    simp

end FiniteChains
namespace FiniteChains
open Finsupp
open scoped commutatorElement
/-!
# Rule 2 of Section 3.4: cancelling the exponent sums by core relators

The replacement operation `T` of Section 3.4 proceeds in three rules.  Rule 1 (the
substitution `z ↦ [a_z, b_z]`) has its group-theoretic input in
`RequestProject/HNNEmbedding.lean`, and rule 3 (factorization into `q ≥ 2` commutators) is
`RequestProject/Commutators.lean`.  This file contains rule 2:

> For a substituted extra relator `r*`, let `e ∈ ℤ^{(I)}` be its exponent vector on the
> `x_i`.  Compute `c = -M⁻¹ e` and replace this entry by `r⁰ = r* ∏_j r_j^{c_j}` in a fixed
> order.  This word has zero exponent sums in every generator.

The paper's reason for the existence of `c` is that the exponent-sum map `M` of the acyclic
core `D` is an isomorphism.  Accordingly the hypothesis used here is that `M` — the linear
map sending a coefficient vector to the corresponding combination of the exponent vectors
of the core relators — is surjective; this is all the correction needs.

The final statement, `exists_correction_commutator_factorization`, is exactly the input of
rule 3: the corrected word is a product of `q ≥ 2` commutators, so a block `B_q` can be
substituted for it.
-/

variable {α J : Type*} [DecidableEq α]

/-- The exponent vector of a word: its exponent sum in every generator. -/
def expVec (w : FreeGroup α) : α →₀ ℤ :=
  Multiplicative.toAdd (expSumTotal w)

@[simp] theorem expVec_apply (w : FreeGroup α) (i : α) :
    expVec w i = Multiplicative.toAdd (expSum i w) := by
  rw [expVec, expSumTotal_apply]

omit [DecidableEq α] in
theorem expVec_mul (w w' : FreeGroup α) : expVec (w * w') = expVec w + expVec w' := by
  simp [expVec]

omit [DecidableEq α] in
theorem expVec_zpow (w : FreeGroup α) (n : ℤ) : expVec (w ^ n) = n • expVec w := by
  simp [expVec]

/-- **The exponent-sum map `M` of the core presentation** (formula (3.1) of the paper):
a coefficient vector `c` is sent to `∑_j c_j · (exponent vector of r_j)`. -/
def expMatrix (r : J → FreeGroup α) : (J →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun j => expVec (r j)

omit [DecidableEq α] in
theorem expMatrix_apply (r : J → FreeGroup α) (c : J →₀ ℤ) :
    expMatrix r c = c.sum fun j n => n • expVec (r j) :=
  rfl

/-- The correcting word `∏_j r_j^{c_j}`, taken in a fixed order. -/
def correctionWord (r : J → FreeGroup α) (c : J →₀ ℤ) : FreeGroup α :=
  (c.support.toList.map fun j => r j ^ c j).prod

omit [DecidableEq α] in
theorem expVec_list_prod (L : List (FreeGroup α)) :
    expVec L.prod = (L.map expVec).sum := by
  induction L <;> simp_all [expVec]

omit [DecidableEq α] in
theorem expVec_correctionWord (r : J → FreeGroup α) (c : J →₀ ℤ) :
    expVec (correctionWord r c) = expMatrix r c := by
  grind [correctionWord, expVec_list_prod, expMatrix_apply, Finsupp.sum, expVec_zpow]

omit [DecidableEq α] in
/-- **Rule 2.**  If the exponent-sum map of the core relators is surjective — which is the
case for an acyclic core, where it is even bijective — then every word can be corrected by
a product of core relators so that all its exponent sums vanish. -/
theorem exists_correction (r : J → FreeGroup α) (w : FreeGroup α)
    (hM : Function.Surjective (expMatrix r)) :
    ∃ c : J →₀ ℤ, expVec (w * correctionWord r c) = 0 := by
  obtain ⟨c, hc⟩ := hM _
  exact ⟨c, by rw [expVec_mul, expVec_correctionWord, hc, add_neg_cancel]⟩

end FiniteChains
namespace FiniteChains
section
/-!
# Words in commuting elements, and the elimination step of Lemma 3.1

If the images `u i` of the generators of a free group pairwise commute, then the image of a
word depends only on its vector of exponent sums.  Consequently, if a family of words `r j`
maps to `1` and the exponent vectors of the `r j` span the whole lattice `ℤ^{(I)}`, then
every `u i` is trivial (`FiniteChains.eq_one_of_expCol_surjective`).

This is the elimination used twice in Section 3 of the paper: in Lemma 3.1 it turns the
relators `r_j(U) = ∏_i U_i^{M_{ij}}` of the reduced presentation of `Y_D`, together with
surjectivity of the exponent-sum matrix `M` of the acyclic core, into `U_i = [a_i, b_i] = 1`.
`RequestProject/InitialPair.lean` records the same step in the shape in which the paper
states it; the version proved here is the one used to compute the fundamental group of the
complex `Y_D` built in `RequestProject/InitialComplex.lean`.
-/

variable {I : Type u} {H : Type v} [Group H]

/-- The vector of exponent sums of a word, as a homomorphism to the free abelian group on
the generators.  Its underlying function is `FiniteChains.expVec`. -/
def expVecHom : FreeGroup I →* Multiplicative (I →₀ ℤ) :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (Finsupp.single i (1 : ℤ))

@[simp] theorem expVecHom_of (i : I) :
    Multiplicative.toAdd (expVecHom (FreeGroup.of i)) = Finsupp.single i (1 : ℤ) := by
  simp [expVecHom]

/-- The column of the exponent-sum matrix belonging to the relator `r j`. -/
def expCol {J : Type*} (r : J → FreeGroup I) (j : J) : I →₀ ℤ :=
  Multiplicative.toAdd (expVecHom (r j))

section Commuting

variable (u : I → H) (hu : ∀ i k, Commute (u i) (u k))

end Commuting

/-- **The elimination step.**  Let the elements `u i` of a group commute pairwise, let each
word `r j` map to `1`, and let the exponent vectors of the `r j` span `ℤ^{(I)}`.  Then every
`u i` is trivial. -/
theorem eq_one_of_expCol_surjective {J : Type*} (u : I → H) (hu : ∀ i k, Commute (u i) (u k))
    (r : J → FreeGroup I) (hrel : ∀ j, FreeGroup.lift u (r j) = 1)
    (hsurj : Function.Surjective (Finsupp.linearCombination ℤ (expCol r))) :
    ∀ i, u i = 1 := by
  classical
  set S : Set H := Set.range u with hS
  letI  :=
    Subgroup.closureCommGroupOfComm (k := S) (fun a ha b hb _ => by
      aesop)
  set U : I → Subgroup.closure S := fun i => ⟨u i, Subgroup.subset_closure ⟨i, rfl⟩⟩ with hU
  set g : (I →₀ ℤ) →+ Additive (Subgroup.closure S) :=
    Finsupp.liftAddHom fun i =>
      zmultiplesHom _ (Additive.ofMul (U i)) with hg
  set Gm : Multiplicative (I →₀ ℤ) →* Subgroup.closure S :=
    { toFun := fun m => Additive.toMul (g (Multiplicative.toAdd m))
      map_one' := by simp
      map_mul' := fun m₁ m₂ => by
        simp } with hGm
  have hsub : ∀ w : FreeGroup I, ((FreeGroup.lift U w : Subgroup.closure S) : H)
      = FreeGroup.lift u w := by
    intro w
    have : ((Subgroup.closure S).subtype).comp (FreeGroup.lift U) = FreeGroup.lift u := by
      aesop
    exact congrArg (fun f  => f w) this
  have hzero : ∀ c , g (Finsupp.linearCombination ℤ (expCol r) c) = 0 := by
    intro c
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [AddMonoidHom.map_zsmul, (by
    intro j
    have h2 : Gm (expVecHom (r j)) = 1 := by
      rw [← MonoidHom.comp_apply, (by
    aesop : Gm.comp expVecHom = FreeGroup.lift U), (by
      aesop : FreeGroup.lift U (r j) = 1)]
    aesop : ∀ j, g (expCol r j) = 0) j, smul_zero]
  intro i
  obtain ⟨c, hc⟩ := hsurj (Finsupp.single i 1)
  have h0 : g (Finsupp.single i 1) = 0 := by rw [← hc]; exact hzero c
  have h1  := by
    have hval := (by
    simp_all : ∀ (i : I) (n : ℤ),
      Additive.toMul (g (Finsupp.single i n)) = U i ^ n) i 1
    rw [h0] at hval
    simpa using hval.symm
  exact congrArg Subtype.val h1

end
/-! Finitely supported simplicial boundaries and the cubical coefficient convention. -/

variable {V : Type} [DecidableEq V] [LinearOrder V]

variable [Fintype V]

end FiniteChains
namespace FiniteChains
open MonoidAlgebra
/-! Exactness after extending a subgroup ring, with finite support in every cell index. -/

variable {G : Type*} [Group G] (H : Subgroup G) {J α ι : Type*}

/-- Extend the coefficients of each matrix column from the subgroup ring. -/
def fsExtendedBoundary (A : J → α →₀ MonoidAlgebra ℤ H) :
    (J →₀ MonoidAlgebra ℤ G) →ₗ[MonoidAlgebra ℤ G] (α →₀ MonoidAlgebra ℤ G) :=
  Finsupp.linearCombination _ (fun j => (A j).mapRange (subRingHom H) (map_zero _))

/-- Taking a coset slice commutes with a boundary whose entries lie in the subgroup ring. -/
theorem fs_slice_extendedBoundary (A : J → α →₀ MonoidAlgebra ℤ H)
    (g : G) (c : J →₀ MonoidAlgebra ℤ G) :
    (fsExtendedBoundary H A c).mapRange (slice H g) (map_zero _) =
      Finsupp.linearCombination (MonoidAlgebra ℤ H) A
        (c.mapRange (slice H g) (map_zero _)) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    rw [map_add, Finsupp.mapRange_add, Finsupp.mapRange_add, map_add, hc, hd] <;> exact fun x y => map_add _ x y
  | single j x =>
    simp  [fsExtendedBoundary]
    apply Finsupp.ext
    intro i
    exact slice_mul H g x _

/-- A finite-support vector has only finitely many occupied subgroup cosets. -/
def fsCosetSupport (c : J →₀ MonoidAlgebra ℤ G) : Finset (G ⧸ H) := by
  classical
  exact c.support.biUnion fun j =>
    (c j).coeff.support.image (fun g => (QuotientGroup.mk g : G ⧸ H))

/-- Every cycle over the larger group ring is generated by cycles over the subgroup ring,
without a finite-cell restriction. -/
theorem fs_cycle_mem_span_subgroup_cycles
    (A : J → α →₀ MonoidAlgebra ℤ H) (c : J →₀ MonoidAlgebra ℤ G)
    (hc : fsExtendedBoundary H A c = 0) :
    c ∈ Submodule.span (MonoidAlgebra ℤ G)
      {v : J →₀ MonoidAlgebra ℤ G | ∃ w : J →₀ MonoidAlgebra ℤ H,
        Finsupp.linearCombination (MonoidAlgebra ℤ H) A w = 0 ∧
        v = w.mapRange (subRingHom H) (map_zero _)} := by
  classical
  rw [← (by
    classical
    apply Finsupp.ext
    intro j
    rw [Finsupp.finset_sum_apply]
    apply sum_cosetPieces_of_subset
    by_cases hj : j ∈ c.support
    · grind [fsCosetSupport]
    simp_all : (∑ C ∈ fsCosetSupport H c,
      (single (Quotient.out C) (1 : ℤ) : MonoidAlgebra ℤ G) •
        (c.mapRange (slice H (Quotient.out C)) (map_zero _)).mapRange
          (subRingHom H) (map_zero _)) = c)]
  apply Submodule.sum_mem
  intro C hC
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨_, ?_, rfl⟩
  rw [← fs_slice_extendedBoundary, hc, Finsupp.mapRange_zero]

end FiniteChains
namespace FiniteChains
open MonoidAlgebra
/-!
# Principal matrix kernels under an injective group-ring extension

Let `f : H →* G` be injective, and let a matrix have entries in `ℤ[H]`,
arbitrarily many rows, and finitely many columns.  If each cycle over `ℤ[H]`
is a left multiple of a fixed vector `c`, then each cycle of the mapped
matrix over `ℤ[G]` is a left multiple of the image of `c`.

The proof identifies `H` with the actual subgroup `f(H)`, applies the proved
coset decomposition of matrix cycles, and observes that the multiples of
the image of `c` are closed under sums and left scalar multiplication.
It makes no assertion about arbitrary coinvariant functors.  The smaller
ring's principal-generation hypothesis is explicit; the geometric polygon
calculation has to supply it separately.

-/

variable {H : Type u} {G : Type v} [Group H] [Group G]
  {J : Type w} [Fintype J] {I : Type x}

/-- Principal generation of matrix cycles survives an injective group-ring extension.
Only the column type is finite.  Multiplication is in the indicated order,
so this applies to noncommutative group rings. -/
theorem principal_cycles_baseChange (f : H →* G) (hf : Function.Injective f)
    (A : I → J → MonoidAlgebra ℤ H) (c : J → MonoidAlgebra ℤ H)
    (hgen : ∀ y : J → MonoidAlgebra ℤ H,
      (∀ i, ∑ j, y j * A i j = 0) →
        ∃ r : MonoidAlgebra ℤ H, ∀ j, y j = r * c j)
    (v : J → MonoidAlgebra ℤ G)
    (hv : ∀ i, ∑ j, v j * MonoidAlgebra.mapDomainRingHom ℤ f (A i j) = 0) :
    ∃ r : MonoidAlgebra ℤ G,
      ∀ j, v j = r * MonoidAlgebra.mapDomainRingHom ℤ f (c j) := by
  classical
  let e  := MonoidHom.ofInjective hf
  let er : MonoidAlgebra ℤ H →+* MonoidAlgebra ℤ f.range :=
    MonoidAlgebra.mapDomainRingHom ℤ e.toMonoidHom
  let eri : MonoidAlgebra ℤ f.range →+* MonoidAlgebra ℤ H :=
    MonoidAlgebra.mapDomainRingHom ℤ e.symm.toMonoidHom
  have hinc z :
      subRingHom f.range (er z) = MonoidAlgebra.mapDomainRingHom ℤ f z := by
    show MonoidAlgebra.mapDomain f.range.subtype (MonoidAlgebra.mapDomain e.toMonoidHom z) =
      MonoidAlgebra.mapDomain f z
    rw [← MonoidAlgebra.mapDomain_comp]
    rfl
  have her_inj : Function.Injective er := MonoidAlgebra.mapDomain_injective e.injective
  have her_eri (z : MonoidAlgebra ℤ f.range) : er (eri z) = z := by
    show MonoidAlgebra.mapDomain e.toMonoidHom
      (MonoidAlgebra.mapDomain e.symm.toMonoidHom z) = z
    rw [← MonoidAlgebra.mapDomain_comp]
    simp
  let Ar  := fun i j => er (A i j)
  refine Submodule.span_induction
    (p := fun z _ => ∃ r : MonoidAlgebra ℤ G,
      ∀ j, z j = r * MonoidAlgebra.mapDomainRingHom ℤ f (c j))
    ?_ ?_ ?_ ?_ (cycle_mem_span_subgroup_cycles f.range Ar v (by
    aesop))
  · rintro z ⟨y, hy, rfl⟩
    obtain ⟨r, hr⟩ := hgen _ (by
      intro i
      apply her_inj
      rw [map_sum, map_zero, ← hy i]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, her_eri])
    refine ⟨MonoidAlgebra.mapDomainRingHom ℤ f r, fun j => ?_⟩
    calc
      subRingHom f.range (y j) = MonoidAlgebra.mapDomainRingHom ℤ f (eri (y j)) := by
        grind
      _ = MonoidAlgebra.mapDomainRingHom ℤ f (r * c j) :=
        congrArg (MonoidAlgebra.mapDomainRingHom ℤ f) (hr j)
      _ = MonoidAlgebra.mapDomainRingHom ℤ f r *
          MonoidAlgebra.mapDomainRingHom ℤ f (c j) := map_mul _ _ _
  · refine ⟨0, fun j => ?_⟩
    simp
  · rintro a b _ _ ⟨r, hr⟩ ⟨s, hs⟩
    refine ⟨r + s, fun j => ?_⟩
    change a j + b j = _
    rw [hr j, hs j, add_mul]
  · rintro a z _ ⟨r, hr⟩
    refine ⟨a * r, fun j => ?_⟩
    change a * z j = _
    grind

end FiniteChains
