module

public import RequestProject.OrderNerveClosedBallChart
public import RequestProject.PresPosetReading

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
namespace FiniteChains.Comb
open CategoryTheory Simplicial
open scoped Classical
/-- Extend the genuine closed-ball chart to an ambient function, using its centre
value outside the closed ball. Only its closed-ball restriction is characteristic data. -/
def orderNerveCharacteristicFunction  [PartialOrder P]
    {n} (s : (nerve P).nonDegenerate n) (x : Fin n → ℝ) : orderNerveRealization P :=
  if hx : x ∈ Metric.closedBall 0 1 then orderNerveClosedBallChart s ⟨x, hx⟩
  else orderNerveClosedBallChart s ⟨0, Metric.mem_closedBall_self (by norm_num)⟩

theorem orderNerveCharacteristicFunction_closedBall  [PartialOrder P]
    {n} (s : (nerve P).nonDegenerate n) x :
    orderNerveCharacteristicFunction s x.val = orderNerveClosedBallChart s x := by
  simp [orderNerveCharacteristicFunction]

theorem orderNerveCharacteristicFunction_injOn  [PartialOrder P]
    {n} (s : (nerve P).nonDegenerate n) :
    Set.InjOn (orderNerveCharacteristicFunction s) (Metric.ball 0 1) := fun x hx y hy h => congrArg Subtype.val (orderNerveClosedBallChart_injective s (by
    simpa  [orderNerveCharacteristicFunction_closedBall s ⟨x, Metric.ball_subset_closedBall hx⟩,
      orderNerveCharacteristicFunction_closedBall s ⟨y, Metric.ball_subset_closedBall hy⟩] using h))

/-- The genuine realization characteristic map as a PartialEquiv with open-ball source. -/
def orderNerveCharacteristicMap  [PartialOrder P]
    {n} (s : (nerve P).nonDegenerate n) : PartialEquiv (Fin n → ℝ) (orderNerveRealization P) :=
  (orderNerveCharacteristicFunction_injOn s).toPartialEquiv
    _ _

/-- The inverse characteristic map is continuous on its actual open-cell target. -/
theorem orderNerveCharacteristicMap_continuousOn_symm  [PartialOrder P]
    {n} (s : (nerve P).nonDegenerate n) :
    ContinuousOn (orderNerveCharacteristicMap s).symm (orderNerveCharacteristicMap s).target := by
  let e := orderNerveCharacteristicMap s
  let g : e.target → (Metric.closedBall 0 1 : Set (Fin n → ℝ)) := fun x =>
    ⟨e.symm x.val, Metric.ball_subset_closedBall (e.map_target x.property)⟩
  apply continuousOn_iff_continuous_restrict.mpr
  exact continuous_subtype_val.comp (by
    apply (((orderNerveClosedBallChart s).continuous.isClosedEmbedding
      (orderNerveClosedBallChart_injective s)).isEmbedding).isInducing.continuous_iff.mpr
    erw [(by
      funext x
      have h := orderNerveCharacteristicFunction_closedBall s (g x)
      change e (e.symm x.val) = _ at h
      simp_all : orderNerveClosedBallChart s ∘ g = Subtype.val)]
    exact continuous_subtype_val : Continuous g)

/-- Closed characteristic cells are precisely the canonical simplex images. -/
theorem orderNerveCharacteristicMap_closedCell  [PartialOrder P]
    {n} (s : (nerve P).nonDegenerate n) :
    orderNerveCharacteristicMap s '' Metric.closedBall 0 1 =
      Set.range (orderNerveRealizationSimplex P s.val) := by
  rw [← orderNerveClosedBallChart_range s]
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, (orderNerveCharacteristicFunction_closedBall s ⟨u, hu⟩).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u.val, u.property, orderNerveCharacteristicFunction_closedBall s u⟩

/-- The open characteristic cell consists exactly of the positive-coordinate simplex points. -/
theorem orderNerveCharacteristicMap_openCell  [PartialOrder P]
    {n} s :
    orderNerveCharacteristicMap s '' Metric.ball 0 1 =
      {x | ∃ z : SimplexCategory.toTop.obj ⦋n⦌,
        (∀ i, 0 < z.down.weights i) ∧ orderNerveRealizationSimplex P s.val z = x} := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    let v : (Metric.closedBall 0 1 : Set (Fin n → ℝ)) := ⟨u, Metric.ball_subset_closedBall hu⟩
    let z := (orderNerveSimplexClosedBallHomeomorph n).symm v
    refine ⟨ULift.up z, ?_, ?_⟩
    · apply (orderNerveSimplexClosedBallHomeomorph_positive_iff n z).mpr
      aesop
    · exact (orderNerveCharacteristicFunction_closedBall s v).symm
  · rintro ⟨z, hz, rfl⟩
    let u := orderNerveSimplexClosedBallHomeomorph n z.down
    refine ⟨u.val, (orderNerveSimplexClosedBallHomeomorph_positive_iff n z.down).mp hz, ?_⟩
    rw [show orderNerveCharacteristicMap s u.val = orderNerveClosedBallChart s u from
      orderNerveCharacteristicFunction_closedBall s u]
    change orderNerveRealizationSimplex P s.val
      _ = _
    aesop

open Topology
/-- The actual Mathlib realization of a poset nerve has the genuine CW structure
whose cells are its actual nondegenerate simplices. -/
instance orderNerveRealization_cwComplex (P : Type) [PartialOrder P] :
    CWComplex (Set.univ : Set (orderNerveRealization P)) where
  cell n := (nerve P).nonDegenerate n
  map _ s := orderNerveCharacteristicMap s
  source_eq _ s := rfl
  continuousOn _ s := by
      apply continuousOn_iff_continuous_restrict.mpr
      erw [(by
        grind [orderNerveCharacteristicFunction] : (Metric.closedBall 0 1).domRestrict
          (orderNerveCharacteristicFunction s) = orderNerveClosedBallChart s)]
      fun_prop
  continuousOn_symm _ s := orderNerveCharacteristicMap_continuousOn_symm s
  pairwiseDisjoint' := by
    intro a _ b _ hab
    apply Set.disjoint_left.mpr
    intro x hxa hxb
    rcases a with ⟨n, s⟩
    rcases b with ⟨m, t⟩
    dsimp only at hxa hxb
    rw [orderNerveCharacteristicMap_openCell] at hxa hxb
    obtain ⟨z, hz, hx⟩ := hxa
    obtain ⟨w, hw, hy⟩ := hxb
    have he := hx.trans hy.symm
    have hnm := orderNerveRealization_nonDegenerate_interior_dimension_eq s t z w hz hw he
    subst m
    have hst := orderNerveRealization_nonDegenerate_interior_eq s t z w hz hw he
    grind
  mapsTo' := by
    intro n s
    cases n with
    | zero =>
      refine ⟨fun _ => ∅, ?_⟩
      intro x hx
      have hx0 : x = 0 := Subsingleton.elim _ _
      have he := Metric.mem_sphere.mp hx
      simp_all
    | succ n =>
      obtain ⟨I, hI⟩ := (by
        obtain ⟨I, hI⟩ := orderNerveRealizationSimplex_boundary_finite_faces s
        refine ⟨I, ?_⟩
        intro x hx
        let u : (Metric.closedBall 0 1 : Set (Fin _ → ℝ)) := ⟨x, (Metric.sphere_subset_closedBall hx)⟩
        let z := (orderNerveSimplexClosedBallHomeomorph _).symm u
        obtain ⟨t, ht, w, hw⟩ := hI (ULift.up z) (by
          intro hp
          have hb := (orderNerveSimplexClosedBallHomeomorph_positive_iff _ z).mp hp
          rw [Homeomorph.apply_symm_apply] at hb
          have hl := Metric.mem_ball.mp hb
          rw [(Metric.mem_sphere.mp hx)] at hl
          exact (lt_irrefl _ hl))
        refine ⟨t, ht, ?_⟩
        rw [orderNerveCharacteristicMap_closedCell]
        exact ⟨w, hw.trans (orderNerveCharacteristicFunction_closedBall s u).symm⟩ : ∃ I : Finset ((nerve P).nonDegenerate n),
      ∀ x ∈ Metric.sphere (0 : Fin (n + 1) → ℝ) 1,
        ∃ t ∈ I, orderNerveCharacteristicMap s x ∈
          orderNerveCharacteristicMap t '' Metric.closedBall 0 1)
      let J  := fun m =>
        if h : m = n then h.symm ▸ I else ∅
      refine ⟨J, ?_⟩
      intro x hx
      obtain ⟨t, ht, hcell⟩ := hI x hx
      simp only [Set.mem_iUnion]
      refine ⟨n, Nat.lt_succ_self n, t, ?_, hcell⟩
      aesop
  closed' A _ h := by
    apply (orderNerveRealization_isClosed_iff_inter_simplex_range P A).mpr
    simp_all [orderNerveCharacteristicMap_closedCell]
  union' := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n, s, z, hz⟩ := orderNerveRealization_nonDegenerate_jointly_surjective P x
    apply Set.mem_iUnion.mpr
    refine ⟨n, Set.mem_iUnion.mpr ⟨s, ?_⟩⟩
    grind [orderNerveCharacteristicMap_closedCell]

end FiniteChains.Comb
namespace FiniteChains.Comb
open CategoryTheory Simplicial
/-- The canonical actual realization point of a poset vertex. -/
def orderNerveRealizationVertex  [PartialOrder P] (p : P) :
    orderNerveRealization P :=
  orderNerveRealizationSimplex P  (ComposableArrows.mk₀ p) default

/-- Every vertex of a simplex belongs to its actual canonical image. -/
theorem orderNerveRealizationVertex_mem_simplex  [PartialOrder P]
    {n} s (i : Fin (n.len + 1)) :
    ∃ z : SimplexCategory.toTop.obj n,
      orderNerveRealizationSimplex P s z = orderNerveRealizationVertex (s.obj i) := by
  let a : ⦋0⦌ ⟶ n := SimplexCategory.mkHom (OrderHom.const _ i)
  refine ⟨SimplexCategory.toTop.map a default, ?_⟩
  have h := congrArg (fun k => k default) (orderNerveRealizationSimplex_operator P a s)
  aesop

/-- Every actual simplex point is joined by a continuous path to each of its vertices. -/
theorem orderNerveRealizationSimplex_joined_vertex  [PartialOrder P]
    {n} s
    (z : SimplexCategory.toTop.obj n) (i : Fin (n.len + 1)) :
    Joined (orderNerveRealizationSimplex P s z) (orderNerveRealizationVertex (s.obj i)) := by
  obtain ⟨w, hw⟩ := orderNerveRealizationVertex_mem_simplex s i
  have h : Joined _ _ :=
    ⟨(PathConnectedSpace.joined z w).somePath.map
      (orderNerveRealizationSimplex P s).hom.continuous⟩
  grind

/-- Comparable poset vertices are joined in the actual realization. -/
theorem orderNerveRealizationVertex_joined_of_le  [PartialOrder P]
    {p q : P} (h : p ≤ q) : Joined (orderNerveRealizationVertex p) (orderNerveRealizationVertex q) := by
  let s := ComposableArrows.mk₁ (homOfLE h)
  let z : SimplexCategory.toTop.obj ⦋1⦌ := Classical.choice inferInstance
  exact (orderNerveRealizationSimplex_joined_vertex s z 0).symm.trans (orderNerveRealizationSimplex_joined_vertex s z 1)

/-- Actual realization vertices joined by a combinatorial edge path are topologically joined. -/
theorem orderNerveRealizationVertex_joined_of_isPath  [PartialOrder P]
    {a b : P} {p : List (OrdEdge P × Bool)}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a b) :
    Joined (orderNerveRealizationVertex a) (orderNerveRealizationVertex b) := by
  induction p generalizing a with
  | nil =>
    aesop
  | cons e p ih =>
    rcases hp with ⟨rfl, hp⟩
    have he : Joined
        (orderNerveRealizationVertex (P := P) (germSrc (orderCx P).src (orderCx P).tgt e))
        (orderNerveRealizationVertex  (germTgt (orderCx P).src (orderCx P).tgt e)) := by
      rcases e with ⟨e, o⟩
      cases o
      · exact (orderNerveRealizationVertex_joined_of_le e.property).symm
      · exact orderNerveRealizationVertex_joined_of_le e.property
    exact he.trans (ih hp)

/-- A nonempty combinatorially connected poset has path-connected actual realization. -/
theorem orderNerveRealization_pathConnectedSpace P [PartialOrder P] [Nonempty P]
    (hP : IsConnected (orderCx P)) : PathConnectedSpace (orderNerveRealization P) where
  nonempty := ⟨orderNerveRealizationVertex (Classical.choice (inferInstance : Nonempty P))⟩
  joined x y := by
    obtain ⟨n, s, z, hx⟩ := orderNerveRealizationSimplex_jointly_surjective P x
    obtain ⟨m, t, w, hy⟩ := orderNerveRealizationSimplex_jointly_surjective P y
    have hs := orderNerveRealizationSimplex_joined_vertex s z 0
    have ht := orderNerveRealizationSimplex_joined_vertex t w 0
    rw [hx] at hs
    rw [hy] at ht
    obtain ⟨p, hp⟩ := hP _ _
    exact hs.trans ((orderNerveRealizationVertex_joined_of_isPath hp).trans ht.symm)

open Topology
open scoped Classical
/-- Points of the actual realization whose barycentric coordinates vanish outside a vertex subset. -/
def orderNerveRealizationSupported P [PartialOrder P] (A : Set P) :
    Set (orderNerveRealization P) :=
  {x | ∀ p, p ∉ A → orderNerveRealizationCoordinates P x p = 0}

/-- A simplex supported on a vertex subset has its entire closed image supported there. -/
theorem orderNerveRealizationSimplex_supported  [PartialOrder P] A
    {n} (s : (nerve P).obj (Opposite.op n))
    (hs : ∀ i, s.obj i ∈ A) :
    Set.range (orderNerveRealizationSimplex P s) ⊆ orderNerveRealizationSupported P A := by
  rintro x ⟨z, rfl⟩ p hp
  have h := congrArg (fun k => k z)
    (orderNerveAffineRealization_simplex (fun q => if q = p then 1 else 0) s)
  change orderNerveRealizationCoordinates P (orderNerveRealizationSimplex P s z) p =
    _ at h
  have hn : ∀ i, s.obj i ≠ p := fun i he => hp (he ▸ hs i)
  simp_all [orderNerveAffineSimplex]

/-- The supported carrier is exactly the union of the open cells whose vertices are selected. -/
theorem orderNerveRealizationSupported_union P [PartialOrder P] A :
    ⋃ (n : ℕ) (s : {s : (nerve P).nonDegenerate n // ∀ i, s.val.obj i ∈ A}),
      orderNerveCharacteristicMap s.val '' Metric.ball 0 1 = orderNerveRealizationSupported P A := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    obtain ⟨s, hx⟩ := Set.mem_iUnion.mp hn
    apply orderNerveRealizationSimplex_supported A s.val.val s.property
    exact orderNerveCharacteristicMap_closedCell s.val ▸
      Set.image_mono Metric.ball_subset_closedBall hx
  · intro x hx
    obtain ⟨n, s, z, hz, he⟩ := orderNerveRealization_interior_cover P x
    apply Set.mem_iUnion.mpr
    refine ⟨n, Set.mem_iUnion.mpr ⟨⟨s, by
      intro i
      by_contra hi
      have hc := hx _ hi
      have hf := congrArg (fun k => k z)
        (orderNerveAffineRealization_simplex (fun q => if q = s.val.obj i then 1 else 0) s.val)
      change orderNerveRealizationCoordinates P (orderNerveRealizationSimplex P s.val z)
        _ =
        orderNerveAffineSimplex (fun q => if q = s.val.obj i then 1 else 0) s.val z at hf
      have hp := (orderNerveAffineSimplex_indicator_pos_iff s.val z hz _).mpr ⟨i, rfl⟩
      grind⟩, ?_⟩⟩
    rw [orderNerveCharacteristicMap_openCell]
    grind

/-- A genuine Mathlib CW subcomplex selecting all simplices supported on a vertex subset. -/
def orderNerveRealizationSubcomplex P [PartialOrder P] (A : Set P) :
    CWComplex.Subcomplex (Set.univ : Set (orderNerveRealization P)) :=
  CWComplex.Subcomplex.mk' Set.univ (orderNerveRealizationSupported P A)
    (fun n => setOf fun s : (nerve P).nonDegenerate n => ∀ i, s.val.obj i ∈ A)
    (by
      intro n s
      change orderNerveCharacteristicMap s.val '' Metric.closedBall 0 1 ⊆ _
      rw [orderNerveCharacteristicMap_closedCell]
      exact orderNerveRealizationSimplex_supported A s.val.val s.property)
    (by
      exact orderNerveRealizationSupported_union P A)

/-- Selecting more vertices enlarges the actual supported subcomplex. -/
theorem orderNerveRealizationSubcomplex_mono  [PartialOrder P]
    {A B} (h : A ⊆ B) :
    (orderNerveRealizationSubcomplex P A : Set (orderNerveRealization P)) ⊆
      orderNerveRealizationSubcomplex P B := fun x hx p hp => hx p fun ha => hp (h ha)

/-- The actual realization vertices have the expected indicator barycentric coordinates. -/
theorem orderNerveRealizationCoordinates_vertex  [PartialOrder P] p q :
    orderNerveRealizationCoordinates P (orderNerveRealizationVertex p) q =
      if p = q then 1 else 0 := by
  have h := congrArg (fun k => k default)
    (orderNerveAffineRealization_simplex (fun r => if r = q then 1 else 0)
       (ComposableArrows.mk₀ p))
  simp_all [orderNerveRealizationCoordinates, orderNerveRealizationVertex, orderNerveAffineSimplex]

/-- A realization vertex belongs to the supported subcomplex exactly when it is selected. -/
theorem orderNerveRealizationVertex_mem_subcomplex  [PartialOrder P]
    A p :
    orderNerveRealizationVertex p ∈ orderNerveRealizationSubcomplex P A ↔ p ∈ A := by
  constructor
  · intro hx
    by_contra hp
    have h := hx p hp
    simp_all [orderNerveRealizationCoordinates_vertex]
  · intro hp q hq
    grind [orderNerveRealizationCoordinates_vertex]

end FiniteChains.Comb
namespace FiniteChains.Comb
open CategoryTheory Simplicial
open scoped Classical
/-- Affine interpolation is natural under every actual realized monotone map. -/
theorem orderNerveAffineRealization_natural  [PartialOrder P] [PartialOrder Q]
    f hf (v : Q → ℝ) (x : orderNerveRealization P) :
    orderNerveAffineRealization v (orderNerveRealizationMap f hf x) =
      orderNerveAffineRealization (v ∘ f) x := by
  obtain ⟨n, s, z, hx⟩ := orderNerveRealizationSimplex_jointly_surjective P x
  have hn := congrArg (fun k => k z) (orderNerveRealizationSimplex_natural f hf s)
  have hq := congrArg (fun k => k z)
    (orderNerveAffineRealization_simplex v ((nerveMap hf.functor).app _ s))
  have hp := congrArg (fun k => k z) (orderNerveAffineRealization_simplex (v ∘ f) s)
  aesop

/-- An injective monotone map preserves each actual barycentric coordinate at its image vertex. -/
theorem orderNerveRealizationCoordinates_map_injective 
    [PartialOrder P] [PartialOrder Q] f hf
    (hi : Function.Injective f) x p :
    orderNerveRealizationCoordinates Q (orderNerveRealizationMap f hf x) (f p) =
      orderNerveRealizationCoordinates P x p := by
  change orderNerveAffineRealization _
    _ = _
  rw [orderNerveAffineRealization_natural]
  have hv : (fun q  => if q = f p then (1 : ℝ) else 0) ∘ f =
      fun q  => if q = p then 1 else 0 := by
    grind
  aesop

/-- Injective monotone maps induce injective maps of the actual geometric realizations. -/
theorem orderNerveRealizationMap_injective  [PartialOrder P] [PartialOrder Q]
    (f : P → Q) hf (hi : Function.Injective f) :
    Function.Injective (orderNerveRealizationMap f hf) := by
  intro x y h
  apply orderNerveRealizationCoordinates_injective P
  funext p
  have hc := congrArg (fun z => orderNerveRealizationCoordinates Q z (f p)) h
  grind [orderNerveRealizationCoordinates_map_injective]

/-- Vertices outside the image of a monotone map have zero coordinate in its realization. -/
theorem orderNerveRealizationCoordinates_map_outside 
    [PartialOrder P] [PartialOrder Q] f hf
    (x : orderNerveRealization P) q (hq : q ∉ Set.range f) :
    orderNerveRealizationCoordinates Q (orderNerveRealizationMap f hf x) q = 0 := by
  change orderNerveAffineRealization _
    _ = 0
  rw [orderNerveAffineRealization_natural]
  obtain ⟨n, s, z, hx⟩ := orderNerveRealizationSimplex_jointly_surjective P x
  have he := congrArg (fun k => k z)
    (orderNerveAffineRealization_simplex ((fun r  => if r = q then 1 else 0) ∘ f) s)
  simp_all [orderNerveAffineSimplex]

/-- The image of a realized monotone map lies in the genuine CW subcomplex
supported on its image vertices. -/
theorem orderNerveRealizationMap_mem_subcomplex 
    [PartialOrder P] [PartialOrder Q] f hf
    (x : orderNerveRealization P) :
    orderNerveRealizationMap f hf x ∈
      (orderNerveRealizationSubcomplex Q (Set.range f) : Set _) := by
  intro q hq
  grind [orderNerveRealizationCoordinates_map_outside]

/-- Lift a simplex whose vertices lie in a subset to the induced subposet. -/
def orderNerveSimplexSubtype {P : Type} [PartialOrder P] (A : Set P)
    {n} (s : (nerve P).obj (Opposite.op n))
    (hs : ∀ i, s.obj i ∈ A) : (nerve A).obj (Opposite.op n) where
  obj i := ⟨s.obj i, hs i⟩
  map h := homOfLE (leOfHom (s.map h))

/-- Realizing the induced subposet has exactly the supported CW subcomplex as its image. -/
theorem orderNerveRealizationSubtype_range  [PartialOrder P] (A : Set P) :
    Set.range (orderNerveRealizationMap (Subtype.val : A → P)
      fun _ _ h => h) =
      orderNerveRealizationSubcomplex P A := by
  apply Set.Subset.antisymm
  · rintro x ⟨y, rfl⟩
    have h := orderNerveRealizationMap_mem_subcomplex Subtype.val
      (fun _ _ h => h) y
    simp_all
  · intro x hx
    change x ∈ orderNerveRealizationSupported P A at hx
    rw [← orderNerveRealizationSupported_union P A] at hx
    obtain ⟨n, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨s, hx⟩ := Set.mem_iUnion.mp hx
    rw [orderNerveCharacteristicMap_openCell] at hx
    obtain ⟨z, _, hz⟩ := hx
    let t := orderNerveSimplexSubtype A s.val.val s.property
    refine ⟨orderNerveRealizationSimplex A t z, ?_⟩
    have ht : (nerveMap (show Monotone Subtype.val from
        fun _ _ h => h).functor).app _ t = s.val.val := by
      rfl
    have he := congrArg (fun k => k z)
      (orderNerveRealizationSimplex_natural Subtype.val
        (fun _ _ h => h) t)
    change orderNerveRealizationMap _ _ (orderNerveRealizationSimplex A t z) =
      _ at he
    grind

open Topology
/-- A lifted simplex realizes to the original simplex under subtype inclusion. -/
theorem orderNerveRealizationSimplex_subtype  [PartialOrder P] (A : Set P)
    {n} s
    hs (z : SimplexCategory.toTop.obj n) :
    orderNerveRealizationMap Subtype.val (fun _ _ h => h)
      (orderNerveRealizationSimplex A (orderNerveSimplexSubtype A s hs) z) =
      orderNerveRealizationSimplex P s z := by
  have ht : (nerveMap (show Monotone Subtype.val from
      fun _ _ h => h).functor).app _ (orderNerveSimplexSubtype A s hs) = s := by
    rfl
  have he := congrArg (fun k => k z)
    (orderNerveRealizationSimplex_natural Subtype.val
      (fun _ _ h => h) (orderNerveSimplexSubtype A s hs))
  simp_all

/-- The actual realization inclusion of an induced subposet is a closed embedding. -/
theorem orderNerveRealizationSubtype_isClosedEmbedding {P : Type} [PartialOrder P]
    (A : Set P) :
    IsClosedEmbedding (orderNerveRealizationMap (Subtype.val : A → P) (fun _ _ h => h)) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap
    (orderNerveRealizationMap Subtype.val _).hom.continuous
    (orderNerveRealizationMap_injective Subtype.val
      _ Subtype.val_injective)
    (by
      intro B hB
      let f := orderNerveRealizationMap (Subtype.val : A → P) (fun _ _ h => h)
      apply (CWComplex.closed (orderNerveRealizationSubcomplex P A)
        _ ?_).mpr
      · intro n j
        change IsClosed (f '' B ∩ orderNerveCharacteristicMap j.val '' Metric.closedBall 0 1)
        erw [orderNerveCharacteristicMap_closedCell]
        haveI : CompactSpace (SimplexCategory.toTop.obj (SimplexCategory.mk n)) :=
          inferInstanceAs (CompactSpace (ULift.{0} (Convexity.StdSimplex ℝ _)))
        let t := orderNerveSimplexSubtype A j.val.val j.property
        erw [(by
          ext x
          constructor
          · rintro ⟨⟨y, hy, hxy⟩, ⟨z, hzx⟩⟩
            refine ⟨z, ?_, hzx⟩
            change orderNerveRealizationSimplex A t z ∈ B
            erw [orderNerveRealizationMap_injective Subtype.val
              _ Subtype.val_injective (by
              grind [orderNerveRealizationSimplex_subtype] : f (orderNerveRealizationSimplex A t z) = f y)]
            exact hy
          grind [orderNerveRealizationSimplex_subtype] : f '' B ∩ _ =
            orderNerveRealizationSimplex P j.val.val ''
              (orderNerveRealizationSimplex A t ⁻¹' B))]
        exact ((hB.preimage (orderNerveRealizationSimplex A t).hom.continuous).isCompact.image
          (orderNerveRealizationSimplex P j.val.val).hom.continuous).isClosed
      · rintro x ⟨y, _, rfl⟩
        have h := orderNerveRealizationMap_mem_subcomplex Subtype.val
          (fun _ _ h => h) y
        aesop)

/-- The induced-subposet realization is homeomorphic to the genuine supported CW carrier. -/
def orderNerveRealizationSubtypeHomeomorph  [PartialOrder P]
    (A : Set P) : orderNerveRealization A ≃ₜ
      (orderNerveRealizationSubcomplex P A : Set (orderNerveRealization P)) :=
  (orderNerveRealizationSubtype_isClosedEmbedding A).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (orderNerveRealizationSubtype_range A))

/-- The carrier homeomorphism is the actual realized inclusion on points. -/
theorem orderNerveRealizationSubtypeHomeomorph_coe  [PartialOrder P]
    (A : Set P) x :
    (orderNerveRealizationSubtypeHomeomorph A x).val =
      orderNerveRealizationMap Subtype.val (fun _ _ h => h) x := by
  rfl

end FiniteChains.Comb
namespace FiniteChains.Comb
open CategoryTheory Topology
/-- The actual realized poset nerve, with its proved topology, CW structure,
connectedness and dimension, is a genuine two-complex of the submission statement. -/
def orderNerveTwoComplex (P : Type) [PartialOrder P] [Nonempty P]
    [(nerve P).HasDimensionLE 2] (hP : IsConnected (orderCx P)) : Whitehead.TwoComplex := by
  letI : PathConnectedSpace (orderNerveRealization P) := orderNerveRealization_pathConnectedSpace P hP
  exact
    { space := orderNerveRealization P
      topology := inferInstance
      hausdorff := inferInstance
      cw := inferInstance
      connected := inferInstance
      dimension := fun n hn => by
        constructor
        intro s
        exact (not_le_of_gt hn) ((nerve P).dim_le_of_nonDegenerate s 2) }

open Simplicial
open scoped Classical
/-- Actual realization maps compose as the underlying monotone maps do. -/
theorem orderNerveRealizationMap_comp 
    [PartialOrder P] [PartialOrder Q] [PartialOrder R]
    f hf (g : Q → R) hg
    (x : orderNerveRealization P) :
    orderNerveRealizationMap g hg (orderNerveRealizationMap f hf x) =
      orderNerveRealizationMap _ (hg.comp hf) x := by
  change (_ ≫
    SSet.toTop.map _) x = _
  erw [← Functor.map_comp]
  rfl

end FiniteChains.Comb
namespace FiniteChains.Comb
open CategoryTheory Opposite AlgebraicTopology TopologicalSingular
open scoped Simplicial

/-- The actual continuous singular simplex associated with an order simplex. -/
def orderNerveSingularSimplex  [PartialOrder P]
    {n} (s : (nerve P).obj (op ⦋n⦌)) :
    Simplex (orderNerveRealization P) n :=
  (simplicesMathlibIso _).inv.app _
    ((orderNerveRealizationUnit P).app _ s)

theorem orderNerveSingularSimplex_supported  [PartialOrder P]
    {n} A s
    (hs : ∀ i, s.obj i ∈ A) (z : Domain n) :
    orderNerveSingularSimplex s z ∈ (orderNerveRealizationSubcomplex P A :
      Set _) := orderNerveRealizationSimplex_supported A s hs ⟨_, rfl⟩

/-- The canonical chain comparison, with explicit continuous simplices as basis. -/
def orderNerveExplicitSingularMap P [PartialOrder P] :
    AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P) ⟶ complex (orderNerveRealization P) :=
  orderNerveRealizationChainComparison P ≫ (freeComplexMathlibIso _).inv

theorem orderNerveExplicitSingularMap_single  [PartialOrder P]
    n s r :
    (orderNerveExplicitSingularMap P).f n (Finsupp.single s r) =
      Finsupp.single (orderNerveSingularSimplex s) r := by
  change Finsupp.mapDomain _ (Finsupp.mapDomain _ _) = _
  aesop

end FiniteChains.Comb
namespace FiniteChains.PresModel
variable {α J : Type u}

/-- Nonempty attaching-word representatives, using a cancelling pair. -/
def presNonemptyWords (ρ : J → FreeGroup α) (a : α) (j : J) :
    List (α × Bool) := presWords ρ j ++ [(a, true), (a, false)]

theorem presNonemptyWords_ne_nil ρ (a : α) (j : J) :
    presNonemptyWords ρ a j ≠ [] := by
  simp [presNonemptyWords]

theorem mk_presNonemptyWords ρ (a : α) (j : J) :
    FreeGroup.mk (presNonemptyWords ρ a j) = ρ j := by
  rw [presNonemptyWords, ← FreeGroup.mul_mk, (by
    change FreeGroup.of a * (FreeGroup.of a)⁻¹ = 1
    simp : FreeGroup.mk [(a, true), (a, false)] = 1), mul_one, mk_presWords]

end FiniteChains.PresModel
namespace FiniteChains.Davis
open RACG Mirror
/-! Read actual codimension-one face incidences in the collapse's coordinate indices. -/
variable {V : Type} [Fintype V] [DecidableEq V] {A : CommRel V}

theorem mem_cofaces_of_coordinateFace  {c d : Cube V}
    (hface : CoordinateFace c d) (hc : (freeSet c).card = 2)
    (hd : (freeSet d).card = 3) (hL : freeSet d ∈ L.faces) : d ∈ cofaces L c := by
  classical
  have hsub : freeSet c ⊆ freeSet d := by
    intro v hv
    rcases hface v with h | h
    all_goals simp_all
  have hcard : (freeSet d \ freeSet c).card = 1 := by
    grind
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
  have hset : freeSet d = insert j (freeSet c) := by
    ext v
    constructor
    · intro hv
      by_cases hvc : v ∈ freeSet c
      · exact Finset.mem_insert_of_mem hvc
      · have hm  := Finset.mem_sdiff.mpr ⟨hv, hvc⟩
        grind
    grind
  apply mem_cofaces.mpr
  refine ⟨j, fun h => (Finset.mem_sdiff.mp
    (hj ▸ Finset.mem_singleton_self j)).2 (mem_freeSet.mpr h), hset ▸ hL, ?_⟩
  funext v
  by_cases hvj : v = j
  · subst v
    simpa using mem_freeSet.mp (Finset.mem_sdiff.mp
    (hj ▸ Finset.mem_singleton_self j)).1
  · rw [Function.update_of_ne hvj]
    by_cases hvd : v ∈ freeSet d
    · grind [freeSet]
    · exact ((hface v).resolve_left fun h => hvd (mem_freeSet.mpr h)).symm

theorem truncatedCell_inc_of_le  (c : TruncatedCell A) d
    (hcd : c ≤ Sum.inl d) (hc : truncatedCellDimension c = 2)
    (hd : d.1.spx.card = 3) (hL : d.1.spx ∈ L.faces) :
    qCubeToCoordinate d.1 ∈ spineInc L (truncatedFaceIndex c) := by
  classical
  cases c with
  | inl c =>
    have hf := (qCubeToCoordinate_face_iff c.1 d.1).mp hcd
    have hdim : (freeSet (qCubeToCoordinate c.1)).card = 2 := by
      aesop
    simp_all [spineInc, truncatedFaceIndex, mem_cofaces_of_coordinateFace]
  | inr σ =>
    have hσ : σ.1.card = 3 := by
      change σ.1.card - 1 = 2 at hc
      omega
    have he  :=
      Finset.eq_of_subset_of_card_le hcd.1 (by omega)
    have ht : IsTri L σ.1 := ⟨he ▸ hL, hσ⟩
    have hz := qCubeToCoordinate_sgn_zero d.1 hcd.2
    simp_all [spineInc, truncatedFaceIndex]

theorem truncatedCell_le_of_inc  c (d : QOld A)
    (hi : qCubeToCoordinate d.1 ∈ spineInc L (truncatedFaceIndex c)) :
    c ≤ Sum.inl d := by
  classical
  cases c with
  | inl c =>
    obtain ⟨j, _, _, he⟩ := mem_cofaces.mp (by
      grind [spineInc, truncatedFaceIndex] : qCubeToCoordinate d.1 ∈ cofaces L (qCubeToCoordinate c.1))
    apply (qCubeToCoordinate_face_iff c.1 d.1).mpr
    intro v
    rw [he]
    grind
  | inr σ =>
    have he : qCubeToCoordinate d.1 = posCube σ.1 := by
      grind [spineInc, truncatedFaceIndex]
    have hs  := by
      simpa using congrArg freeSet he
    apply (cut_le_old_coordinate_iff σ d).mpr
    simp_all

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Mirror Comb
/-! Concrete fillings of the cut-surface loops in the full cube quotient. -/
variable {V : Type u} [DecidableEq V] (A : CommRel V)

/-- Restore the deleted all-positive corner of the cube quotient. -/
def positiveCorner : QCube A :=
  ⟨∅, 0, by simp [IsSimplex], fun _ _ => rfl⟩

/-- The actual surface inclusion in the full cube quotient. -/
def surfaceFullCube (σ : NeSpx A) : QCube A := (posQCube σ).val

theorem surfaceFullCube_monotone : Monotone (surfaceFullCube A) :=
  posQCube_monotone

theorem positiveCorner_le_surface σ :
    positiveCorner A ≤ surfaceFullCube A σ :=
  ⟨Finset.empty_subset _, fun _ _ => rfl⟩

/-- Every actual surface loop contracts through the restored positive corner. -/
theorem surfaceFullCube_loop_null {σ : NeSpx A}
    {p}
    (hp : IsPath (orderCx _).src (orderCx (NeSpx A)).tgt p σ σ) :
    Htpy _ (surfaceFullCube A σ) (surfaceFullCube A σ)
      (mapPath (orderCxMap _ (surfaceFullCube_monotone A)) p) [] :=
  htpy_nil_mapPath_of_const_le _ _
    (positiveCorner_le_surface A) hp

end FiniteChains.Davis
