module

public import RequestProject.OrderHomology
public import RequestProject.OrderPaths

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open scoped Classical

namespace FiniteChains.Comb

section

open CategoryTheory Simplicial Opposite
variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

/-- The triangle dictionary commutes with the actual Mathlib nerve map. -/
theorem ordTriNerveEquiv_map f hf t :
    ordTriNerveEquiv Q ((orderCxMap f hf).onF t) =
      (nerveMap hf.functor).app (op ⦋2⦌) (ordTriNerveEquiv P t) := by
  apply CategoryTheory.Functor.ext fun i => by fin_cases i <;> rfl

/-- The tetrahedron dictionary commutes with the actual Mathlib nerve map. -/
theorem ordTetNerveEquiv_map f hf t :
    ordTetNerveEquiv Q (ordTetMap f hf t) =
      (nerveMap hf.functor).app (op ⦋3⦌) (ordTetNerveEquiv P t) := by
  apply CategoryTheory.Functor.ext fun i => by fin_cases i <;> rfl

/-- The actual Mathlib simplicial-module map induced by a monotone map. -/
def mathlibOrderNerveModuleMap (f : P → Q) (hf : Monotone f) :=
  CategoryTheory.Functor.whiskerRight (nerveMap hf.functor) (ModuleCat.free ℤ)

/-- The actual Mathlib chain map induced by a monotone map. -/
def mathlibOrderNerveChainMap (f : P → Q) hf :=
  AlgebraicTopology.AlternatingFaceMapComplex.map (mathlibOrderNerveModuleMap f hf)

/-- The actual cellular two-chain pushforward is the actual Mathlib chain map
under the proved order-simplex coordinates. -/
theorem mathlibOrderNerveChainMap_two f hf
    c :
    ((mathlibOrderNerveChainMap f hf).f 2).hom
      (Finsupp.mapDomain (ordTriNerveEquiv P) c) =
        Finsupp.mapDomain (ordTriNerveEquiv Q) (chain2 (orderCxMap f hf) c) := by
  change Finsupp.mapDomain ((nerveMap hf.functor).app (op ⦋2⦌))
    (Finsupp.mapDomain (ordTriNerveEquiv P) c) =
      Finsupp.mapDomain (ordTriNerveEquiv Q)
        (Finsupp.mapDomain (orderCxMap f hf).onF c)
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  apply Finsupp.mapDomain_congr
  intro t _
  exact (ordTriNerveEquiv_map f hf t).symm

/-- The actual three-chain dictionary also commutes with the actual Mathlib chain map. -/
theorem mathlibOrderNerveChainMap_three f hf
    c :
    ((mathlibOrderNerveChainMap f hf).f 3).hom
      (Finsupp.mapDomain (ordTetNerveEquiv P) c) =
        Finsupp.mapDomain (ordTetNerveEquiv Q)
          (Finsupp.mapDomain (ordTetMap f hf) c) := by
  change Finsupp.mapDomain ((nerveMap hf.functor).app (op ⦋3⦌))
    (Finsupp.mapDomain (ordTetNerveEquiv P) c) =
      Finsupp.mapDomain (ordTetNerveEquiv Q)
        (Finsupp.mapDomain (ordTetMap f hf) c)
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  apply Finsupp.mapDomain_congr
  intro t _
  exact (ordTetNerveEquiv_map f hf t).symm

end

section

open CategoryTheory

section
variable (P : Type) [PartialOrder P]

/-- The actual Mathlib geometric realization of the actual poset nerve. -/
def orderNerveRealization := SSet.toTop.obj (nerve P)

/-- The canonical actual map from the poset nerve to the singular set of its realization. -/
def orderNerveRealizationUnit :=
  sSetTopAdj.unit.app (nerve P)

/-- Free integral chains on the actual singular simplicial set of the realization. -/
def orderNerveRealizationSingularModule :=
  TopCat.toSSet.obj (orderNerveRealization P) ⋙ ModuleCat.free ℤ

/-- The actual realization-unit chain map into the free singular chains. -/
def orderNerveRealizationChainComparison :=
  AlgebraicTopology.AlternatingFaceMapComplex.map
    (CategoryTheory.Functor.whiskerRight (orderNerveRealizationUnit P) (ModuleCat.free ℤ))

/-- The canonical comparison on actual categorical second homology. -/
def orderNerveRealizationH2Comparison :=
  (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
    (orderNerveRealizationChainComparison P)

variable {P} {Q : Type} [PartialOrder Q]

/-- The actual realized map induced by a monotone map of posets. -/
def orderNerveRealizationMap (f : P → Q) (hf : Monotone f) :
    orderNerveRealization P ⟶ orderNerveRealization Q :=
  SSet.toTop.map (nerveMap hf.functor)

/-- The canonical realization-unit comparison is natural under actual monotone maps. -/
theorem orderNerveRealizationUnit_natural f hf :
    nerveMap hf.functor ≫ orderNerveRealizationUnit Q =
      orderNerveRealizationUnit P ≫ TopCat.toSSet.map (orderNerveRealizationMap f hf) :=
  sSetTopAdj.unit.naturality (nerveMap hf.functor)

/-- The actual chain map on the free singular chains induced by the realized map. -/
def orderNerveRealizationSingularChainMap (f : P → Q) hf :=
  AlgebraicTopology.AlternatingFaceMapComplex.map
    (CategoryTheory.Functor.whiskerRight
      (TopCat.toSSet.map (orderNerveRealizationMap f hf)) (ModuleCat.free ℤ))

/-- The actual realization comparison is natural on the actual chain complexes. -/
theorem orderNerveRealizationChainComparison_natural f hf :
    mathlibOrderNerveChainMap f hf ≫ orderNerveRealizationChainComparison Q =
      orderNerveRealizationChainComparison P ≫ orderNerveRealizationSingularChainMap f hf := by
  change (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat ℤ)).map _ ≫
      (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat ℤ)).map _ =
    (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat ℤ)).map _ ≫
      (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat ℤ)).map _
  dsimp only [mathlibOrderNerveModuleMap]
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.whiskerRight_comp,
    ← CategoryTheory.Functor.whiskerRight_comp, orderNerveRealizationUnit_natural]

/-- Naturality also holds on actual categorical second homology. -/
theorem orderNerveRealizationH2Comparison_natural f hf :
    (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
        (mathlibOrderNerveChainMap f hf) ≫ orderNerveRealizationH2Comparison Q =
      orderNerveRealizationH2Comparison P ≫
        (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
          (orderNerveRealizationSingularChainMap f hf) := by
  erw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    orderNerveRealizationChainComparison_natural]

end

/-- The canonical continuous simplex in the actual geometric realization, obtained
by realizing the Yoneda map of a nerve simplex. -/
def orderNerveRealizationSimplex (P : Type) [PartialOrder P]
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n)) :
    SimplexCategory.toTop.obj n ⟶ orderNerveRealization P :=
  SSet.toTopSimplex.inv.app n ≫ SSet.toTop.map (SSet.yonedaEquiv.symm s)

/-- Realized simplex maps commute with actual monotone maps of posets. -/
theorem orderNerveRealizationSimplex_natural {P Q : Type} [PartialOrder P]
    [PartialOrder Q] f hf {n : SimplexCategory}
    (s : (nerve P).obj (Opposite.op n)) :
    orderNerveRealizationSimplex P s ≫ orderNerveRealizationMap f hf =
      orderNerveRealizationSimplex Q ((nerveMap hf.functor).app _ s) := by
  unfold orderNerveRealizationSimplex orderNerveRealizationMap
  rw [Category.assoc, ← Functor.map_comp]
  congr 2

/-- Canonical realized simplices respect every simplex operator, including faces
and degeneracies. This is the attaching-map compatibility for the realization. -/
theorem orderNerveRealizationSimplex_operator (P : Type) [PartialOrder P]
    {m n : SimplexCategory} (a : m ⟶ n) (s : (nerve P).obj (Opposite.op n)) :
    SimplexCategory.toTop.map a ≫ orderNerveRealizationSimplex P s =
      orderNerveRealizationSimplex P ((nerve P).map a.op s) := by
  unfold orderNerveRealizationSimplex
  rw [← Category.assoc, SSet.toTopSimplex.inv.naturality a, Category.assoc,
    Functor.comp_map, ← Functor.map_comp]
  congr 2

/-- Every point of the actual realization lies in a canonical realized simplex. -/
theorem orderNerveRealizationSimplex_jointly_surjective P [PartialOrder P]
    x :
    ∃ (n : SimplexCategory) (s : (nerve P).obj (Opposite.op n))
      (z : SimplexCategory.toTop.obj n), orderNerveRealizationSimplex P s z = x := by
  letI := sSetTopAdj.leftAdjoint_preservesColimits
  have hc := CategoryTheory.Limits.isColimitOfPreserves SSet.toTop
    (CategoryTheory.Presheaf.colimitOfRepresentable (nerve P))
  have ht := CategoryTheory.Limits.isColimitOfPreserves (CategoryTheory.forget TopCat) hc
  obtain ⟨j, y, hy⟩ := CategoryTheory.Limits.Types.jointly_surjective_of_isColimit ht x
  refine ⟨j.unop.1.unop, j.unop.2, SSet.toTopSimplex.hom.app _ y, ?_⟩
  change SSet.toTop.map (SSet.yonedaEquiv.symm j.unop.2)
      (SSet.toTopSimplex.inv.app _ (SSet.toTopSimplex.hom.app _ y)) = x
  have hi := congrArg (fun k => k y) (SSet.toTopSimplex.hom_inv_id_app j.unop.1.unop)
  erw [hi]
  exact hy

/-- Continuity on the actual realization is detected by its canonical continuous simplices. -/
theorem orderNerveRealization_continuous_iff P [PartialOrder P]
    {X : Type*} [TopologicalSpace X] (f : orderNerveRealization P → X) :
    Continuous f ↔ ∀ n (s : (nerve P).obj (Opposite.op n)),
      Continuous (f ∘ orderNerveRealizationSimplex P s) := by
  constructor
  · intro h n s
    exact h.comp (orderNerveRealizationSimplex P s).hom.continuous
  · intro h
    letI := sSetTopAdj.leftAdjoint_preservesColimits
    have hc := CategoryTheory.Limits.isColimitOfPreserves SSet.toTop
      (CategoryTheory.Presheaf.colimitOfRepresentable (nerve P))
    apply (TopCat.continuous_iff_of_isColimit _ hc f).mpr
    intro j
    have hj := (h j.unop.1.unop j.unop.2).comp
      (SSet.toTopSimplex.hom.app j.unop.1.unop).hom.continuous
    convert hj using 1
    all_goals try rfl
    funext y
    change f (SSet.toTop.map (SSet.yonedaEquiv.symm j.unop.2) y) =
      f (SSet.toTop.map (SSet.yonedaEquiv.symm j.unop.2)
        (SSet.toTopSimplex.inv.app j.unop.1.unop
          (SSet.toTopSimplex.hom.app j.unop.1.unop y)))
    have hi := congrArg (fun k => k y) (SSet.toTopSimplex.hom_inv_id_app j.unop.1.unop)
    change SSet.toTopSimplex.inv.app j.unop.1.unop
      (SSet.toTopSimplex.hom.app j.unop.1.unop y) = y at hi
    rw [hi]

/-- The actual realization has the weak topology defined by its canonical simplices. -/
theorem orderNerveRealization_isOpen_iff P [PartialOrder P]
    U :
    IsOpen U ↔ ∀ n (s : (nerve P).obj (Opposite.op n)),
      IsOpen (orderNerveRealizationSimplex P s ⁻¹' U) := by
  constructor
  · intro h n s
    exact h.preimage (orderNerveRealizationSimplex P s).hom.continuous
  · intro h
    letI := sSetTopAdj.leftAdjoint_preservesColimits
    have hc := CategoryTheory.Limits.isColimitOfPreserves SSet.toTop
      (CategoryTheory.Presheaf.colimitOfRepresentable (nerve P))
    apply (TopCat.isOpen_iff_of_isColimit _ hc U).mpr
    intro j
    have hj := (h j.unop.1.unop j.unop.2).preimage
      (SSet.toTopSimplex.hom.app j.unop.1.unop).hom.continuous
    convert hj using 1
    all_goals try rfl
    ext y
    change SSet.toTop.map (SSet.yonedaEquiv.symm j.unop.2) y ∈ U ↔
      SSet.toTop.map (SSet.yonedaEquiv.symm j.unop.2)
        (SSet.toTopSimplex.inv.app j.unop.1.unop
          (SSet.toTopSimplex.hom.app j.unop.1.unop y)) ∈ U
    have hi := congrArg (fun k => k y) (SSet.toTopSimplex.hom_inv_id_app j.unop.1.unop)
    change SSet.toTopSimplex.inv.app j.unop.1.unop
      (SSet.toTopSimplex.hom.app j.unop.1.unop y) = y at hi
    rw [hi]

/-- Closedness on the actual realization is detected simplex by simplex. -/
theorem orderNerveRealization_isClosed_iff P [PartialOrder P]
    U :
    IsClosed U ↔ ∀ n (s : (nerve P).obj (Opposite.op n)),
      IsClosed (orderNerveRealizationSimplex P s ⁻¹' U) := by
  simpa only [← isOpen_compl_iff, Set.preimage_compl] using
    orderNerveRealization_isOpen_iff P Uᶜ

end

section

open CategoryTheory Simplicial

/-- The canonical actual realization point of a poset vertex. -/
def orderNerveRealizationVertex {P : Type} [PartialOrder P] (p : P) :
    orderNerveRealization P :=
  orderNerveRealizationSimplex P (ComposableArrows.mk₀ p) default

/-- Every vertex of a simplex belongs to its actual canonical image. -/
theorem orderNerveRealizationVertex_mem_simplex {P : Type} [PartialOrder P]
    {n : SimplexCategory} s i :
    ∃ z : SimplexCategory.toTop.obj n,
      orderNerveRealizationSimplex P s z = orderNerveRealizationVertex (s.obj i) := by
  let a : ⦋0⦌ ⟶ n := SimplexCategory.mkHom (OrderHom.const _ i)
  refine ⟨SimplexCategory.toTop.map a default, ?_⟩
  have h := congrArg (fun k => k default) (orderNerveRealizationSimplex_operator P a s)
  assumption

/-- Every actual simplex point is joined by a continuous path to each of its vertices. -/
theorem orderNerveRealizationSimplex_joined_vertex {P : Type} [PartialOrder P]
    {n : SimplexCategory} s
    (z : SimplexCategory.toTop.obj n) i :
    Joined (orderNerveRealizationSimplex P s z) (orderNerveRealizationVertex (s.obj i)) := by
  obtain ⟨w, hw⟩ := orderNerveRealizationVertex_mem_simplex s i
  have h : Joined (orderNerveRealizationSimplex P s z) (orderNerveRealizationSimplex P s w) :=
    ⟨(PathConnectedSpace.joined z w).somePath.map
      (orderNerveRealizationSimplex P s).hom.continuous⟩
  simp_all

/-- Comparable poset vertices are joined in the actual realization. -/
theorem orderNerveRealizationVertex_joined_of_le {P : Type} [PartialOrder P]
    {p q : P} (h : p ≤ q) : Joined (orderNerveRealizationVertex p) (orderNerveRealizationVertex q) := by
  let s := ComposableArrows.mk₁ (homOfLE h)
  let z : SimplexCategory.toTop.obj ⦋1⦌ := Classical.choice inferInstance
  have hp := orderNerveRealizationSimplex_joined_vertex s z 0
  have hq := orderNerveRealizationSimplex_joined_vertex s z 1
  exact hp.symm.trans hq

/-- Actual realization vertices joined by a combinatorial edge path are topologically joined. -/
theorem orderNerveRealizationVertex_joined_of_isPath {P : Type} [PartialOrder P]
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
        (orderNerveRealizationVertex (germTgt (orderCx P).src (orderCx P).tgt e)) := by
      rcases e with ⟨e, o⟩
      cases o
      · exact (orderNerveRealizationVertex_joined_of_le e.property).symm
      · exact orderNerveRealizationVertex_joined_of_le e.property
    exact he.trans (ih hp)

/-- A nonempty combinatorially connected poset has path-connected actual realization. -/
theorem orderNerveRealization_pathConnectedSpace P [PartialOrder P] [Nonempty P]
    (hP : IsConnected (orderCx P)) : PathConnectedSpace (orderNerveRealization P) where
  nonempty := ⟨orderNerveRealizationVertex (Classical.choice inferInstance)⟩
  joined x y := by
    obtain ⟨n, s, z, hx⟩ := orderNerveRealizationSimplex_jointly_surjective P x
    obtain ⟨m, t, w, hy⟩ := orderNerveRealizationSimplex_jointly_surjective P y
    have hs := orderNerveRealizationSimplex_joined_vertex s z 0
    have ht := orderNerveRealizationSimplex_joined_vertex t w 0
    rw [hx] at hs
    rw [hy] at ht
    obtain ⟨p, hp⟩ := hP (s.obj 0) (t.obj 0)
    exact hs.trans ((orderNerveRealizationVertex_joined_of_isPath hp).trans ht.symm)

end

section

open CategoryTheory

/-- Affine interpolation of vertex values on a genuine topological nerve simplex. -/
def orderNerveAffineSimplex {P : Type} [PartialOrder P] (v : P → ℝ)
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n)) :
    C(SimplexCategory.toTop.obj n, ℝ) where
  toFun z := ∑ i, z.down.weights i * v (s.obj i)
  continuous_toFun := by
    fun_prop

/-- Affine interpolation respects every actual topological simplex operator. -/
theorem orderNerveAffineSimplex_operator {P : Type} [PartialOrder P] v
    {m n : SimplexCategory} (a : m ⟶ n) s
    z :
    orderNerveAffineSimplex v s (SimplexCategory.toTop.map a z) =
      orderNerveAffineSimplex v ((nerve P).map a.op s) z := by
  change (∑ j, (Finsupp.mapDomain a.toOrderHom z.down.weights) j * v (s.obj j)) =
    ∑ i, z.down.weights i * v (s.obj (a.toOrderHom i))
  have hw : (fun j => (Finsupp.mapDomain a.toOrderHom z.down.weights) j) =
      FunOnFinite.linearMap ℝ ℝ a.toOrderHom z.down.weights := by
    funext j
    simp [FunOnFinite.linearMap_apply_apply, Finsupp.mapDomain_apply, Finsupp.sum_fintype,
      Finsupp.single_apply, Finset.sum_filter, eq_comm]
  change (∑ j, (fun j => (Finsupp.mapDomain a.toOrderHom z.down.weights) j) j * v (s.obj j)) = _
  rw [hw]
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
  have h := Finset.sum_fiberwise Finset.univ a.toOrderHom
    fun i => z.down.weights i * v (s.obj (a.toOrderHom i))
  convert h using 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i hi
  have ha := (Finset.mem_filter.mp hi).2
  rw [ha]

/-- The compatible affine functions form an actual cocone on the realized
representable-simplex diagram. -/
def orderNerveAffineCocone {P : Type} [PartialOrder P] (v : P → ℝ) :
    CategoryTheory.Limits.Cocone (Presheaf.functorToRepresentables (nerve P) ⋙ SSet.toTop) where
  pt := TopCat.of ℝ
  ι :=
    { app := fun j => SSet.toTopSimplex.hom.app j.unop.1.unop ≫
        TopCat.ofHom (orderNerveAffineSimplex v j.unop.2)
      naturality := by
        intro j k a
        apply TopCat.hom_ext
        ext z
        have hn := congrArg (fun f => f z)
          (SSet.toTopSimplex.hom.naturality a.unop.1.unop)
        change SSet.toTopSimplex.hom.app k.unop.1.unop
            (SSet.toTop.map (SSet.stdSimplex.map a.unop.1.unop) z) =
          SimplexCategory.toTop.map a.unop.1.unop
            (SSet.toTopSimplex.hom.app j.unop.1.unop z) at hn
        change orderNerveAffineSimplex v k.unop.2
            (SSet.toTopSimplex.hom.app k.unop.1.unop
              (SSet.toTop.map (SSet.stdSimplex.map a.unop.1.unop) z)) =
          orderNerveAffineSimplex v j.unop.2 (SSet.toTopSimplex.hom.app j.unop.1.unop z)
        rw [hn, orderNerveAffineSimplex_operator]
        congr 1
        exact congrArg (orderNerveAffineSimplex v) a.unop.2 }

/-- Continuous affine interpolation of arbitrary vertex values on the actual realization. -/
def orderNerveAffineRealization {P : Type} [PartialOrder P] (v : P → ℝ) :
    orderNerveRealization P ⟶ TopCat.of ℝ := (CategoryTheory.Limits.isColimitOfPreserves SSet.toTop (Presheaf.colimitOfRepresentable (nerve P))).desc (orderNerveAffineCocone v)

/-- The global affine function has the prescribed formula on each canonical simplex. -/
theorem orderNerveAffineRealization_simplex {P : Type} [PartialOrder P] v
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n)) :
    orderNerveRealizationSimplex P s ≫ orderNerveAffineRealization v =
      TopCat.ofHom (orderNerveAffineSimplex v s) := by
  letI := sSetTopAdj.leftAdjoint_preservesColimits
  have h := (CategoryTheory.Limits.isColimitOfPreserves SSet.toTop
    (Presheaf.colimitOfRepresentable (nerve P))).fac (orderNerveAffineCocone v)
      (Opposite.op (Functor.elementsMk (nerve P) (Opposite.op n) s))
  change SSet.toTop.map (SSet.yonedaEquiv.symm s) ≫ orderNerveAffineRealization v =
    SSet.toTopSimplex.hom.app n ≫ TopCat.ofHom (orderNerveAffineSimplex v s) at h
  simp_all [orderNerveRealizationSimplex]

/-- A vertex indicator recovers each barycentric coordinate of a nondegenerate simplex. -/
theorem orderNerveAffineSimplex_indicator {P : Type} [PartialOrder P]
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n))
    (hs : Function.Injective s.obj) i
    z :
    orderNerveAffineSimplex (fun p => if p = s.obj i then 1 else 0) s z = z.down.weights i := by
  simp [orderNerveAffineSimplex, hs.eq_iff]

/-- Every simplex with distinct vertices is injectively realized, including its boundary. -/
theorem orderNerveRealizationSimplex_injective {P : Type} [PartialOrder P]
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n))
    (hs : Function.Injective s.obj) : Function.Injective (orderNerveRealizationSimplex P s) := by
  intro z w h
  apply ULift.ext
  apply Convexity.StdSimplex.ext
  apply Finsupp.ext
  intro i
  let v : P → ℝ := fun p => if p = s.obj i then 1 else 0
  have hf := congrArg (orderNerveAffineRealization v) h
  have hc := congrArg (fun k => k z) (orderNerveAffineRealization_simplex v s)
  have hd := congrArg (fun k => k w) (orderNerveAffineRealization_simplex v s)
  change orderNerveAffineRealization v (orderNerveRealizationSimplex P s z) =
    orderNerveAffineSimplex v s z at hc
  erw [hc, hd] at hf
  exact (orderNerveAffineSimplex_indicator s hs i z).symm.trans
    (hf.trans (orderNerveAffineSimplex_indicator s hs i w))

/-- At a simplex point with positive barycentric coordinates, a vertex indicator
has positive value precisely on the vertices of that simplex. -/
theorem orderNerveAffineSimplex_indicator_pos_iff {P : Type} [PartialOrder P]
    {n : SimplexCategory} s
    (z : SimplexCategory.toTop.obj n) (hz : ∀ i, 0 < z.down.weights i) (p : P) :
    0 < orderNerveAffineSimplex (fun q => if q = p then 1 else 0) s z ↔
      p ∈ Set.range s.obj := by
  constructor
  · intro h
    by_contra hp
    simp_all [orderNerveAffineSimplex]
  · rintro ⟨i, rfl⟩
    change 0 < ∑ j, z.down.weights j * (if s.obj j = s.obj i then 1 else 0)
    have hsum := Finset.single_le_sum
      (f := fun j => z.down.weights j * (if s.obj j = s.obj i then 1 else 0))
      (fun j _ => mul_nonneg (le_of_lt (hz j)) (by split_ifs <;> norm_num))
      (Finset.mem_univ i)
    grind

/-- Two actual simplex interiors meeting in the realization have the same vertex set. -/
theorem orderNerveRealizationSimplex_interior_range_eq {P : Type} [PartialOrder P]
    {n m : SimplexCategory} s
    t
    (z : SimplexCategory.toTop.obj n) (w : SimplexCategory.toTop.obj m)
    (hz : ∀ i, 0 < z.down.weights i) (hw : ∀ i, 0 < w.down.weights i)
    (h : orderNerveRealizationSimplex P s z = orderNerveRealizationSimplex P t w) :
    Set.range s.obj = Set.range t.obj := by
  ext p
  let v : P → ℝ := fun q => if q = p then 1 else 0
  have hf := congrArg (orderNerveAffineRealization v) h
  have hc := congrArg (fun k => k z) (orderNerveAffineRealization_simplex v s)
  have hd := congrArg (fun k => k w) (orderNerveAffineRealization_simplex v t)
  change orderNerveAffineRealization v (orderNerveRealizationSimplex P s z) =
    orderNerveAffineSimplex v s z at hc
  erw [hc, hd] at hf
  rw [← orderNerveAffineSimplex_indicator_pos_iff s z hz p,
    ← orderNerveAffineSimplex_indicator_pos_iff t w hw p]
  exact congrArg (fun r : ℝ => 0 < r) hf ▸ Iff.rfl

/-- Nondegenerate simplices in the same dimension with meeting interiors are equal. -/
theorem orderNerveRealization_nonDegenerate_interior_eq {P : Type} [PartialOrder P]
    {n : ℕ} (s t : (nerve P).nonDegenerate n)
    (z w : SimplexCategory.toTop.obj (SimplexCategory.mk n))
    (hz : ∀ i, 0 < z.down.weights i) (hw : ∀ i, 0 < w.down.weights i)
    (h : orderNerveRealizationSimplex P s.val z = orderNerveRealizationSimplex P t.val w) :
    s = t := by
  have hrange := orderNerveRealizationSimplex_interior_range_eq s.val t.val z w hz hw h
  have hs := (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono s.val).mp s.property
  have ht := (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono t.val).mp t.property
  have he := (hs.range_inj ht).mp hrange
  apply Subtype.ext
  exact CategoryTheory.Functor.ext (fun i => congrFun he i)

/-- Nondegenerate simplex interiors in different dimensions cannot meet. -/
theorem orderNerveRealization_nonDegenerate_interior_dimension_eq {P : Type}
    [PartialOrder P] {n m : ℕ} (s : (nerve P).nonDegenerate n)
    (t : (nerve P).nonDegenerate m)
    z
    w
    (hz : ∀ i, 0 < z.down.weights i) (hw : ∀ i, 0 < w.down.weights i)
    (h : orderNerveRealizationSimplex P s.val z = orderNerveRealizationSimplex P t.val w) :
    n = m := by
  have hrange := orderNerveRealizationSimplex_interior_range_eq s.val t.val z w hz hw h
  have hs := (PartialOrder.mem_nerve_nonDegenerate_iff_injective s.val).mp s.property
  have ht := (PartialOrder.mem_nerve_nonDegenerate_iff_injective t.val).mp t.property
  have hc := Nat.card_congr ((Equiv.ofInjective s.val.obj hs).trans
    ((Set.equivOfEq hrange).trans (Equiv.ofInjective t.val.obj ht).symm))
  simp_all

end

open CategoryTheory Simplicial Topology in
/-- Actual realization maps compose as the underlying monotone maps do. -/
theorem orderNerveRealizationMap_comp {P Q R : Type}
    [PartialOrder P] [PartialOrder Q] [PartialOrder R]
    f hf (g : Q → R) hg
    (x : orderNerveRealization P) :
    orderNerveRealizationMap g hg (orderNerveRealizationMap f hf x) =
      orderNerveRealizationMap (g ∘ f) (hg.comp hf) x := by
  change (SSet.toTop.map (nerveMap hf.functor) ≫
    SSet.toTop.map (nerveMap hg.functor)) x = _
  erw [← Functor.map_comp]
  rfl

open CategoryTheory Simplicial in
/-- Nondegenerate simplices alone cover the actual geometric realization. -/
theorem orderNerveRealization_nonDegenerate_jointly_surjective P [PartialOrder P]
    x :
    ∃ (n : ℕ) (s : (nerve P).nonDegenerate n)
      (z : SimplexCategory.toTop.obj ⦋n⦌), orderNerveRealizationSimplex P s.val z = x := by
  obtain ⟨n, s, z, hz⟩ := orderNerveRealizationSimplex_jointly_surjective P x
  induction n using SimplexCategory.rec with | _ n =>
    obtain ⟨m, a, _, t, ht⟩ := (nerve P).exists_nonDegenerate s
    refine ⟨m, t, SimplexCategory.toTop.map a z, ?_⟩
    have h := congrArg (fun k => k z) (orderNerveRealizationSimplex_operator P a t.val)
    erw [← ht] at h
    exact h.trans hz

end FiniteChains.Comb

namespace FiniteChains.Comb.IsPosetCover

open CategoryTheory Simplicial Topology
variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {f : P → Q}

/-- A poset cover reflects order in every common upper interval. -/
theorem le_of_le_above (hf : IsPosetCover f) {a b v : P}
    (ha : v ≤ a) (hb : v ≤ b) (h : f a ≤ f b) : a ≤ b := by
  obtain ⟨c, ⟨hac, hfc⟩, _⟩ := hf.up a (f b) h
  have hc := hf.up_inj (ha.trans hac) hb hfc
  exact hc ▸ hac

/-- Every actual simplex has an actual simplex lift through a poset cover. -/
theorem exists_simplex_lift (hf : IsPosetCover f) {n : SimplexCategory}
    s :
    ∃ t : (nerve P).obj (Opposite.op n), (nerveMap hf.mono.functor).app _ t = s := by
  obtain ⟨a, ha⟩ := hf.surj (s.obj 0)
  have hu : ∀ i, ∃ b, a ≤ b ∧ f b = s.obj i := by
    intro i
    have hi : f a ≤ s.obj i := by
      rw [ha]
      exact leOfHom (s.map (homOfLE (Fin.zero_le i)))
    obtain ⟨b, hb, _⟩ := hf.up a (s.obj i) hi
    exact ⟨b, hb⟩
  choose b hb hfb using hu
  let t : (nerve P).obj (Opposite.op n) :=
    { obj := b
      map := fun h => homOfLE (hf.le_of_le_above (hb _) (hb _) (by
        rw [hfb, hfb]
        exact leOfHom (s.map h))) }
  refine ⟨t, ?_⟩
  exact CategoryTheory.Functor.ext hfb

/-- The actual realized map of a poset cover is surjective. -/
theorem realizationMap_surjective (hf : IsPosetCover f) :
    Function.Surjective (orderNerveRealizationMap f hf.mono) := by
  intro x
  obtain ⟨n, s, z, hx⟩ := orderNerveRealizationSimplex_jointly_surjective Q x
  obtain ⟨t, ht⟩ := hf.exists_simplex_lift s
  refine ⟨orderNerveRealizationSimplex P t z, ?_⟩
  have he := congrArg (fun k => k z) (orderNerveRealizationSimplex_natural f hf.mono t)
  simp_all

end FiniteChains.Comb.IsPosetCover

namespace FiniteChains.Comb

section
variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

theorem uOrderMap_monotone f (hf : Monotone f) a :
    Monotone (α := UOrder P a) (β := UOrder Q (f a))
      (@univLiftV (orderCx P) (orderCx Q) a (orderCxMap f hf)) := by
  intro v w hvw
  have he v :
      uOrderEnd (@univLiftV (orderCx P) (orderCx Q) a (orderCxMap f hf) v) = f (uOrderEnd v) :=
    @endV_univLiftV (orderCx P) (orderCx Q) a (orderCxMap f hf) v
  refine ⟨(he v).le.trans ((hf hvw.1).trans (he w).ge), ?_⟩
  have h := univLiftV_extend a (orderCxMap f hf) (eb := ordPos hvw.1) rfl
  have hw : extend (ordPos hvw.1) v = w := hvw.2
  erw [hw] at h
  change extend (ordPos _) (@univLiftV (orderCx P) (orderCx Q) a (orderCxMap f hf) v) = _
  calc
    _ = extend ((orderCxMap f hf).onE (ordPos hvw.1).1, true)
        (@univLiftV (orderCx P) (orderCx Q) a (orderCxMap f hf) v) := by
      congr 1
      apply Prod.ext
      · apply Subtype.ext
        exact Prod.ext (he v) (he w)
      · rfl
    _ = _ := h.symm

/-- Functorial map between the actual ordered universal covers. -/
def uOrderMap f (hf : Monotone f) a :
    UOrder P a →o UOrder Q (f a) :=
  ⟨@univLiftV (orderCx P) (orderCx Q) a (orderCxMap f hf), uOrderMap_monotone f hf a⟩

theorem uOrderMap_end (f : P → Q) hf a v :
    uOrderEnd (uOrderMap f hf a v) = f (uOrderEnd v) :=
  @endV_univLiftV (orderCx P) (orderCx Q) a (orderCxMap f hf) v

theorem uOrderMap_realization_projection (f : P → Q) hf a
    x :
    orderNerveRealizationMap uOrderEnd uOrderEnd_monotone
      (orderNerveRealizationMap (uOrderMap f hf a) (uOrderMap f hf a).monotone x) =
    orderNerveRealizationMap f hf
      (orderNerveRealizationMap uOrderEnd uOrderEnd_monotone x) := by
  erw [orderNerveRealizationMap_comp, orderNerveRealizationMap_comp]
  have hm : (⟨uOrderEnd ∘ uOrderMap f hf a,
      uOrderEnd_monotone.comp (uOrderMap f hf a).monotone⟩ :
      {g : UOrder P a → Q // Monotone g}) =
      ⟨f ∘ uOrderEnd, hf.comp uOrderEnd_monotone⟩ :=
    Subtype.ext (funext (uOrderMap_end f hf a))
  simp_all

end

section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-- The actual map on two-cycles induced by a monotone map. -/
def orderNerveCycleMap (f : P → Q) (hf : Monotone f) :
    LinearMap.ker (bdry2 (orderCx P)) →ₗ[ℤ] LinearMap.ker (bdry2 (orderCx Q)) where
  toFun c := ⟨chain2 (orderCxMap f hf) c.val, by
    simp [bdry2_chain2]⟩
  map_add' c d := Subtype.ext (map_add ..)
  map_smul' n c := Subtype.ext (map_smul ..)

/-- The actual induced map on second integral order-nerve homology. -/
def orderNerveH2Map f hf :=
  (LinearMap.range (ordBoundary3Cycles P)).mapQ
    (LinearMap.range (ordBoundary3Cycles Q)) (orderNerveCycleMap f hf) (by
      intro c hc
      obtain ⟨y, rfl⟩ := hc
      exact ⟨Finsupp.mapDomain (ordTetMap f hf) y,
        Subtype.ext (chain2_ordBoundary3 f hf y).symm⟩)

/-- The induced homology map sends a cycle class to the class of its actual pushforward. -/
theorem orderNerveH2Map_class f hf
    c hc :
    orderNerveH2Map f hf (orderNerveH2Class P c hc) =
      orderNerveH2Class Q (chain2 (orderCxMap f hf) c)
        (by simp_all [bdry2_chain2]) := rfl

end

section
variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

/-- The genuine Mathlib chain map preserves its actual two-cycle kernel. -/
theorem mathlibOrderNerveChainMap_cycle f hf
    (c : LinearMap.ker (AlgebraicTopology.AlternatingFaceMapComplex.objD
      (mathlibOrderNerveModule P) 1).hom) :
    (AlgebraicTopology.AlternatingFaceMapComplex.objD (mathlibOrderNerveModule Q) 1).hom
      (((mathlibOrderNerveChainMap f hf).f 2).hom c.val) = 0 := by
  let d := (mathlibOrderNerveCycleEquiv P).symm c
  have he := congrArg Subtype.val ((mathlibOrderNerveCycleEquiv P).apply_symm_apply c)
  change (Finsupp.domLCongr (ordTriNerveEquiv P)) d.val = c.val at he
  simp only [Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_eq_mapDomain] at he
  have h := mathlibOrderNerveChainMap_two f hf d.val
  rw [he] at h
  rw [h, mathlibOrderNerve_d2, bdry2_chain2, d.property, map_zero,
    Finsupp.mapDomain_zero]

/-- The actual Mathlib chain map restricted to genuine two-cycles. -/
def mathlibOrderNerveCycleMap (f : P → Q) (hf : Monotone f) :
    LinearMap.ker (AlgebraicTopology.AlternatingFaceMapComplex.objD
      (mathlibOrderNerveModule P) 1).hom →ₗ[ℤ]
    LinearMap.ker (AlgebraicTopology.AlternatingFaceMapComplex.objD
      (mathlibOrderNerveModule Q) 1).hom where
  toFun c := ⟨((mathlibOrderNerveChainMap f hf).f 2).hom c.val,
    mathlibOrderNerveChainMap_cycle f hf c⟩
  map_add' c d := Subtype.ext (map_add ((mathlibOrderNerveChainMap f hf).f 2).hom c.val d.val)
  map_smul' n c := Subtype.ext (map_smul ((mathlibOrderNerveChainMap f hf).f 2).hom n c.val)

/-- The actual cycle-kernel comparison is natural under monotone maps. -/
theorem mathlibOrderNerveCycleEquiv_natural f hf
    c :
    mathlibOrderNerveCycleMap f hf (mathlibOrderNerveCycleEquiv P c) =
      mathlibOrderNerveCycleEquiv Q (orderNerveCycleMap f hf c) := by
  apply Subtype.ext
  change ((mathlibOrderNerveChainMap f hf).f 2).hom
      ((Finsupp.domLCongr (ordTriNerveEquiv P)) c.val) =
    (Finsupp.domLCongr (ordTriNerveEquiv Q))
      (chain2 (orderCxMap f hf) c.val)
  simp only [Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_eq_mapDomain]
  exact mathlibOrderNerveChainMap_two f hf c.val

/-- The actual Mathlib cycle map preserves the actual three-boundary range. -/
theorem mathlibOrderNerveCycleMap_boundaries f hf :
    LinearMap.range (mathlibOrderNerveBoundary3Cycles P) ≤
      (LinearMap.range (mathlibOrderNerveBoundary3Cycles Q)).comap
        (mathlibOrderNerveCycleMap f hf) := by
  rintro c ⟨y, rfl⟩
  obtain ⟨d, rfl⟩ := Finsupp.mapDomain_surjective (ordTetNerveEquiv P).surjective y
  refine ⟨((mathlibOrderNerveChainMap f hf).f 3).hom
    (Finsupp.mapDomain (ordTetNerveEquiv P) d), ?_⟩
  apply Subtype.ext
  change (AlgebraicTopology.AlternatingFaceMapComplex.objD
      (mathlibOrderNerveModule Q) 2).hom
      (((mathlibOrderNerveChainMap f hf).f 3).hom
        (Finsupp.mapDomain (ordTetNerveEquiv P) d)) =
    ((mathlibOrderNerveChainMap f hf).f 2).hom
      ((AlgebraicTopology.AlternatingFaceMapComplex.objD
        (mathlibOrderNerveModule P) 2).hom
          (Finsupp.mapDomain (ordTetNerveEquiv P) d))
  rw [mathlibOrderNerveChainMap_three, mathlibOrderNerve_d3,
    mathlibOrderNerve_d3, mathlibOrderNerveChainMap_two, chain2_ordBoundary3]

/-- The map on genuine Mathlib differential homology quotients induced by the actual chain map. -/
def mathlibOrderNerveQuotientH2Map f hf :=
  (LinearMap.range (mathlibOrderNerveBoundary3Cycles P)).mapQ
    (LinearMap.range (mathlibOrderNerveBoundary3Cycles Q))
    (mathlibOrderNerveCycleMap f hf) (mathlibOrderNerveCycleMap_boundaries f hf)

/-- The actual homology-quotient comparison is natural under monotone maps. -/
theorem mathlibOrderNerveH2Equiv_natural f hf
    z :
    mathlibOrderNerveQuotientH2Map f hf (mathlibOrderNerveH2Equiv P z) =
      mathlibOrderNerveH2Equiv Q (orderNerveH2Map f hf z) := by
  induction z using Submodule.Quotient.induction_on with
  | H c =>
    change Submodule.Quotient.mk
      (mathlibOrderNerveCycleMap f hf (mathlibOrderNerveCycleEquiv P c)) =
        Submodule.Quotient.mk
          (mathlibOrderNerveCycleEquiv Q (orderNerveCycleMap f hf c))
    rw [mathlibOrderNerveCycleEquiv_natural]

/-- A proved zero homology map transports to the genuine Mathlib differential quotient map. -/
theorem mathlibOrderNerveQuotientH2Map_zero (f : P → Q) hf
    (hzero : orderNerveH2Map f hf = 0) :
    mathlibOrderNerveQuotientH2Map f hf = 0 := by
  apply LinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := (mathlibOrderNerveH2Equiv P).surjective z
  rw [mathlibOrderNerveH2Equiv_natural, hzero, LinearMap.zero_apply, (mathlibOrderNerveH2Equiv Q).map_zero,
    LinearMap.zero_apply]

end

section

open CategoryTheory CategoryTheory.Limits
variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

/-- The actual monotone-map chain morphism on the degree-two differential segment. -/
def mathlibOrderNerveShortComplexMap (f : P → Q) (hf : Monotone f) :
    mathlibOrderNerveShortComplex P ⟶ mathlibOrderNerveShortComplex Q where
  τ₁ := (mathlibOrderNerveChainMap f hf).f 3
  τ₂ := (mathlibOrderNerveChainMap f hf).f 2
  τ₃ := (mathlibOrderNerveChainMap f hf).f 1
  comm₁₂ := by
    have h := (mathlibOrderNerveChainMap f hf).comm 3 2
    assumption
  comm₂₃ := by
    have h := (mathlibOrderNerveChainMap f hf).comm 2 1
    assumption

/-- Actual cycle and quotient maps form Mathlib's verified homology map data. -/
def mathlibOrderNerveLeftHomologyMapData f hf :
    ShortComplex.LeftHomologyMapData (mathlibOrderNerveShortComplexMap f hf)
      (mathlibOrderNerveShortComplex P).moduleCatLeftHomologyData
      (mathlibOrderNerveShortComplex Q).moduleCatLeftHomologyData where
  φK := ModuleCat.ofHom (mathlibOrderNerveCycleMap f hf)
  φH := ModuleCat.ofHom (mathlibOrderNerveQuotientH2Map f hf)
  commi := rfl
  commf' := by
    apply ModuleCat.hom_ext
    ext c
    apply Subtype.ext
    have h := congrArg (fun m :
      ModuleCat.of ℤ (ComposableArrows P 3 →₀ ℤ) ⟶
        ModuleCat.of ℤ (ComposableArrows Q 2 →₀ ℤ) => m c)
      (mathlibOrderNerveShortComplexMap f hf).comm₁₂
    exact h.symm
  commπ := rfl

/-- The actual categorical homology map is conjugate to the genuine differential quotient map. -/
theorem mathlibOrderNerve_homologyMap_eq f hf :
    ShortComplex.homologyMap (mathlibOrderNerveShortComplexMap f hf) =
      (mathlibOrderNerveShortComplex P).moduleCatHomologyIso.hom ≫
        ModuleCat.ofHom (mathlibOrderNerveQuotientH2Map f hf) ≫
          (mathlibOrderNerveShortComplex Q).moduleCatHomologyIso.inv :=
  (mathlibOrderNerveLeftHomologyMapData f hf).homologyMap_eq

/-- A proved zero order-homology map gives the zero actual categorical homology map. -/
theorem mathlibOrderNerve_homologyMap_zero (f : P → Q) hf
    (hzero : orderNerveH2Map f hf = 0) :
    ShortComplex.homologyMap (mathlibOrderNerveShortComplexMap f hf) = 0 := by
  simp_all [mathlibOrderNerve_homologyMap_eq, mathlibOrderNerveQuotientH2Map_zero, comp_zero]

/-- The categorical homology comparison commutes with the actual monotone-map homology map. -/
theorem mathlibOrderNerveCategoricalH2Equiv_natural f hf
    z :
    (ShortComplex.homologyMap (mathlibOrderNerveShortComplexMap f hf)).hom
      (mathlibOrderNerveCategoricalH2Equiv P z) =
        mathlibOrderNerveCategoricalH2Equiv Q (orderNerveH2Map f hf z) := by
  rw [mathlibOrderNerve_homologyMap_eq]
  change (mathlibOrderNerveShortComplex Q).moduleCatHomologyIso.symm.toLinearEquiv
    (mathlibOrderNerveQuotientH2Map f hf
      ((mathlibOrderNerveShortComplex P).moduleCatHomologyIso.toLinearEquiv
        ((mathlibOrderNerveShortComplex P).moduleCatHomologyIso.toLinearEquiv.symm
          (mathlibOrderNerveH2Equiv P z)))) = _
  rw [LinearEquiv.apply_symm_apply, mathlibOrderNerveH2Equiv_natural]
  rfl

end

section

open CategoryTheory
variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

/-- The actual differential-segment identification commutes with chain maps. -/
theorem mathlibOrderNerveShortComplexIso_natural f hf :
    mathlibOrderNerveShortComplexMap f hf ≫ (mathlibOrderNerveShortComplexIso Q).hom =
    (mathlibOrderNerveShortComplexIso P).hom ≫
      (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
        (mathlibOrderNerveChainMap f hf) := by
  unfold mathlibOrderNerveShortComplexIso
  have h := (HomologicalComplex.natIsoSc' (ModuleCat ℤ) (ComplexShape.down ℕ) 3 2 1
    ((ComplexShape.down ℕ).prev_eq' (by decide))
    ((ComplexShape.down ℕ).next_eq' (by decide))).inv.naturality
      (mathlibOrderNerveChainMap f hf)
  assumption

/-- The segment and full-chain-complex homology maps agree under the proved identification. -/
theorem mathlibOrderNerveComplex_homologyMap_natural f hf :
    ShortComplex.homologyMap (mathlibOrderNerveShortComplexMap f hf) ≫
      ((ShortComplex.homologyFunctor (ModuleCat ℤ)).mapIso
        (mathlibOrderNerveShortComplexIso Q)).hom =
    ((ShortComplex.homologyFunctor (ModuleCat ℤ)).mapIso
        (mathlibOrderNerveShortComplexIso P)).hom ≫
      (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
        (mathlibOrderNerveChainMap f hf) := by
  change (ShortComplex.homologyFunctor (ModuleCat ℤ)).map _ ≫
      (ShortComplex.homologyFunctor (ModuleCat ℤ)).map _ =
    (ShortComplex.homologyFunctor (ModuleCat ℤ)).map _ ≫
      (ShortComplex.homologyFunctor (ModuleCat ℤ)).map _
  rw [← Functor.map_comp, ← Functor.map_comp, mathlibOrderNerveShortComplexIso_natural]

/-- A proved zero order-homology map induces zero on the actual full Mathlib chain complex. -/
theorem mathlibOrderNerveComplex_homologyMap_zero (f : P → Q) hf
    (hzero : orderNerveH2Map f hf = 0) :
    (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
      (mathlibOrderNerveChainMap f hf) = 0 := by
  apply (cancel_epi ((ShortComplex.homologyFunctor (ModuleCat ℤ)).mapIso
    (mathlibOrderNerveShortComplexIso P)).hom).mp
  rw [← mathlibOrderNerveComplex_homologyMap_natural,
    mathlibOrderNerve_homologyMap_zero f hf hzero]
  simp

/-- The actual order-cell homology equivalence is natural on full chain-complex homology. -/
theorem mathlibOrderNerveComplexH2Equiv_natural f hf
    z :
    ((HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
      (mathlibOrderNerveChainMap f hf)).hom (mathlibOrderNerveComplexH2Equiv P z) =
      mathlibOrderNerveComplexH2Equiv Q (orderNerveH2Map f hf z) := by
  have h := congrArg (fun k : (mathlibOrderNerveShortComplex P).homology ⟶
      (AlgebraicTopology.AlternatingFaceMapComplex.obj (mathlibOrderNerveModule Q)).homology 2 =>
        k (mathlibOrderNerveCategoricalH2Equiv P z))
    (mathlibOrderNerveComplex_homologyMap_natural f hf)
  change ((ShortComplex.homologyFunctor (ModuleCat ℤ)).mapIso
      (mathlibOrderNerveShortComplexIso Q)).hom
        ((ShortComplex.homologyMap (mathlibOrderNerveShortComplexMap f hf)).hom
          (mathlibOrderNerveCategoricalH2Equiv P z)) =
    ((HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
      (mathlibOrderNerveChainMap f hf)).hom (mathlibOrderNerveComplexH2Equiv P z) at h
  rw [mathlibOrderNerveCategoricalH2Equiv_natural] at h
  exact h.symm

end

section

open FreeAbelianGroup
variable {P : Type u}

@[simp] theorem decodeOrdNerve0_of (l : List P) :
    decodeOrdNerve0 (of l) = decodeOrdVertexList l := lift_apply_of ..

theorem ordNerveChain0_decode (c : Nerve.Ch P) :
    ordNerveChain0 (decodeOrdNerve0 c) = Nerve.lengthProjection 1 c := by
  apply Nerve.ext_apply
    (F := ordNerveChain0.toAddMonoidHom.comp decodeOrdNerve0)
  intro l
  cases l with
  | nil => simp [decodeOrdVertexList]
  | cons a l =>
    cases l <;> simp_all [decodeOrdVertexList, ordNerveChain0]

end

section
variable {P Q : Type u}

section
variable [PartialOrder P] [PartialOrder Q] (f g : P → Q) (hf : Monotone f) (hg : Monotone g)
  (hfg : ∀ x, f x ≤ g x)

def ordMapPrismEdge (e : OrdEdge P) : OrdTri Q →₀ ℤ :=
  Finsupp.single ⟨(f e.1.1, g e.1.1, g e.1.2), hfg _, hg e.2⟩ 1 -
  Finsupp.single ⟨(f e.1.1, f e.1.2, g e.1.2), hf e.2, hfg _⟩ 1

def ordMapPrismTriangle (t : OrdTri P) : OrdTet Q →₀ ℤ :=
  Finsupp.single ⟨(f t.1.1, g t.1.1, g t.1.2.1, g t.1.2.2),
    hfg _, hg t.2.1, hg t.2.2⟩ 1 -
  Finsupp.single ⟨(f t.1.1, f t.1.2.1, g t.1.2.1, g t.1.2.2),
    hf t.2.1, hfg _, hg t.2.2⟩ 1 +
  Finsupp.single ⟨(f t.1.1, f t.1.2.1, f t.1.2.2, g t.1.2.2),
    hf t.2.1, hf t.2.2, hfg _⟩ 1

def ordMapPrism1 :=
  Finsupp.linearCombination ℤ (ordMapPrismEdge f g hf hg hfg)

def ordMapPrism2 :=
  Finsupp.linearCombination ℤ (ordMapPrismTriangle f g hf hg hfg)

theorem ordMapPrism_triangle_identity t :
    ordBoundary3 (ordMapPrismTriangle f g hf hg hfg t) +
      ordMapPrism1 f g hf hg hfg (Comb.bdry2 (orderCx P) (Finsupp.single t 1)) =
    chain2 (orderCxMap g hg) (Finsupp.single t 1) -
      chain2 (orderCxMap f hf) (Finsupp.single t 1) := by
  simp [ordMapPrismTriangle, ordMapPrism1, ordMapPrismEdge, ordBoundary3,
    ordTetBoundary, Comb.bdry2, orderCx, pathChain, chain2, orderCxMap]
  abel

theorem ordMapPrism_identity c :
    ordBoundary3 (ordMapPrism2 f g hf hg hfg c) +
      ordMapPrism1 f g hf hg hfg (Comb.bdry2 (orderCx P) c) =
    chain2 (orderCxMap g hg) c - chain2 (orderCxMap f hf) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    simp only [map_add]
    rw [add_add_add_comm, hc, hd]
    abel
  | single t n =>
    have h := congrArg (fun z : OrdTri Q →₀ ℤ => n • z)
      (ordMapPrism_triangle_identity f g hf hg hfg t)
    simpa [chain2, ordMapPrism2, Comb.bdry2, smul_add, smul_sub, Finsupp.smul_single] using h

/-- Actual finite tetrahedra comparing the images of a cellular cycle. -/
theorem ordMapPrism_cycle c (hc : Comb.bdry2 (orderCx P) c = 0) :
    ordBoundary3 (ordMapPrism2 f g hf hg hfg c) =
      chain2 (orderCxMap g hg) c - chain2 (orderCxMap f hf) c := by
  have h := ordMapPrism_identity f g hf hg hfg c
  simp_all

end

variable [Preorder P] [Preorder Q] (f : P → Q) (hf : Monotone f) (c : Q) (hc : ∀ x, c ≤ f x)
  {o : Q} (k : UV (orderCx Q) o) (hk : endV k = c)

/-! Finite lifted cone fans with their exact cellular boundary. -/

def coneCoverFan :
    ((orderCx P).E →₀ ℤ) →ₗ[ℤ] ((uCover (orderCx Q) o).F →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun e => Finsupp.single (coneCoverFace f hf c hc k hk e) 1

def coneCoverPath (p : List ((orderCx P).E × Bool)) :=
  p.map fun eb => (coneCoverSurfaceEdge f hf c hc k hk eb.1, eb.2)

/-- A lifted fan has the surface path boundary plus the initial radial edge minus the final one. -/
theorem coneCoverFan_path_boundary {a b : P} {p : List ((orderCx P).E × Bool)}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a b) :
    bdry2 _ (coneCoverFan f hf c hc k hk (pathChain p)) =
      pathChain (coneCoverPath f hf c hc k hk p) +
      Finsupp.single (coneCoverRadialEdge f c hc k hk a) 1 -
      Finsupp.single (coneCoverRadialEdge f c hc k hk b) 1 := by
  induction p generalizing a with
  | nil => subst b; simp [coneCoverPath]
  | cons eb p ih =>
      obtain ⟨ha, hp⟩ := hp
      subst a
      rw [pathChain_cons, map_add, map_add, ih hp]
      obtain ⟨e, d⟩ := eb
      cases d
      · have he := coneCoverFace_boundary f hf c hc k hk e
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [map_neg, map_neg]
        erw [coneCoverFan, Finsupp.linearCombination_single, one_smul, he]
        simp [coneCoverPath, pathChain_cons, germSrc, germTgt, orderCx]
        abel
      · have he := coneCoverFace_boundary f hf c hc k hk e
        simp only [↓reduceIte]
        rw [coneCoverFan, Finsupp.linearCombination_single, one_smul, he]
        simp [coneCoverPath, pathChain_cons, germSrc, germTgt, orderCx]
        abel

/-- The radial terms cancel for a loop, giving a concrete finite universal-cover filling. -/
theorem coneCoverFan_loop_boundary {a : P} {p : List ((orderCx P).E × Bool)}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a a) :
    bdry2 _ (coneCoverFan f hf c hc k hk (pathChain p)) =
      pathChain (coneCoverPath f hf c hc k hk p) := by
  simp [coneCoverFan_path_boundary f hf c hc k hk hp]

theorem coneCoverSurfaceGerm_src eb :
    germSrc (uCover (orderCx Q) o).src (uCover (orderCx Q) o).tgt
      (coneCoverSurfaceEdge f hf c hc k hk eb.1, eb.2) =
      coneCoverReference f c hc k (germSrc (orderCx P).src (orderCx P).tgt eb) := by
  obtain ⟨e, d⟩ := eb
  cases d
  · exact coneCoverReference_edge f hf c hc k hk e
  · rfl

theorem coneCoverSurfaceGerm_tgt eb :
    germTgt (uCover (orderCx Q) o).src (uCover (orderCx Q) o).tgt
      (coneCoverSurfaceEdge f hf c hc k hk eb.1, eb.2) =
      coneCoverReference f c hc k (germTgt (orderCx P).src (orderCx P).tgt eb) := by
  obtain ⟨e, d⟩ := eb
  cases d
  · rfl
  · exact coneCoverReference_edge f hf c hc k hk e

/-- The fan's surface path is an actual path between the lifted reference vertices. -/
theorem coneCoverPath_isPath {a b : P} {p : List ((orderCx P).E × Bool)}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a b) :
    IsPath (uCover (orderCx Q) o).src (uCover (orderCx Q) o).tgt
      (coneCoverPath f hf c hc k hk p)
      (coneCoverReference f c hc k a) (coneCoverReference f c hc k b) := by
  induction p generalizing a with
  | nil => subst b; rfl
  | cons eb p ih =>
      obtain ⟨ha, hp⟩ := hp
      subst a
      change _ = _ ∧ _
      constructor
      · exact (coneCoverSurfaceGerm_src f hf c hc k hk eb).symm
      · rw [coneCoverSurfaceGerm_tgt]
        exact ih hp

/-- The fan follows the canonical actual lift of the included surface path. -/
theorem coneCoverPath_eq_lift {a b : P} {p : List ((orderCx P).E × Bool)}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a b) :
    coneCoverPath f hf c hc k hk p =
      uLiftPath (mapPath (orderCxMap f hf) p) (coneCoverReference f c hc k a) := by
  have h := eq_uLiftPath_of_isPath _ _ _ (coneCoverPath_isPath f hf c hc k hk hp)
  have he : mapPath (univProj (orderCx Q) o) (coneCoverPath f hf c hc k hk p) =
      mapPath (orderCxMap f hf) p := by
    simp only [mapPath, coneCoverPath, List.map_map]
    rfl
  simp_all

/-- The explicit lifted fan fills the canonical universal-cover lift of any surface loop. -/
theorem coneCoverFan_loop_lift_boundary {a : P} {p : List ((orderCx P).E × Bool)}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a a) :
    bdry2 _ (coneCoverFan f hf c hc k hk (pathChain p)) =
      pathChain (uLiftPath (mapPath (orderCxMap f hf) p) (coneCoverReference f c hc k a)) := by
  rw [coneCoverFan_loop_boundary f hf c hc k hk hp, coneCoverPath_eq_lift f hf c hc k hk hp]

/-- Forgetting the deck coordinate gives exactly the explicit ordinary cone fan. -/
theorem coneCoverFan_hurewicz z :
    hurewicz (orderCx Q) o (coneCoverFan f hf c hc k hk z) = coneEdgeChain f hf c hc z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp_all
  | single e n =>
      rw [coneCoverFan, coneEdgeChain, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, map_smul]
      congr 1
      change Finsupp.mapDomain (univProj (orderCx Q) o).onF
        (Finsupp.single (coneCoverFace f hf c hc k hk e) 1) =
          Finsupp.single (coneEdgeTriangle f hf c hc e) 1
      rw [Finsupp.mapDomain_single]
      rfl

end

section
variable {K : Complex2.{u}} {P : Type u} [Preorder P] (k : Hom K (orderCx P)) (S : P → Prop)
  (hk : ∀ v, S (k.onV v))

section

include hk

/-! Corestrict an actual cellular map to an induced subposet using only its
vertex support. The other face vertices are recovered from the attaching path. -/

theorem orderCxRestrict_edge_support e :
    S (k.onE e).1.1 ∧ S (k.onE e).1.2 := by
  constructor
  · change S ((orderCx P).src (k.onE e))
    simp_all [k.src_onE]
  · change S ((orderCx P).tgt (k.onE e))
    simp_all [k.tgt_onE]

/-- The middle and final vertices of the image triangle occur as targets of
its attaching edges, so vertex support suffices even for a general two-complex. -/
theorem orderCxRestrict_face_support t :
    S (k.onF t).1.1 ∧ S (k.onF t).1.2.1 ∧ S (k.onF t).1.2.2 := by
  have he : ∀ e : OrdEdge P, (e, true) ∈ (orderCx P).att (k.onF t) → S e.1.2 := by
    intro e he
    rw [k.att_onF] at he
    obtain ⟨eb, _, heb⟩ := List.mem_map.mp he
    have ht := congrArg (fun z : OrdEdge P × Bool => z.1.1.2) heb
    erw [← ht]
    exact (orderCxRestrict_edge_support k S hk eb.1).2
  refine ⟨?_, ?_, ?_⟩
  · change S ((orderCx P).base (k.onF t))
    rw [k.base_onF]
    exact hk _
  · simp_all [orderCx]
  · simp_all [orderCx]

end

def orderCxRestrictEdge (e : K.E) : OrdEdge {p : P // S p} :=
  ⟨(⟨(k.onE e).1.1, (orderCxRestrict_edge_support k S hk e).1⟩,
    ⟨(k.onE e).1.2, (orderCxRestrict_edge_support k S hk e).2⟩), (k.onE e).2⟩

def orderCxRestrictFace (t : K.F) : OrdTri {p : P // S p} :=
  ⟨(⟨(k.onF t).1.1, (orderCxRestrict_face_support k S hk t).1⟩,
    ⟨(k.onF t).1.2.1, (orderCxRestrict_face_support k S hk t).2.1⟩,
    ⟨(k.onF t).1.2.2, (orderCxRestrict_face_support k S hk t).2.2⟩), (k.onF t).2⟩

theorem orderCxRestrict_germ_injective :
    Function.Injective fun eb : (orderCx {p : P // S p}).E × Bool =>
      ((subposetHom S).onE eb.1, eb.2) := by
  intro x y h
  refine Prod.ext ?_ (congrArg (fun e : OrdEdge P × Bool => e.2) h)
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun e : OrdEdge P × Bool => e.1.1.1) h
  · apply Subtype.ext
    exact congrArg (fun e : OrdEdge P × Bool => e.1.1.2) h

/-- The actual codomain restriction; no edge or face support premise is added. -/
def orderCxRestrict : Hom K (orderCx {p : P // S p}) where
  onV v := ⟨k.onV v, hk v⟩
  onE := orderCxRestrictEdge k S hk
  onF := orderCxRestrictFace k S hk
  src_onE e := Subtype.ext (k.src_onE e)
  tgt_onE e := Subtype.ext (k.tgt_onE e)
  base_onF t := Subtype.ext (k.base_onF t)
  att_onF t := by
    apply List.map_injective_iff.mpr (orderCxRestrict_germ_injective S)
    rw [← (subposetHom S).att_onF]
    erw [List.map_map, k.att_onF]
    congr 1

/-- Forgetting the support proofs recovers the original cellular map on every cell. -/
theorem orderCxRestrict_projects :
    (orderCxMap Subtype.val fun _ _ h => h).comp (orderCxRestrict k S hk) = k := rfl

end

variable {X Y : Complex2.{u}} (f : Hom X Y)

/-! Acyclicity is preserved and reflected by bijections on actual
cell labels. -/

theorem augC_chain0 z : augC Y (chain0 f z) = augC X z := by
  induction z using Finsupp.induction_linear <;> simp_all [map_add, chain0, augC_single]

theorem isAcyclic_iff_of_cell_bijections
    (hV : Function.Bijective f.onV) (hE : Function.Bijective f.onE)
    (hF : Function.Bijective f.onF) : IsAcyclic X ↔ IsAcyclic Y := by
  have iV : Function.Injective (chain0 f) := Finsupp.mapDomain_injective hV.1
  have iE : Function.Injective (chain1 f) := Finsupp.mapDomain_injective hE.1
  have iF : Function.Injective (chain2 f) := Finsupp.mapDomain_injective hF.1
  have sV : Function.Surjective (chain0 f) := Finsupp.mapDomain_surjective hV.2
  have sE : Function.Surjective (chain1 f) := Finsupp.mapDomain_surjective hE.2
  have sF : Function.Surjective (chain2 f) := Finsupp.mapDomain_surjective hF.2
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      obtain ⟨a', rfl⟩ := sF a
      obtain ⟨b', rfl⟩ := sF b
      rw [bdry2_chain2, bdry2_chain2] at hab
      exact congrArg (chain2 f) (h.h2 (iE hab))
    · intro a ha
      obtain ⟨a', rfl⟩ := sE a
      have hcycle : bdry1 X a' = 0 := by
        apply iV
        rw [map_zero, ← bdry1_chain1, ha]
      obtain ⟨b, hb⟩ := h.h1 a' hcycle
      exact ⟨chain2 f b, by rw [bdry2_chain2, hb]⟩
    · intro a ha
      obtain ⟨a', rfl⟩ := sV a
      rw [augC_chain0] at ha
      obtain ⟨b, hb⟩ := h.h0 a' ha
      exact ⟨chain1 f b, by rw [bdry1_chain1, hb]⟩
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      apply iF
      apply h.h2
      rw [bdry2_chain2, bdry2_chain2, hab]
    · intro a ha
      have hcycle : bdry1 Y (chain1 f a) = 0 := by
        rw [bdry1_chain1, ha, map_zero]
      obtain ⟨b, hb⟩ := h.h1 (chain1 f a) hcycle
      obtain ⟨b', rfl⟩ := sF b
      exact ⟨b', iE (by rwa [← bdry2_chain2])⟩
    · intro a ha
      have hcycle : augC Y (chain0 f a) = 0 := by rw [augC_chain0, ha]
      obtain ⟨b, hb⟩ := h.h0 (chain0 f a) hcycle
      obtain ⟨b', rfl⟩ := sE b
      exact ⟨b', iV (by rwa [← bdry1_chain1])⟩

end FiniteChains.Comb
