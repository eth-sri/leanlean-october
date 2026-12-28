module

public import RequestProject.StrictOrderComplex
public import RequestProject.OrderComplexPi1Transfer

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
namespace FiniteChains.Comb
open CategoryTheory Simplicial Opposite
variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

/-- The triangle dictionary commutes with the actual Mathlib nerve map. -/
theorem ordTriNerveEquiv_map (f : P → Q) (hf : Monotone f) (t : OrdTri P) :
    ordTriNerveEquiv Q ((orderCxMap f hf).onF t) =
      (nerveMap hf.functor).app (op ⦋2⦌) (ordTriNerveEquiv P t) := by
  apply CategoryTheory.Functor.ext (fun i => by fin_cases i <;> rfl)

/-- The tetrahedron dictionary commutes with the actual Mathlib nerve map. -/
theorem ordTetNerveEquiv_map (f : P → Q) (hf : Monotone f) (t : OrdTet P) :
    ordTetNerveEquiv Q (ordTetMap f hf t) =
      (nerveMap hf.functor).app (op ⦋3⦌) (ordTetNerveEquiv P t) := by
  apply CategoryTheory.Functor.ext (fun i => by fin_cases i <;> rfl)

/-- The actual Mathlib simplicial-module map induced by a monotone map. -/
def mathlibOrderNerveModuleMap (f : P → Q) (hf : Monotone f) :
    mathlibOrderNerveModule P ⟶ mathlibOrderNerveModule Q :=
  CategoryTheory.Functor.whiskerRight (nerveMap hf.functor) (ModuleCat.free ℤ)

/-- The actual Mathlib chain map induced by a monotone map. -/
def mathlibOrderNerveChainMap (f : P → Q) (hf : Monotone f) :
    AlgebraicTopology.AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P) ⟶
      AlgebraicTopology.AlternatingFaceMapComplex.obj (mathlibOrderNerveModule Q) :=
  AlgebraicTopology.AlternatingFaceMapComplex.map (mathlibOrderNerveModuleMap f hf)

/-- The actual cellular two-chain pushforward is the actual Mathlib chain map
under the proved order-simplex coordinates. -/
theorem mathlibOrderNerveChainMap_two (f : P → Q) (hf : Monotone f)
    (c : OrdTri P →₀ ℤ) :
    ((mathlibOrderNerveChainMap f hf).f 2).hom
      (Finsupp.mapDomain (ordTriNerveEquiv P) c) =
        Finsupp.mapDomain (ordTriNerveEquiv Q) (chain2 (orderCxMap f hf) c) := by
  change Finsupp.mapDomain ((nerveMap hf.functor).app (op ⦋2⦌))
    (Finsupp.mapDomain _ c) =
      Finsupp.mapDomain (ordTriNerveEquiv Q)
        (Finsupp.mapDomain (orderCxMap f hf).onF c)
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  apply Finsupp.mapDomain_congr
  grind [ordTriNerveEquiv_map]

/-- The actual three-chain dictionary also commutes with the actual Mathlib chain map. -/
theorem mathlibOrderNerveChainMap_three (f : P → Q) (hf : Monotone f)
    (c : OrdTet P →₀ ℤ) :
    ((mathlibOrderNerveChainMap f hf).f 3).hom
      (Finsupp.mapDomain (ordTetNerveEquiv P) c) =
        Finsupp.mapDomain (ordTetNerveEquiv Q)
          (Finsupp.mapDomain (ordTetMap f hf) c) := by
  change Finsupp.mapDomain ((nerveMap hf.functor).app _)
    (Finsupp.mapDomain _ c) =
      _
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  apply Finsupp.mapDomain_congr
  grind [ordTetNerveEquiv_map]

end FiniteChains.Comb
namespace FiniteChains.Comb
open CategoryTheory
variable (P : Type) [PartialOrder P]

/-- The actual Mathlib geometric realization of the actual poset nerve. -/
def orderNerveRealization : TopCat := SSet.toTop.obj (nerve P)

/-- The canonical actual map from the poset nerve to the singular set of its realization. -/
def orderNerveRealizationUnit :
    nerve P ⟶ TopCat.toSSet.obj (orderNerveRealization P) :=
  sSetTopAdj.unit.app (nerve P)

/-- Free integral chains on the actual singular simplicial set of the realization. -/
def orderNerveRealizationSingularModule : SimplicialObject (ModuleCat ℤ) :=
  TopCat.toSSet.obj (orderNerveRealization P) ⋙ ModuleCat.free ℤ

/-- The actual realization-unit chain map into the free singular chains. -/
def orderNerveRealizationChainComparison :
    AlgebraicTopology.AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P) ⟶
      AlgebraicTopology.AlternatingFaceMapComplex.obj
        (orderNerveRealizationSingularModule P) :=
  AlgebraicTopology.AlternatingFaceMapComplex.map
    (CategoryTheory.Functor.whiskerRight (orderNerveRealizationUnit P) (ModuleCat.free ℤ))

/-- The canonical comparison on actual categorical second homology. -/
def orderNerveRealizationH2Comparison :
    (AlgebraicTopology.AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P)).homology 2 ⟶
      (AlgebraicTopology.AlternatingFaceMapComplex.obj
        (orderNerveRealizationSingularModule P)).homology 2 :=
  (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
    (orderNerveRealizationChainComparison P)

variable {P} {Q : Type} [PartialOrder Q]

/-- The actual realized map induced by a monotone map of posets. -/
def orderNerveRealizationMap (f : P → Q) (hf : Monotone f) :
    orderNerveRealization P ⟶ orderNerveRealization Q :=
  SSet.toTop.map (nerveMap hf.functor)

/-- The canonical realization-unit comparison is natural under actual monotone maps. -/
theorem orderNerveRealizationUnit_natural (f : P → Q) (hf : Monotone f) :
    nerveMap hf.functor ≫ orderNerveRealizationUnit Q =
      orderNerveRealizationUnit P ≫ TopCat.toSSet.map (orderNerveRealizationMap f hf) :=
  sSetTopAdj.unit.naturality _

/-- The actual chain map on the free singular chains induced by the realized map. -/
def orderNerveRealizationSingularChainMap (f : P → Q) (hf : Monotone f) :
    AlgebraicTopology.AlternatingFaceMapComplex.obj
      (orderNerveRealizationSingularModule P) ⟶
    AlgebraicTopology.AlternatingFaceMapComplex.obj
      (orderNerveRealizationSingularModule Q) :=
  AlgebraicTopology.AlternatingFaceMapComplex.map
    (CategoryTheory.Functor.whiskerRight
      (TopCat.toSSet.map (orderNerveRealizationMap f hf)) (ModuleCat.free ℤ))

/-- The actual realization comparison is natural on the actual chain complexes. -/
theorem orderNerveRealizationChainComparison_natural (f : P → Q) (hf : Monotone f) :
    mathlibOrderNerveChainMap f hf ≫ orderNerveRealizationChainComparison Q =
      orderNerveRealizationChainComparison P ≫ orderNerveRealizationSingularChainMap f hf := by
  change (AlgebraicTopology.alternatingFaceMapComplex _).map _ ≫
      (AlgebraicTopology.alternatingFaceMapComplex _).map _ =
    (AlgebraicTopology.alternatingFaceMapComplex _).map _ ≫
      (AlgebraicTopology.alternatingFaceMapComplex _).map _
  dsimp  [mathlibOrderNerveModuleMap]
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.whiskerRight_comp,
    ← CategoryTheory.Functor.whiskerRight_comp, orderNerveRealizationUnit_natural]

/-- Naturality also holds on actual categorical second homology. -/
theorem orderNerveRealizationH2Comparison_natural (f : P → Q) (hf : Monotone f) :
    (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
        (mathlibOrderNerveChainMap f hf) ≫ orderNerveRealizationH2Comparison Q =
      orderNerveRealizationH2Comparison P ≫
        (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
          (orderNerveRealizationSingularChainMap f hf) := by
  grind [HomologicalComplex.homologyFunctor, orderNerveRealizationChainComparison_natural, orderNerveRealizationH2Comparison]

/-- The canonical continuous simplex in the actual geometric realization, obtained
by realizing the Yoneda map of a nerve simplex. -/
def orderNerveRealizationSimplex (P : Type) [PartialOrder P]
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n)) :
    SimplexCategory.toTop.obj n ⟶ orderNerveRealization P :=
  SSet.toTopSimplex.inv.app n ≫ SSet.toTop.map (SSet.yonedaEquiv.symm s)

/-- Realized simplex maps commute with actual monotone maps of posets. -/
theorem orderNerveRealizationSimplex_natural {P Q : Type} [PartialOrder P]
    [PartialOrder Q] (f : P → Q) (hf : Monotone f) {n : SimplexCategory}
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
theorem orderNerveRealizationSimplex_jointly_surjective (P : Type) [PartialOrder P]
    (x : orderNerveRealization P) :
    ∃ (n : SimplexCategory) (s : (nerve P).obj (Opposite.op n))
      (z : SimplexCategory.toTop.obj n), orderNerveRealizationSimplex P s z = x := by
  obtain ⟨j, y, hy⟩ := CategoryTheory.Limits.Types.jointly_surjective_of_isColimit (CategoryTheory.Limits.isColimitOfPreserves (CategoryTheory.forget TopCat) (CategoryTheory.Limits.isColimitOfPreserves SSet.toTop
    (CategoryTheory.Presheaf.colimitOfRepresentable (nerve P)))) x
  refine ⟨j.unop.1.unop, j.unop.2, SSet.toTopSimplex.hom.app _ y, ?_⟩
  change SSet.toTop.map (SSet.yonedaEquiv.symm j.unop.2)
      (SSet.toTopSimplex.inv.app _ (SSet.toTopSimplex.hom.app _ y)) = x
  have hi := congrArg (fun k => k y) (SSet.toTopSimplex.hom_inv_id_app j.unop.1.unop)
  change SSet.toTopSimplex.inv.app j.unop.1.unop
    (SSet.toTopSimplex.hom.app j.unop.1.unop y) = y at hi
  aesop

/-- Continuity on the actual realization is detected by its canonical continuous simplices. -/
theorem orderNerveRealization_continuous_iff (P : Type) [PartialOrder P]
    {X : Type*} [TopologicalSpace X] (f : orderNerveRealization P → X) :
    Continuous f ↔ ∀ (n : SimplexCategory) (s : (nerve P).obj (Opposite.op n)),
      Continuous (f ∘ orderNerveRealizationSimplex P s) := by
  constructor
  · fun_prop
  · intro h
    letI := sSetTopAdj.leftAdjoint_preservesColimits
    apply (TopCat.continuous_iff_of_isColimit _ (CategoryTheory.Limits.isColimitOfPreserves SSet.toTop
      (CategoryTheory.Presheaf.colimitOfRepresentable (nerve P))) f).mpr
    intro j
    convert ((h j.unop.1.unop j.unop.2).comp
      (SSet.toTopSimplex.hom.app j.unop.1.unop).hom.continuous) using 1
    all_goals try rfl
    funext y
    change f (SSet.toTop.map (SSet.yonedaEquiv.symm j.unop.2) y) =
      f (SSet.toTop.map (SSet.yonedaEquiv.symm j.unop.2)
        (SSet.toTopSimplex.inv.app j.unop.1.unop
          (SSet.toTopSimplex.hom.app j.unop.1.unop y)))
    have hi := congrArg (fun k => k y) (SSet.toTopSimplex.hom_inv_id_app j.unop.1.unop)
    change SSet.toTopSimplex.inv.app j.unop.1.unop
      (SSet.toTopSimplex.hom.app j.unop.1.unop y) = y at hi
    grind

/-- Closedness on the actual realization is detected simplex by simplex. -/
theorem orderNerveRealization_isClosed_iff (P : Type) [PartialOrder P]
    (U : Set (orderNerveRealization P)) :
    IsClosed U ↔ ∀ (n : SimplexCategory) (s : (nerve P).obj (Opposite.op n)),
      IsClosed (orderNerveRealizationSimplex P s ⁻¹' U) := by
  simpa using
    (by
      constructor
      · intro h n s
        exact h.preimage (orderNerveRealizationSimplex P s).hom.continuous
      · intro h
        letI := sSetTopAdj.leftAdjoint_preservesColimits
        apply (TopCat.isOpen_iff_of_isColimit _ (CategoryTheory.Limits.isColimitOfPreserves SSet.toTop
          (CategoryTheory.Presheaf.colimitOfRepresentable (nerve P))) Uᶜ).mpr
        intro j
        convert ((h j.unop.1.unop j.unop.2).preimage
          (SSet.toTopSimplex.hom.app j.unop.1.unop).hom.continuous) using 1
        all_goals try rfl
        ext y
        change SSet.toTop.map (SSet.yonedaEquiv.symm j.unop.2) y ∈ Uᶜ ↔
          SSet.toTop.map (SSet.yonedaEquiv.symm j.unop.2)
            (SSet.toTopSimplex.inv.app j.unop.1.unop
              (SSet.toTopSimplex.hom.app j.unop.1.unop y)) ∈ Uᶜ
        have hi := congrArg (fun k => k y) (SSet.toTopSimplex.hom_inv_id_app j.unop.1.unop)
        change SSet.toTopSimplex.inv.app j.unop.1.unop
          (SSet.toTopSimplex.hom.app j.unop.1.unop y) = y at hi
        grind : IsOpen Uᶜ ↔ ∀ (n : SimplexCategory) (s : (nerve P).obj (Opposite.op n)),
      IsOpen (orderNerveRealizationSimplex P s ⁻¹' Uᶜ))

open scoped Classical
/-- Affine interpolation of vertex values on a genuine topological nerve simplex. -/
def orderNerveAffineSimplex {P : Type} [PartialOrder P] (v : P → ℝ)
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n)) :
    C(SimplexCategory.toTop.obj n, ℝ) where
  toFun z := ∑ i, z.down.weights i * v (s.obj i)
  continuous_toFun := by
    fun_prop

/-- Affine interpolation respects every actual topological simplex operator. -/
theorem orderNerveAffineSimplex_operator {P : Type} [PartialOrder P] (v : P → ℝ)
    {m n : SimplexCategory} (a : m ⟶ n) (s : (nerve P).obj (Opposite.op n))
    (z : SimplexCategory.toTop.obj m) :
    orderNerveAffineSimplex v s (SimplexCategory.toTop.map a z) =
      orderNerveAffineSimplex v ((nerve P).map a.op s) z := by
  classical
  change (∑ j, (Finsupp.mapDomain a.toOrderHom z.down.weights) j * _) =
    ∑ i, z.down.weights i * v (s.obj (a.toOrderHom i))
  change (∑ j, (fun j => _) j * _) = _
  rw [(by
    funext j
    simp [FunOnFinite.linearMap_apply_apply, Finsupp.mapDomain_apply, Finsupp.sum_fintype,
      Finsupp.single_apply, Finset.sum_filter] : (fun j => (Finsupp.mapDomain a.toOrderHom z.down.weights) j) =
      FunOnFinite.linearMap ℝ ℝ a.toOrderHom z.down.weights)]
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
  convert (Finset.sum_fiberwise Finset.univ a.toOrderHom
    (fun i => z.down.weights i * v (s.obj (a.toOrderHom i)))) using 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  grind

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
        exact congrArg _ a.unop.2 }

/-- Continuous affine interpolation of arbitrary vertex values on the actual realization. -/
def orderNerveAffineRealization {P : Type} [PartialOrder P] (v : P → ℝ) :
    orderNerveRealization P ⟶ TopCat.of ℝ := by
  letI := sSetTopAdj.leftAdjoint_preservesColimits
  exact (CategoryTheory.Limits.isColimitOfPreserves SSet.toTop
    (Presheaf.colimitOfRepresentable (nerve P))).desc (orderNerveAffineCocone v)

/-- The global affine function has the prescribed formula on each canonical simplex. -/
theorem orderNerveAffineRealization_simplex {P : Type} [PartialOrder P] (v : P → ℝ)
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n)) :
    orderNerveRealizationSimplex P s ≫ orderNerveAffineRealization v =
      TopCat.ofHom (orderNerveAffineSimplex v s) := by
  have h := (CategoryTheory.Limits.isColimitOfPreserves SSet.toTop
    (Presheaf.colimitOfRepresentable _)).fac (orderNerveAffineCocone v)
      (Opposite.op (Functor.elementsMk _ _ s))
  change SSet.toTop.map (SSet.yonedaEquiv.symm s) ≫ orderNerveAffineRealization v =
    SSet.toTopSimplex.hom.app n ≫ _ at h
  simp_all [orderNerveRealizationSimplex]

/-- A vertex indicator recovers each barycentric coordinate of a nondegenerate simplex. -/
theorem orderNerveAffineSimplex_indicator {P : Type} [PartialOrder P]
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n))
    (hs : Function.Injective s.obj) (i : Fin (n.len + 1))
    (z : SimplexCategory.toTop.obj n) :
    orderNerveAffineSimplex (fun p => if p = s.obj i then 1 else 0) s z = z.down.weights i := by
  classical
  simp [orderNerveAffineSimplex, hs.eq_iff]

/-- Every simplex with distinct vertices is injectively realized, including its boundary. -/
theorem orderNerveRealizationSimplex_injective {P : Type} [PartialOrder P]
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n))
    (hs : Function.Injective s.obj) : Function.Injective (orderNerveRealizationSimplex P s) := by
  classical
  intro z w h
  apply ULift.ext
  apply Convexity.StdSimplex.ext
  ext i
  let v : P → ℝ := fun p => if p = s.obj i then 1 else 0
  have hc := congrArg (fun k => k z) (orderNerveAffineRealization_simplex v s)
  have hd := congrArg (fun k => k w) (orderNerveAffineRealization_simplex v s)
  change orderNerveAffineRealization v (orderNerveRealizationSimplex P s z) =
    orderNerveAffineSimplex v s z at hc
  change orderNerveAffineRealization v (orderNerveRealizationSimplex P s w) =
    orderNerveAffineSimplex v s w at hd
  grind [orderNerveAffineSimplex_indicator]

end FiniteChains.Comb
namespace FiniteChains.Comb
variable {P : Type u} [PartialOrder P]

def strictTriangleEdge01 (t : StrictOrdTri P) : StrictOrdEdge P := ⟨(t.1.1, t.1.2.1), t.2.1⟩
def strictTriangleEdge12 (t : StrictOrdTri P) : StrictOrdEdge P := ⟨(t.1.2.1, t.1.2.2), t.2.2⟩
def strictTriangleEdge02 (t : StrictOrdTri P) : StrictOrdEdge P :=
  ⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩

/-- The genuine cellular boundary of a strict triangle, with its actual orientations. -/
theorem strictTriangle_bdry2_single (t : StrictOrdTri P) (n : ℤ) :
    bdry2 (strictOrderCx P) (Finsupp.single t n) =
      Finsupp.single (strictTriangleEdge01 t) n +
      Finsupp.single (strictTriangleEdge12 t) n -
      Finsupp.single (strictTriangleEdge02 t) n := by
  rw [bdry2_single]
  simp only [strictOrderCx, pathChain_cons]
  simp  
  abel

end FiniteChains.Comb
namespace FiniteChains.Comb
/-! The order on the genuine path-class universal cover of a partial-order nerve. -/
variable (P : Type u) [PartialOrder P]

/-- Actual path classes, with the lifted comparability order rather than any extra data. -/
def UOrder (a : P) := UV (orderCx P) a

variable {P} {a : P}

def uOrderEnd (v : UOrder P a) : P := endV v

def uOrderStep (v : UOrder P a) (q : P) (h : uOrderEnd v ≤ q) :
    UOrder P a := extend (ordPos h) v

theorem uOrderStep_end (v : UOrder P a) (q : P) (h : uOrderEnd v ≤ q) :
    uOrderEnd (uOrderStep v q h) = q := endV_extend rfl

theorem uOrderStep_refl (v : UOrder P a) :
    uOrderStep v (uOrderEnd v) (le_refl _) = v := by
  have h := extendList_htpy 
    (isPath_ordPos _) (htpy_ordSelf_nil (uOrderEnd v))
  aesop

/-- Triangle homotopy makes successive lifted comparabilities compose. -/
theorem uOrderStep_comp (v : UOrder P a) {q r : P} (h : uOrderEnd v ≤ q) (hqr : q ≤ r) :
    uOrderStep (uOrderStep v q h) r ((uOrderStep_end v q h).le.trans hqr) =
      uOrderStep v r (h.trans hqr) := by
  have ht := extendList_htpy  
    ((isPath_ordPos  h).append (isPath_ordPos  hqr))
    (htpy_orderCx_tri  h hqr)
  have hg : ordPos ((uOrderStep_end v q h).le.trans hqr) = ordPos hqr := by
    all_goals grind [uOrderStep_end]
  change extend _
    (extend _ v) = extend _ v
  simp_all

def UOrderLe (v w : UOrder P a) : Prop :=
  ∃ h : uOrderEnd v ≤ uOrderEnd w, uOrderStep v (uOrderEnd w) h = w

theorem uOrderStep_eq_of_end_eq (v : UOrder P a) (q : P)
    (h : uOrderEnd v ≤ q) (hq : q = uOrderEnd v) : uOrderStep v q h = v := by
  grind [uOrderStep_refl]

instance uOrderPartialOrder : PartialOrder (UOrder P a) where
  le := UOrderLe
  le_refl v := ⟨le_refl _, uOrderStep_refl v⟩
  le_trans v w z hvw hwz := by
    grind [uOrderStep_comp, UOrderLe]
  le_antisymm v w hvw hwv := by
    obtain ⟨hvw, hew⟩ := hvw
    obtain ⟨hwv, _⟩ := hwv <;> grind [uOrderStep_eq_of_end_eq]

theorem uOrderEnd_monotone : Monotone (uOrderEnd (P := P) (a := a)) :=
  fun _ _ h => h.1

end FiniteChains.Comb
namespace FiniteChains.Comb
variable {P : Type u} [PartialOrder P] {a : P}

/-- The actual deck action preserves the genuine lifted partial order. -/
theorem uOrder_deckV_monotone (g : Pi1 (orderCx P) a) :
    @Monotone (UOrder P a) (UOrder P a)
      (uOrderPartialOrder (P := P) (a := a)).toPreorder
      (uOrderPartialOrder (P := P) (a := a)).toPreorder (deckV g) := by
  rintro v z ⟨h, he⟩
  refine ⟨by simpa  [uOrderEnd] using h, ?_⟩
  simpa  [uOrderEnd] using (by
    unfold uOrderStep
    rw [(by
      all_goals simp [uOrderEnd] : ordPos (by simpa  [uOrderEnd] using h :
        uOrderEnd (deckV g v) ≤ (uOrderEnd z)) = ordPos h), extend_deckV] : uOrderStep (deckV g v) (uOrderEnd z) (by simpa  [uOrderEnd] using h) =
      deckV g (uOrderStep v (uOrderEnd z) h)).trans (congrArg _ he)

/-- Deck transformations are actual order isomorphisms of the path-class cover. -/
def uOrderDeckOrderIso (g : Pi1 (orderCx P) a) : UOrder P a ≃o UOrder P a where
  toFun := deckV g
  invFun := deckV g⁻¹
  left_inv v := by rw [← deckV_mul, inv_mul_cancel, deckV_one]
  right_inv v := by rw [← deckV_mul, mul_inv_cancel, deckV_one]
  map_rel_iff' {v z} := by
    change UOrderLe (deckV g v) (deckV g z) ↔ UOrderLe v z
    constructor
    · intro h
      have hi := uOrder_deckV_monotone g⁻¹ h
      change UOrderLe _ _ at hi
      simpa  [← deckV_mul, deckV_one] using hi
    · exact fun h => uOrder_deckV_monotone g h

/-- The deck action on the actual lifted-order type. -/
def uOrderDeck (g : Pi1 (orderCx P) a) (v : UOrder P a) : UOrder P a := deckV g v

theorem uOrderDeck_end (g : Pi1 (orderCx P) a) (v : UOrder P a) :
    uOrderEnd (uOrderDeck g v) = uOrderEnd v := endV_deckV g v

/-! Unique interval lifts in the genuine path-class universal-cover order. -/
theorem uOrderStep_le (v : UOrder P a) (q : P) (h : uOrderEnd v ≤ q) :
    v ≤ uOrderStep v q h := by
  change UOrderLe _ _
  unfold UOrderLe
  simp  [uOrderStep_end]
  grind

def uOrderBack (v : UOrder P a) (q : P) (h : q ≤ uOrderEnd v) :
    UOrder P a := extend (ordNeg h) v

theorem uOrderBack_end (v : UOrder P a) (q : P) (h : q ≤ uOrderEnd v) :
    uOrderEnd (uOrderBack v q h) = q := endV_extend rfl

/-- The endpoint map of actual path classes is a poset covering whenever the base
order complex is connected. -/
theorem uOrderEnd_isPosetCover (hc : IsConnected (orderCx P)) :
    IsPosetCover (uOrderEnd (P := P) (a := a)) where
  mono := uOrderEnd_monotone
  surj := endV_surjective hc
  up := fun v q h => by
    refine ⟨uOrderStep v q h, ⟨uOrderStep_le v q h, uOrderStep_end v q h⟩, ?_⟩
    intro w hw
    obtain ⟨hle, he⟩ := hw.1 <;> grind
  down := fun v q h => by
    refine ⟨uOrderBack v q h, ⟨by
      let hb  :=
        (uOrderBack_end v q h).le.trans h
      refine ⟨hb, ?_⟩
      change extend _ _ = v
      rw [(by
        apply Prod.ext
        · apply Subtype.ext
          exact Prod.ext (uOrderBack_end v q h) rfl
        · rfl : ordPos hb = revGerm (ordNeg h))]
      exact extend_revGerm rfl, uOrderBack_end v q h⟩, ?_⟩
    intro w hw
    obtain ⟨hle, he⟩ := hw.1
    exact (by
      rw [← (by
      all_goals grind : ordNeg hle = ordNeg h)]
      exact extend_revGerm (eb := ordPos hle) rfl : _ = w).symm.trans (congrArg (extend _) he)

end FiniteChains.Comb
namespace FiniteChains.Davis
open RACG Mirror Comb
/-!
# The construction `Z` is equivariant

The copies of the base are attached in every marked chamber by the *same* marked map `att`,
which depends on the mirror type of a cell only.  Therefore the deck action of the Coxeter group
on the poset of spherical cosets (`FiniteChains.Davis.sphAct`) lifts to the complex `Z` of
modified chambers, for every group element `k` that preserves the set `M` of marked chambers —
in the application, for every element of `Γ`.

* `FiniteChains.Davis.zAct` — the action of such a `k` on `Z`, and `FiniteChains.Davis.zActIso`
  its packaging as an order automorphism;
* `FiniteChains.Davis.inZChamber_zAct` — it carries the chamber of `w` to the chamber of `k w`;
* `FiniteChains.Davis.zAct_zNew` — it carries the copy of the base attached at `w` to the copy
  attached at `k w`, by the identity of `X`: the marked attaching map is the same in every
  chamber.

Only the action on `Z` is built here; the quotient of `Z` by this action and the resulting
covering description are not constructed.
-/

variable {V : Type u} [DecidableEq V] {A : CommRel V} {X : Type u} [Preorder X]
  {M : CayGroup A → Prop} {att : NeSpx A →o X}

section Act

variable (k : CayGroup A) (hk : ∀ w : CayGroup A, M (k * w) ↔ M w)

end Act

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Mirror Comb
/-!
# The quotient `Q = Z/Γ` of the complex of modified chambers

`RequestProject/ChamberZPoset.lean` builds the poset `Z` of modified chambers: the poset of
spherical cosets with the apex of every marked chamber replaced by a copy of the base poset `X`.
Here the marking is the one of the article,

    Γ = ker (phi : W → (ℤ/2)^S),

and this file builds the **quotient** of that poset and the projection onto it.

* `FiniteChains.Davis.QCube A` — a closed cube of `C(L)`: a simplex `T` of `L` together with the
  signs of the coordinates outside `T` (normalised to `0` on `T`), ordered by the face order
  `(T,η) ≤ (U,θ) ↔ T ⊆ U ∧ η|_{S∖U} = θ|_{S∖U}`;
* `FiniteChains.Davis.Qpos A X att` — the cubes other than the all-positive vertex `(∅,0)`,
  together with **one** adjoined copy of the base poset `X`, glued by the same attaching map
  `att` as in `Z`, in the same mapping-cylinder orientation;
* `FiniteChains.Davis.zProj` — the projection `Z → Q`, `w W_T ↦ (T, phi w |_{S∖T})` on old cells
  and the identity on the copies of the base;
* `zProj_monotone`, `zProj_surjective`, `zProj_zAct` (`Γ`-invariance) and
  `exists_zAct_of_zProj_eq` (**the fibres are exactly the `Γ`-orbits**).

The covering property of `zProj` is proved in `RequestProject/ChamberQuotientCover.lean`.
-/

variable {V : Type u} [DecidableEq V] {A : CommRel V} {X : Type u} [Preorder X]

/-! ### The marking by `Γ` -/

/-- The marked chambers of the article: those indexed by `Γ = ker(W → (ℤ/2)^S)`. -/
def IsGamma (A : CommRel V) (w : CayGroup A) : Prop := phi A w = 0

theorem isGamma_one : IsGamma A (1 : CayGroup A) := by
  rfl

/-! ### The cubes of `C(L)` -/

/-- **A closed cube of `C(L)`**: a simplex `T` of `L` (the directions in which the cube is not
degenerate) together with the signs of the remaining coordinates; the signs on `T` are
normalised to zero. -/
structure QCube (A : CommRel V) : Type u where
  /-- The set of directions of the cube: a simplex of `L`. -/
  spx : Finset V
  /-- The fixed signs of the cube. -/
  sgn : V → ZMod 2
  /-- The directions form a simplex of `L`. -/
  isSimplex : IsSimplex A spx
  /-- The signs in the directions of the cube are normalised to zero. -/
  sgn_eq_zero : ∀ v ∈ spx, sgn v = 0

/-- Two cubes with the same directions and the same signs outside them are equal. -/
theorem QCube.ext' {c d : QCube A} (hs : c.spx = d.spx)
    (hv : ∀ v, v ∉ d.spx → c.sgn v = d.sgn v) : c = d := by
  have hsgn : c.sgn = d.sgn := by
    funext v
    by_cases h : v ∈ d.spx
    · rw [c.sgn_eq_zero v (by grind), d.sgn_eq_zero v h]
    grind
  obtain ⟨s, e, h1, h2⟩ := c <;> simp_all

/-- **The face order of the cubes**: a face has fewer directions and agrees with the signs of
the bigger cube outside it. -/
instance : PartialOrder (QCube A) where
  le c d := c.spx ⊆ d.spx ∧ ∀ v, v ∉ d.spx → c.sgn v = d.sgn v
  le_refl c := ⟨Finset.Subset.refl _, fun _ _ => rfl⟩
  le_trans c d e hcd hde :=
    ⟨hcd.1.trans hde.1, fun v hv =>
      (hcd.2 v (fun h => hv (hde.1 h))).trans (hde.2 v hv)⟩
  le_antisymm c d hcd hdc :=
    QCube.ext' (Finset.Subset.antisymm hcd.1 hdc.1) hcd.2

/-! ### The quotient poset -/

/-- The cubes of `C(L)` other than the all-positive vertex: the vertex `(∅,0)` is removed and
replaced by the copy of the base poset. -/
def QOld (A : CommRel V) : Type u := {c : QCube A // ¬ (c.spx = ∅ ∧ c.sgn = 0)}

/-- **The quotient poset `Q = Z/Γ`**: the retained cubes of `C(L)` together with one copy of the
base poset `X`, glued along the same attaching map as in `Z`. -/
def Qpos (A : CommRel V) (X : Type u) [Preorder X] (_att : NeSpx A →o X) : Type u :=
  QOld A ⊕ X

variable {att : NeSpx A →o X}

/-- A retained cube of `Q`. -/
def qOld (c : QCube A) (hc : ¬ (c.spx = ∅ ∧ c.sgn = 0)) : Qpos A X att := Sum.inl ⟨c, hc⟩

/-- An element of the copy of the base poset in `Q`. -/
def qNew (x : X) : Qpos A X att := Sum.inr x

/-- The order of `Q`, the same mapping-cylinder orientation as in `Z`. -/
protected def Qle : Qpos A X att → Qpos A X att → Prop
  | Sum.inl c, Sum.inl d => c.1 ≤ d.1
  | Sum.inl _, Sum.inr _ => False
  | Sum.inr x, Sum.inl d =>
      d.1.sgn = 0 ∧ ∃ h : d.1.spx.Nonempty, x ≤ att ⟨d.1.spx, h, d.1.isSimplex⟩
  | Sum.inr x, Sum.inr y => x ≤ y

instance qposPreorder : Preorder (Qpos A X att) where
  le := Davis.Qle
  le_refl q := by
    cases q <;> simp [Davis.Qle]
  le_trans q q' q'' hqq' hq'q'' := by
    cases q with
    | inl c =>
        cases q' with
        | inl d =>
            cases q'' <;> grind [Davis.Qle]
        | inr y => exact hqq'.elim
    | inr x =>
        cases q' with
        | inl d =>
            cases q'' with
            | inl e =>
                obtain ⟨hne, hx⟩ := hqq'.2
                exact ⟨(by
                  funext v
                  show e.1.sgn v = 0
                  by_cases hv : v ∈ e.1.spx
                  · exact e.1.sgn_eq_zero v hv
                  · rw [← hq'q''.2 v hv, (by
                      exact congrFun (hqq'.1) v : d.1.sgn v = 0)]), Finset.Nonempty.mono hq'q''.1 hne, le_trans hx (att.monotone (hq'q''.1))⟩
            | inr y => exact hq'q''.elim
        | inr y =>
            cases q'' <;> grind [Davis.Qle]

/-- The inclusion of the copy of the base poset in `Q` is monotone. -/
theorem qNew_monotone : Monotone (qNew (A := A) (X := X) (att := att)) := fun _ _ h => h

/-! ### Parity of the representative of a spherical coset -/

/-- The parity of the representative of a spherical coset is well defined outside its type. -/
theorem phi_rep_eq_of_inChamber {x : CayGroup A} {p : Sph A} (h : InChamber x p) {v : V}
    (hv : v ∉ p.spx) : phi A p.rep v = phi A x v := by
  have hmul : phi A x = phi A p.rep + phi A (p.rep⁻¹ * x) := by
    have := phi_mul A p.rep (p.rep⁻¹ * x)
    simp_all
  have hzero  :=
    phi_eq_zero_of_mem_specialSub A h (by omega)
  simp_all

/-- `p ≤ q` puts the representative of `p` in the coset of `q`. -/
theorem inChamber_rep_of_le {p q : Sph A} (h : p ≤ q) : InChamber p.rep q := by
  have := Subgroup.inv_mem _ h.2
  aesop

/-- **Two cells of one chamber with the same type coincide.** -/
theorem eq_of_inChamber_spx_eq {x : CayGroup A} {r r' : Sph A} (hr : InChamber x r)
    (hr' : InChamber x r') (hs : r.spx = r'.spx) : r = r' := by
  refine Sph.ext' ((existsUnique_shortest_coset A (commuting_of_isSimplex r.isSimplex) x).unique ?_ ?_) hs
  · refine ⟨?_, fun s hs' => r.no_rdesc s (Finset.mem_coe.1 hs')⟩
    have := Subgroup.inv_mem _ hr
    simp_all
  · refine ⟨?_, fun s hs' => r'.no_rdesc s (Finset.mem_coe.1 (by grind))⟩
    have := Subgroup.inv_mem _ hr'
    simp_all

/-! ### The projection -/

/-- The signs of the cube under a spherical coset. -/
def qProjSgn (p : Sph A) : V → ZMod 2 :=
  fun v => if v ∈ p.spx then 0 else phi A p.rep v

/-- **The cube under a spherical coset**: `w W_T ↦ (T, phi w |_{S∖T})`. -/
def qProjCube (p : Sph A) : QCube A where
  spx := p.spx
  sgn := qProjSgn p
  isSimplex := p.isSimplex
  sgn_eq_zero v hv := by simp_all [qProjSgn]

@[simp] theorem qProjCube_spx (p : Sph A) : (qProjCube p).spx = p.spx := rfl

theorem qProjCube_sgn_of_not_mem {p : Sph A} {v : V} (hv : v ∉ p.spx) :
    (qProjCube p).sgn v = phi A p.rep v := by simp_all [qProjCube, qProjSgn]

/-- The formula for the cube under a spherical coset is independent of the representative. -/
theorem qProjCube_eq_iff {p : Sph A} {c : QCube A} :
    qProjCube p = c ↔ p.spx = c.spx ∧ ∀ v, v ∉ c.spx → phi A p.rep v = c.sgn v := by
  constructor
  · grind [qProjCube_sgn_of_not_mem, qProjCube]
  · rintro ⟨hs, hv⟩
    refine QCube.ext' hs (fun v hvc => ?_)
    grind [qProjCube_sgn_of_not_mem]

/-- A cell whose cube is retained is not a marked apex. -/
theorem not_isMarkedApex_of_qProjCube_eq {r : Sph A} {c : QCube A}
    (hc : ¬ (c.spx = ∅ ∧ c.sgn = 0)) (h : qProjCube r = c) :
    ¬ IsMarkedApex (IsGamma A) r := by
  rintro ⟨hemp, hrep⟩
  refine hc ⟨by aesop, ?_⟩
  funext v
  rw [← h, qProjCube_sgn_of_not_mem (by grind)]
  exact congrFun (hrep) v

/-- **The projection `Z → Q`.** -/
def zProj : Zpos A X (IsGamma A) att → Qpos A X att
  | Sum.inl p => qOld (qProjCube p.1) (by
    rintro ⟨hemp, hsgn⟩
    refine p.property ⟨hemp, ?_⟩
    funext v
    rw [← qProjCube_sgn_of_not_mem (by simp_all)]
    simp_all)
  | Sum.inr wx => qNew wx.2

@[simp] theorem zProj_zNew (w : {w : CayGroup A // IsGamma A w}) (x : X) :
    zProj (A := A) (att := att) (zNew w x) = qNew x := rfl

/-- **The projection is monotone.** -/
theorem zProj_monotone : Monotone (zProj (A := A) (X := X) (att := att)) := by
  rintro (p | ⟨u, x⟩) (q | ⟨v, y⟩) h
  · refine ⟨h.1, fun w hw => ?_⟩
    rw [qProjCube_sgn_of_not_mem (fun hc => hw (h.1 hc)), qProjCube_sgn_of_not_mem hw]
    exact (phi_rep_eq_of_inChamber (inChamber_rep_of_le h) hw).symm
  · exact h.elim
  · obtain ⟨hne, hx⟩ := h.2
    refine ⟨?_, hne, hx⟩
    funext w
    by_cases hw : w ∈ q.1.spx
    · exact (qProjCube q.1).sgn_eq_zero w hw
    · rw [qProjCube_sgn_of_not_mem hw, phi_rep_eq_of_inChamber h.1 hw]
      exact congrFun (u.2) w
  · exact h.2

/-! ### Surjectivity -/

section Surjective

variable [Fintype V]

/-- **Every cube of the quotient is the image of a cell of `Z`.** -/
theorem exists_zOld_qProjCube (c : QCube A) :
    ∃ p : Sph A, qProjCube p = c := by
  obtain ⟨w, hw⟩ := phi_surjective A c.sgn
  refine ⟨chamberPt w c.isSimplex, ?_⟩
  rw [qProjCube_eq_iff]
  refine ⟨rfl, fun v hv => ?_⟩
  rw [phi_rep_eq_of_inChamber (chamberPt_inChamber w c.isSimplex) (by trivial), hw]

/-- **The projection is onto.** -/
theorem zProj_surjective : Function.Surjective (zProj (A := A) (X := X) (att := att)) := by
  rintro (⟨c, hc⟩ | x)
  · obtain ⟨p, hp⟩ := exists_zOld_qProjCube c
    refine ⟨zOld p (not_isMarkedApex_of_qProjCube_eq hc hp), ?_⟩
    aesop
  · exact ⟨zNew ⟨1, isGamma_one⟩ x, rfl⟩

end Surjective

/-! ### `Γ`-invariance and the fibres -/

variable {k : CayGroup A}

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Mirror Comb
/-!
# The projection `Z → Q = Z/Γ` is a covering

`RequestProject/ChamberQuotient.lean` builds the quotient poset `Q` and the projection `zProj`.
Here the covering property is proved by **explicit unique lifts**: for every cell `z` of `Z` the
projection identifies the cells above `z` with the cells above `zProj z`, and likewise below.

* `FiniteChains.Davis.existsUnique_isGamma_inChamber` — a coset all of whose signs outside its
  type vanish contains exactly one element of `Γ` (this is the lift of the mixed order relation
  between the copy of the base and an old cell);
* `existsUnique_up_old`, `existsUnique_up_inChamber`, `existsUnique_down_old` — the unique lifts
  of the cofaces and the faces of an old cell, from the parity description of `W_T`;
* `FiniteChains.Davis.zProj_isPosetCover` and
  `FiniteChains.Davis.isCovering_orderCxMap_zProj` — the resulting combinatorial covering of the
  order complexes;
* `FiniteChains.Davis.pi1Map_qNew_injective` — **the conclusion**: the inclusion of the base
  poset `X` in the quotient `Q` is injective on fundamental groups.  The covering datum is
  supplied by the construction, not assumed.
-/

variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V} {X : Type u} [Preorder X]
  {att : NeSpx A →o X}

/-! ### The unique element of `Γ` in a coset with vanishing outer signs -/

omit [Fintype V] in
/-- **A coset whose signs outside its type vanish contains exactly one element of `Γ`.** -/
theorem existsUnique_isGamma_inChamber {p : Sph A}
    (h : ∀ v, v ∉ p.spx → phi A p.rep v = 0) :
    ∃! g : CayGroup A, IsGamma A g ∧ InChamber g p := by
  obtain ⟨u, hu, hphiu⟩ := exists_mem_specialSub_phi_eq A p.spx
    (fun v => if v ∈ p.spx then phi A p.rep v else 0) (fun v hv => by grind)
  refine ⟨p.rep * u, ⟨?_, ?_⟩, ?_⟩
  · funext v
    simp  [phi_mul, hphiu]
    all_goals grind
  · simp_all [InChamber]
  · rintro g ⟨hg, hgp⟩
    have := eq_one_of_mem_specialSub_of_phi_eq_zero A
      (commuting_of_isSimplex p.isSimplex) (by
      rw [(by group : (p.rep * u)⁻¹ * g = u⁻¹ * (p.rep⁻¹ * g))]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hu) hgp : (p.rep * u)⁻¹ * g ∈ specialSub A (p.spx : Set V)) (by
      simp only [phi_mul, phi_inv, (by
        funext w
        simp  [phi_mul, hphiu]
        grind : phi A (p.rep * u) = 0),
        show phi A g = 0 from hg]
      simp)
    exact (inv_mul_eq_one.mp this).symm

/-! ### Unique lifts of the cofaces and the faces of an old cell -/

omit [Fintype V] in
/-- **Unique lift of a coface of an old cell.** -/
theorem existsUnique_up_old {p : Sph A} {c : QCube A} (hle : qProjCube p ≤ c) :
    ∃! r : Sph A, p ≤ r ∧ qProjCube r = c := by
  refine ⟨chamberPt p.rep c.isSimplex, ⟨⟨hle.1, ?_⟩, ?_⟩, ?_⟩
  · have := Subgroup.inv_mem _ (chamberPt_inChamber p.rep c.isSimplex)
    simp_all
  · rw [qProjCube_eq_iff]
    refine ⟨rfl, fun v hv => ?_⟩
    rw [phi_rep_eq_of_inChamber (chamberPt_inChamber p.rep c.isSimplex) (by trivial), ← qProjCube_sgn_of_not_mem (fun hc => hv (hle.1 hc))]
    exact hle.2 v hv
  · rintro r ⟨hpr, hrc⟩
    refine eq_of_inChamber_spx_eq  (inChamber_rep_of_le hpr)
      (chamberPt_inChamber p.rep c.isSimplex) ?_
    aesop

omit [Fintype V] in
/-- **Unique lift of a cube inside a chamber**: a cube of the quotient with vanishing signs has
exactly one lift in the chamber of a given element of `Γ`. -/
theorem existsUnique_up_inChamber {w : CayGroup A} (hw : IsGamma A w) {c : QCube A}
    (hsgn : c.sgn = 0) :
    ∃! r : Sph A, InChamber w r ∧ qProjCube r = c := by
  refine ⟨chamberPt w c.isSimplex, ⟨chamberPt_inChamber w c.isSimplex, ?_⟩, ?_⟩
  · rw [qProjCube_eq_iff]
    refine ⟨rfl, fun v hv => ?_⟩
    rw [phi_rep_eq_of_inChamber (chamberPt_inChamber w c.isSimplex) (by trivial), show phi A w v = 0 from by exact congrFun (hw) v]
    simp_all
  · rintro r ⟨hwr, hrc⟩
    refine eq_of_inChamber_spx_eq  hwr (chamberPt_inChamber w c.isSimplex) ?_
    aesop

omit [Fintype V] in
/-- **Unique lift of a face of an old cell.**  The face directions fix the element of `W_T`
modulo the special subgroup of the face, by the parity description of `W_T`. -/
theorem existsUnique_down_old {p : Sph A} {c : QCube A} (hle : c ≤ qProjCube p) :
    ∃! r : Sph A, r ≤ p ∧ qProjCube r = c := by
  classical
  have hUT : c.spx ⊆ p.spx := hle.1
  have hout : ∀ v, v ∉ p.spx → c.sgn v = phi A p.rep v := by
    intro v hv
    rw [hle.2 v hv, qProjCube_sgn_of_not_mem hv]
  -- the element of `W_T` correcting the parities inside `T`
  obtain ⟨u, hu, hphiu⟩ := exists_mem_specialSub_phi_eq A p.spx
    (fun v => if v ∈ p.spx then c.sgn v + phi A p.rep v else 0) (fun v hv => by simp [hv])
  set r : Sph A := chamberPt (p.rep * u) c.isSimplex with hrdef
  have hinr : InChamber (p.rep * u) r := chamberPt_inChamber _ _
  have hrspx : r.spx = c.spx := rfl
  have hrc : qProjCube r = c := by
    rw [qProjCube_eq_iff]
    refine ⟨hrspx, fun v hv => ?_⟩
    have hv' : v ∉ r.spx := by rw [hrspx]; exact hv
    rw [phi_rep_eq_of_inChamber hinr hv']
    simp only [phi_mul, Pi.add_apply, hphiu]
    by_cases hvT : v ∈ p.spx
    · rw [if_pos hvT]
      have hre : phi A p.rep v + (c.sgn v + phi A p.rep v)
          = c.sgn v + (phi A p.rep v + phi A p.rep v) := by ring
      rw [hre, zmod2_add_self, add_zero]
    · rw [if_neg hvT, add_zero, hout v hvT]
  have hrp : r ≤ p := by
    refine ⟨by rw [hrspx]; exact hUT, ?_⟩
    have h1 : r.rep⁻¹ * (p.rep * u) ∈ specialSub A (r.spx : Set V) := hinr
    have h2 : r.rep⁻¹ * (p.rep * u) ∈ specialSub A (p.spx : Set V) :=
      specialSub_mono (by exact_mod_cast (show r.spx ⊆ p.spx by rw [hrspx]; exact hUT)) h1
    have h3 : r.rep⁻¹ * p.rep = (r.rep⁻¹ * (p.rep * u)) * u⁻¹ := by group
    rw [h3]
    exact Subgroup.mul_mem _ h2 (Subgroup.inv_mem _ hu)
  refine ⟨r, ⟨hrp, hrc⟩, ?_⟩
  rintro r' ⟨hr'p, hr'c⟩
  have hspx : r.spx = r'.spx := by rw [hrspx, (qProjCube_eq_iff.1 hr'c).1]
  -- the two lifts differ by an element of `W_T` with parity supported in the face
  set k : CayGroup A := r.rep⁻¹ * r'.rep with hkdef
  have hkT : k ∈ specialSub A (p.spx : Set V) := by
    have h1 : r.rep⁻¹ * p.rep ∈ specialSub A (p.spx : Set V) := hrp.2
    have h2 : p.rep⁻¹ * r'.rep ∈ specialSub A (p.spx : Set V) := by
      have := Subgroup.inv_mem _ hr'p.2
      rwa [mul_inv_rev, inv_inv] at this
    have h3 : k = (r.rep⁻¹ * p.rep) * (p.rep⁻¹ * r'.rep) := by rw [hkdef]; group
    rw [h3]
    exact Subgroup.mul_mem _ h1 h2
  have hkout : ∀ v, v ∉ c.spx → phi A k v = 0 := by
    intro v hv
    have h1 : phi A r.rep v = c.sgn v := (qProjCube_eq_iff.1 hrc).2 v hv
    have h2 : phi A r'.rep v = c.sgn v := (qProjCube_eq_iff.1 hr'c).2 v hv
    have : phi A k v = phi A r.rep v + phi A r'.rep v := by
      rw [hkdef]
      simp only [phi_mul, phi_inv, Pi.add_apply]
    rw [this, h1, h2, zmod2_add_self]
  obtain ⟨k0, hk0U, hk0⟩ := exists_mem_specialSub_phi_eq A c.spx (phi A k)
    (fun v hv => hkout v hv)
  have hk0T : k0 ∈ specialSub A (p.spx : Set V) :=
    specialSub_mono (by exact_mod_cast hUT) hk0U
  have hkk0 : k = k0 :=
    phi_injOn_specialSub A (commuting_of_isSimplex p.isSimplex) hkT hk0T hk0.symm
  have hinr' : InChamber r'.rep r := by
    show r.rep⁻¹ * r'.rep ∈ specialSub A (r.spx : Set V)
    rw [← hkdef, hkk0, hrspx]
    exact hk0U
  exact (eq_of_inChamber_spx_eq (x := r'.rep) hinr' (inChamber_rep r') hspx).symm

/-! ### The projection is a covering of posets -/

/-- **The projection `Z → Q` is a covering of posets.** -/
theorem zProj_isPosetCover :
    Comb.IsPosetCover (zProj (A := A) (X := X) (att := att)) where
  mono := zProj_monotone
  surj := zProj_surjective
  up := fun z q h => by
    cases z with
    | inl p =>
        cases q with
        | inl cc =>
            obtain ⟨c, hc⟩ := cc
            obtain ⟨r, ⟨hpr, hrc⟩, huniq⟩ := existsUnique_up_old  (c := c) h
            refine ⟨zOld r (not_isMarkedApex_of_qProjCube_eq hc hrc), ⟨hpr, ?_⟩, ?_⟩
            · aesop
            · rintro (r' | ⟨v, y⟩) ⟨hle, hproj⟩
              · have  := huniq r'.1 ⟨hle, (congrArg Subtype.val (Sum.inl.inj hproj))⟩
                exact congrArg Sum.inl (Subtype.ext this)
              · exact absurd hproj (fun hcon => by cases hcon)
        | inr y => exact h.elim
    | inr wx =>
        cases q with
        | inl cc =>
            obtain ⟨c, hc⟩ := cc
            obtain ⟨hsgn, hne, hx⟩ := h
            obtain ⟨r, ⟨hwr, hrc⟩, huniq⟩ :=
              existsUnique_up_inChamber  wx.1.2 (c := c) hsgn
            have hspx  := (qProjCube_eq_iff.1 hrc).1
            refine ⟨zOld r (not_isMarkedApex_of_qProjCube_eq hc hrc), ⟨⟨hwr, ?_⟩, ?_⟩, ?_⟩
            · simp_all
            · exact congrArg Sum.inl (Subtype.ext hrc)
            · rintro (r' | ⟨v, y⟩) ⟨hle, hproj⟩
              · have  := huniq r'.1 ⟨hle.1, (congrArg Subtype.val (Sum.inl.inj hproj))⟩
                exact congrArg Sum.inl (Subtype.ext this)
              · exact absurd hproj (fun hcon => by cases hcon)
        | inr y =>
            refine ⟨zNew wx.1 y, ⟨⟨rfl, h⟩, rfl⟩, ?_⟩
            rintro (r' | ⟨v, y'⟩) ⟨hle, hproj⟩
            · exact absurd hproj (fun hcon => by cases hcon)
            · exact congrArg Sum.inr (Prod.ext hle.1.symm (Sum.inr.inj hproj))
  down := fun z q h => by
    cases z with
    | inl p =>
        cases q with
        | inl cc =>
            obtain ⟨c, hc⟩ := cc
            obtain ⟨r, ⟨hrp, hrc⟩, huniq⟩ := existsUnique_down_old  (c := c) h
            refine ⟨zOld r (not_isMarkedApex_of_qProjCube_eq hc hrc), ⟨hrp, ?_⟩, ?_⟩
            · aesop
            · rintro (r' | ⟨v, y⟩) ⟨hle, hproj⟩
              · have  := huniq r'.1 ⟨hle, (congrArg Subtype.val (Sum.inl.inj hproj))⟩
                exact congrArg Sum.inl (Subtype.ext this)
              · exact absurd hproj (fun hcon => by cases hcon)
        | inr y =>
            obtain ⟨hsgn, hne, hy⟩ := h
            obtain ⟨g, ⟨hg, hgp⟩, huniq⟩ := existsUnique_isGamma_inChamber (by
              intro v hv
              rw [← qProjCube_sgn_of_not_mem hv]
              simp_all : ∀ v, v ∉ p.1.spx → _)
            refine ⟨zNew ⟨g, hg⟩ y, ⟨⟨hgp, hne, hy⟩, rfl⟩, ?_⟩
            rintro (r' | ⟨v, y'⟩) ⟨hle, hproj⟩
            · exact absurd hproj (fun hcon => by cases hcon)
            · refine congrArg Sum.inr (Prod.ext (Subtype.ext ?_) (Sum.inr.inj hproj))
              exact huniq v.1 ⟨v.2, hle.1⟩
    | inr wx =>
        cases q with
        | inl cc => exact h.elim
        | inr y =>
            refine ⟨zNew wx.1 y, ⟨⟨rfl, h⟩, rfl⟩, ?_⟩
            rintro (r' | ⟨v, y'⟩) ⟨hle, hproj⟩
            · exact absurd hproj (fun hcon => by cases hcon)
            · exact congrArg Sum.inr (Prod.ext hle.1 (Sum.inr.inj hproj))

/-- **The projection induces a combinatorial covering of the order complexes.** -/
theorem isCovering_orderCxMap_zProj :
    Comb.IsCovering (orderCxMap (zProj (A := A) (X := X) (att := att)) zProj_monotone) :=
  Comb.isCovering_orderCxMap zProj_isPosetCover

/-! ### The copy of the base is injective in `π₁(Q)` -/

omit [Fintype V] in
theorem mapPath_zProj_zNew (w : {w : CayGroup A // IsGamma A w})
    (l : List ((orderCx X).E × Bool)) :
    Comb.mapPath (orderCxMap (zProj (A := A) (X := X) (att := att)) zProj_monotone)
        (Comb.mapPath (orderCxMap (zNew (A := A) (X := X) (M := IsGamma A) (att := att) w)
          (zNew_monotone w)) l)
      = Comb.mapPath (orderCxMap (qNew (A := A) (X := X) (att := att)) qNew_monotone) l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      simp  [Comb.mapPath] 
      aesop

/-- **The inclusion of the base poset in the quotient is injective on fundamental groups.**
The covering datum comes from the construction: `Z → Q` is the covering
`isCovering_orderCxMap_zProj`, and a copy of the base is injective in `π₁(Z)` by
`pi1Map_zNew_injective_uncond`. -/
theorem pi1Map_qNew_injective (x : X) :
    Function.Injective
      (Comb.pi1Map (orderCxMap (qNew (A := A) (X := X) (att := att)) qNew_monotone) x) := by
  rw [(by
    ext g
    induction g using Quotient.inductionOn with
    | h l =>
        refine Quotient.sound ?_
        show Comb.Htpy _ _
          _
          _
          _
        grind [mapPath_zProj_zNew, Htpy] : Comb.pi1Map (orderCxMap (qNew (A := A) (X := X) (att := att)) qNew_monotone) x
      = (Comb.pi1Map (orderCxMap (zProj (A := A) (X := X) (att := att)) zProj_monotone)
          (zNew (A := A) (X := X) (M := IsGamma A) (att := att) ⟨1, isGamma_one⟩ x)).comp
        (Comb.pi1Map (orderCxMap (zNew (A := A) (X := X) (M := IsGamma A) (att := att) ⟨1, isGamma_one⟩)
          (zNew_monotone ⟨1, isGamma_one⟩)) x))]
  exact pi1Map_zNew_covering_injective
    _
    isCovering_orderCxMap_zProj ⟨1, isGamma_one⟩ x

end FiniteChains.Davis
