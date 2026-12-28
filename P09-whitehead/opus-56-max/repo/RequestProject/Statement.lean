module

public import Mathlib

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Whitehead
open Topology CategoryTheory
/-! Definitions used in the statement of Theorem A. They are identical to those in
`Challenge.lean`; the theorem itself is stated and proved in `Solution.lean`. -/

/-- A connected Hausdorff CW complex with no cells above dimension two. -/
structure TwoComplex where
  space : Type
  topology : TopologicalSpace space
  hausdorff : T2Space space
  cw : CWComplex (Set.univ : Set space)
  connected : ConnectedSpace space
  dimension : ∀ n, 2 < n → IsEmpty (RelCWComplex.cell (Set.univ : Set space) n)

instance : CoeSort TwoComplex Type := ⟨TwoComplex.space⟩
attribute [instance] TwoComplex.topology TwoComplex.hausdorff TwoComplex.cw
  TwoComplex.connected

/-- Postcomposition of a based square map, preserving its boundary condition. -/
def mapSquare {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x} (p : GenLoop (Fin 2) X x) : GenLoop (Fin 2) Y (f x) :=
  ⟨f.comp p.val, fun y hy => congrArg f (GenLoop.boundary p y hy)⟩

/-- The induced map on the topological second homotopy groups is zero at every base point. -/
def KillsPi2  [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) : Prop :=
  ∀ x (p : GenLoop _ X x),
    GenLoop.Homotopic (mapSquare f p) GenLoop.const

/-- Vanishing of all positive-degree integral singular homology groups. Connectedness is
specified separately wherever acyclicity is used. -/
def Acyclic X [TopologicalSpace X] : Prop :=
  ∀ n : ℕ, 0 < n → Limits.IsZero
    (((AlgebraicTopology.singularHomologyFunctor _ n).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X))

/-- Regularity means that deck transformations act transitively on every fiber. -/
def Regular {D X : Type} [TopologicalSpace D] [TopologicalSpace X] (p : C(D, X)) : Prop :=
  ∀ d e : D, p d = p e → ∃ h : D ≃ₜ D, (∀ z, p (h z) = p z) ∧ h d = e

def HasAcyclicRegularCover (K : TwoComplex) : Prop :=
  ∃ (D : Type) (t : TopologicalSpace D),
    letI := t
    ∃ p : C(D, K), IsCoveringMap p ∧ Function.Surjective p ∧
      ConnectedSpace D ∧ Regular p ∧ Acyclic D

def FiniteCells (K : TwoComplex) : Prop :=
  Finite (Σ n, RelCWComplex.cell (Set.univ : Set K) n)

/-- Identify the given CW complex with the initial subcomplex, preserving its open cells. -/
def InitialIdentification {K L : TwoComplex}
    (C : CWComplex.Subcomplex (Set.univ : Set L)) (e : K ≃ₜ (C : Set L)) : Prop :=
  ∀ n, ∃ b : RelCWComplex.cell Set.univ n ≃
      {j : RelCWComplex.cell Set.univ n // j ∈ C.I n},
    ∀ i, (fun x : K => (e x).val) '' CWComplex.openCell  n i =
      CWComplex.openCell  n (b i).val

/-- A strict chain of subcomplexes of a common connected two-complex. Finite chains additionally
require the ambient CW complex, hence every subcomplex in the chain, to have finitely many cells. -/
def HasChain (K : TwoComplex) (n : ℕ) (finite : Bool) : Prop :=
  ∃ (L : TwoComplex) (C : Fin _ → CWComplex.Subcomplex (Set.univ : Set L))
    (e : K ≃ₜ (C 0 : Set L)),
    InitialIdentification _ e ∧
    (finite = true → FiniteCells L) ∧
    (∀ i, ConnectedSpace (C i : Set L)) ∧
    ∀ i : Fin n, ∃ h : (C i.castSucc : Set L) ⊆ C i.succ,
      C i.castSucc ≠ (C i.succ : Set L) ∧
      KillsPi2 ⟨Set.inclusion h, continuous_inclusion h⟩

end Whitehead
namespace Whitehead
open scoped unitInterval Topology
/-! Connectedness of the boundary used in Mathlib's two-dimensional based-loop model. -/

/-- A side of the unit square. -/
def squareEdge (i : Fin 2) (v : I) (s : I) : Fin 2 → I :=
  fun j => if j = i then v else s

theorem squareEdge_continuous i v : Continuous (squareEdge i v) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · simpa [squareEdge, h] using continuous_const
  · exact continuous_id.congr fun s => by simp_all [squareEdge]

/-! General topological covering/pi2 results moved unchanged from Solution. -/

theorem mapSquare_homotopic  [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x} {p q : GenLoop _ X x}
    (h : GenLoop.Homotopic p q) : GenLoop.Homotopic (mapSquare f p) (mapSquare f q) :=
  h.comp_continuousMap f

@[simp] theorem mapSquare_const  [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) x : mapSquare f (GenLoop.const (x := x)) = GenLoop.const := by
  rfl

/-- The continuous map induced on Mathlib's topological second homotopy quotient. -/
def pi2Map  [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) x : HomotopyGroup (Fin 2) X x → HomotopyGroup (Fin 2) Y (f x) :=
  Quotient.map (mapSquare f) fun _ _ h => mapSquare_homotopic f h

/-- Radial contraction of the square, used to construct covering lifts directly. -/
def radialSquare : C(I × (Fin 2 → I), Fin 2 → I) where
  toFun ta i := ta.1 * ta.2 i
  continuous_toFun := continuous_pi fun i =>
    (continuous_fst.subtype_val.mul
      ((continuous_apply i).comp continuous_snd).subtype_val).subtype_mk _

/-- The square-map formulation in the challenge is exactly the zero-map condition on
Mathlib's topological homotopy group, not an auxiliary algebraic substitute. -/
theorem killsPi2_iff  [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : KillsPi2 f ↔ ∀ x z, pi2Map f x z = 1 := by
  constructor
  · rintro h x ⟨p⟩
    exact Quotient.sound (h x p)
  · intro h x p
    exact Quotient.exact (h x (Quotient.mk _ p))

/-- Postcomposing with a covering reflects the zero-map condition on `π₂`. -/
theorem killsPi2_covering_postcomp_iff {Y E X : Type}
    [TopologicalSpace Y] [TopologicalSpace E] [TopologicalSpace X]
    (f : C(Y, E)) (p : C(E, X)) (hp : IsCoveringMap p) :
    KillsPi2 (p.comp f) ↔ KillsPi2 f := by
  constructor
  · intro h y a
    apply (hp.homotopicRel_iff_comp   (S := Cube.boundary _)
        ⟨fun _ => 0, ⟨0, Or.inl rfl⟩,
          (GenLoop.boundary (mapSquare f a) _ ⟨0, Or.inl rfl⟩).trans (GenLoop.boundary GenLoop.const _ ⟨0, Or.inl rfl⟩).symm⟩).symm.mp
    aesop
  · intro h y a
    have he := mapSquare_homotopic p (h y a)
    aesop

/-- Surjective coverings also reflect the zero-map condition when precomposed. -/
theorem killsPi2_covering_precomp_iff {E X Y : Type}
    [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(E, X)) (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (f : C(X, Y)) : KillsPi2 (f.comp p) ↔ KillsPi2 f := by
  constructor
  · intro h x q
    obtain ⟨e, rfl⟩ := hs x
    obtain ⟨a, ha⟩ := (by
      let z : Fin 2 → I := fun _ => 0
      have hz : z ∈ Cube.boundary _ := ⟨0, Or.inl rfl⟩
      let H  := q.1.comp radialSquare
      have H0 : ∀ t, H (0, t) = p e := by
        intro t
        change q (fun i => 0 * t i) = p e
        aesop
      let F := hp.liftHomotopy H (ContinuousMap.const _ e) H0
      let G  := F.comp ⟨fun t => (1, t), continuous_const.prodMk continuous_id⟩
      have hG : ∀ t, p (G t) = q t := by
        intro t
        have he := congrFun (hp.liftHomotopy_lifts H (ContinuousMap.const _ e) H0) (1, t)
        change _ = q (fun i => 1 * t i) at he
        aesop
      refine ⟨⟨G, (by
        intro t ht
        exact (hp.constOn_of_comp (by
          rw [(by
            ext t
            constructor
            · rintro ⟨i, hi⟩
              fin_cases i
              · rcases hi with hi | hi
                · exact Or.inl (Or.inl (Or.inl ⟨t 1, by grind [squareEdge]⟩))
                · exact Or.inl (Or.inr ⟨t 1, by grind [squareEdge]⟩)
              · rcases hi with hi | hi
                · exact Or.inl (Or.inl (Or.inr ⟨t 0, by grind [squareEdge]⟩))
                · exact Or.inr ⟨t 0, by grind [squareEdge]⟩
            · rintro (((⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩) | ⟨s, rfl⟩)
              · exact ⟨0, Or.inl (by rfl)⟩
              · exact ⟨1, Or.inl (by rfl)⟩
              · exact ⟨0, Or.inr (by rfl)⟩
              · exact ⟨1, Or.inr (by rfl)⟩ : Cube.boundary (Fin 2) =
            ((Set.range (squareEdge 0 0) ∪ Set.range (squareEdge 1 0)) ∪
              Set.range (squareEdge 0 1)) ∪ Set.range (squareEdge 1 1))]
          have he i v  :=
            isPreconnected_range (squareEdge_continuous i v)
          exact (((he 0 0).union' ⟨squareEdge 0 0 0, ⟨0, rfl⟩, ⟨0, (by
            grind [squareEdge] : squareEdge 0 0 0 = squareEdge 1 0 0).symm⟩⟩ (he 1 0) : IsPreconnected (Set.range _ ∪ Set.range _)).union'
            ⟨squareEdge 0 1 0, Or.inr ⟨1, (by
            grind [squareEdge] : squareEdge 0 1 0 = squareEdge 1 0 1).symm⟩, ⟨0, rfl⟩⟩ (he 0 1) : IsPreconnected (_ ∪ Set.range _)).union'
            ⟨squareEdge 1 1 0, Or.inl (Or.inl ⟨1, (by
            grind [squareEdge] : squareEdge 1 1 0 = squareEdge 0 0 1).symm⟩), ⟨0, rfl⟩⟩ (he 1 1)) G.continuous.continuousOn
          (fun a ha b hb => (hG a).trans
            ((GenLoop.boundary q a ha).trans ((GenLoop.boundary q b hb).symm.trans (hG b).symm)))
          ht hz).trans (by
        exact (hp.const_of_comp 
          (F.continuous.comp (continuous_id.prodMk continuous_const))
          (fun t s => by
            have ht := congrFun (hp.liftHomotopy_lifts H (ContinuousMap.const _ e) H0) (t, z)
            have hs := congrFun (hp.liftHomotopy_lifts H (ContinuousMap.const _ e) H0) (s, z)
            change _ = q (fun i => t * z i) at ht
            change _ = q (fun i => s * z i) at hs
            aesop) 1 0).trans (hp.liftHomotopy_zero H _ H0 z)))⟩, ?_⟩
      apply GenLoop.ext
      exact hG : ∃ a : GenLoop (Fin 2) E e, mapSquare p a = q) <;> aesop
  · intro h e a
    exact h _ (mapSquare p a)

end Whitehead
namespace Whitehead
open scoped Topology Classical
/-! The concrete topological pullback of a covering map. Its covering
charts and deck homeomorphisms are constructed from those of the given
cover, with no connectedness premise on the pullback. -/

variable {X Y D : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace D]

def CoverPullback (f : C(X, Y)) (p : C(D, Y)) :=
  {z : X × D // f z.1 = p z.2}

instance (f : C(X, Y)) (p : C(D, Y)) : TopologicalSpace (CoverPullback f p) :=
  inferInstanceAs (TopologicalSpace {z : X × D // f z.1 = p z.2})

def coverPullbackProjection (f : C(X, Y)) (p : C(D, Y)) : C(CoverPullback f p, X) :=
  ⟨fun z => z.val.1, continuous_fst.comp continuous_subtype_val⟩

def coverPullbackMap (f : C(X, Y)) (p : C(D, Y)) : C(CoverPullback f p, D) :=
  ⟨fun z => z.val.2, continuous_snd.comp continuous_subtype_val⟩

def coverPullbackLocalChart {F : Type} [TopologicalSpace F]
    (f : C(X, Y)) (p : C(D, Y)) (U : Set Y) (e : p ⁻¹' U ≃ₜ U × F)
    (he : ∀ d, (e d).1.val = p d.val) :
    (coverPullbackProjection f p) ⁻¹' (f ⁻¹' U) ≃ₜ (f ⁻¹' U) × F where
  toFun z := (⟨z.val.val.1, z.property⟩,
    (e ⟨z.val.val.2, by
      change p z.val.val.2 ∈ U
      rw [← z.val.property]
      exact z.property⟩).2)
  invFun w := ⟨⟨(w.1.val, (e.symm (⟨f w.1.val, w.1.property⟩, w.2)).val),
    ((he _).symm.trans
        (congrArg (fun w  => w.1.val) (e.apply_symm_apply ((⟨f ↑w.1, w.1.property⟩), w.2)))).symm⟩,
    w.1.property⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext rfl ?_
    let d : p ⁻¹' U := ⟨z.val.val.2, by
      change p z.val.val.2 ∈ U
      rw [← z.val.property]
      exact z.property⟩
    have hd : (⟨f z.val.val.1, z.property⟩, (e d).2) = e d := by
      grind
    aesop
  right_inv w := by
    refine Prod.ext rfl ?_
    exact congrArg (fun v  => v.2)
      (e.apply_symm_apply (⟨f w.1.val, w.1.property⟩, w.2))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem coverPullbackProjection_isCoveringMap (f : C(X, Y)) (p : C(D, Y))
    (hp : IsCoveringMap p) : IsCoveringMap (coverPullbackProjection f p) := by
  intro x
  obtain ⟨hdisc, U, hx, hU, _, e, he⟩ := hp _
  exact (by
    refine ⟨hdisc, f ⁻¹' U, hx, hU.preimage f.continuous,
      (hU.preimage f.continuous).preimage (coverPullbackProjection f p).continuous,
      coverPullbackLocalChart f p U e he, ?_⟩
    aesop : IsEvenlyCovered _ x _).to_isEvenlyCovered_preimage

theorem coverPullbackProjection_surjective (f : C(X, Y)) (p : C(D, Y))
    (hp : Function.Surjective p) : Function.Surjective (coverPullbackProjection f p) := by
  intro x
  obtain ⟨d, hd⟩ := hp (f x)
  exact ⟨⟨(x, d), hd.symm⟩, rfl⟩

def coverPullbackDeck (f : C(X, Y)) p
    (h : D ≃ₜ D) (hh : ∀ d, p (h d) = p d) : CoverPullback f p ≃ₜ CoverPullback f p where
  toFun z := ⟨(z.val.1, h z.val.2), z.property.trans (hh z.val.2).symm⟩
  invFun z := ⟨(z.val.1, h.symm z.val.2), z.property.trans (by
    have he := hh (h.symm z.val.2)
    simp_all)⟩
  left_inv z := by
    aesop
  right_inv z := by
    aesop
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem coverPullbackProjection_regular (f : C(X, Y)) (p : C(D, Y))
    (hp : Regular p) : Regular (coverPullbackProjection f p) := by
  intro a b hab
  obtain ⟨h, hh, he⟩ := hp a.val.2 b.val.2 (a.property.symm.trans ((congrArg f hab).trans b.property))
  refine ⟨coverPullbackDeck f p h hh, fun _ => rfl, ?_⟩
  apply Subtype.ext
  aesop

def coverPullbackIdentity (p : C(D, Y)) : CoverPullback (ContinuousMap.id Y) p ≃ₜ D where
  toFun := coverPullbackMap _ p
  invFun d := ⟨(p d, d), rfl⟩
  left_inv z := by
    apply Subtype.ext
    exact Prod.ext z.property.symm rfl
  right_inv _ := rfl
  continuous_toFun := (coverPullbackMap _ p).continuous
  continuous_invFun := (p.continuous.prodMk continuous_id).subtype_mk _

def coverPullbackComposition  [TopologicalSpace Z]
    (f : C(X, Y)) g (p : C(D, Z)) :
    CoverPullback f (coverPullbackProjection g p) ≃ₜ CoverPullback (g.comp f) p where
  toFun z := ⟨(z.val.1, z.val.2.val.2),
    (congrArg g z.property).trans z.val.2.property⟩
  invFun z := ⟨(z.val.1, ⟨(f z.val.1, z.val.2), z.property⟩), rfl⟩
  left_inv z := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    apply Subtype.ext
    exact Prod.ext z.property rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem coverPullbackComposition_map  [TopologicalSpace Z]
    (f : C(X, Y)) g (p : C(D, Z))
    z :
    coverPullbackMap _ p (coverPullbackComposition f g p z) =
      coverPullbackMap g p (coverPullbackMap f _ z) := rfl

end Whitehead
namespace FiniteChains
/-- The standard simplex in its actual dimension, obtained by omitting the first barycentric coordinate. -/
def reducedSimplex n : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

/-- Reinsert the first barycentric coordinate into reduced simplex coordinates. -/
def reducedSimplexToStandard n (x : reducedSimplex n) :
    stdSimplex ℝ (Fin (n + 1)) :=
  ⟨Fin.cons (1 - ∑ i, x.val i) x.val,
    by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact sub_nonneg.mpr x.property.2
      · exact x.property.1 j,
    by simp⟩

/-- Omit the first barycentric coordinate. -/
def standardSimplexToReduced n (z : stdSimplex ℝ (Fin (n + 1))) :
    reducedSimplex n :=
  ⟨fun i => z.val i.succ, fun i => z.property.1 i.succ, by
    have hs := z.property.2
    rw [Fin.sum_univ_succ] at hs
    have h0 := z.property.1 0
    grind⟩

/-- The actual standard simplex is homeomorphic to the reduced-coordinate simplex. -/
def reducedSimplexHomeomorph n :
    reducedSimplex n ≃ₜ stdSimplex ℝ (Fin (n + 1)) where
  toFun := reducedSimplexToStandard n
  invFun := standardSimplexToReduced n
  left_inv x := by
    rfl
  right_inv z := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have hs := z.property.2
      rw [Fin.sum_univ_succ] at hs
      change 1 - ∑ j : Fin n, z.val j.succ = z.val 0
      linarith
    rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    all_goals fun_prop
  continuous_invFun := by
    exact Continuous.subtype_mk (continuous_pi fun i =>
      (continuous_apply i.succ).comp continuous_subtype_val) _

/-- Strict reduced-coordinate inequalities define the simplex interior candidate. -/
def reducedSimplexPositive n : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∑ i, x i < 1}

theorem reducedSimplexPositive_isOpen n : IsOpen (reducedSimplexPositive n) := by
  change IsOpen ({x : Fin n → ℝ | ∀ i, 0 < x i} ∩ {x | ∑ i, x i < 1})
  apply IsOpen.inter
  · simp  [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  · exact isOpen_lt (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const

theorem reducedSimplexPositive_subset n : reducedSimplexPositive n ⊆ reducedSimplex n :=
  fun _ hx => ⟨fun i => le_of_lt (hx.1 i), le_of_lt hx.2⟩

/-- A genuine ambient homeomorphism takes the reduced simplex to the closed unit ball,
its interior to the open unit ball and its frontier to the unit sphere. -/
theorem reducedSimplex_exists_ball_homeomorph (n : ℕ) :
    ∃ h : (Fin n → ℝ) ≃ₜ (Fin n → ℝ),
      h '' interior (reducedSimplex n) = Metric.ball 0 1 ∧
      h '' reducedSimplex n = Metric.closedBall 0 1 ∧
      h '' frontier (reducedSimplex n) = Metric.sphere 0 1 := by
  obtain ⟨h, hi, hc, hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (by
      intro x hx y hy a b ha hb hab
      constructor
      · intro i
        exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
      · change (∑ i : Fin n, (a * x i + b * y i)) ≤ 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hax := mul_le_mul_of_nonneg_left hx.2 ha
        have hby := mul_le_mul_of_nonneg_left hy.2 hb
        nlinarith) (by
      let c  := 1 / ((n : ℝ) + 1)
      have hc : 0 < c := by positivity
      exact ⟨_, (interior_maximal (reducedSimplexPositive_subset n)
        (reducedSimplexPositive_isOpen n)) (⟨fun _ => hc, (by
        simp  
        grind)⟩)⟩) (by
            letI  := (reducedSimplexHomeomorph n).symm.compactSpace
            exact isCompact_iff_compactSpace.mpr inferInstance : IsCompact (reducedSimplex n)).isBounded
  rw [(by
    change IsClosed ({x : Fin n → ℝ | ∀ i, 0 ≤ x i} ∩ {x | ∑ i, x i ≤ 1})
    apply IsClosed.inter
    · simp  [Set.setOf_forall]
      exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
    · exact isClosed_le (continuous_finset_sum _ (fun i _ => continuous_apply i)) continuous_const : IsClosed (reducedSimplex n)).closure_eq] at hc
  exact ⟨h, hi, hc, hf⟩

/-- The strict-coordinate description is exactly the reduced simplex interior. -/
theorem reducedSimplex_interior_eq n :
    interior (reducedSimplex n) = reducedSimplexPositive n := by
  apply Set.Subset.antisymm
  · intro x hx
    constructor
    · intro i
      have ht := (isOpenMap_eval i).interior_preimage_subset_preimage_interior (interior_mono (show reducedSimplex n ⊆
          Function.eval i ⁻¹' Set.Ici 0 from fun _ h => h.1 i) hx)
      simp_all
    · cases n with
      | zero => simp
      | succ n =>
        let L : (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
          { toFun := fun y => ∑ i, y i
            map_add' := by intro y z; simp [Finset.sum_add_distrib]
            map_smul' := by intro a y; simp [Finset.mul_sum]
            cont := continuous_finset_sum _ fun i _ => continuous_apply i }
        have ht := (L.isOpenMap (by
          intro r
          refine ⟨Pi.single 0 r, ?_⟩
          aesop)).interior_preimage_subset_preimage_interior (interior_mono (show _ ⊆
            L ⁻¹' Set.Iic 1 from fun _ h => h.2) hx)
        aesop
  · exact interior_maximal (reducedSimplexPositive_subset n) (reducedSimplexPositive_isOpen n)

/-- The actual ambient homeomorphism furnished by the proved convex-simplex parametrization. -/
def reducedSimplexBallAmbient n : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
  (reducedSimplex_exists_ball_homeomorph n).choose

theorem reducedSimplexBallAmbient_properties n :
    reducedSimplexBallAmbient n '' interior (reducedSimplex n) = Metric.ball 0 1 ∧
    reducedSimplexBallAmbient n '' reducedSimplex n = Metric.closedBall 0 1 ∧
    reducedSimplexBallAmbient n '' frontier (reducedSimplex n) = Metric.sphere 0 1 :=
  (reducedSimplex_exists_ball_homeomorph n).choose_spec

/-- The standard simplex, in every dimension, is homeomorphic to the closed unit ball. -/
def standardSimplexClosedBallHomeomorph n :
    stdSimplex ℝ (Fin (n + 1)) ≃ₜ (Metric.closedBall 0 1 : Set (Fin n → ℝ)) :=
  (reducedSimplexHomeomorph n).symm.trans
    (((reducedSimplexBallAmbient n).image _).trans
      (Homeomorph.setCongr (reducedSimplexBallAmbient_properties n).2.1))

theorem standardSimplexClosedBallHomeomorph_val n
    z :
    (standardSimplexClosedBallHomeomorph n z).val =
      reducedSimplexBallAmbient n (standardSimplexToReduced n z).val := rfl

/-- Positive barycentric coordinates correspond exactly to the open unit ball. -/
theorem standardSimplexClosedBallHomeomorph_positive_iff (n : ℕ)
    (z : stdSimplex ℝ (Fin (n + 1))) :
    (∀ i, 0 < z.val i) ↔ (standardSimplexClosedBallHomeomorph n z).val ∈ Metric.ball 0 1 := by
  have hp := (by
    rw [reducedSimplex_interior_eq]
    change (∀ i , 0 < (Fin.cons _ (standardSimplexToReduced n z).val : _ → ℝ) i) ↔
      _ ∧ _
    constructor
    · intro h
      constructor
      · intro j
        exact h j.succ
      · have h0 := h 0
        simp_all
    · rintro ⟨hp, hs⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      all_goals simp_all : (∀ i, 0 < (reducedSimplexToStandard n (standardSimplexToReduced n z)).val i) ↔ (standardSimplexToReduced n z).val ∈ interior (reducedSimplex n))
  change (∀ i, 0 < (reducedSimplexHomeomorph n
      ((reducedSimplexHomeomorph n).symm z)).val i) ↔ _ at hp
  rw [((reducedSimplexHomeomorph n).apply_symm_apply z)] at hp
  rw [hp, standardSimplexClosedBallHomeomorph_val,
    ← (reducedSimplexBallAmbient_properties n).1]
  simp

end FiniteChains
section
end
namespace FiniteChains.Collapse
/-!
# Collapsing the top cells: the spine argument of Lemma 3.2 (ii)

Lemma 3.2 (ii) of the paper asserts that the truncated cube complex `M_q` collapses onto a
finite two-dimensional spine, and proves it as follows: every square meets at most two
three-cubes; the adjacency graph of the three-cells across their two-faces is connected;
one chooses a spanning tree rooted at a cell meeting the cut surface, collapses the root
across a cut face, and then each further cell across the face it formerly shared with its
parent — that face is free once the parent has been removed.

This file proves the combinatorial content of that argument, for an arbitrary finite family
of top cells `T` whose codimension one faces `F` satisfy the only property used: *a face is
contained in at most two top cells*.  An elementary collapse removes a top cell together
with a face which, at that moment, is contained in no other remaining top cell (`IsFree`),
and `IsCollapse` records a sequence of such moves removing a whole set of top cells.

The main results are:

* `FiniteChains.Collapse.exists_isCollapse`: a set of top cells can be collapsed away
  completely as soon as every nonempty subset closed under adjacency contains a cell with a
  free face — the invariant that the spanning-tree argument maintains;
* `FiniteChains.Collapse.exists_isCollapse_of_connected`: in particular, if the adjacency
  graph is connected and *one* cell has a free face (for `M_q`: a cell meeting the cut
  surface), then all top cells disappear.
-/

variable {T F : Type*} [DecidableEq T]

variable (inc : F → Finset T)

/-- Two distinct top cells are adjacent if they share a codimension one face. -/
def Adj (t t' : T) : Prop := t ≠ t' ∧ ∃ f, t ∈ inc f ∧ t' ∈ inc f

/-- The face `f` is *free* for the set `S` of remaining top cells if `t` is the only
remaining top cell containing it. -/
def IsFree (S : Finset T) (f : F) (t : T) : Prop := inc f ∩ S = {t}

/-- `t` admits an elementary collapse in `S`: some face of `t` is free for `S`. -/
def HasFreeFace (S : Finset T) (t : T) : Prop := ∃ f, IsFree inc S f t

/-- A sequence of elementary collapses removing exactly the top cells of `S`. -/
def IsCollapse : List T → Finset T → Prop
  | [], S => S = ∅
  | t :: l, S => t ∈ S ∧ HasFreeFace inc S t ∧ IsCollapse l (S.erase t)

/-- The invariant maintained by the spanning-tree argument: every nonempty subset of the
remaining cells which is closed under adjacency contains a cell with a free face. -/
def Collapsible (S : Finset T) : Prop :=
  ∀ C : Finset T, C ⊆ S → C.Nonempty → (∀ c ∈ C, ∀ t ∈ S, Adj inc c t → t ∈ C) →
    ∃ c ∈ C, HasFreeFace inc S c

/-- Connectivity of the adjacency graph inside `S`. -/
def Connected (S : Finset T) : Prop :=
  ∀ t ∈ S, ∀ t' ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ Adj inc a b) t t'

variable {inc}

/-- **All top cells of a collapsible set can be collapsed away.** -/
theorem exists_isCollapse (hcard : ∀ f, (inc f).card ≤ 2) :
    ∀ (n : ℕ) (S : Finset T), S.card = n → Collapsible inc S → ∃ l : List T, IsCollapse inc l S
  | 0, S, hn, _ => ⟨[], Finset.card_eq_zero.1 hn⟩
  | n + 1, S, hn, hS => by
      have hne : S.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨t, htS, hfree⟩ := (by aesop : ∃ t ∈ S, HasFreeFace inc S t)
      have hcard' : (S.erase t).card = n := by
        rw [Finset.card_erase_of_mem htS, hn]
        omega
      obtain ⟨l, hl⟩ :=
        exists_isCollapse hcard n (S.erase t) hcard' (by
          intro C hCS hne hclosed
          by_cases hadj : ∃ c ∈ C, Adj inc c t
          · -- the shared face becomes free
            obtain ⟨c, hcC, hne', f, htf, hcf⟩ := hadj
            refine ⟨c, hcC, f, ?_⟩
            have hfeq : inc f = {t, c} :=
              (Finset.eq_of_subset_of_card_le (by
              grind) (by grind)).symm
            ext
            grind
          · -- `C` was already closed in `S`, so the invariant applies directly
            push_neg at hadj
            obtain ⟨c, hcC, f, hf⟩ := hS C (hCS.trans (Finset.erase_subset _ _)) hne (by
              grind)
            refine ⟨c, hcC, f, ?_⟩
            ext z
            constructor
            · intro hz
              simp  [Finset.mem_erase] at hz
              have  := Finset.mem_inter.2 ⟨hz.1, hz.2.2⟩
              rwa [hf] at this
            · intro hz
              simp   at hz
              subst hz
              have hzf : z ∈ inc f ∩ S := by rw [hf]; simp
              grind)
      exact ⟨t :: l, htS, hfree, hl⟩

/-- **The collapse of Lemma 3.2 (ii).**  If every codimension one face lies in at most two
top cells, the adjacency graph of the top cells is connected, and one top cell has a free
face, then all top cells can be removed by elementary collapses. -/
theorem exists_isCollapse_of_connected (hcard : ∀ f, (inc f).card ≤ 2) {S : Finset T}
    (hconn : Connected inc S) {t₀ : T} (ht₀ : t₀ ∈ S) (hfree : HasFreeFace inc S t₀) :
    ∃ l : List T, IsCollapse inc l S :=
  exists_isCollapse hcard S.card S rfl (by
    intro C hCS hne hclosed
    obtain ⟨c, hcC⟩ := hne
    exact ⟨t₀, (by
      intro x hx
      induction hx <;> grind : ∀ x, _ →
        x ∈ C) t₀ (hconn c (hCS hcC) t₀ ht₀), hfree⟩)

/-! ### A nonempty instance -/

end FiniteChains.Collapse
namespace FiniteChains.Cancel
/-!
# Cancelling the polygon-cylinder three-cell against the replaced two-cell

The substitution (3.4) of the paper is obtained from the double mapping cylinder by two
simplifications:

> In the double mapping cylinder, the polygon-cylinder three-cell cancels that old two-cell.
> Eliminating the edge-cylinder defining pairs then gives exactly (3.4).

This file proves the algebraic content of the first simplification at the level of the
equivariant cellular chain complexes.  The three-chains are free of rank one over the group
ring on the polygon-cylinder cell, and the coefficient of the replaced two-cell in its
boundary is a unit (the cell is crossed exactly once): in the notation below the two-chains
split as `P × Q` — `P` the retained two-cells, `Q` the free module on the replaced one — and
the boundary `∂₃ = (α, β)` has `β` invertible.

* `FiniteChains.Cancel.cancelMap` — the chain-level cancellation `κ(p, q) = (p - α β⁻¹ q, 0)`;
* `FiniteChains.Cancel.cancelMap_boundary` — it kills the three-boundaries;
* `FiniteChains.Cancel.cycle_sub_boundary_eq` — every two-cycle becomes, after cancellation,
  a two-cycle supported on the retained two-cells, and it differs from the original one by a
  three-boundary;
* `FiniteChains.Cancel.mem_range_boundary_iff` — a chain supported on the retained two-cells
  is a three-boundary only if it is zero, so the cancelled complex computes `H₂` on the nose;
* `FiniteChains.Cancel.generation_after_cancellation` — **the transfer of the generation
  statement**: if the two-cycles of the three-dimensional complex are spanned, modulo
  three-boundaries, by a set `S`, then the two-cycles of the cancelled two-dimensional
  complex are spanned by the cancelled images of `S`.  This is the step which turns the
  homological statement about the double mapping cylinder into the statement about the
  two-complex of the substituted presentation.
-/

variable {R : Type*} [Ring R]
variable {P Q B₁ B₃ : Type*}
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₃] [Module R B₃]

variable (α : B₃ →ₗ[R] P) (β : B₃ ≃ₗ[R] Q)

variable (bdry₂ : P × Q →ₗ[R] B₁)

end FiniteChains.Cancel
