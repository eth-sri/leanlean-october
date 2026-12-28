module

public import RequestProject.OrderUniversalDeck
public import RequestProject.ChamberZConnected
public import RequestProject.OrderThreeNormalization

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
namespace FiniteChains.Comb
open CategoryTheory
open scoped Classical
/-- At a simplex point with positive barycentric coordinates, a vertex indicator
has positive value precisely on the vertices of that simplex. -/
theorem orderNerveAffineSimplex_indicator_pos_iff {P : Type} [PartialOrder P]
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n))
    (z : SimplexCategory.toTop.obj n) (hz : ∀ i, 0 < z.down.weights i) (p : P) :
    0 < orderNerveAffineSimplex (fun q => if q = p then 1 else 0) s z ↔
      p ∈ Set.range s.obj := by
  classical
  constructor
  · intro h
    by_contra hp
    simp_all [orderNerveAffineSimplex]
  · rintro ⟨i, rfl⟩
    change 0 < ∑ j, z.down.weights j * _
    have hsum := Finset.single_le_sum
      (f := fun j => z.down.weights j * (if s.obj j = s.obj i then 1 else 0))
      (fun j _ => mul_nonneg (le_of_lt (hz j)) (by split_ifs <;> norm_num))
      (Finset.mem_univ i)
    grind

/-- Two actual simplex interiors meeting in the realization have the same vertex set. -/
theorem orderNerveRealizationSimplex_interior_range_eq {P : Type} [PartialOrder P]
    {n m : SimplexCategory} (s : (nerve P).obj (Opposite.op n))
    (t : (nerve P).obj (Opposite.op m))
    (z : SimplexCategory.toTop.obj n) (w : SimplexCategory.toTop.obj m)
    (hz : ∀ i, 0 < z.down.weights i) (hw : ∀ i, 0 < w.down.weights i)
    (h : orderNerveRealizationSimplex P s z = orderNerveRealizationSimplex P t w) :
    Set.range s.obj = Set.range t.obj := by
  ext p
  let v : P → ℝ := fun q => if q = p then 1 else 0
  have hc := congrArg (fun k => k z) (orderNerveAffineRealization_simplex v s)
  have hd := congrArg (fun k => k w) (orderNerveAffineRealization_simplex v t)
  change orderNerveAffineRealization v (orderNerveRealizationSimplex P s z) =
    orderNerveAffineSimplex v s z at hc
  change orderNerveAffineRealization v (orderNerveRealizationSimplex P t w) =
    orderNerveAffineSimplex v t w at hd
  grind [orderNerveAffineSimplex_indicator_pos_iff]

/-- Nondegenerate simplices in the same dimension with meeting interiors are equal. -/
theorem orderNerveRealization_nonDegenerate_interior_eq {P : Type} [PartialOrder P]
    {n : ℕ} (s t : (nerve P).nonDegenerate n)
    (z w : SimplexCategory.toTop.obj (SimplexCategory.mk n))
    (hz : ∀ i, 0 < z.down.weights i) (hw : ∀ i, 0 < w.down.weights i)
    (h : orderNerveRealizationSimplex P s.val z = orderNerveRealizationSimplex P t.val w) :
    s = t := by
  have he := (((PartialOrder.mem_nerve_nonDegenerate_iff_strictMono s.val).mp s.property).range_inj ((PartialOrder.mem_nerve_nonDegenerate_iff_strictMono t.val).mp t.property)).mp (orderNerveRealizationSimplex_interior_range_eq s.val t.val z w hz hw h)
  ext
  grind

/-- Nondegenerate simplex interiors in different dimensions cannot meet. -/
theorem orderNerveRealization_nonDegenerate_interior_dimension_eq {P : Type}
    [PartialOrder P] {n m : ℕ} (s : (nerve P).nonDegenerate n)
    (t : (nerve P).nonDegenerate m)
    (z : SimplexCategory.toTop.obj (SimplexCategory.mk n))
    (w : SimplexCategory.toTop.obj (SimplexCategory.mk m))
    (hz : ∀ i, 0 < z.down.weights i) (hw : ∀ i, 0 < w.down.weights i)
    (h : orderNerveRealizationSimplex P s.val z = orderNerveRealizationSimplex P t.val w) :
    n = m := by
  have hc := Nat.card_congr ((Equiv.ofInjective s.val.obj ((PartialOrder.mem_nerve_nonDegenerate_iff_injective s.val).mp s.property)).trans
    ((Set.equivOfEq (orderNerveRealizationSimplex_interior_range_eq s.val t.val z w hz hw h)).trans (Equiv.ofInjective t.val.obj ((PartialOrder.mem_nerve_nonDegenerate_iff_injective t.val).mp t.property)).symm))
  simp_all

open Simplicial
/-- Nondegenerate simplices alone cover the actual geometric realization. -/
theorem orderNerveRealization_nonDegenerate_jointly_surjective (P : Type) [PartialOrder P]
    (x : orderNerveRealization P) :
    ∃ (n : ℕ) (s : (nerve P).nonDegenerate n)
      (z : SimplexCategory.toTop.obj ⦋n⦌), orderNerveRealizationSimplex P s.val z = x := by
  obtain ⟨n, s, z, hz⟩ := orderNerveRealizationSimplex_jointly_surjective P x
  induction n using SimplexCategory.rec with | _ n =>
    obtain ⟨m, a, _, t, ht⟩ := (nerve P).exists_nonDegenerate s
    refine ⟨m, t, SimplexCategory.toTop.map a z, ?_⟩
    have h := congrArg (fun k => k z) (orderNerveRealizationSimplex_operator P a t.val)
    aesop

/-- A standard-simplex point with a zero coordinate comes from the corresponding face. -/
theorem topologicalSimplex_zero_coordinate_face {n : ℕ}
    (z : SimplexCategory.toTop.obj ⦋n + 1⦌) (i : Fin (n + 2))
    (hi : z.down.weights i = 0) :
    ∃ w : SimplexCategory.toTop.obj ⦋n⦌, SimplexCategory.toTop.map (SimplexCategory.δ i) w = z := by
  let zold := TopologicalSingular.simplexCoordinates (n + 1) z.down
  have hiold : zold.val i = 0 := hi
  let w : stdSimplex ℝ _ :=
    ⟨fun j => _, fun j => zold.property.1 _, by
      have hs := zold.property.2
      rw [Fin.sum_univ_succAbove _ i,
        hiold, zero_add] at hs
      exact hs⟩
  refine ⟨ULift.up ((TopologicalSingular.simplexCoordinates n).symm w), ?_⟩
  apply ULift.ext
  apply (TopologicalSingular.simplexCoordinates (n + 1)).injective
  change TopologicalSingular.simplexCoordinates _
    (Convexity.StdSimplex.map i.succAbove ((TopologicalSingular.simplexCoordinates n).symm w)) = zold
  rw [TopologicalSingular.simplexCoordinates_map, Homeomorph.apply_symm_apply]
  apply Subtype.ext
  funext k
  change (FunOnFinite.linearMap ℝ ℝ i.succAbove w.val) k = zold.val k
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases hk : k = i
  · simp_all
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    simp [w, Finset.sum_filter]

/-- Every point on a nondegenerate simplex belongs to the interior of a
nondegenerate face of no larger dimension. -/
theorem orderNerveRealizationSimplex_interior_representative (P : Type) [PartialOrder P]
    (n : ℕ) (s : (nerve P).nonDegenerate n) (z : SimplexCategory.toTop.obj ⦋n⦌) :
    ∃ (m : ℕ) (_ : m ≤ n) (t : (nerve P).nonDegenerate m)
      (w : SimplexCategory.toTop.obj ⦋m⦌),
      (∀ i, 0 < w.down.weights i) ∧
        orderNerveRealizationSimplex P t.val w = orderNerveRealizationSimplex P s.val z := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, s, z, ?_, rfl⟩
    simp
  | succ n ih =>
    by_cases hz : ∀ i, 0 < z.down.weights i
    · grind
    · push_neg at hz
      obtain ⟨i, hi⟩ := hz
      obtain ⟨w, hw⟩ := topologicalSimplex_zero_coordinate_face z i (le_antisymm hi (z.down.weights_nonneg i))
      obtain ⟨m, hm, t, u, hu, he⟩ := ih ⟨_, (by
        rw [PartialOrder.mem_nerve_nonDegenerate_iff_injective]
        exact ((PartialOrder.mem_nerve_nonDegenerate_iff_injective s.val).mp s.property).comp Fin.succAbove_right_injective : (nerve P).map (SimplexCategory.δ i).op s.val ∈
          (nerve P).nonDegenerate n)⟩ w
      refine ⟨m, hm.trans (Nat.le_succ n), t, u, hu, he.trans ?_⟩
      have h := congrArg (fun k => k w)
        (orderNerveRealizationSimplex_operator P (SimplexCategory.δ i) s.val)
      change orderNerveRealizationSimplex P s.val
        (SimplexCategory.toTop.map _ w) = _ at h
      grind

/-- Every actual realization point lies in an actual nondegenerate simplex interior. -/
theorem orderNerveRealization_interior_cover (P : Type) [PartialOrder P]
    (x : orderNerveRealization P) :
    ∃ (n : ℕ) (s : (nerve P).nonDegenerate n)
      (z : SimplexCategory.toTop.obj ⦋n⦌),
      (∀ i, 0 < z.down.weights i) ∧ orderNerveRealizationSimplex P s.val z = x := by
  obtain ⟨n, s, z, hz⟩ := orderNerveRealization_nonDegenerate_jointly_surjective P x
  obtain ⟨m, _, t, w, hw, he⟩ := orderNerveRealizationSimplex_interior_representative P n s z <;> grind

/-- The boundary of every nondegenerate simplex maps into a finite family of
actual lower-dimensional closed simplex images. -/
theorem orderNerveRealizationSimplex_boundary_finite_faces {P : Type} [PartialOrder P]
    {n : ℕ} (s : (nerve P).nonDegenerate (n + 1)) :
    ∃ I : Finset ((nerve P).nonDegenerate n),
      ∀ z : SimplexCategory.toTop.obj ⦋n + 1⦌,
        (¬ ∀ i, 0 < z.down.weights i) →
        ∃ t ∈ I, ∃ w : SimplexCategory.toTop.obj ⦋n⦌,
          orderNerveRealizationSimplex P t.val w = orderNerveRealizationSimplex P s.val z := by
  classical
  let face : _ → (nerve P).nonDegenerate n := fun i =>
    ⟨_, (by
      rw [PartialOrder.mem_nerve_nonDegenerate_iff_injective]
      exact ((PartialOrder.mem_nerve_nonDegenerate_iff_injective s.val).mp s.property).comp
        Fin.succAbove_right_injective : (nerve P).map (SimplexCategory.δ i).op s.val ∈ (nerve P).nonDegenerate n)⟩
  refine ⟨Finset.univ.image face, ?_⟩
  intro z hz
  obtain ⟨i, w, hw⟩ := (by
    push_neg at hz
    obtain ⟨i, hi⟩ := hz
    obtain ⟨w, hw⟩ := topologicalSimplex_zero_coordinate_face z i (le_antisymm hi (z.down.weights_nonneg i))
    refine ⟨i, w, ?_⟩
    have h := congrArg (fun k => k w)
      (orderNerveRealizationSimplex_operator P (SimplexCategory.δ i) s.val)
    simp_all : ∃ (i : Fin (n + 2)) (w : SimplexCategory.toTop.obj ⦋n⦌),
      orderNerveRealizationSimplex P ((nerve P).map (SimplexCategory.δ i).op s.val) w =
        orderNerveRealizationSimplex P s.val z)
  exact ⟨face i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, w, hw⟩

end FiniteChains.Comb
namespace FiniteChains.Comb
open CategoryTheory
open scoped Classical
/-- The actual global barycentric-coordinate map of the poset-nerve realization. -/
def orderNerveRealizationCoordinates (P : Type) [PartialOrder P] :
    C(orderNerveRealization P, P → ℝ) where
  toFun x p := orderNerveAffineRealization (fun q => if q = p then 1 else 0) x
  continuous_toFun := continuous_pi (fun p =>
    (orderNerveAffineRealization (fun q => if q = p then 1 else 0)).hom.continuous)

/-- Global barycentric coordinates separate all points of the actual realization. -/
theorem orderNerveRealizationCoordinates_injective (P : Type) [PartialOrder P] :
    Function.Injective (orderNerveRealizationCoordinates P) := by
  classical
  intro x y h
  obtain ⟨n, s, z, hz, hx⟩ := orderNerveRealization_interior_cover P x
  obtain ⟨m, t, w, hw, hy⟩ := orderNerveRealization_interior_cover P y
  have hv : ∀ p, orderNerveAffineSimplex (fun q => if q = p then 1 else 0) s.val z =
      orderNerveAffineSimplex (fun q => if q = p then 1 else 0) t.val w := by
    intro p
    have hc := congrArg (fun k => k z)
      (orderNerveAffineRealization_simplex (fun q => if q = p then 1 else 0) s.val)
    have hd := congrArg (fun k => k w)
      (orderNerveAffineRealization_simplex (fun q => if q = p then 1 else 0) t.val)
    change orderNerveAffineRealization _
      (orderNerveRealizationSimplex P s.val z) = _ at hc
    change orderNerveAffineRealization _
      (orderNerveRealizationSimplex P t.val w) = _ at hd
    rw [hx] at hc
    rw [hy] at hd
    exact hc.symm.trans ((congrFun h p).trans hd)
  have hrange : Set.range s.val.obj = Set.range t.val.obj := by
    ext p
    rw [← orderNerveAffineSimplex_indicator_pos_iff s.val z hz p,
      ← orderNerveAffineSimplex_indicator_pos_iff t.val w hw p, hv p]
  have hs := (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono s.val).mp s.property
  have ht := (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono t.val).mp t.property
  have hc := Nat.card_congr ((Equiv.ofInjective s.val.obj hs.injective).trans
    ((Set.equivOfEq hrange).trans (Equiv.ofInjective t.val.obj ht.injective).symm))
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hc
  have hnm : n = m := by omega
  subst m
  have hst : s = t := by
    apply Subtype.ext
    exact CategoryTheory.Functor.ext (fun i => congrFun ((hs.range_inj ht).mp hrange) i)
  subst t
  have hzw : z = w := by
    apply ULift.ext
    apply Convexity.StdSimplex.ext
    ext i
    exact (orderNerveAffineSimplex_indicator s.val hs.injective i z).symm.trans
      ((hv _).trans (orderNerveAffineSimplex_indicator s.val hs.injective i w))
  grind

/-- The actual geometric realization of every poset nerve is Hausdorff. -/
instance orderNerveRealization_t2Space (P : Type) [PartialOrder P] :
    T2Space (orderNerveRealization P) :=
  T2Space.of_injective_continuous (orderNerveRealizationCoordinates_injective P)
    (orderNerveRealizationCoordinates P).continuous

open Simplicial

/-- The actual realization has weak topology with respect to its nondegenerate
closed simplex images, in the form required by the CW constructor. -/
theorem orderNerveRealization_isClosed_iff_inter_simplex_range (P : Type) [PartialOrder P]
    (A : Set (orderNerveRealization P)) :
    IsClosed A ↔ ∀ (n : ℕ) (s : (nerve P).nonDegenerate n),
      IsClosed (A ∩ Set.range (orderNerveRealizationSimplex P s.val)) := by
  constructor
  · intro h n s
    exact h.inter (by
      haveI : CompactSpace (SimplexCategory.toTop.obj (SimplexCategory.mk n)) :=
        inferInstanceAs (CompactSpace (ULift.{0} (Convexity.StdSimplex ℝ _)))
      exact (orderNerveRealizationSimplex P s.val).hom.continuous.isClosedEmbedding
        (orderNerveRealizationSimplex_injective s.val
          ((PartialOrder.mem_nerve_nonDegenerate_iff_injective s.val).mp s.property)) : Topology.IsClosedEmbedding (orderNerveRealizationSimplex P s.val)).isClosed_range
  · intro h
    apply (by
      constructor
      · intro h n s
        exact h.preimage (orderNerveRealizationSimplex P s.val).hom.continuous
      · intro h
        apply (orderNerveRealization_isClosed_iff P A).mpr
        intro n s
        induction n using SimplexCategory.rec with | _ n =>
          obtain ⟨m, a, _, t, ht⟩ := (nerve P).exists_nonDegenerate s
          convert ((h m t).preimage (SimplexCategory.toTop.map a).hom.continuous) using 1
          ext z
          have ha := congrArg (fun k => k z) (orderNerveRealizationSimplex_operator P a t.val)
          change orderNerveRealizationSimplex P t.val (SimplexCategory.toTop.map a z) =
            _ at ha
          grind : IsClosed A ↔ ∀ (n : ℕ) (s : (nerve P).nonDegenerate n),
      IsClosed (orderNerveRealizationSimplex P s.val ⁻¹' A)).mpr
    intro n s
    convert ((h n s).preimage (orderNerveRealizationSimplex P s.val).hom.continuous) using 1
    simp

def orderNerveSimplexClosedBallHomeomorph (n : ℕ) :
    Convexity.StdSimplex ℝ (Fin (n + 1)) ≃ₜ (Metric.closedBall 0 1 : Set (Fin n → ℝ)) :=
  (TopologicalSingular.simplexCoordinates n).trans (standardSimplexClosedBallHomeomorph n)

theorem orderNerveSimplexClosedBallHomeomorph_positive_iff (n : ℕ)
    (z : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    (∀ i, 0 < z.weights i) ↔ (orderNerveSimplexClosedBallHomeomorph n z).val ∈ Metric.ball 0 1 := standardSimplexClosedBallHomeomorph_positive_iff n
    (TopologicalSingular.simplexCoordinates n z)

/-- A genuine continuous closed-ball characteristic chart in the actual realization. -/
def orderNerveClosedBallChart {P : Type} [PartialOrder P]
    {n : ℕ} (s : (nerve P).nonDegenerate n) :
    C((Metric.closedBall 0 1 : Set (Fin n → ℝ)), orderNerveRealization P) where
  toFun x := orderNerveRealizationSimplex P s.val
    (ULift.up ((orderNerveSimplexClosedBallHomeomorph n).symm x))
  continuous_toFun := (orderNerveRealizationSimplex P s.val).hom.continuous.comp
    (continuous_uliftUp.comp (orderNerveSimplexClosedBallHomeomorph n).symm.continuous)

/-- Closed-ball and canonical simplex charts have exactly the same actual image. -/
theorem orderNerveClosedBallChart_range {P : Type} [PartialOrder P]
    {n : ℕ} (s : (nerve P).nonDegenerate n) :
    Set.range (orderNerveClosedBallChart s) = Set.range (orderNerveRealizationSimplex P s.val) := by
  ext x
  constructor
  · aesop
  · rintro ⟨z, rfl⟩
    refine ⟨orderNerveSimplexClosedBallHomeomorph n z.down, ?_⟩
    change orderNerveRealizationSimplex P s.val
      _ = _
    aesop

/-- The closed-ball chart is injective. -/
theorem orderNerveClosedBallChart_injective {P : Type} [PartialOrder P]
    {n : ℕ} (s : (nerve P).nonDegenerate n) : Function.Injective (orderNerveClosedBallChart s) :=
  (orderNerveRealizationSimplex_injective s.val
    ((PartialOrder.mem_nerve_nonDegenerate_iff_injective s.val).mp s.property)).comp
      (ULift.up_injective.comp (orderNerveSimplexClosedBallHomeomorph n).symm.injective)

end FiniteChains.Comb
namespace FiniteChains.Comb
/-! Actual cycle fillings in every cover of a poset with a three-leg contraction. -/
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] {f : P → Q}

theorem exists_cover_zigzag_contraction (hf : IsPosetCover f)
    (l r : Q → Q) (hl : Monotone l) (hr : Monotone r)
    (hir : ∀ x, x ≤ r x) (hlr : ∀ x, l x ≤ r x) (b : Q) (hlb : ∀ x, l x ≤ b) :
    ∃ L R E : P → P, Monotone L ∧ Monotone R ∧ Monotone E ∧
      (∀ x, x ≤ R x) ∧ (∀ x, L x ≤ R x) ∧ (∀ x, L x ≤ E x) ∧
      (∀ {x y}, x ≤ y → E x = E y) := by
  let R := hf.upTransform r hir
  have hR : Monotone R := hf.upTransform_monotone r hr hir
  have hlR : ∀ x, l (f x) ≤ f (R x) := by
    intro x
    rw [(hf.upTransform_spec r hir x).2]
    grind
  let L := hf.lowerMapLift R (l ∘ f) hlR
  have hL : Monotone L := hf.lowerMapLift_monotone R _ hR (hl.comp hf.mono) hlR
  have hLb : ∀ x, f (L x) ≤ b := by
    intro x
    rw [(hf.lowerMapLift_spec R (l ∘ f) hlR x).2]
    grind
  let E := hf.upperMapLift L _ hLb
  refine ⟨L, R, E, hL, hR,
    hf.upperMapLift_monotone L _ hL (fun _ _ _ => le_refl _) hLb,
    hf.le_upTransform r hir, ?_, ?_, ?_⟩
  · intro x
    exact (hf.lowerMapLift_spec R _ hlR x).1
  · intro x
    exact (hf.upperMapLift_spec L _ hLb x).1
  · intro x y hxy
    exact hf.upperMapLift_constant_comparable L hL b hLb hxy

theorem strict_oneCycle_cover_zigzag (hf : IsPosetCover f)
    (l r : Q → Q) (hl : Monotone l) (hr : Monotone r)
    (hir : ∀ x, x ≤ r x) (hlr : ∀ x, l x ≤ r x) (b : Q) (hlb : ∀ x, l x ≤ b)
    (c : StrictOrdEdge P →₀ ℤ) (hc : bdry1 (strictOrderCx P) c = 0) :
    ∃ d : StrictOrdTri P →₀ ℤ, bdry2 (strictOrderCx P) d = c := by
  obtain ⟨L, R, E, hL, hR, hE, hiR, hLR, hLE, hconst⟩ :=
    exists_cover_zigzag_contraction hf l r hl hr hir hlr b hlb
  obtain ⟨y, hy⟩ := strict_oneCycle_comparable_boundary id R monotone_id hR hiR c hc
  obtain ⟨z, hz⟩ := strict_oneCycle_comparable_boundary L R hL hR hLR c hc
  obtain ⟨w, hw⟩ := strict_oneCycle_comparable_boundary L E hL hE hLE c hc
  refine ⟨z - y - w, ?_⟩
  rw [map_sub, map_sub, hz, hy, hw, normalizedStrictChain1_id,
    normalizedStrictChain1_zero_of_comparable_equal E hE hconst]
  abel_nf
  simp

theorem strict_twoCycle_cover_zigzag (hf : IsPosetCover f)
    (l r : Q → Q) (hl : Monotone l) (hr : Monotone r)
    (hir : ∀ x, x ≤ r x) (hlr : ∀ x, l x ≤ r x) (b : Q) (hlb : ∀ x, l x ≤ b)
    (c : StrictOrdTri P →₀ ℤ) (hc : bdry2 (strictOrderCx P) c = 0) :
    ∃ d : StrictOrdTet P →₀ ℤ, strictOrdBoundary3 d = c := by
  obtain ⟨L, R, E, hL, hR, hE, hiR, hLR, hLE, hconst⟩ :=
    exists_cover_zigzag_contraction hf l r hl hr hir hlr b hlb
  obtain ⟨y, hy⟩ := strict_cycle_comparable_boundary id R monotone_id hR hiR c hc
  obtain ⟨z, hz⟩ := strict_cycle_comparable_boundary L R hL hR hLR c hc
  obtain ⟨w, hw⟩ := strict_cycle_comparable_boundary L E hL hE hLE c hc
  refine ⟨z - y - w, ?_⟩
  rw [map_sub, map_sub, hz, hy, hw, normalizedStrictChain2_id,
    normalizedStrictChain2_zero_of_comparable_equal E hE hconst]
  abel

/-! Finite positive-degree fillings for covered posets with a two-leg contraction. -/
theorem strict_oneCycle_cover_roof (hf : IsPosetCover f) (g : Q → Q)
    (hmono : Monotone g) (hg : ∀ q, g q ≤ q) (b : Q) (hb : ∀ q, g q ≤ b)
    (c : StrictOrdEdge P →₀ ℤ) (hc : bdry1 (strictOrderCx P) c = 0) :
    ∃ y : StrictOrdTri P →₀ ℤ, bdry2 (strictOrderCx P) y = c := strict_oneCycle_boundary_of_roof_collapse
    _ _
    (hf.downTransform_monotone g hmono hg)
    (hf.roofTransform_monotone g hg b hb hmono)
    (hf.downTransform_le g hg)
    (fun a => (hf.roofTransform_spec g hg b hb a).1)
    (fun {_ _} h => hf.roofTransform_comparable_equal g hg b hb hmono h) c hc

end FiniteChains.Comb
