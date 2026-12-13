module

public import RequestProject.Realization
public import RequestProject.Simplex
public import RequestProject.StrictLink
public import RequestProject.Subdivision

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
open scoped Classical

namespace FiniteChains.Comb

section

open CategoryTheory Simplicial

/-- A standard-simplex point with a zero coordinate comes from the corresponding face. -/
theorem topologicalSimplex_zero_coordinate_face {n : ℕ}
    z i
    (hi : z.down.weights i = 0) :
    ∃ w : SimplexCategory.toTop.obj ⦋n⦌, SimplexCategory.toTop.map (SimplexCategory.δ i) w = z := by
  let zold := TopologicalSingular.simplexCoordinates (n + 1) z.down
  have hiold : zold.val i = 0 := hi
  let w : stdSimplex ℝ (Fin (n + 1)) :=
    ⟨fun j => zold.val (i.succAbove j), fun j => zold.property.1 _, by
      have hs := zold.property.2
      rw [Fin.sum_univ_succAbove,
        hiold, zero_add] at hs
      exact hs⟩
  refine ⟨ULift.up ((TopologicalSingular.simplexCoordinates n).symm w), ?_⟩
  apply ULift.ext
  apply (TopologicalSingular.simplexCoordinates (n + 1)).injective
  erw [TopologicalSingular.simplexCoordinates_map, Homeomorph.apply_symm_apply]
  apply Subtype.ext
  funext k
  change (FunOnFinite.linearMap ℝ ℝ i.succAbove w.val) k = zold.val k
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases hk : k = i
  · subst k
    simp [Fin.succAbove_ne, hiold]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    simp [w, Finset.sum_filter]

/-- Every point on a nondegenerate simplex belongs to the interior of a
nondegenerate face of no larger dimension. -/
theorem orderNerveRealizationSimplex_interior_representative P [PartialOrder P]
    n (s : (nerve P).nonDegenerate n) z :
    ∃ (m : ℕ) (_ : m ≤ n) (t : (nerve P).nonDegenerate m)
      (w : SimplexCategory.toTop.obj ⦋m⦌),
      (∀ i, 0 < w.down.weights i) ∧
        orderNerveRealizationSimplex P t.val w = orderNerveRealizationSimplex P s.val z := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, s, z, ?_, rfl⟩
    intro i
    haveI : Subsingleton (Fin (⦋0⦌.len + 1)) := (inferInstance : Subsingleton (Fin 1))
    have h := z.down.total_of_fintype
    change (∑ j : Fin 1, z.down.weights j) = 1 at h
    simp only [Fintype.sum_unique] at h
    have he :=
      (congrArg z.down.weights (Subsingleton.elim i default)).trans h
    rw [he]
    norm_num
  | succ n ih =>
    by_cases hz : ∀ i, 0 < z.down.weights i
    · exact ⟨n + 1, le_rfl, s, z, hz, rfl⟩
    · push_neg at hz
      obtain ⟨i, hi⟩ := hz
      have hi0 := le_antisymm hi (z.down.weights_nonneg i)
      obtain ⟨w, hw⟩ := topologicalSimplex_zero_coordinate_face z i hi0
      have hs := (PartialOrder.mem_nerve_nonDegenerate_iff_injective s.val).mp s.property
      have ht : (nerve P).map (SimplexCategory.δ i).op s.val ∈
          (nerve P).nonDegenerate n := by
        rw [PartialOrder.mem_nerve_nonDegenerate_iff_injective]
        change Function.Injective fun j => s.val.obj (i.succAbove j)
        exact hs.comp Fin.succAbove_right_injective
      obtain ⟨m, hm, t, u, hu, he⟩ := ih ⟨_, ht⟩ w
      refine ⟨m, hm.trans (Nat.le_succ n), t, u, hu, he.trans ?_⟩
      have h := congrArg (fun k => k w)
        (orderNerveRealizationSimplex_operator P (SimplexCategory.δ i) s.val)
      change orderNerveRealizationSimplex P s.val
        (SimplexCategory.toTop.map (SimplexCategory.δ i) w) = _ at h
      rw [hw] at h
      exact h.symm

/-- Every actual realization point lies in an actual nondegenerate simplex interior. -/
theorem orderNerveRealization_interior_cover P [PartialOrder P]
    x :
    ∃ (n : ℕ) (s : (nerve P).nonDegenerate n)
      (z : SimplexCategory.toTop.obj ⦋n⦌),
      (∀ i, 0 < z.down.weights i) ∧ orderNerveRealizationSimplex P s.val z = x := by
  obtain ⟨n, s, z, hz⟩ := orderNerveRealization_nonDegenerate_jointly_surjective P x
  obtain ⟨m, _, t, w, hw, he⟩ := orderNerveRealizationSimplex_interior_representative P n s z
  grind

/-- Every boundary point of an actual simplex is represented in one of its finitely
many codimension-one faces. -/
theorem orderNerveRealizationSimplex_boundary_face {P : Type} [PartialOrder P]
    {n : ℕ} s
    z (hz : ¬ ∀ i, 0 < z.down.weights i) :
    ∃ (i : Fin (n + 2)) (w : SimplexCategory.toTop.obj ⦋n⦌),
      orderNerveRealizationSimplex P ((nerve P).map (SimplexCategory.δ i).op s) w =
        orderNerveRealizationSimplex P s z := by
  push_neg at hz
  obtain ⟨i, hi⟩ := hz
  have hi0 := le_antisymm hi (z.down.weights_nonneg i)
  obtain ⟨w, hw⟩ := topologicalSimplex_zero_coordinate_face z i hi0
  refine ⟨i, w, ?_⟩
  have h := congrArg (fun k => k w)
    (orderNerveRealizationSimplex_operator P (SimplexCategory.δ i) s)
  change orderNerveRealizationSimplex P s
    (SimplexCategory.toTop.map (SimplexCategory.δ i) w) = _ at h
  rw [hw] at h
  exact h.symm

/-- Every face of an actual nondegenerate poset-nerve simplex remains nondegenerate. -/
theorem orderNerve_nonDegenerate_face {P : Type} [PartialOrder P]
    {n : ℕ} (s : (nerve P).nonDegenerate (n + 1)) i :
    (nerve P).map (SimplexCategory.δ i).op s.val ∈ (nerve P).nonDegenerate n := by
  rw [PartialOrder.mem_nerve_nonDegenerate_iff_injective]
  exact ((PartialOrder.mem_nerve_nonDegenerate_iff_injective s.val).mp s.property).comp Fin.succAbove_right_injective

/-- The boundary of every nondegenerate simplex maps into a finite family of
actual lower-dimensional closed simplex images. -/
theorem orderNerveRealizationSimplex_boundary_finite_faces {P : Type} [PartialOrder P]
    {n : ℕ} (s : (nerve P).nonDegenerate (n + 1)) :
    ∃ I : Finset ((nerve P).nonDegenerate n),
      ∀ z : SimplexCategory.toTop.obj ⦋n + 1⦌,
        (¬ ∀ i, 0 < z.down.weights i) →
        ∃ t ∈ I, ∃ w : SimplexCategory.toTop.obj ⦋n⦌,
          orderNerveRealizationSimplex P t.val w = orderNerveRealizationSimplex P s.val z := by
  let face : Fin (n + 2) → (nerve P).nonDegenerate n := fun i =>
    ⟨(nerve P).map (SimplexCategory.δ i).op s.val, orderNerve_nonDegenerate_face s i⟩
  refine ⟨Finset.univ.image face, ?_⟩
  intro z hz
  obtain ⟨i, w, hw⟩ := orderNerveRealizationSimplex_boundary_face s.val z hz
  exact ⟨face i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, w, hw⟩

end

section

open CategoryTheory

/-- The actual global barycentric-coordinate map of the poset-nerve realization. -/
def orderNerveRealizationCoordinates P [PartialOrder P] :
    C(orderNerveRealization P, P → ℝ) where
  toFun x p := orderNerveAffineRealization (fun q => if q = p then 1 else 0) x
  continuous_toFun := continuous_pi fun p =>
    (orderNerveAffineRealization (fun q => if q = p then 1 else 0)).hom.continuous

/-- Global barycentric coordinates separate all points of the actual realization. -/
theorem orderNerveRealizationCoordinates_injective P [PartialOrder P] :
    Function.Injective (orderNerveRealizationCoordinates P) := by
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
    change orderNerveAffineRealization (fun q => if q = p then 1 else 0)
      (orderNerveRealizationSimplex P s.val z) = _ at hc
    change orderNerveAffineRealization (fun q => if q = p then 1 else 0)
      (orderNerveRealizationSimplex P t.val w) = _ at hd
    rw [hx] at hc
    rw [hy] at hd
    exact hc.symm.trans ((congrFun h p).trans hd)
  have hrange : Set.range s.val.obj = Set.range t.val.obj := by
    ext p
    rw [← orderNerveAffineSimplex_indicator_pos_iff s.val z hz p,
      ← orderNerveAffineSimplex_indicator_pos_iff t.val w hw p, hv]
  have hs := (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono s.val).mp s.property
  have ht := (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono t.val).mp t.property
  have hc := Nat.card_congr ((Equiv.ofInjective s.val.obj hs.injective).trans
    ((Set.equivOfEq hrange).trans (Equiv.ofInjective t.val.obj ht.injective).symm))
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, SimplexCategory.len_mk] at hc
  have hnm : n = m := by omega
  subst m
  have hst : s = t := by
    apply Subtype.ext
    exact CategoryTheory.Functor.ext fun i => congrFun ((hs.range_inj ht).mp hrange) i
  subst t
  have hzw : z = w := by
    apply ULift.ext
    apply Convexity.StdSimplex.ext
    apply Finsupp.ext
    intro i
    exact (orderNerveAffineSimplex_indicator s.val hs.injective i z).symm.trans
      ((hv (s.val.obj i)).trans (orderNerveAffineSimplex_indicator s.val hs.injective i w))
  exact hx.symm.trans ((congrArg (orderNerveRealizationSimplex P s.val) hzw).trans hy)

/-- The actual geometric realization of every poset nerve is Hausdorff. -/
instance orderNerveRealization_t2Space P [PartialOrder P] :
    T2Space (orderNerveRealization P) :=
  T2Space.of_injective_continuous (orderNerveRealizationCoordinates_injective P)
    (orderNerveRealizationCoordinates P).continuous

/-- Nondegenerate realization simplices are closed embeddings of their compact domains. -/
theorem orderNerveRealization_nonDegenerate_isClosedEmbedding {P : Type} [PartialOrder P]
    {n : ℕ} (s : (nerve P).nonDegenerate n) :
    Topology.IsClosedEmbedding (orderNerveRealizationSimplex P s.val) := by
  haveI : CompactSpace (SimplexCategory.toTop.obj (SimplexCategory.mk n)) :=
    inferInstanceAs (CompactSpace (ULift.{0} (Convexity.StdSimplex ℝ (Fin (n + 1)))))
  exact (orderNerveRealizationSimplex P s.val).hom.continuous.isClosedEmbedding
    (orderNerveRealizationSimplex_injective s.val
      ((PartialOrder.mem_nerve_nonDegenerate_iff_injective s.val).mp s.property))

end

section

open CategoryTheory Simplicial

/-! Exact barycentric-coordinate reconstruction for a finite poset. This is
used to split an actual cone point into its radial coordinate and base point. -/

theorem orderNerveRealizationCoordinates_simplex {P : Type} [PartialOrder P]
    {n : SimplexCategory} s
    (z : SimplexCategory.toTop.obj n) p :
    orderNerveRealizationCoordinates P (orderNerveRealizationSimplex P s z) p =
      orderNerveAffineSimplex (fun q => if q = p then 1 else 0) s z :=
  congrArg (fun k => k z)
    (orderNerveAffineRealization_simplex (fun q => if q = p then 1 else 0) s)

theorem orderNerveRealizationCoordinates_nonneg {P : Type} [PartialOrder P]
    x p :
    0 ≤ orderNerveRealizationCoordinates P x p := by
  obtain ⟨n, s, z, rfl⟩ := orderNerveRealizationSimplex_jointly_surjective P x
  rw [orderNerveRealizationCoordinates_simplex]
  change 0 ≤ ∑ i, z.down.weights i * (if s.obj i = p then 1 else 0)
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (z.down.weights_nonneg i) (by split_ifs <;> norm_num)

theorem orderNerveRealizationCoordinates_sum {P : Type} [PartialOrder P] [Fintype P]
    x : ∑ p, orderNerveRealizationCoordinates P x p = 1 := by
  obtain ⟨n, s, z, rfl⟩ := orderNerveRealizationSimplex_jointly_surjective P x
  simp only [orderNerveRealizationCoordinates_simplex, orderNerveAffineSimplex,
    ContinuousMap.coe_mk]
  simp [Finset.sum_comm, mul_ite]

theorem orderNerveRealizationCoordinates_support_chain {P : Type} [PartialOrder P]
    x :
    IsChain (· ≤ ·) {p | 0 < orderNerveRealizationCoordinates P x p} := by
  obtain ⟨n, s, z, hz, rfl⟩ := orderNerveRealization_interior_cover P x
  intro p hp q hq _
  rw [Set.mem_setOf_eq, orderNerveRealizationCoordinates_simplex] at hp hq
  obtain ⟨i, rfl⟩ := (orderNerveAffineSimplex_indicator_pos_iff s.val z hz p).mp hp
  obtain ⟨j, rfl⟩ := (orderNerveAffineSimplex_indicator_pos_iff s.val z hz q).mp hq
  rcases le_total i j with hij | hij
  · exact Or.inl (leOfHom (s.val.map (homOfLE hij)))
  · exact Or.inr (leOfHom (s.val.map (homOfLE hij)))

/-- Every probability vector whose positive support is a chain represents
an actual point of the geometric realization, with precisely those coordinates. -/
theorem orderNerveRealizationCoordinates_exists {P : Type} [PartialOrder P] [Fintype P]
    (c : P → ℝ) (hc : ∀ p, 0 ≤ c p) (hsum : ∑ p, c p = 1)
    (hchain : IsChain (· ≤ ·) {p | 0 < c p}) :
    ∃ x : orderNerveRealization P, ∀ p, orderNerveRealizationCoordinates P x p = c p := by
  let A := {p : P // 0 < c p}
  have hzero :=
    fun p hp => le_antisymm (le_of_not_gt hp) (hc p)
  have hA : ∑ p : A, c p.val = 1 := by
    have h := Fintype.sum_subtype_add_sum_subtype (fun p => 0 < c p) c
    have hz : (∑ p : {p : P // ¬ 0 < c p}, c p.val) = 0 :=
      Finset.sum_eq_zero fun p _ => hzero p.val p.property
    rw [hz, add_zero, hsum] at h
    exact h
  have hne : Nonempty A := by
    by_contra hn
    haveI := not_nonempty_iff.mp hn
    simp at hA
  letI := hne
  letI : LinearOrder A :=
    { Subtype.partialOrder _ with
      le_total := fun x y => hchain.total x.property y.property
      toDecidableLE := Subtype.decidableLE
      toDecidableLT := Subtype.decidableLT
      toDecidableEq := Subtype.instDecidableEq }
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (Fintype.card_pos (α := A)))
  let e := (Fintype.orderIsoFinOfCardEq A hn).symm
  let s :=
    (show Monotone fun i : Fin (n + 1) => (e.symm i).val from
      fun _ _ hij => e.symm.monotone hij).functor
  have hs := Subtype.val_injective.comp e.symm.injective
  let zold : stdSimplex ℝ (Fin (n + 1)) := ⟨fun i => c (s.obj i),
    ⟨fun i => hc (s.obj i), by
      change (∑ i : Fin (n + 1), c (e.symm i).val) = 1
      exact (e.symm.toEquiv.sum_comp fun a : A => c a.val).trans hA⟩⟩
  let z :=
    ULift.up ((TopologicalSingular.simplexCoordinates n).symm zold)
  refine ⟨orderNerveRealizationSimplex P s z, ?_⟩
  intro p
  by_cases hp : 0 < c p
  · let i := e ⟨p, hp⟩
    have hi : s.obj i = p := congrArg Subtype.val (e.symm_apply_apply ⟨p, hp⟩)
    calc
      orderNerveRealizationCoordinates P (orderNerveRealizationSimplex P s z) p =
          orderNerveRealizationCoordinates P (orderNerveRealizationSimplex P s z) (s.obj i) :=
        congrArg (orderNerveRealizationCoordinates P (orderNerveRealizationSimplex P s z)) hi.symm
      _ = z.down.weights i := (orderNerveRealizationCoordinates_simplex s z (s.obj i)).trans
        (orderNerveAffineSimplex_indicator s hs i z)
      _ = c p := by
        simpa only [z, TopologicalSingular.simplexCoordinates_symm_weights_apply] using congrArg c hi
  · have hn : ∀ i, s.obj i ≠ p := fun i hi => hp (hi ▸ (e.symm i).property)
    rw [orderNerveRealizationCoordinates_simplex]
    simp only [orderNerveAffineSimplex, ContinuousMap.coe_mk, hn, ite_false, mul_zero,
      Finset.sum_const_zero, hzero p hp]

/-- Closedness is detected by nondegenerate simplex preimages alone. -/
theorem orderNerveRealization_nonDegenerate_isClosed_iff P [PartialOrder P]
    A :
    IsClosed A ↔ ∀ (n : ℕ) (s : (nerve P).nonDegenerate n),
      IsClosed (orderNerveRealizationSimplex P s.val ⁻¹' A) := by
  constructor
  · intro h n s
    exact h.preimage (orderNerveRealizationSimplex P s.val).hom.continuous
  · intro h
    apply (orderNerveRealization_isClosed_iff P A).mpr
    intro n s
    induction n using SimplexCategory.rec with | _ n =>
      obtain ⟨m, a, _, t, ht⟩ := (nerve P).exists_nonDegenerate s
      have hc := (h m t).preimage (SimplexCategory.toTop.map a).hom.continuous
      convert hc using 1
      ext z
      have ha := congrArg (fun k => k z) (orderNerveRealizationSimplex_operator P a t.val)
      change orderNerveRealizationSimplex P t.val (SimplexCategory.toTop.map a z) =
        orderNerveRealizationSimplex P ((nerve P).map a.op t.val) z at ha
      rw [← ht] at ha
      exact iff_of_eq (congrArg (fun x => x ∈ A) ha.symm)

/-- The actual realization has weak topology with respect to its nondegenerate
closed simplex images, in the form required by the CW constructor. -/
theorem orderNerveRealization_isClosed_iff_inter_simplex_range P [PartialOrder P]
    A :
    IsClosed A ↔ ∀ (n : ℕ) (s : (nerve P).nonDegenerate n),
      IsClosed (A ∩ Set.range (orderNerveRealizationSimplex P s.val)) := by
  constructor
  · intro h n s
    exact h.inter (orderNerveRealization_nonDegenerate_isClosedEmbedding s).isClosed_range
  · intro h
    apply (orderNerveRealization_nonDegenerate_isClosed_iff P A).mpr
    intro n s
    have hc := (h n s).preimage (orderNerveRealizationSimplex P s.val).hom.continuous
    convert hc using 1
    ext z
    simp only [Set.mem_preimage, Set.mem_inter_iff]
    exact ⟨fun hz => ⟨hz, ⟨z, rfl⟩⟩, fun hz => hz.1⟩

def orderNerveSimplexClosedBallHomeomorph n :=
  (TopologicalSingular.simplexCoordinates n).trans (standardSimplexClosedBallHomeomorph n)

theorem orderNerveSimplexClosedBallHomeomorph_positive_iff n
    z :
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
  · rintro ⟨z, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨z, rfl⟩
    refine ⟨orderNerveSimplexClosedBallHomeomorph n z.down, ?_⟩
    change orderNerveRealizationSimplex P s.val
      (ULift.up ((orderNerveSimplexClosedBallHomeomorph n).symm
        (orderNerveSimplexClosedBallHomeomorph n z.down))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl

/-- The closed-ball chart is injective. -/
theorem orderNerveClosedBallChart_injective {P : Type} [PartialOrder P]
    {n : ℕ} (s : (nerve P).nonDegenerate n) : Function.Injective (orderNerveClosedBallChart s) :=
  (orderNerveRealizationSimplex_injective s.val
    ((PartialOrder.mem_nerve_nonDegenerate_iff_injective s.val).mp s.property)).comp
      (ULift.up_injective.comp (orderNerveSimplexClosedBallHomeomorph n).symm.injective)

/-- Extend the genuine closed-ball chart to an ambient function, using its centre
value outside the closed ball. Only its closed-ball restriction is characteristic data. -/
def orderNerveCharacteristicFunction {P : Type} [PartialOrder P]
    {n : ℕ} (s : (nerve P).nonDegenerate n) x :=
  if hx : x ∈ Metric.closedBall 0 1 then orderNerveClosedBallChart s ⟨x, hx⟩
  else orderNerveClosedBallChart s ⟨0, Metric.mem_closedBall_self (by norm_num)⟩

 theorem orderNerveCharacteristicFunction_closedBall {P : Type} [PartialOrder P]
    {n : ℕ} (s : (nerve P).nonDegenerate n) x :
    orderNerveCharacteristicFunction s x.val = orderNerveClosedBallChart s x := by
  simp [orderNerveCharacteristicFunction, x.property]

 theorem orderNerveCharacteristicFunction_continuousOn {P : Type} [PartialOrder P]
    {n : ℕ} (s : (nerve P).nonDegenerate n) :
    ContinuousOn (orderNerveCharacteristicFunction s) (Metric.closedBall 0 1) := by
  apply continuousOn_iff_continuous_restrict.mpr
  have h : (Metric.closedBall 0 1).domRestrict
      (orderNerveCharacteristicFunction s) = orderNerveClosedBallChart s := by
    funext x
    exact orderNerveCharacteristicFunction_closedBall s x
  erw [h]
  fun_prop

 theorem orderNerveCharacteristicFunction_injOn {P : Type} [PartialOrder P]
    {n : ℕ} (s : (nerve P).nonDegenerate n) :
    Set.InjOn (orderNerveCharacteristicFunction s) (Metric.ball 0 1) := by
  intro x hx y hy h
  have hx' := Metric.ball_subset_closedBall hx
  have hy' := Metric.ball_subset_closedBall hy
  have hc : orderNerveClosedBallChart s ⟨x, hx'⟩ = orderNerveClosedBallChart s ⟨y, hy'⟩ := by
    simpa only [orderNerveCharacteristicFunction_closedBall s ⟨x, hx'⟩,
      orderNerveCharacteristicFunction_closedBall s ⟨y, hy'⟩] using h
  exact congrArg Subtype.val (orderNerveClosedBallChart_injective s hc)

/-- The genuine realization characteristic map as a PartialEquiv with open-ball source. -/
def orderNerveCharacteristicMap {P : Type} [PartialOrder P]
    {n : ℕ} (s : (nerve P).nonDegenerate n) :=
  (orderNerveCharacteristicFunction_injOn s).toPartialEquiv
    (orderNerveCharacteristicFunction s) (Metric.ball 0 1)

 theorem orderNerveCharacteristicMap_source {P : Type} [PartialOrder P]
    {n : ℕ} (s : (nerve P).nonDegenerate n) :
    (orderNerveCharacteristicMap s).source = Metric.ball 0 1 := rfl

 theorem orderNerveCharacteristicMap_continuousOn {P : Type} [PartialOrder P]
    {n : ℕ} (s : (nerve P).nonDegenerate n) :
    ContinuousOn (orderNerveCharacteristicMap s) (Metric.closedBall 0 1) :=
  orderNerveCharacteristicFunction_continuousOn s

/-- The inverse characteristic map is continuous on its actual open-cell target. -/
theorem orderNerveCharacteristicMap_continuousOn_symm {P : Type} [PartialOrder P]
    {n : ℕ} (s : (nerve P).nonDegenerate n) :
    ContinuousOn (orderNerveCharacteristicMap s).symm (orderNerveCharacteristicMap s).target := by
  let e := orderNerveCharacteristicMap s
  let g : e.target → (Metric.closedBall 0 1 : Set (Fin n → ℝ)) := fun x =>
    ⟨e.symm x.val, Metric.ball_subset_closedBall (by
      have h := e.map_target x.property
      change e.symm x.val ∈ Metric.ball 0 1 at h
      exact h)⟩
  have hc :=
    ((orderNerveClosedBallChart s).continuous.isClosedEmbedding
      (orderNerveClosedBallChart_injective s)).isEmbedding
  have hg : Continuous g := by
    apply hc.isInducing.continuous_iff.mpr
    have he : orderNerveClosedBallChart s ∘ g = Subtype.val := by
      funext x
      have h := orderNerveCharacteristicFunction_closedBall s (g x)
      change e (e.symm x.val) = orderNerveClosedBallChart s (g x) at h
      exact h.symm.trans (e.right_inv x.property)
    erw [he]
    exact continuous_subtype_val
  apply continuousOn_iff_continuous_restrict.mpr
  exact continuous_subtype_val.comp hg

/-- Closed characteristic cells are precisely the canonical simplex images. -/
theorem orderNerveCharacteristicMap_closedCell {P : Type} [PartialOrder P]
    {n : ℕ} (s : (nerve P).nonDegenerate n) :
    orderNerveCharacteristicMap s '' Metric.closedBall 0 1 =
      Set.range (orderNerveRealizationSimplex P s.val) := by
  rw [← orderNerveClosedBallChart_range]
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, (orderNerveCharacteristicFunction_closedBall s ⟨u, hu⟩).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u.val, u.property, orderNerveCharacteristicFunction_closedBall s u⟩

/-- The open characteristic cell consists exactly of the positive-coordinate simplex points. -/
theorem orderNerveCharacteristicMap_openCell {P : Type} [PartialOrder P]
    {n : ℕ} s :
    orderNerveCharacteristicMap s '' Metric.ball 0 1 =
      {x | ∃ z : SimplexCategory.toTop.obj ⦋n⦌,
        (∀ i, 0 < z.down.weights i) ∧ orderNerveRealizationSimplex P s.val z = x} := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hc := Metric.ball_subset_closedBall hu
    let v : (Metric.closedBall 0 1 : Set (Fin n → ℝ)) := ⟨u, hc⟩
    let z := (orderNerveSimplexClosedBallHomeomorph n).symm v
    refine ⟨ULift.up z, ?_, ?_⟩
    · apply (orderNerveSimplexClosedBallHomeomorph_positive_iff n z).mpr
      erw [Homeomorph.apply_symm_apply]
      exact hu
    · exact (orderNerveCharacteristicFunction_closedBall s v).symm
  · rintro ⟨z, hz, rfl⟩
    let u := orderNerveSimplexClosedBallHomeomorph n z.down
    have hu :=
      (orderNerveSimplexClosedBallHomeomorph_positive_iff n z.down).mp hz
    refine ⟨u.val, hu, ?_⟩
    rw [show orderNerveCharacteristicMap s u.val = orderNerveClosedBallChart s u from
      orderNerveCharacteristicFunction_closedBall s u]
    change orderNerveRealizationSimplex P s.val
      (ULift.up ((orderNerveSimplexClosedBallHomeomorph n).symm
        (orderNerveSimplexClosedBallHomeomorph n z.down))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl

/-- The actual characteristic open cells are pairwise disjoint in all dimensions. -/
theorem orderNerveCharacteristicMap_pairwiseDisjoint P [PartialOrder P] :
    (Set.univ : Set (Σ n, (nerve P).nonDegenerate n)).PairwiseDisjoint
      fun a => orderNerveCharacteristicMap a.2 '' Metric.ball 0 1 := by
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
  subst t
  exact hab rfl

/-- The actual closed characteristic cells cover the entire realization. -/
theorem orderNerveCharacteristicMap_union P [PartialOrder P] :
    (⋃ (n : ℕ) (s : (nerve P).nonDegenerate n),
      orderNerveCharacteristicMap s '' Metric.closedBall 0 1) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨n, s, z, hz⟩ := orderNerveRealization_nonDegenerate_jointly_surjective P x
  apply Set.mem_iUnion.mpr
  refine ⟨n, Set.mem_iUnion.mpr ⟨s, ?_⟩⟩
  rw [orderNerveCharacteristicMap_closedCell]
  exact ⟨z, hz⟩

/-- The characteristic closed cells give the weak topology of the actual realization. -/
theorem orderNerveCharacteristicMap_isClosed P [PartialOrder P]
    A
    (h : ∀ n (s : (nerve P).nonDegenerate n),
      IsClosed (A ∩ orderNerveCharacteristicMap s '' Metric.closedBall 0 1)) : IsClosed A := by
  apply (orderNerveRealization_isClosed_iff_inter_simplex_range P A).mpr
  intro n s
  simpa only [orderNerveCharacteristicMap_closedCell] using h n s

/-- Characteristic sphere boundaries lie in finitely many codimension-one closed cells. -/
theorem orderNerveCharacteristicMap_boundary {P : Type} [PartialOrder P]
    {n : ℕ} s :
    ∃ I : Finset ((nerve P).nonDegenerate n),
      ∀ x ∈ Metric.sphere (0 : Fin (n + 1) → ℝ) 1,
        ∃ t ∈ I, orderNerveCharacteristicMap s x ∈
          orderNerveCharacteristicMap t '' Metric.closedBall 0 1 := by
  obtain ⟨I, hI⟩ := orderNerveRealizationSimplex_boundary_finite_faces s
  refine ⟨I, ?_⟩
  intro x hx
  have hxc := Metric.sphere_subset_closedBall hx
  let u : (Metric.closedBall 0 1 : Set (Fin (n + 1) → ℝ)) := ⟨x, hxc⟩
  let z := (orderNerveSimplexClosedBallHomeomorph (n + 1)).symm u
  have hz : ¬ ∀ i, 0 < z.weights i := by
    intro hp
    have hb := (orderNerveSimplexClosedBallHomeomorph_positive_iff (n + 1) z).mp hp
    erw [Homeomorph.apply_symm_apply] at hb
    have he := Metric.mem_sphere.mp hx
    have hl := Metric.mem_ball.mp hb
    erw [he] at hl
    exact lt_irrefl _ hl
  obtain ⟨t, ht, w, hw⟩ := hI (ULift.up z) hz
  refine ⟨t, ht, ?_⟩
  rw [orderNerveCharacteristicMap_closedCell]
  refine ⟨w, ?_⟩
  exact hw.trans (orderNerveCharacteristicFunction_closedBall s u).symm

end

section

open CategoryTheory Simplicial Topology

/-- The actual Mathlib realization of a poset nerve has the genuine CW structure
whose cells are its actual nondegenerate simplices. -/
instance orderNerveRealization_cwComplex P [PartialOrder P] :
    CWComplex (Set.univ : Set (orderNerveRealization P)) where
  cell n := (nerve P).nonDegenerate n
  map _ s := orderNerveCharacteristicMap s
  source_eq _ s := orderNerveCharacteristicMap_source s
  continuousOn _ s := orderNerveCharacteristicMap_continuousOn s
  continuousOn_symm _ s := orderNerveCharacteristicMap_continuousOn_symm s
  pairwiseDisjoint' := orderNerveCharacteristicMap_pairwiseDisjoint P
  mapsTo' := by
    intro n s
    cases n with
    | zero =>
      refine ⟨fun _ => ∅, ?_⟩
      intro x hx
      have hx0 : x = 0 := Subsingleton.elim ..
      have he := Metric.mem_sphere.mp hx
      rw [hx0, dist_self] at he
      norm_num at he
    | succ n =>
      obtain ⟨I, hI⟩ := orderNerveCharacteristicMap_boundary s
      let J := fun m =>
        if h : m = n then h.symm ▸ I else ∅
      refine ⟨J, ?_⟩
      intro x hx
      obtain ⟨t, ht, hcell⟩ := hI x hx
      simp only [Set.mem_iUnion]
      refine ⟨n, Nat.lt_succ_self n, t, ?_, hcell⟩
      simpa only [J, dif_pos] using ht
  closed' A _ h := orderNerveCharacteristicMap_isClosed P A h
  union' := orderNerveCharacteristicMap_union P

/-- The actual CW realization has no cells above the proved simplicial dimension. -/
theorem orderNerveRealization_cell_isEmpty P [PartialOrder P]
    d [(nerve P).HasDimensionLE d] n (hn : d < n) :
    IsEmpty (RelCWComplex.cell (Set.univ : Set (orderNerveRealization P)) n) := by
  constructor
  intro s
  exact (not_le_of_gt hn) ((nerve P).dim_le_of_nonDegenerate s d)

/-- Points of the actual realization whose barycentric coordinates vanish outside a vertex subset. -/
def orderNerveRealizationSupported P [PartialOrder P] (A : Set P) :=
  {x | ∀ p, p ∉ A → orderNerveRealizationCoordinates P x p = 0}

/-- A simplex supported on a vertex subset has its entire closed image supported there. -/
theorem orderNerveRealizationSimplex_supported {P : Type} [PartialOrder P] A
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n))
    (hs : ∀ i, s.obj i ∈ A) :
    Set.range (orderNerveRealizationSimplex P s) ⊆ orderNerveRealizationSupported P A := by
  rintro x ⟨z, rfl⟩ p hp
  have h := congrArg (fun k => k z)
    (orderNerveAffineRealization_simplex (fun q => if q = p then 1 else 0) s)
  change orderNerveRealizationCoordinates P (orderNerveRealizationSimplex P s z) p =
    orderNerveAffineSimplex (fun q => if q = p then 1 else 0) s z at h
  rw [h]
  have hn : ∀ i, s.obj i ≠ p := fun i he => hp (he ▸ hs i)
  simp_all [orderNerveAffineSimplex]

/-- The supported carrier is exactly the union of the open cells whose vertices are selected. -/
theorem orderNerveRealizationSupported_union P [PartialOrder P] A :
    (⋃ (n : ℕ) (s : {s : (nerve P).nonDegenerate n // ∀ i, s.val.obj i ∈ A}),
      orderNerveCharacteristicMap s.val '' Metric.ball 0 1) = orderNerveRealizationSupported P A := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    obtain ⟨s, hx⟩ := Set.mem_iUnion.mp hn
    apply orderNerveRealizationSimplex_supported A s.val.val s.property
    exact orderNerveCharacteristicMap_closedCell s.val ▸
      Set.image_mono Metric.ball_subset_closedBall hx
  · intro x hx
    obtain ⟨n, s, z, hz, he⟩ := orderNerveRealization_interior_cover P x
    have hs : ∀ i, s.val.obj i ∈ A := by
      intro i
      by_contra hi
      have hc := hx (s.val.obj i) hi
      have hf := congrArg (fun k => k z)
        (orderNerveAffineRealization_simplex (fun q => if q = s.val.obj i then 1 else 0) s.val)
      change orderNerveRealizationCoordinates P (orderNerveRealizationSimplex P s.val z)
        (s.val.obj i) =
        orderNerveAffineSimplex (fun q => if q = s.val.obj i then 1 else 0) s.val z at hf
      rw [he, hc] at hf
      have hp := (orderNerveAffineSimplex_indicator_pos_iff s.val z hz (s.val.obj i)).mpr ⟨i, rfl⟩
      rw [← hf] at hp
      exact lt_irrefl _ hp
    apply Set.mem_iUnion.mpr
    refine ⟨n, Set.mem_iUnion.mpr ⟨⟨s, hs⟩, ?_⟩⟩
    rw [orderNerveCharacteristicMap_openCell]
    exact ⟨z, hz, he⟩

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
    (orderNerveRealizationSupported_union P A)

/-- Selecting more vertices enlarges the actual supported subcomplex. -/
theorem orderNerveRealizationSubcomplex_mono {P : Type} [PartialOrder P]
    {A B : Set P} (h : A ⊆ B) :
    (orderNerveRealizationSubcomplex P A : Set (orderNerveRealization P)) ⊆
      orderNerveRealizationSubcomplex P B := by
  intro x hx p hp
  solve_by_elim

/-- The actual realization vertices have the expected indicator barycentric coordinates. -/
theorem orderNerveRealizationCoordinates_vertex {P : Type} [PartialOrder P] p q :
    orderNerveRealizationCoordinates P (orderNerveRealizationVertex p) q =
      if p = q then 1 else 0 := by
  have h := congrArg (fun k => k default)
    (orderNerveAffineRealization_simplex (fun r => if r = q then 1 else 0) (ComposableArrows.mk₀ p))
  change orderNerveRealizationCoordinates P (orderNerveRealizationVertex p) q =
    orderNerveAffineSimplex.{0} (fun r => if r = q then 1 else 0) (ComposableArrows.mk₀ p) default at h
  simp_all [orderNerveAffineSimplex]

/-- A realization vertex belongs to the supported subcomplex exactly when it is selected. -/
theorem orderNerveRealizationVertex_mem_subcomplex {P : Type} [PartialOrder P]
    A p :
    orderNerveRealizationVertex p ∈ orderNerveRealizationSubcomplex P A ↔ p ∈ A := by
  constructor
  · intro hx
    by_contra hp
    have h := hx p hp
    simp_all [orderNerveRealizationCoordinates_vertex]
  · intro hp q hq
    grind [orderNerveRealizationCoordinates_vertex]

end

section

open CategoryTheory Simplicial

/-- Affine interpolation is natural under every actual realized monotone map. -/
theorem orderNerveAffineRealization_natural {P Q : Type} [PartialOrder P] [PartialOrder Q]
    f hf (v : Q → ℝ) (x : orderNerveRealization P) :
    orderNerveAffineRealization v (orderNerveRealizationMap f hf x) =
      orderNerveAffineRealization (v ∘ f) x := by
  obtain ⟨n, s, z, hx⟩ := orderNerveRealizationSimplex_jointly_surjective P x
  subst x
  have hn := congrArg (fun k => k z) (orderNerveRealizationSimplex_natural f hf s)
  erw [hn]
  have hq := congrArg (fun k => k z)
    (orderNerveAffineRealization_simplex v ((nerveMap hf.functor).app _ s))
  have hp := congrArg (fun k => k z) (orderNerveAffineRealization_simplex (v ∘ f) s)
  change orderNerveAffineRealization v
      (orderNerveRealizationSimplex Q ((nerveMap hf.functor).app _ s) z) =
    orderNerveAffineSimplex v ((nerveMap hf.functor).app _ s) z at hq
  erw [hq, hp]
  rfl

/-- An injective monotone map preserves each actual barycentric coordinate at its image vertex. -/
theorem orderNerveRealizationCoordinates_map_injective {P Q : Type}
    [PartialOrder P] [PartialOrder Q] f hf
    (hi : Function.Injective f) x p :
    orderNerveRealizationCoordinates Q (orderNerveRealizationMap f hf x) (f p) =
      orderNerveRealizationCoordinates P x p := by
  change orderNerveAffineRealization (fun q => if q = f p then 1 else 0)
    (orderNerveRealizationMap f hf x) = _
  rw [orderNerveAffineRealization_natural]
  have hv : ((fun q : Q => if q = f p then (1 : ℝ) else 0) ∘ f) =
      (fun q : P => if q = p then 1 else 0) := by
    grind
  rw [hv]
  rfl

/-- Injective monotone maps induce injective maps of the actual geometric realizations. -/
theorem orderNerveRealizationMap_injective {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (f : P → Q) hf (hi : Function.Injective f) :
    Function.Injective (orderNerveRealizationMap f hf) := by
  intro x y h
  apply orderNerveRealizationCoordinates_injective P
  funext p
  have hc := congrArg (fun z => orderNerveRealizationCoordinates Q z (f p)) h
  simpa only [orderNerveRealizationCoordinates_map_injective f hf hi] using hc

/-- Vertices outside the image of a monotone map have zero coordinate in its realization. -/
theorem orderNerveRealizationCoordinates_map_outside {P Q : Type}
    [PartialOrder P] [PartialOrder Q] f hf
    (x : orderNerveRealization P) q (hq : q ∉ Set.range f) :
    orderNerveRealizationCoordinates Q (orderNerveRealizationMap f hf x) q = 0 := by
  change orderNerveAffineRealization (fun r => if r = q then 1 else 0)
    (orderNerveRealizationMap f hf x) = 0
  rw [orderNerveAffineRealization_natural]
  obtain ⟨n, s, z, hx⟩ := orderNerveRealizationSimplex_jointly_surjective P x
  subst x
  have he := congrArg (fun k => k z)
    (orderNerveAffineRealization_simplex ((fun r : Q => if r = q then 1 else 0) ∘ f) s)
  simp_all [orderNerveAffineSimplex]

/-- The image of a realized monotone map lies in the genuine CW subcomplex
supported on its image vertices. -/
theorem orderNerveRealizationMap_mem_subcomplex {P Q : Type}
    [PartialOrder P] [PartialOrder Q] f hf
    (x : orderNerveRealization P) :
    orderNerveRealizationMap f hf x ∈
      (orderNerveRealizationSubcomplex Q (Set.range f) : Set _) := fun q hq => orderNerveRealizationCoordinates_map_outside f hf x q hq

/-- Lift a simplex whose vertices lie in a subset to the induced subposet. -/
def orderNerveSimplexSubtype {P : Type} [PartialOrder P] (A : Set P)
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n))
    (hs : ∀ i, s.obj i ∈ A) : (nerve A).obj (Opposite.op n) where
  obj i := ⟨s.obj i, hs i⟩
  map h := homOfLE (leOfHom (s.map h))

/-- Realizing the induced subposet has exactly the supported CW subcomplex as its image. -/
theorem orderNerveRealizationSubtype_range {P : Type} [PartialOrder P] (A : Set P) :
    Set.range (orderNerveRealizationMap (Subtype.val : A → P)
      fun _ _ h => h) =
      (orderNerveRealizationSubcomplex P A) := by
  apply Set.Subset.antisymm
  · rintro x ⟨y, rfl⟩
    have h := orderNerveRealizationMap_mem_subcomplex Subtype.val
      (fun _ _ h => h) y
    simpa only [Subtype.range_coe_subtype, Set.setOf_mem_eq] using h
  · intro x hx
    change x ∈ orderNerveRealizationSupported P A at hx
    rw [← orderNerveRealizationSupported_union] at hx
    obtain ⟨n, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨s, hx⟩ := Set.mem_iUnion.mp hx
    rw [orderNerveCharacteristicMap_openCell] at hx
    obtain ⟨z, _, hz⟩ := hx
    let t := orderNerveSimplexSubtype A s.val.val s.property
    refine ⟨orderNerveRealizationSimplex A t z, ?_⟩
    have ht : (nerveMap (show Monotone Subtype.val from
        fun _ _ h => h).functor).app _ t = s.val.val := by
      exact CategoryTheory.Functor.ext fun _ => rfl
    have he := congrArg (fun k => k z)
      (orderNerveRealizationSimplex_natural Subtype.val
        (fun _ _ h => h) t)
    erw [ht] at he
    exact he.trans hz

end

section

open CategoryTheory Simplicial Topology

/-- A lifted simplex realizes to the original simplex under subtype inclusion. -/
theorem orderNerveRealizationSimplex_subtype {P : Type} [PartialOrder P] (A : Set P)
    {n : SimplexCategory} s
    hs (z : SimplexCategory.toTop.obj n) :
    orderNerveRealizationMap Subtype.val (fun _ _ h => h)
      (orderNerveRealizationSimplex A (orderNerveSimplexSubtype A s hs) z) =
      orderNerveRealizationSimplex P s z := by
  have ht : (nerveMap (show Monotone (Subtype.val : A → P) from
      fun _ _ h => h).functor).app _ (orderNerveSimplexSubtype A s hs) = s := rfl
  have he := congrArg (fun k => k z)
    (orderNerveRealizationSimplex_natural Subtype.val
      (fun _ _ h => h) (orderNerveSimplexSubtype A s hs))
  assumption

/-- Induced-subposet realization inclusions are closed maps in the actual CW topology. -/
theorem orderNerveRealizationSubtype_isClosedMap {P : Type} [PartialOrder P] (A : Set P) :
    IsClosedMap (orderNerveRealizationMap (Subtype.val : A → P) fun _ _ h => h) := by
  intro B hB
  let f := orderNerveRealizationMap (Subtype.val : A → P) fun _ _ h => h
  apply (CWComplex.closed (orderNerveRealizationSubcomplex P A)
    (f '' B) ?_).mpr
  · intro n j
    change IsClosed (f '' B ∩ orderNerveCharacteristicMap j.val '' Metric.closedBall 0 1)
    erw [orderNerveCharacteristicMap_closedCell]
    haveI : CompactSpace (SimplexCategory.toTop.obj (SimplexCategory.mk n)) :=
      inferInstanceAs (CompactSpace (ULift (Convexity.StdSimplex ℝ (Fin (n + 1)))))
    let t := orderNerveSimplexSubtype A j.val.val j.property
    have he : f '' B ∩ Set.range (orderNerveRealizationSimplex P j.val.val) =
        orderNerveRealizationSimplex P j.val.val ''
          (orderNerveRealizationSimplex A t ⁻¹' B) := by
      ext x
      constructor
      · rintro ⟨⟨y, hy, hxy⟩, ⟨z, hzx⟩⟩
        refine ⟨z, ?_, hzx⟩
        have hz : f (orderNerveRealizationSimplex A t z) = f y := by
          erw [orderNerveRealizationSimplex_subtype]
          exact hzx.trans hxy.symm
        change orderNerveRealizationSimplex A t z ∈ B
        erw [orderNerveRealizationMap_injective (Subtype.val : A → P)
          (fun _ _ h => h) Subtype.val_injective hz]
        exact hy
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨orderNerveRealizationSimplex A t z, hz,
          orderNerveRealizationSimplex_subtype A j.val.val j.property z⟩, ⟨z, rfl⟩⟩
    erw [he]
    exact ((hB.preimage (orderNerveRealizationSimplex A t).hom.continuous).isCompact.image
      (orderNerveRealizationSimplex P j.val.val).hom.continuous).isClosed
  · rintro x ⟨y, _, rfl⟩
    have h := orderNerveRealizationMap_mem_subcomplex Subtype.val
      (fun _ _ h => h) y
    simpa only [Subtype.range_coe_subtype, Set.setOf_mem_eq, f] using h

/-- The actual realization inclusion of an induced subposet is a closed embedding. -/
theorem orderNerveRealizationSubtype_isClosedEmbedding {P : Type} [PartialOrder P]
    (A : Set P) :
    IsClosedEmbedding (orderNerveRealizationMap (Subtype.val : A → P) fun _ _ h => h) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap
    (orderNerveRealizationMap Subtype.val fun _ _ h => h).hom.continuous
    (orderNerveRealizationMap_injective Subtype.val
      (fun _ _ h => h) Subtype.val_injective)
    (orderNerveRealizationSubtype_isClosedMap A)

/-- The induced-subposet realization is homeomorphic to the genuine supported CW carrier. -/
def orderNerveRealizationSubtypeHomeomorph {P : Type} [PartialOrder P]
    (A : Set P) : orderNerveRealization A ≃ₜ
      (orderNerveRealizationSubcomplex P A : Set (orderNerveRealization P)) :=
  (orderNerveRealizationSubtype_isClosedEmbedding A).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (orderNerveRealizationSubtype_range A))

/-- The carrier homeomorphism is the actual realized inclusion on points. -/
theorem orderNerveRealizationSubtypeHomeomorph_coe {P : Type} [PartialOrder P]
    A x :
    (orderNerveRealizationSubtypeHomeomorph A x).val =
      orderNerveRealizationMap (Subtype.val : A → P) (fun _ _ h => h) x := rfl

variable {P : Type} [PartialOrder P] {J : Type} (A : J → Set P)

/-! A family of induced subposets containing every simplex realizes as
an actual quotient cover, even for infinitely many pieces. This is a
weak-topology assertion, not a finite closed-cover argument. -/

def orderNervePieceMap j : C(orderNerveRealization (A j), orderNerveRealization P) :=
  ⟨orderNerveRealizationMap Subtype.val fun _ _ h => h,
    (orderNerveRealizationMap Subtype.val fun _ _ h => h).hom.continuous⟩

def orderNervePieceQuotient : C((Σ j, orderNerveRealization (A j)), orderNerveRealization P) :=
  ⟨fun x => orderNervePieceMap A x.1 x.2,
    continuous_sigma fun j => (orderNervePieceMap A j).continuous⟩

variable (hc : ∀ (n : SimplexCategory) (s : (nerve P).obj (Opposite.op n)),
  ∃ j, ∀ i, s.obj i ∈ A j)

section

include hc

theorem orderNervePieceQuotient_surjective : Function.Surjective (orderNervePieceQuotient A) := by
  intro x
  obtain ⟨n, s, z, rfl⟩ := orderNerveRealizationSimplex_jointly_surjective P x
  obtain ⟨j, hj⟩ := hc n s
  exact ⟨⟨j, orderNerveRealizationSimplex (A j) (orderNerveSimplexSubtype (A j) s hj) z⟩,
    orderNerveRealizationSimplex_subtype (A j) s hj z⟩

theorem orderNervePieceQuotient_isQuotientMap : IsQuotientMap (orderNervePieceQuotient A) := by
  apply isQuotientMap_iff_isClosed.mpr
  refine ⟨orderNervePieceQuotient_surjective A hc, ?_⟩
  intro T
  constructor
  · exact fun hT => hT.preimage (orderNervePieceQuotient A).continuous
  · intro hT
    apply (orderNerveRealization_isClosed_iff P T).mpr
    intro n s
    obtain ⟨j, hj⟩ := hc n s
    have hjT := (isClosed_sigma_iff.mp hT) j
    have hz := hjT.preimage
      (orderNerveRealizationSimplex (A j) (orderNerveSimplexSubtype (A j) s hj)).hom.continuous
    convert hz using 1
    ext z
    exact iff_of_eq (congrArg (fun x => x ∈ T)
      (orderNerveRealizationSimplex_subtype (A j) s hj z).symm)

end

theorem orderNerveRealizationSupported_inter B C :
    orderNerveRealizationSupported P (B ∩ C) =
      orderNerveRealizationSupported P B ∩ orderNerveRealizationSupported P C := by
  ext x
  constructor
  · intro h
    exact ⟨fun p hp => h p fun hpc => hp hpc.1,
      fun p hp => h p fun hpc => hp hpc.2⟩
  · rintro ⟨hB, hC⟩ p hp
    by_cases hb : p ∈ B
    · aesop
    · exact hB p hb

theorem orderNerveRealizationSubtype_preimage_supported (B C : Set P) :
    (orderNerveRealizationMap Subtype.val fun _ _ h => h) ⁻¹'
        orderNerveRealizationSupported P C =
      orderNerveRealizationSupported B {b | b.val ∈ C} := by
  ext x
  constructor
  · intro hx b hb
    have h := hx b.val hb
    simp_all [orderNerveRealizationCoordinates_map_injective]
  · intro hx p hp
    by_cases hb : p ∈ B
    · have h := hx ⟨p, hb⟩ hp
      exact (orderNerveRealizationCoordinates_map_injective
        Subtype.val (fun _ _ h => h) Subtype.val_injective x ⟨p, hb⟩).trans h
    · exact orderNerveRealizationCoordinates_map_outside
        Subtype.val (fun _ _ h => h) x p (by
          simpa)

end

section

open CategoryTheory Simplicial
open scoped unitInterval

/-- Compact parameter families are continuous on a realization exactly when they
are continuous on each of its simplices. -/
theorem orderNerveRealization_continuous_prod_iff P [PartialOrder P]
    {T X : Type*} [TopologicalSpace T] [LocallyCompactSpace T] [TopologicalSpace X]
    (f : T × orderNerveRealization P → X) :
    Continuous f ↔ ∀ n s,
      Continuous fun p : T × SimplexCategory.toTop.obj n =>
        f (p.1, orderNerveRealizationSimplex P s p.2) := by
  constructor
  · intro h n s
    exact h.comp (continuous_fst.prodMk
      ((orderNerveRealizationSimplex P s).hom.continuous.comp continuous_snd))
  · intro h
    have ht : ∀ x, Continuous fun t : T => f (t, x) := by
      intro x
      obtain ⟨n, s, z, rfl⟩ := orderNerveRealizationSimplex_jointly_surjective P x
      exact (h n s).comp (continuous_id.prodMk continuous_const)
    let g : orderNerveRealization P → C(T, X) := fun x => ⟨_, ht x⟩
    have hg : Continuous g := by
      apply (orderNerveRealization_continuous_iff P g).mpr
      intro n s
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact (h n s).comp continuous_swap
    exact (ContinuousMap.continuous_uncurry_of_continuous ⟨g, hg⟩).comp continuous_swap

/-- Adjoining a vertex comparable with every vertex of a simplex gives a larger
simplex, together with a simplex operator containing the original one. -/
theorem orderNerveSimplex_extend_vertex {P : Type} [PartialOrder P]
    {n : SimplexCategory} s v
    (hv : ∀ i, s.obj i ≤ v ∨ v ≤ s.obj i) :
    ∃ (m : SimplexCategory) (u : (nerve P).obj (Opposite.op m))
      (a : n ⟶ m) (j : Fin (m.len + 1)),
      (nerve P).map a.op u = s ∧ u.obj j = v := by
  let A := insert v (Set.range s.obj)
  have hA : IsChain (· ≤ ·) A := by
    intro x hx y hy _
    rcases hx with rfl | ⟨i, rfl⟩
    · rcases hy with rfl | ⟨j, rfl⟩
      · exact Or.inl le_rfl
      · exact (hv j).symm
    · rcases hy with rfl | ⟨j, rfl⟩
      · exact hv i
      · rcases le_total i j with h | h
        · exact Or.inl (leOfHom (s.map (homOfLE h)))
        · exact Or.inr (leOfHom (s.map (homOfLE h)))
  letI := (Set.finite_range s.obj |>.insert v).fintype
  letI : LinearOrder A :=
    { Subtype.partialOrder _ with
      le_total := fun x y => hA.total x.property y.property
      toDecidableLE := Subtype.decidableLE
      toDecidableLT := Subtype.decidableLT
      toDecidableEq := Subtype.instDecidableEq }
  let av : A := ⟨v, Set.mem_insert v _⟩
  letI : Nonempty A := ⟨av⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (Fintype.card_pos (α := A)))
  let e := (Fintype.orderIsoFinOfCardEq A hk).symm
  let u :=
    (show Monotone fun i : Fin (k + 1) => (e.symm i).val from
      fun _ _ h => e.symm.monotone h).functor
  let a := SimplexCategory.mkHom
    ⟨fun i => e ⟨s.obj i, Set.mem_insert_of_mem _ ⟨i, rfl⟩⟩,
      fun _ _ h => e.monotone (leOfHom (s.map (homOfLE h)))⟩
  refine ⟨⦋k⦌, u, a, e av, ?_, ?_⟩
  · exact CategoryTheory.Functor.ext fun i =>
      congrArg Subtype.val (e.symm_apply_apply
        ⟨s.obj i, Set.mem_insert_of_mem _ ⟨i, rfl⟩⟩)
  · exact congrArg Subtype.val (e.symm_apply_apply av)

/-- Straight-line interpolation inside a topological simplex. -/
def topologicalSimplexBlend {n : SimplexCategory}
    (t : I) (z w : SimplexCategory.toTop.obj n) : SimplexCategory.toTop.obj n :=
  ULift.up ((TopologicalSingular.simplexCoordinates n.len).symm
    ⟨(1 - (t : ℝ)) • (TopologicalSingular.simplexCoordinates n.len z.down).val +
      (t : ℝ) • (TopologicalSingular.simplexCoordinates n.len w.down).val,
      convex_stdSimplex ℝ _ (TopologicalSingular.simplexCoordinates n.len z.down).property
        (TopologicalSingular.simplexCoordinates n.len w.down).property
        (sub_nonneg.mpr t.property.2) t.property.1 (by ring)⟩)

theorem topologicalSimplexBlend_continuous {n : SimplexCategory} :
    Continuous fun p : I × (SimplexCategory.toTop.obj n × SimplexCategory.toTop.obj n) =>
      topologicalSimplexBlend p.1 p.2.1 p.2.2 := by
  unfold topologicalSimplexBlend
  fun_prop

theorem orderNerveAffineSimplex_blend {P : Type} [PartialOrder P] (v : P → ℝ)
    {n : SimplexCategory} s
    t (z w : SimplexCategory.toTop.obj n) :
    orderNerveAffineSimplex v s (topologicalSimplexBlend t z w) =
      (1 - t) * orderNerveAffineSimplex v s z +
        t * orderNerveAffineSimplex v s w := by
  simp only [orderNerveAffineSimplex, ContinuousMap.coe_mk, topologicalSimplexBlend,
    TopologicalSingular.simplexCoordinates_symm_weights_apply,
    TopologicalSingular.simplexCoordinates_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]

/-- The affine interpolation formula in global coordinates. -/
theorem orderNerveRealizationCoordinates_blend {P : Type} [PartialOrder P]
    {n : SimplexCategory} s
    t (z w : SimplexCategory.toTop.obj n) p :
    orderNerveRealizationCoordinates P
        (orderNerveRealizationSimplex P s (topologicalSimplexBlend t z w)) p =
      (1 - t) * orderNerveRealizationCoordinates P
        (orderNerveRealizationSimplex P s z) p +
      t * orderNerveRealizationCoordinates P
        (orderNerveRealizationSimplex P s w) p := by
  have h z := congrArg (fun k => k z)
    (orderNerveAffineRealization_simplex (fun q => if q = p then 1 else 0) s)
  change ∀ z, orderNerveAffineRealization (fun q => if q = p then 1 else 0)
    (orderNerveRealizationSimplex P s z) =
    orderNerveAffineSimplex (fun q => if q = p then 1 else 0) s z at h
  change orderNerveAffineRealization _ (orderNerveRealizationSimplex P s _) =
    (1 - t) * orderNerveAffineRealization _ (orderNerveRealizationSimplex P s z) +
    t * orderNerveAffineRealization _ (orderNerveRealizationSimplex P s w)
  rw [h, h, h, orderNerveAffineSimplex_blend]

/-- A vertex comparable with the whole poset can be joined affinely to every
realization point, with a uniquely prescribed global coordinate vector. -/
theorem orderNerveRealization_cone_exists {P : Type} [PartialOrder P]
    v (hv : ∀ p, p ≤ v ∨ v ≤ p) (t : I) x :
    ∃ y : orderNerveRealization P, ∀ p,
      orderNerveRealizationCoordinates P y p =
        (1 - t) * orderNerveRealizationCoordinates P x p +
        t * (if v = p then 1 else 0) := by
  obtain ⟨n, s, z, rfl⟩ := orderNerveRealizationSimplex_jointly_surjective P x
  obtain ⟨m, u, a, j, hs, hj⟩ := orderNerveSimplex_extend_vertex s v fun i => hv (s.obj i)
  obtain ⟨w, hw⟩ := orderNerveRealizationVertex_mem_simplex u j
  rw [hj] at hw
  have hz := congrArg (fun k => k z) (orderNerveRealizationSimplex_operator P a u)
  change orderNerveRealizationSimplex P u (SimplexCategory.toTop.map a z) =
    orderNerveRealizationSimplex P ((nerve P).map a.op u) z at hz
  rw [hs] at hz
  refine ⟨orderNerveRealizationSimplex P u
    (topologicalSimplexBlend t (SimplexCategory.toTop.map a z) w), fun p => ?_⟩
  rw [orderNerveRealizationCoordinates_blend, hz, hw,
    orderNerveRealizationCoordinates_vertex]

/-- The affine cone towards a universally comparable vertex. -/
def orderNerveRealizationCone {P : Type} [PartialOrder P]
    (v : P) (hv : ∀ p, p ≤ v ∨ v ≤ p) t (x : orderNerveRealization P) := (orderNerveRealization_cone_exists v hv t x).choose

theorem orderNerveRealizationCone_coordinates {P : Type} [PartialOrder P]
    v hv t x p :
    orderNerveRealizationCoordinates P (orderNerveRealizationCone v hv t x) p =
      (1 - t) * orderNerveRealizationCoordinates P x p +
      t * (if v = p then 1 else 0) :=
  (orderNerveRealization_cone_exists v hv t x).choose_spec p

/-- The affine cone is jointly continuous in the weak CW topology, without any
local finiteness hypothesis on the poset. -/
theorem orderNerveRealizationCone_continuous {P : Type} [PartialOrder P]
    v hv :
    Continuous (fun tx : I × orderNerveRealization P =>
      orderNerveRealizationCone v hv tx.1 tx.2) := by
  apply (orderNerveRealization_continuous_prod_iff P _).mpr
  intro n s
  obtain ⟨m, u, a, j, hs, hj⟩ := orderNerveSimplex_extend_vertex s v (fun i => hv (s.obj i))
  obtain ⟨w, hw⟩ := orderNerveRealizationVertex_mem_simplex u j
  rw [hj] at hw
  have hz z := congrArg (fun k => k z)
    (orderNerveRealizationSimplex_operator P a u)
  have he : (fun tx : I × SimplexCategory.toTop.obj n =>
      orderNerveRealizationCone v hv tx.1 (orderNerveRealizationSimplex P s tx.2)) =
      (fun tx => orderNerveRealizationSimplex P u
        (topologicalSimplexBlend tx.1 (SimplexCategory.toTop.map a tx.2) w)) := by
    funext tx
    apply orderNerveRealizationCoordinates_injective P
    funext p
    rw [orderNerveRealizationCone_coordinates, orderNerveRealizationCoordinates_blend, hw,
      orderNerveRealizationCoordinates_vertex]
    have hz' := hz tx.2
    change orderNerveRealizationSimplex P u (SimplexCategory.toTop.map a tx.2) =
      orderNerveRealizationSimplex P ((nerve P).map a.op u) tx.2 at hz'
    rw [hs] at hz'
    rw [hz']
  rw [he]
  exact (orderNerveRealizationSimplex P u).hom.continuous.comp
    (topologicalSimplexBlend_continuous.comp
      (continuous_fst.prodMk (((SimplexCategory.toTop.map a).hom.continuous.comp
        continuous_snd).prodMk continuous_const)))

@[simp] theorem orderNerveRealizationCone_zero {P : Type} [PartialOrder P]
    (v : P) hv x :
    orderNerveRealizationCone v hv 0 x = x := by
  apply orderNerveRealizationCoordinates_injective P
  funext p
  simp [orderNerveRealizationCone_coordinates]

@[simp] theorem orderNerveRealizationCone_one {P : Type} [PartialOrder P]
    (v : P) hv x :
    orderNerveRealizationCone v hv 1 x = orderNerveRealizationVertex v := by
  apply orderNerveRealizationCoordinates_injective P
  funext p
  simp [orderNerveRealizationCone_coordinates, orderNerveRealizationCoordinates_vertex]

/-- A poset with a universally comparable vertex has contractible realization. -/
theorem orderNerveRealization_contractible_of_comparable {P : Type} [PartialOrder P]
    (v : P) (hv : ∀ p, p ≤ v ∨ v ≤ p) : ContractibleSpace (orderNerveRealization P) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨orderNerveRealizationVertex v, ⟨?_⟩⟩
  exact
    { toFun := fun tx => orderNerveRealizationCone v hv tx.1 tx.2
      continuous_toFun := orderNerveRealizationCone_continuous v hv
      map_zero_left := fun x => orderNerveRealizationCone_zero v hv x
      map_one_left := fun x => orderNerveRealizationCone_one v hv x }

end

section

open scoped unitInterval

section

open Set Topology
open CategoryTheory Simplicial
variable {P : Type} [PartialOrder P]

/-! Explicit affine paths along actual realization edges, with exact
barycentric coordinates and injectivity. -/

def affineEdgeSimplex {a b : P} (h : a ≤ b) := ComposableArrows.mk₁ (homOfLE h)

def affineEdgeEndpoint {a b : P} (h : a ≤ b) i :=
  Classical.choose (orderNerveRealizationVertex_mem_simplex (affineEdgeSimplex h) i)

theorem affineEdgeEndpoint_spec {a b : P} (h : a ≤ b) i :
    orderNerveRealizationSimplex P (affineEdgeSimplex h) (affineEdgeEndpoint h i) =
      orderNerveRealizationVertex ((affineEdgeSimplex h).obj i) :=
  Classical.choose_spec (orderNerveRealizationVertex_mem_simplex (affineEdgeSimplex h) i)

def orderNerveAffineEdgePath {a b : P} (h : a ≤ b) :
    Path (orderNerveRealizationVertex a) (orderNerveRealizationVertex b) where
  toFun t := orderNerveRealizationSimplex P (affineEdgeSimplex h)
    (topologicalSimplexBlend t (affineEdgeEndpoint h 0) (affineEdgeEndpoint h 1))
  continuous_toFun := (orderNerveRealizationSimplex P (affineEdgeSimplex h)).hom.continuous.comp
    (topologicalSimplexBlend_continuous.comp (continuous_id.prodMk
      (continuous_const.prodMk continuous_const)))
  source' := by
    apply orderNerveRealizationCoordinates_injective P
    funext p
    rw [orderNerveRealizationCoordinates_blend, affineEdgeEndpoint_spec, affineEdgeEndpoint_spec]
    simp
    rfl
  target' := by
    apply orderNerveRealizationCoordinates_injective P
    funext p
    rw [orderNerveRealizationCoordinates_blend, affineEdgeEndpoint_spec, affineEdgeEndpoint_spec]
    simp
    rfl

theorem orderNerveAffineEdgePath_coordinates {a b : P} (h : a ≤ b) t p :
    orderNerveRealizationCoordinates P (orderNerveAffineEdgePath h t) p =
      (1 - t) * (if a = p then 1 else 0) + t * (if b = p then 1 else 0) := by
  erw [orderNerveRealizationCoordinates_blend, affineEdgeEndpoint_spec, affineEdgeEndpoint_spec]
  simp only [orderNerveRealizationCoordinates_vertex]
  rfl

def orderNerveComparablePath {a b : P} (h : a ≤ b ∨ b ≤ a) :=
  if hab : a ≤ b then orderNerveAffineEdgePath hab
  else (orderNerveAffineEdgePath (h.resolve_left hab)).symm

theorem orderNerveComparablePath_coordinates {a b : P} (h : a ≤ b ∨ b ≤ a) t p :
    orderNerveRealizationCoordinates P (orderNerveComparablePath h t) p =
      (1 - t) * (if a = p then 1 else 0) + t * (if b = p then 1 else 0) := by
  by_cases hab : a ≤ b
  · simpa only [orderNerveComparablePath, dif_pos hab] using orderNerveAffineEdgePath_coordinates hab t p
  · simp only [orderNerveComparablePath, dif_neg hab, Path.symm_apply, Function.comp_apply,
      orderNerveAffineEdgePath_coordinates, unitInterval.coe_symm_eq]
    ring

theorem orderNerveAffineRealization_vertex v (p : P) :
    orderNerveAffineRealization v (orderNerveRealizationVertex p) = v p := by
  have h := congrArg (fun k => k default)
    (orderNerveAffineRealization_simplex v (ComposableArrows.mk₀ p))
  change orderNerveAffineRealization v (orderNerveRealizationVertex p) =
    orderNerveAffineSimplex.{0} v (ComposableArrows.mk₀ p) default at h
  simp_all [orderNerveAffineSimplex]

theorem orderNerveAffineEdgePath_affine v {a b : P}
    (h : a ≤ b) t :
    orderNerveAffineRealization v (orderNerveAffineEdgePath h t) =
      (1 - t) * v a + t * v b := by
  have hs z := congrArg (fun k => k z)
    (orderNerveAffineRealization_simplex v (affineEdgeSimplex h))
  change ∀ z, orderNerveAffineRealization v
    (orderNerveRealizationSimplex P (affineEdgeSimplex h) z) =
      orderNerveAffineSimplex v (affineEdgeSimplex h) z at hs
  erw [hs, orderNerveAffineSimplex_blend, ← hs, ← hs,
    affineEdgeEndpoint_spec, affineEdgeEndpoint_spec,
    orderNerveAffineRealization_vertex, orderNerveAffineRealization_vertex]
  rfl

theorem orderNerveComparablePath_affine v {a b : P}
    (h : a ≤ b ∨ b ≤ a) t :
    orderNerveAffineRealization v (orderNerveComparablePath h t) =
      (1 - t) * v a + t * v b := by
  grind [orderNerveComparablePath, Path.symm_apply, orderNerveAffineEdgePath_affine, unitInterval.coe_symm_eq]

/-- Collapsing vertices is allowed: the affine path formula is natural for
every monotone map, including the actual letter-reading map. -/
theorem orderNerveComparablePath_natural {Q : Type} [PartialOrder Q]
    (f : P → Q) hf {a b : P} (h : a ≤ b ∨ b ≤ a)
    (h' : f a ≤ f b ∨ f b ≤ f a) t :
    orderNerveRealizationMap f hf (orderNerveComparablePath h t) =
      orderNerveComparablePath h' t := by
  apply orderNerveRealizationCoordinates_injective Q
  funext q
  change orderNerveAffineRealization (fun z => if z = q then 1 else 0)
    (orderNerveRealizationMap f hf (orderNerveComparablePath h t)) = _
  rw [orderNerveAffineRealization_natural, orderNerveComparablePath_affine,
    orderNerveComparablePath_coordinates]
  rfl

theorem orderNerveComparablePath_injective {a b : P} (h : a ≤ b ∨ b ≤ a) (hne : a ≠ b) :
    Function.Injective (orderNerveComparablePath h) := by
  intro s t hst
  have hcoord := congrArg (fun x => orderNerveRealizationCoordinates P x b) hst
  simp only [orderNerveComparablePath_coordinates, if_neg hne, ite_true,
    mul_zero, mul_one, zero_add] at hcoord
  exact Subtype.ext hcoord

theorem orderNerveComparablePath_of_support [Fintype P] {a b : P}
    (h : a ≤ b ∨ b ≤ a) (hne : a ≠ b) x
    (hx : ∀ p, p ≠ a → p ≠ b → orderNerveRealizationCoordinates P x p = 0) :
    ∃ t : I, orderNerveComparablePath h t = x := by
  let c := orderNerveRealizationCoordinates P x
  have hsum : c a + c b = 1 := by
    calc
      c a + c b = ∑ p ∈ ({a, b}), c p := by simp [hne]
      _ = ∑ p : P, c p := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro p _ hp
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        exact hx p hp.1 hp.2
      _ = 1 := orderNerveRealizationCoordinates_sum x
  have ha := orderNerveRealizationCoordinates_nonneg x a
  have hb := orderNerveRealizationCoordinates_nonneg x b
  let t : I := ⟨c b, hb, by linarith⟩
  refine ⟨t, ?_⟩
  apply orderNerveRealizationCoordinates_injective P
  funext p
  rw [orderNerveComparablePath_coordinates]
  by_cases hpa : p = a
  · subst p
    simp only [ite_true, if_neg hne.symm, mul_one, mul_zero, add_zero]
    change 1 - c b = c a
    linarith
  · by_cases hpb : p = b
    · subst p
      simp only [if_neg hne, ite_true, mul_zero, mul_one, zero_add]
      rfl
    · rw [if_neg (Ne.symm hpa), if_neg (Ne.symm hpb), hx p hpa hpb]
      ring

end

variable (P : Type) [PartialOrder P]

/-! The actual realization of `WithTop P` is the radial cone on the actual
realization of `P`. The equal-fiber statement records the collapsed radius-zero
face exactly; no abstract cone-realization comparison is assumed. -/

def orderNerveConeBase :=
  (orderNerveRealizationMap (fun p : P => (p : WithTop P)) WithTop.coe_mono).hom

def orderNerveRadialCone : C(I × orderNerveRealization P,
    orderNerveRealization (WithTop P)) where
  toFun rx := orderNerveRealizationCone ⊤
    (fun _ => Or.inl le_top) (unitInterval.symm rx.1) (orderNerveConeBase P rx.2)
  continuous_toFun := (orderNerveRealizationCone_continuous
    ⊤ fun _ => Or.inl le_top).comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        ((orderNerveConeBase P).continuous.comp continuous_snd))

@[simp] theorem orderNerveConeBase_coordinate x (p : P) :
    orderNerveRealizationCoordinates (WithTop P) (orderNerveConeBase P x) p =
      orderNerveRealizationCoordinates P x p :=
  orderNerveRealizationCoordinates_map_injective _ WithTop.coe_mono
    WithTop.coe_injective x p

@[simp] theorem orderNerveConeBase_top x :
    orderNerveRealizationCoordinates (WithTop P) (orderNerveConeBase P x) ⊤ = 0 :=
  orderNerveRealizationCoordinates_map_outside _ WithTop.coe_mono x ⊤
    (by simp)

@[simp] theorem orderNerveRadialCone_top r x :
    orderNerveRealizationCoordinates (WithTop P) (orderNerveRadialCone P (r, x)) ⊤ =
      1 - r := by
  simp [orderNerveRadialCone, orderNerveRealizationCone_coordinates]

@[simp] theorem orderNerveRadialCone_coordinate r x
    (p : P) :
    orderNerveRealizationCoordinates (WithTop P) (orderNerveRadialCone P (r, x)) p =
      r * orderNerveRealizationCoordinates P x p := by
  simp [orderNerveRadialCone, orderNerveRealizationCone_coordinates]

@[simp] theorem orderNerveRadialCone_zero x :
    orderNerveRadialCone P (0, x) = orderNerveRealizationVertex ⊤ := by
  simp [orderNerveRadialCone]

@[simp] theorem orderNerveRadialCone_one x :
    orderNerveRadialCone P (1, x) = orderNerveConeBase P x := by
  simp [orderNerveRadialCone]

theorem orderNerveRadialCone_eq_iff a b :
    orderNerveRadialCone P a = orderNerveRadialCone P b ↔
      a.1 = b.1 ∧ (a.1 = 0 ∨ a.2 = b.2) := by
  constructor
  · intro h
    have ht := (orderNerveRadialCone_top P a.1 a.2).symm.trans
      ((congrArg (fun z => orderNerveRealizationCoordinates (WithTop P) z ⊤) h).trans
        (orderNerveRadialCone_top P b.1 b.2))
    have hr : a.1 = b.1 := Subtype.ext (by linarith)
    refine ⟨hr, ?_⟩
    by_cases hz : a.1 = 0
    · exact Or.inl hz
    · right
      apply orderNerveRealizationCoordinates_injective P
      funext p
      have hp := (orderNerveRadialCone_coordinate P a.1 a.2 p).symm.trans
        ((congrArg (fun z => orderNerveRealizationCoordinates (WithTop P) z p) h).trans
          (orderNerveRadialCone_coordinate P b.1 b.2 p))
      simp_all
  · aesop

theorem orderNerveRadialCone_surjective [Fintype P] [Nonempty P] :
    Function.Surjective (orderNerveRadialCone P) := by
  intro x
  let c := orderNerveRealizationCoordinates (WithTop P) x
  have hc p := orderNerveRealizationCoordinates_nonneg x p
  have hsum : c ⊤ + ∑ p : P, c p = 1 := by
    have hs := orderNerveRealizationCoordinates_sum x
    change (∑ p : Option P, c p) = 1 at hs
    erw [Fintype.sum_option] at hs
    exact hs
  have hsnonneg : 0 ≤ ∑ p : P, c p := Finset.sum_nonneg fun p _ => hc p
  let r : I := ⟨1 - c ⊤, by constructor <;> linarith [hc ⊤]⟩
  have hsumr : ∑ p : P, c p = r := by linarith
  by_cases hr : r = 0
  · let p₀ : P := Classical.choice inferInstance
    refine ⟨(0, orderNerveRealizationVertex p₀), ?_⟩
    erw [orderNerveRadialCone_zero]
    apply orderNerveRealizationCoordinates_injective (WithTop P)
    funext p
    induction p using WithTop.recTopCoe with
    | top =>
        have hz := congrArg (fun t : I => (t : ℝ)) hr
        dsimp [r] at hz
        simp only [orderNerveRealizationCoordinates_vertex, ite_true]
        change 1 = c ⊤
        linarith
    | coe p =>
        have hp :=
          Finset.single_le_sum (f := fun q : P => c (q : WithTop P))
            (fun q _ => hc q) (Finset.mem_univ p)
        erw [hsumr, hr] at hp
        simp only [Set.Icc.coe_zero] at hp
        simp only [orderNerveRealizationCoordinates_vertex, WithTop.top_ne_coe, ite_false]
        exact (le_antisymm hp (hc p)).symm
  · have hrpos := lt_of_le_of_ne r.property.1
      fun hz => hr (Subtype.ext hz.symm)
    let d : P → ℝ := fun p => c p / r
    have hd : ∀ p, 0 ≤ d p := fun p => div_nonneg (hc p) r.property.1
    have hdsum : ∑ p, d p = 1 := by
      dsimp [d]
      erw [← Finset.sum_div, hsumr, div_self (ne_of_gt hrpos)]
    have hdchain : IsChain (· ≤ ·) {p | 0 < d p} := by
      intro p hp q hq hpq
      have hp' := (div_pos_iff_of_pos_right hrpos).mp hp
      have hq' := (div_pos_iff_of_pos_right hrpos).mp hq
      have h := orderNerveRealizationCoordinates_support_chain x hp' hq'
        fun he => hpq (WithTop.coe_injective he)
      exact h.elim (fun h => Or.inl (WithTop.coe_le_coe.mp h))
        fun h => Or.inr (WithTop.coe_le_coe.mp h)
    obtain ⟨y, hy⟩ := orderNerveRealizationCoordinates_exists d hd hdsum hdchain
    refine ⟨(r, y), ?_⟩
    apply orderNerveRealizationCoordinates_injective (WithTop P)
    funext p
    induction p using WithTop.recTopCoe with
    | top =>
        erw [orderNerveRadialCone_top]
        change 1 - (1 - c ⊤) = c ⊤
        ring
    | coe p =>
        erw [orderNerveRadialCone_coordinate, hy]
        change r * (c p / r) = c p
        field_simp [ne_of_gt]

end

open CategoryTheory Simplicial Topology

/-- Vertices comparable with a chosen vertex; their induced nerve is its closed star. -/
def orderNerveVertexStar (P : Type) [PartialOrder P] (v : P) :=
  {a | a ≤ v ∨ v ≤ a}

/-- Identity vertex maps induce identity maps of the actual realization. -/
theorem orderNerveRealizationMap_id P [PartialOrder P]
    (x : orderNerveRealization P) : orderNerveRealizationMap id monotone_id x = x := by
  change SSet.toTop.map (𝟙 (nerve P)) x = x
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- Every order isomorphism induces a homeomorphism of the actual realizations. -/
def orderNerveRealizationOrderIso {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) : orderNerveRealization P ≃ₜ orderNerveRealization Q where
  toFun := orderNerveRealizationMap e e.monotone
  invFun := orderNerveRealizationMap e.symm e.symm.monotone
  left_inv x := by
    rw [orderNerveRealizationMap_comp]
    have he : (e.symm ∘ e) = id := by
      funext p <;> simp_all
    simp_all [orderNerveRealizationMap_id]
  right_inv x := by
    rw [orderNerveRealizationMap_comp]
    have he : (e ∘ e.symm) = id := by
      funext q <;> simp_all
    simp_all [orderNerveRealizationMap_id]
  continuous_toFun := (orderNerveRealizationMap e e.monotone).hom.continuous
  continuous_invFun := (orderNerveRealizationMap e.symm e.symm.monotone).hom.continuous

end FiniteChains.Comb

namespace FiniteChains.Comb.IsPosetCover

open CategoryTheory Simplicial Topology
variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {f : P → Q}

/-- A poset covering reflects order among vertices comparable with one fixed vertex. -/
theorem le_of_le_vertexStar (hf : IsPosetCover f) {a b v : P}
    (ha : a ∈ orderNerveVertexStar P v) (hb : b ∈ orderNerveVertexStar P v)
    (h : f a ≤ f b) : a ≤ b := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact hf.le_of_le_below ha hb h
  · exact ha.trans hb
  · have hea := le_antisymm (h.trans (hf.mono hb)) (hf.mono ha)
    have heb := le_antisymm (hf.mono hb) ((hf.mono ha).trans h)
    have hia := hf.up_inj ha (le_refl v) hea
    have hib := hf.down_inj hb (le_refl v) heb
    simp_all
  · exact hf.le_of_le_above ha hb h

/-- The covering projection restricts to the comparable-vertex star. -/
def vertexStarMap (hf : IsPosetCover f) v :
    orderNerveVertexStar P v → orderNerveVertexStar Q (f v) :=
  fun a => ⟨f a.val, a.property.elim (fun h => Or.inl (hf.mono h))
    fun h => Or.inr (hf.mono h)⟩

/-- Restricted star projections are bijective, by unique upper and lower interval lifts. -/
theorem vertexStarMap_bijective (hf : IsPosetCover f) v :
    Function.Bijective (hf.vertexStarMap v) := by
  constructor
  · intro a b h
    have he := congrArg Subtype.val h
    exact le_antisymm (hf.le_of_le_vertexStar a.property b.property he.le) (hf.le_of_le_vertexStar b.property a.property he.symm.le)
  · intro q
    rcases q.property with hq | hq
    · obtain ⟨a, ⟨hav, hfa⟩, _⟩ := hf.down v q.val hq
      exact ⟨⟨a, Or.inl hav⟩, Subtype.ext hfa⟩
    · obtain ⟨a, ⟨hva, hfa⟩, _⟩ := hf.up v q.val hq
      exact ⟨⟨a, Or.inr hva⟩, Subtype.ext hfa⟩

/-- The actual comparable-vertex stars of a poset cover are order isomorphic. -/
def vertexStarOrderIso (hf : IsPosetCover f) v :
    orderNerveVertexStar P v ≃o orderNerveVertexStar Q (f v) where
  toEquiv := Equiv.ofBijective (hf.vertexStarMap v) (hf.vertexStarMap_bijective v)
  map_rel_iff' := by
    intro a b
    exact ⟨fun h => hf.le_of_le_vertexStar a.property b.property h, fun h => hf.mono h⟩

/-- The closed vertex stars have genuinely homeomorphic actual realizations. -/
def vertexStarRealizationHomeomorph (hf : IsPosetCover f) v :=
  orderNerveRealizationOrderIso (hf.vertexStarOrderIso v)

end FiniteChains.Comb.IsPosetCover

namespace FiniteChains.Comb

section

open CategoryTheory Simplicial Topology

/-- The actual open vertex star, defined by positivity of its global coordinate. -/
def orderNerveRealizationOpenStar P [PartialOrder P] (v : P) :
    Set (orderNerveRealization P) := {x | 0 < orderNerveRealizationCoordinates P x v}

/-- Coordinate positivity defines an open subset of the actual realization. -/
theorem orderNerveRealizationOpenStar_isOpen P [PartialOrder P] v :
    IsOpen (orderNerveRealizationOpenStar P v) := isOpen_Ioi.preimage ((continuous_apply v).comp
    (orderNerveRealizationCoordinates P).continuous)

/-- On simplex interiors, open-star membership is exactly vertex membership. -/
theorem orderNerveRealizationSimplex_mem_openStar_iff {P : Type} [PartialOrder P]
    {n : SimplexCategory} s
    (z : SimplexCategory.toTop.obj n) (hz : ∀ i, 0 < z.down.weights i) v :
    orderNerveRealizationSimplex P s z ∈ orderNerveRealizationOpenStar P v ↔
      v ∈ Set.range s.obj := by
  have he := congrArg (fun k => k z)
    (orderNerveAffineRealization_simplex (fun p => if p = v then 1 else 0) s)
  change orderNerveRealizationCoordinates P (orderNerveRealizationSimplex P s z) v =
    orderNerveAffineSimplex (fun p => if p = v then 1 else 0) s z at he
  change 0 < orderNerveRealizationCoordinates P (orderNerveRealizationSimplex P s z) v ↔ _
  rw [he]
  exact orderNerveAffineSimplex_indicator_pos_iff s z hz v

/-- Actual open vertex stars cover the whole realization. -/
theorem orderNerveRealizationOpenStar_cover P [PartialOrder P]
    x : ∃ v, x ∈ orderNerveRealizationOpenStar P v := by
  obtain ⟨n, s, z, hz, he⟩ := orderNerveRealization_interior_cover P x
  refine ⟨s.val.obj 0, ?_⟩
  rw [← he]
  exact (orderNerveRealizationSimplex_mem_openStar_iff s.val z hz _).mpr ⟨0, rfl⟩

/-- Every point of an open star lies in the genuine comparable-vertex CW carrier. -/
theorem orderNerveRealizationOpenStar_subset_subcomplex {P : Type} [PartialOrder P]
    v : orderNerveRealizationOpenStar P v ⊆
      (orderNerveRealizationSubcomplex P (orderNerveVertexStar P v)) := by
  intro x hx
  obtain ⟨n, s, z, hz, he⟩ := orderNerveRealization_interior_cover P x
  rw [← he] at hx ⊢
  obtain ⟨i, hi⟩ := (orderNerveRealizationSimplex_mem_openStar_iff s.val z hz v).mp hx
  apply orderNerveRealizationSimplex_supported (orderNerveVertexStar P v) s.val _ ⟨z, rfl⟩
  intro j
  rcases le_total j i with h | h
  · exact Or.inl (hi ▸ leOfHom (s.val.map (homOfLE h)))
  · exact Or.inr (hi ▸ leOfHom (s.val.map (homOfLE h)))

/-- Open stars over distinct lifts of one vertex are disjoint. -/
theorem IsPosetCover.realizationOpenStar_disjoint {P Q : Type}
    [PartialOrder P] [PartialOrder Q] {f : P → Q} (hf : IsPosetCover f)
    {a b : P} (hab : a ≠ b) (he : f a = f b) :
    Disjoint (orderNerveRealizationOpenStar P a) (orderNerveRealizationOpenStar P b) := by
  apply Set.disjoint_left.mpr
  intro x hxa hxb
  obtain ⟨n, s, z, hz, hx⟩ := orderNerveRealization_interior_cover P x
  rw [← hx] at hxa hxb
  obtain ⟨i, hi⟩ := (orderNerveRealizationSimplex_mem_openStar_iff s.val z hz a).mp hxa
  obtain ⟨j, hj⟩ := (orderNerveRealizationSimplex_mem_openStar_iff s.val z hz b).mp hxb
  have hij : f (s.val.obj i) = f (s.val.obj j) := by simp_all
  rcases le_total i j with h | h
  · have hs := hf.up_inj (le_refl (s.val.obj i))
      (leOfHom (s.val.map (homOfLE h))) hij
    simp_all
  · have hs := hf.up_inj (le_refl (s.val.obj j))
      (leOfHom (s.val.map (homOfLE h))) hij.symm
    simp_all

/-- The preimage of an open star is exactly the union of stars at its lifted vertices. -/
theorem orderNerveRealizationMap_mem_openStar_iff {P Q : Type}
    [PartialOrder P] [PartialOrder Q] f hf
    x q :
    orderNerveRealizationMap f hf x ∈ orderNerveRealizationOpenStar Q q ↔
      ∃ p : P, f p = q ∧ x ∈ orderNerveRealizationOpenStar P p := by
  obtain ⟨n, s, z, hz, hx⟩ := orderNerveRealization_interior_cover P x
  rw [← hx]
  have hn := congrArg (fun k => k z) (orderNerveRealizationSimplex_natural f hf s.val)
  erw [hn, orderNerveRealizationSimplex_mem_openStar_iff _ z hz]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨s.val.obj i, hi, ?_⟩
    exact (orderNerveRealizationSimplex_mem_openStar_iff s.val z hz _).mpr ⟨i, rfl⟩
  · rintro ⟨p, hp, hxp⟩
    obtain ⟨i, hi⟩ := (orderNerveRealizationSimplex_mem_openStar_iff s.val z hz p).mp hxp
    exact ⟨i, (congrArg f hi).trans hp⟩

end

section

open CategoryTheory Simplicial

/-- The vertices with positive coordinates at a realization point form a
finite chain. This remains true in an infinite, non-locally-finite realization. -/
theorem orderNerveRealization_activeVertices_finite_chain {P : Type} [PartialOrder P]
    x :
    {v | x ∈ orderNerveRealizationOpenStar P v}.Finite ∧
      IsChain (· ≤ ·) {v | x ∈ orderNerveRealizationOpenStar P v} := by
  obtain ⟨n, s, z, hz, he⟩ := orderNerveRealization_interior_cover P x
  have hs : {v | x ∈ orderNerveRealizationOpenStar P v} = Set.range s.val.obj := by
    ext v
    rw [← he]
    exact orderNerveRealizationSimplex_mem_openStar_iff s.val z hz v
  rw [hs]
  refine ⟨Set.finite_range s.val.obj, ?_⟩
  rintro p ⟨i, rfl⟩ q ⟨j, rfl⟩ _
  rcases le_total i j with hij | hij
  · exact Or.inl (leOfHom (s.val.map (homOfLE hij)))
  · exact Or.inr (leOfHom (s.val.map (homOfLE hij)))

/-- All open vertex stars that contain the entire singular simplex. -/
def orderNerveSingularStarIndices {P : Type} [PartialOrder P] {n : ℕ}
    (σ : TopologicalSingular.Simplex (orderNerveRealization P) n) :=
  {v | ∀ z, σ z ∈ orderNerveRealizationOpenStar P v}

theorem orderNerveSingularStarIndices_chain {P : Type} [PartialOrder P] {n : ℕ}
    (σ : TopologicalSingular.Simplex (orderNerveRealization P) n) :
    IsChain (· ≤ ·) (orderNerveSingularStarIndices σ) :=
  (orderNerveRealization_activeVertices_finite_chain (σ (stdSimplex.vertex 0))).2.mono
    fun _ h => h (stdSimplex.vertex 0)

/-- Every star containing a simplex also contains each of its faces. -/
theorem orderNerveSingularStarIndices_face {P : Type} [PartialOrder P] {n : ℕ}
    (σ : TopologicalSingular.Simplex (orderNerveRealization P) (n + 1))
    i :
    orderNerveSingularStarIndices σ ⊆
      orderNerveSingularStarIndices (TopologicalSingular.face i σ) := fun v hv z => hv _

/-- The common closed-star subposet of every star containing a singular simplex.
Taking all such stars makes this carrier monotone under passage to faces. -/
def orderNerveSingularCarrier {P : Type} [PartialOrder P] {n : ℕ}
    (σ : TopologicalSingular.Simplex (orderNerveRealization P) n) :=
  {p | ∀ v ∈ orderNerveSingularStarIndices σ, p ≤ v ∨ v ≤ p}

theorem orderNerveSingularCarrier_face {P : Type} [PartialOrder P] {n : ℕ}
    (σ : TopologicalSingular.Simplex (orderNerveRealization P) (n + 1))
    i :
    orderNerveSingularCarrier (TopologicalSingular.face i σ) ⊆ orderNerveSingularCarrier σ := fun p hp v hv => hp v (orderNerveSingularStarIndices_face σ i hv)

theorem orderNerveSingularStarIndices_subset_carrier {P : Type} [PartialOrder P] {n : ℕ}
    (σ : TopologicalSingular.Simplex (orderNerveRealization P) n) :
    orderNerveSingularStarIndices σ ⊆ orderNerveSingularCarrier σ := fun p hp v hv => (orderNerveSingularStarIndices_chain σ).total hp hv

/-- The whole singular simplex lies in its genuine supported CW carrier. -/
theorem orderNerveSingularSimplex_mem_carrier {P : Type} [PartialOrder P] {n : ℕ}
    σ
    (z : TopologicalSingular.Domain n) :
    σ z ∈ (orderNerveRealizationSubcomplex P (orderNerveSingularCarrier σ)) := by
  intro p hp
  by_contra he
  apply hp
  intro v hv
  by_contra hcomp
  exact he (orderNerveRealizationOpenStar_subset_subcomplex v (hv z) p hcomp)

/-- The carrier of a star-small simplex has a universally comparable vertex,
so its order realization is contractible. -/
theorem orderNerveSingularCarrier_realization_contractible {P : Type} [PartialOrder P] {n : ℕ}
    (σ : TopologicalSingular.Simplex (orderNerveRealization P) n)
    (hσ : (orderNerveSingularStarIndices σ).Nonempty) :
    ContractibleSpace (orderNerveRealization (orderNerveSingularCarrier σ)) := by
  obtain ⟨v, hv⟩ := hσ
  let a : orderNerveSingularCarrier σ :=
    ⟨v, orderNerveSingularStarIndices_subset_carrier σ hv⟩
  exact orderNerveRealization_contractible_of_comparable a fun p => p.property v hv

theorem orderNerveSingularCarrier_subcomplex_contractible {P : Type} [PartialOrder P] {n : ℕ}
    (σ : TopologicalSingular.Simplex (orderNerveRealization P) n)
    (hσ : (orderNerveSingularStarIndices σ).Nonempty) :
    ContractibleSpace (orderNerveRealizationSubcomplex P (orderNerveSingularCarrier σ)) := by
  letI := orderNerveSingularCarrier_realization_contractible σ hσ
  exact (orderNerveRealizationSubtypeHomeomorph (orderNerveSingularCarrier σ)).symm.contractibleSpace

end

open CategoryTheory in
/-- Closed vertex-star carriers are contractible in the actual CW topology. -/
theorem orderNerveRealization_closedStar_contractible {P : Type} [PartialOrder P] v :
    ContractibleSpace (orderNerveRealizationSubcomplex P (orderNerveVertexStar P v)) := by
  let a : orderNerveVertexStar P v := ⟨v, Or.inl le_rfl⟩
  letI := orderNerveRealization_contractible_of_comparable a fun p => p.property
  exact (orderNerveRealizationSubtypeHomeomorph (orderNerveVertexStar P v)).symm.contractibleSpace

section

open CategoryTheory Simplicial

/-- Paths lying in a simply connected subspace are homotopic in the ambient
space, with their endpoints fixed. -/
theorem paths_homotopic_of_range_subset {X : Type} [TopologicalSpace X]
    {A : Set X} (hA : IsSimplyConnected A) {a b : X} (p q : Path a b)
    (hp : Set.range p ⊆ A) (hq : Set.range q ⊆ A) : p.Homotopic q := by
  letI : SimplyConnectedSpace A := hA
  have ha := hp p.source_mem_range
  have hb := hp p.target_mem_range
  let p' : Path (⟨a, ha⟩ : A) ⟨b, hb⟩ :=
    { toFun := fun t => ⟨p t, hp ⟨t, rfl⟩⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  let q' : Path (⟨a, ha⟩ : A) ⟨b, hb⟩ :=
    { toFun := fun t => ⟨q t, hq ⟨t, rfl⟩⟩
      continuous_toFun := q.continuous.subtype_mk _
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  exact (SimplyConnectedSpace.paths_homotopic p' q').map
    ⟨Subtype.val, continuous_subtype_val⟩

/-- Two vertices of a canonical simplex can be joined inside that simplex. -/
theorem orderNerveRealizationSimplex_exists_path {P : Type} [PartialOrder P]
    {n : SimplexCategory} s
    (i j : Fin (n.len + 1)) :
    ∃ p : Path (orderNerveRealizationVertex (s.obj i))
        (orderNerveRealizationVertex (s.obj j)),
      Set.range p ⊆ Set.range (orderNerveRealizationSimplex P s) := by
  obtain ⟨z, hz⟩ := orderNerveRealizationVertex_mem_simplex s i
  obtain ⟨w, hw⟩ := orderNerveRealizationVertex_mem_simplex s j
  let p := (PathConnectedSpace.joined z w).somePath.map
    (orderNerveRealizationSimplex P s).hom.continuous
  refine ⟨p.cast hz.symm hw.symm, ?_⟩
  rintro x ⟨t, rfl⟩
  exact ⟨(PathConnectedSpace.joined z w).somePath t, rfl⟩

/-- A realized comparable edge, chosen inside its canonical one-simplex. -/
def orderNerveRealizationEdgePath {P : Type} [PartialOrder P]
    {a b : P} (h : a ≤ b) :=
  (orderNerveRealizationSimplex_exists_path (ComposableArrows.mk₁ (homOfLE h))
    0 1).choose

theorem orderNerveRealizationEdgePath_range {P : Type} [PartialOrder P]
    {a b : P} (h : a ≤ b) :
    Set.range (orderNerveRealizationEdgePath h) ⊆
      Set.range (orderNerveRealizationSimplex P (ComposableArrows.mk₁ (homOfLE h))) :=
  (orderNerveRealizationSimplex_exists_path (ComposableArrows.mk₁ (homOfLE h))
    0 1).choose_spec

/-- A comparable edge stays in any closed vertex star containing its endpoints. -/
theorem orderNerveRealizationEdgePath_supported {P : Type} [PartialOrder P]
    {a b : P} (h : a ≤ b) v (ha : a ≤ v ∨ v ≤ a) (hb : b ≤ v ∨ v ≤ b) :
    Set.range (orderNerveRealizationEdgePath h) ⊆
      (orderNerveRealizationSubcomplex P (orderNerveVertexStar P v)) := by
  apply (orderNerveRealizationEdgePath_range h).trans
  apply orderNerveRealizationSimplex_supported (orderNerveVertexStar P v)
  intro i
  fin_cases i
  · exact ha
  · exact hb

theorem orderNerveRealizationVertex_mem_closedStar {P : Type} [PartialOrder P]
    {p v : P} (hp : p ≤ v ∨ v ≤ p) :
    orderNerveRealizationVertex p ∈
      (orderNerveRealizationSubcomplex P (orderNerveVertexStar P v)) := by
  intro q hq
  by_cases he : p = q
  · subst q
    exact (hq hp).elim
  · simp_all [orderNerveRealizationCoordinates_vertex]

/-- The degenerate edge represents the identity path class. -/
theorem orderNerveRealizationEdgePath_refl {P : Type} [PartialOrder P] (a : P) :
    (orderNerveRealizationEdgePath (le_refl a)).Homotopic
      (Path.refl (orderNerveRealizationVertex a)) := by
  letI := orderNerveRealization_closedStar_contractible a
  apply paths_homotopic_of_range_subset
    (A := (orderNerveRealizationSubcomplex P (orderNerveVertexStar P a) :
      Set (orderNerveRealization P))) (by
        change SimplyConnectedSpace _
        infer_instance)
  · exact orderNerveRealizationEdgePath_supported le_rfl a (Or.inl le_rfl) (Or.inl le_rfl)
  · simpa using orderNerveRealizationVertex_mem_closedStar (Or.inl le_rfl)

/-- A chain of three vertices gives the actual topological triangle relation. -/
theorem orderNerveRealizationEdgePath_trans {P : Type} [PartialOrder P]
    {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    (orderNerveRealizationEdgePath (hab.trans hbc)).Homotopic
      ((orderNerveRealizationEdgePath hab).trans (orderNerveRealizationEdgePath hbc)) := by
  letI := orderNerveRealization_closedStar_contractible b
  apply paths_homotopic_of_range_subset
    (A := (orderNerveRealizationSubcomplex P (orderNerveVertexStar P b) :
      Set (orderNerveRealization P))) (by
        change SimplyConnectedSpace _
        infer_instance)
  · exact orderNerveRealizationEdgePath_supported _ b (Or.inl hab) (Or.inr hbc)
  · rw [Path.trans_range]
    exact Set.union_subset
      (orderNerveRealizationEdgePath_supported hab b (Or.inl hab) (Or.inl le_rfl))
      (orderNerveRealizationEdgePath_supported hbc b (Or.inl le_rfl) (Or.inr hbc))

/-- Comparable vertices and their canonical edge paths form a functor to the
actual topological fundamental groupoid of the realization. -/
def orderNerveRealizationFundamentalFunctor P [PartialOrder P] :
    P ⥤ FundamentalGroupoid (orderNerveRealization P) where
  obj p := FundamentalGroupoid.mk (orderNerveRealizationVertex p)
  map h := Path.Homotopic.Quotient.mk (orderNerveRealizationEdgePath (leOfHom h))
  map_id a := Quotient.sound (orderNerveRealizationEdgePath_refl a)
  map_comp f g := Quotient.sound (orderNerveRealizationEdgePath_trans (leOfHom f) (leOfHom g))

/-- A combinatorially connected simply connected poset admits topological path
classes to its vertices which commute with every realized comparable edge. -/
theorem orderNerveRealization_exists_vertex_coherence P [PartialOrder P]
    a (hconn : IsConnected (orderCx P)) (hsc : SimplyConnected (orderCx P)) :
    ∃ k : ∀ p : P, FundamentalGroupoid.mk (orderNerveRealizationVertex a) ⟶
        FundamentalGroupoid.mk (orderNerveRealizationVertex p),
      ∀ {p q : P} h,
        k p ≫ Path.Homotopic.Quotient.mk (orderNerveRealizationEdgePath h) = k q := by
  letI : Nonempty P := ⟨a⟩
  letI := orderNerveRealization_pathConnectedSpace P hconn
  let F := orderNerveRealizationFundamentalFunctor P
  let d := fun p =>
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath
      (orderNerveRealizationVertex a) (orderNerveRealizationVertex p))
  obtain ⟨k, hk⟩ := orderFunctor_exists_coherent_arrows F a d hconn hsc
  exact ⟨k, fun {p q} h => hk (homOfLE h)⟩

/-- Each point has a radial path from a supporting vertex. The radial path
stays inside every closed star whose corresponding open star contains the point. -/
theorem orderNerveRealization_exists_radial {P : Type} [PartialOrder P]
    x :
    ∃ (p : P) (r : Path (orderNerveRealizationVertex p) x),
      ∀ v : P, x ∈ orderNerveRealizationOpenStar P v →
        (p ≤ v ∨ v ≤ p) ∧
        Set.range r ⊆ (orderNerveRealizationSubcomplex P (orderNerveVertexStar P v)) := by
  obtain ⟨n, s, z, hz, hx⟩ := orderNerveRealization_interior_cover P x
  obtain ⟨w, hw⟩ := orderNerveRealizationVertex_mem_simplex s.val 0
  let r₀ := (PathConnectedSpace.joined w z).somePath.map
    (orderNerveRealizationSimplex P s.val).hom.continuous
  let r := r₀.cast hw.symm hx.symm
  refine ⟨s.val.obj 0, r, ?_⟩
  intro v hv
  rw [← hx] at hv
  obtain ⟨j, hj⟩ := (orderNerveRealizationSimplex_mem_openStar_iff s.val z hz v).mp hv
  have hall : ∀ i, s.val.obj i ≤ v ∨ v ≤ s.val.obj i := by
    intro i
    rcases le_total i j with h | h
    · exact Or.inl (hj ▸ leOfHom (s.val.map (homOfLE h)))
    · exact Or.inr (hj ▸ leOfHom (s.val.map (homOfLE h)))
  refine ⟨hall 0, ?_⟩
  have hr : Set.range r ⊆ Set.range (orderNerveRealizationSimplex P s.val) := by
    rintro y ⟨t, rfl⟩
    exact ⟨(PathConnectedSpace.joined w z).somePath t, rfl⟩
  exact hr.trans (orderNerveRealizationSimplex_supported (orderNerveVertexStar P v) s.val hall)

end

open CategoryTheory Simplicial Topology in
/-- Viewing a subset inside a containing carrier preserves its actual subspace topology. -/
def orderNerveNestedCarrierHomeomorph {X : Type} [TopologicalSpace X]
    (S C : Set X) (h : S ⊆ C) : S ≃ₜ {x : C // x.val ∈ S} where
  toFun x := ⟨⟨x.val, h x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

end FiniteChains.Comb

namespace FiniteChains.Comb.IsPosetCover

open CategoryTheory Simplicial Topology
variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {f : P → Q}

/-- The actual supported closed-star carriers are homeomorphic under a poset cover. -/
def vertexStarCarrierHomeomorph (hf : IsPosetCover f) v :=
  (orderNerveRealizationSubtypeHomeomorph (orderNerveVertexStar P v)).symm.trans
    ((hf.vertexStarRealizationHomeomorph v).trans
      (orderNerveRealizationSubtypeHomeomorph (orderNerveVertexStar Q (f v))))

/-- The closed-star carrier homeomorphism agrees with the actual realized projection. -/
theorem vertexStarCarrierHomeomorph_coe (hf : IsPosetCover f) v
    x :
    (hf.vertexStarCarrierHomeomorph v x).val = orderNerveRealizationMap f hf.mono x.val := by
  obtain ⟨y, rfl⟩ := (orderNerveRealizationSubtypeHomeomorph
    (orderNerveVertexStar P v)).surjective x
  change (orderNerveRealizationSubtypeHomeomorph (orderNerveVertexStar Q (f v))
    (hf.vertexStarRealizationHomeomorph v
      ((orderNerveRealizationSubtypeHomeomorph (orderNerveVertexStar P v)).symm
        (orderNerveRealizationSubtypeHomeomorph (orderNerveVertexStar P v) y)))).val = _
  erw [Homeomorph.symm_apply_apply, orderNerveRealizationSubtypeHomeomorph_coe,
    orderNerveRealizationSubtypeHomeomorph_coe]
  change orderNerveRealizationMap Subtype.val
      (fun _ _ h => h) (orderNerveRealizationMap (hf.vertexStarMap v) _ y) =
    orderNerveRealizationMap f hf.mono
      (orderNerveRealizationMap Subtype.val
        (fun _ _ h => h) y)
  erw [orderNerveRealizationMap_comp, orderNerveRealizationMap_comp]
  rfl

/-- On a lifted closed star, the center coordinate is preserved by the projection. -/
theorem vertexStarCarrier_coordinate (hf : IsPosetCover f) v
    (x : (orderNerveRealizationSubcomplex P (orderNerveVertexStar P v))) :
    orderNerveRealizationCoordinates Q (orderNerveRealizationMap f hf.mono x.val) (f v) =
      orderNerveRealizationCoordinates P x.val v := by
  obtain ⟨y, rfl⟩ := (orderNerveRealizationSubtypeHomeomorph
    (orderNerveVertexStar P v)).surjective x
  erw [orderNerveRealizationSubtypeHomeomorph_coe]
  change orderNerveAffineRealization (fun q => if q = f v then 1 else 0)
    (orderNerveRealizationMap f hf.mono
      (orderNerveRealizationMap Subtype.val (fun _ _ h => h) y)) =
    orderNerveAffineRealization (fun p => if p = v then 1 else 0)
      (orderNerveRealizationMap Subtype.val (fun _ _ h => h) y)
  erw [orderNerveAffineRealization_natural, orderNerveAffineRealization_natural,
    orderNerveAffineRealization_natural]
  have hv : (((fun q => if q = f v then 1 else 0) ∘ f) ∘
      (Subtype.val : orderNerveVertexStar P v → P)) =
      ((fun p => if p = v then (1 : ℝ) else 0) ∘ Subtype.val) := by
    funext p
    have he : f p.val = f v ↔ p.val = v := by
      constructor
      · intro h
        rcases p.property with hp | hp
        · exact hf.down_inj hp (le_refl v) h
        · exact hf.up_inj hp (le_refl v) h
      · simp_all
    simp_all
  erw [hv]

/-- Each lifted open star is genuinely homeomorphic to its target open star. -/
def vertexOpenStarHomeomorph (hf : IsPosetCover f) v :=
  (orderNerveNestedCarrierHomeomorph _ _
    (orderNerveRealizationOpenStar_subset_subcomplex v)).trans
    (((hf.vertexStarCarrierHomeomorph v).subtype (by
        intro x
        change (0 < orderNerveRealizationCoordinates P x.val v) ↔
          (0 < orderNerveRealizationCoordinates Q
            (hf.vertexStarCarrierHomeomorph v x).val (f v))
        erw [hf.vertexStarCarrierHomeomorph_coe, hf.vertexStarCarrier_coordinate])).trans
      (orderNerveNestedCarrierHomeomorph _ _
        (orderNerveRealizationOpenStar_subset_subcomplex (f v))).symm)

/-- The open-sheet homeomorphism is the actual realized projection. -/
theorem vertexOpenStarHomeomorph_coe (hf : IsPosetCover f) v
    x :
    (hf.vertexOpenStarHomeomorph v x).val = orderNerveRealizationMap f hf.mono x.val := hf.vertexStarCarrierHomeomorph_coe v
    ⟨x.val, orderNerveRealizationOpenStar_subset_subcomplex v x.property⟩

end FiniteChains.Comb.IsPosetCover

namespace FiniteChains.Comb

section

open CategoryTheory Simplicial Topology
variable {P : Type} [PartialOrder P]

/-! Connectedness of the actual realization reflects combinatorial
connectedness. -/

def orderReach (a : P) : Set P :=
  {b | ∃ p, IsPath (orderCx P).src (orderCx P).tgt p a b}

theorem orderReach_le_iff a {b c : P} (h : b ≤ c) :
    b ∈ orderReach a ↔ c ∈ orderReach a := by
  let e : (orderCx P).E := ⟨(b, c), h⟩
  constructor
  · rintro ⟨p, hp⟩
    have hs : IsPath (orderCx P).src (orderCx P).tgt [(e, true)] b c := ⟨rfl, rfl⟩
    exact ⟨p ++ [(e, true)], hp.append hs⟩
  · rintro ⟨p, hp⟩
    have hs : IsPath (orderCx P).src (orderCx P).tgt [(e, false)] c b := ⟨rfl, rfl⟩
    exact ⟨p ++ [(e, false)], hp.append hs⟩

theorem orderNerveRealizationSubcomplex_isClosed A :
    IsClosed (orderNerveRealizationSubcomplex P A : Set (orderNerveRealization P)) := by
  simpa [orderNerveRealizationSubtype_range] using (orderNerveRealizationSubtype_isClosedEmbedding A).isClosed_range

theorem orderReach_realization_compl a :
    (orderNerveRealizationSubcomplex P (orderReach a) : Set (orderNerveRealization P))ᶜ =
      orderNerveRealizationSubcomplex P (orderReach a)ᶜ := by
  let A := orderReach a
  have hcover : ∀ x : orderNerveRealization P,
      x ∈ orderNerveRealizationSubcomplex P A ∨
        x ∈ orderNerveRealizationSubcomplex P Aᶜ := by
    intro x
    obtain ⟨n, s, z, rfl⟩ := orderNerveRealizationSimplex_jointly_surjective P x
    have hm := fun i =>
      orderReach_le_iff a (leOfHom (s.map (homOfLE (Fin.zero_le i))))
    by_cases h : s.obj 0 ∈ A
    · exact Or.inl (orderNerveRealizationSimplex_supported A s
        (fun i => (hm i).mp h) ⟨z, rfl⟩)
    · exact Or.inr (orderNerveRealizationSimplex_supported Aᶜ s
        (fun i hi => h ((hm i).mpr hi)) ⟨z, rfl⟩)
  have hdisjoint : ∀ x : orderNerveRealization P,
      x ∈ orderNerveRealizationSubcomplex P A →
      x ∈ orderNerveRealizationSubcomplex P Aᶜ → False := by
    intro x hx hy
    obtain ⟨v, hv⟩ := orderNerveRealizationOpenStar_cover P x
    have hzero : orderNerveRealizationCoordinates P x v = 0 := by
      by_cases h : v ∈ A
      · exact hy v (by simpa using h)
      · exact hx v h
    change 0 < orderNerveRealizationCoordinates P x v at hv
    rw [hzero] at hv
    exact lt_irrefl _ hv
  ext x
  constructor
  · intro hx
    exact (hcover x).resolve_left hx
  · intro hx hy
    exact hdisjoint x hy hx

theorem orderCx_isConnected_of_realization [PreconnectedSpace (orderNerveRealization P)] :
    IsConnected (orderCx P) := by
  intro a b
  change P at a b
  let A := orderNerveRealizationSubcomplex P (orderReach a)
  have ha :=
    (orderNerveRealizationVertex_mem_subcomplex (orderReach a) a).mpr ⟨[], rfl⟩
  have hopen : IsOpen (A : Set (orderNerveRealization P)) := by
    apply isClosed_compl_iff.mp
    rw [orderReach_realization_compl]
    exact orderNerveRealizationSubcomplex_isClosed _
  have hall :=
    (show IsClopen (A : Set (orderNerveRealization P)) from
      ⟨orderNerveRealizationSubcomplex_isClosed _, hopen⟩).eq_univ ⟨_, ha⟩
  have hb : orderNerveRealizationVertex b ∈ (A : Set (orderNerveRealization P)) := by
    rw [hall]
    exact Set.mem_univ _
  exact (orderNerveRealizationVertex_mem_subcomplex (orderReach a) b).mp hb

end

/-- The lower of a vertex and a fixed comparable center. -/
def orderComparableLower {P : Type*} [PartialOrder P] (v p : P) :=
  if p ≤ v then p else v

theorem orderComparableLower_monotone {P : Type*} [PartialOrder P] (v : P) :
    Monotone (orderComparableLower v) := by
  intro a b hab
  grind [orderComparableLower]

theorem orderComparableLower_le_center {P : Type*} [PartialOrder P] (v p : P) :
    orderComparableLower v p ≤ v := by
  grind [orderComparableLower]

theorem orderComparableLower_le_self {P : Type*} [PartialOrder P] v
    (hv : ∀ p, p ≤ v ∨ v ≤ p) (p : P) : orderComparableLower v p ≤ p := by
  grind [orderComparableLower]

/-- A universally comparable vertex gives explicit augmented nerve fillings
in every degree via the already proved prism contraction. -/
theorem orderNerve_cycle_bounds_of_comparable {P : Type*} [PartialOrder P]
    (v : P) (hv : ∀ p, p ≤ v ∨ v ≤ p)
    {c : Nerve.Ch P} (hc : c ∈ Nerve.Inc P) (hcycle : Nerve.bdry c = 0) :
    ∃ b ∈ Nerve.Inc P, Nerve.bdry b = c :=
  Nerve.exists_bdry_eq_of_cycle (orderComparableLower v) v
    (orderComparableLower_monotone v) (orderComparableLower_le_self v hv)
    (orderComparableLower_le_center v) hc hcycle

/-- The carrier used for a small singular simplex is also acyclic on the
combinatorial side. Both exactness statements are proved independently. -/
theorem orderNerveSingularCarrier_nerve_acyclic {P : Type} [PartialOrder P] {n : ℕ}
    (σ : TopologicalSingular.Simplex (orderNerveRealization P) n)
    (hσ : (orderNerveSingularStarIndices σ).Nonempty) :
    Nerve.AcyclicIn (orderNerveSingularCarrier σ) := by
  obtain ⟨v, hv⟩ := hσ
  have hv' := orderNerveSingularStarIndices_subset_carrier σ hv
  apply Nerve.acyclicIn_of_subtype (orderNerveSingularCarrier σ) ⟨v, hv'⟩
  intro c hc hcycle
  exact orderNerve_cycle_bounds_of_comparable
    ⟨v, hv'⟩ (fun p => p.property v hv) hc hcycle

section

open CategoryTheory Simplicial
open scoped unitInterval
variable {P Q : Type} [PartialOrder P] [PartialOrder Q] (f : P → Q) (hf : Monotone f) (g : P → Q)
  (hg : Monotone g) (hc : ∀ p q, p ≤ q ∨ q ≤ p → f p ≤ g q ∨ g q ≤ f p)
include hc

/-- Cross-comparability gives a common target simplex for both actual maps
on each source simplex. This is stronger than pointwise comparison. -/
theorem orderNerveSimplex_common_maps {n : SimplexCategory}
    s :
    ∃ (m : SimplexCategory) (u : (nerve Q).obj (Opposite.op m))
      (a b : n ⟶ m),
      (∀ z, orderNerveRealizationSimplex Q u (SimplexCategory.toTop.map a z) =
        orderNerveRealizationMap f hf (orderNerveRealizationSimplex P s z)) ∧
      (∀ z, orderNerveRealizationSimplex Q u (SimplexCategory.toTop.map b z) =
        orderNerveRealizationMap g hg (orderNerveRealizationSimplex P s z)) := by
  have hcross : ∀ i j, f (s.obj i) ≤ g (s.obj j) ∨ g (s.obj j) ≤ f (s.obj i) := by
    intro i j
    apply hc
    rcases le_total i j with h | h
    · exact Or.inl (leOfHom (s.map (homOfLE h)))
    · exact Or.inr (leOfHom (s.map (homOfLE h)))
  obtain ⟨m, u, a, b, ha, hb⟩ := orderNerveSimplex_common
    ((nerveMap hf.functor).app _ s) ((nerveMap hg.functor).app _ s) hcross
  refine ⟨m, u, a, b, ?_, ?_⟩
  · intro z
    have h := congrArg (fun k => k z) (orderNerveRealizationSimplex_operator Q a u)
    erw [ha] at h
    have hn := congrArg (fun k => k z) (orderNerveRealizationSimplex_natural f hf s)
    exact h.trans hn.symm
  · intro z
    have h := congrArg (fun k => k z) (orderNerveRealizationSimplex_operator Q b u)
    erw [hb] at h
    have hn := congrArg (fun k => k z) (orderNerveRealizationSimplex_natural g hg s)
    exact h.trans hn.symm

theorem orderNerveRealization_blend_exists (t : I) x :
    ∃ y : orderNerveRealization Q, ∀ q,
      orderNerveRealizationCoordinates Q y q =
        (1 - t) * orderNerveRealizationCoordinates Q (orderNerveRealizationMap f hf x) q +
        t * orderNerveRealizationCoordinates Q (orderNerveRealizationMap g hg x) q := by
  obtain ⟨n, s, z, rfl⟩ := orderNerveRealizationSimplex_jointly_surjective P x
  obtain ⟨m, u, a, b, ha, hb⟩ := orderNerveSimplex_common_maps f hf g hg hc s
  refine ⟨orderNerveRealizationSimplex Q u
    (topologicalSimplexBlend t (SimplexCategory.toTop.map a z) (SimplexCategory.toTop.map b z)),
    fun q => ?_⟩
  rw [orderNerveRealizationCoordinates_blend, ha, hb]

/-- The unique affine interpolation, defined in global barycentric coordinates. -/
def orderNerveRealizationBlend t x := (orderNerveRealization_blend_exists f hf g hg hc t x).choose

theorem orderNerveRealizationBlend_coordinates t x q :
    orderNerveRealizationCoordinates Q (orderNerveRealizationBlend f hf g hg hc t x) q =
      (1 - t) * orderNerveRealizationCoordinates Q (orderNerveRealizationMap f hf x) q +
      t * orderNerveRealizationCoordinates Q (orderNerveRealizationMap g hg x) q :=
  (orderNerveRealization_blend_exists f hf g hg hc t x).choose_spec q

/-- Joint continuity holds in the actual weak CW topology, including infinite posets. -/
theorem orderNerveRealizationBlend_continuous :
    Continuous fun tx : I × orderNerveRealization P =>
      orderNerveRealizationBlend f hf g hg hc tx.1 tx.2 := by
  apply (orderNerveRealization_continuous_prod_iff P _).mpr
  intro n s
  obtain ⟨m, u, a, b, ha, hb⟩ := orderNerveSimplex_common_maps f hf g hg hc s
  have he : (fun tx : I × SimplexCategory.toTop.obj n =>
      orderNerveRealizationBlend f hf g hg hc tx.1 (orderNerveRealizationSimplex P s tx.2)) =
      (fun tx => orderNerveRealizationSimplex Q u
        (topologicalSimplexBlend tx.1 (SimplexCategory.toTop.map a tx.2)
          (SimplexCategory.toTop.map b tx.2))) := by
    funext tx
    apply orderNerveRealizationCoordinates_injective Q
    funext q
    rw [orderNerveRealizationBlend_coordinates, orderNerveRealizationCoordinates_blend, ha, hb]
  rw [he]
  exact (orderNerveRealizationSimplex Q u).hom.continuous.comp
    (topologicalSimplexBlend_continuous.comp
      (continuous_fst.prodMk
        (((SimplexCategory.toTop.map a).hom.continuous.comp continuous_snd).prodMk
          ((SimplexCategory.toTop.map b).hom.continuous.comp continuous_snd))))

@[simp] theorem orderNerveRealizationBlend_zero x :
    orderNerveRealizationBlend f hf g hg hc 0 x = orderNerveRealizationMap f hf x := by
  apply orderNerveRealizationCoordinates_injective Q
  funext q
  simp [orderNerveRealizationBlend_coordinates]

@[simp] theorem orderNerveRealizationBlend_one x :
    orderNerveRealizationBlend f hf g hg hc 1 x = orderNerveRealizationMap g hg x := by
  apply orderNerveRealizationCoordinates_injective Q
  funext q
  simp [orderNerveRealizationBlend_coordinates]

/-- A concrete topological homotopy between maps with cross-comparable images. -/
def orderNerveRealizationContiguousHomotopy :
    ContinuousMap.Homotopy
      ⟨orderNerveRealizationMap f hf, (orderNerveRealizationMap f hf).hom.continuous⟩
      ⟨orderNerveRealizationMap g hg, (orderNerveRealizationMap g hg).hom.continuous⟩ where
  toFun tx := orderNerveRealizationBlend f hf g hg hc tx.1 tx.2
  continuous_toFun := orderNerveRealizationBlend_continuous f hf g hg hc
  map_zero_left := orderNerveRealizationBlend_zero f hf g hg hc
  map_one_left := orderNerveRealizationBlend_one f hf g hg hc

end

/-! Actual topological coverings obtained from the already constructed open-star sheets. -/

open Topology in
theorem open_iff_of_sheet {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X] (f : C(E, X))
    {U : Set E} {V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (e : U ≃ₜ V) (he : ∀ z : U, (e z).val = f z.val)
    {W : Set X} (hW : W ⊆ V) :
    IsOpen W ↔ IsOpen (f ⁻¹' W ∩ U) := by
  constructor
  · intro h
    exact (h.preimage f.continuous).inter hU
  · intro h
    have hp : IsOpen (e ⁻¹' (Subtype.val ⁻¹' W)) := by
      have hh := h.preimage (continuous_subtype_val : Continuous (Subtype.val : U → E))
      convert hh using 1
      ext z
      change (e z).val ∈ W ↔ f z.val ∈ W ∧ z.val ∈ U
      rw [he]
      simp only [z.property, and_true]
    have hv := e.isOpen_preimage.mp hp
    have hi := hV.isOpenMap_subtype_val _ hv
    have hr : (Subtype.val : V → X) '' (Subtype.val ⁻¹' W) = W := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hx
        exact ⟨⟨x, hW hx⟩, hx, rfl⟩
    rwa [hr] at hi

end FiniteChains.Comb

namespace FiniteChains.Comb.IsPosetCover

open Topology
variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {f : P → Q}

/-- A sheet over a chosen lifted vertex, with its target identified with the chosen base star. -/
def realizationSheetHomeomorph (hf : IsPosetCover f) (q : Q)
    (v : {p : P // f p = q}) :
    orderNerveRealizationOpenStar P v.val ≃ₜ orderNerveRealizationOpenStar Q q :=
  (hf.vertexOpenStarHomeomorph v.val).trans
    (Homeomorph.setCongr (congrArg (orderNerveRealizationOpenStar Q) v.property))

theorem realizationSheetHomeomorph_coe (hf : IsPosetCover f) q
    v z :
    (hf.realizationSheetHomeomorph q v z).val = orderNerveRealizationMap f hf.mono z.val :=
  hf.vertexOpenStarHomeomorph_coe v.val z

/-- Every actual open vertex star is an evenly covered neighborhood. -/
theorem realizationMap_evenlyCovered (hf : IsPosetCover f) q
    x (hx : x ∈ orderNerveRealizationOpenStar Q q) :
    IsEvenlyCovered (orderNerveRealizationMap f hf.mono) x
      (orderNerveRealizationMap f hf.mono ⁻¹' {x}) := by
  let I := {p : P // f p = q}
  letI : TopologicalSpace I := ⊥
  letI : DiscreteTopology I := ⟨rfl⟩
  obtain ⟨v, hv⟩ := hf.surj q
  letI : Nonempty I := ⟨⟨v, hv⟩⟩
  letI : Nonempty (orderNerveRealization P) := ⟨orderNerveRealizationVertex v⟩
  let F : C(orderNerveRealization P, orderNerveRealization Q) :=
    ⟨orderNerveRealizationMap f hf.mono, (orderNerveRealizationMap f hf.mono).hom.continuous⟩
  let U : I → Set (orderNerveRealization P) := fun i => orderNerveRealizationOpenStar P i.val
  let V := orderNerveRealizationOpenStar Q q
  let e := hf.realizationSheetHomeomorph q
  have he : ∀ (i : I) (z : U i), (e i z).val = F z.val :=
    hf.realizationSheetHomeomorph_coe q
  let t := IsOpen.trivializationDiscrete U V
    (orderNerveRealizationOpenStar_isOpen Q q)
    (fun i {_} hW => open_iff_of_sheet F (orderNerveRealizationOpenStar_isOpen P i.val)
      (orderNerveRealizationOpenStar_isOpen Q q) (e i) (he i) hW)
    (by
      intro i a ha b hb hab
      have hh :=
        Subtype.ext ((he i ⟨a, ha⟩).trans (hab.trans (he i ⟨b, hb⟩).symm))
      exact congrArg Subtype.val ((e i).injective hh))
    (by
      intro i y hy
      refine ⟨((e i).symm ⟨y, hy⟩).val, ((e i).symm ⟨y, hy⟩).property, ?_⟩
      rw [← he, (e i).apply_symm_apply])
    (fun i j hij => hf.realizationOpenStar_disjoint (fun h => hij (Subtype.ext h))
        (i.property.trans j.property.symm))
    (by
      intro y hy
      obtain ⟨p, hp, hyp⟩ := (orderNerveRealizationMap_mem_openStar_iff f hf.mono y q).mp hy
      exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hyp⟩)
  exact (IsEvenlyCovered.of_trivialization (t := t) hx).to_isEvenlyCovered_preimage

/-- The realization of every poset covering is a genuine Mathlib covering map. -/
theorem realizationMap_isCoveringMap (hf : IsPosetCover f) :
    IsCoveringMap (orderNerveRealizationMap f hf.mono) := by
  intro x
  obtain ⟨q, hq⟩ := orderNerveRealizationOpenStar_cover Q x
  exact hf.realizationMap_evenlyCovered q x hq

end FiniteChains.Comb.IsPosetCover
