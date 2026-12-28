module

public import RequestProject.OrderNerveTwoComplex
public import RequestProject.PresPosetGroupEquiv
public import RequestProject.QCubeCanonicalTwoCycles

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
namespace FiniteChains.Comb
open CategoryTheory Topology
/-- Each dimension has finitely many actual nondegenerate simplices when the poset is finite. -/
instance orderNerve_nonDegenerate_finite (P : Type) [PartialOrder P] [Finite P] (n : ℕ) :
    Finite ((nerve P).nonDegenerate n) := by
  apply Finite.of_injective (fun s  => s.val.obj)
  exact fun s t h => Subtype.ext (CategoryTheory.Functor.ext fun i => congrFun h i)

/-- The actual CW realization of a finite poset has finitely many cells in total. -/
instance orderNerveRealization_cells_finite (P : Type) [PartialOrder P] [Finite P] :
    Finite (Σ n, RelCWComplex.cell (Set.univ : Set (orderNerveRealization P)) n) := by
  letI := Fintype.ofFinite P
  let f : (Σ n, (nerve P).nonDegenerate n) →
      (Σ n : Fin _, (nerve P).nonDegenerate n.val) := fun s =>
    ⟨⟨s.1, (by
      have h := Fintype.card_le_of_injective s.2.val.obj
        ((PartialOrder.mem_nerve_nonDegenerate_iff_injective s.2.val).mp s.2.property)
      simp_all : s.fst < Fintype.card P)⟩, s.2⟩
  let g : (Σ n : Fin (Fintype.card P), (nerve P).nonDegenerate n.val) →
      (Σ n, (nerve P).nonDegenerate n) := fun s => ⟨s.1.val, s.2⟩
  exact Finite.of_injective f ((show Function.LeftInverse g f from fun _ => rfl).injective)

open Simplicial
open scoped Classical
section
/-! A family of induced subposets containing every simplex realizes as
an actual quotient cover, even for infinitely many pieces. This is a
weak-topology assertion, not a finite closed-cover argument. -/

variable {P : Type} [PartialOrder P] {J : Type} (A : J → Set P)

def orderNervePieceMap (j : J) : C(orderNerveRealization (A j), orderNerveRealization P) :=
  ⟨orderNerveRealizationMap (Subtype.val : A j → P) (fun _ _ h => h),
    (orderNerveRealizationMap (Subtype.val : A j → P) (fun _ _ h => h)).hom.continuous⟩

def orderNervePieceQuotient : C((Σ j, orderNerveRealization (A j)), orderNerveRealization P) :=
  ⟨fun x => orderNervePieceMap A x.1 x.2,
    continuous_sigma (fun j => (orderNervePieceMap A j).continuous)⟩

variable (hc : ∀ (n : SimplexCategory) (s : (nerve P).obj (Opposite.op n)),
  ∃ j, ∀ i, s.obj i ∈ A j)

include hc in
theorem orderNervePieceQuotient_surjective : Function.Surjective (orderNervePieceQuotient A) := by
  intro x
  obtain ⟨n, s, z, rfl⟩ := orderNerveRealizationSimplex_jointly_surjective P x
  obtain ⟨j, hj⟩ := hc n s
  exact ⟨⟨j, _⟩,
    orderNerveRealizationSimplex_subtype _ s hj z⟩

include hc in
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
    convert (((isClosed_sigma_iff.mp hT) j).preimage
      (orderNerveRealizationSimplex _ (orderNerveSimplexSubtype _ s hj)).hom.continuous) using 1
    ext z
    exact iff_of_eq (congrArg _
      (orderNerveRealizationSimplex_subtype _ s hj z).symm)

theorem orderNerveRealizationSupported_inter (B C : Set P) :
    orderNerveRealizationSupported P (B ∩ C) =
      orderNerveRealizationSupported P B ∩ orderNerveRealizationSupported P C := by
  all_goals grind [orderNerveRealizationSupported]

theorem orderNerveRealizationSubtype_preimage_supported (B C : Set P) :
    (orderNerveRealizationMap (Subtype.val : B → P) (fun _ _ h => h)) ⁻¹'
        orderNerveRealizationSupported P C =
      orderNerveRealizationSupported B {b | b.val ∈ C} := by
  ext x
  constructor
  · intro hx b hb
    simpa  [orderNerveRealizationCoordinates_map_injective
      Subtype.val _ Subtype.val_injective] using (hx b.val hb)
  · intro hx p hp
    by_cases hb : p ∈ B
    · exact (orderNerveRealizationCoordinates_map_injective
        Subtype.val _ Subtype.val_injective x ⟨p, hb⟩).trans (hx ⟨p, hb⟩ hp)
    · exact orderNerveRealizationCoordinates_map_outside
        Subtype.val _ x p (by
          grind)

end
/-! The realization of a poset obtained by adjoining cone points is the
actual attachment of the realized lower ideals to the realized old part.
The family can be infinite: the quotient argument uses the simplexwise
weak topology, not a finite closed-cover assertion. -/

variable {P J : Type} [PartialOrder P] (S : J → P → Prop)

abbrev ConeAdjBase := coneAdjBaseSet (S := S)
abbrev ConeAdjDisk (j : J) := Set.Iic (ConeAdj.apex (S := S) j)
abbrev ConeAdjBoundary (j : J) :=
  setOf (fun x : ConeAdjDisk S j => x.val ∈ ConeAdjBase S)

/-- The old boundary of a cone is exactly its strict lower interval. -/
def coneAdjBoundaryOrderIso (j : J) : ConeAdjBoundary S j ≃o StrictBelow (ConeAdj.apex (S := S) j) where
  toFun x := ⟨x.val.val, lt_of_le_of_ne x.val.property (by
    intro h
    obtain ⟨p, hp⟩ := x.property
    exact Sum.inl_ne_inr (hp.trans h))⟩
  invFun x := ⟨⟨x.val, x.property.le⟩, by
    rcases x with ⟨q, hq⟩
    cases q with
    | inl p => exact ⟨p, rfl⟩
    | inr k =>
        have hk : k = j := hq.le
        grind [ConeAdj.apex]⟩
  left_inv x := rfl
  right_inv x := rfl
  map_rel_iff' := Iff.rfl

def coneAdjRealizationOld :
    C(orderNerveRealization (ConeAdjBase S), orderNerveRealization (ConeAdj S)) :=
  ⟨orderNerveRealizationMap Subtype.val (fun _ _ h => h),
    (orderNerveRealizationMap Subtype.val (fun _ _ h => h)).hom.continuous⟩

def coneAdjRealizationCell :
    C((Σ j, orderNerveRealization (ConeAdjDisk S j)),
      orderNerveRealization (ConeAdj S)) :=
  ⟨fun z => orderNerveRealizationMap Subtype.val (fun _ _ h => h) z.2,
    continuous_sigma (fun _ =>
      (orderNerveRealizationMap Subtype.val (fun _ _ h => h)).hom.continuous)⟩

def coneAdjRealizationBoundary :
    C((Σ j, orderNerveRealization (ConeAdjBoundary S j)),
      (Σ j, orderNerveRealization (ConeAdjDisk S j))) :=
  ⟨fun z => ⟨z.1, orderNerveRealizationMap Subtype.val (fun _ _ h => h) z.2⟩,
    continuous_sigma (fun j => (continuous_sigmaMk
      (σ := fun k => orderNerveRealization (ConeAdjDisk S k)) (i := j)).comp
      (orderNerveRealizationMap (Subtype.val : ConeAdjBoundary S j → ConeAdjDisk S j)
        (fun _ _ h => h)).hom.continuous)⟩

def coneAdjBoundaryToBase (j : J) : ConeAdjBoundary S j → ConeAdjBase S :=
  fun x => ⟨x.val.val, x.property⟩

theorem coneAdjBoundaryToBase_monotone (j : J) : Monotone (coneAdjBoundaryToBase S j) :=
  fun _ _ h => h

def coneAdjRealizationAttaching :
    C((Σ j, orderNerveRealization (ConeAdjBoundary S j)),
      orderNerveRealization (ConeAdjBase S)) :=
  ⟨fun z => orderNerveRealizationMap (coneAdjBoundaryToBase S z.1)
      (coneAdjBoundaryToBase_monotone S z.1) z.2,
    continuous_sigma (fun j =>
      (orderNerveRealizationMap (coneAdjBoundaryToBase S j)
        (coneAdjBoundaryToBase_monotone S j)).hom.continuous)⟩

theorem coneAdjRealization_boundary_commutes
    (z : Σ j, orderNerveRealization (ConeAdjBoundary S j)) :
    coneAdjRealizationOld S (coneAdjRealizationAttaching S z) =
      coneAdjRealizationCell S (coneAdjRealizationBoundary S z) := by
  change orderNerveRealizationMap Subtype.val _
      (orderNerveRealizationMap _
        _ z.2) =
    orderNerveRealizationMap Subtype.val _
      (orderNerveRealizationMap Subtype.val _ z.2)
  rw [orderNerveRealizationMap_comp, orderNerveRealizationMap_comp]
  rfl

theorem coneAdjRealizationOld_range :
    Set.range (coneAdjRealizationOld S) =
      orderNerveRealizationSupported (ConeAdj S) (ConeAdjBase S) :=
  orderNerveRealizationSubtype_range _

theorem coneAdjRealizationBoundary_range (j : J)
    (x : orderNerveRealization (ConeAdjDisk S j)) :
    (⟨j, x⟩ : Σ k, orderNerveRealization (ConeAdjDisk S k)) ∈
        Set.range (coneAdjRealizationBoundary S) ↔
      x ∈ orderNerveRealizationSupported (ConeAdjDisk S j) (ConeAdjBoundary S j) := by
  change _ ↔ x ∈ (orderNerveRealizationSubcomplex _
    (ConeAdjBoundary S j) : Set _)
  rw [← orderNerveRealizationSubtype_range _]
  constructor
  · rintro ⟨⟨k, z⟩, h⟩
    have hk : k = j := congrArg Sigma.fst h
    subst k
    exact ⟨z, eq_of_heq (Sigma.mk.inj h).2⟩
  · rintro ⟨z, rfl⟩
    exact ⟨⟨j, z⟩, rfl⟩

theorem coneAdjRealizationCell_boundary_iff
    (z : Σ j, orderNerveRealization (ConeAdjDisk S j)) :
    coneAdjRealizationCell S z ∈ Set.range (coneAdjRealizationOld S) ↔
      z ∈ Set.range (coneAdjRealizationBoundary S) := by
  rcases z with ⟨j, x⟩
  rw [coneAdjRealizationOld_range, coneAdjRealizationBoundary_range]
  exact Set.ext_iff.mp
    (orderNerveRealizationSubtype_preimage_supported _ _) x

theorem coneAdj_disks_inter_subset_base {j k : J} (hjk : j ≠ k) :
    ConeAdjDisk S j ∩ ConeAdjDisk S k ⊆ ConeAdjBase S := by
  rintro (p | l) ⟨hj, hk⟩
  · exact ⟨p, rfl⟩
  · exact (hjk ((hj).symm.trans (hk))).elim

theorem coneAdjRealizationCell_injective_off_boundary
    (z t : Σ j, orderNerveRealization (ConeAdjDisk S j))
    (hz : z ∉ Set.range (coneAdjRealizationBoundary S))
    (_ht : t ∉ Set.range (coneAdjRealizationBoundary S))
    (he : coneAdjRealizationCell S z = coneAdjRealizationCell S t) : z = t := by
  rcases z with ⟨j, x⟩
  rcases t with ⟨k, y⟩
  by_cases hjk : j = k
  · subst k
    exact congrArg _ (orderNerveRealizationMap_injective
      Subtype.val _
      Subtype.val_injective he)
  · exact (hz ((coneAdjRealizationCell_boundary_iff S ⟨j, x⟩).mp
      (by
        rw [coneAdjRealizationOld_range]
        have hx : coneAdjRealizationCell S ⟨j, x⟩ ∈
            orderNerveRealizationSupported _ (ConeAdjDisk S j) := by
          change _ ∈ (orderNerveRealizationSubcomplex _ (ConeAdjDisk S j) :
            Set (orderNerveRealization (ConeAdj S)))
          rw [← orderNerveRealizationSubtype_range _]
          aesop
        intro p hp
        by_cases hpj : p ∈ ConeAdjDisk S j
        · apply (by
          change _ ∈ (orderNerveRealizationSubcomplex _ (ConeAdjDisk S k) :
            Set (orderNerveRealization (ConeAdj S)))
          rw [← orderNerveRealizationSubtype_range _]
          aesop : _ ∈
            orderNerveRealizationSupported _ _) p
          intro hpk
          exact hp (coneAdj_disks_inter_subset_base S hjk ⟨hpj, hpk⟩)
        aesop))).elim

/-- Every simplex is entirely old or is contained in one cone lower ideal. -/
theorem coneAdj_simplex_in_piece (n : SimplexCategory)
    (s : (nerve (ConeAdj S)).obj (Opposite.op n)) :
    (∀ i, s.obj i ∈ ConeAdjBase S) ∨
      ∃ j, ∀ i, s.obj i ∈ ConeAdjDisk S j := by
  have hlast i  :=
    leOfHom (s.map (homOfLE (Fin.le_last i)))
  cases he : s.obj _ with
  | inl p =>
      exact Or.inl (fun i => coneAdjBaseSet_down_closed
        (show _ by rw [he]; exact ⟨p, rfl⟩)
        (hlast i))
  | inr j =>
      aesop

theorem coneAdjRealization_piece_isQuotientMap :
    IsQuotientMap (Sum.elim (coneAdjRealizationOld S) (coneAdjRealizationCell S)) := by
  apply isQuotientMap_iff_isClosed.mpr
  constructor
  · intro x
    obtain ⟨n, s, z, rfl⟩ := orderNerveRealizationSimplex_jointly_surjective _ x
    rcases coneAdj_simplex_in_piece S n s with h | ⟨j, h⟩
    · exact ⟨Sum.inl _,
        orderNerveRealizationSimplex_subtype _ s h z⟩
    · exact ⟨Sum.inr ⟨j, _⟩,
        orderNerveRealizationSimplex_subtype _ s h z⟩
  · intro T
    constructor
    · intro hT
      exact hT.preimage ((coneAdjRealizationOld S).continuous.sumElim
        (coneAdjRealizationCell S).continuous)
    · intro hT
      apply (orderNerveRealization_isClosed_iff _ T).mpr
      intro n s
      rcases coneAdj_simplex_in_piece S n s with h | ⟨j, h⟩
      · convert ((hT.preimage continuous_inl).preimage
          (orderNerveRealizationSimplex _
            (orderNerveSimplexSubtype _ s h)).hom.continuous) using 1
        ext z
        exact iff_of_eq (congrArg _
          (orderNerveRealizationSimplex_subtype _ s h z).symm)
      · convert ((hT.preimage (continuous_inr.comp
          (continuous_sigmaMk  ))).preimage
          (orderNerveRealizationSimplex _
            (orderNerveSimplexSubtype _ s h)).hom.continuous) using 1
        ext z
        exact iff_of_eq (congrArg _
          (orderNerveRealizationSimplex_subtype _ s h z).symm)

/-- The topological attachment is the actual nerve realization, with
the actual old inclusion and the actual cone inclusions. -/
def coneAdjRealizationAttachmentHomeomorph :
    RelativeAttachment.Space (coneAdjRealizationAttaching S) (coneAdjRealizationBoundary S)
      ≃ₜ orderNerveRealization (ConeAdj S) :=
  RelativeAttachment.attachmentQuotientHomeomorph
    (coneAdjRealizationAttaching S) (coneAdjRealizationBoundary S)
    (coneAdjRealizationOld S) (coneAdjRealizationCell S)
    (coneAdjRealization_boundary_commutes S)
    (orderNerveRealizationMap_injective Subtype.val (fun _ _ h => h) Subtype.val_injective)
    (coneAdjRealizationCell_boundary_iff S)
    (coneAdjRealizationCell_injective_off_boundary S)
    (coneAdjRealization_piece_isQuotientMap S)

@[simp] theorem coneAdjRealizationAttachmentHomeomorph_old
    (x : orderNerveRealization (ConeAdjBase S)) :
    coneAdjRealizationAttachmentHomeomorph S
      (RelativeAttachment.old (coneAdjRealizationAttaching S)
        (coneAdjRealizationBoundary S) x) = coneAdjRealizationOld S x :=
  rfl

@[simp] theorem coneAdjRealizationAttachmentHomeomorph_cell
    (x : Σ j, orderNerveRealization (ConeAdjDisk S j)) :
    coneAdjRealizationAttachmentHomeomorph S
      (RelativeAttachment.cell (coneAdjRealizationAttaching S)
        (coneAdjRealizationBoundary S) x) = coneAdjRealizationCell S x :=
  RelativeAttachment.attachmentQuotientHomeomorph_cell _ _ _ _ _ _ _ _ _ x

end FiniteChains.Comb
namespace FiniteChains.Comb
open CategoryTheory Simplicial
open scoped Classical
/-! Exact barycentric-coordinate reconstruction for a finite poset. This is
used to split an actual cone point into its radial coordinate and base point. -/

theorem orderNerveRealizationCoordinates_simplex {P : Type} [PartialOrder P]
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n))
    (z : SimplexCategory.toTop.obj n) (p : P) :
    orderNerveRealizationCoordinates P (orderNerveRealizationSimplex P s z) p =
      orderNerveAffineSimplex (fun q => if q = p then 1 else 0) s z :=
  congrArg (fun k => k z)
    (orderNerveAffineRealization_simplex _ s)

theorem orderNerveRealizationCoordinates_nonneg {P : Type} [PartialOrder P]
    (x : orderNerveRealization P) (p : P) :
    0 ≤ orderNerveRealizationCoordinates P x p := by
  obtain ⟨n, s, z, rfl⟩ := orderNerveRealizationSimplex_jointly_surjective P x
  rw [orderNerveRealizationCoordinates_simplex]
  change 0 ≤ ∑ i, z.down.weights i * _
  apply Finset.sum_nonneg
  aesop

theorem orderNerveRealizationCoordinates_sum {P : Type} [PartialOrder P] [Fintype P]
    (x : orderNerveRealization P) : ∑ p, orderNerveRealizationCoordinates P x p = 1 := by
  obtain ⟨n, s, z, rfl⟩ := orderNerveRealizationSimplex_jointly_surjective P x
  simp only [orderNerveRealizationCoordinates_simplex, orderNerveAffineSimplex,
    ContinuousMap.coe_mk]
  rw [Finset.sum_comm]
  simp

theorem orderNerveRealizationCoordinates_support_chain {P : Type} [PartialOrder P]
    (x : orderNerveRealization P) :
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
  have hzero : ∀ p, ¬ 0 < c p → c p = 0 :=
    fun p hp => le_antisymm (le_of_not_gt hp) (hc p)
  have hA : ∑ p : A, c p.val = 1 := by
    have h := Fintype.sum_subtype_add_sum_subtype (fun p => 0 < c p) c
    have hz : (∑ p : {p : P // ¬ 0 < c p}, c p.val) = 0 :=
      Finset.sum_eq_zero (fun p _ => hzero p.val p.property)
    grind
  letI  := (by
    by_contra hn
    simp_all : Nonempty A)
  letI : LinearOrder A :=
    { Subtype.partialOrder _ with
      le_total := fun x y => hchain.total x.property y.property
      toDecidableLE := Subtype.decidableLE
      toDecidableLT := Subtype.decidableLT
      toDecidableEq := Subtype.instDecidableEq }
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (Fintype.card_pos (α := A)))
  let e : A ≃o Fin (n + 1) := (Fintype.orderIsoFinOfCardEq A hn).symm
  let s : (nerve P).obj (Opposite.op ⦋n⦌) :=
    (show Monotone (fun i  => (e.symm i).val) from
      fun _ _ hij => e.symm.monotone hij).functor
  let zold : stdSimplex ℝ (Fin (n + 1)) := ⟨fun i => c (s.obj i),
    ⟨fun i => hc (s.obj i), by
      exact (e.symm.toEquiv.sum_comp _).trans hA⟩⟩
  let z : SimplexCategory.toTop.obj ⦋n⦌ :=
    ULift.up ((TopologicalSingular.simplexCoordinates n).symm zold)
  refine ⟨orderNerveRealizationSimplex P s z, ?_⟩
  intro p
  by_cases hp : 0 < c p
  · let i := e ⟨p, hp⟩
    calc
      orderNerveRealizationCoordinates P (orderNerveRealizationSimplex P s z) p =
          orderNerveRealizationCoordinates P (orderNerveRealizationSimplex P s z) (s.obj i) :=
        congrArg (orderNerveRealizationCoordinates P (orderNerveRealizationSimplex P s z)) (congrArg Subtype.val (e.symm_apply_apply ⟨p, hp⟩)).symm
      _ = z.down.weights i := (orderNerveRealizationCoordinates_simplex s z (s.obj i)).trans
        (orderNerveAffineSimplex_indicator s (Subtype.val_injective.comp e.symm.injective) i z)
      _ = c p := by
        aesop
  · have hn : ∀ i, s.obj i ≠ p := fun i hi => hp (hi ▸ (e.symm i).property)
    rw [orderNerveRealizationCoordinates_simplex]
    simp_all [orderNerveAffineSimplex]

end FiniteChains.Comb
namespace FiniteChains.Comb
variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

/-- Functorial map between the actual ordered universal covers. -/
def uOrderMap (f : P → Q) (hf : Monotone f) (a : P) :
    UOrder P a →o UOrder Q (f a) :=
  ⟨@univLiftV (orderCx P) (orderCx Q) a (orderCxMap f hf), by
    intro v w hvw
    have he v :
        uOrderEnd _ = f (uOrderEnd v) :=
      @endV_univLiftV (orderCx P) _ a (orderCxMap f hf) v
    refine ⟨(he v).le.trans ((hf hvw.1).trans (he w).ge), ?_⟩
    have h := univLiftV_extend   a (orderCxMap f hf) (eb := ordPos hvw.1)  rfl
    have hw  := hvw.2
    grind [ordPos, orderCxMap, uOrderStep]⟩

theorem uOrderMap_end (f : P → Q) (hf : Monotone f) (a : P) (v : UOrder P a) :
    uOrderEnd (uOrderMap f hf a v) = f (uOrderEnd v) :=
  @endV_univLiftV (orderCx P) _ a _ v

theorem uOrderMap_realization_projection (f : P → Q) (hf : Monotone f) (a : P)
    (x : orderNerveRealization (UOrder P a)) :
    orderNerveRealizationMap uOrderEnd uOrderEnd_monotone
      (orderNerveRealizationMap (uOrderMap f hf a) (uOrderMap f hf a).monotone x) =
    orderNerveRealizationMap f hf
      (orderNerveRealizationMap uOrderEnd uOrderEnd_monotone x) := by
  erw [orderNerveRealizationMap_comp, orderNerveRealizationMap_comp]
  have hm : (⟨_,
      uOrderEnd_monotone.comp (uOrderMap f hf a).monotone⟩ :
      {g : UOrder P a → Q // Monotone g}) =
      ⟨f ∘ uOrderEnd, hf.comp uOrderEnd_monotone⟩ :=
    Subtype.ext (funext (uOrderMap_end f hf a))
  grind

end FiniteChains.Comb
namespace FiniteChains.Comb
open CategoryTheory AlgebraicTopology TopologicalSingular
open scoped Simplicial
variable {P : Type} [PartialOrder P]

/-- The free simplicial-module boundary, with its exact integer coefficients. -/
theorem mathlibOrderNerve_d_single (n : ℕ) (s : ComposableArrows P (n + 1)) (r : ℤ) :
    (AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) n).hom (Finsupp.single s r) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Finsupp.single ((nerve P).δ i s) r := by
  simp [mathlibOrderNerveModule,
    ModuleCat.free]

/-- Mathlib's differential and the augmented list boundary coincide in every positive degree. -/
theorem orderNerveGradedEncode_boundary (n : ℕ) (c : ComposableArrows P (n + 1) →₀ ℤ) :
    orderNerveGradedEncode n ((AlternatingFaceMapComplex.objD
      (mathlibOrderNerveModule P) n).hom c) =
      Nerve.bdry (orderNerveGradedEncode (n + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single s r =>
    erw [mathlibOrderNerve_d_single, map_sum, orderNerveGradedEncode_single,
      map_zsmul, Nerve.bdry_of]
    erw [Nerve.bdryOn_ofFn, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    erw [map_smul, orderNerveGradedEncode_single, smul_comm]
    rfl

/-- Realize a homogeneous part of the augmented nerve by the canonical unit. -/
def orderNerveGradedRealize (P : Type) [PartialOrder P] (n : ℕ) :
    Nerve.Ch P →ₗ[ℤ] Chain (orderNerveRealization P) n :=
  ((orderNerveExplicitSingularMap P).f n).hom.comp (orderNerveGradedDecode n)

theorem orderNerveGradedRealize_boundary (n : ℕ) {c : Nerve.Ch P} (hc : c ∈ Nerve.Inc P) :
    boundary n (orderNerveGradedRealize P (n + 1) c) =
      orderNerveGradedRealize P n (Nerve.bdry c) := by
  have hd : (AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) n).hom
      (orderNerveGradedDecode (n + 1) c) = orderNerveGradedDecode n (Nerve.bdry c) := by
    apply orderNerveGradedEncode_injective n
    erw [orderNerveGradedEncode_boundary, orderNerveGradedEncode_decode _ hc,
      orderNerveGradedEncode_decode _ (Nerve.bdry_mem_inc hc), Nerve.lengthProjection_bdry]
  have he := congrArg (fun f => f (orderNerveGradedDecode (n + 1) c))
    ((orderNerveExplicitSingularMap P).comm _ n)
  erw [complex_d, AlternatingFaceMapComplex.obj_d_eq] at he
  change _ =
    (orderNerveExplicitSingularMap P).f n _
  erw [← hd]
  exact he

theorem orderNerveGradedRealize_supported (n : ℕ) (A : Set P)
    {c : Nerve.Ch P} (hc : c ∈ Nerve.IncOn A) :
    orderNerveGradedRealize P n c ∈
      subChains (orderNerveRealizationSubcomplex P A : Set (orderNerveRealization P)) n := by
  classical
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨l, hl, rfl⟩
    change (orderNerveExplicitSingularMap P).f n (orderNerveGradedDecode n
      _) ∈ _
    erw [orderNerveGradedDecode_of]
    by_cases h : ∃ s : ComposableArrows P n, orderNerveVertexList s = l
    · erw [orderNerveGradedDecodeList, dif_pos h, orderNerveExplicitSingularMap_single]
      apply single_mem_subChains
      intro z
      apply orderNerveSingularSimplex_supported
      intro i
      apply hl.2
      grind [orderNerveVertexList]
    · erw [orderNerveGradedDecodeList, dif_neg h]
      simp
  | zero => simp
  | add x y _ _ hx hy => aesop
  | neg x _ hx => simp_all

end FiniteChains.Comb
section
end
