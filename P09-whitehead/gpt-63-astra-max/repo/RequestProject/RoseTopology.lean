module

public import RequestProject.GraphCollapse
public import RequestProject.OrderCW
public import RequestProject.PresentationReading

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical

namespace FiniteChains.Comb

section

open CategoryTheory
open scoped unitInterval Topology

/-! An actual homotopy equivalence from the realization of a poset mapping
cylinder to its base when the outer poset has height at most one. Collapsing
outer edge vertices first and outer zero vertices second gives two genuine
contiguous homotopies; pointwise order comparison is not mistaken for
cross-comparability. -/

theorem orderNerveRealizationMap_congr {P Q : Type} [PartialOrder P] [PartialOrder Q]
    {f g : P → Q} hf hg (he : f = g)
    x :
    orderNerveRealizationMap f hf x = orderNerveRealizationMap g hg x := by
  subst g
  rfl

variable {X S : Type} [PartialOrder X] [PartialOrder S] (a : S →o X) (d : S → ℕ)
  (hd : StrictMono d) (hd₁ : ∀ s, d s ≤ 1)

include hd hd₁ in
theorem rankOne_maximal {s t : S} (hs : d s = 1) (h : s ≤ t) : s = t := by
  by_contra hne
  have hh := hd (lt_of_le_of_ne h hne)
  have ht := hd₁ t
  omega

include hd in
theorem rankOne_minimal {s t : S} (ht : d t = 0) (h : s ≤ t) : s = t := by
  by_contra hne
  have hh := hd (lt_of_le_of_ne h hne)
  omega

def cylinderHalfCollapse : CylP a → CylP a
  | .inl x => .inl x
  | .inr s => if d s = 1 then .inl (a s) else .inr s

section

include hd hd₁

theorem cylinderHalfCollapse_monotone : Monotone (cylinderHalfCollapse a d) := by
  intro p q hpq
  rcases p with x | s <;> rcases q with y | t
  · exact hpq
  · exact hpq.elim
  · change a s ≤ y at hpq
    change CylP.le a (cylinderHalfCollapse a d (Sum.inr s)) (cylinderHalfCollapse a d (Sum.inl y))
    grind [cylinderHalfCollapse, CylP.le]
  · change s ≤ t at hpq
    by_cases hs : d s = 1
    · have he := rankOne_maximal d hd hd₁ hs hpq
      subst t
      exact le_rfl
    · by_cases ht : d t = 1
      · change ((if d s = 1 then Sum.inl (a s) else Sum.inr s) : CylP a) ≤
          (if d t = 1 then Sum.inl (a t) else Sum.inr t)
        rw [if_neg hs, if_pos ht]
        exact a.monotone hpq
      · change CylP.le a (cylinderHalfCollapse a d (Sum.inr s)) (cylinderHalfCollapse a d (Sum.inr t))
        simp_all [cylinderHalfCollapse, CylP.le]

theorem cylinderHalfCollapse_cross :
    ∀ p q : CylP a, p ≤ q ∨ q ≤ p →
      p ≤ cylinderHalfCollapse a d q ∨ cylinderHalfCollapse a d q ≤ p := by
  intro p q hpq
  rcases p with x | s <;> rcases q with y | t
  · exact hpq
  · by_cases ht : d t = 1
    · rw [cylinderHalfCollapse, if_pos ht]
      rcases hpq with h | h
      · exact h.elim
      · exact Or.inr h
    · simpa only [cylinderHalfCollapse, CylP.le, if_neg ht] using hpq
  · exact hpq
  · by_cases ht : d t = 1
    · rw [cylinderHalfCollapse, if_pos ht]
      rcases hpq with h | h
      · exact Or.inl (a.monotone h)
      · have he := rankOne_maximal d hd hd₁ ht h
        subst s
        exact Or.inl (le_refl (a t))
    · simpa only [cylinderHalfCollapse, CylP.le, if_neg ht] using hpq

theorem cylinderCollapse_half_cross :
    ∀ p q : CylP a, p ≤ q ∨ q ≤ p →
      cylinderHalfCollapse a d p ≤ cylCollapse a q ∨
        cylCollapse a q ≤ cylinderHalfCollapse a d p := by
  intro p q hpq
  rcases p with x | s <;> rcases q with y | t
  · exact hpq
  · rcases hpq with h | h
    · exact h.elim
    · exact Or.inr h
  · rcases hpq with h | h
    · by_cases hs : d s = 1
      · change CylP.le a (cylinderHalfCollapse a d (Sum.inr s)) (cylCollapse a (Sum.inl y)) ∨
          CylP.le a (cylCollapse a (Sum.inl y)) (cylinderHalfCollapse a d (Sum.inr s))
        simpa only [cylinderHalfCollapse, if_pos hs, cylCollapse, cylRetr, cylIn, Sum.elim_inl, id_eq, CylP.le] using
          (Or.inl h : a s ≤ y ∨ y ≤ a s)
      · apply Or.inl
        simpa only [cylinderHalfCollapse, CylP.le, if_neg hs, cylCollapse, cylRetr, cylIn, Sum.elim_inl, id_eq] using h
    · exact h.elim
  · by_cases hs : d s = 1
    · simp only [cylinderHalfCollapse, CylP.le, if_pos hs, cylCollapse, cylRetr, cylIn, Sum.elim_inl, id_eq]
      exact hpq.elim (fun h => Or.inl (a.monotone h)) fun h => Or.inr (a.monotone h)
    · have hs₀ : d s = 0 := by have := hd₁ s; omega
      apply Or.inl
      change ((if d s = 1 then Sum.inl (a s) else Sum.inr s) : CylP a) ≤ Sum.inl (a t)
      rw [if_neg hs]
      rcases hpq with h | h
      · exact a.monotone h
      · have he := rankOne_minimal d hd hs₀ h
        subst t
        exact le_rfl

end

def cylinderRealizationInclusion :
    C(orderNerveRealization X, orderNerveRealization (CylP a)) :=
  ⟨orderNerveRealizationMap (cylIn a) (cylIn_monotone a),
    (orderNerveRealizationMap (cylIn a) (cylIn_monotone a)).hom.continuous⟩

def cylinderRealizationRetraction :
    C(orderNerveRealization (CylP a), orderNerveRealization X) :=
  ⟨orderNerveRealizationMap (cylRetr a) (cylRetr_monotone a),
    (orderNerveRealizationMap (cylRetr a) (cylRetr_monotone a)).hom.continuous⟩

theorem cylinderRealization_section :
    (cylinderRealizationRetraction a).comp (cylinderRealizationInclusion a) =
      ContinuousMap.id (orderNerveRealization X) := by
  apply ContinuousMap.ext
  intro x
  erw [orderNerveRealizationMap_comp]
  have he : cylRetr a ∘ cylIn a = id := rfl
  exact (orderNerveRealizationMap_congr _ monotone_id he x).trans
    (orderNerveRealizationMap_id ..)

def rankOneCylinderRealizationDeformation : ContinuousMap.Homotopy
    (ContinuousMap.id (orderNerveRealization (CylP a)))
    ((cylinderRealizationInclusion a).comp (cylinderRealizationRetraction a)) := by
  let H₀ := orderNerveRealizationContiguousHomotopy id monotone_id
    (cylinderHalfCollapse a d) (cylinderHalfCollapse_monotone a d hd hd₁)
    (cylinderHalfCollapse_cross a d hd hd₁)
  let H₁ := orderNerveRealizationContiguousHomotopy
    (cylinderHalfCollapse a d) (cylinderHalfCollapse_monotone a d hd hd₁)
    (cylCollapse a) (cylCollapse_monotone a) (cylinderCollapse_half_cross a d hd hd₁)
  have hzero :
      (⟨orderNerveRealizationMap id monotone_id,
        (orderNerveRealizationMap id monotone_id).hom.continuous⟩ :
          C(orderNerveRealization (CylP a), orderNerveRealization (CylP a))) =
        ContinuousMap.id _ := by
    apply ContinuousMap.ext
    exact orderNerveRealizationMap_id (CylP a)
  have hone :
      ⟨orderNerveRealizationMap (cylCollapse a) (cylCollapse_monotone a),
        (orderNerveRealizationMap (cylCollapse a) (cylCollapse_monotone a)).hom.continuous⟩ =
      (cylinderRealizationInclusion a).comp (cylinderRealizationRetraction a) := by
    apply ContinuousMap.ext
    intro x
    exact (orderNerveRealizationMap_comp (cylRetr a) (cylRetr_monotone a)
      (cylIn a) (cylIn_monotone a) x).symm
  exact hzero ▸ hone ▸ H₀.trans H₁

def rankOneCylinderRealizationHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (orderNerveRealization (CylP a)) (orderNerveRealization X) where
  toFun := cylinderRealizationRetraction a
  invFun := cylinderRealizationInclusion a
  left_inv := ⟨(rankOneCylinderRealizationDeformation a d hd hd₁).symm⟩
  right_inv := by rw [cylinderRealization_section]

end

open CategoryTheory Simplicial Topology
variable {P J : Type} [PartialOrder P] (S : J → P → Prop)

/-! The realization of a poset obtained by adjoining cone points is the
actual attachment of the realized lower ideals to the realized old part.
The family can be infinite: the quotient argument uses the simplexwise
weak topology, not a finite closed-cover assertion. -/

abbrev ConeAdjBase := coneAdjBaseSet (S := S)

abbrev ConeAdjDisk j := Set.Iic (ConeAdj.apex (S := S) j)

abbrev ConeAdjBoundary j :=
  setOf fun x : ConeAdjDisk S j => x.val ∈ ConeAdjBase S

/-- The old boundary of a cone is exactly its strict lower interval. -/
def coneAdjBoundaryOrderIso j : ConeAdjBoundary S j ≃o StrictBelow (ConeAdj.apex (S := S) j) where
  toFun x := ⟨x.val.val, lt_of_le_of_ne x.val.property (by
    intro h
    obtain ⟨p, hp⟩ := x.property
    exact Sum.inl_ne_inr (hp.trans h))⟩
  invFun x := ⟨⟨x.val, x.property.le⟩, by
    rcases x with ⟨q, hq⟩
    cases q with
    | inl p => exact ⟨p, rfl⟩
    | inr k =>
        have hk := hq.le
        subst k
        exact (lt_irrefl _ hq).elim⟩
  left_inv x := rfl
  right_inv x := rfl
  map_rel_iff' := Iff.rfl

def coneAdjRealizationOld :
    C(orderNerveRealization (ConeAdjBase S), orderNerveRealization (ConeAdj S)) :=
  ⟨orderNerveRealizationMap Subtype.val fun _ _ h => h,
    (orderNerveRealizationMap Subtype.val fun _ _ h => h).hom.continuous⟩

def coneAdjRealizationCell :
    C((Σ j, orderNerveRealization (ConeAdjDisk S j)),
      orderNerveRealization (ConeAdj S)) :=
  ⟨fun z => orderNerveRealizationMap Subtype.val (fun _ _ h => h) z.2,
    continuous_sigma fun _ =>
      (orderNerveRealizationMap Subtype.val (fun _ _ h => h)).hom.continuous⟩

def coneAdjRealizationBoundary :
    C((Σ j, orderNerveRealization (ConeAdjBoundary S j)),
      (Σ j, orderNerveRealization (ConeAdjDisk S j))) :=
  ⟨fun z => ⟨z.1, orderNerveRealizationMap Subtype.val (fun _ _ h => h) z.2⟩,
    continuous_sigma fun j => (continuous_sigmaMk).comp
      (orderNerveRealizationMap Subtype.val
        (fun _ _ h => h)).hom.continuous⟩

def coneAdjBoundaryToBase j : ConeAdjBoundary S j → ConeAdjBase S :=
  fun x => ⟨x.val.val, x.property⟩

theorem coneAdjBoundaryToBase_monotone j : Monotone (coneAdjBoundaryToBase S j) :=
  fun _ _ h => h

def coneAdjRealizationAttaching :
    C((Σ j, orderNerveRealization (ConeAdjBoundary S j)),
      orderNerveRealization (ConeAdjBase S)) :=
  ⟨fun z => orderNerveRealizationMap (coneAdjBoundaryToBase S z.1)
      (coneAdjBoundaryToBase_monotone S z.1) z.2,
    continuous_sigma fun j =>
      (orderNerveRealizationMap (coneAdjBoundaryToBase S j)
        (coneAdjBoundaryToBase_monotone S j)).hom.continuous⟩

theorem coneAdjRealization_boundary_commutes
    z :
    coneAdjRealizationOld S (coneAdjRealizationAttaching S z) =
      coneAdjRealizationCell S (coneAdjRealizationBoundary S z) := by
  erw [orderNerveRealizationMap_comp, orderNerveRealizationMap_comp]
  rfl

theorem coneAdjRealizationOld_range :
    Set.range (coneAdjRealizationOld S) =
      orderNerveRealizationSupported (ConeAdj S) (ConeAdjBase S) :=
  orderNerveRealizationSubtype_range (ConeAdjBase S)

theorem coneAdjRealizationBoundary_range j
    x :
    ⟨j, x⟩ ∈
        Set.range (coneAdjRealizationBoundary S) ↔
      x ∈ orderNerveRealizationSupported (ConeAdjDisk S j) (ConeAdjBoundary S j) := by
  change _ ↔ x ∈ (orderNerveRealizationSubcomplex (ConeAdjDisk S j)
    (ConeAdjBoundary S j) : Set (orderNerveRealization (ConeAdjDisk S j)))
  rw [← orderNerveRealizationSubtype_range]
  constructor
  · rintro ⟨⟨k, z⟩, h⟩
    have hk : k = j := congrArg Sigma.fst h
    subst k
    exact ⟨z, eq_of_heq (Sigma.mk.inj h).2⟩
  · rintro ⟨z, rfl⟩
    exact ⟨⟨j, z⟩, rfl⟩

theorem coneAdjRealizationCell_boundary_iff
    z :
    coneAdjRealizationCell S z ∈ Set.range (coneAdjRealizationOld S) ↔
      z ∈ Set.range (coneAdjRealizationBoundary S) := by
  rcases z with ⟨j, x⟩
  rw [coneAdjRealizationOld_range, coneAdjRealizationBoundary_range]
  exact Set.ext_iff.mp
    (orderNerveRealizationSubtype_preimage_supported (ConeAdjDisk S j) (ConeAdjBase S)) x

theorem coneAdj_disks_inter_subset_base {j k : J} (hjk : j ≠ k) :
    ConeAdjDisk S j ∩ ConeAdjDisk S k ⊆ ConeAdjBase S := by
  rintro (p | l) ⟨hj, hk⟩
  · exact ⟨p, rfl⟩
  · exact (hjk ((show l = j from hj).symm.trans (show l = k from hk))).elim

theorem coneAdjRealizationCell_inter_base {j k : J} (hjk : j ≠ k)
    x
    y
    (h : coneAdjRealizationCell S ⟨j, x⟩ = coneAdjRealizationCell S ⟨k, y⟩) :
    coneAdjRealizationCell S ⟨j, x⟩ ∈ Set.range (coneAdjRealizationOld S) := by
  rw [coneAdjRealizationOld_range]
  have hx : coneAdjRealizationCell S ⟨j, x⟩ ∈
      orderNerveRealizationSupported (ConeAdj S) (ConeAdjDisk S j) := by
    change _ ∈ (orderNerveRealizationSubcomplex (ConeAdj S) (ConeAdjDisk S j) :
      Set (orderNerveRealization (ConeAdj S)))
    rw [← orderNerveRealizationSubtype_range]
    exact ⟨x, rfl⟩
  have hy : coneAdjRealizationCell S ⟨j, x⟩ ∈
      orderNerveRealizationSupported (ConeAdj S) (ConeAdjDisk S k) := by
    change _ ∈ (orderNerveRealizationSubcomplex (ConeAdj S) (ConeAdjDisk S k) :
      Set (orderNerveRealization (ConeAdj S)))
    rw [h, ← orderNerveRealizationSubtype_range]
    exact ⟨y, rfl⟩
  intro p hp
  by_cases hpj : p ∈ ConeAdjDisk S j
  · apply hy p
    intro hpk
    exact hp (coneAdj_disks_inter_subset_base S hjk ⟨hpj, hpk⟩)
  · exact hx p hpj

theorem coneAdjRealizationCell_injective_off_boundary
    z t
    (hz : z ∉ Set.range (coneAdjRealizationBoundary S))
    (_ht : t ∉ Set.range (coneAdjRealizationBoundary S))
    (he : coneAdjRealizationCell S z = coneAdjRealizationCell S t) : z = t := by
  rcases z with ⟨j, x⟩
  rcases t with ⟨k, y⟩
  by_cases hjk : j = k
  · subst k
    exact congrArg (Sigma.mk j) (orderNerveRealizationMap_injective
      Subtype.val (fun _ _ h => h)
      Subtype.val_injective he)
  · exact (hz ((coneAdjRealizationCell_boundary_iff S ⟨j, x⟩).mp
      (coneAdjRealizationCell_inter_base S hjk x y he))).elim

/-- Every simplex is entirely old or is contained in one cone lower ideal. -/
theorem coneAdj_simplex_in_piece n
    (s : (nerve (ConeAdj S)).obj (Opposite.op n)) :
    (∀ i, s.obj i ∈ ConeAdjBase S) ∨
      ∃ j, ∀ i, s.obj i ∈ ConeAdjDisk S j := by
  have hlast i :=
    leOfHom (s.map (homOfLE (Fin.le_last i)))
  cases he : s.obj (Fin.last n.len) with
  | inl p =>
      exact Or.inl fun i => coneAdjBaseSet_down_closed
        (show s.obj (Fin.last n.len) ∈ ConeAdjBase S by rw [he]; exact ⟨p, rfl⟩)
        (hlast i)
  | inr j =>
      aesop

theorem coneAdjRealization_piece_isQuotientMap :
    IsQuotientMap (Sum.elim (coneAdjRealizationOld S) (coneAdjRealizationCell S)) := by
  apply isQuotientMap_iff_isClosed.mpr
  constructor
  · intro x
    obtain ⟨n, s, z, rfl⟩ := orderNerveRealizationSimplex_jointly_surjective (ConeAdj S) x
    rcases coneAdj_simplex_in_piece S n s with h | ⟨j, h⟩
    · exact ⟨Sum.inl (orderNerveRealizationSimplex (ConeAdjBase S)
        (orderNerveSimplexSubtype (ConeAdjBase S) s h) z),
        orderNerveRealizationSimplex_subtype (ConeAdjBase S) s h z⟩
    · exact ⟨Sum.inr ⟨j, orderNerveRealizationSimplex (ConeAdjDisk S j)
        (orderNerveSimplexSubtype (ConeAdjDisk S j) s h) z⟩,
        orderNerveRealizationSimplex_subtype (ConeAdjDisk S j) s h z⟩
  · intro T
    constructor
    · intro hT
      exact hT.preimage ((coneAdjRealizationOld S).continuous.sumElim
        (coneAdjRealizationCell S).continuous)
    · intro hT
      apply (orderNerveRealization_isClosed_iff (ConeAdj S) T).mpr
      intro n s
      rcases coneAdj_simplex_in_piece S n s with h | ⟨j, h⟩
      · have hb := hT.preimage continuous_inl
        have ht := hb.preimage
          (orderNerveRealizationSimplex (ConeAdjBase S)
            (orderNerveSimplexSubtype (ConeAdjBase S) s h)).hom.continuous
        convert ht using 1
        ext z
        exact iff_of_eq (congrArg (fun y => y ∈ T)
          (orderNerveRealizationSimplex_subtype (ConeAdjBase S) s h z).symm)
      · have hc := hT.preimage (continuous_inr.comp
          (continuous_sigmaMk (i := j)))
        have ht := hc.preimage
          (orderNerveRealizationSimplex (ConeAdjDisk S j)
            (orderNerveSimplexSubtype (ConeAdjDisk S j) s h)).hom.continuous
        convert ht using 1
        ext z
        exact iff_of_eq (congrArg (fun y => y ∈ T)
          (orderNerveRealizationSimplex_subtype (ConeAdjDisk S j) s h z).symm)

/-- The topological attachment is the actual nerve realization, with
the actual old inclusion and the actual cone inclusions. -/
def coneAdjRealizationAttachmentHomeomorph :=
  RelativeAttachment.attachmentQuotientHomeomorph
    (coneAdjRealizationAttaching S) (coneAdjRealizationBoundary S)
    (coneAdjRealizationOld S) (coneAdjRealizationCell S)
    (coneAdjRealization_boundary_commutes S)
    (orderNerveRealizationMap_injective Subtype.val (fun _ _ h => h) Subtype.val_injective)
    (coneAdjRealizationCell_boundary_iff S)
    (coneAdjRealizationCell_injective_off_boundary S)
    (coneAdjRealization_piece_isQuotientMap S)

@[simp] theorem coneAdjRealizationAttachmentHomeomorph_old
    x :
    coneAdjRealizationAttachmentHomeomorph S
      (RelativeAttachment.old (coneAdjRealizationAttaching S)
        (coneAdjRealizationBoundary S) x) = coneAdjRealizationOld S x :=
  RelativeAttachment.attachmentQuotientHomeomorph_old _ _ _ _ _ _ _ _ _ x

@[simp] theorem coneAdjRealizationAttachmentHomeomorph_cell
    x :
    coneAdjRealizationAttachmentHomeomorph S
      (RelativeAttachment.cell (coneAdjRealizationAttaching S)
        (coneAdjRealizationBoundary S) x) = coneAdjRealizationCell S x :=
  RelativeAttachment.attachmentQuotientHomeomorph_cell _ _ _ _ _ _ _ _ _ x

end FiniteChains.Comb

namespace FiniteChains.RelativeAttachment

open scoped unitInterval
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! Radial identification of an actual order-nerve cone with a genuine normed
disk. The input is the boundary homeomorphism; the extension, its inverse,
continuity, and exact boundary restriction are constructed here. -/

theorem radialPoint_mem_ball (r : I) (x : UnitBoundary E) :
    ‖(r : ℝ) • x.val‖ ≤ 1 := by
  grind [norm_smul, Real.norm_of_nonneg, x.property]

def ballRadialQuotient : C(I × UnitBoundary E, ClosedUnitBall E) where
  toFun rx := ⟨(rx.1 : ℝ) • rx.2.val, radialPoint_mem_ball E rx.1 rx.2⟩
  continuous_toFun := by
    fun_prop

@[simp] theorem ballRadialQuotient_norm r x :
    ‖(ballRadialQuotient E (r, x)).val‖ = r := by
  erw [norm_smul, Real.norm_of_nonneg r.property.1, x.property, mul_one]

@[simp] theorem ballRadialQuotient_one x :
    ballRadialQuotient E (1, x) = unitBoundaryInclusion E x := by
  apply Subtype.ext
  exact one_smul ℝ x.val

theorem ballRadialQuotient_eq_iff a b :
    ballRadialQuotient E a = ballRadialQuotient E b ↔
      a.1 = b.1 ∧ (a.1 = 0 ∨ a.2 = b.2) := by
  constructor
  · intro h
    have hn := (ballRadialQuotient_norm E a.1 a.2).symm.trans
      ((congrArg (fun x : ClosedUnitBall E => ‖x.val‖) h).trans
        (ballRadialQuotient_norm E b.1 b.2))
    have hr := Subtype.ext hn
    refine ⟨hr, ?_⟩
    by_cases hz : a.1 = 0
    · exact Or.inl hz
    · right
      apply Subtype.ext
      have he := congrArg (fun x : ClosedUnitBall E => x.val) h
      change (a.1 : ℝ) • a.2.val = (b.1 : ℝ) • b.2.val at he
      rw [← hr] at he
      have hrne := fun ha => hz (Subtype.ext ha)
      have hi := congrArg (fun x : E => (a.1 : ℝ)⁻¹ • x) he
      simpa only [smul_smul, inv_mul_cancel₀ hrne, one_smul] using hi
  · rintro ⟨hr, hz | hx⟩
    · apply Subtype.ext
      change (a.1 : ℝ) • a.2.val = (b.1 : ℝ) • b.2.val
      rw [← hr, hz]
      simp
    · exact congrArg (ballRadialQuotient E) (Prod.ext hr hx)

theorem ballRadialQuotient_surjective (u : UnitBoundary E) :
    Function.Surjective (ballRadialQuotient E) := by
  intro x
  by_cases hx : x.val = 0
  · exact ⟨(0, u), Subtype.ext (by simp [ballRadialQuotient, hx])⟩
  · have hn := norm_ne_zero_iff.mpr hx
    let r : I := ⟨‖x.val‖, norm_nonneg _, x.property⟩
    let v : UnitBoundary E := ⟨‖x.val‖⁻¹ • x.val, by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hn]⟩
    refine ⟨(r, v), Subtype.ext ?_⟩
    change ‖x.val‖ • (‖x.val‖⁻¹ • x.val) = x.val
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

omit [NormedSpace ℝ E] in
theorem unitBoundary_isCompact [ProperSpace E] : IsCompact {x : E | ‖x‖ = 1} := by
  simpa only [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : E) 1

end FiniteChains.RelativeAttachment

namespace FiniteChains.Comb

section

open RelativeAttachment
open scoped unitInterval
variable {P : Type} [PartialOrder P] [Fintype P] [Nonempty P] {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [ProperSpace E] (e : orderNerveRealization P ≃ₜ UnitBoundary E)

def coneBallQuotient : C(I × orderNerveRealization P, ClosedUnitBall E) :=
  (ballRadialQuotient E).comp
    ⟨fun rx => (rx.1, e rx.2), continuous_fst.prodMk (e.continuous.comp continuous_snd)⟩

omit [Fintype P] [ProperSpace E] in
theorem coneBallQuotient_surjective : Function.Surjective (coneBallQuotient e) := by
  let p₀ : P := Classical.choice inferInstance
  intro x
  obtain ⟨⟨r, u⟩, hu⟩ := ballRadialQuotient_surjective E
    (e (orderNerveRealizationVertex p₀)) x
  exact ⟨(r, e.symm u), by simp_all [coneBallQuotient]⟩

omit [Fintype P] [Nonempty P] [ProperSpace E] in
theorem coneBallQuotient_fibers a b :
    orderNerveRadialCone P a = orderNerveRadialCone P b ↔
      coneBallQuotient e a = coneBallQuotient e b := by
  rw [orderNerveRadialCone_eq_iff]
  change _ ↔ ballRadialQuotient E (a.1, e a.2) =
    ballRadialQuotient E (b.1, e b.2)
  simp [ballRadialQuotient_eq_iff, e.injective.eq_iff]

/-- Extend a boundary homeomorphism radially over the actual order cone. -/
def orderNerveWithTopBallHomeomorph :
    orderNerveRealization (WithTop P) ≃ₜ ClosedUnitBall E := by
  letI : CompactSpace (UnitBoundary E) := isCompact_iff_compactSpace.mp
    (unitBoundary_isCompact E)
  letI := e.isClosedEmbedding.compactSpace
  exact quotientSameFibersHomeomorph (orderNerveRadialCone P) (coneBallQuotient e)
    ((orderNerveRadialCone P).continuous.isClosedMap.isQuotientMap
      (orderNerveRadialCone P).continuous (orderNerveRadialCone_surjective P))
    ((coneBallQuotient e).continuous.isClosedMap.isQuotientMap
      (coneBallQuotient e).continuous (coneBallQuotient_surjective e))
    (coneBallQuotient_fibers e)

theorem orderNerveWithTopBallHomeomorph_radial r x :
    orderNerveWithTopBallHomeomorph e (orderNerveRadialCone P (r, x)) =
      ballRadialQuotient E (r, e x) := quotientSameFibersHomeomorph_apply _ _ _ _ _ (r, x)

/-- The boundary restriction is exactly the supplied map, with no reparametrization. -/
theorem orderNerveWithTopBallHomeomorph_boundary x :
    orderNerveWithTopBallHomeomorph e (orderNerveConeBase P x) =
      unitBoundaryInclusion E (e x) := by
  rw [← orderNerveRadialCone_one, orderNerveWithTopBallHomeomorph_radial,
    ballRadialQuotient_one]

end

section
variable {P Q : Type} [PartialOrder P] [PartialOrder Q] (v : Q) (e : P ≃o StrictBelow v)

/-! A closed principal lower ideal is literally the order cone on its strict
lower interval. The realized identification respects the boundary inclusion. -/

def lowerConeMap : WithTop P → Set.Iic v := WithTop.recTopCoe
  ⟨v, le_rfl⟩ fun p => ⟨(e p).val, (e p).property.le⟩

theorem lowerConeMap_bijective : Function.Bijective (lowerConeMap v e) := by
  constructor
  · intro a b h
    induction a using WithTop.recTopCoe with
    | top =>
        induction b using WithTop.recTopCoe with
        | top => rfl
        | coe b => exact ((ne_of_lt (e b).property)
            (congrArg Subtype.val h).symm).elim
    | coe a =>
        induction b using WithTop.recTopCoe with
        | top => exact ((ne_of_lt (e a).property) (congrArg Subtype.val h)).elim
        | coe b =>
            exact congrArg (fun p : P => (p : WithTop P))
              (e.injective (Subtype.ext (congrArg (fun y : Set.Iic v => y.val) h)))
  · intro x
    by_cases hx : x.val = v
    · exact ⟨⊤, Subtype.ext hx.symm⟩
    · let p : StrictBelow v := ⟨x.val, lt_of_le_of_ne x.property hx⟩
      exact ⟨(e.symm p), Subtype.ext
        (congrArg (fun y : StrictBelow v => y.val) (e.apply_symm_apply p))⟩

def lowerConeOrderIso : WithTop P ≃o Set.Iic v where
  toEquiv := Equiv.ofBijective (lowerConeMap v e) (lowerConeMap_bijective v e)
  map_rel_iff' := by
    intro a b
    induction a using WithTop.recTopCoe with
    | top =>
        induction b using WithTop.recTopCoe with
        | top => exact iff_of_true le_rfl le_rfl
        | coe b =>
            exact iff_of_false (not_le_of_gt (e b).property) (not_le_of_gt (WithTop.coe_lt_top b))
    | coe a =>
        induction b using WithTop.recTopCoe with
        | top => exact iff_of_true (e a).property.le le_top
        | coe b =>
            exact e.map_rel_iff.trans WithTop.coe_le_coe.symm

def lowerConeBoundary : P →o Set.Iic v where
  toFun p := ⟨(e p).val, (e p).property.le⟩
  monotone' := fun _ _ h => e.monotone h

theorem lowerConeRealization_boundary x :
    orderNerveRealizationOrderIso (lowerConeOrderIso v e) (orderNerveConeBase P x) =
      orderNerveRealizationMap (lowerConeBoundary v e) (lowerConeBoundary v e).monotone x := by
  erw [orderNerveRealizationMap_comp]
  rfl

variable [Fintype P] [Nonempty P] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ProperSpace E] (b : orderNerveRealization P ≃ₜ RelativeAttachment.UnitBoundary E)

def lowerConeBallHomeomorph :=
  (orderNerveRealizationOrderIso (lowerConeOrderIso v e)).symm.trans
    (orderNerveWithTopBallHomeomorph b)

theorem lowerConeBallHomeomorph_boundary x :
    lowerConeBallHomeomorph v e b
      (orderNerveRealizationMap (lowerConeBoundary v e) (lowerConeBoundary v e).monotone x) =
      RelativeAttachment.unitBoundaryInclusion E (b x) := by
  rw [← lowerConeRealization_boundary]
  change orderNerveWithTopBallHomeomorph b
      ((orderNerveRealizationOrderIso (lowerConeOrderIso v e)).symm
        (orderNerveRealizationOrderIso (lowerConeOrderIso v e) (orderNerveConeBase P x))) = _
  simp [orderNerveWithTopBallHomeomorph_boundary]

end

open RelativeAttachment
open scoped unitInterval
variable {P Q : Type} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q)

/-! The actual radial cone/disk identification commutes with a relabelling
of its boundary poset when the boundary parametrizations agree. -/

theorem orderNerveRadialCone_natural r x :
    orderNerveRealizationOrderIso e.withTopCongr (orderNerveRadialCone P (r, x)) =
      orderNerveRadialCone Q (r, orderNerveRealizationOrderIso e x) := by
  apply orderNerveRealizationCoordinates_injective (WithTop Q)
  funext q
  obtain ⟨p, rfl⟩ := e.withTopCongr.surjective q
  erw [orderNerveRealizationCoordinates_map_injective _ _ e.withTopCongr.injective]
  induction p using WithTop.recTopCoe with
  | top =>
      simp
  | coe p =>
      erw [orderNerveRadialCone_coordinate, orderNerveRadialCone_coordinate]
      exact congrArg ((r : ℝ) * ·)
        (orderNerveRealizationCoordinates_map_injective e e.monotone e.injective x p).symm

variable [Fintype P] [Nonempty P] [Fintype Q] [Nonempty Q] {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [ProperSpace E] (bP : orderNerveRealization P ≃ₜ UnitBoundary E)
  (bQ : orderNerveRealization Q ≃ₜ UnitBoundary E)
  (hb : ∀ x, bQ (orderNerveRealizationOrderIso e x) = bP x) in
include hb in
theorem orderNerveWithTopBallHomeomorph_natural x :
    orderNerveWithTopBallHomeomorph bQ (orderNerveRealizationOrderIso e.withTopCongr x) =
      orderNerveWithTopBallHomeomorph bP x := by
  obtain ⟨⟨r, y⟩, rfl⟩ := orderNerveRadialCone_surjective P x
  simp_all [orderNerveRadialCone_natural, orderNerveWithTopBallHomeomorph_radial]

end FiniteChains.Comb

namespace FiniteChains.PresModel

section

open Comb CategoryTheory Simplicial
variable {α : Type}

/-! The weak topology and exact intersection rule of an arbitrary realized
rose. Every simplex lies in one four-vertex circle or at the common vertex.
There is no finiteness assumption on the set of generators. -/

def roseCopy (a : α) : Rose PUnit.{1} ↪o Rose α where
  toFun
    | .base => .base
    | .mid _ => .mid a
    | .edg _ b => .edg a b
  inj' := by
    intro p q h
    cases p <;> cases q <;> simp_all
  map_rel_iff' := by
    intro p q
    change Rose.le .. ↔ Rose.le p q
    cases p <;> cases q <;> simp [Rose.le, RelEmbedding.coe_mk]

def roseCopyRealization (a : α) :=
  (orderNerveRealizationMap (roseCopy a) (roseCopy a).monotone).hom

def orderRoseBase α : orderNerveRealization (Rose α) :=
  orderNerveRealizationVertex Rose.base

theorem realizedMap_vertex {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (f : P → Q) hf p :
    orderNerveRealizationMap f hf (orderNerveRealizationVertex p) =
      orderNerveRealizationVertex (f p) := by
  have h := congrArg (fun k : TopCat.of (SimplexCategory.toTop.obj ⦋0⦌) ⟶
      orderNerveRealization Q => k default)
    (orderNerveRealizationSimplex_natural f hf (ComposableArrows.mk₀ p))
  exact h

@[simp] theorem roseCopyRealization_base a :
    roseCopyRealization a (orderRoseBase PUnit) = orderRoseBase α :=
  realizedMap_vertex (roseCopy a) (roseCopy a).monotone Rose.base

theorem roseCopyRealization_injective (a : α) : Function.Injective (roseCopyRealization a) :=
  orderNerveRealizationMap_injective (roseCopy a) (roseCopy a).monotone (roseCopy a).injective

theorem rose_le_base (p : Rose α) (hp : p ≤ .base) : p = .base := by
  cases p with
  | base => rfl
  | mid a => exact hp.elim
  | edg a b => exact hp.elim

theorem rose_le_mid_has_copy (a : α) p (hp : p ≤ .mid a) :
    ∃ q, roseCopy a q = p := by
  cases p with
  | base => exact hp.elim
  | mid b => exact ⟨.mid PUnit.unit, congrArg Rose.mid hp.symm⟩
  | edg b s => exact hp.elim

theorem rose_le_edg_has_copy (a : α) b p
    (hp : p ≤ .edg a b) : ∃ q, roseCopy a q = p := by
  cases p with
  | base => exact ⟨.base, rfl⟩
  | mid c => exact ⟨.mid PUnit.unit, congrArg Rose.mid hp.symm⟩
  | edg c s =>
      change c = a ∧ s = b at hp
      exact ⟨.edg PUnit.unit s, congrArg (fun c => Rose.edg c s) hp.1.symm⟩

theorem roseSimplex_copy_lift {n : SimplexCategory}
    s (a : α)
    (hs : ∀ i, ∃ p, roseCopy a p = s.obj i) :
    ∃ t : (nerve (Rose PUnit)).obj (Opposite.op n),
      (nerveMap (roseCopy a).monotone.functor).app _ t = s := by
  choose p hp using hs
  let t :=
    (show Monotone p from fun i j hij =>
      (roseCopy a).le_iff_le.mp (by
        rw [hp, hp]
        exact leOfHom (s.map (homOfLE hij)))).functor
  exact ⟨t, CategoryTheory.Functor.ext hp⟩

theorem roseSimplex_cases {n : SimplexCategory}
    s :
    (∀ i, s.obj i = .base) ∨
      ∃ (a : α) (t : (nerve (Rose PUnit)).obj (Opposite.op n)),
        (nerveMap (roseCopy a).monotone.functor).app _ t = s := by
  let last := Fin.last n.len
  have hle i :=
    leOfHom (s.map (homOfLE (Fin.le_last i)))
  cases he : s.obj last with
  | base => exact Or.inl fun i => rose_le_base _ (he ▸ hle i)
  | mid a =>
      obtain ⟨t, ht⟩ := roseSimplex_copy_lift s a
        fun i => rose_le_mid_has_copy a _ (he ▸ hle i)
      grind
  | edg a b =>
      obtain ⟨t, ht⟩ := roseSimplex_copy_lift s a
        fun i => rose_le_edg_has_copy a b _ (he ▸ hle i)
      exact Or.inr ⟨a, t, ht⟩

theorem constantSimplex_vertex {P : Type} [PartialOrder P]
    {n : SimplexCategory} s p
    (hs : ∀ i, s.obj i = p) (z : SimplexCategory.toTop.obj n) :
    orderNerveRealizationSimplex P s z = orderNerveRealizationVertex p := by
  apply orderNerveRealizationCoordinates_injective P
  funext q
  rw [orderNerveRealizationCoordinates_simplex, orderNerveRealizationCoordinates_vertex]
  change (∑ i, z.down.weights i * (if s.obj i = q then 1 else 0)) = _
  simp_all

theorem orderRoseRealization_continuous_iff {X : Type*} [TopologicalSpace X]
    (f : orderNerveRealization (Rose α) → X) :
    Continuous f ↔ ∀ a, Continuous (f ∘ roseCopyRealization a) := by
  constructor
  · intro hf a
    exact hf.comp (roseCopyRealization a).continuous
  · intro hf
    apply (orderNerveRealization_continuous_iff (Rose α) f).mpr
    intro n s
    rcases roseSimplex_cases s with hs | ⟨a, t, ht⟩
    · have he : f ∘ orderNerveRealizationSimplex (Rose α) s =
          fun _ => f (orderRoseBase α) :=
        funext fun z => congrArg f (constantSimplex_vertex s .base hs z)
      rw [he]
      exact continuous_const
    · have he : roseCopyRealization a ∘ orderNerveRealizationSimplex (Rose PUnit) t =
          orderNerveRealizationSimplex (Rose α) s := by
        funext z
        have h := congrArg (fun k => k z)
          (orderNerveRealizationSimplex_natural (roseCopy a) (roseCopy a).monotone t)
        simpa only [ht, roseCopyRealization, TopCat.comp_app, Function.comp_apply] using h
      rw [← he]
      exact (hf a).comp (orderNerveRealizationSimplex (Rose PUnit) t).hom.continuous

theorem orderRoseRealization_cases x :
    x = orderRoseBase α ∨ ∃ a u, roseCopyRealization a u = x := by
  obtain ⟨n, s, z, rfl⟩ := orderNerveRealizationSimplex_jointly_surjective (Rose α) x
  rcases roseSimplex_cases s with hs | ⟨a, t, ht⟩
  · exact Or.inl (constantSimplex_vertex s .base hs z)
  · right
    refine ⟨a, orderNerveRealizationSimplex (Rose PUnit) t z, ?_⟩
    have h := congrArg (fun k => k z)
      (orderNerveRealizationSimplex_natural (roseCopy a) (roseCopy a).monotone t)
    simpa only [ht, roseCopyRealization, TopCat.comp_app, Function.comp_apply] using h

theorem roseCopy_outside {a b : α} (hab : a ≠ b) q
    (hq : q ≠ .base) : roseCopy a q ∉ Set.range (roseCopy b) := by
  rintro ⟨p, hp⟩
  cases q <;> cases p <;> simp_all [roseCopy, RelEmbedding.coe_mk]

theorem smallRose_eq_base x
    (hx : ∀ q, q ≠ .base → orderNerveRealizationCoordinates (Rose PUnit) x q = 0) :
    x = orderRoseBase PUnit := by
  letI : Fintype (Rose PUnit) := Fintype.ofFinite _
  have hb : orderNerveRealizationCoordinates (Rose PUnit) x .base = 1 := by
    calc
      orderNerveRealizationCoordinates (Rose PUnit) x .base =
          ∑ q : Rose PUnit, orderNerveRealizationCoordinates (Rose PUnit) x q :=
        (Fintype.sum_eq_single Rose.base hx).symm
      _ = 1 := orderNerveRealizationCoordinates_sum x
  apply orderNerveRealizationCoordinates_injective (Rose PUnit)
  grind [orderRoseBase, orderNerveRealizationCoordinates_vertex]

theorem roseCopyRealization_intersection {a b : α} (hab : a ≠ b)
    x y
    (h : roseCopyRealization a x = roseCopyRealization b y) :
    x = orderRoseBase PUnit ∧ y = orderRoseBase PUnit := by
  have oneSide {a b : α} (hab : a ≠ b) x y
      (h : roseCopyRealization a x = roseCopyRealization b y) :
      x = orderRoseBase PUnit := by
    apply smallRose_eq_base
    intro q hq
    have hc := congrArg (fun z => orderNerveRealizationCoordinates (Rose α) z (roseCopy a q)) h
    simpa [roseCopyRealization, orderNerveRealizationCoordinates_map_injective (roseCopy a) (roseCopy a).monotone (roseCopy a).injective] using hc.trans (orderNerveRealizationCoordinates_map_outside (roseCopy b) (roseCopy b).monotone y (roseCopy a q) (roseCopy_outside hab q hq))
  grind

end

/-! The concrete cyclic order of the four vertices in one rose circle.
This fixes the positive generator orientation before passing to realization. -/

def roseFourVertex : Fin 4 → Rose PUnit :=
  ![.base, .edg PUnit.unit false, .mid PUnit.unit, .edg PUnit.unit true]

theorem roseFourVertex_injective : Function.Injective roseFourVertex := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [roseFourVertex]

theorem roseFourVertex_surjective : Function.Surjective roseFourVertex := by
  intro p
  cases p with
  | base => exact ⟨0, rfl⟩
  | mid a => cases a; exact ⟨2, rfl⟩
  | edg a b =>
      cases a
      cases b
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩

def roseFourVertexEquiv :=
  Equiv.ofBijective roseFourVertex ⟨roseFourVertex_injective, roseFourVertex_surjective⟩

open Comb RelativeAttachment ClassicalGraphModel Topology
open scoped unitInterval
variable (α : Type) (L : Path (orderRoseBase PUnit) (orderRoseBase PUnit))
  (hsur : Function.Surjective L)
  (hfiber : ∀ s t : I, L s = L t →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))

/-! A once-traversed four-vertex order circle gives the exact disk-graph
realization of an arbitrary rose. Continuity of the inverse uses the genuine
weak topology, so the generator set may be infinite. -/

def roseDiskLoopMap : C(DiskFamily α (Fin 1 → ℝ),
    orderNerveRealization (Rose α)) where
  toFun d := roseCopyRealization d.1 (L (graphDiskHomeomorph.symm d.2))
  continuous_toFun := continuous_sigma fun a =>
    (roseCopyRealization a).continuous.comp (L.continuous.comp graphDiskHomeomorph.symm.continuous)

def diskRoseToOrderRose :=
  desc (roseAttaching α) (boundaryFamilyInclusion α (Fin 1 → ℝ))
    (ContinuousMap.const _ (orderRoseBase α)) (roseDiskLoopMap α L) (by
      rintro ⟨a, b⟩
      rcases graphBoundary_cases b with rfl | rfl
      · change orderRoseBase α = roseCopyRealization a
          (L (graphDiskHomeomorph.symm (unitBoundaryInclusion _ graphBoundaryNeg)))
        rw [graphDiskHomeomorph_symm_neg, L.source, roseCopyRealization_base]
      · change orderRoseBase α = roseCopyRealization a
          (L (graphDiskHomeomorph.symm (unitBoundaryInclusion _ graphBoundaryPos)))
        rw [graphDiskHomeomorph_symm_pos, L.target, roseCopyRealization_base])

@[simp] theorem diskRoseToOrderRose_vertex :
    diskRoseToOrderRose α L (roseVertex α) = orderRoseBase α := rfl

@[simp] theorem diskRoseToOrderRose_cell a d :
    diskRoseToOrderRose α L (cell (roseAttaching α) (boundaryFamilyInclusion α _) ⟨a, d⟩) =
      roseCopyRealization a (L (graphDiskHomeomorph.symm d)) := desc_cell ..

theorem diskRoseToOrderRose_interval a t :
    diskRoseToOrderRose α L
      (cell (roseAttaching α) (boundaryFamilyInclusion α _) ⟨a, graphDiskHomeomorph t⟩) =
      roseCopyRealization a (L t) := by
  rw [diskRoseToOrderRose_cell, Homeomorph.symm_apply_apply]

theorem freshParameter_ne_endpoints
    (d : {d : DiskFamily α (Fin 1 → ℝ) // d ∉ Set.range (boundaryFamilyInclusion α _)}) :
    graphDiskHomeomorph.symm d.val.2 ≠ 0 ∧ graphDiskHomeomorph.symm d.val.2 ≠ 1 := by
  constructor
  · intro ht
    apply d.property
    refine ⟨⟨d.val.1, graphBoundaryNeg⟩, ?_⟩
    change Sigma.mk d.val.1 (unitBoundaryInclusion _ graphBoundaryNeg) = d.val
    cases d with
    | mk d hd =>
      cases d with
      | mk a x =>
        dsimp at ht ⊢
        apply congrArg (Sigma.mk a)
        rw [← graphDiskHomeomorph_zero, ← ht, Homeomorph.apply_symm_apply]
  · intro ht
    apply d.property
    refine ⟨⟨d.val.1, graphBoundaryPos⟩, ?_⟩
    change Sigma.mk d.val.1 (unitBoundaryInclusion _ graphBoundaryPos) = d.val
    cases d with
    | mk d hd =>
      cases d with
      | mk a x =>
        dsimp at ht ⊢
        apply congrArg (Sigma.mk a)
        rw [← graphDiskHomeomorph_one, ← ht, Homeomorph.apply_symm_apply]

section

include hfiber

theorem traversal_eq_base {t : I} (h : L t = orderRoseBase PUnit) : t = 0 ∨ t = 1 := by
  rcases hfiber t 0 (h.trans L.source.symm) with ht | ht | ht
  · exact Or.inl ht
  · exact Or.inl ht.1
  · exact Or.inr ht.1

theorem freshImage_ne_base
    (d : {d : DiskFamily α (Fin 1 → ℝ) // d ∉ Set.range (boundaryFamilyInclusion α _)}) :
    roseCopyRealization d.val.1 (L (graphDiskHomeomorph.symm d.val.2)) ≠ orderRoseBase α := by
  intro h
  have he : L (graphDiskHomeomorph.symm d.val.2) = orderRoseBase PUnit :=
    roseCopyRealization_injective d.val.1 (h.trans (roseCopyRealization_base d.val.1).symm)
  exact (traversal_eq_base L hfiber he).elim
    (freshParameter_ne_endpoints α d).1 (freshParameter_ne_endpoints α d).2

end

theorem diskRoseToOrderRose_fresh
    d :
    diskRoseToOrderRose α L (Sum.inr d) =
      roseCopyRealization d.val.1 (L (graphDiskHomeomorph.symm d.val.2)) := rfl

include hsur hfiber in
theorem diskRoseToOrderRose_bijective : Function.Bijective (diskRoseToOrderRose α L) := by
  constructor
  · intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subsingleton.elim x y)
      | inr y =>
        have hy : diskRoseToOrderRose α L (Sum.inl x) = orderRoseBase α := rfl
        rw [hy, diskRoseToOrderRose_fresh] at h
        exact (freshImage_ne_base α L hfiber y h.symm).elim
    | inr x =>
      cases y with
      | inl y =>
        have hy : diskRoseToOrderRose α L (Sum.inl y) = orderRoseBase α := rfl
        rw [hy, diskRoseToOrderRose_fresh] at h
        exact (freshImage_ne_base α L hfiber x h).elim
      | inr y =>
        rw [diskRoseToOrderRose_fresh, diskRoseToOrderRose_fresh] at h
        by_cases ha : x.val.1 = y.val.1
        · rw [← ha] at h
          have ht := roseCopyRealization_injective x.val.1 h
          rcases hfiber _ _ ht with ht | ht | ht
          · apply congrArg Sum.inr
            apply Subtype.ext
            exact Sigma.ext ha (heq_of_eq (graphDiskHomeomorph.symm.injective ht))
          · exact ((freshParameter_ne_endpoints α x).1 ht.1).elim
          · exact ((freshParameter_ne_endpoints α x).2 ht.1).elim
        · have hx := (roseCopyRealization_intersection ha _ _ h).1
          exact ((traversal_eq_base L hfiber hx).elim
            (freshParameter_ne_endpoints α x).1 (freshParameter_ne_endpoints α x).2).elim
  · intro x
    rcases orderRoseRealization_cases x with rfl | ⟨a, u, rfl⟩
    · exact ⟨roseVertex α, diskRoseToOrderRose_vertex α L⟩
    · obtain ⟨t, rfl⟩ := hsur u
      exact ⟨cell (roseAttaching α) (boundaryFamilyInclusion α _) ⟨a, graphDiskHomeomorph t⟩,
        diskRoseToOrderRose_interval α L a t⟩

def diskRoseOrderHomeomorphOfTraversal :
    ClassicalGraphModel.Rose α ≃ₜ orderNerveRealization (Rose α) := by
  let e := Equiv.ofBijective (diskRoseToOrderRose α L)
    (diskRoseToOrderRose_bijective α L hsur hfiber)
  refine { toEquiv := e
           continuous_toFun := (diskRoseToOrderRose α L).continuous
           continuous_invFun := ?_ }
  apply (orderRoseRealization_continuous_iff e.symm).mpr
  intro a
  have hq := L.continuous.isClosedMap.isQuotientMap L.continuous hsur
  apply hq.continuous_iff.mpr
  have he : (e.symm ∘ roseCopyRealization a) ∘ L =
      fun t => cell (roseAttaching α) (boundaryFamilyInclusion α _) ⟨a, graphDiskHomeomorph t⟩ := by
    funext t
    apply e.injective
    dsimp only [Function.comp_apply]
    rw [e.apply_symm_apply]
    exact (diskRoseToOrderRose_interval α L a t).symm
  rw [he]
  exact (cell_continuous (roseAttaching α) _).comp
    (continuous_sigmaMk.comp
      graphDiskHomeomorph.continuous)

theorem diskRoseOrderHomeomorphOfTraversal_interval a t :
    diskRoseOrderHomeomorphOfTraversal α L hsur hfiber
      (cell (roseAttaching α) (boundaryFamilyInclusion α _) ⟨a, graphDiskHomeomorph t⟩) =
      roseCopyRealization a (L t) := diskRoseToOrderRose_interval α L a t

end FiniteChains.PresModel

namespace FiniteChains.Comb

section

open scoped unitInterval Topology
open ContinuousEdgeWords CategoryTheory Simplicial
variable {P : Type} [PartialOrder P]

/-! Actual affine realization of composable order-edge words, with exact
monotone-map naturality. -/

def affineOrderWordPath l {a b : P}
    (hl : IsPath (orderCx P).src (orderCx P).tgt l a b) :=
  realize (orderCx P).src (orderCx P).tgt (orderNerveRealizationVertex (P := P))
    (fun e => orderNerveAffineEdgePath e.property) l hl

theorem affineGermPath_coordinates g t p :
    orderNerveRealizationCoordinates P
      (germPath (orderCx P).src (orderCx P).tgt (orderNerveRealizationVertex (P := P))
        (fun e => orderNerveAffineEdgePath e.property) g t) p =
      (1 - t) * (if germSrc (orderCx P).src (orderCx P).tgt g = p then 1 else 0) +
        t * (if germTgt (orderCx P).src (orderCx P).tgt g = p then 1 else 0) := by
  rcases g with ⟨e, b⟩
  cases b
  · simp only [germPath, Path.symm_apply, Function.comp_apply, orderNerveAffineEdgePath_coordinates,
      unitInterval.coe_symm_eq, germSrc_false, germTgt_false]
    ring
  · exact orderNerveAffineEdgePath_coordinates e.property t p

theorem comparablePath_homotopic_single {a b : P} (h : a ≤ b ∨ b ≤ a)
    g
    hs
    ht :
    (orderNerveComparablePath h).Homotopic (affineOrderWordPath [g] ⟨hs, ht⟩) := by
  subst a
  subst b
  have he : orderNerveComparablePath h =
      germPath (orderCx P).src (orderCx P).tgt (orderNerveRealizationVertex (P := P))
        (fun e => orderNerveAffineEdgePath e.property) g := by
    apply Path.ext
    funext t
    apply orderNerveRealizationCoordinates_injective P
    funext p
    erw [orderNerveComparablePath_coordinates, affineGermPath_coordinates]
  erw [he]
  exact (Path.Homotopic.trans_refl _).symm

theorem affineWord_map_vertex {Q : Type} [PartialOrder Q]
    (f : P → Q) hf p :
    orderNerveRealizationMap f hf (orderNerveRealizationVertex p) =
      orderNerveRealizationVertex (f p) := congrArg (fun k : TopCat.of (SimplexCategory.toTop.obj ⦋0⦌) ⟶
      orderNerveRealization Q => k default)
    (orderNerveRealizationSimplex_natural f hf (ComposableArrows.mk₀ p))

theorem affineGermPath_map {Q : Type} [PartialOrder Q]
    f hf g t :
    orderNerveRealizationMap f hf
      (germPath (orderCx P).src (orderCx P).tgt (orderNerveRealizationVertex (P := P))
        (fun e => orderNerveAffineEdgePath e.property) g t) =
      germPath (orderCx Q).src (orderCx Q).tgt (orderNerveRealizationVertex (P := Q))
        (fun e => orderNerveAffineEdgePath e.property)
        ((orderCxMap f hf).onE g.1, g.2) t := by
  rcases g with ⟨e, b⟩
  cases b
  · change orderNerveRealizationMap f hf
      (orderNerveAffineEdgePath e.property (unitInterval.symm t)) =
        orderNerveAffineEdgePath (hf e.property) (unitInterval.symm t)
    simpa only [orderNerveComparablePath, dif_pos e.property, dif_pos (hf e.property)] using
      orderNerveComparablePath_natural f hf (Or.inl e.property)
        (Or.inl (hf e.property)) (unitInterval.symm t)
  · change orderNerveRealizationMap f hf (orderNerveAffineEdgePath e.property t) =
      orderNerveAffineEdgePath (hf e.property) t
    simpa only [orderNerveComparablePath, dif_pos e.property, dif_pos (hf e.property)] using
      orderNerveComparablePath_natural f hf (Or.inl e.property) (Or.inl (hf e.property)) t

theorem affineOrderWordPath_map {Q : Type} [PartialOrder Q]
    (f : P → Q) hf l {a b : P}
    (hl : IsPath (orderCx P).src (orderCx P).tgt l a b) t :
    orderNerveRealizationMap f hf (affineOrderWordPath l hl t) =
      affineOrderWordPath (mapPath (orderCxMap f hf) l)
        (isPath_mapPath (orderCxMap f hf) hl) t := by
  induction l generalizing a t with
  | nil =>
    cases hl
    exact affineWord_map_vertex f hf b
  | cons g l ih =>
    obtain ⟨rfl, ht⟩ := hl
    simp only [affineOrderWordPath, realize, mapPath, List.map_cons, Path.trans_apply, Path.cast_coe]
    split_ifs with hhalf
    · exact affineGermPath_map f hf g _
    · rcases g with ⟨e, direction⟩
      cases direction <;> simpa only [affineOrderWordPath, mapPath] using
        ih ht ⟨2 * t - 1, by constructor <;> linarith [t.property.1, t.property.2]⟩

end

/-! Realizing an explicitly enumerated finite rank-one poset cycle gives
an actual topological circle. -/

open scoped unitInterval in
open Set Topology in
open RelativeAttachment in
structure FinitePosetCycle (P : Type) [PartialOrder P] (n : ℕ) where
  positive : 0 < n
  vertex : Fin (n + 2) ≃ P
  consecutive : ∀ i : Fin (n + 1),
    vertex i.castSucc ≤ vertex i.succ ∨ vertex i.succ ≤ vertex i.castSucc
  closing : vertex (Fin.last (n + 1)) ≤ vertex 0 ∨ vertex 0 ≤ vertex (Fin.last (n + 1))
  edges : ∀ a b : P, a ≠ b → (a ≤ b ∨ b ≤ a) →
    (∃ i : Fin (n + 1), (a = vertex i.castSucc ∧ b = vertex i.succ) ∨
      (b = vertex i.castSucc ∧ a = vertex i.succ)) ∨
    (a = vertex (Fin.last (n + 1)) ∧ b = vertex 0) ∨
      (b = vertex (Fin.last (n + 1)) ∧ a = vertex 0)
  height : P → ℕ
  height_strict : StrictMono height
  height_le : ∀ p, height p ≤ 1

end FiniteChains.Comb

namespace FiniteChains.Comb.FinitePosetCycle

open scoped unitInterval
open Set Topology
open RelativeAttachment
variable {P : Type} [PartialOrder P] {n : ℕ} (C : FinitePosetCycle P n)

def edge i := orderNerveComparablePath (C.consecutive i)

def lastEdge := orderNerveComparablePath C.closing

theorem edge_coordinates i t p :
    orderNerveRealizationCoordinates P (C.edge i t) p =
      (1 - t) * (if C.vertex i.castSucc = p then 1 else 0) +
        t * (if C.vertex i.succ = p then 1 else 0) :=
  orderNerveComparablePath_coordinates ..

theorem lastEdge_coordinates t p :
    orderNerveRealizationCoordinates P (C.lastEdge t) p =
      (1 - t) * (if C.vertex (Fin.last (n + 1)) = p then 1 else 0) +
        t * (if C.vertex 0 = p then 1 else 0) :=
  orderNerveComparablePath_coordinates ..

theorem vne {i j : Fin (n + 2)} (h : i.val ≠ j.val) : C.vertex i ≠ C.vertex j :=
  fun he => h (congrArg Fin.val (C.vertex.injective he))

theorem edge_injective i : Function.Injective (C.edge i) :=
  orderNerveComparablePath_injective _ (C.vne (by simp))

theorem lastEdge_injective : Function.Injective C.lastEdge :=
  orderNerveComparablePath_injective _ (C.vne (by simp))

theorem edge_meet i j (hij : i < j) s t
    (h : C.edge i s = C.edge j t) : s = 1 ∧ t = 0 := by
  have hij' : i.val < j.val := hij
  have hi0 := congrArg (fun z => orderNerveRealizationCoordinates P z (C.vertex i.castSucc)) h
  have hj1 := congrArg (fun z => orderNerveRealizationCoordinates P z (C.vertex j.succ)) h
  have hi : C.vertex i.succ ≠ C.vertex i.castSucc := C.vne (by simp)
  have hji : C.vertex j.castSucc ≠ C.vertex i.castSucc := C.vne (by simpa using ne_of_gt hij')
  have hji' : C.vertex j.succ ≠ C.vertex i.castSucc := C.vne (by dsimp; omega)
  have hij₁ : C.vertex i.castSucc ≠ C.vertex j.succ := C.vne (by dsimp; omega)
  have hij₂ : C.vertex i.succ ≠ C.vertex j.succ := C.vne (by dsimp; omega)
  have hj : C.vertex j.castSucc ≠ C.vertex j.succ := C.vne (by simp)
  simp only [edge_coordinates, ite_true, if_neg hi, if_neg hji, if_neg hji',
    mul_one, mul_zero, add_zero] at hi0
  simp only [edge_coordinates, ite_true, if_neg hij₁, if_neg hij₂, if_neg hj,
    mul_one, mul_zero, zero_add, add_zero] at hj1
  exact ⟨Subtype.ext (show (s : ℝ) = 1 by linarith),
    Subtype.ext (show (t : ℝ) = 0 by linarith)⟩

def «prefix» :=
  arcConcat n (orderNerveRealizationVertex ∘ C.vertex) C.edge

theorem prefix_injective : Function.Injective C.prefix :=
  arcConcat_injective n _ _ C.edge_injective C.edge_meet

theorem prefix_meet_last s t (h : C.prefix s = C.lastEdge t) :
    C.prefix s = orderNerveRealizationVertex (C.vertex 0) ∨
      C.prefix s = orderNerveRealizationVertex (C.vertex (Fin.last (n + 1))) := by
  obtain ⟨i, u, hu⟩ := (arcConcat_range n (orderNerveRealizationVertex ∘ C.vertex)
    C.edge _).mp ⟨s, rfl⟩
  have he := hu.trans h
  by_cases hi : i.val = 0
  · have hc := (C.edge_coordinates i u (C.vertex (Fin.last (n + 1)))).symm.trans
      ((congrArg (fun z => orderNerveRealizationCoordinates P z
        (C.vertex (Fin.last (n + 1)))) he).trans
          (C.lastEdge_coordinates t (C.vertex (Fin.last (n + 1)))))
    have h₀ : C.vertex i.castSucc ≠ C.vertex (Fin.last (n + 1)) := C.vne (by dsimp; omega)
    have h₁ : C.vertex i.succ ≠ C.vertex (Fin.last (n + 1)) := C.vne (by
      have hn := C.positive
      dsimp
      omega)
    have hz : C.vertex 0 ≠ C.vertex (Fin.last (n + 1)) := C.vne (by simp)
    simp only [if_neg h₀, if_neg h₁, if_neg hz,
      ite_true, mul_zero, mul_one, add_zero] at hc
    have ht : t = 1 := Subtype.ext (show (t : ℝ) = 1 by linarith)
    exact Or.inl (h.trans (by rw [ht]; exact C.lastEdge.target))
  · have hc := (C.edge_coordinates i u (C.vertex 0)).symm.trans
      ((congrArg (fun z => orderNerveRealizationCoordinates P z (C.vertex 0)) he).trans
        (C.lastEdge_coordinates t (C.vertex 0)))
    have h₀ : C.vertex i.castSucc ≠ C.vertex 0 := C.vne (by simpa using hi)
    have h₁ : C.vertex i.succ ≠ C.vertex 0 := C.vne (by simp)
    have hz : C.vertex (Fin.last (n + 1)) ≠ C.vertex 0 := C.vne (by simp)
    simp only [if_neg h₀, if_neg h₁, if_neg hz,
      ite_true, mul_zero, mul_one, zero_add, add_zero] at hc
    have ht : t = 0 := Subtype.ext (show (t : ℝ) = 0 by linarith)
    exact Or.inr (h.trans (by rw [ht]; exact C.lastEdge.source))

def traversal := C.prefix.trans C.lastEdge

theorem traversal_fiber s t (h : C.traversal s = C.traversal t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) :=
  path_trans_loop_fiber C.prefix C.lastEdge C.prefix_injective C.lastEdge_injective
    C.prefix_meet_last h

section

include C

theorem height_ne {a b : P} (hne : a ≠ b) (h : a ≤ b ∨ b ≤ a) :
    C.height a ≠ C.height b := by
  rcases h with h | h
  · exact ne_of_lt (C.height_strict (lt_of_le_of_ne h hne))
  · exact (ne_of_lt (C.height_strict (lt_of_le_of_ne h hne.symm))).symm

theorem support_pair [Fintype P] x :
    ∃ a b : P, a ≠ b ∧ (a ≤ b ∨ b ≤ a) ∧
      ∀ p, p ≠ a → p ≠ b → orderNerveRealizationCoordinates P x p = 0 := by
  let c := orderNerveRealizationCoordinates P x
  have hpositive : ∃ a, 0 < c a := by
    by_contra hn
    push_neg at hn
    have hs : ∑ a, c a ≤ 0 := Finset.sum_nonpos fun a _ => hn a
    have he := orderNerveRealizationCoordinates_sum x
    linarith
  obtain ⟨a, ha⟩ := hpositive
  have hc := orderNerveRealizationCoordinates_support_chain x
  by_cases hb : ∃ b, b ≠ a ∧ 0 < c b
  · obtain ⟨b, hba, hb⟩ := hb
    have hab := hc ha hb hba.symm
    refine ⟨a, b, hba.symm, hab, ?_⟩
    intro p hpa hpb
    apply le_antisymm _ (orderNerveRealizationCoordinates_nonneg x p)
    by_contra hp
    have hp' := lt_of_not_ge hp
    have h₁ := C.height_ne hba.symm hab
    have h₂ := C.height_ne hpa (hc hp' ha hpa)
    have h₃ := C.height_ne hpb (hc hp' hb hpb)
    have ha₁ := C.height_le a
    have hb₁ := C.height_le b
    have hp₁ := C.height_le p
    omega
  · have hz : ∀ p, p ≠ a → c p = 0 := by
      intro p hpa
      apply le_antisymm _ (orderNerveRealizationCoordinates_nonneg x p)
      exact le_of_not_gt fun hp => hb ⟨p, hpa, hp⟩
    let k := C.vertex.symm a
    by_cases hk : k = Fin.last (n + 1)
    · have he :=
        (congrArg C.vertex hk).symm.trans (C.vertex.apply_symm_apply a)
      refine ⟨a, C.vertex 0, ?_, ?_, fun p hpa _ => hz p hpa⟩
      · rw [← he]
        exact C.vne (by simp)
      · rw [← he]
        exact C.closing
    · obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hk
      have he :=
        (congrArg C.vertex hi).trans (C.vertex.apply_symm_apply a)
      refine ⟨a, C.vertex i.succ, ?_, ?_, fun p hpa _ => hz p hpa⟩
      · rw [← he]
        exact C.vne (by simp)
      · rw [← he]
        exact C.consecutive i

end

theorem traversal_surjective : Function.Surjective C.traversal := by
  letI := Fintype.ofEquiv (Fin (n + 2)) C.vertex
  intro x
  obtain ⟨a, b, hne, hab, hs⟩ := C.support_pair x
  rcases C.edges a b hne hab with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨t, ht⟩ := orderNerveComparablePath_of_support (C.consecutive i)
      (C.vne (by simp)) x hs
    change x ∈ Set.range (C.prefix.trans C.lastEdge)
    rw [Path.trans_range]
    exact Or.inl ((arcConcat_range n (orderNerveRealizationVertex ∘ C.vertex) C.edge x).mpr
      ⟨i, t, ht⟩)
  · obtain ⟨t, ht⟩ := orderNerveComparablePath_of_support (C.consecutive i)
      (C.vne (by simp)) x fun p h₀ h₁ => hs p h₁ h₀
    change x ∈ Set.range (C.prefix.trans C.lastEdge)
    rw [Path.trans_range]
    exact Or.inl ((arcConcat_range n (orderNerveRealizationVertex ∘ C.vertex) C.edge x).mpr
      ⟨i, t, ht⟩)
  · obtain ⟨t, ht⟩ := orderNerveComparablePath_of_support C.closing
      (C.vne (by simp)) x hs
    change x ∈ Set.range (C.prefix.trans C.lastEdge)
    rw [Path.trans_range]
    exact Or.inr ⟨t, ht⟩
  · obtain ⟨t, ht⟩ := orderNerveComparablePath_of_support C.closing
      (C.vne (by simp)) x fun p h₀ h₁ => hs p h₁ h₀
    change x ∈ Set.range (C.prefix.trans C.lastEdge)
    rw [Path.trans_range]
    exact Or.inr ⟨t, ht⟩

def boundaryHomeomorph :=
  (simpleLoopBoundaryHomeomorph C.traversal C.traversal_surjective C.traversal_fiber).symm

end FiniteChains.Comb.FinitePosetCycle

namespace FiniteChains.PresModel

open Comb RelativeAttachment ClassicalGraphModel
open scoped unitInterval

/-! The actual arbitrary order rose is homeomorphic to the actual bouquet
of one-dimensional disks. The four-edge generator orientation is retained. -/

def roseRank : Rose PUnit → ℕ
  | .base => 0
  | .mid _ => 0
  | .edg .. => 1

theorem roseRank_strictMono : StrictMono roseRank := by
  intro p q hpq
  have hn := ne_of_lt hpq
  have hl := hpq.le
  change Rose.le p q at hl
  cases p <;> cases q <;> simp_all [Rose.le, roseRank]

def roseFourCycle : FinitePosetCycle (Rose PUnit) 2 where
  positive := by decide
  vertex := roseFourVertexEquiv
  consecutive i := by
    change Rose.le (roseFourVertex i.castSucc) (roseFourVertex i.succ) ∨
      Rose.le (roseFourVertex i.succ) (roseFourVertex i.castSucc)
    fin_cases i <;> simp [roseFourVertex, Rose.le]
  closing := by
    change Rose.le (roseFourVertex (Fin.last 3)) (roseFourVertex 0) ∨
      Rose.le (roseFourVertex 0) (roseFourVertex (Fin.last 3))
    simp [roseFourVertex, Rose.le]
  edges a b hne hab := by
    obtain ⟨i, rfl⟩ := roseFourVertex_surjective a
    obtain ⟨j, rfl⟩ := roseFourVertex_surjective b
    change Rose.le (roseFourVertex i) (roseFourVertex j) ∨
      Rose.le (roseFourVertex j) (roseFourVertex i) at hab
    fin_cases i <;> fin_cases j <;>
      simp_all [roseFourVertexEquiv, roseFourVertex, Rose.le, Fin.exists_fin_succ]
  height := roseRank
  height_strict := roseRank_strictMono
  height_le p := by cases p <;> simp [roseRank]

def orderRoseTraversal :=
  roseFourCycle.traversal

theorem orderRoseTraversal_surjective : Function.Surjective orderRoseTraversal :=
  roseFourCycle.traversal_surjective

theorem orderRoseTraversal_fiber s t (h : orderRoseTraversal s = orderRoseTraversal t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) :=
  roseFourCycle.traversal_fiber s t h

/-- No extra traversal, injectivity, or topology premise remains in this map. -/
def orderRoseRealizationHomeomorph α :=
  (diskRoseOrderHomeomorphOfTraversal α orderRoseTraversal
    orderRoseTraversal_surjective orderRoseTraversal_fiber).symm

@[simp] theorem orderRoseRealizationHomeomorph_base α :
    orderRoseRealizationHomeomorph α (orderRoseBase α) = roseVertex α := by
  apply (orderRoseRealizationHomeomorph α).symm.injective
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem orderRoseRealizationHomeomorph_interval {α : Type} a t :
    orderRoseRealizationHomeomorph α (roseCopyRealization a (orderRoseTraversal t)) =
      cell (roseAttaching α) (boundaryFamilyInclusion α _) ⟨a, graphDiskHomeomorph t⟩ := by
  apply (orderRoseRealizationHomeomorph α).symm.injective
  rw [Homeomorph.symm_apply_apply]
  exact (diskRoseOrderHomeomorphOfTraversal_interval α orderRoseTraversal
    orderRoseTraversal_surjective orderRoseTraversal_fiber a t).symm

end FiniteChains.PresModel

namespace FiniteChains.RelativeAttachment

/-! The explicit cycle boundary parametrization is natural under a map
preserving the ordered vertex enumeration. -/

open scoped unitInterval in
open Set Topology in
theorem arcConcat_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) n v w
    F
    G
    (h : ∀ i t, f (F i t) = G i t) t :
    f (arcConcat n v F t) = arcConcat n w G t := by
  induction n generalizing t with
  | zero => exact h 0 t
  | succ n ih =>
    simp only [arcConcat, Path.trans_apply]
    split_ifs
    · exact ih (v ∘ Fin.castSucc) (w ∘ Fin.castSucc)
        (fun i => F i.castSucc) (fun i => G i.castSucc)
        (fun i s => h i.castSucc s) _
    · exact h (Fin.last (n + 1)) _

end FiniteChains.RelativeAttachment

namespace FiniteChains.Comb

open scoped unitInterval in
open Set Topology in
open RelativeAttachment in
theorem orderNerveComparablePath_natural_bijective {P Q : Type}
    [PartialOrder P] [PartialOrder Q] (f : P → Q) hf
    (hb : Function.Bijective f) {a b : P} (h : a ≤ b ∨ b ≤ a)
    (h' : f a ≤ f b ∨ f b ≤ f a) t :
    orderNerveRealizationMap f hf (orderNerveComparablePath h t) =
      orderNerveComparablePath h' t := by
  apply orderNerveRealizationCoordinates_injective Q
  funext q
  obtain ⟨p, rfl⟩ := hb.2 q
  simp [orderNerveRealizationCoordinates_map_injective f hf hb.1, orderNerveComparablePath_coordinates, hb.1.eq_iff]

end FiniteChains.Comb

namespace FiniteChains.Comb.FinitePosetCycle

section

open scoped unitInterval
open Set Topology
open RelativeAttachment
variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {n : ℕ} (C : FinitePosetCycle P n)
  (D : FinitePosetCycle Q n) (f : P → Q) (hf : Monotone f) (hv : ∀ i, f (C.vertex i) = D.vertex i)

section

include hv

theorem vertex_map_bijective : Function.Bijective f := by
  constructor
  · intro a b hab
    obtain ⟨i, rfl⟩ := C.vertex.surjective a
    obtain ⟨j, rfl⟩ := C.vertex.surjective b
    simp_all
  · intro q
    obtain ⟨i, rfl⟩ := D.vertex.surjective q
    exact ⟨C.vertex i, hv i⟩

theorem edge_natural i t :
    orderNerveRealizationMap f hf (C.edge i t) = D.edge i t := by
  have h' :=
    (C.consecutive i).imp (fun h => hf h) fun h => hf h
  have h := orderNerveComparablePath_natural_bijective f hf
    (C.vertex_map_bijective D f hv) (C.consecutive i) h' t
  apply h.trans
  apply orderNerveRealizationCoordinates_injective Q
  funext q
  simp only [edge, orderNerveComparablePath_coordinates, hv]

theorem lastEdge_natural t :
    orderNerveRealizationMap f hf (C.lastEdge t) = D.lastEdge t := by
  have h' :=
    C.closing.imp (fun h => hf h) fun h => hf h
  have h := orderNerveComparablePath_natural_bijective f hf
    (C.vertex_map_bijective D f hv) C.closing h' t
  apply h.trans
  apply orderNerveRealizationCoordinates_injective Q
  funext q
  simp only [lastEdge, orderNerveComparablePath_coordinates, hv]

theorem traversal_natural t :
    orderNerveRealizationMap f hf (C.traversal t) = D.traversal t := by
  have hp := arcConcat_natural (orderNerveRealizationMap f hf) n
    (orderNerveRealizationVertex ∘ C.vertex) (orderNerveRealizationVertex ∘ D.vertex)
    C.edge D.edge (C.edge_natural D f hf hv)
  simp only [traversal, Path.trans_apply]
  split_ifs
  · exact hp _
  · exact C.lastEdge_natural D f hf hv _

end

theorem boundaryHomeomorph_traversal t :
    C.boundaryHomeomorph (C.traversal t) =
      unitBoundarySquareHomeomorph.symm (squareBoundaryTraversal t) := by
  apply C.boundaryHomeomorph.symm.injective
  rw [Homeomorph.symm_apply_apply]
  change C.traversal t = simpleLoopBoundaryHomeomorph C.traversal
    C.traversal_surjective C.traversal_fiber
      (unitBoundarySquareHomeomorph.symm (squareBoundaryTraversal t))
  simp [simpleLoopBoundaryHomeomorph, simpleLoopSquareHomeomorph_traversal]

include hv in
theorem boundaryHomeomorph_natural x :
    D.boundaryHomeomorph (orderNerveRealizationMap f hf x) = C.boundaryHomeomorph x := by
  obtain ⟨t, rfl⟩ := C.traversal_surjective x
  rw [C.traversal_natural D f hf hv, D.boundaryHomeomorph_traversal,
    C.boundaryHomeomorph_traversal]

theorem boundaryHomeomorph_natural_cast {m : ℕ} (D' : FinitePosetCycle Q m)
    hnm f' hf'
    (hv' : ∀ i, f' (C.vertex i) = D'.vertex (Fin.cast (congrArg (fun k => k + 2) hnm) i))
    x :
    D'.boundaryHomeomorph (orderNerveRealizationMap f' hf' x) = C.boundaryHomeomorph x := by
  subst m
  exact C.boundaryHomeomorph_natural D' f' hf' hv' x

end

open scoped unitInterval Topology
open RelativeAttachment ContinuousEdgeWords
variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {n : ℕ} (C : FinitePosetCycle P n)
  (f : P → Q) (hf : Monotone f)

/-! A monotone image of an explicit cycle reads its ordered edge word by
an actual endpoint-preserving path homotopy. -/

def mappedEdge i :=
  orderNerveComparablePath ((C.consecutive i).imp (fun h => hf h) fun h => hf h)

def mappedLastEdge := orderNerveComparablePath (C.closing.imp (fun h => hf h) fun h => hf h)

def mappedLoop :=
  (arcConcat n (fun i => orderNerveRealizationVertex (f (C.vertex i)))
    (C.mappedEdge f hf)).trans (C.mappedLastEdge f hf)

theorem mappedLoop_apply t :
    C.mappedLoop f hf t = orderNerveRealizationMap f hf (C.traversal t) := by
  have hp := arcConcat_natural (orderNerveRealizationMap f hf) n
    (orderNerveRealizationVertex ∘ C.vertex)
    (fun i => orderNerveRealizationVertex (f (C.vertex i))) C.edge (C.mappedEdge f hf)
    fun i s => orderNerveComparablePath_natural f hf
      (C.consecutive i) ((C.consecutive i).imp (fun h => hf h) fun h => hf h) s
  simp only [mappedLoop, traversal, Path.trans_apply]
  split_ifs
  · exact (hp _).symm
  · exact (orderNerveComparablePath_natural f hf C.closing
      (C.closing.imp (fun h => hf h) fun h => hf h) _).symm

variable (g : Fin (n + 2) → (orderCx Q).E × Bool)
  (hs : ∀ i, f (C.vertex i) = germSrc (orderCx Q).src (orderCx Q).tgt (g i))
  (ht : ∀ i : Fin (n + 1), germTgt (orderCx Q).src (orderCx Q).tgt (g i.castSucc) =
    f (C.vertex i.succ))
  (hclose : germTgt (orderCx Q).src (orderCx Q).tgt (g (Fin.last (n + 1))) = f (C.vertex 0))

def mappedWordValid : IsPath (orderCx Q).src (orderCx Q).tgt (List.ofFn g)
    (f (C.vertex 0)) (f (C.vertex 0)) := by
  rw [List.ofFn_succ', List.concat_eq_append]
  exact (isPath_ofFn _ _ (n + 1) (f ∘ C.vertex) (fun i => g i.castSucc)
    (fun i => hs i.castSucc) ht).append ⟨hs _, hclose⟩

theorem mappedLoop_homotopic_word :
    (C.mappedLoop f hf).Homotopic
      (affineOrderWordPath (List.ofFn g) (C.mappedWordValid f g hs ht hclose)) := by
  have hp := (arcConcat_homotopic_concat n
      (fun i => orderNerveRealizationVertex (f (C.vertex i))) (C.mappedEdge f hf)).trans
    (concat_homotopic_realize_ofFn (orderCx Q).src (orderCx Q).tgt
      (orderNerveRealizationVertex (P := Q)) (fun e => orderNerveAffineEdgePath e.property)
      (n + 1) (f ∘ C.vertex) (fun i => g i.castSucc) (fun i => hs i.castSucc) ht
      (C.mappedEdge f hf) (fun i => comparablePath_homotopic_single
        ((C.consecutive i).imp (fun h => hf h) (fun h => hf h)) _ (hs i.castSucc) (ht i)))
  have hl := comparablePath_homotopic_single
    (C.closing.imp (fun h => hf h) (fun h => hf h)) (g (Fin.last (n + 1)))
    (hs _) hclose
  have H := (hp.hcomp hl).trans
    (realize_append (orderCx Q).src (orderCx Q).tgt (orderNerveRealizationVertex (P := Q))
      (fun e => orderNerveAffineEdgePath (P := Q) e.property)
      (List.ofFn (fun i : Fin (n + 1) => g i.castSucc)) [g (Fin.last (n + 1))]
      (isPath_ofFn _ _ (n + 1) (f ∘ C.vertex) (fun i => g i.castSucc)
        (fun i => hs i.castSucc) ht) ⟨hs _, hclose⟩)
  have he : List.ofFn (fun i : Fin (n + 1) => g i.castSucc) ++ [g (Fin.last (n + 1))] =
      List.ofFn g := by simpa using (List.ofFn_succ' g).symm
  simp_all [mappedLoop, mappedLastEdge, affineOrderWordPath]

end FiniteChains.Comb.FinitePosetCycle

namespace FiniteChains.PresModel

open scoped unitInterval Topology

section

open Comb RelativeAttachment ContinuousEdgeWords ClassicalGraphModel
variable {A J : Type}

/-! The literal four-edge rose word and its actual continuous reading. -/

def roseGeneratorWord (a : A) :=
  [ordPos (Rose.base_le_edg a false), ordNeg (Rose.mid_le_edg a false),
    ordPos (Rose.mid_le_edg a true), ordNeg (Rose.base_le_edg a true)]

theorem roseGeneratorWord_valid a :
    IsPath (orderCx (Rose A)).src (orderCx (Rose A)).tgt (roseGeneratorWord a) .base .base :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

def roseLetterWord (p : A × Bool) :=
  if p.2 then roseGeneratorWord p.1 else revPath (roseGeneratorWord p.1)

def roseWord (l : List (A × Bool)) := l.flatMap roseLetterWord

theorem roseLetterWord_valid p :
    IsPath (orderCx (Rose A)).src (orderCx (Rose A)).tgt (roseLetterWord p) .base .base := by
  rcases p with ⟨a, b⟩
  cases b
  · exact isPath_revPath (roseGeneratorWord_valid a)
  · exact roseGeneratorWord_valid a

theorem roseWord_valid l :
    IsPath (orderCx (Rose A)).src (orderCx (Rose A)).tgt (roseWord l) .base .base := by
  induction l with
  | nil => rfl
  | cons p l ih => exact (roseLetterWord_valid p).append ih

def roseGeneratorPath (a : A) :=
  roseFourCycle.mappedLoop (roseCopy a) (roseCopy a).monotone

theorem roseGeneratorPath_apply (a : A) (t : I) :
    roseGeneratorPath a t = roseCopyRealization a (orderRoseTraversal t) :=
  roseFourCycle.mappedLoop_apply (roseCopy a) (roseCopy a).monotone t

theorem roseGeneratorPath_homotopic_word (a : A) :
    (roseGeneratorPath a).Homotopic (affineOrderWordPath (roseGeneratorWord a) (roseGeneratorWord_valid a)) := by
  let g : Fin 4 → (orderCx (Rose A)).E × Bool :=
    ![ordPos (Rose.base_le_edg a false), ordNeg (Rose.mid_le_edg a false),
      ordPos (Rose.mid_le_edg a true), ordNeg (Rose.base_le_edg a true)]
  have hs : ∀ i, roseCopy a (roseFourCycle.vertex i) =
      germSrc (orderCx (Rose A)).src (orderCx (Rose A)).tgt (g i) := by
    intro i
    fin_cases i <;> rfl
  have ht : ∀ i : Fin 3, germTgt (orderCx (Rose A)).src (orderCx (Rose A)).tgt (g i.castSucc) =
      roseCopy a (roseFourCycle.vertex i.succ) := by
    intro i
    fin_cases i <;> rfl
  have H := roseFourCycle.mappedLoop_homotopic_word (roseCopy a) (roseCopy a).monotone g hs ht rfl
  assumption

def orderRoseRead : List (A × Bool) → Path (orderRoseBase A) (orderRoseBase A)
  | [] => Path.refl _
  | (a, b) :: l => (if b then roseGeneratorPath a else (roseGeneratorPath a).symm).trans (orderRoseRead l)

theorem roseLetterWord_homotopic_read (p : A × Bool) :
    (affineOrderWordPath (roseLetterWord p) (roseLetterWord_valid p)).Homotopic
      (if p.2 then roseGeneratorPath p.1 else (roseGeneratorPath p.1).symm) := by
  rcases p with ⟨a, b⟩
  cases b
  · exact (realize_revPath (K := orderCx (Rose A)) (orderNerveRealizationVertex (P := Rose A))
      (fun e => orderNerveAffineEdgePath (P := Rose A) e.property) (roseGeneratorWord a)
      (roseGeneratorWord_valid a)).symm.trans (roseGeneratorPath_homotopic_word a).symm.symm₂
  · exact (roseGeneratorPath_homotopic_word a).symm

theorem roseWord_homotopic_read (l : List (A × Bool)) :
    (affineOrderWordPath (roseWord l) (roseWord_valid l)).Homotopic (orderRoseRead l) := by
  induction l with
  | nil => exact Path.Homotopic.refl _
  | cons p l ih =>
    exact (realize_append (orderCx (Rose A)).src (orderCx (Rose A)).tgt
      (orderNerveRealizationVertex (P := Rose A))
      (fun e => orderNerveAffineEdgePath (P := Rose A) e.property)
      (roseLetterWord p) (roseWord l) (roseLetterWord_valid p) (roseWord_valid l)).symm.trans
      ((roseLetterWord_homotopic_read p).hcomp ih)

def classicalRoseRead : List (A × Bool) → Path (roseVertex A) (roseVertex A)
  | [] => Path.refl _
  | (a, b) :: l =>
      (if b then graphEdgePath (roseAttaching A) a else (graphEdgePath (roseAttaching A) a).symm).trans
        (classicalRoseRead l)

theorem orderRoseRead_classical l t :
    orderRoseRealizationHomeomorph A (orderRoseRead l t) = classicalRoseRead l t := by
  induction l generalizing t with
  | nil => exact orderRoseRealizationHomeomorph_base A
  | cons p l ih =>
    rcases p with ⟨a, b⟩
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · simp only [orderRoseRead, classicalRoseRead, Path.trans_apply, dif_pos ht, if_pos]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Path.symm_apply,
        Function.comp_apply, roseGeneratorPath_apply]
      all_goals exact orderRoseRealizationHomeomorph_interval ..
    · simp only [orderRoseRead, classicalRoseRead, Path.trans_apply, dif_neg ht, if_neg]
      exact ih _

theorem classicalRoseRead_eq_realize l
    hl :
    classicalRoseRead l = realize (graphSrc (roseAttaching A)) (graphTgt (roseAttaching A))
      (old (roseAttaching A) (boundaryFamilyInclusion A (Fin 1 → ℝ)))
      (graphEdgePath (roseAttaching A)) l hl := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨a, b⟩
    cases b <;> simp only [classicalRoseRead, Bool.false_eq_true, ↓reduceIte,
      realize, germPath, Path.cast_rfl_rfl]
    all_goals congr 1; exact ih _

variable (w : J → List (A × Bool))

theorem mapPath_aFun_segAt j {k : ℕ} (hk : k < (w j).length) :
    mapPath (orderCxMap (aFun w) (aFun_monotone w)) (segAt w j k) = roseLetterWord (w j)[k] := by
  have hp := List.getElem?_eq_getElem hk
  have hmid : aFun w (TCirc.pt w j k CPos.cmid) = Rose.mid (w j)[k].1 := by
    simp_all [aFun_pt_cmid_of_get]
  have hL : aFun w (TCirc.pt w j k CPos.cedgL) = Rose.edg (w j)[k].1 (!(w j)[k].2) := by
    simp_all [aFun_pt_cedgL_of_get]
  have hR : aFun w (TCirc.pt w j k CPos.cedgR) = Rose.edg (w j)[k].1 (w j)[k].2 := by
    simp_all [aFun_pt_cedgR_of_get]
  rw [segAt, dif_pos hk]
  change [ordPos ((aFun_monotone w) (TCirc.cor_le_cedgL w hk)),
    ordNeg ((aFun_monotone w) (TCirc.cmid_le_cedgL w hk)),
    ordPos ((aFun_monotone w) (TCirc.cmid_le_cedgR w hk)),
    ordNeg ((aFun_monotone w) (TCirc.cor_csucc_le_cedgR w hk))] = _
  rcases he : (w j)[k] with ⟨a, b⟩
  rw [he] at hmid hL hR
  cases b
  · aesop
  · aesop

theorem mapPath_aFun_circPath j : ∀ {m : ℕ}, m ≤ (w j).length →
    mapPath (orderCxMap (aFun w) (aFun_monotone w)) (circPath w j m) = roseWord ((w j).take m) := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have hlt : m < (w j).length := by omega
    have hsplit : (w j).take (m + 1) = (w j).take m ++ [(w j)[m]] := by
      simp
    erw [mapPath_append, ih (Nat.le_of_lt hlt), mapPath_aFun_segAt w j hlt, hsplit]
    simp only [roseWord, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem mapPath_aFun_circLoop j :
    mapPath (orderCxMap (aFun w) (aFun_monotone w)) (circLoop w j) = roseWord (w j) := by
  simpa only [List.take_length, circLoop] using mapPath_aFun_circPath w j (le_refl (w j).length)

end

open ClassicalGraphModel RelativeAttachment
variable {A : Type}

/-! Free reduction and insertion of a cancelling pair give actual based
path homotopies in the literal disk rose, and hence actual homotopies of
disk attaching maps. -/

theorem classicalRoseRead_append (l m : List (A × Bool)) :
    ((classicalRoseRead l).trans (classicalRoseRead m)).Homotopic (classicalRoseRead (l ++ m)) := by
  induction l with
  | nil => exact Path.Homotopic.refl_trans _
  | cons p l ih =>
    exact (Path.Homotopic.trans_assoc ..).trans ((Path.Homotopic.refl _).hcomp ih)

theorem classicalRoseRead_cancelHead (a : A) b l :
    (classicalRoseRead ((a, b) :: (a, !b) :: l)).Homotopic (classicalRoseRead l) := by
  cases b
  · exact (Path.Homotopic.trans_assoc ..).symm.trans (((Path.Homotopic.symm_trans _).hcomp (Path.Homotopic.refl _)).trans (Path.Homotopic.refl_trans _))
  · exact (Path.Homotopic.trans_assoc ..).symm.trans (((Path.Homotopic.trans_symm _).hcomp (Path.Homotopic.refl _)).trans (Path.Homotopic.refl_trans _))

theorem classicalRoseRead_cancelPair l r (a : A) b :
    (classicalRoseRead (l ++ (a, b) :: (a, !b) :: r)).Homotopic (classicalRoseRead (l ++ r)) :=
  (classicalRoseRead_append l _).symm.trans
    (((Path.Homotopic.refl _).hcomp (classicalRoseRead_cancelHead a b r)).trans
      (classicalRoseRead_append l r))

theorem classicalRoseRead_homotopic_of_step {l m : List (A × Bool)} (h : FreeGroup.Red.Step l m) :
    (classicalRoseRead l).Homotopic (classicalRoseRead m) := by
  cases h with
  | not => exact classicalRoseRead_cancelPair ..

theorem classicalRoseRead_homotopic_of_red {l m : List (A × Bool)} (h : FreeGroup.Red l m) :
    (classicalRoseRead l).Homotopic (classicalRoseRead m) := by
  induction h with
  | refl => exact Path.Homotopic.refl _
  | tail _ hstep ih => exact ih.trans (classicalRoseRead_homotopic_of_step hstep)

/-- Equality in the free group is realized by an actual fixed-endpoint
homotopy of the continuous word paths. -/
theorem classicalRoseRead_homotopic_of_mk_eq {l m : List (A × Bool)}
    (h : FreeGroup.mk l = FreeGroup.mk m) :
    (classicalRoseRead l).Homotopic (classicalRoseRead m) := by
  obtain ⟨r, hl, hm⟩ := FreeGroup.Red.exact.mp h
  exact (classicalRoseRead_homotopic_of_red hl).trans (classicalRoseRead_homotopic_of_red hm).symm

def classicalRoseWordBoundary (l : List (A × Bool)) :=
  (squareLoopDesc (classicalRoseRead l)).comp unitBoundarySquareHomeomorph.toContinuousMap

theorem classicalRoseWordBoundary_homotopic_of_read {l m : List (A × Bool)}
    (h : (classicalRoseRead l).Homotopic (classicalRoseRead m)) :
    (classicalRoseWordBoundary l).Homotopic (classicalRoseWordBoundary m) :=
  (squareLoopDesc_homotopic h).comp
    (ContinuousMap.Homotopic.refl unitBoundarySquareHomeomorph.toContinuousMap)

theorem classicalRoseWordBoundary_homotopic_of_mk_eq {l m : List (A × Bool)}
    (h : FreeGroup.mk l = FreeGroup.mk m) :
    (classicalRoseWordBoundary l).Homotopic (classicalRoseWordBoundary m) :=
  classicalRoseWordBoundary_homotopic_of_read (classicalRoseRead_homotopic_of_mk_eq h)

end FiniteChains.PresModel

namespace FiniteChains.ClassicalGraphModel

open RelativeAttachment
open scoped unitInterval
variable {A B : Type} (f : A → B)

/-! Literal generator maps of disk roses, and exact naturality of the
order-rose homeomorphism for generator embeddings. -/

def diskRoseMap :=
  desc (roseAttaching A) (boundaryFamilyInclusion A (Fin 1 → ℝ))
    (ContinuousMap.const _ (roseVertex B))
    ⟨fun d => cell (roseAttaching B) (boundaryFamilyInclusion B _) ⟨f d.1, d.2⟩,
      continuous_sigma fun a => (cell_continuous _ _).comp
        (continuous_sigmaMk («σ» := fun _ : B => ClosedUnitBall (Fin 1 → ℝ)) (i := f a))⟩
    fun a => (cell_boundary (roseAttaching B) _
      (boundaryFamilyInclusion_isClosedEmbedding B _).injective ⟨f a.1, a.2⟩).symm

@[simp] theorem diskRoseMap_vertex : diskRoseMap f (roseVertex A) = roseVertex B := rfl

@[simp] theorem diskRoseMap_cell d :
    diskRoseMap f (cell (roseAttaching A) (boundaryFamilyInclusion A _) d) =
      cell (roseAttaching B) (boundaryFamilyInclusion B _) ⟨f d.1, d.2⟩ := desc_cell ..

end FiniteChains.ClassicalGraphModel

namespace FiniteChains.PresModel

section

open Comb ClassicalGraphModel RelativeAttachment
open scoped unitInterval
variable {A B J K : Type} {w : J → List (A × Bool)} {v : K → List (B × Bool)}
  (h : PresWordEmbedding w v)

theorem roseMapRealization_copy a x :
    orderNerveRealizationMap h.roseMap h.roseMap.monotone (roseCopyRealization a x) =
      roseCopyRealization (h.gen a) x := by
  erw [orderNerveRealizationMap_comp]
  have he : h.roseMap ∘ roseCopy a = (roseCopy (h.gen a)) := by
    funext p
    cases p <;> rfl
  have mapEq (f g : Rose PUnit → Rose B) hf hg
      (he : f = g) : orderNerveRealizationMap f hf x = orderNerveRealizationMap g hg x := by
    subst g
    rfl
  exact mapEq _ _ _ _ he

theorem orderRoseRealizationHomeomorph_natural x :
    orderRoseRealizationHomeomorph B (orderNerveRealizationMap h.roseMap h.roseMap.monotone x) =
      diskRoseMap h.gen (orderRoseRealizationHomeomorph A x) := by
  rcases orderRoseRealization_cases x with rfl | ⟨a, u, rfl⟩
  · erw [realizedMap_vertex]
    change orderRoseRealizationHomeomorph B (orderRoseBase B) = _
    simp
  · obtain ⟨t, rfl⟩ := orderRoseTraversal_surjective u
    rw [roseMapRealization_copy, orderRoseRealizationHomeomorph_interval,
      orderRoseRealizationHomeomorph_interval, diskRoseMap_cell]

end

open scoped unitInterval
open Set Topology
open Comb RelativeAttachment

/-! The actual valid relator-circle realization is homeomorphic to the
normed-circle boundary. -/

def cPosCyclicIndex : CPos ≃ Fin 4 where
  toFun
    | .cor => 0
    | .cedgL => 1
    | .cmid => 2
    | .cedgR => 3
  invFun i := ![CPos.cor, CPos.cedgL, CPos.cmid, CPos.cedgR] i
  left_inv t := by cases t <;> rfl
  right_inv i := by fin_cases i <;> rfl

variable {A J : Type} (w : J → List (A × Bool)) (j : J)

def relatorCircleProductEquiv : RelatorCircle w j ≃ Fin (w j).length × CPos where
  toFun x := (⟨x.val.2.1, x.property.2⟩, x.val.2.2)
  invFun x := relatorCirclePoint w j x.1 x.2
  left_inv x := by
    apply Subtype.ext
    exact Prod.ext x.property.1.symm rfl
  right_inv _ := rfl

def relatorCircleIndexEquiv :=
  (relatorCircleProductEquiv w j).trans
    ((Equiv.prodCongr (Equiv.refl _) cPosCyclicIndex).trans finProdFinEquiv)

variable (hn : 0 < (w j).length)

theorem relatorCircleIndex_symm_pair k t :
    (relatorCircleIndexEquiv w j).symm (finProdFinEquiv (k, t)) =
      relatorCirclePoint w j k (cPosCyclicIndex.symm t) := by
  apply (relatorCircleIndexEquiv w j).injective
  rw [Equiv.apply_symm_apply]
  change finProdFinEquiv (k, t) = finProdFinEquiv (k, cPosCyclicIndex (cPosCyclicIndex.symm t))
  rw [Equiv.apply_symm_apply]

def relatorCircleSuccessor (x : RelatorCircle w j) :=
  let k : Fin (w j).length := ⟨x.val.2.1, x.property.2⟩
  match x.val.2.2 with
  | .cor => relatorCirclePoint w j k .cedgL
  | .cedgL => relatorCirclePoint w j k .cmid
  | .cmid => relatorCirclePoint w j k .cedgR
  | .cedgR => relatorCirclePoint w j
      ⟨(k.val + 1) % (w j).length, Nat.mod_lt _ hn⟩ .cor

theorem relatorCircleSuccessor_comparable x :
    x ≤ relatorCircleSuccessor w j hn x ∨ relatorCircleSuccessor w j hn x ≤ x := by
  rcases x with ⟨⟨j', k, t⟩, hj, hk⟩
  change j' = j at hj
  subst j'
  cases t
  · exact Or.inl (TCirc.cor_le_cedgL w hk)
  · exact Or.inl (TCirc.cmid_le_cedgR w hk)
  · exact Or.inr (TCirc.cmid_le_cedgL w hk)
  · exact Or.inr (TCirc.cor_csucc_le_cedgR w hk)

theorem relatorCircle_le_neighbors a b (hne : a ≠ b) (hab : a ≤ b) :
    relatorCircleSuccessor w j hn a = b ∨ relatorCircleSuccessor w j hn b = a := by
  change a.val = b.val ∨ TCirc.lt w a.val b.val at hab
  rcases hab with he | he
  · exact (hne (Subtype.ext he)).elim
  rcases a with ⟨⟨ja, ka, ta⟩, hja, hka⟩
  rcases b with ⟨⟨jb, kb, tb⟩, hjb, hkb⟩
  change ja = j at hja
  change jb = j at hjb
  subst ja
  subst jb
  obtain ⟨_, _, ht⟩ := he
  rcases ht with ⟨rfl, rfl, hk⟩ | ⟨rfl, rfl, hk⟩ |
    ⟨rfl, rfl, hk⟩ | ⟨rfl, rfl, hk⟩
  · subst kb
    exact Or.inl rfl
  · subst kb
    exact Or.inr rfl
  · subst kb
    exact Or.inl rfl
  · subst ka
    exact Or.inr rfl

theorem relatorCircle_neighbors a b (hne : a ≠ b)
    (hab : a ≤ b ∨ b ≤ a) :
    relatorCircleSuccessor w j hn a = b ∨ relatorCircleSuccessor w j hn b = a := by
  rcases hab with hab | hba
  · exact relatorCircle_le_neighbors w j hn a b hne hab
  · exact (relatorCircle_le_neighbors w j hn b a hne.symm hba).symm

theorem relatorCircleSuccessor_index x :
    (relatorCircleIndexEquiv w j (relatorCircleSuccessor w j hn x)).val =
      if (relatorCircleIndexEquiv w j x).val + 1 < (w j).length * 4 then
        (relatorCircleIndexEquiv w j x).val + 1 else 0 := by
  rcases x with ⟨⟨j', k, t⟩, hj, hk⟩
  change j' = j at hj
  subst j'
  change k < (w j).length at hk
  cases t
  · change 1 + 4 * k = if 0 + 4 * k + 1 < (w j).length * 4 then 0 + 4 * k + 1 else 0
    split_ifs <;> omega
  · change 3 + 4 * k = if 2 + 4 * k + 1 < (w j).length * 4 then 2 + 4 * k + 1 else 0
    split_ifs <;> omega
  · change 2 + 4 * k = if 1 + 4 * k + 1 < (w j).length * 4 then 1 + 4 * k + 1 else 0
    split_ifs <;> omega
  · change 0 + 4 * ((k + 1) % (w j).length) =
      if 3 + 4 * k + 1 < (w j).length * 4 then 3 + 4 * k + 1 else 0
    by_cases hnext : k + 1 < (w j).length
    · rw [Nat.mod_eq_of_lt hnext]
      split_ifs <;> omega
    · have he : k + 1 = (w j).length := by omega
      rw [he, Nat.mod_self]
      split_ifs <;> omega

def relatorCircleSize := (w j).length * 4 - 2

include hn in
theorem relatorCircleSize_add_two : relatorCircleSize w j + 2 = (w j).length * 4 := by
  dsimp [relatorCircleSize]
  omega

def relatorCircleEnumeration :=
  (finCongr (relatorCircleSize_add_two w j hn)).trans (relatorCircleIndexEquiv w j).symm

theorem relatorCircleEnumeration_index i :
    (relatorCircleIndexEquiv w j (relatorCircleEnumeration w j hn i)).val = i.val := by
  erw [Equiv.apply_symm_apply]
  rfl

theorem relatorCircleEnumeration_next (i : Fin (relatorCircleSize w j + 1)) :
    relatorCircleSuccessor w j hn (relatorCircleEnumeration w j hn i.castSucc) =
      relatorCircleEnumeration w j hn i.succ := by
  apply (relatorCircleIndexEquiv w j).injective
  grind [relatorCircleSuccessor_index, relatorCircleEnumeration_index]

theorem relatorCircleEnumeration_last_next :
    relatorCircleSuccessor w j hn
      (relatorCircleEnumeration w j hn (Fin.last (relatorCircleSize w j + 1))) =
        relatorCircleEnumeration w j hn 0 := by
  apply (relatorCircleIndexEquiv w j).injective
  apply Fin.ext
  rw [relatorCircleSuccessor_index, relatorCircleEnumeration_index, relatorCircleEnumeration_index]
  have hN := relatorCircleSize_add_two w j hn
  change (if relatorCircleSize w j + 1 + 1 < (w j).length * 4 then _ else 0) = 0
  rw [if_neg (by omega)]

theorem relatorCircle_next_edge a :
    (∃ i : Fin (relatorCircleSize w j + 1),
      a = relatorCircleEnumeration w j hn i.castSucc ∧
        relatorCircleSuccessor w j hn a = relatorCircleEnumeration w j hn i.succ) ∨
    (a = relatorCircleEnumeration w j hn (Fin.last (relatorCircleSize w j + 1)) ∧
      relatorCircleSuccessor w j hn a = relatorCircleEnumeration w j hn 0) := by
  obtain ⟨k, rfl⟩ := (relatorCircleEnumeration w j hn).surjective a
  refine Fin.lastCases ?_ ?_ k
  · exact Or.inr ⟨rfl, relatorCircleEnumeration_last_next w j hn⟩
  · intro i
    exact Or.inl ⟨i, rfl, relatorCircleEnumeration_next w j hn i⟩

def relatorCircleCycle : FinitePosetCycle (RelatorCircle w j) (relatorCircleSize w j) where
  positive := by dsimp [relatorCircleSize]; omega
  vertex := relatorCircleEnumeration w j hn
  consecutive i := by
    have h := relatorCircleSuccessor_comparable w j hn (relatorCircleEnumeration w j hn i.castSucc)
    simp_all [relatorCircleEnumeration_next]
  closing := by
    have h := relatorCircleSuccessor_comparable w j hn
      (relatorCircleEnumeration w j hn (Fin.last (relatorCircleSize w j + 1)))
    rwa [relatorCircleEnumeration_last_next] at h
  edges a b hne hab := by
    rcases relatorCircle_neighbors w j hn a b hne hab with h | h
    · rcases relatorCircle_next_edge w j hn a with ⟨i, ha, hb⟩ | ⟨ha, hb⟩
      · simp_all
      · simp_all
    · rcases relatorCircle_next_edge w j hn b with ⟨i, hb, ha⟩ | ⟨hb, ha⟩
      · simp_all
      · simp_all
  height x := circleDimension w x.val
  height_strict := fun _ _ h => circleDimension_strictMono w h
  height_le x := circleDimension_le_one w x.val

def relatorCircleTraversal := (relatorCircleCycle w j hn).traversal

/-- The actual valid relator-circle realization, with the explicit
once-around parametrization retained by the exported traversal lemmas. -/
def relatorCircleBoundaryHomeomorph :=
  (relatorCircleCycle w j hn).boundaryHomeomorph

end FiniteChains.PresModel

namespace FiniteChains.ClassicalGraphModel

open RelativeAttachment
open scoped Topology

/-! Adding one dummy loop and its filling disk is a genuine homotopy
equivalence on an arbitrary old space. The equivalence's forward map is
exactly the composite of the two old-space inclusions. -/

/-- An actual parametrized circle, including the direction of its
once-around traversal. It is not a chosen homotopy-type comparison. -/
def dummyCircleBoundaryHomeomorph :=
  PresModel.roseFourCycle.boundaryHomeomorph.symm.trans
    (PresModel.orderRoseRealizationHomeomorph PUnit)

variable {X : Type} [TopologicalSpace X] (x : X)

def dummyOneAttaching : C(BoundaryFamily PUnit (Fin 1 → ℝ), X) :=
  ContinuousMap.const _ x

def dummyLoopMap :=
  singletonAttachmentInto x (boundaryFamilyInclusion PUnit (Fin 1 → ℝ))
    (boundaryFamilyInclusion_isClosedEmbedding PUnit (Fin 1 → ℝ)).injective

def dummyFillingBoundary :=
  (dummyLoopMap x).comp dummyCircleBoundaryHomeomorph.toContinuousMap

def dummyTwoAttaching :=
  singletonDiskAttaching (dummyFillingBoundary x)

abbrev DummyLoopFilled := DiskAttachment (dummyTwoAttaching x)

def dummyLoopPointHomeomorph :=
  pointAttachmentBaseChangeHomeomorph x (boundaryFamilyInclusion PUnit (Fin 1 → ℝ))
    (boundaryFamilyInclusion_isClosedEmbedding PUnit (Fin 1 → ℝ)).injective

@[simp] theorem dummyLoopPointHomeomorph_old y :
    dummyLoopPointHomeomorph x (pointOld x (roseVertex PUnit) y) =
      old (dummyOneAttaching x) (boundaryFamilyInclusion PUnit (Fin 1 → ℝ)) y :=
  pointAttachmentBaseChangeHomeomorph_old ..

@[simp] theorem dummyLoopPointHomeomorph_cell y :
    dummyLoopPointHomeomorph x (pointCell x (roseVertex PUnit) y) = dummyLoopMap x y :=
  pointAttachmentBaseChangeHomeomorph_cell ..

def dummyPointFillingHomeomorph :=
  attachmentDiagramHomeomorph
    (pointFillAttaching x (roseVertex PUnit) dummyCircleBoundaryHomeomorph)
    (unitBoundaryInclusion (Fin 2 → ℝ))
    (dummyFillingBoundary x) (unitBoundaryInclusion (Fin 2 → ℝ))
    (Equiv.refl _) (dummyLoopPointHomeomorph x) (Homeomorph.refl _)
    (fun a => dummyLoopPointHomeomorph_cell x (dummyCircleBoundaryHomeomorph a))
    (fun _ => rfl)
    (fun _ _ h => Subtype.ext (congrArg (fun z : ClosedUnitBall (Fin 2 → ℝ) => z.val) h))
    fun _ _ h => Subtype.ext (congrArg (fun z : ClosedUnitBall (Fin 2 → ℝ) => z.val) h)

def dummyLoopFillingHomotopyEquiv :=
  ((pointBoundaryFillingHomotopyEquiv x (roseVertex PUnit) dummyCircleBoundaryHomeomorph).trans
    (dummyPointFillingHomeomorph x).toHomotopyEquiv).trans
      (singletonDiskAttachmentHomeomorph (dummyFillingBoundary x)).symm.toHomotopyEquiv

def dummyLoopFillingOld :=
  (⟨old (dummyTwoAttaching x) (boundaryFamilyInclusion PUnit (Fin 2 → ℝ)),
    old_continuous ..⟩ : C(DiskAttachment (dummyOneAttaching x), _)).comp
      ⟨old (dummyOneAttaching x) (boundaryFamilyInclusion PUnit (Fin 1 → ℝ)), old_continuous ..⟩

theorem dummyLoopFillingHomotopyEquiv_apply y :
    dummyLoopFillingHomotopyEquiv x y = dummyLoopFillingOld x y := rfl

end FiniteChains.ClassicalGraphModel

namespace FiniteChains.PresModel

section

open scoped unitInterval Topology
open Comb RelativeAttachment ClassicalGraphModel ContinuousEdgeWords
variable {A B : Type}

/-! Actual word-reading naturality and the boundary of the added filled
circle. -/

theorem classicalRoseRead_map (f : A → B) l t :
    diskRoseMap f (classicalRoseRead l t) =
      classicalRoseRead (l.map fun p => (f p.1, p.2)) t := by
  induction l generalizing t with
  | nil => exact diskRoseMap_vertex f
  | cons p l ih =>
    rcases p with ⟨a, b⟩
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · simp only [List.map_cons, classicalRoseRead, Path.trans_apply, dif_pos ht, if_pos]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte,
        Path.symm_apply]
      all_goals exact diskRoseMap_cell f _
    · simp only [List.map_cons, classicalRoseRead, Path.trans_apply, dif_neg ht, if_neg]
      exact ih _

theorem classicalRoseWordBoundary_map (f : A → B) l :
    (diskRoseMap f).comp (classicalRoseWordBoundary l) =
      classicalRoseWordBoundary (l.map fun p => (f p.1, p.2)) := by
  apply ContinuousMap.ext
  intro z
  exact classicalRoseRead_map f l _

theorem classicalRoseRead_eq_realize_apply l
    {a b : PUnit}
    (hl : IsPath (graphSrc (roseAttaching A)) (graphTgt (roseAttaching A)) l a b) t :
    classicalRoseRead l t = realize (graphSrc (roseAttaching A)) (graphTgt (roseAttaching A))
      (old (roseAttaching A) (boundaryFamilyInclusion A (Fin 1 → ℝ)))
      (graphEdgePath (roseAttaching A)) l hl t := congrArg (fun p => p t) (classicalRoseRead_eq_realize l hl)

theorem boundaryWords_homotopic_classicalWord (W : BoundaryWords (roseAttaching A)) :
    W.boundaryMap.Homotopic (classicalRoseWordBoundary W.loopWord) := by
  have H := W.boundaryMap_homotopic_word
  have he : ((squareLoopDesc (realize (graphSrc (roseAttaching A)) (graphTgt (roseAttaching A))
      (old (roseAttaching A) (boundaryFamilyInclusion A (Fin 1 → ℝ)))
      (graphEdgePath (roseAttaching A)) W.loopWord W.loopWord_isPath)).comp
        unitBoundarySquareHomeomorph.toContinuousMap) = classicalRoseWordBoundary W.loopWord := by
    apply ContinuousMap.ext
    intro z
    exact (classicalRoseRead_eq_realize_apply W.loopWord W.loopWord_isPath _).symm
  simp_all

theorem roseCopyRealization_unit x :
    roseCopyRealization PUnit.unit x = x := by
  change orderNerveRealizationMap (roseCopy PUnit.unit) (roseCopy PUnit.unit).monotone x = x
  have hf : (roseCopy PUnit.unit : Rose PUnit → Rose PUnit) = id := by
    funext p
    cases p <;> rfl
  have mapEq g hg (he : g = id) :
      orderNerveRealizationMap g hg x = x := by
    subst g
    exact orderNerveRealizationMap_id ..
  grind

theorem dummyCircleBoundaryHomeomorph_traversal t :
    dummyCircleBoundaryHomeomorph
      (unitBoundarySquareHomeomorph.symm (squareBoundaryTraversal t)) =
        graphEdgePath (roseAttaching PUnit) PUnit.unit t := by
  change orderRoseRealizationHomeomorph PUnit
    (roseFourCycle.boundaryHomeomorph.symm
      (unitBoundarySquareHomeomorph.symm (squareBoundaryTraversal t))) = _
  rw [← roseFourCycle.boundaryHomeomorph_traversal, Homeomorph.symm_apply_apply]
  erw [← roseCopyRealization_unit (orderRoseTraversal t), orderRoseRealizationHomeomorph_interval]
  rfl

theorem dummyCircleBoundaryHomeomorph_eq :
    dummyCircleBoundaryHomeomorph.toContinuousMap =
      (squareLoopDesc (graphEdgePath (roseAttaching PUnit) PUnit.unit)).comp
        unitBoundarySquareHomeomorph.toContinuousMap := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨t, ht⟩ := squareBoundaryTraversal_surjective (unitBoundarySquareHomeomorph z)
  have hz : unitBoundarySquareHomeomorph.symm (squareBoundaryTraversal t) = z := by
    rw [ht, Homeomorph.symm_apply_apply]
  rw [← hz]
  change dummyCircleBoundaryHomeomorph
    (unitBoundarySquareHomeomorph.symm (squareBoundaryTraversal t)) =
      squareLoopDesc (graphEdgePath (roseAttaching PUnit) PUnit.unit)
    (unitBoundarySquareHomeomorph (unitBoundarySquareHomeomorph.symm (squareBoundaryTraversal t)))
  rw [Homeomorph.apply_symm_apply, squareLoopDesc_traversal]
  exact dummyCircleBoundaryHomeomorph_traversal t

theorem dummyCircleBoundaryHomeomorph_homotopic_word :
    dummyCircleBoundaryHomeomorph.toContinuousMap.Homotopic
      (classicalRoseWordBoundary [(PUnit.unit, true)]) := by
  have H := (squareLoopDesc_homotopic
    (Path.Homotopic.trans_refl (graphEdgePath (roseAttaching PUnit) PUnit.unit)).symm).comp
      (ContinuousMap.Homotopic.refl unitBoundarySquareHomeomorph.toContinuousMap)
  rw [← dummyCircleBoundaryHomeomorph_eq] at H
  exact H

end

section

open Comb
variable {A J : Type} (w : J → List (A × Bool)) (j : J)

/-! Exact enumeration of the actual circle edges as the four edges of each
successive letter. -/

def circleSegmentGerm (k : Fin (w j).length) t :=
  ![ordPos (TCirc.cor_le_cedgL w k.isLt),
    ordNeg (TCirc.cmid_le_cedgL w k.isLt),
    ordPos (TCirc.cmid_le_cedgR w k.isLt),
    ordNeg (TCirc.cor_csucc_le_cedgR w k.isLt)] t

def circleIndexedGerm i :=
  circleSegmentGerm w j (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

@[simp] theorem circleIndexedGerm_pair k t :
    circleIndexedGerm w j (finProdFinEquiv (k, t)) = circleSegmentGerm w j k t := by
  simp [circleIndexedGerm]

theorem circleIndexedGerm_src i :
    germSrc (orderCx (TCirc w)).src (orderCx (TCirc w)).tgt (circleIndexedGerm w j i) =
      ((relatorCircleIndexEquiv w j).symm i).val := by
  obtain ⟨⟨k, t⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [circleIndexedGerm_pair, relatorCircleIndex_symm_pair]
  fin_cases t <;> rfl

theorem circleIndexedGerm_tgt hn i :
    germTgt (orderCx (TCirc w)).src (orderCx (TCirc w)).tgt (circleIndexedGerm w j i) =
      (relatorCircleSuccessor w j hn ((relatorCircleIndexEquiv w j).symm i)).val := by
  obtain ⟨⟨k, t⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [circleIndexedGerm_pair, relatorCircleIndex_symm_pair]
  fin_cases t <;> rfl

theorem circleSegmentGerm_ofFn k :
    List.ofFn (circleSegmentGerm w j k) = segAt w j k.val := by
  simp [segAt, circleSegmentGerm]

theorem circleSegments_flatten m :
    (List.ofFn fun k : Fin m => segAt w j k.val).flatten = circPath w j m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append]
    simp_all [circPath]

theorem circleIndexedGerm_ofFn : List.ofFn (circleIndexedGerm w j) = circLoop w j := by
  rw [List.ofFn_mul]
  have hblock (k : Fin (w j).length) :
      List.ofFn (fun t : Fin 4 => circleIndexedGerm w j
        ⟨k.val * 4 + t.val, by omega⟩) = segAt w j k.val := by
    have he (t : Fin 4) :
        ⟨k.val * 4 + t.val, by omega⟩ =
          finProdFinEquiv (k, t) := by
      apply Fin.ext
      change k.val * 4 + t.val = t.val + 4 * k.val
      omega
    simp_rw [he, circleIndexedGerm_pair]
    exact circleSegmentGerm_ofFn w j k
  simp_rw [hblock]
  exact circleSegments_flatten w j (w j).length

end

open scoped unitInterval Topology
open Comb RelativeAttachment ContinuousEdgeWords
variable {A J : Type} (w : J → List (A × Bool)) (j : J) (hn : 0 < (w j).length)

/-! The explicit once-around circle traversal represents its literal
four-edges-per-letter word as an actual based path homotopy. -/

def circleWordVertex i :=
  (relatorCircleEnumeration w j hn i).val

def circleWordGerm i :=
  circleIndexedGerm w j (Fin.cast (relatorCircleSize_add_two w j hn) i)

theorem circleWordGerm_src i :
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
  rw [List.ofFn_congr (relatorCircleSize_add_two w j hn)]
  have he : (fun i => circleWordGerm w j hn
      (Fin.cast (relatorCircleSize_add_two w j hn).symm i)) = circleIndexedGerm w j := rfl
  simp_all [circleIndexedGerm_ofFn]

def circleWordEdge i :=
  orderNerveComparablePath (P := TCirc w) ((relatorCircleCycle w j hn).consecutive i)

def circleWordLastEdge :=
  orderNerveComparablePath (P := TCirc w) (relatorCircleCycle w j hn).closing

def circleFullLoop :=
  (arcConcat (relatorCircleSize w j)
    (orderNerveRealizationVertex ∘ circleWordVertex w j hn) (circleWordEdge w j hn)).trans
      (circleWordLastEdge w j hn)

theorem circleTraversal_to_full t :
    orderNerveRealizationMap Subtype.val (fun _ _ h => h)
      (relatorCircleTraversal w j hn t) = circleFullLoop w j hn t := by
  have he i s :=
    orderNerveComparablePath_natural Subtype.val (fun _ _ h => h)
      ((relatorCircleCycle w j hn).consecutive i)
      ((relatorCircleCycle w j hn).consecutive i) s
  have hp := arcConcat_natural
    (orderNerveRealizationMap Subtype.val fun _ _ h => h)
    (relatorCircleSize w j)
    (orderNerveRealizationVertex ∘ (relatorCircleCycle w j hn).vertex)
    (orderNerveRealizationVertex ∘ circleWordVertex w j hn)
    (relatorCircleCycle w j hn).edge (circleWordEdge w j hn) he
  change orderNerveRealizationMap Subtype.val (fun _ _ h => h)
    (((relatorCircleCycle w j hn).prefix.trans (relatorCircleCycle w j hn).lastEdge) t) = _
  simp only [circleFullLoop, Path.trans_apply]
  split_ifs
  · exact hp _
  · exact orderNerveComparablePath_natural Subtype.val (fun _ _ h => h)
      (relatorCircleCycle w j hn).closing (relatorCircleCycle w j hn).closing _

def circleWordIndexedValid :
    IsPath (orderCx (TCirc w)).src (orderCx (TCirc w)).tgt
      (List.ofFn (circleWordGerm w j hn)) (circleWordVertex w j hn 0) (circleWordVertex w j hn 0) := by
  rw [List.ofFn_succ', List.concat_eq_append]
  exact (isPath_ofFn _ _ (relatorCircleSize w j + 1) (circleWordVertex w j hn)
    (fun i => circleWordGerm w j hn i.castSucc)
    (fun i => circleWordGerm_src w j hn i.castSucc) (circleWordGerm_tgt w j hn)).append
    ⟨circleWordGerm_src w j hn _, circleWordGerm_last_tgt w j hn⟩

def circleWordValid : IsPath (orderCx (TCirc w)).src (orderCx (TCirc w)).tgt
    (circLoop w j) (circleWordVertex w j hn 0) (circleWordVertex w j hn 0) := by
  rw [← circleWordGerms_eq]
  exact circleWordIndexedValid w j hn

theorem circleFullLoop_homotopic_word :
    (circleFullLoop w j hn).Homotopic
      (affineOrderWordPath (circLoop w j) (circleWordValid w j hn)) := by
  have hp := (arcConcat_homotopic_concat (relatorCircleSize w j)
      (orderNerveRealizationVertex ∘ circleWordVertex w j hn) (circleWordEdge w j hn)).trans
    (concat_homotopic_realize_ofFn (orderCx (TCirc w)).src (orderCx (TCirc w)).tgt
      (orderNerveRealizationVertex (P := TCirc w))
      (fun e => orderNerveAffineEdgePath e.property)
      (relatorCircleSize w j + 1) (circleWordVertex w j hn)
      (fun i => circleWordGerm w j hn i.castSucc)
      (fun i => circleWordGerm_src w j hn i.castSucc) (circleWordGerm_tgt w j hn)
      (circleWordEdge w j hn) (fun i => comparablePath_homotopic_single (P := TCirc w)
        ((relatorCircleCycle w j hn).consecutive i) _
        (circleWordGerm_src w j hn i.castSucc) (circleWordGerm_tgt w j hn i)))
  have hl := comparablePath_homotopic_single (P := TCirc w) (relatorCircleCycle w j hn).closing
    (circleWordGerm w j hn (Fin.last (relatorCircleSize w j + 1)))
    (circleWordGerm_src w j hn _) (circleWordGerm_last_tgt w j hn)
  have H := (hp.hcomp hl).trans
    (realize_append (orderCx (TCirc w)).src (orderCx (TCirc w)).tgt
      (orderNerveRealizationVertex (P := TCirc w))
      (fun e => orderNerveAffineEdgePath (P := TCirc w) e.property)
      (List.ofFn (fun i : Fin (relatorCircleSize w j + 1) => circleWordGerm w j hn i.castSucc))
      [circleWordGerm w j hn (Fin.last (relatorCircleSize w j + 1))]
      (isPath_ofFn _ _ (relatorCircleSize w j + 1) (circleWordVertex w j hn)
        (fun i => circleWordGerm w j hn i.castSucc)
        (fun i => circleWordGerm_src w j hn i.castSucc) (circleWordGerm_tgt w j hn))
      ⟨circleWordGerm_src w j hn _, circleWordGerm_last_tgt w j hn⟩)
  have hw : List.ofFn (fun i => circleWordGerm w j hn i.castSucc) ++
      [circleWordGerm w j hn (Fin.last (relatorCircleSize w j + 1))] = circLoop w j := by
    rw [← List.concat_eq_append, ← List.ofFn_succ', circleWordGerms_eq]
  simp_all [circleFullLoop, circleWordLastEdge, relatorCircleCycle, affineOrderWordPath]

end FiniteChains.PresModel
