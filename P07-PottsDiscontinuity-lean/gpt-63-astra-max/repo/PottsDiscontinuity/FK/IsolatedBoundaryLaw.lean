module

public import PottsDiscontinuity.FK.SingleEdgeLaw

@[expose] public section

noncomputable section

/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Parameter generalization: independent 0 < p < 1 and 1 ≤ q, with no upper bound on q. -/
/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Parameter generalization: independent 0 < p < 1 and 1 ≤ q, with no upper bound on q.
The weight identity uses the direct Bernoulli factors and component count formula. -/

namespace PottsDiscontinuity.FK

open scoped Classical

section

variable {V W : Type*} (G : SimpleGraph V) (f : V ↪ W)

/-!
# Extending a finite free FK graph by isolated vertices

An injective vertex map transports every original edge and adds no edges at the
other vertices. Those vertices are retained as separate components. Their fixed
factor in the FK weight cancels exactly from the normalized probability law.
-/

/-- The mapped graph's actual paths either have equal endpoints or come from original paths. -/
theorem reachable_isolatedExtension (x y : W) :
    (G.map f).Reachable x y ↔
      x = y ∨ ∃ u v, G.Reachable u v ∧ f u = x ∧ f v = y := by
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact Or.inl rfl
    | @tail y z h hyz ih =>
      obtain ⟨u, v, huv, hu, hv⟩ := (SimpleGraph.map_adj f G y z).mp hyz
      rcases ih with rfl | ⟨a, b, hab, ha, hb⟩
      · exact Or.inr ⟨u, v, huv.reachable, hu, hv⟩
      · have hbu := f.injective (hb.trans hu.symm)
        subst u
        exact Or.inr ⟨a, v, hab.trans huv.reachable, ha, hv⟩
  · rintro (rfl | ⟨u, v, huv, rfl, rfl⟩)
    · exact .refl _
    · exact huv.map (SimpleGraph.Embedding.map f G).toHom

/-- No new connection is created between original vertices. -/
theorem reachable_isolatedExtension_apply (u v : V) :
    (G.map f).Reachable (f u) (f v) ↔ G.Reachable u v := by
  simp_all [reachable_isolatedExtension]

/-- Each added vertex really is isolated, including for actual path connectivity. -/
theorem reachable_isolatedExtension_outside {x y : W} (hx : x ∉ Set.range f) :
    (G.map f).Reachable x y ↔ x = y := by
  simp_all [reachable_isolatedExtension]

/-- Original connected components and the added singleton vertices enumerate all
components of the extended graph, without dropping isolated original vertices. -/
def isolatedExtensionComponentEquiv :
    G.ConnectedComponent ⊕ {w : W // w ∉ Set.range f} ≃ (G.map f).ConnectedComponent :=
  Equiv.ofBijective
    (Sum.elim (SimpleGraph.ConnectedComponent.map (SimpleGraph.Embedding.map f G).toHom)
      (fun w => (G.map f).connectedComponentMk w.val)) (by
    constructor
    · rintro (a | a) (b | b) h
      · apply congrArg Sum.inl
        induction a using SimpleGraph.ConnectedComponent.ind with
        | h u =>
          induction b using SimpleGraph.ConnectedComponent.ind with
          | h v =>
            exact SimpleGraph.ConnectedComponent.sound
              ((reachable_isolatedExtension_apply G f u v).mp
                (SimpleGraph.ConnectedComponent.exact h))
      · induction a using SimpleGraph.ConnectedComponent.ind with
        | h u =>
          have heq := (reachable_isolatedExtension_outside G f b.property).mp
            (SimpleGraph.ConnectedComponent.exact h).symm
          exact (b.property ⟨u, heq.symm⟩).elim
      · induction b using SimpleGraph.ConnectedComponent.ind with
        | h v =>
          have heq := (reachable_isolatedExtension_outside G f a.property).mp
            (SimpleGraph.ConnectedComponent.exact h)
          exact (a.property ⟨v, heq.symm⟩).elim
      · apply congrArg Sum.inr
        apply Subtype.ext
        exact (reachable_isolatedExtension_outside G f a.property).mp
          (SimpleGraph.ConnectedComponent.exact h)
    · intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | h w =>
        by_cases hw : w ∈ Set.range f
        · obtain ⟨v, rfl⟩ := hw
          exact ⟨Sum.inl (G.connectedComponentMk v), rfl⟩
        · exact ⟨Sum.inr ⟨w, hw⟩, rfl⟩)

/-- Every edge of the mapped graph is the image of a unique original edge. -/
def isolatedExtensionEdgeEquiv : G.edgeSet ≃ (G.map f).edgeSet :=
  Equiv.ofBijective (SimpleGraph.Embedding.map f G).mapEdgeSet (by
    constructor
    · exact (SimpleGraph.Embedding.map f G).mapEdgeSet.injective
    · rintro ⟨e, he⟩
      rw [SimpleGraph.edgeSet_map] at he
      obtain ⟨a, ha, rfl⟩ := he
      exact ⟨⟨a, ha⟩, rfl⟩)

/-- Transport precisely the sampled original edges, not the added vertices. -/
def isolatedExtensionConfigurationEquiv : Configuration G ≃ Configuration (G.map f) :=
  (isolatedExtensionEdgeEquiv G f).finsetCongr

@[simp] theorem isolatedExtensionConfigurationEquiv_val (A : Configuration G) :
    isolatedExtensionConfigurationEquiv G f A = A.map (isolatedExtensionEdgeEquiv G f).toEmbedding :=
  rfl

/-- Edge inclusion is unchanged under the actual transport. -/
def isolatedExtensionConfigurationOrderIso : Configuration G ≃o Configuration (G.map f) where
  toEquiv := isolatedExtensionConfigurationEquiv G f
  map_rel_iff' := Finset.map_subset_map

@[simp] theorem card_isolatedExtensionConfigurationEquiv (A : Configuration G) :
    (isolatedExtensionConfigurationEquiv G f A).card = A.card := Finset.card_map _

/-- The open graph is exactly the injective image of the original open graph. -/
theorem openGraph_isolatedExtension (A : Configuration G) :
    openGraph (G.map f) (isolatedExtensionConfigurationEquiv G f A) =
      (openGraph G A).map f := by
  apply SimpleGraph.edgeSet_injective
  rw [openGraph_edgeSet, SimpleGraph.edgeSet_map, openGraph_edgeSet]
  simp [openEdges, isolatedExtensionConfigurationEquiv_val, Finset.coe_map,
    Set.image_image]
  rfl

/-- The count includes exactly one additional component for every new vertex. -/
theorem componentCount_isolatedExtension [Finite V] [Finite W]
    (B : Set V) (C : Set W) (A : Configuration G) :
    componentCount (G.map f) (BoundaryCondition.free C)
        (isolatedExtensionConfigurationEquiv G f A) =
      componentCount G (BoundaryCondition.free B) A + Nat.card {w : W // w ∉ Set.range f} := by
  simp only [componentCount, componentSetoid_free, openGraph_isolatedExtension]
  change Nat.card ((openGraph G A).map f).ConnectedComponent =
    Nat.card (openGraph G A).ConnectedComponent + _
  rw [← Nat.card_congr (isolatedExtensionComponentEquiv (openGraph G A) f), Nat.card_sum]

/-- Actual original-vertex connectivity is unchanged in the transported configuration. -/
theorem actualConnected_isolatedExtension (A : Configuration G) (u v : V) :
    ActualConnected (G.map f) (isolatedExtensionConfigurationEquiv G f A) (f u) (f v) ↔
      ActualConnected G A u v := by
  rw [ActualConnected, ActualConnected, openGraph_isolatedExtension,
    reachable_isolatedExtension_apply]

section Finite

variable [Finite V] [Finite W]
local instance isolatedExtensionOriginalEdgeFintype : Fintype G.edgeSet := Fintype.ofFinite _
local instance isolatedExtensionMappedEdgeFintype : Fintype (G.map f).edgeSet := Fintype.ofFinite _

omit [Finite V] [Finite W] in
/-- Vertex extension adds no sampled edges. -/
theorem isolatedExtension_edge_card : Nat.card (G.map f).edgeSet = Nat.card G.edgeSet :=
  (Nat.card_congr (isolatedExtensionEdgeEquiv G f)).symm

/-- Added isolated vertices contribute a fixed positive factor to every weight.
The labels of the free boundary sets can be arbitrary on either vertex carrier. -/
theorem weight_isolatedExtension (q : Parameters) (B : Set V) (C : Set W)
    (A : Configuration G) :
    weight (G.map f) q (BoundaryCondition.free C) (isolatedExtensionConfigurationEquiv G f A) =
      weight G q (BoundaryCondition.free B) A * q.val ^ Nat.card {w : W // w ∉ Set.range f} := by
  rw [weight, weight, card_isolatedExtensionConfigurationEquiv, isolatedExtension_edge_card,
    componentCount_isolatedExtension G f B C A, pow_add]
  simp [mul_assoc]

/-- The very same factor appears in the complete finite partition function. -/
theorem partitionFunction_isolatedExtension (q : Parameters) (B : Set V) (C : Set W) :
    partitionFunction (G.map f) q (BoundaryCondition.free C) =
      partitionFunction G q (BoundaryCondition.free B) * q.val ^ Nat.card {w : W // w ∉ Set.range f} := by
  unfold partitionFunction FiniteProbability.partition
  rw [← (isolatedExtensionConfigurationEquiv G f).sum_comp]
  simp_rw [weight_isolatedExtension G f q B C]
  rw [Finset.sum_mul]

/-- The isolated-vertex factor cancels, yielding exact normalized probabilities. -/
theorem configurationProbability_isolatedExtension (q : Parameters)
    (B : Set V) (C : Set W) (A : Configuration G) :
    configurationProbability (G.map f) q (BoundaryCondition.free C)
        (isolatedExtensionConfigurationEquiv G f A) =
      configurationProbability G q (BoundaryCondition.free B) A := by
  rw [configurationProbability, configurationProbability,
    weight_isolatedExtension, partitionFunction_isolatedExtension]
  exact mul_div_mul_right _ _ (pow_ne_zero _ (ne_of_gt (clusterWeight_pos q)))

/-- The entire free FK probability law is unchanged by adding isolated vertices,
under the proved bijection of actual original-edge configurations. -/
theorem law_isolatedExtension_map (q : Parameters) (B : Set V) (C : Set W) :
    (law G q (BoundaryCondition.free B)).map (isolatedExtensionConfigurationEquiv G f) =
      law (G.map f) q (BoundaryCondition.free C) := by
  ext A
  obtain ⟨A, rfl⟩ := (isolatedExtensionConfigurationEquiv G f).surjective A
  rw [FiniteProbability.map_equiv_apply, Equiv.symm_apply_apply, law_apply, law_apply,
    configurationProbability_isolatedExtension]

end Finite

end

/-- Pull back an arbitrary boundary partition along an injective vertex map. -/
def isolatedExtensionPullbackBoundary {V W : Type*} (f : V ↪ W)
    (ξ : BoundaryCondition W) : BoundaryCondition V where
  boundary := f ⁻¹' ξ.boundary
  partition := Setoid.comap f ξ.partition
  supported := by
    intro u v huv
    rcases ξ.supported ((Setoid.comap_rel f ξ.partition u v).mp huv) with heq | ⟨hu, hv⟩
    · exact Or.inl (f.injective heq)
    · exact Or.inr ⟨hu, hv⟩

def isolatedExtensionExteriorBoundaryClasses {V W : Type*} (f : V ↪ W)
    (ξ : BoundaryCondition W) :=
  {C : Quotient ξ.partition // ∀ v : V, Quotient.mk ξ.partition (f v) ≠ C}

def isolatedBoundaryComponentLabel {V W : Type*} (G : SimpleGraph V)
    (f : V ↪ W) (ξ : BoundaryCondition W) (A : Configuration G) (x : W) :
    Sum (Quotient (componentSetoid G (isolatedExtensionPullbackBoundary f ξ) A))
      (isolatedExtensionExteriorBoundaryClasses f ξ) := by
  by_cases hx : ∃ u : V, ξ.partition.r (f u) x
  · exact Sum.inl (Quotient.mk _ (Classical.choose hx))
  · exact Sum.inr ⟨Quotient.mk ξ.partition x, by
      intro u heq
      apply hx
      exact ⟨u, Quotient.exact heq⟩⟩

private theorem isolatedBoundaryLabel_of_hit {V W : Type*} (G : SimpleGraph V)
    (f : V ↪ W) (ξ : BoundaryCondition W) (A : Configuration G)
    (u : V) (x : W) (hux : ξ.partition.r (f u) x) :
    isolatedBoundaryComponentLabel G f ξ A x =
      Sum.inl (Quotient.mk _ u) := by
  unfold isolatedBoundaryComponentLabel
  rw [dite_eq_left ⟨u, hux⟩]
  apply congrArg Sum.inl
  apply Quotient.sound
  apply boundary_component G (isolatedExtensionPullbackBoundary f ξ) A
  apply (Setoid.comap_rel f ξ.partition _ _).mpr
  let hhit : ∃ z : V, ξ.partition.r (f z) x := ⟨u, hux⟩
  exact Setoid.trans' ξ.partition (Classical.choose_spec hhit) (Setoid.symm' ξ.partition hux)

private theorem isolatedBoundaryLabel_of_no_hit {V W : Type*} (G : SimpleGraph V)
    (f : V ↪ W) (ξ : BoundaryCondition W) (A : Configuration G)
    (x : W) (hx : ¬ ∃ u : V, ξ.partition.r (f u) x) :
    isolatedBoundaryComponentLabel G f ξ A x =
      Sum.inr ⟨Quotient.mk ξ.partition x, by
        intro u heq
        apply hx
        exact ⟨u, Quotient.exact heq⟩⟩ := dite_eq_right hx

private theorem actualConnected_isolatedExtension_iff_explicit
    {V W : Type*} (G : SimpleGraph V) (f : V ↪ W) (A : Configuration G)
    (x y : W) :
    ActualConnected (G.map f) (isolatedExtensionConfigurationEquiv G f A) x y ↔
      x = y ∨ ∃ u v, ActualConnected G A u v ∧ f u = x ∧ f v = y := by
  simpa only [ActualConnected, openGraph_isolatedExtension] using
    (reachable_isolatedExtension (openGraph G A) f x y)

private theorem isolatedBoundaryInnerRel_maps {V W : Type*} (G : SimpleGraph V)
    (f : V ↪ W) (ξ : BoundaryCondition W) (A : Configuration G) {u v : V}
    (h : (componentSetoid G (isolatedExtensionPullbackBoundary f ξ) A).r u v) :
    (componentSetoid (G.map f) ξ (isolatedExtensionConfigurationEquiv G f A)).r (f u) (f v) := by
  rw [componentSetoid_rel_iff] at h ⊢
  induction h with
  | rel u v huv =>
      rcases huv with hconn | hξ
      · exact Relation.EqvGen.rel _ _ (Or.inl
          ((actualConnected_isolatedExtension G f A u v).mpr hconn))
      · aesop (add safe apply Relation.EqvGen.rel)
  | refl u => exact Relation.EqvGen.refl _
  | symm u v huv ih => exact Relation.EqvGen.symm _ _ ih
  | trans u v z huv hvz ih₁ ih₂ => apply Relation.EqvGen.trans <;> assumption

def isolatedBoundaryComponentRelation {V W : Type*} (G : SimpleGraph V)
    (f : V ↪ W) (ξ : BoundaryCondition W) (A : Configuration G) (x y : W) : Prop :=
  ξ.partition.r x y ∨ ∃ u v : V,
    ξ.partition.r x (f u) ∧
    (componentSetoid G (isolatedExtensionPullbackBoundary f ξ) A).r u v ∧
    ξ.partition.r (f v) y

 theorem componentSetoid_isolatedExtension_iff_boundaryRelation
    {V W : Type*} (G : SimpleGraph V) (f : V ↪ W) (ξ : BoundaryCondition W)
    (A : Configuration G) (x y : W) :
    (componentSetoid (G.map f) ξ (isolatedExtensionConfigurationEquiv G f A)).r x y ↔
      isolatedBoundaryComponentRelation G f ξ A x y := by
  constructor
  · intro h
    rw [componentSetoid_rel_iff] at h
    induction h with
    | rel x y hxy =>
        rcases hxy with hconn | hξ
        · rcases (actualConnected_isolatedExtension_iff_explicit G f A x y).mp hconn with
            hEq | ⟨u, v, huv, rfl, rfl⟩
          · subst y
            exact Or.inl (Setoid.refl' ξ.partition _)
          · exact Or.inr ⟨u, v, Setoid.refl' ξ.partition _,
              actualConnected_component G (isolatedExtensionPullbackBoundary f ξ) A huv,
              Setoid.refl' ξ.partition _⟩
        · exact Or.inl hξ
    | refl x => exact Or.inl (Setoid.refl' ξ.partition _)
    | symm x y hxy ih =>
        rcases ih with hξ | ⟨u, v, hxu, huv, hvy⟩
        · solve_by_elim
        · exact Or.inr ⟨v, u, Setoid.symm' ξ.partition hvy, Setoid.symm' (componentSetoid G (isolatedExtensionPullbackBoundary f ξ) A) huv, Setoid.symm' ξ.partition hxu⟩
    | trans x y z hxy hyz ih₁ ih₂ =>
        rcases ih₁ with hxy | ⟨u, v, hxu, huv, hvy⟩
        · rcases ih₂ with hyz | ⟨u', v', hyu', hu'v', hv'z⟩
          · exact Or.inl (Setoid.trans' ξ.partition hxy hyz)
          · exact Or.inr ⟨u', v', Setoid.trans' ξ.partition hxy hyu', hu'v', hv'z⟩
        · rcases ih₂ with hyz | ⟨u', v', hyu', hu'v', hv'z⟩
          · exact Or.inr ⟨u, v, hxu, huv, Setoid.trans' ξ.partition hvy hyz⟩
          · have hcomp :=
              boundary_component G (isolatedExtensionPullbackBoundary f ξ) A
                ((Setoid.comap_rel f ξ.partition v u').mpr
                      (Setoid.trans' ξ.partition hvy hyu'))
            exact Or.inr ⟨u, v', hxu, Setoid.trans' (componentSetoid G (isolatedExtensionPullbackBoundary f ξ) A) huv (Setoid.trans' (componentSetoid G (isolatedExtensionPullbackBoundary f ξ) A) hcomp hu'v'), hv'z⟩
  · intro h
    rcases h with hξ | ⟨u, v, hxu, huv, hvy⟩
    · apply boundary_component <;> assumption
    · exact (componentSetoid (G.map f) ξ
        (isolatedExtensionConfigurationEquiv G f A)).trans
          (boundary_component (G.map f) ξ
            (isolatedExtensionConfigurationEquiv G f A) hxu)
          (Setoid.trans' (componentSetoid (G.map f) ξ
            (isolatedExtensionConfigurationEquiv G f A))
          (isolatedBoundaryInnerRel_maps G f ξ A huv)
            (boundary_component (G.map f) ξ
              (isolatedExtensionConfigurationEquiv G f A) hvy))

 theorem isolatedBoundaryRelation_iff_label_eq {V W : Type*}
    (G : SimpleGraph V) (f : V ↪ W) (ξ : BoundaryCondition W) (A : Configuration G)
    (x y : W) :
    isolatedBoundaryComponentRelation G f ξ A x y ↔
      isolatedBoundaryComponentLabel G f ξ A x =
        isolatedBoundaryComponentLabel G f ξ A y := by
  constructor
  · intro h
    rcases h with hξ | ⟨u, v, hxu, huv, hvy⟩
    · by_cases hx : ∃ z : V, ξ.partition.r (f z) x
      · rw [isolatedBoundaryLabel_of_hit G f ξ A (Classical.choose hx) x (Classical.choose_spec hx), isolatedBoundaryLabel_of_hit G f ξ A (Classical.choose hx) y (Setoid.trans' ξ.partition (Classical.choose_spec hx) hξ)]
      · rw [isolatedBoundaryLabel_of_no_hit G f ξ A x hx,
            isolatedBoundaryLabel_of_no_hit G f ξ A y (by
                intro hy
                rcases hy with ⟨z, hzy⟩
                exact hx ⟨z, Setoid.trans' ξ.partition hzy (Setoid.symm' ξ.partition hξ)⟩)]
        congr 1
        apply Subtype.ext
        exact Quotient.sound hξ
    · rw [isolatedBoundaryLabel_of_hit G f ξ A u x (Setoid.symm' ξ.partition hxu),
        isolatedBoundaryLabel_of_hit G f ξ A v y hvy]
      exact congrArg Sum.inl (Quotient.sound huv)
  · intro h
    by_cases hx : ∃ u : V, ξ.partition.r (f u) x
    · by_cases hy : ∃ v : V, ξ.partition.r (f v) y
      · rw [isolatedBoundaryLabel_of_hit G f ξ A (Classical.choose hx) x
              (Classical.choose_spec hx),
            isolatedBoundaryLabel_of_hit G f ξ A (Classical.choose hy) y
              (Classical.choose_spec hy)] at h
        exact Or.inr ⟨Classical.choose hx, Classical.choose hy,
          Setoid.symm' ξ.partition (Classical.choose_spec hx), Quotient.exact (Sum.inl.inj h),
          Classical.choose_spec hy⟩
      · simp_all [isolatedBoundaryLabel_of_hit G f ξ A (Classical.choose hx) x (Classical.choose_spec hx), isolatedBoundaryLabel_of_no_hit]
    · by_cases hy : ∃ v : V, ξ.partition.r (f v) y
      · simp_all [isolatedBoundaryLabel_of_no_hit, isolatedBoundaryLabel_of_hit G f ξ A (Classical.choose hy) y (Classical.choose_spec hy)]
      · rw [isolatedBoundaryLabel_of_no_hit G f ξ A x hx,
            isolatedBoundaryLabel_of_no_hit G f ξ A y hy] at h
        exact Or.inl (Quotient.exact (congrArg Subtype.val (Sum.inr.inj h)))

 theorem isolatedBoundaryComponentLabel_surjective {V W : Type*}
    (G : SimpleGraph V) (f : V ↪ W) (ξ : BoundaryCondition W) (A : Configuration G) :
    Function.Surjective (isolatedBoundaryComponentLabel G f ξ A) := by
  intro z
  rcases z with q | c
  · obtain ⟨u, rfl⟩ := Quotient.mk_surjective q
    exact ⟨f u, isolatedBoundaryLabel_of_hit G f ξ A u (f u)
      (Setoid.refl' ξ.partition (f u))⟩
  · obtain ⟨x, hx⟩ := Quotient.mk_surjective c.1
    refine ⟨x, ?_⟩
    rw [isolatedBoundaryLabel_of_no_hit G f ξ A x (by
      rintro ⟨u, hrel⟩
      apply c.2 u
      exact (Quotient.sound hrel).trans hx)]
    congr 1
    apply Subtype.ext
    exact hx

/-- The component classes of an isolated vertex extension split into the
components represented by the original vertices and the exterior boundary
classes disjoint from the embedded vertex range. -/
def isolatedExtensionComponentQuotientEquiv {V W : Type*}
    (G : SimpleGraph V) (f : V ↪ W) (ξ : BoundaryCondition W) (A : Configuration G) :
    Quotient (componentSetoid (G.map f) ξ (isolatedExtensionConfigurationEquiv G f A)) ≃
      Sum (Quotient (componentSetoid G (isolatedExtensionPullbackBoundary f ξ) A))
        (isolatedExtensionExteriorBoundaryClasses f ξ) := by
  let F := isolatedBoundaryComponentLabel G f ξ A
  have hrel : componentSetoid (G.map f) ξ
      (isolatedExtensionConfigurationEquiv G f A) = Setoid.ker F := by
    apply Setoid.ext
    intro x y
    exact (componentSetoid_isolatedExtension_iff_boundaryRelation G f ξ A x y).trans
      (isolatedBoundaryRelation_iff_label_eq G f ξ A x y)
  exact (Quotient.congrRight (fun x y => hrel ▸ Iff.rfl)).trans
    (Setoid.quotientKerEquivOfSurjective F
      (isolatedBoundaryComponentLabel_surjective G f ξ A))

/-- The exact component count is the pullback-boundary component count plus
all boundary classes wholly outside the embedded vertex range. -/
theorem componentCount_isolatedExtension_boundary_pullback {V W : Type*}
    [Finite V] [Finite W] (G : SimpleGraph V) (f : V ↪ W)
    (ξ : BoundaryCondition W) (A : Configuration G) :
    componentCount (G.map f) ξ (isolatedExtensionConfigurationEquiv G f A) =
      componentCount G (isolatedExtensionPullbackBoundary f ξ) A +
        Nat.card (isolatedExtensionExteriorBoundaryClasses f ξ) := by
  let : Finite (isolatedExtensionExteriorBoundaryClasses f ξ) := Finite.of_injective Subtype.val Subtype.val_injective; rw [componentCount, componentCount, ← Nat.card_sum]; exact Nat.card_congr (isolatedExtensionComponentQuotientEquiv G f ξ A)

section

variable {V W : Type*} [Finite V] [Finite W]

local instance isolatedBoundaryLawInnerEdgeFintype (G : SimpleGraph V) :
    Fintype G.edgeSet := Fintype.ofFinite _
local instance isolatedBoundaryLawExtendedEdgeFintype (G : SimpleGraph V)
    (f : V ↪ W) : Fintype (G.map f).edgeSet := Fintype.ofFinite _

theorem weight_isolatedExtension_boundary_pullback (G : SimpleGraph V) (f : V ↪ W)
    (q : Parameters) (ξ : BoundaryCondition W) (A : Configuration G) :
    weight (G.map f) q ξ (isolatedExtensionConfigurationEquiv G f A) =
      weight G q (isolatedExtensionPullbackBoundary f ξ) A *
        q.val ^ Nat.card (isolatedExtensionExteriorBoundaryClasses f ξ) := by
  rw [weight, weight, card_isolatedExtensionConfigurationEquiv, isolatedExtension_edge_card,
    componentCount_isolatedExtension_boundary_pullback, pow_add]
  simp [mul_assoc]

theorem partitionFunction_isolatedExtension_boundary_pullback
    (G : SimpleGraph V) (f : V ↪ W) (q : Parameters) (ξ : BoundaryCondition W) :
    partitionFunction (G.map f) q ξ =
      partitionFunction G q (isolatedExtensionPullbackBoundary f ξ) *
        q.val ^ Nat.card (isolatedExtensionExteriorBoundaryClasses f ξ) := by
  unfold partitionFunction FiniteProbability.partition
  rw [← (isolatedExtensionConfigurationEquiv G f).sum_comp]
  simp_rw [weight_isolatedExtension_boundary_pullback]
  rw [Finset.sum_mul]

theorem configurationProbability_isolatedExtension_boundary_pullback
    (G : SimpleGraph V) (f : V ↪ W) (q : Parameters) (ξ : BoundaryCondition W)
    (A : Configuration G) :
    configurationProbability (G.map f) q ξ (isolatedExtensionConfigurationEquiv G f A) =
      configurationProbability G q (isolatedExtensionPullbackBoundary f ξ) A := by
  rw [configurationProbability, configurationProbability,
    weight_isolatedExtension_boundary_pullback,
    partitionFunction_isolatedExtension_boundary_pullback]
  exact mul_div_mul_right _ _
    (pow_ne_zero _ (ne_of_gt (clusterWeight_pos q)))

theorem law_isolatedExtension_map_boundary_pullback
    (G : SimpleGraph V) (f : V ↪ W) (q : Parameters) (ξ : BoundaryCondition W) :
    (law G q (isolatedExtensionPullbackBoundary f ξ)).map
        (isolatedExtensionConfigurationEquiv G f) =
      law (G.map f) q ξ := by
  ext A
  obtain ⟨A, rfl⟩ := (isolatedExtensionConfigurationEquiv G f).surjective A
  rw [FiniteProbability.map_equiv_apply, Equiv.symm_apply_apply, law_apply, law_apply,
    configurationProbability_isolatedExtension_boundary_pullback]

end

end PottsDiscontinuity.FK
