module

public import Mathlib

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
section
/-! The bundled continuous map underlying a homeomorphism, and homotopies on disjoint unions. -/

namespace Homeomorph

abbrev toContinuousMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : C(X, Y) := ⟨e, e.continuous⟩

end Homeomorph

/-- Homotopies on all members of a disjoint union, possibly infinite, assemble to one homotopy. -/
def ContinuousMap.Homotopy.sigma {J Z : Type*} {Y : J → Type*} [∀ j, TopologicalSpace (Y j)]
    [TopologicalSpace Z] {f g : C(Σ j, Y j, Z)}
    (H : ∀ j, (f.comp (.sigmaMk j)).Homotopy (g.comp (.sigmaMk j))) : f.Homotopy g where
  toContinuousMap := (ContinuousMap.sigma fun j =>
    ((H j).toContinuousMap.comp .prodSwap).curry).uncurry.comp .prodSwap
  map_zero_left a := (H a.1).apply_zero a.2
  map_one_left a := (H a.1).apply_one a.2

end
namespace FiniteChains.ClassicalCW
open Set Topology Metric
open scoped Classical
/-! Actual paths from arbitrary points of an original classical CW complex
to its original vertices. This uses only characteristic disks and the finite
lower-cell boundary axiom. No order-nerve model is substituted for the space.
Pending Lean verification. -/

variable {X : Type} [TopologicalSpace X] [CWComplex (Set.univ : Set X)]

def vertexPoint (v : RelCWComplex.cell (Set.univ : Set X) 0) : X :=
  RelCWComplex.map 0 v ![]

/-- Any two points in a single characteristic closed disk are joined in
the actual image of that disk, including points on its attached boundary. -/
theorem closedCell_joined (n : ℕ) (j : RelCWComplex.cell (Set.univ : Set X) n)
    {x y : X} (hx : x ∈ RelCWComplex.closedCell n j)
    (hy : y ∈ RelCWComplex.closedCell n j) :
    JoinedIn (RelCWComplex.closedCell n j) x y := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ((isPathConnected_closedBall  zero_le_one).joinedIn a ha b hb).map_continuousOn
    (RelCWComplex.continuousOn n j)

theorem closedCell_joined_vertex (n : ℕ)
    (j : RelCWComplex.cell (Set.univ : Set X) n) {x : X}
    (hx : x ∈ RelCWComplex.closedCell n j) :
    ∃ v : RelCWComplex.cell (Set.univ : Set X) 0, Joined x (vertexPoint v) := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      refine ⟨j, ?_⟩
      have he  := by
        simpa  [RelCWComplex.closedCell_zero_eq_singleton, vertexPoint] using hx
      aesop
    · letI : Nonempty (Fin n) := ⟨⟨0, (Nat.pos_of_ne_zero hn)⟩⟩
      let a : Fin n → ℝ := fun _ => 1
      have ha : a ∈ sphere 0 1 := by
        aesop
      obtain ⟨I, hI⟩ := Topology.CWComplex.mapsTo'  n j
      obtain ⟨m, hmn, k, _, hk⟩ := by
        simpa only [Set.mem_iUnion] using hI ha
      obtain ⟨v, hv⟩ := ih m hmn k hk
      exact ⟨v, ((closedCell_joined n j hx
          ⟨a, Metric.sphere_subset_closedBall ha, rfl⟩).joined).trans hv⟩

/-- Every actual point has an actual continuous path to an original
zero-cell. The CW complex need not be finite or connected. -/
theorem point_joined_vertex (x : X) :
    ∃ v : RelCWComplex.cell (Set.univ : Set X) 0, Joined x (vertexPoint v) := by
  have hx : x ∈ ⋃ n, ⋃ j : RelCWComplex.cell Set.univ n,
      RelCWComplex.closedCell n j := by rw [CWComplex.union]; trivial
  obtain ⟨n, j, hx⟩ := by simpa only [Set.mem_iUnion] using hx
  grind [closedCell_joined_vertex]

def pointVertex (x : X) : RelCWComplex.cell (Set.univ : Set X) 0 :=
  Classical.choose (point_joined_vertex x)

def pointVertexPath (x : X) : Path x (vertexPoint (pointVertex x)) :=
  (Classical.choose_spec (point_joined_vertex x)).somePath

end FiniteChains.ClassicalCW
namespace FiniteChains.ClassicalCW
open Set Topology
open scoped Classical
/-! Compact subsets of an original classical Hausdorff CW complex meet only
finitely many original open cells. The proof uses the actual weak topology
and closure-finiteness axioms. Pending Lean verification. -/

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)]

/-- At most one selected point lies in each original open cell. -/
def CellSeparated (S : Set X) : Prop :=
  ∀ n (j : RelCWComplex.cell (Set.univ : Set X) n),
    (S ∩ RelCWComplex.openCell n j).Subsingleton

omit [T2Space X] in
theorem CellSeparated.mono {S T : Set X} (hS : CellSeparated S) (hTS : T ⊆ S) :
    CellSeparated T := by
  intro n j x hx y hy
  aesop

theorem CellSeparated.isClosed {S : Set X} (hS : CellSeparated S) : IsClosed S := by
  apply (CWComplex.closed Set.univ S (Set.subset_univ _)).mpr
  intro n j
  exact (by
    obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell  n j
    rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell, Set.inter_union_distrib_left]
    exact (by
      apply (by
      apply Set.finite_iUnion
      intro m
      exact (I m.val).finite_toSet.biUnion (fun k _ => (hS m.val k).finite) : (⋃ m : Fin n, ⋃ k ∈ I m.val, _).Finite).subset
      intro x hx
      obtain ⟨m, hm, k, hk, hcell⟩ := by
        simpa only [Set.mem_iUnion] using hI hx.2
      exact Set.mem_iUnion.mpr ⟨⟨m, hm⟩,
        Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk, hx.1, hcell⟩⟩⟩ : (S ∩ RelCWComplex.cellFrontier n j).Finite).union (hS n j).finite : (S ∩ RelCWComplex.closedCell n j).Finite).isClosed

theorem CellSeparated.isDiscrete {S : Set X} (hS : CellSeparated S) : IsDiscrete S := by
  constructor
  apply discreteTopology_iff_forall_isClosed.mpr
  intro T
  have hc := (hS.mono (by
    simp) : CellSeparated (Subtype.val '' T)).isClosed.preimage (continuous_subtype_val : Continuous (Subtype.val : S → X))
  simp_all

theorem CellSeparated.finite_of_subset_compact {S K : Set X} (hS : CellSeparated S)
    (hK : IsCompact K) (hSK : S ⊆ K) : S.Finite :=
  (hK.of_isClosed_subset hS.isClosed hSK).finite hS.isDiscrete

def touchedCells (K : Set X) : Set (Σ n, RelCWComplex.cell (Set.univ : Set X) n) :=
  {c | (K ∩ RelCWComplex.openCell c.1 c.2).Nonempty}

/-- A compact subset of a lower skeleton has genuine finite support by
cells of strictly lower dimension. -/
theorem IsCompact.finite_lower_support {K : Set X} (hK : IsCompact K) (d : ℕ)
    (hKd : K ⊆ CWComplex.skeletonLT (Set.univ : Set X) (d : ℕ∞)) :
    ∃ I : ∀ m, Finset (RelCWComplex.cell (Set.univ : Set X) m),
      K ⊆ ⋃ (m < d) (j ∈ I m), RelCWComplex.closedCell m j := by
  have hI m : ((Sigma.mk m) ⁻¹' touchedCells K).Finite :=
    Set.Finite.preimage (by simp) (by
      let p : touchedCells K → X := fun c => Classical.choose c.property
      have heq {n m : ℕ} {i : _}
          {j : _} {x : X}
          (hi : x ∈ RelCWComplex.openCell n i) (hj : x ∈ RelCWComplex.openCell m j) :
          (⟨n, i⟩ : Σ n, RelCWComplex.cell Set.univ n) = ⟨m, j⟩ := by
        apply RelCWComplex.eq_of_not_disjoint_openCell
        grind
      letI  := (Set.finite_range_iff (by
        intro c d h
        grind)).mp ((by
        intro n j x hx y hy
        grind : CellSeparated (Set.range p)).finite_of_subset_compact hK (by
        grind))
      trivial)
  let I := fun m => (hI m).toFinset
  refine ⟨I, ?_⟩
  intro x hx
  obtain ⟨m, j, hj⟩ := by simpa only [Set.mem_iUnion] using (by rw [CWComplex.iUnion_openCell_eq_complex]; trivial : x ∈ ⋃ m, ⋃ j : RelCWComplex.cell Set.univ m,
      RelCWComplex.openCell m j)
  simp
  exact ⟨m, (by
    by_contra h
    exact Set.disjoint_left.mp (CWComplex.disjoint_skeletonLT_openCell 
       (by exact_mod_cast Nat.le_of_not_gt h)) (hKd hx) hj), j, (Set.Finite.mem_toFinset _).mpr ⟨x, hx, hj⟩, RelCWComplex.openCell_subset_closedCell m j hj⟩

end FiniteChains.ClassicalCW
namespace FiniteChains.RelativeAttachment
open Set Topology TopologicalSpace
open scoped Classical
/-! An explicit attachment space retaining every point of its base. The
base is proved to embed as a closed subspace when the boundary inclusion is
closed. This supplies the topological primitive before constructing the
classical CW characteristic maps. Pending Lean verification.
-/

variable {A X D : Type u}

/-- The old points and the interior points are distinct summands. The base
map is retained in the type because it determines the attachment topology. -/
def Space (_r : A → X) (i : A → D) : Type u :=
  X ⊕ {d : D // d ∉ Set.range i}

def old (r : A → X) (i : A → D) : X → Space r i := Sum.inl

def cell (r : A → X) (i : A → D) (d : D) : Space r i :=
  if h : d ∈ Set.range i then Sum.inl (r (Classical.choose h))
  else Sum.inr ⟨d, h⟩

def quotientMap (r : A → X) (i : A → D) : X ⊕ D → Space r i :=
  Sum.elim (old r i) (cell r i)

/-- The genuinely added interior points. -/
def fresh (r : A → X) (i : A → D) : {d : D // d ∉ Set.range i} → Space r i :=
  Sum.inr

theorem old_injective (r : A → X) (i : A → D) : Function.Injective (old r i) :=
  Sum.inl_injective

@[simp] theorem cell_of_not_mem (r : A → X) (i : A → D) (d : D)
    (hd : d ∉ Set.range i) : cell r i d = Sum.inr ⟨d, hd⟩ := by
  simp_all [cell]

theorem cell_boundary (r : A → X) (i : A → D) (hi : Function.Injective i) (a : A) :
    cell r i (i a) = old r i (r a) := by
  simp  [cell, old]
  grind

theorem quotientMap_surjective (r : A → X) (i : A → D) :
    Function.Surjective (quotientMap r i) := by
  rintro (x | d)
  · aesop
  · exact ⟨Sum.inr d.val, cell_of_not_mem r i d.val d.property⟩

variable [TopologicalSpace X] [TopologicalSpace D]

/-- The topology is exactly the quotient topology for adjoining the disks
along their boundaries; it is not the disjoint-sum topology on `Space`. -/
instance topology (r : A → X) (i : A → D) : TopologicalSpace (Space r i) :=
  TopologicalSpace.coinduced (quotientMap r i) inferInstance

theorem quotientMap_continuous (r : A → X) (i : A → D) :
    Continuous (quotientMap r i) := continuous_coinduced_rng

theorem old_continuous (r : A → X) (i : A → D) : Continuous (old r i) :=
  (quotientMap_continuous r i).comp continuous_inl

theorem cell_continuous (r : A → X) (i : A → D) : Continuous (cell r i) :=
  (quotientMap_continuous r i).comp continuous_inr

omit [TopologicalSpace X] [TopologicalSpace D] in
theorem old_preimage_fresh_image (r : A → X) (i : A → D)
    (S : Set {d : D // d ∉ Set.range i}) :
    (old r i) ⁻¹' ((fresh r i) '' S) = ∅ := by
  simp [Space, old, fresh]

omit [TopologicalSpace X] [TopologicalSpace D] in
theorem cell_preimage_fresh_image (r : A → X) (i : A → D)
    (S : Set {d : D // d ∉ Set.range i}) :
    (cell r i) ⁻¹' ((fresh r i) '' S) = Subtype.val '' S := by
  ext d
  constructor
  · rintro ⟨v, hv, he⟩
    by_cases hd : d ∈ Set.range i
    · simp_all [fresh, cell]
    · have hvd : v = ⟨d, hd⟩ := by
        apply Sum.inr_injective
        simp only [cell] at he
        rw [dite_eq_right hd] at he
        exact he
      grind
  simp_all [Space, fresh]

/-- The new interiors have their original topology and form an open subset
of the attachment whenever the boundary is closed. -/
theorem fresh_isOpenEmbedding (r : A → X) (i : A → D)
    (hi : IsClosed (Set.range i)) : IsOpenEmbedding (fresh r i) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    (by
      rw [(by
        aesop : fresh r i = cell r i ∘ Subtype.val)]
      exact (cell_continuous r i).comp continuous_subtype_val : Continuous (fresh r i)) Sum.inr_injective
  intro S hS
  apply isOpen_coinduced.mpr
  apply isOpen_sum_iff.mpr
  constructor
  · change IsOpen ((old r i) ⁻¹' (_ '' S))
    rw [old_preimage_fresh_image]
    exact isOpen_empty
  · change IsOpen ((cell r i) ⁻¹' (_ '' S))
    rw [cell_preimage_fresh_image]
    exact hi.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap _ hS

variable {Z : Type u} [TopologicalSpace Z]

def descFun (r : A → X) (i : A → D) (f : C(X, Z)) (g : C(D, Z)) :
    Space r i → Z := Sum.elim f (fun d => g d.val)

theorem descFun_cell (r : A → X) (i : A → D) (f : C(X, Z)) (g : C(D, Z))
    (h : ∀ a, f (r a) = g (i a)) (d : D) : descFun r i f g (cell r i d) = g d := by
  simp only [cell, descFun]
  all_goals grind

/-- The actual continuous pushout map determined by compatible maps on the
base and the disks. -/
def desc (r : A → X) (i : A → D) (f : C(X, Z)) (g : C(D, Z))
    (h : ∀ a, f (r a) = g (i a)) : C(Space r i, Z) where
  toFun := descFun r i f g
  continuous_toFun := by
    apply continuous_coinduced_dom.mpr
    rw [(by
      funext z
      cases z with
      | inl x => rfl
      | inr d => exact descFun_cell r i f g h d : _ ∘ quotientMap r i = Sum.elim f g)]
    fun_prop

@[simp] theorem desc_old (r : A → X) (i : A → D) (f : C(X, Z)) (g : C(D, Z))
    (h : ∀ a, f (r a) = g (i a)) (x : X) : desc r i f g h (old r i x) = f x := rfl

@[simp] theorem desc_cell (r : A → X) (i : A → D) (f : C(X, Z)) (g : C(D, Z))
    (h : ∀ a, f (r a) = g (i a)) (d : D) : desc r i f g h (cell r i d) = g d :=
  descFun_cell r i f g h d

theorem hom_ext (r : A → X) (i : A → D) {f g : C(Space r i, Z)}
    (hOld : ∀ x, f (old r i x) = g (old r i x))
    (hCell : ∀ d, f (cell r i d) = g (cell r i d)) : f = g := by
  ext z
  obtain ⟨z, rfl⟩ := quotientMap_surjective r i z <;> aesop

variable [TopologicalSpace A]

omit [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace D] in
/-- Pulling an old subset back to the disks gives exactly its attached
boundary points. No old point is identified with another old point. -/
theorem cell_preimage_old_image (r : A → X) (i : A → D)
    (hi : Function.Injective i) (S : Set X) :
    (cell r i) ⁻¹' ((old r i) '' S) = i '' (r ⁻¹' S) := by
  ext d
  constructor
  · rintro ⟨x, hx, he⟩
    by_cases hd : d ∈ Set.range i
    · refine ⟨Classical.choose hd, ?_, Classical.choose_spec hd⟩
      have hr : x = r (Classical.choose hd) := by
        apply Sum.inl_injective
        simp only [cell] at he
        rw [dite_eq_left hd] at he
        exact he
      grind
    · have he' := he
      rw [cell_of_not_mem r i d hd] at he'
      exact (Sum.inl_ne_inr he').elim
  · rintro ⟨a, ha, rfl⟩
    exact ⟨r a, ha, (cell_boundary r i hi a).symm⟩

/-- The literal original space embeds as a closed subspace of the actual
attachment, provided the boundary inclusion is a closed embedding. -/
theorem old_isClosedEmbedding (r : A → X) (i : A → D)
    (hr : Continuous r) (hi : IsClosedEmbedding i) : IsClosedEmbedding (old r i) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
    (old_continuous r i) (old_injective r i)
  intro S hS
  apply isClosed_coinduced.mpr
  apply isClosed_sum_iff.mpr
  constructor
  · change IsClosed ((old r i) ⁻¹' (_ '' S))
    rwa [Set.preimage_image_eq S (old_injective r i)]
  · change IsClosed ((cell r i) ⁻¹' (_ '' S))
    rw [cell_preimage_old_image r i hi.injective]
    exact hi.isClosedMap _ (hS.preimage hr)

end FiniteChains.RelativeAttachment
namespace FiniteChains.RelativeAttachment
open scoped unitInterval Topology Classical
/-! An explicit homotopy extension for the boundary of a closed unit ball.
Projection away from `(2, 0)` retracts the cylinder onto its bottom and sides.
No homotopy extension hypothesis is assumed. -/

variable (E : Type u) [NormedAddCommGroup E]

abbrev ClosedUnitBall := {x : E // ‖x‖ ≤ 1}
abbrev UnitBoundary := {x : E // ‖x‖ = 1}

def unitBoundaryInclusion : C(UnitBoundary E, ClosedUnitBall E) :=
  ⟨fun x => ⟨x.val, x.property.le⟩, continuous_subtype_val.subtype_mk _⟩

abbrev BallCylinderBoundary :=
  {z : I × ClosedUnitBall E // z.1 = 0 ∨ ‖z.2.val‖ = 1}

variable {E}

def cylinderDenominator (z : I × ClosedUnitBall E) : ℝ :=
  max (2 - (z.1 : ℝ)) (2 * ‖z.2.val‖)

theorem cylinderDenominator_pos (z : I × ClosedUnitBall E) :
    0 < cylinderDenominator z := by
  grind [cylinderDenominator]

def cylinderScale (z : I × ClosedUnitBall E) : ℝ :=
  2 / cylinderDenominator z

theorem cylinderScale_nonneg (z : I × ClosedUnitBall E) :
    0 ≤ cylinderScale z :=
  div_nonneg (by norm_num) (cylinderDenominator_pos z).le

theorem cylinderScale_mul_denominator (z : I × ClosedUnitBall E) :
    cylinderScale z * cylinderDenominator z = 2 :=
  div_mul_cancel₀ _ (ne_of_gt (cylinderDenominator_pos z))

theorem cylinderScale_continuous :
    Continuous (cylinderScale : I × ClosedUnitBall E → ℝ) := by
  apply continuous_const.div
  · unfold cylinderDenominator
    fun_prop
  grind [cylinderDenominator]

def cylinderTime (z : I × ClosedUnitBall E) : I :=
  ⟨2 - cylinderScale z * (2 - (z.1 : ℝ)), by
    have hscale := cylinderScale_nonneg z
    have hmul := cylinderScale_mul_denominator z
    have hden : 2 - z.1 ≤ cylinderDenominator z := le_max_left _ _
    have hbound := mul_le_mul_of_nonneg_left hden hscale
    constructor
    · linarith
    · have hone := (by
      apply (le_div_iff₀ (cylinderDenominator_pos z)).mpr
      grind [cylinderDenominator] : 1 ≤ cylinderScale z)
      have hlower := mul_le_mul_of_nonneg_left (by grind : 1 ≤ 2 - (z.1 : ℝ)) hscale
      linarith⟩

variable [NormedSpace ℝ E]

def cylinderPoint (z : I × ClosedUnitBall E) : ClosedUnitBall E :=
  ⟨cylinderScale z • z.2.val, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cylinderScale_nonneg z)]
    have hden : _ ≤ cylinderDenominator z := le_max_right _ _
    have hm := mul_le_mul_of_nonneg_left hden (cylinderScale_nonneg z)
    grind [cylinderScale_mul_denominator]⟩

theorem cylinderTime_or_point_boundary (z : I × ClosedUnitBall E) :
    cylinderTime z = 0 ∨ ‖(cylinderPoint z).val‖ = 1 := by
  by_cases h : 2 * ‖z.2.val‖ ≤ 2 - z.1
  · left
    apply Subtype.ext
    have he := cylinderScale_mul_denominator z
    simp_all [cylinderDenominator, cylinderTime]
  · right
    have he := cylinderScale_mul_denominator z
    rw [cylinderDenominator, max_eq_right (le_of_not_ge h)] at he
    change ‖cylinderScale z • z.2.val‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cylinderScale_nonneg z)]
    nlinarith

/-- The actual cylinder retraction, valid for every real normed vector space. -/
def ballCylinderRetraction : C(I × ClosedUnitBall E, BallCylinderBoundary E) :=
  ⟨fun z => ⟨(cylinderTime z, cylinderPoint z), cylinderTime_or_point_boundary z⟩,
    (((continuous_const.sub (cylinderScale_continuous.mul
        (continuous_const.sub continuous_fst.subtype_val))).subtype_mk _).prodMk ((cylinderScale_continuous.smul continuous_snd.subtype_val).subtype_mk _)).subtype_mk _⟩

omit [NormedSpace ℝ E] in
theorem cylinderScale_eq_one (z : I × ClosedUnitBall E)
    (hz : z.1 = 0 ∨ ‖z.2.val‖ = 1) : cylinderScale z = 1 := by
  have hden  := by
    apply le_antisymm (by
      grind [cylinderDenominator] : cylinderDenominator z ≤ 2)
    cases hz <;> simp_all [cylinderDenominator]
  simp_all [cylinderScale]

theorem ballCylinderRetraction_fixed (z : BallCylinderBoundary E) :
    ballCylinderRetraction z.val = z := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change 2 - _ = _
    grind [cylinderScale_eq_one]
  · apply Subtype.ext
    change cylinderScale z.val • z.val.2.val = z.val.2.val
    rw [cylinderScale_eq_one z.val z.property, one_smul]

variable {Z : Type v} [TopologicalSpace Z]

def ballBoundaryPastingFun (f : C(ClosedUnitBall E, Z))
    (H : C(I × UnitBoundary E, Z)) (z : BallCylinderBoundary E) : Z :=
  if ht : z.val.1 = 0 then f z.val.2
  else H (z.val.1, ⟨z.val.2.val, z.property.resolve_left ht⟩)

omit [NormedSpace ℝ E] in
theorem ballBoundaryPastingFun_bottom (f : C(ClosedUnitBall E, Z))
    (H : C(I × UnitBoundary E, Z)) (z : BallCylinderBoundary E) (hz : z.val.1 = 0) :
    ballBoundaryPastingFun f H z = f z.val.2 := by
  simp_all [ballBoundaryPastingFun]

omit [NormedSpace ℝ E] in
theorem ballBoundaryPastingFun_side (f : C(ClosedUnitBall E, Z))
    (H : C(I × UnitBoundary E, Z))
    (h₀ : ∀ x, H (0, x) = f (unitBoundaryInclusion E x))
    (z : BallCylinderBoundary E) (hz : ‖z.val.2.val‖ = 1) :
    ballBoundaryPastingFun f H z = H (z.val.1, ⟨z.val.2.val, hz⟩) := by
  by_cases ht : z.val.1 = 0
  · rw [ballBoundaryPastingFun_bottom f H z ht, ht, h₀]
    rfl
  simp_all [ballBoundaryPastingFun]

/-- The supplied disk map and its boundary homotopy paste continuously on
the closed bottom and side of the cylinder. -/
def ballBoundaryPasting (f : C(ClosedUnitBall E, Z))
    (H : C(I × UnitBoundary E, Z))
    (h₀ : ∀ x, H (0, x) = f (unitBoundaryInclusion E x)) :
    C(BallCylinderBoundary E, Z) where
  toFun := ballBoundaryPastingFun f H
  continuous_toFun := by
    let B : Set (BallCylinderBoundary E) := {z | z.val.1 = 0}
    let S : Set (BallCylinderBoundary E) := {z | ‖z.val.2.val‖ = 1}
    rw [← continuousOn_univ, ← (by
      aesop : B ∪ S = Set.univ)]
    exact (by
      apply ((f.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousOn).congr
      intro z hz
      grind [ballBoundaryPastingFun] : ContinuousOn (ballBoundaryPastingFun f H) B).union_of_isClosed (by
      rw [continuousOn_iff_continuous_domRestrict]
      let k : C(S, I × UnitBoundary E) := {
        toFun := fun z => (z.val.val.1, ⟨z.val.val.2.val, z.property⟩)
        continuous_toFun := by fun_prop }
      rw [(by
        funext z
        exact ballBoundaryPastingFun_side f H h₀ z.val z.property : S.domRestrict _ = H ∘ k)]
      fun_prop) (isClosed_eq (by fun_prop) continuous_const) (isClosed_eq (by fun_prop) continuous_const)

/-- Explicit homotopy extension across a closed disk. -/
def ballHomotopyExtension (f : C(ClosedUnitBall E, Z))
    (H : C(I × UnitBoundary E, Z))
    (h₀ : ∀ x, H (0, x) = f (unitBoundaryInclusion E x)) :
    C(I × ClosedUnitBall E, Z) :=
  (ballBoundaryPasting f H h₀).comp ballCylinderRetraction

@[simp] theorem ballHomotopyExtension_zero (f : C(ClosedUnitBall E, Z))
    (H : C(I × UnitBoundary E, Z))
    (h₀ : ∀ x, H (0, x) = f (unitBoundaryInclusion E x)) (x : ClosedUnitBall E) :
    ballHomotopyExtension f H h₀ (0, x) = f x := by
  change ballBoundaryPasting f H h₀ _ = f x
  rw [ballCylinderRetraction_fixed ⟨(0, x), Or.inl rfl⟩]
  exact ballBoundaryPastingFun_bottom f H _ rfl

@[simp] theorem ballHomotopyExtension_boundary (f : C(ClosedUnitBall E, Z))
    (H : C(I × UnitBoundary E, Z))
    (h₀ : ∀ x, H (0, x) = f (unitBoundaryInclusion E x))
    (t : I) (x : UnitBoundary E) :
    ballHomotopyExtension f H h₀ (t, unitBoundaryInclusion E x) = H (t, x) := by
  change ballBoundaryPasting f H h₀
    _ = _
  rw [ballCylinderRetraction_fixed
    ⟨(t, unitBoundaryInclusion E x), Or.inr x.property⟩]
  exact ballBoundaryPastingFun_side f H h₀ _ x.property

end FiniteChains.RelativeAttachment
namespace FiniteChains.RelativeAttachment
open scoped unitInterval Topology Classical
/-! Homotopy extension for the literal old subspace of an attachment.
Currying in the compact time coordinate proves joint continuity on the
quotient attachment even when infinitely many cells are adjoined. -/

variable {A D X : Type u} [TopologicalSpace A] [TopologicalSpace D] [TopologicalSpace X]

/-- The ordinary homotopy extension property, retaining both equations as
equalities of actual continuous maps. -/
def HasHomotopyExtension (i : A → D) : Prop :=
  ∀ (Z : Type u) [TopologicalSpace Z] (f : C(D, Z)) (H : C(I × A, Z)),
    (∀ a, H (0, a) = f (i a)) →
    ∃ G : C(I × D, Z), (∀ d, G (0, d) = f d) ∧
      ∀ t a, G (t, i a) = H (t, a)

theorem HasHomotopyExtension.homeomorph {A' D' : Type u}
    [TopologicalSpace A'] [TopologicalSpace D'] {i : A → D}
    (h : HasHomotopyExtension i) (e : A ≃ₜ A') (d : D ≃ₜ D')
    (j : A' → D') (hsq : ∀ a, j (e a) = d (i a)) : HasHomotopyExtension j := by
  intro Z _ f H h₀
  let f'  := f.comp d.toContinuousMap
  let H' : C(I × A, Z) := H.comp
    ⟨fun ta => (ta.1, e ta.2), continuous_fst.prodMk (e.continuous.comp continuous_snd)⟩
  obtain ⟨G, hG₀, hGA⟩ := h Z f' H' (by
    aesop)
  refine ⟨G.comp ⟨fun td => (td.1, d.symm td.2),
    continuous_fst.prodMk (d.symm.continuous.comp continuous_snd)⟩, ?_, ?_⟩
  · aesop
  · intro t a
    change G (t, _) = _
    rw [(by
      apply d.injective
      rw [d.apply_symm_apply, ← hsq, e.apply_symm_apply] : d.symm (j a) = i (e.symm a)), hGA]
    aesop

/-- The boundary of a real normed unit ball has homotopy extension by the
explicit radial cylinder retraction. -/
theorem unitBoundary_hasHomotopyExtension (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasHomotopyExtension (unitBoundaryInclusion E) := fun Z _ f H h₀ => ⟨ballHomotopyExtension f H h₀,
    ballHomotopyExtension_zero f H h₀, ballHomotopyExtension_boundary f H h₀⟩

end FiniteChains.RelativeAttachment
namespace FiniteChains.RelativeAttachment
open scoped unitInterval Topology Classical
/-! Continuous pasting on the two ends and the side of a cylinder.
The side is any closed subspace, including an arbitrary disjoint family of
disk boundaries. -/

variable {D : Type u} [TopologicalSpace D] (S : Set D)

abbrev FullCylinderBoundary :=
  {z : I × D // z.1 = 0 ∨ z.1 = 1 ∨ z.2 ∈ S}

variable {Z : Type v} [TopologicalSpace Z]

def fullCylinderPastingFun (f₀ f₁ : C(D, Z)) (H : C(I × S, Z))
    (z : FullCylinderBoundary S) : Z :=
  if h₀ : z.val.1 = 0 then f₀ z.val.2
  else if h₁ : z.val.1 = 1 then f₁ z.val.2
  else H (z.val.1, ⟨z.val.2, (z.property.resolve_left h₀).resolve_left h₁⟩)

theorem fullCylinderPastingFun_zero (f₀ f₁ : C(D, Z)) (H : C(I × S, Z))
    (z : FullCylinderBoundary S) (hz : z.val.1 = 0) :
    fullCylinderPastingFun S f₀ f₁ H z = f₀ z.val.2 := by
  simp_all [fullCylinderPastingFun]

theorem fullCylinderPastingFun_one (f₀ f₁ : C(D, Z)) (H : C(I × S, Z))
    (z : FullCylinderBoundary S) (hz : z.val.1 = 1) :
    fullCylinderPastingFun S f₀ f₁ H z = f₁ z.val.2 := by
  simp_all [fullCylinderPastingFun]

theorem fullCylinderPastingFun_side (f₀ f₁ : C(D, Z)) (H : C(I × S, Z))
    (h₀ : ∀ x, H (0, x) = f₀ x.val) (h₁ : ∀ x, H (1, x) = f₁ x.val)
    (z : FullCylinderBoundary S) (hz : z.val.2 ∈ S) :
    fullCylinderPastingFun S f₀ f₁ H z = H (z.val.1, ⟨z.val.2, hz⟩) := by
  all_goals grind [fullCylinderPastingFun]

/-- Pasting on the full cylinder boundary, with exact formulas on each of
the three closed pieces. -/
def fullCylinderPasting (hS : IsClosed S) (f₀ f₁ : C(D, Z)) (H : C(I × S, Z))
    (h₀ : ∀ x, H (0, x) = f₀ x.val) (h₁ : ∀ x, H (1, x) = f₁ x.val) :
    C(FullCylinderBoundary S, Z) where
  toFun := fullCylinderPastingFun S f₀ f₁ H
  continuous_toFun := by
    let B₀ : Set (FullCylinderBoundary S) := {z | z.val.1 = 0}
    let B₁ : Set (FullCylinderBoundary S) := {z | z.val.1 = 1}
    let C : Set (FullCylinderBoundary S) := {z | z.val.2 ∈ S}
    have hb₀ : IsClosed B₀ := isClosed_eq (by fun_prop) continuous_const
    have hb₁ : IsClosed B₁ := isClosed_eq (by fun_prop) continuous_const
    rw [← continuousOn_univ, ← (by
      apply Set.eq_univ_of_forall
      intro z
      rcases z.property with h | h | h
      · grind
      · grind
      grind : (B₀ ∪ B₁) ∪ C = Set.univ)]
    exact ((by
      apply ((f₀.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousOn).congr
      exact fun z hz => fullCylinderPastingFun_zero S f₀ f₁ H z hz : ContinuousOn (fullCylinderPastingFun S f₀ f₁ H) B₀).union_of_isClosed (by
      apply ((f₁.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousOn).congr
      exact fun z hz => fullCylinderPastingFun_one S f₀ f₁ H z hz) hb₀ hb₁).union_of_isClosed (by
      rw [continuousOn_iff_continuous_restrict]
      let k : C(C, I × S) := {
        toFun := fun z => (z.val.val.1, ⟨z.val.val.2, z.property⟩)
        continuous_toFun := by fun_prop }
      rw [(by
        funext z
        exact fullCylinderPastingFun_side S f₀ f₁ H h₀ h₁ z.val z.property : C.domRestrict (fullCylinderPastingFun S f₀ f₁ H) = H ∘ k)]
      fun_prop) (hb₀.union hb₁) (hS.preimage (continuous_snd.comp continuous_subtype_val))

@[simp] theorem fullCylinderPasting_zero (hS : IsClosed S) (f₀ f₁ : C(D, Z))
    (H : C(I × S, Z)) (h₀ : ∀ x, H (0, x) = f₀ x.val)
    (h₁ : ∀ x, H (1, x) = f₁ x.val) (d : D) :
    fullCylinderPasting S hS f₀ f₁ H h₀ h₁ ⟨(0, d), Or.inl rfl⟩ = f₀ d :=
  fullCylinderPastingFun_zero S f₀ f₁ H _ rfl

@[simp] theorem fullCylinderPasting_one (hS : IsClosed S) (f₀ f₁ : C(D, Z))
    (H : C(I × S, Z)) (h₀ : ∀ x, H (0, x) = f₀ x.val)
    (h₁ : ∀ x, H (1, x) = f₁ x.val) (d : D) :
    fullCylinderPasting S hS f₀ f₁ H h₀ h₁ ⟨(1, d), Or.inr (Or.inl rfl)⟩ = f₁ d :=
  fullCylinderPastingFun_one S f₀ f₁ H _ rfl

@[simp] theorem fullCylinderPasting_side (hS : IsClosed S) (f₀ f₁ : C(D, Z))
    (H : C(I × S, Z)) (h₀ : ∀ x, H (0, x) = f₀ x.val)
    (h₁ : ∀ x, H (1, x) = f₁ x.val) (t : I) (x : S) :
    fullCylinderPasting S hS f₀ f₁ H h₀ h₁
      ⟨(t, x.val), Or.inr (Or.inr x.property)⟩ = H (t, x) :=
  fullCylinderPastingFun_side S f₀ f₁ H h₀ h₁ _ x.property

end FiniteChains.RelativeAttachment
namespace FiniteChains.RelativeAttachment
open scoped unitInterval Topology Classical
/-! Homotopy extension on the entire boundary of `I × D`, including both
ends. The cylinder is the unit ball for the product supremum norm. -/

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev FullBallCylinderBoundary :=
  {z : I × ClosedUnitBall E // z.1 = 0 ∨ z.1 = 1 ∨ ‖z.2.val‖ = 1}

def ballCylinderForward (z : ClosedUnitBall (ℝ × E)) : I × ClosedUnitBall E :=
  (⟨(z.val.1 + 1) / 2, by
    have h : |z.val.1| ≤ 1 := by
      aesop
    grind⟩,
   ⟨z.val.2, (norm_snd_le z.val).trans z.property⟩)

def ballCylinderInverse (z : I × ClosedUnitBall E) : ClosedUnitBall (ℝ × E) :=
  ⟨(2 * (z.1 : ℝ) - 1, z.2.val), by
    rw [Prod.norm_mk, Real.norm_eq_abs]
    grind⟩

/-- The cylinder is literally a ball in the product norm, after rescaling
its interval coordinate from `[-1,1]` to `[0,1]`. -/
def ballCylinderHomeomorph : ClosedUnitBall (ℝ × E) ≃ₜ I × ClosedUnitBall E where
  toFun := ballCylinderForward E
  invFun := ballCylinderInverse E
  left_inv z := by
    all_goals grind [ballCylinderInverse, ballCylinderForward]
  right_inv z := by
    all_goals simp [ballCylinderForward, ballCylinderInverse]
  continuous_toFun := by
    unfold ballCylinderForward
    fun_prop
  continuous_invFun := by
    unfold ballCylinderInverse
    fun_prop

omit [NormedSpace ℝ E] in
theorem ballCylinderForward_boundary (z : UnitBoundary (ℝ × E)) :
    (ballCylinderHomeomorph E (unitBoundaryInclusion (ℝ × E) z)).1 = 0 ∨
    (ballCylinderHomeomorph E (unitBoundaryInclusion (ℝ × E) z)).1 = 1 ∨
    ‖(ballCylinderHomeomorph E (unitBoundaryInclusion (ℝ × E) z)).2.val‖ = 1 := by
  have he : max |z.val.1| ‖z.val.2‖ = 1 := by
    aesop
  by_cases hs : ‖z.val.2‖ = 1
  · aesop
  by_cases hz : 0 ≤ z.val.1
  · right
    left
    apply Subtype.ext
    change (z.val.1 + 1) / 2 = 1
    grind
  · left
    apply Subtype.ext
    change (z.val.1 + 1) / 2 = 0
    grind

omit [NormedSpace ℝ E] in
theorem ballCylinderInverse_boundary (z : FullBallCylinderBoundary E) :
    ‖((ballCylinderHomeomorph E).symm z.val).val‖ = 1 := by
  apply le_antisymm ((ballCylinderHomeomorph E).symm z.val).property
  change 1 ≤ max ‖2 * (z.val.1 : ℝ) - 1‖ ‖z.val.2.val‖
  rcases z.property with hz | hz | hz
  · simp_all
  · have ht : ‖2 * (z.val.1 : ℝ) - 1‖ = 1 := by norm_num [hz]
    grind
  grind

/-- The sphere for the product norm is exactly the union of the two ends
and the side boundary of the disk cylinder. -/
def ballCylinderBoundaryHomeomorph : UnitBoundary (ℝ × E) ≃ₜ FullBallCylinderBoundary E where
  toFun z := ⟨ballCylinderHomeomorph E (unitBoundaryInclusion (ℝ × E) z),
    ballCylinderForward_boundary E z⟩
  invFun z := ⟨((ballCylinderHomeomorph E).symm z.val).val,
    ballCylinderInverse_boundary E z⟩
  left_inv z := by
    aesop
  right_inv z := by
    apply Subtype.ext
    exact (ballCylinderHomeomorph E).apply_symm_apply z.val
  continuous_toFun :=
    ((ballCylinderHomeomorph E).continuous.comp
      (unitBoundaryInclusion (ℝ × E)).continuous).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp
      ((ballCylinderHomeomorph E).symm.continuous.comp continuous_subtype_val)).subtype_mk _

/-- Relative homotopy extension that also keeps both endpoint disk maps
fixed. This is the geometric input for cancelling a boundary backtrack. -/
theorem fullBallCylinderBoundary_hasHomotopyExtension :
    HasHomotopyExtension (Subtype.val : FullBallCylinderBoundary E → I × ClosedUnitBall E) :=
  (unitBoundary_hasHomotopyExtension _).homeomorph
    (ballCylinderBoundaryHomeomorph E) _ Subtype.val
    (fun _ => rfl)

end FiniteChains.RelativeAttachment
namespace FiniteChains.RelativeAttachment
open scoped unitInterval Topology Classical
/-! Turn a homotopy with a contractible boundary track into a homotopy
relative to that boundary. Endpoint maps are retained exactly. -/

variable {D Z : Type u} [TopologicalSpace D] [TopologicalSpace Z]

end FiniteChains.RelativeAttachment
namespace FiniteChains.RelativeAttachment
open scoped unitInterval Topology Classical
/-! Actual maps under change of the base of a cell attachment. The first
homotopy inverse is constructed from disk homotopy extension. This file does
not assume that the induced map on attachments is an equivalence. -/

variable {A D P K Z : Type u}
variable [TopologicalSpace A] [TopologicalSpace D] [TopologicalSpace P]
variable [TopologicalSpace K] [TopologicalSpace Z]

def attachmentBaseMap (a : A → P) (i : A → D) (hi : Function.Injective i)
    (e : C(P, K)) : C(Space a i, Space (e ∘ a) i) :=
  desc a i ((⟨old (e ∘ a) i, old_continuous (e ∘ a) i⟩ : C(K, Space (e ∘ a) i)).comp e)
    ⟨cell (e ∘ a) i, cell_continuous (e ∘ a) i⟩
    (fun b => (cell_boundary (e ∘ a) i hi b).symm)

omit [TopologicalSpace A] in
@[simp] theorem attachmentBaseMap_old (a : A → P) (i : A → D)
    (hi : Function.Injective i) (e : C(P, K)) (p : P) :
    attachmentBaseMap a i hi e (old a i p) = old (e ∘ a) i (e p) := rfl

omit [TopologicalSpace A] in
@[simp] theorem attachmentBaseMap_cell (a : A → P) (i : A → D)
    (hi : Function.Injective i) (e : C(P, K)) (d : D) :
    attachmentBaseMap a i hi e (cell a i d) = cell (e ∘ a) i d := by
  unfold attachmentBaseMap
  simp

omit [TopologicalSpace A] in
theorem attachmentBaseMap_comp {Q : Type u} [TopologicalSpace Q]
    (a : A → P) (i : A → D) (hi : Function.Injective i)
    (e : C(P, K)) (g : C(K, Q)) :
    (attachmentBaseMap (e ∘ a) i hi g).comp (attachmentBaseMap a i hi e) =
      attachmentBaseMap a i hi (g.comp e) := by
  apply hom_ext a i
  · intro p
    rfl
  · intro d
    simp  
    exact (attachmentBaseMap_cell a i hi (g.comp e) d).symm

/-- A jointly continuous pasting on the attachment. The target is curried
in the compact time coordinate, so the base need not be locally compact. -/
def attachmentHomotopyPasting (a : A → P) (i : A → D)
    (H : C(I × P, Z)) (G : C(I × D, Z))
    (h : ∀ t b, H (t, a b) = G (t, i b)) : C(I × Space a i, Z) :=
  (desc a i ((H.comp ⟨Prod.swap, continuous_swap⟩).curry)
    ((G.comp ⟨Prod.swap, continuous_swap⟩).curry)
    (fun b => ContinuousMap.ext (fun t => h t b))).uncurry.comp
      ⟨Prod.swap, continuous_swap⟩

omit [TopologicalSpace A] in
@[simp] theorem attachmentHomotopyPasting_old (a : A → P) (i : A → D)
    (H : C(I × P, Z)) (G : C(I × D, Z))
    (h : ∀ t b, H (t, a b) = G (t, i b)) (t : I) (p : P) :
    attachmentHomotopyPasting a i H G h (t, old a i p) = H (t, p) := rfl

omit [TopologicalSpace A] in
@[simp] theorem attachmentHomotopyPasting_cell (a : A → P) (i : A → D)
    (H : C(I × P, Z)) (G : C(I × D, Z))
    (h : ∀ t b, H (t, a b) = G (t, i b)) (t : I) (d : D) :
    attachmentHomotopyPasting a i H G h (t, cell a i d) = G (t, d) := by
  dsimp  [attachmentHomotopyPasting]
  simp

end FiniteChains.RelativeAttachment
namespace FiniteChains.RelativeAttachment
open scoped unitInterval Topology Classical
/-! Cancelling a homotopy of attaching maps followed by its reverse. The
boundary contraction is explicit; full-cylinder extension makes the disk
homotopy stationary on the attaching boundary. -/

def backtrackTime (t : I) : I :=
  ⟨min (2 * (t : ℝ)) (2 - 2 * (t : ℝ)), by
    all_goals grind⟩

variable {D P : Type u} [TopologicalSpace D] [TopologicalSpace P]

/-- The composite of the two actual collar maps is homotopic to the
identity. All map equations below are discharged by `desc` in the final
construction of the attaching-homotopy equivalence. -/
theorem attachingBacktrack_homotopic_id (S : Set D) (hS : IsClosed S)
    (hfull : HasHomotopyExtension (Subtype.val : FullCylinderBoundary S → I × D))
    (a₀ a₁ : C(S, P)) (H : a₀.Homotopy a₁)
    (C : C(Space a₁ Subtype.val, Space a₀ Subtype.val))
    (B : C(Space a₀ Subtype.val, Space a₁ Subtype.val))
    (hCold : ∀ p, C (old a₁ Subtype.val p) = old a₀ Subtype.val p)
    (hBold : ∀ p, B (old a₀ Subtype.val p) = old a₁ Subtype.val p)
    (L₀ : C(I × D, Space a₀ Subtype.val))
    (L₁ : C(I × D, Space a₁ Subtype.val))
    (hL₀zero : ∀ d, L₀ (0, d) = cell a₀ Subtype.val d)
    (hL₁zero : ∀ d, L₁ (0, d) = cell a₁ Subtype.val d)
    (hL₀side : ∀ t a, L₀ (t, a.val) = old a₀ Subtype.val (H (t, a)))
    (hL₁side : ∀ t a, L₁ (t, a.val) = old a₁ Subtype.val (H.symm (t, a)))
    (hCcell : ∀ d, C (cell a₁ Subtype.val d) = L₀ (1, d))
    (hBcell : ∀ d, B (cell a₀ Subtype.val d) = L₁ (1, d)) :
    (C.comp B).Homotopic (ContinuousMap.id (Space a₀ Subtype.val)) := by
  let f₀ : C(D, Space a₀ Subtype.val) := ⟨cell a₀ Subtype.val, cell_continuous _ _⟩
  let fm  :=
    C.comp ⟨cell a₁ Subtype.val, cell_continuous _ _⟩
  let f₁  := (C.comp B).comp f₀
  let F₀ : f₀.Homotopy fm := {
    toContinuousMap := L₀
    map_zero_left := hL₀zero
    map_one_left := fun d => (hCcell d).symm }
  let F₁ : fm.Homotopy f₁ := {
    toContinuousMap := C.comp L₁
    map_zero_left := fun d => congrArg C (hL₁zero d)
    map_one_left := fun d => congrArg C (hBcell d).symm }
  let F  := F₀.trans F₁
  have hFside (t : I) (a : S) :
      F (t, a.val) = old a₀ Subtype.val (H (backtrackTime t, a)) := by
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs with ht
    · change L₀ (_, a.val) = _
      grind [backtrackTime]
    · change C (L₁ (_, a.val)) = _
      rw [hL₁side, hCold]
      change old a₀ Subtype.val (H (unitInterval.symm _, a)) = _
      grind [backtrackTime]
  let J : C(I × (I × S), Space a₀ Subtype.val) := {
    toFun := fun sta => old a₀ Subtype.val
      (H (_, sta.2.2))
    continuous_toFun := (old_continuous _ _).comp (H.continuous.comp
      ((by
    apply Continuous.subtype_mk
    fun_prop : Continuous (fun sta : I × (I × S) =>
      unitInterval.symm sta.1 * backtrackTime sta.2.1)).prodMk (continuous_snd.comp continuous_snd))) }
  have hJ₀ (t : I) (a : S) : J (0, (t, a)) = F (t, a.val) := by
    change old a₀ Subtype.val _ = _
    grind
  have hJ₁ (t : I) (a : S) : J (1, (t, a)) = f₀ a.val := by
    change old a₀ Subtype.val _ =
      cell a₀ Subtype.val a.val
    simp  [H.apply_zero]
    exact (cell_boundary a₀ Subtype.val Subtype.val_injective a).symm
  have hJl (s : I) (a : S) : J (s, (0, a)) = f₀ a.val := by
    change old a₀ Subtype.val _ =
      cell a₀ Subtype.val a.val
    rw [(by
      simp [backtrackTime] : backtrackTime 0 = 0), mul_zero, H.apply_zero]
    exact (cell_boundary a₀ Subtype.val Subtype.val_injective a).symm
  have hJr (s : I) (a : S) : J (s, (1, a)) = f₁ a.val := by
    change old a₀ Subtype.val _ =
      C (B (cell a₀ Subtype.val a.val))
    rw [(by
      simp [backtrackTime] : backtrackTime 1 = 0), mul_zero, H.apply_zero,
      cell_boundary a₀ Subtype.val Subtype.val_injective, hBold, hCold]
  obtain ⟨G⟩ := (by
    let P₀ : C(D, _) := {
      toFun := fun d => ContinuousMap.const I _
      continuous_toFun := ContinuousMap.continuous_const'.comp f₀.continuous }
    let P₁ : C(D, _) := {
      toFun := fun d => ContinuousMap.const I _
      continuous_toFun := ContinuousMap.continuous_const'.comp f₁.continuous }
    let PS  :=
      (J.comp ⟨fun z  => (z.2, z.1), continuous_swap⟩).curry
    have hP₀ : ∀ a, PS (0, a) = P₀ a.val := by
      intro a
      apply ContinuousMap.ext
      exact fun s => hJl s a
    have hP₁ : ∀ a, PS (1, a) = P₁ a.val := by
      intro a
      apply ContinuousMap.ext
      exact fun s => hJr s a
    let PB  :=
      fullCylinderPasting S hS P₀ P₁ PS hP₀ hP₁
    let HB  :=
      PB.uncurry.comp ⟨Prod.swap, continuous_swap⟩
    have hBleft (s : I) (d : D) :
        HB (s, ⟨(0, d), Or.inl rfl⟩) = f₀ d := by
      exact congrArg (fun f  => f s)
        (fullCylinderPasting_zero S hS P₀ P₁ PS hP₀ hP₁ d)
    have hBright (s : I) (d : D) :
        HB (s, ⟨(1, d), Or.inr (Or.inl rfl)⟩) = f₁ d := by
      exact congrArg (fun f  => f s)
        (fullCylinderPasting_one S hS P₀ P₁ PS hP₀ hP₁ d)
    have hBside (s t : I) (a : S) :
        HB (s, ⟨(t, a.val), Or.inr (Or.inr a.property)⟩) = J (s, (t, a)) := by
      exact congrArg (fun f  => f s)
        (fullCylinderPasting_side S hS P₀ P₁ PS hP₀ hP₁ t a)
    obtain ⟨G, _, hGB⟩ := hfull (Space (⇑a₀) Subtype.val) F.toContinuousMap HB (by
      intro b
      rcases b.property with hb | hb | hb
      · rw [(by
          grind : b = ⟨(0, b.val.2), Or.inl rfl⟩), hBleft]
        simp
      · rw [(by
          grind : b = ⟨(1, b.val.2), Or.inr (Or.inl rfl)⟩), hBright]
        simp
      · exact (hBside 0 b.val.1 ⟨b.val.2, hb⟩).trans (hJ₀ _ _))
    refine ⟨{
      toFun := fun td => G (1, td)
      continuous_toFun := G.continuous.comp (continuous_const.prodMk continuous_id)
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }⟩
    · intro d
      exact (hGB 1 ⟨(0, d), Or.inl rfl⟩).trans (hBleft 1 d)
    · intro d
      exact (hGB 1 ⟨(1, d), _⟩).trans (hBright 1 d)
    · intro t d hd
      exact (hGB 1 ⟨(t, d), _⟩).trans
        ((hBside 1 t ⟨d, hd⟩).trans (hJ₁ t ⟨d, hd⟩)) : f₀.HomotopicRel f₁ S)
  let HOld : C(I × P, Space a₀ Subtype.val) :=
    ⟨fun tp => old a₀ Subtype.val tp.2, (old_continuous _ _).comp continuous_snd⟩
  have hg : ∀ t a, HOld (t, a₀ a) = G (t, a.val) := by
    intro t a
    rw [G.eq_fst t a.property]
    exact (cell_boundary a₀ Subtype.val Subtype.val_injective a).symm
  let T := attachmentHomotopyPasting a₀ Subtype.val HOld G.toContinuousMap hg
  have Htotal : ContinuousMap.Homotopy (ContinuousMap.id _)
      (C.comp B) := {
    toContinuousMap := T
    map_zero_left := by
      intro z
      obtain ⟨w, rfl⟩ := quotientMap_surjective a₀ Subtype.val z
      cases w with
      | inl p => rfl
      | inr d => exact (attachmentHomotopyPasting_cell a₀ Subtype.val
          HOld G.toContinuousMap hg 0 d).trans (G.apply_zero d)
    map_one_left := by
      intro z
      obtain ⟨w, rfl⟩ := quotientMap_surjective a₀ Subtype.val z
      cases w with
      | inl p => exact ((congrArg C (hBold p)).trans (hCold p)).symm
      | inr d => exact (attachmentHomotopyPasting_cell a₀ Subtype.val
          HOld G.toContinuousMap hg 1 d).trans (G.apply_one d) }
  exact ⟨Htotal.symm⟩

/-! Homotopic attaching maps have homotopy equivalent attachment spaces.
The equivalence is the identity on the literal old summand. The inverse
and both homotopies are constructed using disk and cylinder extension. -/

theorem exists_attachingDiskExtension (S : Set D)
    (hext : HasHomotopyExtension (Subtype.val : S → D))
    (a₀ a₁ : C(S, P)) (H : a₀.Homotopy a₁) :
    ∃ L : C(I × D, Space a₀ Subtype.val),
      (∀ d, L (0, d) = cell a₀ Subtype.val d) ∧
      ∀ t a, L (t, a.val) = old a₀ Subtype.val (H (t, a)) := by
  apply hext _
    ⟨cell a₀ Subtype.val, cell_continuous _ _⟩
    ((⟨old a₀ Subtype.val, old_continuous _ _⟩ : C(P, Space a₀ Subtype.val)).comp
      H.toContinuousMap)
  intro a
  change old a₀ Subtype.val (H (0, a)) = cell a₀ Subtype.val a.val
  rw [H.apply_zero]
  exact (cell_boundary a₀ Subtype.val Subtype.val_injective a).symm

def attachingDiskExtension (S : Set D)
    (hext : HasHomotopyExtension (Subtype.val : S → D))
    (a₀ a₁ : C(S, P)) (H : a₀.Homotopy a₁) : C(I × D, Space a₀ Subtype.val) :=
  Classical.choose (exists_attachingDiskExtension S hext a₀ a₁ H)

theorem attachingDiskExtension_zero (S : Set D)
    (hext : HasHomotopyExtension (Subtype.val : S → D))
    (a₀ a₁ : C(S, P)) (H : a₀.Homotopy a₁) (d : D) :
    attachingDiskExtension S hext a₀ a₁ H (0, d) = cell a₀ Subtype.val d :=
  (Classical.choose_spec (exists_attachingDiskExtension S hext a₀ a₁ H)).1 d

theorem attachingDiskExtension_side (S : Set D)
    (hext : HasHomotopyExtension (Subtype.val : S → D))
    (a₀ a₁ : C(S, P)) (H : a₀.Homotopy a₁) (t : I) (a : S) :
    attachingDiskExtension S hext a₀ a₁ H (t, a.val) = old a₀ Subtype.val (H (t, a)) :=
  (Classical.choose_spec (exists_attachingDiskExtension S hext a₀ a₁ H)).2 t a

def attachingBackwardMap (S : Set D)
    (hext : HasHomotopyExtension (Subtype.val : S → D))
    (a₀ a₁ : C(S, P)) (H : a₀.Homotopy a₁) :
    C(Space a₁ Subtype.val, Space a₀ Subtype.val) :=
  desc a₁ Subtype.val ⟨old a₀ Subtype.val, old_continuous _ _⟩
    ((attachingDiskExtension S hext a₀ a₁ H).comp
      ⟨fun d => (1, d), continuous_const.prodMk continuous_id⟩)
    (fun a => by
      change old a₀ Subtype.val _ = attachingDiskExtension S hext a₀ a₁ H (1, a.val)
      rw [attachingDiskExtension_side, H.apply_one])

@[simp] theorem attachingBackwardMap_old (S : Set D)
    (hext : HasHomotopyExtension (Subtype.val : S → D))
    (a₀ a₁ : C(S, P)) (H : a₀.Homotopy a₁) (p : P) :
    attachingBackwardMap S hext a₀ a₁ H (old a₁ Subtype.val p) = old a₀ Subtype.val p := rfl

@[simp] theorem attachingBackwardMap_cell (S : Set D)
    (hext : HasHomotopyExtension (Subtype.val : S → D))
    (a₀ a₁ : C(S, P)) (H : a₀.Homotopy a₁) (d : D) :
    attachingBackwardMap S hext a₀ a₁ H (cell a₁ Subtype.val d) =
      attachingDiskExtension S hext a₀ a₁ H (1, d) := by
  unfold attachingBackwardMap
  simp

def attachingHomotopyEquiv (S : Set D) (hS : IsClosed S)
    (hext : HasHomotopyExtension (Subtype.val : S → D))
    (hfull : HasHomotopyExtension (Subtype.val : FullCylinderBoundary S → I × D))
    (a₀ a₁ : C(S, P)) (H : a₀.Homotopy a₁) :
    ContinuousMap.HomotopyEquiv (Space a₀ Subtype.val) (Space a₁ Subtype.val) where
  toFun := attachingBackwardMap S hext a₁ a₀ H.symm
  invFun := attachingBackwardMap S hext a₀ a₁ H
  left_inv := attachingBacktrack_homotopic_id S hS hfull a₀ a₁ H _ _
    (attachingBackwardMap_old S hext a₀ a₁ H)
    (attachingBackwardMap_old S hext a₁ a₀ H.symm)
    (attachingDiskExtension S hext a₀ a₁ H)
    (attachingDiskExtension S hext a₁ a₀ H.symm)
    (attachingDiskExtension_zero S hext a₀ a₁ H)
    (attachingDiskExtension_zero S hext a₁ a₀ H.symm)
    (attachingDiskExtension_side S hext a₀ a₁ H)
    (attachingDiskExtension_side S hext a₁ a₀ H.symm)
    (attachingBackwardMap_cell S hext a₀ a₁ H)
    (attachingBackwardMap_cell S hext a₁ a₀ H.symm)
  right_inv := by
    apply attachingBacktrack_homotopic_id S hS hfull a₁ a₀ H.symm _ _
      (attachingBackwardMap_old S hext a₁ a₀ H.symm)
      (attachingBackwardMap_old S hext a₀ a₁ H)
      _
      _
      (attachingDiskExtension_zero S hext a₁ a₀ H.symm)
      (attachingDiskExtension_zero S hext a₀ a₁ H)
      (attachingDiskExtension_side S hext a₁ a₀ H.symm) _
      (attachingBackwardMap_cell S hext a₁ a₀ H.symm)
      (attachingBackwardMap_cell S hext a₀ a₁ H)
    intro t a
    simpa using
      attachingDiskExtension_side S hext a₀ a₁ H t a

end FiniteChains.RelativeAttachment
namespace FiniteChains.RelativeAttachment
open scoped Classical
/-! Reparametrizing the boundary changes neither the literal old points
nor the attached disk points, and gives a genuine homeomorphism. -/

variable {A D P : Type u} [TopologicalSpace A] [TopologicalSpace D] [TopologicalSpace P]

def attachmentBoundaryReparamForward (a : A → P) (i : A → D) (S : Set D)
    (b : A ≃ₜ S) (hb : ∀ x, (b x).val = i x) :
    C(Space a i, Space (a ∘ b.symm) Subtype.val) :=
  desc a i ⟨old (a ∘ b.symm) Subtype.val, old_continuous _ _⟩
    ⟨cell (a ∘ b.symm) Subtype.val, cell_continuous _ _⟩ (fun x => by
      change _ = cell _ Subtype.val _
      rw [← hb x, cell_boundary _ Subtype.val Subtype.val_injective]
      simp)

def attachmentBoundaryReparamBackward (a : A → P) (i : A → D)
    (hi : Function.Injective i) (S : Set D)
    (b : A ≃ₜ S) (hb : ∀ x, (b x).val = i x) :
    C(Space (a ∘ b.symm) Subtype.val, Space a i) :=
  desc (a ∘ b.symm) Subtype.val ⟨old a i, old_continuous _ _⟩
    ⟨cell a i, cell_continuous _ _⟩ (fun x => by
      change old a i (a _) = cell a i x.val
      rw [← ((hb _).symm.trans (congrArg Subtype.val (b.apply_symm_apply x))), cell_boundary a i hi])

def attachmentBoundaryReparam (a : A → P) (i : A → D)
    (hi : Function.Injective i) (S : Set D)
    (b : A ≃ₜ S) (hb : ∀ x, (b x).val = i x) :
    Space a i ≃ₜ Space (a ∘ b.symm) Subtype.val where
  toFun := attachmentBoundaryReparamForward a i S b hb
  invFun := attachmentBoundaryReparamBackward a i hi S b hb
  left_inv z := by
    obtain ⟨w, rfl⟩ := quotientMap_surjective a i z
    cases w with
    | inl p => rfl
    | inr d =>
      change desc _ _ _ _ _ (desc _ _ _ _ _ (cell a i d)) = cell a i d
      simp
  right_inv z := by
    obtain ⟨w, rfl⟩ := quotientMap_surjective _ Subtype.val z
    cases w with
    | inl p => rfl
    | inr d =>
      change desc _ _ _ _ _ (desc _ _ _ _ _ (cell _ Subtype.val d)) = _
      aesop
  continuous_toFun := (attachmentBoundaryReparamForward a i S b hb).continuous
  continuous_invFun := (attachmentBoundaryReparamBackward a i hi S b hb).continuous

@[simp] theorem attachmentBoundaryReparam_old (a : A → P) (i : A → D)
    (hi : Function.Injective i) (S : Set D)
    (b : A ≃ₜ S) (hb : ∀ x, (b x).val = i x) (p : P) :
    attachmentBoundaryReparam a i hi S b hb (old a i p) =
      old (a ∘ b.symm) Subtype.val p := rfl

@[simp] theorem attachmentBoundaryReparam_cell (a : A → P) (i : A → D)
    (hi : Function.Injective i) (S : Set D)
    (b : A ≃ₜ S) (hb : ∀ x, (b x).val = i x) (d : D) :
    attachmentBoundaryReparam a i hi S b hb (cell a i d) =
      cell (a ∘ b.symm) Subtype.val d := by
  change attachmentBoundaryReparamForward a i S b hb _ = _
  unfold attachmentBoundaryReparamForward
  simp

@[simp] theorem attachmentBoundaryReparam_symm_old (a : A → P) (i : A → D)
    (hi : Function.Injective i) (S : Set D)
    (b : A ≃ₜ S) (hb : ∀ x, (b x).val = i x) (p : P) :
    (attachmentBoundaryReparam a i hi S b hb).symm (old (a ∘ b.symm) Subtype.val p) =
      old a i p := rfl

@[simp] theorem attachmentBoundaryReparam_symm_cell (a : A → P) (i : A → D)
    (hi : Function.Injective i) (S : Set D)
    (b : A ≃ₜ S) (hb : ∀ x, (b x).val = i x) (d : D) :
    (attachmentBoundaryReparam a i hi S b hb).symm (cell (a ∘ b.symm) Subtype.val d) =
      cell a i d := by
  change attachmentBoundaryReparamBackward a i hi S b hb
    _ = _
  unfold attachmentBoundaryReparamBackward
  simp

end FiniteChains.RelativeAttachment
namespace FiniteChains.RelativeAttachment
open Topology
open scoped Classical unitInterval
/-! Attaching a contractible pointed space at one old point preserves
the homotopy type by an explicit contraction. This is the geometric
ingredient for adding a dummy generator together with its killing disk. -/

variable {A X D : Type u} [TopologicalSpace X] [TopologicalSpace D]

theorem attachmentQuotientMap_isQuotientMap (r : A → X) (i : A → D) :
    IsQuotientMap (quotientMap r i) :=
  ⟨⟨rfl⟩, quotientMap_surjective r i⟩

omit [TopologicalSpace X] [TopologicalSpace D] in
/-- Injectivity of the attaching map keeps the entire disk embedded,
including its boundary. -/
theorem attachmentCell_injective (r : A → X) (i : A → D) (hr : Function.Injective r) :
    Function.Injective (cell r i) := by
  intro d e h
  all_goals grind [cell]

omit [TopologicalSpace X] [TopologicalSpace D] in
theorem attachmentCell_mem_old_iff (r : A → X) (i : A → D) (d : D) :
    cell r i d ∈ Set.range (old r i) ↔ d ∈ Set.range i := by
  by_cases hd : d ∈ Set.range i <;> simp_all [cell, old]

abbrev PointAttachment (x : X) (d : D) :=
  Space (fun _ : PUnit => x) (fun _ : PUnit => d)

def pointOld (x : X) (d : D) : C(X, PointAttachment x d) :=
  ⟨old (fun _ : PUnit => x) (fun _ : PUnit => d), old_continuous _ _⟩

def pointCell (x : X) (d : D) : C(D, PointAttachment x d) :=
  ⟨cell (fun _ : PUnit => x) (fun _ : PUnit => d), cell_continuous _ _⟩

theorem pointCell_injective (x : X) (d : D) : Function.Injective (pointCell x d) :=
  attachmentCell_injective (fun _  => x) _
    (fun _ _ _ => Subsingleton.elim _ _)

@[simp] theorem pointCell_mark (x : X) (d : D) : pointCell x d d = pointOld x d x :=
  cell_boundary (fun _  => x) _
    (fun _ _ _ => Subsingleton.elim _ _) PUnit.unit

theorem pointCell_mem_old_iff (x : X) (d c : D) :
    pointCell x d c ∈ Set.range (pointOld x d) ↔ c = d := by
  change cell _ _ c ∈
    Set.range (old _ _) ↔ c = d
  grind [attachmentCell_mem_old_iff]

def pointProjection (x : X) (d : D) : C(PointAttachment x d, X) :=
  desc (fun _ : PUnit => x) (fun _ : PUnit => d)
    (ContinuousMap.id X) (ContinuousMap.const D x) (fun _ => rfl)

@[simp] theorem pointProjection_old (x : X) (d : D) (y : X) :
    pointProjection x d (pointOld x d y) = y := rfl

@[simp] theorem pointProjection_cell (x : X) (d c : D) :
    pointProjection x d (pointCell x d c) = x := desc_cell ..

def pointAttachmentContraction (x : X) (d : D)
    (H : (ContinuousMap.const D d).Homotopy (ContinuousMap.id D))
    (hfix : ∀ t, H (t, d) = d) :
    ((pointOld x d).comp (pointProjection x d)).Homotopy (ContinuousMap.id (PointAttachment x d)) := by
  let F : C(I × X, PointAttachment x d) := (pointOld x d).comp ⟨Prod.snd, continuous_snd⟩
  let G : C(I × D, PointAttachment x d) := (pointCell x d).comp H.toContinuousMap
  have hbd : ∀ t (a : PUnit), F (t, x) = G (t, d) := by
    intro t _a
    change pointOld x d x = pointCell x d (H (t, d))
    grind [pointCell_mark]
  let L := attachmentHomotopyPasting (fun _ : PUnit => x) (fun _ : PUnit => d) F G hbd
  refine { toContinuousMap := L, map_zero_left := ?_, map_one_left := ?_ }
  · intro z
    obtain ⟨z, rfl⟩ := quotientMap_surjective _ _ z
    cases z with
    | inl y => rfl
    | inr c =>
        change attachmentHomotopyPasting _ _ F G hbd (0, cell _ _ c) =
          pointOld x d (pointProjection x d (pointCell x d c))
        aesop
  · intro z
    obtain ⟨z, rfl⟩ := quotientMap_surjective _ _ z
    cases z with
    | inl y => rfl
    | inr c =>
        change attachmentHomotopyPasting _ _ F G hbd (1, cell _ _ c) = pointCell x d c
        aesop

def pointAttachmentOldHomotopyEquiv (x : X) (d : D)
    (H : (ContinuousMap.const D d).Homotopy (ContinuousMap.id D))
    (hfix : ∀ t, H (t, d) = d) : ContinuousMap.HomotopyEquiv X (PointAttachment x d) where
  toFun := pointOld x d
  invFun := pointProjection x d
  left_inv := ⟨ContinuousMap.Homotopy.refl (ContinuousMap.id X)⟩
  right_inv := ⟨pointAttachmentContraction x d H hfix⟩

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

def closedBallFromPointHomotopy (d : ClosedUnitBall E) :
    (ContinuousMap.const (ClosedUnitBall E) d).Homotopy (ContinuousMap.id (ClosedUnitBall E)) where
  toFun tx := ⟨(1 - (tx.1 : ℝ)) • d.val + (tx.1 : ℝ) • tx.2.val, by
    calc
      _ ≤
          _ := norm_add_le _ _
      _ = _ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr tx.1.property.2),
          Real.norm_of_nonneg tx.1.property.1]
      _ ≤ _ :=
        add_le_add (mul_le_mul_of_nonneg_left d.property (sub_nonneg.mpr tx.1.property.2))
          (mul_le_mul_of_nonneg_left tx.2.property tx.1.property.1)
      _ = 1 := by ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
  map_zero_left x := Subtype.ext (by simp)
  map_one_left x := Subtype.ext (by simp)

def pointBallAttachmentHomotopyEquiv (x : X) (d : ClosedUnitBall E) :
    ContinuousMap.HomotopyEquiv X (PointAttachment x d) :=
  pointAttachmentOldHomotopyEquiv x d (closedBallFromPointHomotopy d)
    fun t => by
      apply Subtype.ext
      change _ + _ = d.val
      module

end FiniteChains.RelativeAttachment
namespace FiniteChains.RelativeAttachment
open Topology
/-! Identify the explicit attachment with an actual quotient covered by
an old piece and disk pieces. Boundary identifications and separation of
the new interiors are sufficient; closedness of an infinite union is
never assumed. -/

variable {A B D Y : Type u} [TopologicalSpace B] [TopologicalSpace D]
  [TopologicalSpace Y] (r : A → B) (i : A → D)
  (f : C(B, Y)) (g : C(D, Y))
  (hbd : ∀ a, f (r a) = g (i a))
  (hf : Function.Injective f)
  (hsep : ∀ d, g d ∈ Set.range f ↔ d ∈ Set.range i)
  (hnew : ∀ d e, d ∉ Set.range i → e ∉ Set.range i → g d = g e → d = e)
  (hq : IsQuotientMap (Sum.elim f g))

def attachmentQuotientHomeomorph : Space r i ≃ₜ Y := by
  let F := desc r i f g hbd
  have hcomp : F ∘ quotientMap r i = Sum.elim f g := by
    funext z
    rcases z with b | d
    · rfl
    · exact desc_cell r i f g hbd d
  have hFq : IsQuotientMap F := IsQuotientMap.of_comp
    (quotientMap_continuous r i) F.continuous (hcomp.symm ▸ hq)
  have hFi : Function.Injective F := by
    rintro (b | d) (c | e) he
    · exact congrArg Sum.inl (hf he)
    · have hd : g e.val ∈ Set.range f := ⟨b, he⟩
      grind
    · have hd : g d.val ∈ Set.range f := ⟨c, he.symm⟩
      grind
    · exact congrArg Sum.inr (Subtype.ext (hnew d.val e.val d.property e.property he))
  let E := Equiv.ofBijective F ⟨hFi, hFq.surjective⟩
  refine { E with continuous_toFun := F.continuous, continuous_invFun := ?_ }
  apply hFq.continuous_iff.mpr
  change Continuous (E.symm ∘ F)
  have he : E.symm ∘ F = id := funext E.symm_apply_apply
  rw [he]
  exact continuous_id

@[simp] theorem attachmentQuotientHomeomorph_old (b : B) :
    attachmentQuotientHomeomorph r i f g hbd hf hsep hnew hq (old r i b) = f b :=
  rfl

@[simp] theorem attachmentQuotientHomeomorph_cell (d : D) :
    attachmentQuotientHomeomorph r i f g hbd hf hsep hnew hq (cell r i d) = g d :=
  desc_cell r i f g hbd d

end FiniteChains.RelativeAttachment
namespace FiniteChains.RelativeAttachment
open scoped Topology
section
/-! An isomorphism of actual attaching diagrams gives an actual
homeomorphism of their attachment spaces. Both old and cell maps are
specified exactly, which is needed for the later relative construction. -/

variable {A A' P P' D D' : Type u}
  [TopologicalSpace P] [TopologicalSpace P']
  [TopologicalSpace D] [TopologicalSpace D']
  (r : A → P) (i : A → D) (r' : A' → P') (i' : A' → D')
  (eA : A ≃ A') (eP : P ≃ₜ P') (eD : D ≃ₜ D')
  (hr : ∀ a, eP (r a) = r' (eA a))
  (hi : ∀ a, eD (i a) = i' (eA a))
  (hi' : Function.Injective i')

def attachmentDiagramMap : C(Space r i, Space r' i') :=
  desc r i
    ((⟨old r' i', old_continuous r' i'⟩ : C(P', Space r' i')).comp eP.toContinuousMap)
    ((⟨cell r' i', cell_continuous r' i'⟩ : C(D', Space r' i')).comp eD.toContinuousMap)
    (fun a => by
      change old r' i' (eP _) = cell r' i' (eD _)
      rw [hr a, hi a, cell_boundary r' i' hi'])

@[simp] theorem attachmentDiagramMap_old (p : P) :
    attachmentDiagramMap r i r' i' eA eP eD hr hi hi' (old r i p) =
      old r' i' (eP p) := rfl

@[simp] theorem attachmentDiagramMap_cell (d : D) :
    attachmentDiagramMap r i r' i' eA eP eD hr hi hi' (cell r i d) =
      cell r' i' (eD d) := desc_cell ..

include hr in
theorem attachmentDiagram_inverse_old (a' : A') :
    eP.symm (r' a') = r (eA.symm a') := by
  apply eP.injective
  simp_all

include hi in
theorem attachmentDiagram_inverse_boundary (a' : A') :
    eD.symm (i' a') = i (eA.symm a') := by
  apply eD.injective
  simp_all

def attachmentDiagramHomeomorph (hi₀ : Function.Injective i) : Space r i ≃ₜ Space r' i' where
  toFun := attachmentDiagramMap r i r' i' eA eP eD hr hi hi'
  invFun := attachmentDiagramMap r' i' r i eA.symm eP.symm eD.symm
    (attachmentDiagram_inverse_old r r' eA eP hr)
    (attachmentDiagram_inverse_boundary i i' eA eD hi) hi₀
  left_inv z := by
    obtain ⟨z, rfl⟩ := quotientMap_surjective r i z
    cases z with
    | inl p =>
        change attachmentDiagramMap _ _ _ _ _ _ _ _ _ _
          (attachmentDiagramMap _ _ _ _ _ _ _ _ _ _ (old r i p)) = old r i p
        simp
    | inr d =>
        change attachmentDiagramMap _ _ _ _ _ _ _ _ _ _
          (attachmentDiagramMap _ _ _ _ _ _ _ _ _ _ (cell r i d)) = cell r i d
        simp
  right_inv z := by
    obtain ⟨z, rfl⟩ := quotientMap_surjective r' i' z
    cases z with
    | inl p =>
        change attachmentDiagramMap _ _ _ _ _ _ _ _ _ _
          (attachmentDiagramMap _ _ _ _ _ _ _ _ _ _ (old r' i' p)) = old r' i' p
        simp
    | inr d =>
        change attachmentDiagramMap _ _ _ _ _ _ _ _ _ _
          (attachmentDiagramMap _ _ _ _ _ _ _ _ _ _ (cell r' i' d)) = cell r' i' d
        simp
  continuous_toFun := (attachmentDiagramMap r i r' i' eA eP eD hr hi hi').continuous
  continuous_invFun := (attachmentDiagramMap r' i' r i eA.symm eP.symm eD.symm
    (attachmentDiagram_inverse_old r r' eA eP hr)
    (attachmentDiagram_inverse_boundary i i' eA eD hi) hi₀).continuous

@[simp] theorem attachmentDiagramHomeomorph_old (hi₀ : Function.Injective i) (p : P) :
    attachmentDiagramHomeomorph r i r' i' eA eP eD hr hi hi' hi₀ (old r i p) =
      old r' i' (eP p) := rfl

@[simp] theorem attachmentDiagramHomeomorph_cell (hi₀ : Function.Injective i) (d : D) :
    attachmentDiagramHomeomorph r i r' i' eA eP eD hr hi hi' hi₀ (cell r i d) =
      cell r' i' (eD d) := attachmentDiagramMap_cell r i r' i' eA eP eD hr hi hi' d

/-- Change each member of a topological sum by a specified homeomorphism. -/
def sigmaFiberHomeomorph {J : Type u} {X Y : J → Type u}
    [∀ j, TopologicalSpace (X j)] [∀ j, TopologicalSpace (Y j)]
    (e : ∀ j, X j ≃ₜ Y j) : (Σ j, X j) ≃ₜ (Σ j, Y j) where
  toFun z := ⟨z.1, e z.1 z.2⟩
  invFun z := ⟨z.1, (e z.1).symm z.2⟩
  left_inv := by intro hh
                 simp
  right_inv := by intro hh
                  simp
  continuous_toFun := continuous_sigma (fun j => continuous_sigmaMk.comp (e j).continuous)
  continuous_invFun := continuous_sigma (fun j => continuous_sigmaMk.comp (e j).symm.continuous)

end
end FiniteChains.RelativeAttachment
section
/-! Transport an existing classical CW structure onto its actual closed
embedded image. The cell indices and all characteristic maps are retained.
This applies in particular to the literal old-space inclusion in an
attachment. Pending Lean verification.
-/

noncomputable section
open scoped Classical
open Set Topology Metric

namespace FiniteChains.ClosedEmbeddingCW

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X]
  [CWComplex (Set.univ : Set X)] (f : X → Y) (hf : IsClosedEmbedding f)

def basePartial : PartialEquiv X Y :=
  hf.injective.injOn.toPartialEquiv f Set.univ

def imageCharacteristic (n : ℕ) (j : RelCWComplex.cell (Set.univ : Set X) n) :
    PartialEquiv (Fin n → ℝ) Y :=
  (RelCWComplex.map (C := (Set.univ : Set X)) n j).trans (basePartial f hf)

theorem imageCharacteristic_image (n : ℕ)
    (j : RelCWComplex.cell (Set.univ : Set X) n) (S : Set (Fin n → ℝ)) :
    imageCharacteristic f hf n j '' S =
      f '' (RelCWComplex.map (C := (Set.univ : Set X)) n j '' S) := by
  aesop

theorem imageCharacteristic_source (n : ℕ)
    (j : RelCWComplex.cell (Set.univ : Set X) n) :
    (imageCharacteristic f hf n j).source = ball 0 1 := by
  change _ ∩
    _ ⁻¹' Set.univ = _
  simp  [RelCWComplex.source_eq]

theorem imageCharacteristic_continuousOn (n : ℕ)
    (j : RelCWComplex.cell (Set.univ : Set X) n) :
    ContinuousOn (imageCharacteristic f hf n j) (closedBall 0 1) :=
  hf.continuous.comp_continuousOn (RelCWComplex.continuousOn n j)

theorem imageCharacteristic_continuousOn_symm (n : ℕ)
    (j : RelCWComplex.cell (Set.univ : Set X) n) :
    ContinuousOn (imageCharacteristic f hf n j).symm
      (imageCharacteristic f hf n j).target := by
  rw [imageCharacteristic, PartialEquiv.trans_target'']
  change ContinuousOn
    ((RelCWComplex.map  n j).symm ∘ (basePartial f hf).symm)
    (f '' (Set.univ ∩ _))
  rw [Set.univ_inter]
  apply hf.isEmbedding.isInducing.continuousOn_image_iff.mpr
  have he : ((RelCWComplex.map  n j).symm ∘
      (basePartial f hf).symm) ∘ f =
      (RelCWComplex.map  n j).symm := by
    funext x
    exact congrArg _
      ((basePartial f hf).left_inv (trivial))
  rw [he]
  exact RelCWComplex.continuousOn_symm n j

variable [T2Space X]

end FiniteChains.ClosedEmbeddingCW

namespace FiniteChains.RelativeAttachment

variable {A X D : Type u} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace D]
  [T2Space X] [Nonempty X] [CWComplex (Set.univ : Set X)]

end FiniteChains.RelativeAttachment

end
end
namespace FiniteChains.RelativeAttachment
open Set Topology
open scoped Classical
/-! Characteristic maps for an arbitrary family of genuine disks attached
to a literal old space. The norm may be the sup norm used by classical CW
structures. No finiteness of the family is assumed. Pending Lean verification.
-/

variable (J E : Type u) [NormedAddCommGroup E]

abbrev DiskFamily := Σ _ : J, ClosedUnitBall E
abbrev BoundaryFamily := Σ _ : J, UnitBoundary E

def boundaryFamilyInclusion : BoundaryFamily J E → DiskFamily J E :=
  fun a => ⟨a.1, unitBoundaryInclusion E a.2⟩

theorem boundaryFamilyInclusion_range (d : DiskFamily J E) :
    d ∈ Set.range (boundaryFamilyInclusion J E) ↔ ‖d.2.val‖ = 1 := by
  constructor
  · rintro ⟨⟨j, a⟩, rfl⟩
    exact a.property
  aesop

theorem boundaryFamilyInclusion_isClosedEmbedding :
    IsClosedEmbedding (boundaryFamilyInclusion J E) := by
  constructor
  · change IsEmbedding (Sigma.map
       (β₂ := fun _  => ClosedUnitBall E) id
      (fun _  => unitBoundaryInclusion E))
    apply (isEmbedding_sigmaMap Function.injective_id).mpr
    intro j
    exact IsEmbedding.inclusion (fun _ h => h.le)
  · apply isClosed_sigma_iff.mpr
    intro j
    rw [(by
      grind [boundaryFamilyInclusion_range] : _ ⁻¹' _ =
        {x : ClosedUnitBall E | ‖x.val‖ = 1})]
    exact isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const

variable {J E}
variable {X : Type u} [TopologicalSpace X]
  (r : BoundaryFamily J E → X) (x₀ : X)

abbrev DiskAttachment := Space r (boundaryFamilyInclusion J E)

/-- A total characteristic function; only its values on the closed ball
are used. Outside the disk it takes the chosen old value. -/
def diskCharacteristicFun (j : J) (x : E) : DiskAttachment r :=
  if hx : ‖x‖ ≤ 1 then cell r (boundaryFamilyInclusion J E) ⟨j, ⟨x, hx⟩⟩
  else old r (boundaryFamilyInclusion J E) x₀

omit [TopologicalSpace X] in
theorem diskCharacteristicFun_closed (j : J) (x : E) (hx : ‖x‖ ≤ 1) :
    diskCharacteristicFun r x₀ j x =
      cell r (boundaryFamilyInclusion J E) ⟨j, ⟨x, hx⟩⟩ := by
  simp_all [diskCharacteristicFun]

def interiorDiskPoint (j : J) (x : {x : E // ‖x‖ < 1}) :
    {d : DiskFamily J E // d ∉ Set.range (boundaryFamilyInclusion J E)} :=
  ⟨⟨j, ⟨x.val, x.property.le⟩⟩, fun h =>
    (ne_of_lt x.property) ((boundaryFamilyInclusion_range J E _).mp h)⟩

theorem interiorDiskPoint_isOpenEmbedding (j : J) :
    IsOpenEmbedding (interiorDiskPoint (E := E) j) := by
  apply IsOpenEmbedding.of_comp _
    (boundaryFamilyInclusion_isClosedEmbedding J E).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
  exact IsOpenEmbedding.sigmaMk.comp (IsOpenEmbedding.inclusion
    (fun x (h : ‖x‖ < 1) => le_of_lt h)
    (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const))

omit [TopologicalSpace X] in
theorem diskCharacteristicFun_interior (j : J) (x : {x : E // ‖x‖ < 1}) :
    diskCharacteristicFun r x₀ j x.val =
      fresh r (boundaryFamilyInclusion J E) (interiorDiskPoint j x) := by
  rw [diskCharacteristicFun_closed r x₀ j x.val x.property.le]
  exact cell_of_not_mem r _ _ _

theorem diskCharacteristicFun_restrict_isEmbedding (j : J) :
    IsEmbedding (fun x : {x : E // ‖x‖ < 1} => diskCharacteristicFun r x₀ j x.val) := by
  rw [(by
    funext x
    grind [diskCharacteristicFun_interior] : (fun x  => _) =
      fresh r _ ∘ interiorDiskPoint j)]
  exact (fresh_isOpenEmbedding r _
    (boundaryFamilyInclusion_isClosedEmbedding J E).isClosed_range).isEmbedding.comp
      (by
        apply IsEmbedding.subtypeVal.of_comp_iff.mp
        exact IsEmbedding.sigmaMk.comp (IsEmbedding.inclusion
          (fun x (h : ‖x‖ < 1) => le_of_lt h)))

/-- The partial equivalence required by the classical CW definition. -/
def diskCharacteristic (j : J) : PartialEquiv E (DiskAttachment r) :=
  (show Set.InjOn (diskCharacteristicFun r x₀ j) {x : E | ‖x‖ < 1} from fun x hx y hy hxy => congrArg Subtype.val
      ((diskCharacteristicFun_restrict_isEmbedding r x₀ j).injective
        (show diskCharacteristicFun r x₀ j (⟨x, hx⟩ : {x : E // _}).val =
          diskCharacteristicFun r x₀ j (⟨y, hy⟩ : {x : E // _}).val from hxy))).toPartialEquiv
    (diskCharacteristicFun r x₀ j) {x : E | ‖x‖ < 1}

theorem diskCharacteristic_continuousOn_symm (j : J) :
    ContinuousOn (diskCharacteristic r x₀ j).symm (diskCharacteristic r x₀ j).target := by
  rw [(by
    ext y
    constructor
    · aesop
    · rintro ⟨x, _, hxy⟩
      exact ⟨x.val, x.property, hxy⟩ : (diskCharacteristic r x₀ j).target =
      (fun x : {x : E // ‖x‖ < 1} => diskCharacteristicFun r x₀ j x.val) '' Set.univ)]
  apply (diskCharacteristicFun_restrict_isEmbedding r x₀ j).isInducing.continuousOn_image_iff.mpr
  rw [(by
    funext x
    exact (diskCharacteristic r x₀ j).left_inv x.property : (diskCharacteristic r x₀ j).symm ∘
      (fun x  => diskCharacteristicFun r x₀ j x.val) =
      (Subtype.val : {x : E // ‖x‖ < 1} → E))]
  exact continuous_subtype_val.continuousOn

theorem diskCharacteristic_openCell (j : J) :
    diskCharacteristic r x₀ j '' Metric.ball 0 1 =
      Set.range (fresh r (boundaryFamilyInclusion J E) ∘ interiorDiskPoint j) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : ‖x‖ < 1 := by
      simp_all
    exact ⟨⟨x, hx'⟩, (diskCharacteristicFun_interior r x₀ j ⟨x, hx'⟩).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨x.val, ?_, diskCharacteristicFun_interior r x₀ j x⟩
    aesop

theorem diskCharacteristic_closedCell (j : J) :
    diskCharacteristic r x₀ j '' Metric.closedBall 0 1 =
      Set.range (fun x : ClosedUnitBall E => cell r (boundaryFamilyInclusion J E) ⟨j, x⟩) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : ‖x‖ ≤ 1 := by
      simp_all
    exact ⟨⟨x, hx'⟩, (diskCharacteristicFun_closed r x₀ j x hx').symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨x.val, ?_, diskCharacteristicFun_closed r x₀ j x.val x.property⟩
    aesop

theorem diskCharacteristic_disjoint_old (j : J) :
    Disjoint (diskCharacteristic r x₀ j '' Metric.ball 0 1)
      (Set.range (old r (boundaryFamilyInclusion J E))) := by
  rw [diskCharacteristic_openCell]
  apply (by
    apply Set.disjoint_left.mpr
    simp [old, fresh] : Disjoint (Set.range (old r (boundaryFamilyInclusion J E))) (Set.range (fresh r (boundaryFamilyInclusion J E)))).symm.mono_left
  grind

theorem diskCharacteristic_disjoint {j k : J} (hjk : j ≠ k) :
    Disjoint (diskCharacteristic r x₀ j '' Metric.ball 0 1)
      (diskCharacteristic r x₀ k '' Metric.ball 0 1) := by
  rw [diskCharacteristic_openCell, diskCharacteristic_openCell]
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact hjk (congrArg (fun d => d.val.1) (Sum.inr_injective hy)).symm

/-- The weak topology is exactly the topology of the old part and the
individual attached closed disks, including infinitely many disks. -/
theorem diskAttachment_isClosed (S : Set (DiskAttachment r))
    (hOld : IsClosed ((old r (boundaryFamilyInclusion J E)) ⁻¹' S))
    (hDisk : ∀ j, IsClosed ((fun x : ClosedUnitBall E =>
      cell r (boundaryFamilyInclusion J E) ⟨j, x⟩) ⁻¹' S)) : IsClosed S := by
  apply isClosed_coinduced.mpr
  apply isClosed_sum_iff.mpr
  exact ⟨hOld, isClosed_sigma_iff.mpr hDisk⟩

end FiniteChains.RelativeAttachment
namespace FiniteChains.RelativeAttachment
open Set Topology
open scoped Classical
/-! Explicit Hausdorff separation for arbitrary families of attached normed
disks. Old open sets extend through radial annuli; there is no local finiteness
assumption on the cell family. Pending Lean verification. -/

variable {J E X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X]

def annulusBoundary (c : ℝ) (hc : 0 ≤ c)
    (x : {x : ClosedUnitBall E // c < ‖x.val‖}) : UnitBoundary E :=
  ⟨‖x.val.val‖⁻¹ • x.val.val, by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt (lt_of_le_of_lt hc x.property))]⟩

/-- An open set of the old space together with its radial collar of width
`1-c` in every attached disk. -/
def oldCollar (r : BoundaryFamily J E → X) (c : ℝ) (hc : 0 ≤ c) (U : Set X) :
    Set (DiskAttachment r) :=
  fun z => match z with
    | Sum.inl x => x ∈ U
    | Sum.inr d => ∃ h : c < ‖d.val.2.val‖,
        r ⟨d.val.1, annulusBoundary c hc ⟨d.val.2, h⟩⟩ ∈ U

omit [TopologicalSpace X] in
@[simp] theorem old_mem_oldCollar (r : BoundaryFamily J E → X)
    (c : ℝ) (hc : 0 ≤ c) (U : Set X) (x : X) :
    old r (boundaryFamilyInclusion J E) x ∈ oldCollar r c hc U ↔ x ∈ U := Iff.rfl

omit [TopologicalSpace X] in
theorem cell_mem_oldCollar (r : BoundaryFamily J E → X)
    (c : ℝ) (hc : 0 ≤ c) (hcone : c < 1) (U : Set X)
    (j : J) (x : ClosedUnitBall E) :
    cell r (boundaryFamilyInclusion J E) ⟨j, x⟩ ∈ oldCollar r c hc U ↔
      ∃ h : c < ‖x.val‖, r ⟨j, annulusBoundary c hc ⟨x, h⟩⟩ ∈ U := by
  by_cases hx : ‖x.val‖ = 1
  · let a : UnitBoundary E := ⟨x.val, hx⟩
    have hb : cell r _ ⟨j, x⟩ =
        old r (boundaryFamilyInclusion J E) _ :=
      cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J E).injective ⟨j, a⟩
    rw [hb, old_mem_oldCollar]
    have he h : annulusBoundary c hc ⟨x, h⟩ = a := by
      apply Subtype.ext
      simp  [annulusBoundary, hx, a]
    all_goals grind
  · rw [cell_of_not_mem r _ _ (fun h => hx ((boundaryFamilyInclusion_range J E _).mp h))]
    rfl

theorem oldCollar_isOpen (r : BoundaryFamily J E → X) (hr : Continuous r)
    (c : ℝ) (hc : 0 ≤ c) (hcone : c < 1) (U : Set X) (hU : IsOpen U) :
    IsOpen (oldCollar r c hc U) := by
  apply isOpen_coinduced.mpr
  apply isOpen_sum_iff.mpr
  refine ⟨hU, ?_⟩
  apply isOpen_sigma_iff.mpr
  intro j
  change IsOpen ((fun x  => cell r _ ⟨j, x⟩) ⁻¹'
    oldCollar r c hc U)
  rw [(by
    ext x
    rw [Set.mem_preimage, cell_mem_oldCollar r c hc hcone U j x]
    aesop : _ ⁻¹'
      _ =
      Subtype.val '' ((fun x  => r ⟨j, annulusBoundary c hc x⟩) ⁻¹' U))]
  apply (isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)).isOpenEmbedding_subtypeVal.isOpenMap
  exact hU.preimage (hr.comp (continuous_sigmaMk.comp (by
    apply Continuous.subtype_mk
    apply Continuous.smul
    · exact (continuous_norm.comp
        (continuous_subtype_val.comp continuous_subtype_val)).inv₀
          (fun x => ne_of_gt (lt_of_le_of_lt hc x.property))
    fun_prop)))

theorem separate_old_fresh (r : BoundaryFamily J E → X) (hr : Continuous r)
    (x : X) (d : {d : DiskFamily J E // d ∉ Set.range (boundaryFamilyInclusion J E)}) :
    ∃ U V : Set (DiskAttachment r), IsOpen U ∧ IsOpen V ∧
      old r (boundaryFamilyInclusion J E) x ∈ U ∧
      fresh r (boundaryFamilyInclusion J E) d ∈ V ∧ Disjoint U V := by
  have hdlt : ‖d.val.2.val‖ < 1 :=
    lt_of_le_of_ne d.val.2.property
      (fun h => d.property ((boundaryFamilyInclusion_range J E _).mpr h))
  let c  := (‖d.val.2.val‖ + 1) / 2
  let V : Set {d : DiskFamily J E // d ∉ Set.range (boundaryFamilyInclusion J E)} :=
    {d | ‖d.val.2.val‖ < c}
  refine ⟨_,
    _ '' V,
    oldCollar_isOpen r hr c (by positivity) (by grind) Set.univ isOpen_univ,
    (fresh_isOpenEmbedding r _
      (boundaryFamilyInclusion_isClosedEmbedding J E).isClosed_range).isOpenMap _ (isOpen_lt ((by
      apply continuous_sigma
      fun_prop : Continuous (fun d : DiskFamily J E => ‖d.2.val‖)).comp continuous_subtype_val) continuous_const),
    trivial, ⟨d, (by grind), rfl⟩, ?_⟩
  apply Set.disjoint_left.mpr
  rintro _ hU ⟨d', hd', rfl⟩
  obtain ⟨h, _⟩ := hU <;> grind

/-- Adjoining any family of genuine normed disks to a Hausdorff space along
continuous boundary maps preserves Hausdorffness. -/
theorem diskAttachment_t2Space [T2Space X]
    (r : BoundaryFamily J E → X) (hr : Continuous r) : T2Space (DiskAttachment r) where
  t2 := by
    rintro (x | d) (y | e) hne
    · obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := t2_separation (fun h => hne (congrArg Sum.inl h))
      exact ⟨_, _,
        oldCollar_isOpen r hr 0 le_rfl zero_lt_one U hU,
        oldCollar_isOpen r hr 0 le_rfl zero_lt_one V hV,
        hx, hy, by
          apply Set.disjoint_left.mpr
          rintro (x | d) hx hy
          · exact Set.disjoint_left.mp hUV hx hy
          · obtain ⟨h, hh⟩ := hx
            obtain ⟨h', hh'⟩ := hy <;> grind⟩
    · exact separate_old_fresh r hr x e
    · obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := separate_old_fresh r hr y d
      exact ⟨V, U, hV, hU, hy, hx, hUV.symm⟩
    · obtain ⟨U, V, hU, hV, hd, he, hUV⟩ := t2_separation (fun h => hne (congrArg Sum.inr h))
      have hf := fresh_isOpenEmbedding r _
        (boundaryFamilyInclusion_isClosedEmbedding J E).isClosed_range
      refine ⟨fresh r _ '' U, fresh r _ '' V, hf.isOpenMap _ hU, hf.isOpenMap _ hV,
        ⟨d, hd, rfl⟩, ⟨e, he, rfl⟩, ?_⟩
      apply Set.disjoint_left.mpr
      rintro _ ⟨d', hd', rfl⟩ ⟨e', he', heq⟩
      have heq' := hf.injective heq
      grind

end FiniteChains.RelativeAttachment
namespace FiniteChains.RelativeAttachment
open Set Topology Metric
open scoped Classical
/-! The classical CW structure on an actual disk attachment. The original
cells are retained with their original dimensions and images; all added cells
have the specified dimension. Boundary support is the usual finite lower-cell
condition on the attaching maps, rather than a pre-existing CW structure on the
result. Pending Lean verification. -/

variable {X J : Type} [TopologicalSpace X] [Nonempty X]
  [CWComplex (Set.univ : Set X)]
variable (n : ℕ) (r : BoundaryFamily J (Fin n → ℝ) → X) (hr : Continuous r) (x₀ : X)

/-- The precise cellular condition on the attaching maps. -/
def FiniteLowerBoundary : Prop := ∀ j : J,
  ∃ I : ∀ m, Finset (RelCWComplex.cell (Set.univ : Set X) m),
    ∀ a : UnitBoundary (Fin n → ℝ),
      r ⟨j, a⟩ ∈ ⋃ (m < n) (k ∈ I m), RelCWComplex.closedCell m k

abbrev AttachmentCell (m : ℕ) :=
  RelCWComplex.cell (Set.univ : Set X) m ⊕ {_j : J // m = n}

def attachmentCharacteristic (m : ℕ) : AttachmentCell (X := X) (J := J) n m →
    PartialEquiv (Fin m → ℝ) (DiskAttachment r)
  | Sum.inl j => ClosedEmbeddingCW.imageCharacteristic
      (old r (boundaryFamilyInclusion J (Fin n → ℝ)))
      (old_isClosedEmbedding r _ hr (boundaryFamilyInclusion_isClosedEmbedding J (Fin n → ℝ))) m j
  | Sum.inr ⟨j, h⟩ => by
      subst m
      exact diskCharacteristic r x₀ j

@[simp] theorem attachmentCharacteristic_old (m : ℕ)
    (j : RelCWComplex.cell (Set.univ : Set X) m) :
    attachmentCharacteristic n r hr x₀ m (Sum.inl j) =
      ClosedEmbeddingCW.imageCharacteristic
        (old r (boundaryFamilyInclusion J (Fin n → ℝ)))
        (old_isClosedEmbedding r _ hr (boundaryFamilyInclusion_isClosedEmbedding J (Fin n → ℝ)))
        m j := rfl

@[simp] theorem attachmentCharacteristic_new (j : J) :
    attachmentCharacteristic n r hr x₀ n (Sum.inr ⟨j, rfl⟩) =
      diskCharacteristic r x₀ j := rfl

theorem attachmentCharacteristic_old_image (m : ℕ)
    (j : RelCWComplex.cell (Set.univ : Set X) m) (S : Set (Fin m → ℝ)) :
    attachmentCharacteristic n r hr x₀ m (Sum.inl j) '' S =
      old r (boundaryFamilyInclusion J (Fin n → ℝ)) '' (RelCWComplex.map m j '' S) :=
  by aesop

variable [T2Space X]

/-- The inherited old cells and the genuinely attached disks form a
classical CW complex on the entire attachment space. -/
def attachmentCW (hb : FiniteLowerBoundary n r) : CWComplex (Set.univ : Set (DiskAttachment r)) where
  cell := AttachmentCell (X := X) (J := J) n
  map := attachmentCharacteristic n r hr x₀
  source_eq := fun m j => by
    rcases j with j | ⟨j, h⟩
    · exact ClosedEmbeddingCW.imageCharacteristic_source _ _ m j
    aesop
  continuousOn := fun m j => by
    rcases j with j | ⟨j, h⟩
    · exact ClosedEmbeddingCW.imageCharacteristic_continuousOn _ _ m j
    · subst m
      apply continuousOn_iff_continuous_restrict.mpr
      change Continuous (fun x : Metric.closedBall 0 1 => diskCharacteristic r x₀ j x.val)
      rw [(by
        funext x
        exact diskCharacteristicFun_closed r x₀ j x.val
          _ : (fun x : Metric.closedBall (0 : (Fin n → ℝ)) 1 => diskCharacteristic r x₀ j x.val) =
          fun x : Metric.closedBall (0 : (Fin n → ℝ)) 1 =>
            cell r (boundaryFamilyInclusion J (Fin n → ℝ))
              ⟨j, ⟨x.val, by aesop⟩⟩)]
      exact (cell_continuous r _).comp
        (continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _))
  continuousOn_symm := fun m j => by
    rcases j with j | ⟨j, h⟩
    · exact ClosedEmbeddingCW.imageCharacteristic_continuousOn_symm _ _ m j
    · subst m
      exact diskCharacteristic_continuousOn_symm r x₀ j
  pairwiseDisjoint' := by
    rintro ⟨m, i⟩ _ ⟨k, j⟩ _ hne
    change Disjoint (attachmentCharacteristic n r hr x₀ m i '' ball 0 1)
      (attachmentCharacteristic n r hr x₀ k j '' ball 0 1)
    rcases i with i | ⟨i, hi⟩ <;> rcases j with j | ⟨j, hj⟩
    · rw [attachmentCharacteristic_old_image, attachmentCharacteristic_old_image]
      apply Set.disjoint_left.mpr
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
      have he' := old_injective r _ he
      subst b
      apply Set.disjoint_left.mp (RelCWComplex.disjoint_openCell_of_ne  ?_) ha hb
      intro h
      apply hne
      exact congrArg (fun z  =>
        (⟨z.1, Sum.inl z.2⟩ : Σ m, AttachmentCell   n m)) h
    · subst k
      rw [attachmentCharacteristic_old_image]
      apply (diskCharacteristic_disjoint_old r x₀ j).symm.mono_left
      simp
    · subst m
      rw [attachmentCharacteristic_old_image]
      apply (diskCharacteristic_disjoint_old r x₀ i).mono_right
      simp
    · subst m
      subst k
      apply diskCharacteristic_disjoint r x₀
      grind
  mapsTo' := fun m j => by
    rcases j with j | ⟨j, hm⟩
    · obtain ⟨I, hI⟩ := Topology.CWComplex.mapsTo'  m j
      refine ⟨fun k => (I k).image Sum.inl, ?_⟩
      intro x hx
      obtain ⟨k, hk, i, hi, hx'⟩ := by
        simpa only [Set.mem_iUnion] using hI hx
      simp only [Set.mem_iUnion]
      refine ⟨k, hk, Sum.inl i, Finset.mem_image.mpr ⟨i, hi, rfl⟩, ?_⟩
      rw [attachmentCharacteristic_old_image]
      exact ⟨RelCWComplex.map m j x, hx', rfl⟩
    · subst m
      obtain ⟨I, hI⟩ := hb j
      refine ⟨fun k => (I k).image Sum.inl, ?_⟩
      intro x hx
      have hx' : ‖x‖ = 1 := by simp_all
      rw [attachmentCharacteristic_new, (by
        rw [show diskCharacteristic r x₀ j x =
            _ from
              diskCharacteristicFun_closed r x₀ j x hx'.le]
        exact cell_boundary r _
          (boundaryFamilyInclusion_isClosedEmbedding J (Fin n → ℝ)).injective ⟨j, ⟨x, hx'⟩⟩ : diskCharacteristic r x₀ j x =
        old r (boundaryFamilyInclusion J (Fin n → ℝ)) (r ⟨j, ⟨x, hx'⟩⟩))]
      obtain ⟨k, hk, i, hi, ha⟩ := by
        simpa only [Set.mem_iUnion] using hI ⟨x, hx'⟩
      simp only [Set.mem_iUnion]
      refine ⟨k, hk, Sum.inl i, Finset.mem_image.mpr ⟨i, hi, rfl⟩, ?_⟩
      rw [attachmentCharacteristic_old_image]
      exact ⟨_, ha, rfl⟩
  closed' := by
    intro S _ hS
    apply diskAttachment_isClosed r S
    · apply (CWComplex.closed Set.univ _ (Set.subset_univ _)).mpr
      intro m j
      have hs := (hS m (Sum.inl j)).preimage (old_continuous r _)
      rw [attachmentCharacteristic_old_image] at hs
      simpa  [Set.preimage_image_eq _ (old_injective r _), RelCWComplex.closedCell] using hs
    · intro j
      have hs := (hS n (Sum.inr ⟨j, rfl⟩)).preimage
        (f := fun x  =>
          cell r (boundaryFamilyInclusion J _) ⟨j, x⟩)
        ((cell_continuous r _).comp continuous_sigmaMk)
      rw [attachmentCharacteristic_new, diskCharacteristic_closedCell] at hs
      have he : (fun x  =>
          cell r _ ⟨j, x⟩) ⁻¹'
          (S ∩ Set.range (fun x  =>
            cell r _ ⟨j, x⟩)) =
          (fun x  =>
            cell r _ ⟨j, x⟩) ⁻¹' S := by
        simp
      grind
  union' := by
    apply Set.eq_univ_of_forall
    rintro (x | d)
    · have hx : x ∈ ⋃ m, ⋃ j : RelCWComplex.cell Set.univ m,
          RelCWComplex.closedCell m j := by rw [CWComplex.union]; trivial
      obtain ⟨m, j, hx⟩ := by simpa only [Set.mem_iUnion] using hx
      apply Set.mem_iUnion.mpr
      refine ⟨m, Set.mem_iUnion.mpr ⟨Sum.inl j, ?_⟩⟩
      rw [attachmentCharacteristic_old_image]
      exact ⟨x, hx, rfl⟩
    · apply Set.mem_iUnion.mpr
      refine ⟨n, Set.mem_iUnion.mpr ⟨Sum.inr ⟨d.val.1, rfl⟩, ?_⟩⟩
      rw [attachmentCharacteristic_new, diskCharacteristic_closedCell]
      exact ⟨d.val.2, cell_of_not_mem r _ d.val d.property⟩

variable (hb : FiniteLowerBoundary n r)

/-- The original space is a literal closed subcomplex, with precisely the
original cell summand in every dimension. -/
def attachmentOldSubcomplex :
    letI := attachmentCW n r hr x₀ hb
    CWComplex.Subcomplex (Set.univ : Set (DiskAttachment r)) := by
  letI := attachmentCW n r hr x₀ hb
  refine {
    carrier := Set.range (old r (boundaryFamilyInclusion J (Fin n → ℝ)))
    I := fun m => Set.range Sum.inl
    closed' := (old_isClosedEmbedding r _ hr
      (boundaryFamilyInclusion_isClosedEmbedding J (Fin n → ℝ))).isClosed_range
    union' := ?_ }
  rw [Set.empty_union]
  ext z
  constructor
  · intro hz
    obtain ⟨m, hz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨j', hz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨j, hj⟩ := j'.property
    change z ∈ attachmentCharacteristic n r hr x₀ m _ '' ball 0 1 at hz
    grind [attachmentCharacteristic_old_image]
  · rintro ⟨x, rfl⟩
    have hx : x ∈ ⋃ m, ⋃ j : RelCWComplex.cell Set.univ m,
        RelCWComplex.openCell m j := by rw [CWComplex.iUnion_openCell_eq_complex]; trivial
    obtain ⟨m, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, hx⟩ := Set.mem_iUnion.mp hx
    apply Set.mem_iUnion.mpr
    refine ⟨m, Set.mem_iUnion.mpr ⟨⟨Sum.inl j, ⟨j, rfl⟩⟩, ?_⟩⟩
    change old r _ x ∈ attachmentCharacteristic n r hr x₀ m _ '' ball 0 1
    rw [attachmentCharacteristic_old_image]
    exact ⟨x, hx, rfl⟩

def attachmentOldCellEquiv (m : ℕ) :
    RelCWComplex.cell (Set.univ : Set X) m ≃
      {j : AttachmentCell (X := X) (J := J) n m // j ∈ Set.range Sum.inl} where
  toFun j := ⟨Sum.inl j, ⟨j, rfl⟩⟩
  invFun := by
    rintro ⟨j, hj⟩
    rcases j with j | j
    · exact j
    · exfalso
      obtain ⟨k, hk⟩ := hj
      cases hk
  left_inv _ := rfl
  right_inv j := by
    aesop

theorem attachment_old_openCell (m : ℕ) (j : RelCWComplex.cell (Set.univ : Set X) m) :
    letI := attachmentCW n r hr x₀ hb
    old r (boundaryFamilyInclusion J (Fin n → ℝ)) '' CWComplex.openCell m j =
      CWComplex.openCell (C := (Set.univ : Set (DiskAttachment r))) m
        (attachmentOldCellEquiv (X := X) (J := J) n m j).val :=
  (attachmentCharacteristic_old_image n r hr x₀ m j _).symm

end FiniteChains.RelativeAttachment
namespace FiniteChains.RelativeAttachment
open Set Topology
open scoped Classical unitInterval
/-! Cellularization of the endpoints of any family of new one-cells in the
literal original CW complex. Each endpoint is moved along an actual path to
an original vertex, with an explicit simultaneous attaching homotopy and finite
zero-cell support. Pending Lean verification. -/

theorem oneBoundary_finiteSet :
    ({x : Fin 1 → ℝ | ‖x‖ = 1} : Set (Fin 1 → ℝ)).Finite := by
  apply ((Set.finite_singleton (fun _  => -1)).insert
    (fun _  => 1)).subset
  intro x hx
  have he  := by
    funext i
    exact congrArg x (Subsingleton.elim i 0)
  have hx' : |x 0| = 1 := by
    calc
      |x 0| = _ := by simp
      _ = ‖x‖ := congrArg norm he.symm
      _ = 1 := hx
  all_goals grind

instance oneBoundary_finite : Finite (UnitBoundary (Fin 1 → ℝ)) :=
  oneBoundary_finiteSet.to_subtype

instance oneBoundary_discrete : DiscreteTopology (UnitBoundary (Fin 1 → ℝ)) := inferInstance

variable {X J : Type} [TopologicalSpace X] [CWComplex (Set.univ : Set X)]

/-- The new one-cell endpoints are chosen among original zero-cells. -/
def vertexBoundaryMap (r : BoundaryFamily J (Fin 1 → ℝ) → X) :
    C(BoundaryFamily J (Fin 1 → ℝ), X) :=
  ⟨fun a => ClassicalCW.vertexPoint (ClassicalCW.pointVertex (r a)), continuous_of_discreteTopology⟩

/-- Arbitrarily many endpoints move simultaneously. Their disjoint domain
is discrete, so the chosen vertex paths give a continuous homotopy. -/
def vertexBoundaryHomotopy (r : C(BoundaryFamily J (Fin 1 → ℝ), X)) :
    ContinuousMap.Homotopy r (vertexBoundaryMap r) := by
  let F : C(BoundaryFamily J (Fin 1 → ℝ), C(I, X)) :=
    ⟨fun a => (ClassicalCW.pointVertexPath (r a)).toContinuousMap,
      continuous_of_discreteTopology⟩
  exact {
    toContinuousMap := F.uncurry.comp ⟨Prod.swap, continuous_swap⟩
    map_zero_left := fun a => (ClassicalCW.pointVertexPath (r a)).source
    map_one_left := fun a => (ClassicalCW.pointVertexPath (r a)).target }

theorem vertexBoundaryMap_finiteLowerBoundary
    (r : BoundaryFamily J (Fin 1 → ℝ) → X) :
    FiniteLowerBoundary 1 (vertexBoundaryMap r) := by
  classical
  letI := Fintype.ofFinite (UnitBoundary (Fin 1 → ℝ))
  intro j
  let V  :=
    Finset.univ.image (fun a  => ClassicalCW.pointVertex (r ⟨j, a⟩))
  let cells : ∀ m, Finset (RelCWComplex.cell (Set.univ : Set X) m)
    | 0 => V
    | _ + 1 => ∅
  refine ⟨cells, ?_⟩
  intro a
  simp only [Set.mem_iUnion]
  refine ⟨0, Nat.zero_lt_one, ClassicalCW.pointVertex (r ⟨j, a⟩), ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
  · rw [RelCWComplex.closedCell_zero_eq_singleton]
    rfl

end FiniteChains.RelativeAttachment
namespace FiniteChains.RelativeAttachment
open scoped Classical
/-! Actual maps of disk attachments induced by a base map and a map of
disk labels. These maps retain the complete characteristic disks. Unverified. -/

variable {J K E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [TopologicalSpace Y]
  (r : C(BoundaryFamily J E, X)) (s : C(BoundaryFamily K E, Y))
  (f : C(X, Y)) (i : J → K)
  (h : ∀ j a, f (r ⟨j, a⟩) = s ⟨i j, a⟩)

def diskFamilyMap : C(DiskAttachment r, DiskAttachment s) :=
  desc r (boundaryFamilyInclusion J E)
    ((⟨old s (boundaryFamilyInclusion K E), old_continuous _ _⟩ : C(Y, DiskAttachment s)).comp f)
    ⟨fun d => cell s (boundaryFamilyInclusion K E) ⟨i d.1, d.2⟩,
      (cell_continuous _ _).comp (continuous_sigma (fun j =>
        continuous_sigmaMk (σ := fun _ : K => ClosedUnitBall E) (i := i j)))⟩
    (fun a => by
      change old s _ _ =
        _
      rw [h]
      exact (cell_boundary s _ (boundaryFamilyInclusion_isClosedEmbedding K E).injective
        ⟨i a.1, a.2⟩).symm)

omit [NormedSpace ℝ E] in
@[simp] theorem diskFamilyMap_old (x : X) :
    diskFamilyMap r s f i h (old r (boundaryFamilyInclusion J E) x) =
      old s (boundaryFamilyInclusion K E) (f x) := rfl

omit [NormedSpace ℝ E] in
@[simp] theorem diskFamilyMap_cell (j : J) (x : ClosedUnitBall E) :
    diskFamilyMap r s f i h (cell r (boundaryFamilyInclusion J E) ⟨j, x⟩) =
      cell s (boundaryFamilyInclusion K E) ⟨i j, x⟩ := by
  unfold diskFamilyMap
  simp

end FiniteChains.RelativeAttachment
namespace FiniteChains.RelativeAttachment
open scoped Topology Classical
/-! Partition an arbitrary disk family and attach its two parts successively.
The homeomorphism is constructed directly from both quotient universal maps. -/

variable {X J E : Type} [TopologicalSpace X]
  [NormedAddCommGroup E]
  (r : BoundaryFamily J E → X) (p : J → Prop)

def partitionFirstAttaching : BoundaryFamily {j : J // p j} E → X :=
  fun a => r ⟨a.1.val, a.2⟩

def partitionRestAttaching : BoundaryFamily {j : J // ¬p j} E →
    DiskAttachment (partitionFirstAttaching r p) :=
  fun a => old (partitionFirstAttaching r p) (boundaryFamilyInclusion {j // p j} E)
    (r ⟨a.1.val, a.2⟩)

abbrev PartitionAttachment := DiskAttachment (partitionRestAttaching r p)

def partitionDiskForget (s : J → Prop) :
    C(DiskFamily {j : J // s j} E, DiskFamily J E) where
  toFun d := ⟨d.1.val, d.2⟩
  continuous_toFun := continuous_sigma (fun j =>
    continuous_sigmaMk (σ := fun _ : J => ClosedUnitBall E) (i := j.val))

def partitionFirstInto :
    C(DiskAttachment (partitionFirstAttaching r p), DiskAttachment r) :=
  desc (partitionFirstAttaching r p) (boundaryFamilyInclusion {j // p j} E)
    ⟨old r (boundaryFamilyInclusion J E), old_continuous _ _⟩
    ((⟨cell r (boundaryFamilyInclusion J E), cell_continuous _ _⟩ : C(DiskFamily J E, _)).comp
      (partitionDiskForget p))
    (fun a => (cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J E).injective
      ⟨a.1.val, a.2⟩).symm)

def partitionFlatten : C(PartitionAttachment r p, DiskAttachment r) :=
  desc (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E)
    (partitionFirstInto r p)
    ((⟨cell r (boundaryFamilyInclusion J E), cell_continuous _ _⟩ : C(DiskFamily J E, _)).comp
      (partitionDiskForget (fun j => ¬p j)))
    (fun a => (cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J E).injective
      ⟨a.1.val, a.2⟩).symm)

@[simp] theorem partitionFlatten_old (x : X) :
    partitionFlatten r p
      (old (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E)
        (old (partitionFirstAttaching r p) (boundaryFamilyInclusion {j // p j} E) x)) =
      old r (boundaryFamilyInclusion J E) x := rfl

@[simp] theorem partitionFlatten_firstCell (d : DiskFamily {j // p j} E) :
    partitionFlatten r p
      (old (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E)
        (cell (partitionFirstAttaching r p) (boundaryFamilyInclusion {j // p j} E) d)) =
      cell r (boundaryFamilyInclusion J E) ⟨d.1.val, d.2⟩ := by
  change partitionFirstInto r p
    _ = _
  unfold partitionFirstInto
  rw [desc_cell]
  rfl

@[simp] theorem partitionFlatten_restCell (d : DiskFamily {j // ¬p j} E) :
    partitionFlatten r p
      (cell (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E) d) =
      cell r (boundaryFamilyInclusion J E) ⟨d.1.val, d.2⟩ := by
  unfold partitionFlatten
  rw [desc_cell]
  rfl

def partitionCellMap : C(DiskFamily J E, PartitionAttachment r p) where
  toFun d := if h : p d.1 then
    old (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E)
      (cell (partitionFirstAttaching r p) (boundaryFamilyInclusion {j // p j} E)
        ⟨⟨d.1, h⟩, d.2⟩)
    else cell (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E)
      ⟨⟨d.1, h⟩, d.2⟩
  continuous_toFun := by
    apply continuous_sigma
    intro j
    by_cases hj : p j
    · simp  [dif_pos hj]
      exact (old_continuous _ _).comp ((cell_continuous _ _).comp
        (continuous_sigmaMk (σ := fun _ : {j : J // p j} => ClosedUnitBall E) (i := ⟨j, hj⟩)))
    · simp  [dif_neg hj]
      exact (cell_continuous _ _).comp
        (continuous_sigmaMk (σ := fun _ : {j : J // ¬p j} => ClosedUnitBall E) (i := ⟨j, hj⟩))

theorem partitionCellMap_boundary (a : BoundaryFamily J E) :
    old (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E)
      (old (partitionFirstAttaching r p) (boundaryFamilyInclusion {j // p j} E) (r a)) =
      partitionCellMap r p (boundaryFamilyInclusion J E a) := by
  rcases a with ⟨j, a⟩
  by_cases hj : p j
  · simp  [partitionCellMap, boundaryFamilyInclusion, dif_pos hj]
    exact congrArg _
      (cell_boundary _ _
        (boundaryFamilyInclusion_isClosedEmbedding {j // p j} E).injective
        ⟨⟨j, hj⟩, a⟩).symm
  · simp  [partitionCellMap, boundaryFamilyInclusion, dif_neg hj]
    exact (cell_boundary _ _
      (boundaryFamilyInclusion_isClosedEmbedding {j // ¬p j} E).injective
      ⟨⟨j, hj⟩, a⟩).symm

def partitionRegroup : C(DiskAttachment r, PartitionAttachment r p) :=
  desc r (boundaryFamilyInclusion J E)
    ((⟨old (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E),
      old_continuous _ _⟩ : C(DiskAttachment (partitionFirstAttaching r p), _)).comp
        ⟨old (partitionFirstAttaching r p) (boundaryFamilyInclusion {j // p j} E),
          old_continuous _ _⟩)
    (partitionCellMap r p) (partitionCellMap_boundary r p)

@[simp] theorem partitionRegroup_old (x : X) :
    partitionRegroup r p (old r (boundaryFamilyInclusion J E) x) =
      old (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E)
        (old (partitionFirstAttaching r p) (boundaryFamilyInclusion {j // p j} E) x) := rfl

@[simp] theorem partitionRegroup_firstCell (d : DiskFamily {j // p j} E) :
    partitionRegroup r p (cell r (boundaryFamilyInclusion J E) ⟨d.1.val, d.2⟩) =
      old (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E)
        (cell (partitionFirstAttaching r p) (boundaryFamilyInclusion {j // p j} E) d) := by
  change desc _ _ _ _ _ _ = _
  simp  [partitionCellMap, dif_pos d.1.property]

@[simp] theorem partitionRegroup_restCell (d : DiskFamily {j // ¬p j} E) :
    partitionRegroup r p (cell r (boundaryFamilyInclusion J E) ⟨d.1.val, d.2⟩) =
      cell (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E) d := by
  change desc _ _ _ _ _ _ = _
  simp  [partitionCellMap, dif_neg d.1.property]

/-- Regrouping preserves each disk point and every old point, with the
original quotient topologies on both sides. -/
def diskAttachmentPartitionHomeomorph : DiskAttachment r ≃ₜ PartitionAttachment r p where
  toFun := partitionRegroup r p
  invFun := partitionFlatten r p
  left_inv z := by
    obtain ⟨w, rfl⟩ := quotientMap_surjective r _ z
    cases w with
    | inl x => rfl
    | inr d =>
        by_cases hd : p d.1
        · exact (congrArg _
            (partitionRegroup_firstCell r p ⟨⟨d.1, hd⟩, d.2⟩)).trans
            (partitionFlatten_firstCell r p ⟨⟨d.1, hd⟩, d.2⟩)
        · exact (congrArg _
            (partitionRegroup_restCell r p ⟨⟨d.1, hd⟩, d.2⟩)).trans
            (partitionFlatten_restCell r p ⟨⟨d.1, hd⟩, d.2⟩)
  right_inv z := by
    obtain ⟨w, rfl⟩ := quotientMap_surjective _
      _ z
    cases w with
    | inl y =>
        obtain ⟨w, rfl⟩ := quotientMap_surjective _
          _ y
        cases w with
        | inl x => rfl
        | inr d => exact (congrArg _
            (partitionFlatten_firstCell r p d)).trans (partitionRegroup_firstCell r p d)
    | inr d => exact (congrArg _
        (partitionFlatten_restCell r p d)).trans (partitionRegroup_restCell r p d)
  continuous_toFun := (partitionRegroup r p).continuous
  continuous_invFun := (partitionFlatten r p).continuous

theorem partitionRestAttaching_continuous (hr : Continuous r) :
    Continuous (partitionRestAttaching r p) := by
  apply (old_continuous _ _).comp
  simp_all

end FiniteChains.RelativeAttachment
namespace FiniteChains.RelativeAttachment
open scoped Topology
/-! Relabel a family of actual disks without changing its parameters.
The base points and individual characteristic-disk points are retained
by explicit formulas. -/

variable {J K X E : Type u} [TopologicalSpace X]
  [NormedAddCommGroup E]

def sigmaLabelHomeomorph {Y : Type u} [TopologicalSpace Y] (e : J ≃ K) :
    (Σ _ : J, Y) ≃ₜ (Σ _ : K, Y) where
  toFun z := ⟨e z.1, z.2⟩
  invFun z := ⟨e.symm z.1, z.2⟩
  left_inv := by grind
  right_inv := by grind
  continuous_toFun := continuous_sigma (fun j =>
    continuous_sigmaMk (σ := fun _ : K => Y) (i := e j))
  continuous_invFun := continuous_sigma (fun k =>
    continuous_sigmaMk (σ := fun _ : J => Y) (i := e.symm k))

def reindexedDiskAttaching (r : C(BoundaryFamily J E, X)) (e : J ≃ K) :
    C(BoundaryFamily K E, X) := r.comp (sigmaLabelHomeomorph e).symm.toContinuousMap

def diskAttachmentReindexHomeomorph (r : C(BoundaryFamily J E, X)) (e : J ≃ K) :
    DiskAttachment r ≃ₜ DiskAttachment (reindexedDiskAttaching r e) :=
  attachmentDiagramHomeomorph r (boundaryFamilyInclusion J E)
    (reindexedDiskAttaching r e) (boundaryFamilyInclusion K E)
    (sigmaLabelHomeomorph (Y := UnitBoundary E) e).toEquiv
    (Homeomorph.refl X) (sigmaLabelHomeomorph (Y := ClosedUnitBall E) e)
    (fun a => by
      simp [reindexedDiskAttaching])
    (fun _ => rfl)
    (boundaryFamilyInclusion_isClosedEmbedding K E).injective
    (boundaryFamilyInclusion_isClosedEmbedding J E).injective

@[simp] theorem diskAttachmentReindexHomeomorph_old
    (r : C(BoundaryFamily J E, X)) (e : J ≃ K) (x : X) :
    diskAttachmentReindexHomeomorph r e (old r (boundaryFamilyInclusion J E) x) =
      old (reindexedDiskAttaching r e) (boundaryFamilyInclusion K E) x := rfl

@[simp] theorem diskAttachmentReindexHomeomorph_cell
    (r : C(BoundaryFamily J E, X)) (e : J ≃ K) (d : DiskFamily J E) :
    diskAttachmentReindexHomeomorph r e (cell r (boundaryFamilyInclusion J E) d) =
      cell (reindexedDiskAttaching r e) (boundaryFamilyInclusion K E) ⟨e d.1, d.2⟩ :=
  attachmentDiagramHomeomorph_cell ..

end FiniteChains.RelativeAttachment
namespace FiniteChains.RelativeAttachment
open Topology
open scoped Classical
section
/-! A closed-disk quotient which preserves the interior bijectively may
replace the characteristic parametrization of an attached cell. Boundary
arcs may collapse: they were already attached to the old space. This
constructs an actual homeomorphism, also for infinite cell families.
 -/

variable {J K X E : Type} [TopologicalSpace X]
  [NormedAddCommGroup E]
  (r : BoundaryFamily K E → X) (e : J ≃ K)
  (q : ∀ _ : J, C(ClosedUnitBall E, ClosedUnitBall E))
  (b : ∀ _ : J, C(UnitBoundary E, UnitBoundary E))
  (hb : ∀ j z, q j (unitBoundaryInclusion E z) = unitBoundaryInclusion E (b j z))
  (hq : ∀ j, IsQuotientMap (q j))
  (hint : ∀ j x, ‖(q j x).val‖ < 1 ↔ ‖x.val‖ < 1)
  (hinj : ∀ j, Set.InjOn (q j) {x | ‖x.val‖ < 1})

def reparametrizedAttaching (a : BoundaryFamily J E) : X :=
  r ⟨e a.1, b a.1 a.2⟩

def reparametrizedDiskFamily : C(DiskFamily J E, DiskFamily K E) where
  toFun d := ⟨e d.1, q d.1 d.2⟩
  continuous_toFun := continuous_sigma (fun j =>
    (show Continuous (Sigma.mk (β := fun _ : K => ClosedUnitBall E) (e j)) from
      continuous_sigmaMk).comp (q j).continuous)

include hint in
theorem reparametrizedDiskFamily_boundary_iff (d : DiskFamily J E) :
    reparametrizedDiskFamily e q d ∈ Set.range (boundaryFamilyInclusion K E) ↔
      d ∈ Set.range (boundaryFamilyInclusion J E) := by
  rw [boundaryFamilyInclusion_range, boundaryFamilyInclusion_range]
  change ‖(q d.1 d.2).val‖ = 1 ↔ _
  all_goals grind

include hinj in
theorem reparametrizedDiskFamily_injective_interior
    (d d' : DiskFamily J E)
    (hd : d ∉ Set.range (boundaryFamilyInclusion J E))
    (hd' : d' ∉ Set.range (boundaryFamilyInclusion J E))
    (he : reparametrizedDiskFamily e q d = reparametrizedDiskFamily e q d') : d = d' := by
  rcases d with ⟨j, x⟩
  rcases d' with ⟨k, y⟩
  have hjk : j = k := e.injective (congrArg Sigma.fst he)
  subst k
  exact congrArg _ (hinj j (lt_of_le_of_ne x.property
    (fun h => hd ((boundaryFamilyInclusion_range J E _).mpr h))) (lt_of_le_of_ne y.property
    (fun h => hd' ((boundaryFamilyInclusion_range J E _).mpr h))) (eq_of_heq (Sigma.mk.inj_iff.mp he).2))

def reparametrizedOldAndDisks : X ⊕ DiskFamily J E → X ⊕ DiskFamily K E :=
  Sum.map id (reparametrizedDiskFamily e q)

include hq in
theorem reparametrizedOldAndDisks_isQuotientMap :
    IsQuotientMap (reparametrizedOldAndDisks (X := X) e q) := by
  have hQ := (by
    apply isQuotientMap_iff_isClosed.mpr
    constructor
    · rintro ⟨k, y⟩
      obtain ⟨j, rfl⟩ := e.surjective k
      obtain ⟨x, rfl⟩ := (hq j).surjective y <;> aesop
    · intro S
      constructor
      · intro hS
        exact hS.preimage (reparametrizedDiskFamily e q).continuous
      · intro hS
        apply isClosed_sigma_iff.mpr
        intro k
        obtain ⟨j, rfl⟩ := e.surjective k
        apply (hq j).isClosed_preimage.mp
        exact (isClosed_sigma_iff.mp hS) j : IsQuotientMap (reparametrizedDiskFamily e q))
  apply isQuotientMap_iff_isClosed.mpr
  constructor
  · rintro (x | d)
    · simp [reparametrizedOldAndDisks]
    · obtain ⟨d', rfl⟩ := hQ.surjective d <;> aesop
  · intro S
    rw [isClosed_sum_iff, isClosed_sum_iff]
    exact and_congr Iff.rfl hQ.isClosed_preimage.symm

def reparametrizedDiskEvaluation : C(DiskFamily J E, DiskAttachment r) :=
  (⟨cell r (boundaryFamilyInclusion K E), cell_continuous r _⟩ :
    C(DiskFamily K E, DiskAttachment r)).comp
    (reparametrizedDiskFamily e q)

include hint in
theorem reparametrizedDiskEvaluation_separation (d : DiskFamily J E) :
    reparametrizedDiskEvaluation r e q d ∈ Set.range (old r (boundaryFamilyInclusion K E)) ↔
      d ∈ Set.range (boundaryFamilyInclusion J E) := by
  rw [← reparametrizedDiskFamily_boundary_iff e q hint d]
  let d' := reparametrizedDiskFamily e q d
  change cell r _ d' ∈ _ ↔
    d' ∈ _
  constructor
  · rintro ⟨x, hx⟩
    by_contra hd
    rw [cell_of_not_mem r _ d' hd] at hx
    trivial
  · rintro ⟨a, ha⟩
    rw [← ha]
    exact ⟨r a, (cell_boundary r _
      (boundaryFamilyInclusion_isClosedEmbedding K E).injective a).symm⟩

def diskAttachmentQuotientReparametrization :
    DiskAttachment (reparametrizedAttaching r e b) ≃ₜ DiskAttachment r := by
  let f : C(X, DiskAttachment r) := ⟨old r (boundaryFamilyInclusion K E), old_continuous r _⟩
  let g := reparametrizedDiskEvaluation r e q
  have hbd : ∀ a, f (reparametrizedAttaching r e b a) =
      g (boundaryFamilyInclusion J E a) := by
    rintro ⟨j, z⟩
    change _ =
      cell r (boundaryFamilyInclusion K E) ⟨e j, q j (unitBoundaryInclusion E z)⟩
    rw [hb]
    exact (cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding K E).injective
      ⟨e j, b j z⟩).symm
  have hnew : ∀ d d', d ∉ Set.range (boundaryFamilyInclusion J E) →
      d' ∉ Set.range (boundaryFamilyInclusion J E) → g d = g d' → d = d' := by
    intro d d' hd hd' he
    change cell r _ _ =
      cell r _ _ at he
    rw [cell_of_not_mem r _ _ (fun h => hd ((reparametrizedDiskFamily_boundary_iff e q hint d).mp h)), cell_of_not_mem r _ _ (fun h => hd' ((reparametrizedDiskFamily_boundary_iff e q hint d').mp h))] at he
    grind [reparametrizedDiskFamily_injective_interior]
  have hq₀ : IsQuotientMap (quotientMap r (boundaryFamilyInclusion K E)) :=
    ⟨⟨rfl⟩, quotientMap_surjective r _⟩
  have hcomp : quotientMap r (boundaryFamilyInclusion K E) ∘
      reparametrizedOldAndDisks (X := X) e q = Sum.elim f g := by
    funext x
    cases x <;> rfl
  have hq' : IsQuotientMap (Sum.elim f g) := by
    rw [← hcomp]
    exact hq₀.comp (reparametrizedOldAndDisks_isQuotientMap  e q hq)
  exact attachmentQuotientHomeomorph (reparametrizedAttaching r e b)
    (boundaryFamilyInclusion J E) f g hbd (old_injective r _)
    (reparametrizedDiskEvaluation_separation r e q hint) hnew hq'

@[simp] theorem diskAttachmentQuotientReparametrization_old (x : X) :
    diskAttachmentQuotientReparametrization r e q b hb hq hint hinj
      (old (reparametrizedAttaching r e b) (boundaryFamilyInclusion J E) x) =
        old r (boundaryFamilyInclusion K E) x := rfl

@[simp] theorem diskAttachmentQuotientReparametrization_cell (d : DiskFamily J E) :
    diskAttachmentQuotientReparametrization r e q b hb hq hint hinj
      (cell (reparametrizedAttaching r e b) (boundaryFamilyInclusion J E) d) =
        cell r (boundaryFamilyInclusion K E) (reparametrizedDiskFamily e q d) := by
  unfold diskAttachmentQuotientReparametrization
  exact attachmentQuotientHomeomorph_cell ..

end
end FiniteChains.RelativeAttachment
namespace FiniteChains.ClassicalSkeletonAttachment
open Set Topology Metric RelativeAttachment
open scoped Classical
/-! The original cells identify consecutive classical CW skeleta with an
actual disk attachment. Cell families may be infinite, and the statement
also includes dimension zero. The topology is proved from the CW weak
topology and compactness of each individual characteristic disk. -/

variable {X : Type} [TopologicalSpace X] [T2Space X]
  (C : Set X) [CWComplex C]

abbrev SkeletonCarrier (n : ℕ) :=
  {x : X // x ∈ CWComplex.skeletonLT C (n : ℕ∞)}

/-- The literal inclusion of consecutive original skeleta. -/
def skeletonInclusion (n : ℕ) : C(SkeletonCarrier C n, SkeletonCarrier C (n + 1)) where
  toFun x := ⟨x.val, CWComplex.skeletonLT_mono (C := C)
    (by simp) x.property⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- The original characteristic map restricted to its genuine closed disk. -/
def characteristicDisk (n : ℕ) (j : RelCWComplex.cell C n) :
    C(ClosedUnitBall (Fin n → ℝ), X) where
  toFun x := RelCWComplex.map n j x.val
  continuous_toFun := (RelCWComplex.continuousOn n j).comp_continuous
    continuous_subtype_val (fun x => by
      aesop)

def characteristicDiskFamily (n : ℕ) :
    C(DiskFamily (RelCWComplex.cell C n) (Fin n → ℝ), X) where
  toFun d := characteristicDisk C n d.1 d.2
  continuous_toFun := continuous_sigma (fun j => (characteristicDisk C n j).continuous)

/-- The attaching map is exactly the restriction of the original CW maps. -/
def skeletonAttachingMap (n : ℕ) :
    C(BoundaryFamily (RelCWComplex.cell C n) (Fin n → ℝ), SkeletonCarrier C n) where
  toFun a := ⟨RelCWComplex.map n a.1 a.2.val,
    CWComplex.cellFrontier_subset_skeletonLT n a.1
      ⟨a.2.val, by aesop, rfl⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (characteristicDiskFamily C n).continuous.comp
      (boundaryFamilyInclusion_isClosedEmbedding _ _).continuous

/-- Evaluation of the literal attachment into the original ambient CW space. -/
def skeletonAttachmentOrigin (n : ℕ) : C(DiskAttachment (skeletonAttachingMap C n), X) :=
  desc (skeletonAttachingMap C n)
    (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ))
    ⟨Subtype.val, continuous_subtype_val⟩ (characteristicDiskFamily C n) (fun _ => rfl)

@[simp] theorem skeletonAttachmentOrigin_old (n : ℕ) (x : SkeletonCarrier C n) :
    skeletonAttachmentOrigin C n
      (old (skeletonAttachingMap C n)
        (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) x) = x.val := rfl

@[simp] theorem skeletonAttachmentOrigin_cell (n : ℕ)
    (j : RelCWComplex.cell C n) (x : ClosedUnitBall (Fin n → ℝ)) :
    skeletonAttachmentOrigin C n
      (cell (skeletonAttachingMap C n)
        (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) ⟨j, x⟩) =
      RelCWComplex.map n j x.val := desc_cell ..

omit [T2Space X] in
theorem disk_interior_norm (n : ℕ)
    (d : DiskFamily (RelCWComplex.cell C n) (Fin n → ℝ))
    (hd : d ∉ range (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ))) :
    ‖d.2.val‖ < 1 :=
  lt_of_le_of_ne d.2.property (fun h => hd
    ((boundaryFamilyInclusion_range _ _ d).mpr h))

omit [T2Space X] in
theorem characteristic_mem_open (n : ℕ) (j : RelCWComplex.cell C n)
    (x : Fin n → ℝ) (hx : ‖x‖ < 1) :
    RelCWComplex.map n j x ∈ CWComplex.openCell n j :=
  ⟨x, by simp_all, rfl⟩

/-- No new interior point is identified with an old point, or with a
different original open cell. -/
theorem skeletonAttachmentOrigin_injective (n : ℕ) :
    Function.Injective (skeletonAttachmentOrigin C n) := by
  rintro (x | ⟨⟨j, x⟩, hx⟩) (y | ⟨⟨k, y⟩, hy⟩) h
  · aesop
  · change x.val = RelCWComplex.map n k y.val at h
    have hyopen := characteristic_mem_open C n k y.val
      (disk_interior_norm C n ⟨k, y⟩ hy)
    exact False.elim (Set.disjoint_left.mp
      (CWComplex.disjoint_skeletonLT_openCell  
        (le_rfl)) x.property (by grind : x.val ∈ CWComplex.openCell n k))
  · change RelCWComplex.map n j x.val = y.val at h
    have hxopen := characteristic_mem_open C n j x.val
      (disk_interior_norm C n ⟨j, x⟩ hx)
    exact False.elim (Set.disjoint_left.mp
      (CWComplex.disjoint_skeletonLT_openCell  
        (le_rfl)) y.property (by grind : y.val ∈ CWComplex.openCell n j))
  · change RelCWComplex.map n j x.val = RelCWComplex.map n k y.val at h
    have hxlt := disk_interior_norm C n ⟨j, x⟩ hx
    have hylt := disk_interior_norm C n ⟨k, y⟩ hy
    have hjk  := eq_of_heq (Sigma.mk.inj_iff.mp (RelCWComplex.eq_of_not_disjoint_openCell (fun hd => Set.disjoint_left.mp hd (characteristic_mem_open C n j x.val hxlt) (by
      simp_all [characteristic_mem_open] : RelCWComplex.map n j x.val ∈ CWComplex.openCell n k)))).2
    subst k
    have hxy  := (RelCWComplex.map n j).injOn
      (by rw [RelCWComplex.source_eq]
          simp_all)
      (by rw [RelCWComplex.source_eq]
          simp_all) h
    grind

theorem skeletonAttachmentOrigin_mem (n : ℕ)
    (z : DiskAttachment (skeletonAttachingMap C n)) :
    skeletonAttachmentOrigin C n z ∈ CWComplex.skeletonLT C (n + 1) := by
  obtain ⟨w, rfl⟩ := quotientMap_surjective _
    _ z
  cases w with
  | inl x =>
    exact CWComplex.skeletonLT_mono 
      (le_self_add) x.property
  | inr d =>
    rw [show quotientMap _
      _ _ =
      cell _
        _ d from rfl]
    rcases d with ⟨j, x⟩
    rw [skeletonAttachmentOrigin_cell]
    exact CWComplex.closedCell_subset_skeletonLT n j
      ⟨x.val, by aesop, rfl⟩

/-- The evaluation with codomain the next skeleton. -/
def skeletonAttachmentMap (n : ℕ) :
    C(DiskAttachment (skeletonAttachingMap C n), SkeletonCarrier C (n + 1)) := by
  have hm : ∀ z, skeletonAttachmentOrigin C n z ∈
      CWComplex.skeletonLT C ((n + 1 : ℕ) : ℕ∞) := by
    simp [skeletonAttachmentOrigin_mem]
  exact ⟨fun z => ⟨skeletonAttachmentOrigin C n z, hm z⟩,
    (skeletonAttachmentOrigin C n).continuous.subtype_mk hm⟩

/-- Weak topology is checked cell by cell; no compactness of the family
or finiteness of either skeleton is used. -/
theorem skeletonAttachmentOrigin_isClosedMap (n : ℕ) :
    IsClosedMap (skeletonAttachmentOrigin C n) := by
  intro A hA
  have hupper : skeletonAttachmentOrigin C n '' A ⊆ CWComplex.skeletonLT C (n + 1) := by
    rintro _ ⟨z, _, rfl⟩
    simp [skeletonAttachmentOrigin_mem]
  apply CWComplex.isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell
    (hupper.trans (CWComplex.skeletonLT C _).subset_complex)
  intro m _hm j
  rcases lt_trichotomy m n with hmn | hmn | hnm
  · right
    rw [(by
      ext x
      constructor
      · rintro ⟨⟨z, hz, hzx⟩, hx⟩
        let b : SkeletonCarrier C n := ⟨x, ((CWComplex.closedCell_subset_skeletonLT m j).trans
          (CWComplex.skeletonLT_mono  (by exact_mod_cast Nat.succ_le_of_lt hmn))) hx⟩
        have hzb : z = old _
            _ b :=
          skeletonAttachmentOrigin_injective C n hzx
        refine ⟨⟨b, ?_, rfl⟩, hx⟩
        grind
      aesop : skeletonAttachmentOrigin C n '' A ∩ CWComplex.closedCell m j =
      (Subtype.val '' ((old (skeletonAttachingMap C n)
        (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ))) ⁻¹' A)) ∩
        CWComplex.closedCell m j)]
    apply IsClosed.inter _ CWComplex.isClosed_closedCell
    exact (CWComplex.skeletonLT C n).closed.isClosedMap_subtype_val _
      (hA.preimage (old_continuous _ _))
  · right
    subst m
    rw [(by
      ext x
      constructor
      · rintro ⟨⟨z, hz, hzx⟩, ⟨y, hy, hyx⟩⟩
        let d : ClosedUnitBall _ :=
          ⟨y, by simp_all⟩
        have hdz  :=
          skeletonAttachmentOrigin_injective C n
            ((skeletonAttachmentOrigin_cell C n j d).trans (hyx.trans hzx.symm))
        refine ⟨d, ?_, hyx⟩
        grind
      · rintro ⟨d, hd, hdx⟩
        exact ⟨⟨_, hd, (skeletonAttachmentOrigin_cell C n j d).trans hdx⟩,
          ⟨d.val, by simpa using d.property, hdx⟩⟩ : skeletonAttachmentOrigin C n '' A ∩ CWComplex.closedCell n j =
      characteristicDisk C n j '' ((fun x : ClosedUnitBall (Fin n → ℝ) =>
        cell (skeletonAttachingMap C n)
          (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) ⟨j, x⟩) ⁻¹' A))]
    letI : CompactSpace (ClosedUnitBall _) :=
      isCompact_iff_compactSpace.mp (by
        convert isCompact_closedBall (0 : Fin n → ℝ) 1 using 1
        aesop)
    exact ((hA.preimage ((cell_continuous _ _).comp continuous_sigmaMk)).isCompact.image (characteristicDisk C n j).continuous).isClosed
  · left
    exact (CWComplex.disjoint_skeletonLT_openCell  
      (show _ by exact_mod_cast Nat.succ_le_of_lt hnm)).mono_left hupper

/-- The actual attachment is homeomorphic to the next original skeleton. -/
def skeletonAttachmentHomeomorph (n : ℕ) :
    DiskAttachment (skeletonAttachingMap C n) ≃ₜ SkeletonCarrier C (n + 1) :=
  (Equiv.ofBijective (skeletonAttachmentMap C n)
    ⟨fun _ _ h => skeletonAttachmentOrigin_injective C n (congrArg Subtype.val h),
      by
        intro x
        have hx : x.val ∈ (CWComplex.skeletonLT C n : Set X) ∪
            ⋃ j : RelCWComplex.cell C n, CWComplex.closedCell n j := by
          rw [CWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ]
          simp
        rcases hx with hx | hx
        · refine ⟨old _
            _ ⟨x.val, hx⟩, ?_⟩
          rfl
        · obtain ⟨j, hx⟩ := Set.mem_iUnion.mp hx
          obtain ⟨y, hy, hyx⟩ := hx
          let d : ClosedUnitBall _ :=
            ⟨y, by simp_all⟩
          refine ⟨cell _
            _ ⟨j, d⟩, ?_⟩
          apply Subtype.ext
          exact (skeletonAttachmentOrigin_cell C n j d).trans hyx⟩).toHomeomorphOfContinuousClosed
    (skeletonAttachmentMap C n).continuous (by
      intro A hA
      rw [(by
        ext x
        constructor
        · rintro ⟨z, hz, rfl⟩
          aesop
        aesop : skeletonAttachmentMap C n '' A =
          Subtype.val ⁻¹' (skeletonAttachmentOrigin C n '' A))]
      exact (skeletonAttachmentOrigin_isClosedMap C n A hA).preimage continuous_subtype_val : IsClosedMap (skeletonAttachmentMap C n))

/-- The same identification in the skeleton-to-attachment direction. -/
def skeletonAsDiskAttachment (n : ℕ) :
    SkeletonCarrier C (n + 1) ≃ₜ DiskAttachment (skeletonAttachingMap C n) :=
  (skeletonAttachmentHomeomorph C n).symm

@[simp] theorem skeletonAttachmentHomeomorph_old_eq (n : ℕ) (x : SkeletonCarrier C n) :
    skeletonAttachmentHomeomorph C n
      (old (skeletonAttachingMap C n)
        (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) x) =
      skeletonInclusion C n x := rfl

@[simp] theorem skeletonAsDiskAttachment_inclusion (n : ℕ) (x : SkeletonCarrier C n) :
    skeletonAsDiskAttachment C n (skeletonInclusion C n x) =
      old (skeletonAttachingMap C n)
        (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) x := by
  rw [← skeletonAttachmentHomeomorph_old_eq C n x]
  exact (skeletonAttachmentHomeomorph C n).symm_apply_apply _

@[simp] theorem skeletonAttachmentHomeomorph_old (n : ℕ) (x : SkeletonCarrier C n) :
    (skeletonAttachmentHomeomorph C n
      (old (skeletonAttachingMap C n)
        (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) x)).val = x.val := rfl

@[simp] theorem skeletonAttachmentHomeomorph_cell (n : ℕ)
    (j : RelCWComplex.cell C n) (x : ClosedUnitBall (Fin n → ℝ)) :
    (skeletonAttachmentHomeomorph C n
      (cell (skeletonAttachingMap C n)
        (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) ⟨j, x⟩)).val =
      RelCWComplex.map n j x.val := skeletonAttachmentOrigin_cell C n j x

end FiniteChains.ClassicalSkeletonAttachment
namespace FiniteChains.OpenCoverPaths
/-! Induction on paths along an open cover: a homotopy invariant, multiplicative property of paths
that holds for every path inside one member of the cover holds for every path. -/

variable {X : Type u} [TopologicalSpace X]

theorem property_cast_iff (P : ∀ {a b : X}, Path a b → Prop)
    {a b a' b' : X} (p : Path a b) (ha : a' = a) (hb : b' = b) :
    P (p.cast ha hb) ↔ P p := by
  subst a'; subst b'
  rfl

theorem path_induction {ι : Type v} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (P : ∀ {a b : X}, Path a b → Prop)
    (htrans : ∀ {a b c} (p : Path a b) (q : Path b c), P p → P q → P (p.trans q))
    (hhomotopy : ∀ {a b} {p q : Path a b}, p.Homotopic q → P p → P q)
    (hlocal : ∀ {a b} (p : Path a b), (∃ i, Set.range p ⊆ U i) → P p)
    {a b : X} (p : Path a b) : P p := by
  obtain ⟨t, ht0, htm, ⟨n, htn⟩, htU⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun i => (hU i).preimage p.continuous) fun s _ => Set.mem_iUnion.2 (hcover (p s))
  have hcut {s u k} (hs : t k ≤ s) (hsu : s ≤ u) (hu : u ≤ t (k + 1)) : P (p.subpath s u) :=
    hlocal _ ((htU k).imp fun i hi => by
      rw [Path.range_subpath_of_le _ _ _ hsu]
      exact Set.image_subset_iff.2 ((Set.Icc_subset_Icc hs hu).trans hi))
  have h k : P (p.subpath (t 0) (t k)) := by
    induction k with
    | zero => exact hcut le_rfl le_rfl (htm (Nat.zero_le 1))
    | succ k ih =>
      exact hhomotopy ⟨.subpathTransSubpath p _ _ _⟩
        (htrans _ _ ih (hcut le_rfl (htm k.le_succ) le_rfl))
  have hn := h n
  rw [ht0, htn n le_rfl, Path.subpath_zero_one] at hn
  exact (property_cast_iff P p p.source p.target).1 hn

/-- Conjugating by connectors is compatible with composition. -/
theorem conjugate_trans {x y z x' y' z' : X} (C : Path x x') (D : Path y y') (E : Path z z')
    (p : Path x y) (q : Path y z) :
    (((C.symm.trans p).trans D).trans ((D.symm.trans q).trans E)).Homotopic
      ((C.symm.trans (p.trans q)).trans E) := by
  apply Path.Homotopic.Quotient.eq.mp
  simp
  grind

end FiniteChains.OpenCoverPaths
namespace FiniteChains.PathReplacement
open Set
open scoped Classical unitInterval
/-! A finite open-cover argument for replacing a path after moving its
vertices along specified connector paths. The result is an actual path and
an actual path homotopy; no fundamental-group surjectivity is assumed.
Pending Lean verification. -/

variable {X : Type} [TopologicalSpace X]

/-- Local replacements on an open cover concatenate to a replacement of
the entire path. Connectors are allowed to move subdivision vertices. -/
theorem replace_of_open_cover {ι : Type} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : Set.univ ⊆ ⋃ i, U i)
    (A : Set X) (a : X → X) (ha : ∀ x, a x ∈ A) (C : ∀ x, Path x (a x))
    (hlocal : ∀ i {x y : X} (p : Path x y), Set.range p ⊆ U i →
      ∃ q : Path (a x) (a y), Set.range q ⊆ A ∧
        Path.Homotopic (((C x).symm.trans p).trans (C y)) q)
    {x y : X} (p : Path x y) :
    ∃ q : Path (a x) (a y), Set.range q ⊆ A ∧
      Path.Homotopic (((C x).symm.trans p).trans (C y)) q :=
  OpenCoverPaths.path_induction U hU (fun x => Set.mem_iUnion.1 (hcover (Set.mem_univ x)))
    (fun {x y} p => ∃ q : Path (a x) (a y), Set.range q ⊆ A ∧
      Path.Homotopic (((C x).symm.trans p).trans (C y)) q)
    (fun _ _ ⟨q, hq, h⟩ ⟨r, hr, k⟩ => ⟨q.trans r, by simp [Path.trans_range, hq, hr],
      (OpenCoverPaths.conjugate_trans ..).symm.trans (h.hcomp k)⟩)
    (fun h ⟨q, hq, k⟩ => ⟨q, hq, (((Path.Homotopic.refl _).hcomp h.symm).hcomp (.refl _)).trans k⟩)
    (fun p ⟨i, hi⟩ => hlocal i p hi) p

end FiniteChains.PathReplacement
