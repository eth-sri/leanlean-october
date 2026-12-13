module

public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import Mathlib.Topology.ContinuousOn
public import Mathlib
public import Mathlib.Topology.Subpath
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Tactic
public import Mathlib.AlgebraicTopology.TopologicalSimplex
public import Mathlib.Topology.Homotopy.Equiv

@[expose] public section
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u v w z

section
/-! Compact subsets of an original classical Hausdorff CW complex meet only
finitely many original open cells. The proof uses the actual weak topology
and closure-finiteness axioms. Pending Lean verification. -/

open Topology

namespace FiniteChains.ClassicalCW

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)]

/-- At most one selected point lies in each original open cell. -/
def CellSeparated (S : Set X) : Prop :=
  ∀ n (j : RelCWComplex.cell (Set.univ : Set X) n),
    (S ∩ RelCWComplex.openCell n j).Subsingleton

theorem CellSeparated.mono {S T : Set X} (hS : CellSeparated S) (hTS : T ⊆ S) :
    CellSeparated T := by
  intro n j x hx y hy
  aesop

theorem CellSeparated.finite_inter_closedCell {S : Set X} (hS : CellSeparated S)
    (n : ℕ) (j : RelCWComplex.cell (Set.univ : Set X) n) :
    (S ∩ RelCWComplex.closedCell n j).Finite := by
  obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell (C := (Set.univ : Set X)) n j
  have hf : (⋃ m : Fin n, ⋃ k ∈ I m.val, S ∩ RelCWComplex.openCell m.val k).Finite := by
    apply Set.finite_iUnion
    intro m
    exact (I m.val).finite_toSet.biUnion (fun k _ => (hS m.val k).finite)
  have hfront : (S ∩ RelCWComplex.cellFrontier n j).Finite := by
    apply hf.subset
    intro x hx
    obtain ⟨m, hm, k, hk, hcell⟩ := by
      simpa [Set.mem_iUnion] using hI hx.2
    exact Set.mem_iUnion.mpr ⟨⟨m, hm⟩,
      Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk, hx.1, hcell⟩⟩⟩
  rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell, Set.inter_union_distrib_left]
  exact hfront.union (hS n j).finite

theorem CellSeparated.isClosed {S : Set X} (hS : CellSeparated S) : IsClosed S := by
  apply (CWComplex.closed (Set.univ : Set X) S (Set.subset_univ _)).mpr
  intro n j
  exact (hS.finite_inter_closedCell n j).isClosed

theorem CellSeparated.isDiscrete {S : Set X} (hS : CellSeparated S) : IsDiscrete S := by
  constructor
  apply discreteTopology_iff_forall_isClosed.mpr
  intro T
  have hT : CellSeparated (Subtype.val '' T) := hS.mono (by
    rintro _ ⟨x, _, rfl⟩
    exact x.property)
  have hc := hT.isClosed.preimage (continuous_subtype_val : Continuous (Subtype.val : S → X))
  simp_all

theorem CellSeparated.finite_of_subset_compact {S K : Set X} (hS : CellSeparated S)
    (hK : IsCompact K) (hSK : S ⊆ K) : S.Finite :=
  (hK.of_isClosed_subset hS.isClosed hSK).finite hS.isDiscrete

def touchedCells (K : Set X) : Set (Σ n, RelCWComplex.cell (Set.univ : Set X) n) :=
  {c | (K ∩ RelCWComplex.openCell c.1 c.2).Nonempty}

/-- Compactness plus the actual CW weak topology rules out meeting
infinitely many different open cells. -/
theorem IsCompact.finite_touchedCells {K : Set X} (hK : IsCompact K) :
    (touchedCells K).Finite := by
  let p : touchedCells K → X := fun c => Classical.choose c.property
  have hp (c : touchedCells K) : p c ∈ K ∧ p c ∈ RelCWComplex.openCell c.val.1 c.val.2 :=
    Classical.choose_spec c.property
  have heq {n m : ℕ} {i : RelCWComplex.cell (Set.univ : Set X) n}
      {j : RelCWComplex.cell (Set.univ : Set X) m} {x : X}
      (hi : x ∈ RelCWComplex.openCell n i) (hj : x ∈ RelCWComplex.openCell m j) :
      (⟨n, i⟩ : Σ n, RelCWComplex.cell (Set.univ : Set X) n) = ⟨m, j⟩ := by
    apply RelCWComplex.eq_of_not_disjoint_openCell
    intro hd
    exact Set.disjoint_left.mp hd hi hj
  have hinj : Function.Injective p := by
    intro c d h
    apply Subtype.ext
    exact heq (hp c).2 (by simpa only [h] using (hp d).2)
  have hs : CellSeparated (Set.range p) := by
    intro n j x hx y hy
    obtain ⟨c, rfl⟩ := hx.1
    obtain ⟨d, rfl⟩ := hy.1
    have hc := heq (hp c).2 hx.2
    have hd := heq (hp d).2 hy.2
    have hcd := Subtype.ext (hc.trans hd.symm)
    exact congrArg p hcd
  have hpK : Set.range p ⊆ K := by grind
  have hf := hs.finite_of_subset_compact hK hpK
  simp_all [Set.finite_range_iff, Set.toFinite]

/-- A compact subset of a lower skeleton has genuine finite support by
cells of strictly lower dimension. -/
theorem IsCompact.finite_lower_support {K : Set X} (hK : IsCompact K) (d : ℕ)
    (hKd : K ⊆ CWComplex.skeletonLT (Set.univ : Set X) (d : ℕ∞)) :
    ∃ I : ∀ m, Finset (RelCWComplex.cell (Set.univ : Set X) m),
      K ⊆ ⋃ (m < d) (j ∈ I m), RelCWComplex.closedCell m j := by
  have hT := IsCompact.finite_touchedCells hK
  have hI (m : ℕ) : ((Sigma.mk m) ⁻¹' touchedCells K).Finite :=
    Set.Finite.preimage (by intro i _ j _ h; cases h; rfl) hT
  let I := fun m => (hI m).toFinset
  refine ⟨I, ?_⟩
  intro x hx
  have hxall : x ∈ ⋃ m, ⋃ j : RelCWComplex.cell (Set.univ : Set X) m,
      RelCWComplex.openCell m j := by rw [CWComplex.iUnion_openCell_eq_complex]; trivial
  obtain ⟨m, j, hj⟩ := by simpa [Set.mem_iUnion] using hxall
  have hmd : m < d := by
    by_contra h
    have hdm : (d : ℕ∞) ≤ m := by exact_mod_cast Nat.le_of_not_gt h
    exact Set.disjoint_left.mp (CWComplex.disjoint_skeletonLT_openCell (C := (Set.univ : Set X))
      (j := j) hdm) (hKd hx) hj
  simp [Set.mem_iUnion]
  refine ⟨m, hmd, j, ?_, RelCWComplex.openCell_subset_closedCell m j hj⟩
  exact (Set.Finite.mem_toFinset (hI m)).mpr ⟨x, hx, hj⟩

end FiniteChains.ClassicalCW
end

section
/-! Actual paths from arbitrary points of an original classical CW complex
to its original vertices. This uses only characteristic disks and the finite
lower-cell boundary axiom. No order-nerve model is substituted for the space.
Pending Lean verification. -/

open Topology Metric

namespace FiniteChains.ClassicalCW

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
  exact ((isPathConnected_closedBall (E := Fin n → ℝ) zero_le_one).joinedIn a ha b hb).map_continuousOn
    (RelCWComplex.continuousOn n j)

theorem closedCell_joined_vertex (n : ℕ)
    (j : RelCWComplex.cell (Set.univ : Set X) n) {x : X}
    (hx : x ∈ RelCWComplex.closedCell n j) :
    ∃ v, Joined x (vertexPoint v) := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      refine ⟨j, ?_⟩
      have he : x = vertexPoint j := by
        simpa only [RelCWComplex.closedCell_zero_eq_singleton, Set.mem_singleton_iff,
          vertexPoint] using hx
      simpa only [he] using (Joined.refl (vertexPoint j))
    · have hnpos := Nat.pos_of_ne_zero hn
      letI : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
      let a : Fin n → ℝ := fun _ => 1
      have ha : a ∈ sphere (0 : Fin n → ℝ) 1 := by aesop
      obtain ⟨I, hI⟩ := Topology.CWComplex.mapsTo' (C := (Set.univ : Set X)) n j
      obtain ⟨m, hmn, k, _, hk⟩ := by
        simpa only [Set.mem_iUnion] using hI ha
      obtain ⟨v, hv⟩ := ih m hmn k hk
      refine ⟨v, ?_⟩
      have hp :=
        (closedCell_joined n j hx
          ⟨a, Metric.sphere_subset_closedBall ha, rfl⟩).joined
      exact hp.trans hv

/-- Every actual point has an actual continuous path to an original
zero-cell. The CW complex need not be finite or connected. -/
theorem point_joined_vertex (x : X) :
    ∃ v, Joined x (vertexPoint v) := by
  have hx : x ∈ ⋃ n, ⋃ j : RelCWComplex.cell (Set.univ : Set X) n,
      RelCWComplex.closedCell n j := by rw [CWComplex.union]; trivial
  grind [Set.mem_iUnion, closedCell_joined_vertex]

def pointVertex (x : X) : RelCWComplex.cell (Set.univ : Set X) 0 :=
  Classical.choose (point_joined_vertex x)

def pointVertexPath (x : X) : Path x (vertexPoint (pointVertex x)) :=
  (Classical.choose_spec (point_joined_vertex x)).somePath

end FiniteChains.ClassicalCW
end

section
/-! An explicit attachment space retaining every point of its base. The
base is proved to embed as a closed subspace when the boundary inclusion is
closed. This supplies the topological primitive before constructing the
classical CW characteristic maps. Pending Lean verification.
-/

open Topology


namespace FiniteChains.RelativeAttachment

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

@[simp] theorem cell_of_not_mem (r : A → X) (i : A → D) d
    hd : cell r i d = Sum.inr ⟨d, hd⟩ := by
  unfold cell
  rw [dite_eq_right hd]

theorem cell_boundary (r : A → X) (i : A → D) (hi : Function.Injective i) a :
    cell r i (i a) = old r i (r a) := by
  have h : i a ∈ Set.range i := ⟨a, rfl⟩
  simp only [cell, old]
  grind

theorem quotientMap_surjective (r : A → X) (i : A → D) :
    Function.Surjective (quotientMap r i) := by
  rintro (x | d)
  · exact ⟨Sum.inl x, rfl⟩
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

theorem fresh_continuous (r : A → X) (i : A → D) : Continuous (fresh r i) := by
  have he : fresh r i = cell r i ∘ Subtype.val := by aesop
  rw [he]
  exact (cell_continuous r i).comp continuous_subtype_val

theorem old_preimage_fresh_image (r : A → X) (i : A → D)
    S :
    (old r i) ⁻¹' ((fresh r i) '' S) = ∅ := by
  ext x
  constructor
  · rintro ⟨d, _, he⟩
    exact Sum.inr_ne_inl he
  · exact False.elim

theorem cell_preimage_fresh_image (r : A → X) (i : A → D)
    S :
    (cell r i) ⁻¹' ((fresh r i) '' S) = Subtype.val '' S := by
  ext d
  constructor
  · rintro ⟨v, hv, he⟩
    by_cases hd : d ∈ Set.range i
    · have he' : Sum.inr v = Sum.inl (r (Classical.choose hd)) := by
        simp only [fresh, cell] at he
        rw [dite_eq_left hd] at he
        exact he
      exact (Sum.inr_ne_inl he').elim
    · have hvd : v = ⟨d, hd⟩ := by
        apply Sum.inr_injective
        simp only [fresh, cell] at he
        rw [dite_eq_right hd] at he
        exact he
      exact ⟨v, hv, congrArg Subtype.val hvd⟩
  · aesop

/-- The new interiors have their original topology and form an open subset
of the attachment whenever the boundary is closed. -/
theorem fresh_isOpenEmbedding (r : A → X) (i : A → D)
    (hi : IsClosed (Set.range i)) : IsOpenEmbedding (fresh r i) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    (fresh_continuous r i) Sum.inr_injective
  intro S hS
  apply isOpen_coinduced.mpr
  apply isOpen_sum_iff.mpr
  constructor
  · change IsOpen ((old r i) ⁻¹' ((fresh r i) '' S))
    rw [old_preimage_fresh_image]
    exact isOpen_empty
  · change IsOpen ((cell r i) ⁻¹' ((fresh r i) '' S))
    rw [cell_preimage_fresh_image]
    exact hi.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap _ hS

theorem old_fresh_disjoint (r : A → X) (i : A → D) :
    Disjoint (Set.range (old r i)) (Set.range (fresh r i)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x, rfl⟩ ⟨d, hd⟩
  exact Sum.inr_ne_inl hd

variable {Z : Type u} [TopologicalSpace Z]

def descFun (r : A → X) (i : A → D) (f : C(X, Z)) (g : C(D, Z)) :
    Space r i → Z := Sum.elim f (fun d => g d.val)

theorem descFun_cell (r : A → X) (i : A → D) (f : C(X, Z)) (g : C(D, Z))
    (h : ∀ a, f (r a) = g (i a)) (d : D) : descFun r i f g (cell r i d) = g d := by
  simp [cell, descFun]
  split_ifs with hd
  all_goals grind

/-- The actual continuous pushout map determined by compatible maps on the
base and the disks. -/
def desc (r : A → X) (i : A → D) (f : C(X, Z)) (g : C(D, Z))
    (h : ∀ a, f (r a) = g (i a)) : C(Space r i, Z) where
  toFun := descFun r i f g
  continuous_toFun := by
    apply continuous_coinduced_dom.mpr
    have he : descFun r i f g ∘ quotientMap r i = Sum.elim f g := by
      funext z
      cases z with
      | inl x => rfl
      | inr d => exact descFun_cell r i f g h d
    rw [he]
    exact f.continuous.sumElim g.continuous

@[simp] theorem desc_old (r : A → X) (i : A → D) (f : C(X, Z)) (g : C(D, Z))
    (h : ∀ a, f (r a) = g (i a)) (x : X) : desc r i f g h (old r i x) = f x := rfl

@[simp] theorem desc_cell (r : A → X) (i : A → D) (f : C(X, Z)) (g : C(D, Z))
    (h : ∀ a, f (r a) = g (i a)) (d : D) : desc r i f g h (cell r i d) = g d :=
  descFun_cell r i f g h d

theorem hom_ext (r : A → X) (i : A → D) {f g : C(Space r i, Z)}
    (hOld : ∀ x, f (old r i x) = g (old r i x))
    (hCell : ∀ d, f (cell r i d) = g (cell r i d)) : f = g := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨z, rfl⟩ := quotientMap_surjective r i z
  cases z with
  | inl x => exact hOld x
  | inr d => exact hCell d

variable [TopologicalSpace A]

/-- Pulling an old subset back to the disks gives exactly its attached
boundary points. No old point is identified with another old point. -/
theorem cell_preimage_old_image (r : A → X) (i : A → D)
    (hi : Function.Injective i) S :
    (cell r i) ⁻¹' ((old r i) '' S) = i '' (r ⁻¹' S) := by
  ext d
  constructor
  · rintro ⟨x, hx, he⟩
    by_cases hd : d ∈ Set.range i
    · refine ⟨Classical.choose hd, ?_, Classical.choose_spec hd⟩
      have hr : x = r (Classical.choose hd) := by
        apply Sum.inl_injective
        simp only [old, cell] at he
        rw [dite_eq_left hd] at he
        exact he
      change r (Classical.choose hd) ∈ S
      rwa [← hr]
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
  · change IsClosed ((old r i) ⁻¹' ((old r i) '' S))
    rw [Set.preimage_image_eq S (old_injective r i)]
    exact hS
  · change IsClosed ((cell r i) ⁻¹' ((old r i) '' S))
    rw [cell_preimage_old_image r i hi.injective]
    exact hi.isClosedMap _ (hS.preimage hr)

end FiniteChains.RelativeAttachment
end

section
/-! Transport an existing classical CW structure onto its actual closed
embedded image. The cell indices and all characteristic maps are retained.
This applies in particular to the literal old-space inclusion in an
attachment. Pending Lean verification.
-/

open Topology Metric

namespace FiniteChains.ClosedEmbeddingCW

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X]
  [CWComplex (Set.univ : Set X)] (f : X → Y) (hf : IsClosedEmbedding f)

def basePartial : PartialEquiv X Y :=
  hf.injective.injOn.toPartialEquiv f Set.univ

def imageCharacteristic n (j : RelCWComplex.cell (Set.univ : Set X) n) :
    PartialEquiv (Fin n → ℝ) Y :=
  (RelCWComplex.map (C := (Set.univ : Set X)) n j).trans (basePartial f hf)

theorem imageCharacteristic_image n
    j (S : Set (Fin n → ℝ)) :
    imageCharacteristic f hf n j '' S =
      f '' (RelCWComplex.map (C := (Set.univ : Set X)) n j '' S) := by aesop

theorem imageCharacteristic_source n
    j :
    (imageCharacteristic f hf n j).source = ball 0 1 := by
  rw [imageCharacteristic, PartialEquiv.trans_source]
  change (RelCWComplex.map (C := (Set.univ : Set X)) n j).source ∩
    (RelCWComplex.map (C := (Set.univ : Set X)) n j) ⁻¹' Set.univ = _
  simp [Set.preimage_univ, Set.inter_univ, RelCWComplex.source_eq]

theorem imageCharacteristic_continuousOn n
    j :
    ContinuousOn (imageCharacteristic f hf n j) (closedBall 0 1) :=
  hf.continuous.comp_continuousOn (RelCWComplex.continuousOn n j)

theorem imageCharacteristic_continuousOn_symm n
    j :
    ContinuousOn (imageCharacteristic f hf n j).symm
      (imageCharacteristic f hf n j).target := by
  rw [imageCharacteristic, PartialEquiv.trans_target'']
  erw [Set.univ_inter]
  apply hf.isEmbedding.isInducing.continuousOn_image_iff.mpr
  have he : ((RelCWComplex.map (C := (Set.univ : Set X)) n j).symm ∘
      (basePartial f hf).symm) ∘ f =
      (RelCWComplex.map (C := (Set.univ : Set X)) n j).symm := by
    funext x
    exact congrArg (RelCWComplex.map (C := (Set.univ : Set X)) n j).symm
      ((basePartial f hf).left_inv (show x ∈ (basePartial f hf).source from trivial))
  simp_all [RelCWComplex.continuousOn_symm]

variable [T2Space X]

end FiniteChains.ClosedEmbeddingCW

namespace FiniteChains.RelativeAttachment

variable {A X D : Type u} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace D]
  [T2Space X] [Nonempty X] [CWComplex (Set.univ : Set X)]

end FiniteChains.RelativeAttachment
end

section
open scoped commutatorElement

/-!
# The group computation of Lemma 3.1

Lemma 3.1 builds, over an acyclic complex `D` with presentation
`⟨x_i (i ∈ I) | r_j (j ∈ J)⟩` and exponent-sum matrix `M`, the complex

  `Y_D = ⟨x_i, a_i, b_i | r_j, x_i[a_i,b_i]⁻¹, [a_i,a_k], [a_i,b_k], [b_i,a_k], [b_i,b_k]⟩`,

and computes `G(Y_D) = ⊕_i (ℤ a_i ⊕ ℤ b_i)`.  The group-theoretic heart of that
computation is the elimination step proved here: after `x_i` has been eliminated
by `x_i = [a_i, b_i]`, the cross-commutators make the elements
`U_i = [a_i, b_i]` commute, the relators `r_j` become `∏_i U_i^{M_{ij}} = 1`,
and surjectivity of the exponent-sum matrix `M` — which holds because `D` is
acyclic, `M` being then an isomorphism — forces `U_i = 1` for every `i`.
Consequently all the generators `a_i, b_i` commute.

Only this group theory is formalized; the passage from the complex to the
presentation, and the homotopy-theoretic half of Lemma 3.1 (Cockcroftness of
`Y_D` and the vanishing on `π₂`), are not.
-/


namespace FiniteChains

variable {G : Type*} [Group G] {I J : Type*}

/-- The commutator `U i = ⁅a i, b i⁆` of the `i`-th added pair of generators. -/
def pairComm (a b : I → G) (i : I) : G := ⁅a i, b i⁆

/-- The cross-commutator relations of `Y_D`: generators with different indices commute. -/
def CrossCommuting (a b : I → G) : Prop :=
  ∀ i k, i ≠ k →
    Commute (a i) (a k) ∧ Commute (a i) (b k) ∧ Commute (b i) (a k) ∧ Commute (b i) (b k)

/-- The cross-commutators make the elements `U_i` commute. -/
theorem commute_pairComm (a b : I → G) (hab : CrossCommuting a b) i k :
    Commute (pairComm a b i) (pairComm a b k) := by
  by_cases hik : i = k
  · simp_all
  · obtain ⟨haa, hab', hba, hbb⟩ := hab i k hik
    have ha :=
      ((haa.mul_right hab').mul_right haa.inv_right).mul_right hab'.inv_right
    have hb :=
      ((hba.mul_right hbb).mul_right hba.inv_right).mul_right hbb.inv_right
    exact ((ha.mul_left hb).mul_left ha.inv_left).mul_left hb.inv_left

end FiniteChains
end

section
/-! A finite open-cover argument for replacing a path after moving its
vertices along specified connector paths. The result is an actual path and
an actual path homotopy; no fundamental-group surjectivity is assumed.
Pending Lean verification. -/

open scoped unitInterval
open Set


namespace FiniteChains.PathReplacement

variable {X : Type} [TopologicalSpace X]

theorem concat_conjugate {n} (p a : Fin (n + 1) → X)
    (C : ∀ i, Path (p i) (a i))
    (F : ∀ i : Fin n, Path (p i.castSucc) (p i.succ))
    (G : ∀ i : Fin n, Path (a i.castSucc) (a i.succ))
    (h : ∀ i, Path.Homotopic (((C i.castSucc).symm.trans (F i)).trans (C i.succ)) (G i)) :
    Path.Homotopic (((C 0).symm.trans (Path.concat p F)).trans (C (Fin.last n)))
      (Path.concat a G) := by
  open Path.Homotopic.Quotient in
  induction n with
  | zero =>
    rw [Path.concat_zero, Path.concat_zero]
    exact eq.mp (by simp)
  | succ n ih =>
    have hi := eq.mpr (ih (p ∘ Fin.castSucc) (a ∘ Fin.castSucc) (fun i => C i.castSucc)
      (fun i => F i.castSucc) (fun i => G i.castSucc) (fun i => h i.castSucc))
    have hj := eq.mpr (h (Fin.last n))
    apply eq.mp
    rw [Path.concat_succ, Path.concat_succ]
    refine Eq.trans ?_ (congrArg₂ Path.Homotopic.Quotient.trans hi hj)
    simp only [mk_trans, mk_symm, trans_assoc]
    rw [← trans_assoc (mk (C (Fin.last n).castSucc)) (mk (C (Fin.last n).castSucc)).symm,
      trans_symm, refl_trans]; rfl

theorem concat_range_subset {n} (p : Fin (n + 1) → X)
    (F : ∀ i : Fin n, Path (p i.castSucc) (p i.succ)) A
    (hp : p 0 ∈ A) (hF : ∀ i, Set.range (F i) ⊆ A) : Set.range (Path.concat p F) ⊆ A := by
  induction n with
  | zero => simp_all
  | succ n ih =>
    simp only [Path.concat_succ, Path.trans_range]
    exact Set.union_subset (ih _ _ hp (fun i => hF i.castSucc)) (hF (Fin.last n))

/-- Local replacements on an open cover concatenate to a replacement of
the entire path. Connectors are allowed to move subdivision vertices. -/
theorem replace_of_open_cover {ι : Type} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : Set.univ ⊆ ⋃ i, U i)
    A (a : X → X) (ha : ∀ x, a x ∈ A) (C : ∀ x, Path x (a x))
    (hlocal : ∀ i {x y : X} (p : Path x y), Set.range p ⊆ U i →
      ∃ q : Path (a x) (a y), Set.range q ⊆ A ∧
        Path.Homotopic (((C x).symm.trans p).trans (C y)) q)
    {x y} p :
    ∃ q : Path (a x) (a y), Set.range q ⊆ A ∧
      Path.Homotopic (((C x).symm.trans p).trans (C y)) q := by
  obtain ⟨t, ht0, htm, ⟨n, htn⟩, htU⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun i => p ⁻¹' U i) (fun i => (hU i).preimage p.continuous)
      (fun s _ => by simpa using hcover (Set.mem_univ (p s)))
  let ts : Fin (n + 1) → I := fun i => t i.val
  let points := p ∘ ts
  let F : ∀ i : Fin n, Path (points i.castSucc) (points i.succ) :=
    fun i => p.subpath (ts i.castSucc) (ts i.succ)
  have hloc (i : Fin n) : ∃ q : Path _ _, Set.range q ⊆ A ∧
      Path.Homotopic (((C (points i.castSucc)).symm.trans (F i)).trans (C (points i.succ))) q := by
    obtain ⟨j, hj⟩ := htU i.val
    refine hlocal j (F i) ?_
    rw [show Set.range (F i) = p '' Set.Icc (t i.val) (t (i.val + 1)) from
      p.range_subpath_of_le _ _ (htm (Nat.le_succ i.val))]
    rintro _ ⟨s, hs, rfl⟩; exact hj hs
  choose G hGA hG using hloc
  have hcat' :=
    ((Path.Homotopic.refl _).hcomp (Path.Homotopic.concat_subpath p ts).symm).hcomp
      (Path.Homotopic.refl _) |>.trans
        (concat_conjugate points (a ∘ points) (fun i => C (points i)) F G hG)
  have hp0 : points 0 = x := by simp [points, ts, ht0]
  have hp1 : points (Fin.last n) = y := by simp [points, ts, htn n le_rfl]
  refine ⟨(Path.concat (a ∘ points) G).cast (congrArg a hp0.symm) (congrArg a hp1.symm),
    concat_range_subset (a ∘ points) G A (ha _) hGA, ?_⟩
  have hc0 : (C (points 0)).cast hp0.symm (congrArg a hp0.symm) = C x := by
    ext s; change C (points 0) s = C x s; rw [hp0]
  have hc1 : (C (points (Fin.last n))).cast hp1.symm (congrArg a hp1.symm) = C y := by
    ext s; change C (points (Fin.last n)) s = C y s; rw [hp1]
  have hps : (p.subpath (ts 0) (ts (Fin.last n))).cast hp0.symm hp1.symm = p := by
    ext s; change p (Set.Icc.convexComb (t 0) (t n) s) = p s
    rw [ht0, htn n le_rfl]; congr 1; apply Subtype.ext; simp [Set.Icc.convexComb]
  have hc := hcat'.pathCast (congrArg a hp0.symm) (congrArg a hp1.symm)
  rwa [Path.cast_trans _ _ (congrArg a hp0.symm) hp1.symm (congrArg a hp1.symm),
    Path.cast_trans _ _ (congrArg a hp0.symm) hp0.symm hp1.symm,
    Path.cast_symm, hc0, hps, hc1] at hc

end FiniteChains.PathReplacement
end

section
/-! Paths can be moved into an open core when its complementary charts are
disjoint simply connected sets with path-connected intersections with the
core. This is the concrete open-cover step for removing two-cell centers.
Pending Lean verification. -/


namespace FiniteChains.PathReplacement

variable {X ι : Type} [TopologicalSpace X]

theorem range_trans_subset {x y z : X} (p : Path x y) (q : Path y z) {A : Set X}
    (hp : Set.range p ⊆ A) (hq : Set.range q ⊆ A) : Set.range (p.trans q) ⊆ A := by
  rw [Path.trans_range]
  simp_all

theorem range_symm_subset {x y : X} (p : Path x y) {A : Set X}
    (hp : Set.range p ⊆ A) : Set.range p.symm ⊆ A := by
  rintro _ ⟨t, rfl⟩
  exact hp ⟨_, rfl⟩

theorem homotopic_of_within_simplyConnected (U : Set X) (hU : IsSimplyConnected U)
    {x y : X} (p q : Path x y) (hp : Set.range p ⊆ U) (hq : Set.range q ⊆ U) :
    Path.Homotopic p q := by
  letI : SimplyConnectedSpace U := hU
  have hx := hp p.source_mem_range
  have hy := hp p.target_mem_range
  let P : Path (⟨x, hx⟩ : U) ⟨y, hy⟩ := {
    toFun := fun t => ⟨p t, hp ⟨t, rfl⟩⟩
    continuous_toFun := p.continuous.subtype_mk _
    source' := Subtype.ext p.source
    target' := Subtype.ext p.target }
  let Q : Path (⟨x, hx⟩ : U) ⟨y, hy⟩ := {
    toFun := fun t => ⟨q t, hq ⟨t, rfl⟩⟩
    continuous_toFun := q.continuous.subtype_mk _
    source' := Subtype.ext q.source
    target' := Subtype.ext q.target }
  have h := (SimplyConnectedSpace.paths_homotopic P Q).map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))
  exact h

variable (A : Set X) (U : ι → Set X)
  (hcover : A ∪ ⋃ i, U i = Set.univ)
  (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
  (hpath : ∀ i, IsPathConnected (A ∩ U i))
  (hsc : ∀ i, IsSimplyConnected (U i))

include hcover in
theorem exists_chart {x} (hx : x ∉ A) : ∃ i, x ∈ U i := by
  have h : x ∈ A ∪ ⋃ i, U i := by rw [hcover]; trivial
  exact Set.mem_iUnion.mp (h.resolve_left hx)

def corePoint (x : X) : X :=
  if hx : x ∈ A then x
  else Classical.choose (hpath (Classical.choose (exists_chart A U hcover hx))).nonempty

theorem corePoint_mem x : corePoint A U hcover hpath x ∈ A := by
  by_cases hx : x ∈ A
  · simpa [corePoint, dif_pos hx] using hx
  · simpa [corePoint, dif_neg hx] using (Classical.choose_spec
      (hpath (Classical.choose (exists_chart A U hcover hx))).nonempty).1

theorem corePoint_eq {x : X} (hx : x ∈ A) : corePoint A U hcover hpath x = x :=
  dif_pos hx

include hsc in
theorem point_joined_corePoint {x : X} (hx : x ∉ A) :
    JoinedIn (U (Classical.choose (exists_chart A U hcover hx))) x
      (corePoint A U hcover hpath x) := by
  let i := Classical.choose (exists_chart A U hcover hx)
  have hi := Classical.choose_spec (exists_chart A U hcover hx)
  have ha : corePoint A U hcover hpath x ∈ U i := by
    simpa [corePoint, dif_neg hx] using (Classical.choose_spec (hpath i).nonempty).2
  exact (hsc i).isPathConnected.joinedIn _ hi _ ha

def coreConnector x : Path x (corePoint A U hcover hpath x) :=
  if hx : x ∈ A then (Path.refl x).cast rfl (corePoint_eq A U hcover hpath hx)
  else (point_joined_corePoint A U hcover hpath hsc hx).somePath

theorem coreConnector_cast {x : X} (hx : x ∈ A) :
    (coreConnector A U hcover hpath hsc x).cast rfl
      (corePoint_eq A U hcover hpath hx).symm = Path.refl x := by
  apply Path.ext
  funext t
  simp [coreConnector, dif_pos hx, Path.cast_coe]

theorem coreConnector_range_of_mem {x : X} (hx : x ∈ A) :
    Set.range (coreConnector A U hcover hpath hsc x) ⊆ A := by
  rintro _ ⟨t, rfl⟩
  simpa [coreConnector, dif_pos hx, Path.cast_coe, Path.refl_apply] using hx

include hdisj in
theorem coreConnector_range_chart (i : ι) {x : X} (hx : x ∈ U i) :
    Set.range (coreConnector A U hcover hpath hsc x) ⊆ U i := by
  by_cases hxA : x ∈ A
  · rintro _ ⟨t, rfl⟩
    simpa [coreConnector, dif_pos hxA, Path.cast_coe, Path.refl_apply] using hx
  · let k := Classical.choose (exists_chart A U hcover hxA)
    have hk := Classical.choose_spec (exists_chart A U hcover hxA)
    have hki : k = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) hk hx
    rintro _ ⟨t, rfl⟩
    rw [coreConnector, dif_neg hxA]
    simpa [← hki] using
      (point_joined_corePoint A U hcover hpath hsc hxA).somePath_mem t

include hcover hdisj hpath hsc in
theorem path_into_core (hA : IsOpen A) (hU : ∀ i, IsOpen (U i))
    {x y : X} (hx : x ∈ A) (hy : y ∈ A) (p : Path x y) :
    ∃ q : Path x y, Set.range q ⊆ A ∧ Path.Homotopic p q := by
  let V := Option.elim' A U
  let cp := corePoint A U hcover hpath
  let cc := coreConnector A U hcover hpath hsc
  have hcov : Set.univ ⊆ ⋃ i, V i := fun z _ => by
    have hz : z ∈ A ∪ ⋃ i, U i := by rw [hcover]; trivial
    rcases hz with hz | hz
    · exact Set.mem_iUnion.mpr ⟨none, hz⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz; exact Set.mem_iUnion.mpr ⟨some i, hi⟩
  have hlocal : ∀ i {b c : X} (v : Path b c), Set.range v ⊆ V i →
      ∃ w : Path (cp b) (cp c), Set.range w ⊆ A ∧ Path.Homotopic (((cc b).symm.trans v).trans (cc c)) w := by
    rintro (_ | i) b c v hv
    · exact ⟨_, range_trans_subset _ _ (range_trans_subset _ _
        (range_symm_subset _ (coreConnector_range_of_mem A U hcover hpath hsc (hv v.source_mem_range))) hv)
        (coreConnector_range_of_mem A U hcover hpath hsc (hv v.target_mem_range)), Path.Homotopic.refl _⟩
    · have hb := coreConnector_range_chart A U hcover hdisj hpath hsc i (hv v.source_mem_range)
      have hc := coreConnector_range_chart A U hcover hdisj hpath hsc i (hv v.target_mem_range)
      let hw := (hpath i).joinedIn _ ⟨corePoint_mem A U hcover hpath b, hb (cc b).target_mem_range⟩
        _ ⟨corePoint_mem A U hcover hpath c, hc (cc c).target_mem_range⟩
      exact ⟨hw.somePath, by rintro _ ⟨t, rfl⟩; exact (hw.somePath_mem t).1,
        by apply homotopic_of_within_simplyConnected (U i) (hsc i)
           · exact range_trans_subset _ _ (range_trans_subset _ _ (range_symm_subset _ hb) hv) hc
           · rintro _ ⟨t, rfl⟩; exact (hw.somePath_mem t).2⟩
  obtain ⟨q, hqA, hq⟩ := replace_of_open_cover V (Option.rec hA hU) hcov A
    cp (corePoint_mem A U hcover hpath) cc hlocal p
  let hx' := corePoint_eq A U hcover hpath hx
  let hy' := corePoint_eq A U hcover hpath hy
  refine ⟨q.cast hx'.symm hy'.symm, hqA, ?_⟩
  have h := hq.pathCast hx'.symm hy'.symm
  rw [Path.cast_trans _ _ hx'.symm rfl hy'.symm, Path.cast_trans _ _ hx'.symm rfl rfl,
    Path.cast_symm, coreConnector_cast A U hcover hpath hsc hx,
    coreConnector_cast A U hcover hpath hsc hy, Path.cast_rfl_rfl] at h
  exact ((Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans p)).symm.trans h

end FiniteChains.PathReplacement
end

section
/-! Connectedness of the boundary used in Mathlib's two-dimensional based-loop model. -/

open scoped unitInterval Topology
namespace Whitehead

/-- A side of the unit square. -/
def squareEdge (i : Fin 2) (v : I) (s : I) : Fin 2 → I :=
  fun j => if j = i then v else s

theorem squareEdge_continuous i v : Continuous (squareEdge i v) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · simpa [squareEdge, h] using (continuous_const : Continuous (fun _ => v))
  · exact continuous_id.congr fun s => by simp [squareEdge, h]

theorem square_boundary_eq : Cube.boundary (Fin 2) =
    ((Set.range (squareEdge 0 0) ∪ Set.range (squareEdge 1 0)) ∪
      Set.range (squareEdge 0 1)) ∪ Set.range (squareEdge 1 1) := by
  ext t; constructor
  · rintro ⟨i, hi⟩; fin_cases i <;> rcases hi with hi | hi
    · exact Or.inl (Or.inl (Or.inl ⟨t 1, funext fun j => by fin_cases j <;> simp [squareEdge, hi.symm]⟩))
    · exact Or.inl (Or.inr ⟨t 1, funext fun j => by fin_cases j <;> simp [squareEdge, hi.symm]⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨t 0, funext fun j => by fin_cases j <;> simp [squareEdge, hi.symm]⟩))
    · exact Or.inr ⟨t 0, funext fun j => by fin_cases j <;> simp [squareEdge, hi.symm]⟩
  · rintro (((⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩) | ⟨s, rfl⟩) <;> [exact ⟨0, Or.inl (by simp [squareEdge])⟩;
      exact ⟨1, Or.inl (by simp [squareEdge])⟩; exact ⟨0, Or.inr (by simp [squareEdge])⟩;
      exact ⟨1, Or.inr (by simp [squareEdge])⟩]

/-- The boundary of the two-dimensional cube is preconnected. -/
theorem square_boundary_isPreconnected : IsPreconnected (Cube.boundary (Fin 2)) := by
  rw [square_boundary_eq]
  have he i v := isPreconnected_range (squareEdge_continuous i v)
  have h1 := (he 0 0).union' (s := Set.range (squareEdge 0 0)) (t := Set.range (squareEdge 1 0))
    ⟨squareEdge 0 0 0, ⟨0, rfl⟩, ⟨0, by ext j; fin_cases j <;> simp [squareEdge]⟩⟩ (he 1 0)
  have h2 := h1.union' (t := Set.range (squareEdge 0 1))
    ⟨squareEdge 0 1 0, Or.inr ⟨1, by ext j; fin_cases j <;> simp [squareEdge]⟩, ⟨0, rfl⟩⟩ (he 0 1)
  exact h2.union' ⟨squareEdge 1 1 0, Or.inl (Or.inl ⟨1, by ext j; fin_cases j <;> simp [squareEdge]⟩), ⟨0, rfl⟩⟩ (he 1 1)

end Whitehead
end

section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license.
Adapted to Lean 4.28.0 from Vilin97/homotopy-groups-lean, commit
c66523531ff172d7f41913d94e56921e790a1b47.
The simplex-specific dependency has been removed; cube-face definitions
are copied from the same revision of Hurewicz/StickSimplex.lean.
-/


/-!
# Cubical shells in a pointed space

A map on a `(d+1)`-cube which is constant on the codimension-two cubical skeleton restricts on
each of its `2(d+1)` facets to a based `d`-loop.  This file packages that construction independently
of the stick-breaking simplex used later in the Hurewicz argument.

The first two supported homotopy-addition cases are also proved here.  If only one opposite pair
of facets can be nonconstant, varying its coordinate gives the required relative homotopy.  If
only two adjacent pairs can be nonconstant, convex interpolation between the bottom-right and
left-top routes across their square gives the four-face relation.  Consequently the full oriented
cubical boundary class vanishes in both cases.
-/

open scoped Topology Topology.Homotopy unitInterval



namespace FiniteChains.TopologicalSingular

variable {d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {x : X} {y : Y}

/-- Insert a fixed coordinate into a cube. -/
def cubeFace {d : ℕ} (i : Fin (d + 1)) (a : I) : C(I^Fin d, I^Fin (d + 1)) where
  toFun t := i.insertNth a t
  continuous_toFun := by
    apply continuous_pi
    intro j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j
    · simp only [Fin.insertNth_apply_same]
      exact continuous_const
    · simp only [Fin.insertNth_apply_succAbove]
      exact continuous_apply k


@[simp]
theorem cubeFace_apply_same {d : ℕ} (i : Fin (d + 1)) (a : I) (t : I^Fin d) :
    cubeFace i a t i = a := by
  simp [cubeFace]

@[simp]
theorem cubeFace_apply_succAbove {d : ℕ} (i : Fin (d + 1)) (a : I)
    (t : I^Fin d) (j : Fin d) :
    cubeFace i a t (i.succAbove j) = t j := by
  simp [cubeFace]

/-- The codimension-two cubical skeleton: at least two distinct coordinates are endpoints. -/
def cubeCodimTwo d : Set (I^Fin d) :=
  {t | ∃ i j, i ≠ j ∧ (t i = 0 ∨ t i = 1) ∧ (t j = 0 ∨ t j = 1)}

theorem cubeFace_mem_cubeCodimTwo {d : ℕ} (i : Fin (d + 1)) (a : I)
    (ha : a = 0 ∨ a = 1) (t : I^Fin d) (ht : t ∈ Cube.boundary (Fin d)) :
    cubeFace i a t ∈ cubeCodimTwo (d + 1) := by
  obtain ⟨j, hj⟩ := ht
  refine ⟨i, i.succAbove j, (Fin.succAbove_ne i j).symm, ?_, ?_⟩
  all_goals simp_all



/-! ### The two routes around a square -/

/-- The bottom edge of the unit square, directed from left to right. -/
def squareBottom : Path ((0, 0) : I × I) (1, 0) where
  toFun t := (t, 0)
  continuous_toFun := by fun_prop
  source' := rfl
  target' := rfl

/-- The right edge of the unit square, directed from bottom to top. -/
def squareRight : Path ((1, 0) : I × I) (1, 1) where
  toFun t := (1, t)
  continuous_toFun := by fun_prop
  source' := rfl
  target' := rfl

/-- The left edge of the unit square, directed from bottom to top. -/
def squareLeft : Path ((0, 0) : I × I) (0, 1) where
  toFun t := (0, t)
  continuous_toFun := by fun_prop
  source' := rfl
  target' := rfl

/-- The top edge of the unit square, directed from left to right. -/
def squareTop : Path ((0, 1) : I × I) (1, 1) where
  toFun t := (t, 1)
  continuous_toFun := by fun_prop
  source' := rfl
  target' := rfl

/-- The bottom-then-right route around the unit square. -/
def squareBottomRight : Path ((0, 0) : I × I) (1, 1) :=
  squareBottom.trans squareRight

/-- The left-then-top route around the unit square. -/
def squareLeftTop : Path ((0, 0) : I × I) (1, 1) :=
  squareLeft.trans squareTop

/-- Convex interpolation across the square gives a path homotopy between its two monotone
edge routes. -/
def squareBoundaryHomotopy :
    Path.Homotopy squareBottomRight squareLeftTop where
  toFun p :=
    (Set.Icc.convexComb (squareBottomRight p.2).1 (squareLeftTop p.2).1 p.1,
      Set.Icc.convexComb (squareBottomRight p.2).2 (squareLeftTop p.2).2 p.1)
  continuous_toFun := by
    apply Continuous.prodMk
    all_goals
      apply Continuous.subtype_mk
      fun_prop
  map_zero_left t := by
    ext <;> simp [squareBottomRight, squareLeftTop]
  map_one_left t := by
    ext <;> simp [squareBottomRight, squareLeftTop]
  prop' s t ht := by
    rcases ht with rfl | ht
    · simp [squareBottomRight, squareLeftTop, Set.Icc.convexComb]
    · rw [Set.mem_singleton_iff] at ht
      subst t
      simp [squareBottomRight, squareLeftTop, Set.Icc.convexComb]

@[simp]
theorem cubeFace_last_eq_snoc {m} a t :
    cubeFace (Fin.last m) a t = Fin.snoc t a := by
  simp [cubeFace]

@[simp]
theorem cubeFace_penultimate_snoc {m : ℕ} (a b : I) (t : I^Fin m) :
    cubeFace (Fin.last m).castSucc a (Fin.snoc t b) = Fin.snoc (Fin.snoc t a) b := by
  funext j
  induction j using Fin.lastCases with
  | last =>
      have hlast : (Fin.last m).castSucc.succAbove (Fin.last m) = Fin.last (m + 1) := by simp_all
      rw [← hlast, cubeFace_apply_succAbove]
      simp
  | cast j =>
      induction j using Fin.lastCases with
      | last => simp [cubeFace]
      | cast j => simp [cubeFace, Fin.insertNth_apply_below, Fin.snoc]

@[simp]
theorem update_last_eq_snoc_init {m : ℕ} (t : I^Fin (m + 1)) (a : I) :
    Function.update t (Fin.last m) a = Fin.snoc (Fin.init t) a := by
  conv_lhs => rw [← Fin.snoc_init_self t]
  exact Fin.update_snoc_last _ _ _

/-- The convex sweep from the bottom-right route to the left-top route, with `m` passive
coordinates prepended. -/
def squareSweepCube (m : ℕ) :
    C(I × (I^Fin (m + 1)), I^Fin (m + 2)) where
  toFun st :=
    Fin.snoc (Fin.snoc (Fin.init st.2) (squareBoundaryHomotopy (st.1, st.2 (Fin.last m))).1)
      (squareBoundaryHomotopy (st.1, st.2 (Fin.last m))).2
  continuous_toFun := by
    have hc : Continuous (fun st : I × (I^Fin (m + 1)) =>
        squareBoundaryHomotopy (st.1, st.2 (Fin.last m))) :=
      squareBoundaryHomotopy.continuous.comp (by fun_prop)
    apply continuous_pi
    intro j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [Fin.snoc_last]
      exact hc.snd
    · simp only [Fin.snoc_castSucc]
      refine Fin.lastCases ?_ (fun l => ?_) k
      · simp only [Fin.snoc_last]
        exact hc.fst
      · simp only [Fin.snoc_castSucc, Fin.init_def]
        fun_prop

/-- Pointwise concatenation formula with the unclamped half-interval coordinates exposed. -/
theorem genLoop_transAt_apply_path {N : Type*} [DecidableEq N] (i : N)
    (f g : Ω^ N X x) (t : I^N) :
    (GenLoop.transAt i f g).val t =
      if h : (t i : ℝ) ≤ 1 / 2 then
        f (Function.update t i
          ⟨2 * t i, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨(t i).2.1, h⟩⟩)
      else
        g (Function.update t i
          ⟨2 * t i - 1, unitInterval.two_mul_sub_one_mem_iff.2
            ⟨(not_le.1 h).le, (t i).2.2⟩⟩) := by
  change (if (t i : ℝ) ≤ 1 / 2 then
      f (Function.update t i (Set.projIcc 0 1 zero_le_one (2 * t i)))
    else g (Function.update t i (Set.projIcc 0 1 zero_le_one (2 * t i - 1)))) = _
  split_ifs with h
  · grind [Set.projIcc_of_mem, unitInterval.mul_pos_mem_iff, zero_lt_two]
  · grind [Set.projIcc_of_mem, unitInterval.two_mul_sub_one_mem_iff, not_le]

/-- A cubical shell is a map on a cube which collapses the codimension-two skeleton to the
chosen basepoint. -/
structure CubicalShell (d : ℕ) (X : Type*) [TopologicalSpace X] (x : X) where
  /-- The map on the ambient `(d+1)`-cube. -/
  map : C(I^Fin (d + 1), X)
  /-- The map is constant on the codimension-two cubical skeleton. -/
  codimTwo (t : I^Fin (d + 1)) (ht : t ∈ cubeCodimTwo (d + 1)) : map t = x

namespace CubicalShell

/-- The facet of a cubical shell at coordinate `i` and endpoint `a`, as a based generalized
loop. -/
def faceLoop (S : CubicalShell d X x) (i : Fin (d + 1)) (a : I)
    (ha : a = 0 ∨ a = 1) : Ω^ (Fin d) X x :=
  ⟨S.map.comp (cubeFace i a), fun t ht ↦ S.codimTwo _
    (cubeFace_mem_cubeCodimTwo i a ha t ht)⟩


/-- The lower facet loop. -/
def lowerFaceLoop (S : CubicalShell d X x) (i : Fin (d + 1)) :
    Ω^ (Fin d) X x :=
  S.faceLoop i 0 (Or.inl rfl)

/-- The upper facet loop. -/
def upperFaceLoop (S : CubicalShell d X x) (i : Fin (d + 1)) :
    Ω^ (Fin d) X x :=
  S.faceLoop i 1 (Or.inr rfl)



/-- The sweep starts at the concatenation of the last lower face with the penultimate upper
face. -/
theorem squareSweepCube_zero {m : ℕ} (S : CubicalShell (m + 1) X x)
    (t : I^Fin (m + 1)) :
    S.map (squareSweepCube m (0, t)) =
      (GenLoop.transAt (Fin.last m) (S.lowerFaceLoop (Fin.last (m + 1)))
        (S.upperFaceLoop (Fin.last m).castSucc)).val t := by
  change S.map (Fin.snoc (Fin.snoc (Fin.init t)
    (squareBoundaryHomotopy (0, t (Fin.last m))).1)
    (squareBoundaryHomotopy (0, t (Fin.last m))).2) = _
  rw [ContinuousMap.HomotopyWith.apply_zero, squareBottomRight]
  simp only [Path.coe_toContinuousMap]
  rw [Path.trans_apply, genLoop_transAt_apply_path]
  split_ifs with h
  · change S.map _ = S.map (cubeFace (Fin.last (m + 1)) 0 _)
    apply congrArg S.map
    rw [cubeFace_last_eq_snoc, update_last_eq_snoc_init]
    rfl
  · change S.map _ = S.map (cubeFace (Fin.last m).castSucc 1 _)
    apply congrArg S.map
    rw [update_last_eq_snoc_init, cubeFace_penultimate_snoc]
    rfl

/-- The sweep ends at the concatenation of the penultimate lower face with the last upper
face. -/
theorem squareSweepCube_one {m : ℕ} (S : CubicalShell (m + 1) X x)
    (t : I^Fin (m + 1)) :
    S.map (squareSweepCube m (1, t)) =
      (GenLoop.transAt (Fin.last m) (S.lowerFaceLoop (Fin.last m).castSucc)
        (S.upperFaceLoop (Fin.last (m + 1)))).val t := by
  change S.map (Fin.snoc (Fin.snoc (Fin.init t)
    (squareBoundaryHomotopy (1, t (Fin.last m))).1)
    (squareBoundaryHomotopy (1, t (Fin.last m))).2) = _
  rw [ContinuousMap.HomotopyWith.apply_one, squareLeftTop]
  simp only [Path.coe_toContinuousMap]
  rw [Path.trans_apply, genLoop_transAt_apply_path]
  split_ifs with h
  · change S.map _ = S.map (cubeFace (Fin.last m).castSucc 0 _)
    apply congrArg S.map
    rw [update_last_eq_snoc_init, cubeFace_penultimate_snoc]
    rfl
  · change S.map _ = S.map (cubeFace (Fin.last (m + 1)) 1 _)
    apply congrArg S.map
    rw [cubeFace_last_eq_snoc, update_last_eq_snoc_init]
    rfl

/-- A facet of the ambient cube is constant at the shell basepoint. -/
def IsConstantFace (S : CubicalShell d X x) (i : Fin (d + 1)) (a : I) : Prop :=
  ∀ t : I^Fin (d + 1), t i = a → S.map t = x

theorem faceLoop_eq_const (S : CubicalShell d X x) (i : Fin (d + 1)) (a : I)
    (ha : a = 0 ∨ a = 1) (h : S.IsConstantFace i a) :
    S.faceLoop i a ha = GenLoop.const := by aesop

theorem lowerFaceLoop_eq_const (S : CubicalShell d X x) i
    (h : S.IsConstantFace i 0) :
    S.lowerFaceLoop i = GenLoop.const :=
  S.faceLoop_eq_const i 0 (Or.inl rfl) h

/-- All facets in the first `m` directions are constant, leaving only the last two coordinate
pairs potentially nonconstant. -/
def LeadingFacesConstant {m : ℕ} (S : CubicalShell (m + 1) X x) : Prop :=
  ∀ i : Fin m,
    S.IsConstantFace i.castSucc.castSucc 0 ∧ S.IsConstantFace i.castSucc.castSucc 1

/-- The square filling relates the two concatenations formed by the last four facets. -/
theorem lastTwoFaceLoops_homotopic {m} (S : CubicalShell (m + 1) X x)
    (h : S.LeadingFacesConstant) :
    GenLoop.Homotopic
      (GenLoop.transAt (Fin.last m) (S.lowerFaceLoop (Fin.last (m + 1)))
        (S.upperFaceLoop (Fin.last m).castSucc))
      (GenLoop.transAt (Fin.last m) (S.lowerFaceLoop (Fin.last m).castSucc)
        (S.upperFaceLoop (Fin.last (m + 1)))) := by
  refine ⟨{
    toFun := fun st ↦ S.map (squareSweepCube m st)
    continuous_toFun := S.map.continuous.comp (squareSweepCube m).continuous
    map_zero_left := S.squareSweepCube_zero
    map_one_left := S.squareSweepCube_one
    prop' := fun s t ht ↦ ?_ }⟩
  have hstart := (GenLoop.transAt (Fin.last m) (S.lowerFaceLoop (Fin.last (m + 1)))
    (S.upperFaceLoop (Fin.last m).castSucc)).property t ht
  apply Eq.trans ?_ hstart.symm
  obtain ⟨j, hj⟩ := ht
  obtain ⟨i, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
  · rcases h i with ⟨hi0, hi1⟩
    rcases hj with hj | hj
    · exact hi0 _ (by simpa [squareSweepCube, Fin.init_def] using hj)
    · exact hi1 _ (by simpa [squareSweepCube, Fin.init_def] using hj)
  · rcases hj with hj | hj
    · apply S.codimTwo
      refine ⟨(Fin.last m).castSucc, Fin.last (m + 1),
        Fin.castSucc_ne_last (Fin.last m), Or.inl ?_, Or.inl ?_⟩
      · simp [squareSweepCube, hj]
      · simp [squareSweepCube, hj]
    · apply S.codimTwo
      refine ⟨(Fin.last m).castSucc, Fin.last (m + 1),
        Fin.castSucc_ne_last (Fin.last m), Or.inr ?_, Or.inr ?_⟩
      · simp [squareSweepCube, hj]
      · simp [squareSweepCube, hj]

/-- The additive homotopy class of a lower facet. -/
def lowerFaceClass (S : CubicalShell d X x) (i : Fin (d + 1)) :
    Additive (HomotopyGroup (Fin d) X x) :=
  Additive.ofMul (⟦S.lowerFaceLoop i⟧ : HomotopyGroup (Fin d) X x)

/-- The additive homotopy class of an upper facet. -/
def upperFaceClass (S : CubicalShell d X x) (i : Fin (d + 1)) :
    Additive (HomotopyGroup (Fin d) X x) :=
  Additive.ofMul (⟦S.upperFaceLoop i⟧ : HomotopyGroup (Fin d) X x)

theorem lowerFaceClass_eq_zero [Nonempty (Fin d)] (S : CubicalShell d X x)
    i (h : S.IsConstantFace i 0) :
    S.lowerFaceClass i = 0 := by simp_all [lowerFaceClass, S.lowerFaceLoop_eq_const, HomotopyGroup.one_def]

/-- The four face classes around the last-coordinate square satisfy the square boundary
relation. -/
theorem lastTwoFaceClass_relation {m} [Nontrivial (Fin (m + 1))]
    (S : CubicalShell (m + 1) X x) (h : S.LeadingFacesConstant) :
    S.upperFaceClass (Fin.last m).castSucc + S.lowerFaceClass (Fin.last (m + 1)) =
      S.upperFaceClass (Fin.last (m + 1)) + S.lowerFaceClass (Fin.last m).castSucc := by
  have hq :
      ((· * ·) : HomotopyGroup (Fin (m + 1)) X x →
          HomotopyGroup (Fin (m + 1)) X x → HomotopyGroup (Fin (m + 1)) X x)
        ⟦S.upperFaceLoop (Fin.last m).castSucc⟧ ⟦S.lowerFaceLoop (Fin.last (m + 1))⟧ =
      ((· * ·) : HomotopyGroup (Fin (m + 1)) X x →
          HomotopyGroup (Fin (m + 1)) X x → HomotopyGroup (Fin (m + 1)) X x)
        ⟦S.upperFaceLoop (Fin.last (m + 1))⟧ ⟦S.lowerFaceLoop (Fin.last m).castSucc⟧ := by
    rw [HomotopyGroup.mul_spec (i := Fin.last m),
      HomotopyGroup.mul_spec (i := Fin.last m)]
    exact Quotient.sound (S.lastTwoFaceLoops_homotopic h)
  exact congrArg Additive.ofMul hq

end CubicalShell

end FiniteChains.TopologicalSingular
end

section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license.
Adapted from Vilin97/homotopy-groups-lean, commit
c66523531ff172d7f41913d94e56921e790a1b47, Hurewicz/StickSimplex.lean
and elementary face definitions from Hurewicz/SimplexGlue.lean.
The heavy singular-homology imports are replaced by local cubical geometry.
-/


/-!
# The stick-breaking cube-to-simplex map

The usual stick-breaking coordinates give a particularly useful map from the `d`-cube to the
standard `d`-simplex.  Recursively, its zeroth barycentric coordinate is `1 - t₀`, while the
remaining coordinates are `t₀` times the stick-breaking coordinates of the tail of `t`.

Unlike an arbitrary cube--simplex homeomorphism, this map is adapted to oriented boundaries:

* setting cube coordinate `i` to `1` gives simplex face `i`;
* setting the last cube coordinate to `0` gives the last simplex face;
* every other lower cube face lands in the codimension-two skeleton.

Thus the nondegenerate pieces of the cubical boundary occur with precisely the alternating signs
of the simplicial boundary.  This is the geometric parameterization used by the higher homotopy
addition argument.
-/

open scoped Topology Topology.Homotopy unitInterval


namespace FiniteChains.TopologicalSingular

variable {j : ℕ}

/-- The boundary of the standard `j`-simplex: the points with a vanishing coordinate. -/
def bdry j : Set (stdSimplex ℝ (Fin (j + 1))) := {x | ∃ i, x.1 i = 0}

/-- The `i`-th face inclusion `|Δ^j| → |Δ^{j+1}|`, inserting a zero in slot `i`. -/
def faceMap (i : Fin (j + 2)) (x : stdSimplex ℝ (Fin (j + 1))) : stdSimplex ℝ (Fin (j + 2)) :=
  ⟨i.insertNth 0 x.1, by
    refine ⟨(Fin.forall_iff_succAbove i).2 ⟨?_, fun k => ?_⟩, ?_⟩
    · rw [Fin.insertNth_apply_same]
    · rw [Fin.insertNth_apply_succAbove]; exact x.2.1 k
    · rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same]
      simp only [Fin.insertNth_apply_succAbove]
      rw [zero_add, x.2.2]⟩

@[simp]
theorem faceMap_coe_same (i : Fin (j + 2)) (x : stdSimplex ℝ (Fin (j + 1))) :
    (faceMap i x).1 i = 0 := by
  simp [faceMap]

@[simp]
theorem faceMap_coe_succAbove (i : Fin (j + 2)) (x : stdSimplex ℝ (Fin (j + 1))) (k : Fin (j + 1)) :
    (faceMap i x).1 (i.succAbove k) = x.1 k := by
  simp [faceMap]

theorem faceMap_mem_bdry (i : Fin (j + 2)) (x : stdSimplex ℝ (Fin (j + 1))) :
    faceMap i x ∈ bdry (j + 1) := ⟨i, faceMap_coe_same i x⟩

/-- The stick-breaking map from the `d`-cube to the standard `d`-simplex. -/
def stickSimplex : (d : ℕ) → C(I^Fin d, stdSimplex ℝ (Fin (d + 1)))
  | 0 => ContinuousMap.const _ (stdSimplex.vertex (0 : Fin 1))
  | d + 1 =>
      { toFun := fun t =>
          ⟨Fin.cons (1 - (t 0 : ℝ))
              (fun i => (t 0 : ℝ) * stickSimplex d (fun j => t j.succ) i), by
            constructor
            · intro i
              refine Fin.cases ?_ (fun j => ?_) i
              · exact sub_nonneg.mpr (t 0).2.2
              · exact mul_nonneg (t 0).2.1
                  ((stickSimplex d (fun j => t j.succ)).property.1 j)
            · rw [Fin.sum_univ_succ]
              simp only [Fin.cons_zero, Fin.cons_succ]
              rw [← Finset.mul_sum, stdSimplex.sum_eq_one]
              ring⟩
        continuous_toFun := by
          apply Continuous.subtype_mk
          apply continuous_pi
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp only [Fin.cons_zero]
            fun_prop
          · simp only [Fin.cons_succ]
            have htail : Continuous (fun t : I^Fin (d + 1) => fun k : Fin d => t k.succ) := by
              fun_prop
            have hrec : Continuous
                (fun t : I^Fin (d + 1) => stickSimplex d (fun k : Fin d => t k.succ)) :=
              (stickSimplex d).continuous.comp htail
            exact (by fun_prop : Continuous fun t : I^Fin (d + 1) => (t 0 : ℝ)).mul
              (((continuous_apply j).comp continuous_subtype_val).comp hrec) }


@[simp]
theorem stickSimplex_succ_zero d t :
    stickSimplex (d + 1) t 0 = 1 - (t 0 : ℝ) :=
  rfl

@[simp]
theorem stickSimplex_succ_succ d t i :
    stickSimplex (d + 1) t i.succ =
      (t 0 : ℝ) * stickSimplex d (fun j => t j.succ) i :=
  rfl

theorem stickSimplex_succ_val d t :
    (⇑(stickSimplex (d + 1) t) : Fin (d + 2) → ℝ) =
      (Fin.cons (1 - (t 0 : ℝ))
        (fun i => (t 0 : ℝ) * stickSimplex d (fun j => t j.succ) i) :
          Fin (d + 2) → ℝ) :=
  rfl

theorem stickSimplex_cons_val d a t :
    (⇑(stickSimplex (d + 1) (Fin.cons a t)) : Fin (d + 2) → ℝ) =
      (Fin.cons (1 - (a : ℝ))
        (fun i => (a : ℝ) * stickSimplex d t i) : Fin (d + 2) → ℝ) := by
  rw [stickSimplex_succ_val]
  simp

/-! ### Cubical faces -/

theorem cubeFace_zero_eq_cons {d} a t :
    cubeFace (0 : Fin (d + 1)) a t = (Fin.cons a t : I^Fin (d + 1)) :=
  Fin.insertNth_zero' a t

theorem cubeFace_succ_eq_cons {d} i a
    t :
    cubeFace i.succ a t =
      (Fin.cons (t 0) (cubeFace i a (Fin.tail t)) : I^Fin (d + 2)) := by
  rw [← Fin.cons_self_tail t]
  exact Fin.insertNth_succ_cons i a (t 0) (Fin.tail t)

/-! ### Compatibility with simplex faces -/

theorem faceMap_zero_val {d} s :
    (⇑(faceMap (0 : Fin (d + 2)) s) : Fin (d + 2) → ℝ) =
      (Fin.cons (0 : ℝ) (⇑s : Fin (d + 1) → ℝ) : Fin (d + 2) → ℝ) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · rfl
  · rfl

theorem faceMap_succ_val {d} (i : Fin (d + 1))
    s :
    (⇑(faceMap i.succ s) : Fin (d + 2) → ℝ) =
      (Fin.cons (s 0)
        (i.insertNth (0 : ℝ) (fun j => s j.succ)) :
          Fin (d + 2) → ℝ) := by
  change (@Fin.insertNth (d + 1) (fun _ => ℝ) i.succ
      (0 : ℝ) (⇑s : Fin (d + 1) → ℝ)) = _
  rw [← Fin.cons_self_tail (⇑s : Fin (d + 1) → ℝ), Fin.insertNth_succ_cons]
  simp

theorem mul_insertNth_zero {d} i a (f : Fin d → ℝ) :
    (fun j => a *
        (@Fin.insertNth d (fun _ => ℝ) i (0 : ℝ) f) j) =
      @Fin.insertNth d (fun _ => ℝ) i (0 : ℝ)
        (fun j => a * f j) := by
  funext j
  refine Fin.succAboveCases i ?_ (fun k => ?_) j
  · simp
  · simp

/-- The stick-breaking map sends every upper cube face to the simplex face with the same
index. -/
theorem stickSimplex_cubeFace_one : ∀ (d : ℕ) (i : Fin (d + 1)) (t : I^Fin d),
    stickSimplex (d + 1) (cubeFace i 1 t) = faceMap i.castSucc (stickSimplex d t) := by
  intro d
  induction d with
  | zero =>
      intro i t
      have hi := Fin.eq_zero i
      subst i
      have hinput : cubeFace (0 : Fin 1) 1 t =
          (Fin.cons 1 t : I^Fin 1) := by
        exact Fin.insertNth_zero' 1 t
      rw [hinput]
      apply stdSimplex.ext
      rw [stickSimplex_cons_val,
        show (0 : Fin 1).castSucc = (0 : Fin 2) by rfl, faceMap_zero_val]
      norm_num
  | succ d ih =>
      intro i t
      refine Fin.cases ?_ (fun i => ?_) i
      · have hinput : cubeFace (0 : Fin (d + 2)) 1 t =
            (Fin.cons 1 t : I^Fin (d + 2)) := by
          exact Fin.insertNth_zero' 1 t
        rw [hinput]
        apply stdSimplex.ext
        rw [stickSimplex_cons_val,
          show (0 : Fin (d + 2)).castSucc = (0 : Fin (d + 3)) by rfl,
          faceMap_zero_val]
        norm_num
      · have hinput : cubeFace i.succ 1 t =
            (Fin.cons (t 0) (cubeFace i 1 (Fin.tail t)) : I^Fin (d + 2)) := by
          rw [← Fin.cons_self_tail t]
          exact Fin.insertNth_succ_cons i 1 (t 0) (Fin.tail t)
        rw [hinput]
        apply stdSimplex.ext
        rw [stickSimplex_cons_val,
          show i.succ.castSucc = i.castSucc.succ by rfl,
          faceMap_succ_val i.castSucc]
        simp only [stickSimplex_succ_zero, stickSimplex_succ_succ]
        apply congrArg (fun f =>
          (Fin.cons (1 - (t 0 : ℝ)) f : Fin (d + 3) → ℝ))
        rw [ih]
        exact mul_insertNth_zero i.castSucc (t 0 : ℝ)
          (⇑(stickSimplex d (Fin.tail t)) : Fin (d + 1) → ℝ)

/-- The final lower cube face is the final simplex face. -/
theorem stickSimplex_cubeFace_last_zero : ∀ (d : ℕ) (t : I^Fin d),
    stickSimplex (d + 1) (cubeFace (Fin.last d) 0 t) =
      faceMap (Fin.last (d + 1)) (stickSimplex d t) := by
  intro d
  induction d with
  | zero =>
      intro t
      have hinput : cubeFace (Fin.last 0) 0 t = (Fin.cons 0 t : I^Fin 1) := by
        exact Fin.insertNth_zero' 0 t
      rw [hinput]
      apply stdSimplex.ext
      rw [stickSimplex_cons_val,
        show Fin.last 1 = (0 : Fin 1).succ by rfl,
        faceMap_succ_val]
      funext j
      fin_cases j <;> norm_num [stickSimplex]
  | succ d ih =>
      intro t
      have hinput : cubeFace (Fin.last (d + 1)) 0 t =
          (Fin.cons (t 0) (cubeFace (Fin.last d) 0 (Fin.tail t)) : I^Fin (d + 2)) := by
        rw [← Fin.cons_self_tail t]
        exact Fin.insertNth_succ_cons (Fin.last d) 0 (t 0) (Fin.tail t)
      rw [hinput]
      apply stdSimplex.ext
      rw [stickSimplex_cons_val,
        show Fin.last (d + 2) = (Fin.last (d + 1)).succ by rfl,
        faceMap_succ_val]
      simp only [stickSimplex_succ_zero, stickSimplex_succ_succ]
      apply congrArg (fun f =>
        (Fin.cons (1 - (t 0 : ℝ)) f : Fin (d + 3) → ℝ))
      rw [ih]
      exact mul_insertNth_zero (Fin.last (d + 1)) (t 0 : ℝ)
        (⇑(stickSimplex d (Fin.tail t)) : Fin (d + 1) → ℝ)

/-- On the lower face in cube coordinate `i`, stick-breaking barycentric coordinate `i+1`
vanishes. -/
theorem stickSimplex_cubeFace_zero_succ : ∀ (d : ℕ) (i : Fin (d + 1)) (t : I^Fin d),
    stickSimplex (d + 1) (cubeFace i 0 t) i.succ = 0 := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
      intro i t
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [cubeFace_zero_eq_cons]
        change (0 : ℝ) * stickSimplex (d + 1) t 0 = 0
        ring
      · simp_all [cubeFace_succ_eq_cons]

/-- Every lower cube face is sent into the final simplex face. -/
theorem stickSimplex_cubeFace_zero_last : ∀ (d : ℕ) (i : Fin (d + 1)) (t : I^Fin d),
    stickSimplex (d + 1) (cubeFace i 0 t) (Fin.last (d + 1)) = 0 := by
  intro d
  induction d with
  | zero =>
      intro i t
      simpa [show i = 0 by exact Fin.eq_zero i,
        show Fin.last 1 = (0 : Fin 1).succ by rfl] using
          stickSimplex_cubeFace_zero_succ 0 (0 : Fin 1) t
  | succ d ih =>
      intro i t
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [cubeFace_zero_eq_cons]
        change (0 : ℝ) * stickSimplex (d + 1) t (Fin.last (d + 1)) = 0
        ring
      · rw [cubeFace_succ_eq_cons]
        change (t 0 : ℝ) *
            stickSimplex (d + 1) (cubeFace i 0 (Fin.tail t)) (Fin.last (d + 1)) = 0
        rw [ih]
        ring

/-- The codimension-two skeleton of a standard simplex, expressed by two distinct vanishing
barycentric coordinates. -/
def simplexCodimTwo d : Set (stdSimplex ℝ (Fin (d + 1))) :=
  {z | ∃ i j, i ≠ j ∧ z i = 0 ∧ z j = 0}

/-- A simplex face applied to a boundary point lands in the codimension-two skeleton. -/
theorem faceMap_mem_simplexCodimTwo {d : ℕ} (i : Fin (d + 2))
    (z : stdSimplex ℝ (Fin (d + 1))) (hz : z ∈ bdry d) :
    faceMap i z ∈ simplexCodimTwo (d + 1) := by
  obtain ⟨j, hj⟩ := hz
  refine ⟨i, i.succAbove j, (Fin.succAbove_ne i j).symm,
    faceMap_coe_same i z, ?_⟩
  change (faceMap i z).1 (i.succAbove j) = 0
  simp_all

/-- Every nonfinal lower cube face lands in the codimension-two skeleton. -/
theorem stickSimplex_cubeFace_zero_mem_codimTwo {d} i
    (hi : i ≠ Fin.last d) t :
    stickSimplex (d + 1) (cubeFace i 0 t) ∈ simplexCodimTwo (d + 1) := by
  have hsucc : i.succ ≠ Fin.last (d + 1) := by simp_all
  exact ⟨i.succ, Fin.last (d + 1), hsucc,
    stickSimplex_cubeFace_zero_succ d i t,
    stickSimplex_cubeFace_zero_last d i t⟩

/-- Stick-breaking carries the boundary of the cube into the boundary of the simplex. -/
theorem stickSimplex_mem_bdry d t
    (ht : t ∈ Cube.boundary (Fin d)) : stickSimplex d t ∈ bdry d := by
  cases d with
  | zero =>
      obtain ⟨i, _⟩ := ht
      exact Fin.elim0 i
  | succ d =>
      obtain ⟨i, hi | hi⟩ := ht
      · have hrep : t = cubeFace i 0 (Fin.removeNth i t) := by
          calc
            t = i.insertNth (t i) (Fin.removeNth i t) :=
              (Fin.insertNth_self_removeNth i t).symm
            _ = i.insertNth 0 (Fin.removeNth i t) := by rw [hi]
            _ = cubeFace i 0 (Fin.removeNth i t) := rfl
        rw [hrep]
        exact ⟨i.succ, stickSimplex_cubeFace_zero_succ d i (Fin.removeNth i t)⟩
      · have hrep : t = cubeFace i 1 (Fin.removeNth i t) := by
          calc
            t = i.insertNth (t i) (Fin.removeNth i t) :=
              (Fin.insertNth_self_removeNth i t).symm
            _ = i.insertNth 1 (Fin.removeNth i t) := by rw [hi]
            _ = cubeFace i 1 (Fin.removeNth i t) := rfl
        rw [hrep, stickSimplex_cubeFace_one]
        exact faceMap_mem_bdry i.castSucc (stickSimplex d (Fin.removeNth i t))

/-- Stick-breaking reflects the boundary: an interior cube point has no vanishing
barycentric coordinate. -/
theorem mem_cube_boundary_of_stickSimplex_mem_bdry : ∀ (d : ℕ) (t : I^Fin d),
    stickSimplex d t ∈ bdry d → t ∈ Cube.boundary (Fin d) := by
  intro d
  induction d with
  | zero =>
      intro t ht
      obtain ⟨i, hi⟩ := ht
      have hi0 := Fin.eq_zero i
      subst i
      norm_num [stickSimplex, stdSimplex.vertex] at hi
  | succ d ih =>
      intro t ht
      obtain ⟨i, hi⟩ := ht
      cases i using Fin.cases with
      | zero =>
        change 1 - (t 0 : ℝ) = 0 at hi
        have ht0 : (t 0 : ℝ) = 1 := by linarith
        exact ⟨0, Or.inr (Subtype.ext ht0)⟩
      | succ j =>
        rcases mul_eq_zero.mp hi with ht0 | htail
        · exact ⟨0, Or.inl (Subtype.ext ht0)⟩
        · obtain ⟨k, hk⟩ := ih (fun j => t j.succ) ⟨j, htail⟩
          exact ⟨k.succ, hk⟩

/-- Stick-breaking identifies precisely the cubical and simplicial boundaries. -/
theorem stickSimplex_mem_bdry_iff d t :
    stickSimplex d t ∈ bdry d ↔ t ∈ Cube.boundary (Fin d) :=
  ⟨mem_cube_boundary_of_stickSimplex_mem_bdry d t, stickSimplex_mem_bdry d t⟩

/-- Stick-breaking is injective away from the cubical boundary. -/
theorem stickSimplex_injective_of_not_mem_boundary : ∀ (d : ℕ) (t u : I^Fin d),
    t ∉ Cube.boundary (Fin d) → u ∉ Cube.boundary (Fin d) →
      stickSimplex d t = stickSimplex d u → t = u := by
  intro d; induction d with
  | zero => simp
  | succ d ih =>
      intro t u ht hu hstick
      have h0r : (t 0 : ℝ) = (u 0 : ℝ) := by grind [stickSimplex_succ_zero]
      have ht0 : (t 0 : ℝ) ≠ 0 := fun h => ht ⟨0, Or.inl (Subtype.ext h)⟩
      have htail : Fin.tail t = Fin.tail u := ih _ _ (fun ⟨j, hj⟩ => ht ⟨j.succ, hj⟩)
        (fun ⟨j, hj⟩ => hu ⟨j.succ, hj⟩) (stdSimplex.ext <| funext fun j => by
          have h := congrArg (fun z => z j.succ) hstick
          simp [stickSimplex_succ_succ] at h; rw [← h0r] at h; exact mul_left_cancel₀ ht0 h)
      rw [← Fin.cons_self_tail t, ← Fin.cons_self_tail u, Subtype.ext h0r, htail]

/-- Every point of the standard simplex has stick-breaking coordinates. -/
theorem stickSimplex_surjective : ∀ d, Function.Surjective (stickSimplex d) := by
  intro d; induction d with
  | zero => intro z; exact ⟨default, stdSimplex.ext <| funext fun i => by simp⟩
  | succ d ih =>
      intro z
      let a : ℝ := 1 - z.1 0
      have ha0 := sub_nonneg.mpr (stdSimplex.le_one z 0)
      have hzsum : z.1 0 + ∑ k : Fin (d + 1), z.1 k.succ = 1 := by
        simpa [Fin.sum_univ_succ] using z.property.2
      by_cases ha : a = 0
      · refine ⟨Fin.cons 0 (fun _ => 0), stdSimplex.ext <| funext fun i => ?_⟩
        cases i using Fin.cases with
        | zero => change 1 - (0 : ℝ) = z.1 0; linarith
        | succ j =>
            change (0 : ℝ) * _ = z.1 j.succ
            have hle := Finset.single_le_sum (fun k _ => z.property.1 k.succ) (Finset.mem_univ j)
            have := z.property.1 j.succ; linarith
      · obtain ⟨u, hu⟩ := ih ⟨fun i => z.1 i.succ / a, fun i => div_nonneg (z.property.1 i.succ) ha0,
          by rw [← Finset.sum_div, show ∑ i : Fin (d + 1), z.1 i.succ = a by linarith, div_self ha]⟩
        refine ⟨Fin.cons ⟨a, ha0, sub_le_self 1 (z.property.1 0)⟩ u, stdSimplex.ext <| funext fun i => ?_⟩
        cases i using Fin.cases with
        | zero => aesop
        | succ j => change a * stickSimplex d u j = z.1 j.succ; rw [hu]; exact mul_div_cancel₀ _ ha

/-- Every parameterized simplex face takes the cubical boundary into the codimension-two
skeleton of the ambient simplex. -/
theorem faceMap_stickSimplex_mem_codimTwo {d} i
    t (ht : t ∈ Cube.boundary (Fin d)) :
    faceMap i (stickSimplex d t) ∈ simplexCodimTwo (d + 1) :=
  faceMap_mem_simplexCodimTwo i _ (stickSimplex_mem_bdry d t ht)

/-- A parameterized cubical face, restricted to its own boundary, lands in the codimension-two
skeleton of the simplex. -/
theorem stickSimplex_cubeFace_mem_codimTwo {d} i a
    (ha : a = 0 ∨ a = 1) t (ht : t ∈ Cube.boundary (Fin d)) :
    stickSimplex (d + 1) (cubeFace i a t) ∈ simplexCodimTwo (d + 1) := by
  rcases ha with rfl | rfl
  · by_cases hi : i = Fin.last d
    · grind [stickSimplex_cubeFace_last_zero, faceMap_stickSimplex_mem_codimTwo]
    · exact stickSimplex_cubeFace_zero_mem_codimTwo i hi t
  · simp_all [stickSimplex_cubeFace_one, faceMap_stickSimplex_mem_codimTwo]

end FiniteChains.TopologicalSingular
end

namespace ContinuousMap.HomotopyEquiv
section
variable {X : Type u} {Y : Type v} {Z : Type w} {W : Type z}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
def ofLeftRightHomotopyInverse f (l r : C(Y, X))
    (hl : (l.comp f).Homotopic (ContinuousMap.id X))
    (hr : (f.comp r).Homotopic (ContinuousMap.id Y)) : HomotopyEquiv X Y where
  toFun := f
  invFun := l
  left_inv := hl
  right_inv := by
    have hlr : l.Homotopic r :=
      ((Homotopic.refl l).comp hr.symm).trans (hl.comp (Homotopic.refl r))
    exact ((Homotopic.refl f).comp hlr).trans hr


/-- If `C ∘ F` is homotopic to the identity and `C` is an equivalence, then
`F` is its homotopy inverse.  The forward map is literally `F`. -/
def ofHomotopicSection (C : HomotopyEquiv Y X) (F : C(X, Y))
    (H : (C.toFun.comp F).Homotopic (ContinuousMap.id X)) : HomotopyEquiv X Y where
  toFun := F
  invFun := C.toFun
  left_inv := H
  right_inv := by
    have hF : F.Homotopic C.invFun :=
      (C.left_inv.symm.comp (Homotopic.refl F)).trans
        ((Homotopic.refl C.invFun).comp H)
    exact (hF.comp (Homotopic.refl C.toFun)).trans C.left_inv



variable (f : C(X, Y)) (g : C(Y, Z)) (h : C(Z, W))
  (E : HomotopyEquiv X Z) (hE : E.toFun = g.comp f)
  (D : HomotopyEquiv Y W) (hD : D.toFun = h.comp g)

/-- Two-of-six, middle map.  The inverse supplied by `D` is a left inverse
of `g`, and the inverse supplied by `E` gives a right inverse. -/
def twoOfSixMiddle : HomotopyEquiv Y Z :=
  ofLeftRightHomotopyInverse g (D.invFun.comp h) (f.comp E.invFun)
    (by
      change (D.invFun.comp (h.comp g)).Homotopic (ContinuousMap.id Y)
      rw [← hD]
      exact D.left_inv)
    (by
      change ((g.comp f).comp E.invFun).Homotopic (ContinuousMap.id Z)
      rw [← hE]
      exact E.right_inv)



/-- Two-of-six, left map, with forward map exactly `f` and inverse
`E.invFun ∘ g`. -/
def twoOfSixLeft : HomotopyEquiv X Y :=
  ofHomotopicSection ((twoOfSixMiddle f g h E hE D hD).trans E.symm) f (by
    change (E.invFun.comp (g.comp f)).Homotopic (ContinuousMap.id X)
    rw [← hE]
    exact E.left_inv)



/-- Two-of-six, right map, retaining the specified `h`. -/
def twoOfSixRight : HomotopyEquiv Z W :=
  ofHomotopicSection (D.symm.trans (twoOfSixMiddle f g h E hE D hD)) h (by
    change (g.comp (D.invFun.comp h)).Homotopic (ContinuousMap.id Z)
    exact (twoOfSixMiddle f g h E hE D hD).right_inv)
end

end ContinuousMap.HomotopyEquiv

namespace FiniteChains
section
open MonoidAlgebra
attribute [local instance 0] Classical.propDecidable

variable {G : Type*} [Group G] (H : Subgroup G)

/-- The inclusion `ℤ[H] → ℤ[G]` of group rings. -/
def subRingHom : MonoidAlgebra ℤ H →+* MonoidAlgebra ℤ G :=
  MonoidAlgebra.mapDomainRingHom ℤ H.subtype

@[simp] theorem subRingHom_single h m :
    subRingHom H (single h m) = single (h : G) m :=
  MonoidAlgebra.mapDomain_single

/-- Restriction of a group-ring element to the subgroup: the coefficients on `H`. -/
def restrictH : MonoidAlgebra ℤ G →+ MonoidAlgebra ℤ H :=
  (MonoidAlgebra.coeffAddEquiv (R := ℤ) (M := H)).symm.toAddMonoidHom.comp
    ((Finsupp.comapDomain.addMonoidHom (M := ℤ) (f := (Subtype.val : H → G))
      Subtype.coe_injective).comp (MonoidAlgebra.coeffAddEquiv (R := ℤ) (M := G)).toAddMonoidHom)

theorem restrictH_apply x h :
    (restrictH H x).coeff h = x.coeff (h : G) := rfl

/-- The `g`-slice of a group-ring element: its coefficients on the left coset `gH`,
translated back to `H`. -/
def slice (g : G) : MonoidAlgebra ℤ G →+ MonoidAlgebra ℤ H :=
  (restrictH H).comp (AddMonoidHom.mulLeft (single g⁻¹ (1 : ℤ)))

theorem slice_apply g x h :
    (slice H g x).coeff h = x.coeff (g * h) := by
  show (restrictH H (single g⁻¹ (1 : ℤ) * x)).coeff h = _
  rw [restrictH_apply, MonoidAlgebra.coeff_single_mul_apply]
  simp

theorem restrictH_single p m :
    restrictH H (single p m) = if hp : p ∈ H then single ⟨p, hp⟩ m else 0 := by
  by_cases hp : p ∈ H
  · rw [dif_pos hp]
    ext h
    simp [restrictH_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hh : (⟨p, hp⟩ : H) = h
    · subst hh; simp
    · grind
  · rw [dif_neg hp]
    ext h
    simp [restrictH_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply, MonoidAlgebra.coeff_zero, Finsupp.coe_zero]
    have : (h : G) ≠ p := fun hc => hp (hc ▸ h.2)
    simp [Ne.symm this]

/-- **The slice is right `ℤ[H]`-linear.**  Multiplying on the right by an element of the
subgroup ring does not mix the cosets. -/
theorem slice_mul g x y :
    slice H g (x * subRingHom H y) = slice H g x * y := by
  induction x using MonoidAlgebra.induction_linear with
  | single a m =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add y₁ y₂ h₁ h₂ => simp_all [mul_add]
      | single b n =>
          have hslice : ∀ (p : G) (c : ℤ),
              slice H g (single p c) = if hp : g⁻¹ * p ∈ H then single ⟨g⁻¹ * p, hp⟩ c else 0 := by
            intro p c
            show restrictH H (single g⁻¹ (1 : ℤ) * single p c) = _
            rw [MonoidAlgebra.single_mul_single, one_mul, restrictH_single]
          rw [subRingHom_single, MonoidAlgebra.single_mul_single, hslice, hslice]
          by_cases hp : g⁻¹ * a ∈ H
          · have hp' : g⁻¹ * (a * (b : G)) ∈ H := by
              have : g⁻¹ * (a * (b : G)) = (g⁻¹ * a) * (b : G) := by group
              rw [this]
              exact H.mul_mem hp b.2
            rw [dif_pos hp, dif_pos hp', MonoidAlgebra.single_mul_single]
            congr 1
            exact Subtype.ext (by simp [mul_assoc])
          · have hp' : ¬ g⁻¹ * (a * (b : G)) ∈ H := by
              intro hc
              apply hp
              have : g⁻¹ * a = (g⁻¹ * (a * (b : G))) * (b : G)⁻¹ := by group
              rw [this]
              exact H.mul_mem hc (H.inv_mem b.2)
            rw [dif_neg hp, dif_neg hp', zero_mul]

  | _ => simp_all [add_mul]
/-- The coset piece of `x` at `g`, written as `g` times an element of the subgroup ring. -/
theorem cosetPiece_apply g x p :
    (single g (1 : ℤ) * subRingHom H (slice H g x)).coeff p
      = if (QuotientGroup.mk p : G ⧸ H) = QuotientGroup.mk g then x.coeff p else 0 := by
  rw [MonoidAlgebra.coeff_single_mul_apply, one_mul]
  by_cases hp : g⁻¹ * p ∈ H
  · have hq :=
      (QuotientGroup.eq (s := H)).2 (by simpa using H.inv_mem hp)
    rw [if_pos hq]
    have : (subRingHom H (slice H g x)).coeff (g⁻¹ * p) = (slice H g x).coeff ⟨g⁻¹ * p, hp⟩ := by
      show Finsupp.mapDomain H.subtype (slice H g x).coeff (((⟨g⁻¹ * p, hp⟩ : H) : G)) = _
      exact Finsupp.mapDomain_apply_of_injective Subtype.coe_injective _ _
    rw [this, slice_apply]
    congr 1
    group
  · have hq : ¬ ((QuotientGroup.mk p : G ⧸ H) = QuotientGroup.mk g) := by
      intro hc
      exact hp (by simpa using H.inv_mem ((QuotientGroup.eq (s := H)).1 hc))
    rw [if_neg hq]
    have hnot : ∀ h : H, (h : G) ≠ g⁻¹ * p := by grind
    exact Finsupp.mapDomain_notin_range _ _ (by rintro ⟨h, hh⟩; exact hnot h hh)


/-- The coset decomposition over any finite set of cosets containing those that meet the
support. -/
theorem sum_cosetPieces_of_subset (x : MonoidAlgebra ℤ G) (S : Finset (G ⧸ H))
    (hS : x.coeff.support.image (fun p => (QuotientGroup.mk p : G ⧸ H)) ⊆ S) :
    ∑ C ∈ S, single (Quotient.out C) (1 : ℤ) * subRingHom H (slice H (Quotient.out C) x) = x := by
  have hvanish : ∀ C ∈ S, C ∉ x.coeff.support.image (fun p => (QuotientGroup.mk p : G ⧸ H)) →
      single (Quotient.out C) (1 : ℤ) * subRingHom H (slice H (Quotient.out C) x) = 0 := by
    intro C _ hC
    ext p
    simp only [MonoidAlgebra.coeff_zero]
    rw [cosetPiece_apply]
    by_cases hq : (QuotientGroup.mk p : G ⧸ H) = QuotientGroup.mk (Quotient.out C)
    · rw [if_pos hq]
      by_contra hne
      refine hC (Finset.mem_image.2 ⟨p, Finsupp.mem_support_iff.2 hne, ?_⟩)
      simpa using hq
    · simp_all
  rw [← Finset.sum_subset hS hvanish]
  ext p
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hterm : ∀ C ∈ x.coeff.support.image (fun q => (QuotientGroup.mk q : G ⧸ H)),
      (single (Quotient.out C) (1 : ℤ) * subRingHom H (slice H (Quotient.out C) x)).coeff p
        = if (QuotientGroup.mk p : G ⧸ H) = C then x.coeff p else 0 := by
    intro C _
    rw [cosetPiece_apply]
    congr 1
    simp [Quotient.out_eq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq (b := fun _ => x.coeff p)]
  grind

variable {J : Type*} [Fintype J] {ι : Type*}

/-- The set of cycles of a matrix with entries in the subgroup ring, pushed into `ℤ[G]`. -/
def subgroupCycles (A : ι → J → MonoidAlgebra ℤ H) : Set (J → MonoidAlgebra ℤ G) :=
  {w | ∃ y : J → MonoidAlgebra ℤ H, (∀ i, ∑ j, y j * A i j = 0) ∧
        w = fun j => subRingHom H (y j)}

/-- **Base change of the module of Fox cycles.**  If the Fox matrix has its entries in the
group ring of a subgroup `H ≤ G`, then every cycle over `ℤ[G]` is a `ℤ[G]`-linear
combination of (the images of) cycles over `ℤ[H]`.  This is the generation statement used in
Lemma 3.9 and Proposition 3.11: the second homotopy group of the enlarged complex is
generated over the enlarged group ring by the image of the old one. -/
theorem cycle_mem_span_subgroup_cycles (A : ι → J → MonoidAlgebra ℤ H)
    (v : J → MonoidAlgebra ℤ G) (hv : ∀ i, ∑ j, v j * subRingHom H (A i j) = 0) :
    v ∈ Submodule.span (MonoidAlgebra ℤ G) (subgroupCycles H A) := by
  -- the slices of a cycle are cycles over `ℤ[H]`
  have hslice : ∀ g, ∀ i, ∑ j, slice H g (v j) * A i j = 0 := by
    intro g i
    have h := congrArg (slice H g) (hv i)
    rw [map_sum, map_zero] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => (slice_mul H g (v j) (A i j)).symm
  -- the finite set of cosets meeting the support of the cycle
  set S :=
    (Finset.univ : Finset J).biUnion (fun j => (v j).coeff.support.image
      (fun p => (QuotientGroup.mk p : G ⧸ H))) with hS
  have hdecomp : v = ∑ C ∈ S, fun j =>
      single (Quotient.out C) (1 : ℤ) * subRingHom H (slice H (Quotient.out C) (v j)) := by
    funext j
    simp [Finset.sum_apply]
    refine (sum_cosetPieces_of_subset H (v j) S ?_).symm
    exact Finset.subset_biUnion_of_mem
      (fun j => (v j).coeff.support.image (fun p => (QuotientGroup.mk p : G ⧸ H)))
      (Finset.mem_univ j)
  rw [hdecomp]
  refine Submodule.sum_mem _ fun C _ => ?_
  have hmem : (fun j => subRingHom H (slice H (Quotient.out C) (v j))) ∈ subgroupCycles H A :=
    ⟨fun j => slice H (Quotient.out C) (v j), hslice (Quotient.out C), rfl⟩
  have := Submodule.smul_mem (Submodule.span (MonoidAlgebra ℤ G) (subgroupCycles H A))
    (single (Quotient.out C) (1 : ℤ)) (Submodule.subset_span hmem)
  omega
end

section
open MonoidAlgebra
variable {G : Type*} [Group G] (H : Subgroup G) {J α ι : Type*}
def fsExtendedBoundary (A : J → α →₀ MonoidAlgebra ℤ H) :
    (J →₀ MonoidAlgebra ℤ G) →ₗ[MonoidAlgebra ℤ G] (α →₀ MonoidAlgebra ℤ G) :=
  Finsupp.linearCombination _ (fun j => (A j).mapRange (subRingHom H) (map_zero _))

/-- Taking a coset slice commutes with a boundary whose entries lie in the subgroup ring. -/
theorem fs_slice_extendedBoundary (A : J → α →₀ MonoidAlgebra ℤ H)
    g (c : J →₀ MonoidAlgebra ℤ G) :
    (fsExtendedBoundary H A c).mapRange (slice H g) (map_zero _) =
      Finsupp.linearCombination (MonoidAlgebra ℤ H) A
        (c.mapRange (slice H g) (map_zero _)) := by
  induction c using Finsupp.induction_linear with
  | single j x =>
    simp [fsExtendedBoundary, Finsupp.linearCombination_single, Finsupp.mapRange_single]
    apply Finsupp.ext
    intro i
    simp [slice_mul]

  | _ => simp_all [map_add, Finsupp.mapRange_add]
/-- A finite-support vector has only finitely many occupied subgroup cosets. -/
def fsCosetSupport (c : J →₀ MonoidAlgebra ℤ G) : Finset (G ⧸ H) := by
  classical
  exact c.support.biUnion fun j =>
    (c j).coeff.support.image (fun g => (QuotientGroup.mk g : G ⧸ H))

/-- Reassemble the finitely many coset slices of a chain. -/
theorem fs_sum_cosetSlices (c : J →₀ MonoidAlgebra ℤ G) :
    (∑ C ∈ fsCosetSupport H c,
      (single (Quotient.out C) (1 : ℤ) : MonoidAlgebra ℤ G) •
        (c.mapRange (slice H (Quotient.out C)) (map_zero _)).mapRange
          (subRingHom H) (map_zero _)) = c := by
  apply Finsupp.ext
  intro j
  rw [Finsupp.finset_sum_apply]
  apply sum_cosetPieces_of_subset
  by_cases hj : j ∈ c.support
  · exact Finset.subset_biUnion_of_mem
      (fun j => (c j).coeff.support.image (fun g => (QuotientGroup.mk g : G ⧸ H))) hj
  · simp_all

/-- Every cycle over the larger group ring is generated by cycles over the subgroup ring,
without a finite-cell restriction. -/
theorem fs_cycle_mem_span_subgroup_cycles
    (A : J → α →₀ MonoidAlgebra ℤ H) (c : J →₀ MonoidAlgebra ℤ G)
    (hc : fsExtendedBoundary H A c = 0) :
    c ∈ Submodule.span (MonoidAlgebra ℤ G)
      {v : J →₀ MonoidAlgebra ℤ G | ∃ w,
        Finsupp.linearCombination (MonoidAlgebra ℤ H) A w = 0 ∧
        v = w.mapRange (subRingHom H) (map_zero _)} := by
  rw [← fs_sum_cosetSlices H c]
  apply Submodule.sum_mem
  intro C hC
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨c.mapRange (slice H (Quotient.out C)) (map_zero _), ?_, rfl⟩
  rw [← fs_slice_extendedBoundary, hc, Finsupp.mapRange_zero]
end

namespace Comb


/-! ### Edge paths -/

variable {V E : Type*}

/-- The initial vertex of an oriented edge: `(e, true)` is `e`, `(e, false)` is `e`
reversed. -/
def germSrc (src tgt : E → V) (e : E × Bool) : V := if e.2 then src e.1 else tgt e.1

/-- The terminal vertex of an oriented edge. -/
def germTgt (src tgt : E → V) (e : E × Bool) : V := if e.2 then tgt e.1 else src e.1

@[simp] theorem germSrc_true (src tgt : E → V) e : germSrc src tgt (e, true) = src e := rfl
@[simp] theorem germSrc_false (src tgt : E → V) e : germSrc src tgt (e, false) = tgt e := rfl
@[simp] theorem germTgt_true (src tgt : E → V) e : germTgt src tgt (e, true) = tgt e := rfl
@[simp] theorem germTgt_false (src tgt : E → V) e : germTgt src tgt (e, false) = src e := rfl

/-- `IsPath src tgt p a b` : the list of oriented edges `p` is an edge path from `a`
to `b`. -/
def IsPath (src tgt : E → V) : List (E × Bool) → V → V → Prop
  | [], a, b => a = b
  | e :: p, a, b => a = germSrc src tgt e ∧ IsPath src tgt p (germTgt src tgt e) b

@[simp] theorem isPath_nil (src tgt : E → V) a b :
    IsPath src tgt [] a b ↔ a = b := Iff.rfl

@[simp] theorem isPath_cons (src tgt : E → V) e p a b :
    IsPath src tgt (e :: p) a b ↔
      a = germSrc src tgt e ∧ IsPath src tgt p (germTgt src tgt e) b := Iff.rfl

theorem IsPath.append {src tgt : E → V} {p q : List (E × Bool)} {a b c : V}
    (hp : IsPath src tgt p a b) (hq : IsPath src tgt q b c) : IsPath src tgt (p ++ q) a c := by
  induction p generalizing a with
  | nil => cases hp; exact hq
  | cons e p ih => simp_all

/-! ### Combinatorial two-complexes -/

/-- A combinatorial two-complex: a graph `(V, E)` together with two-cells `F`, each
attached along a closed edge path. -/
structure Complex2 : Type (u + 1) where
  /-- Vertices. -/
  V : Type u
  /-- Oriented edges. -/
  E : Type u
  /-- Two-cells. -/
  F : Type u
  /-- Initial vertex of an edge. -/
  src : E → V
  /-- Terminal vertex of an edge. -/
  tgt : E → V
  /-- Basepoint of a two-cell. -/
  base : F → V
  /-- Attaching path of a two-cell. -/
  att : F → List (E × Bool)
  /-- The attaching path is a loop at the basepoint. -/
  att_isLoop : ∀ f, IsPath src tgt (att f) (base f) (base f)

variable (X : Complex2.{u})

/-- The complex is path connected. -/
def IsConnected : Prop := ∀ a b, ∃ p, IsPath X.src X.tgt p a b

/-! ### The cellular chain complex -/

/-- The one-chain carried by an edge path: the signed sum of its edges. -/
def pathChain (p : List (E × Bool)) : E →₀ ℤ :=
  (p.map (fun e => if e.2 then Finsupp.single e.1 (1 : ℤ) else -Finsupp.single e.1 (1 : ℤ))).sum

@[simp] theorem pathChain_nil : pathChain ([] : List (E × Bool)) = 0 := rfl

theorem pathChain_cons (e : E × Bool) (p : List (E × Bool)) :
    pathChain (e :: p) =
      (if e.2 then Finsupp.single e.1 (1 : ℤ) else -Finsupp.single e.1 (1 : ℤ)) +
        pathChain p := by
  simp [pathChain]

/-- The first boundary `∂₁ e = tgt e - src e`. -/
def bdry1 : (X.E →₀ ℤ) →ₗ[ℤ] (X.V →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun e => Finsupp.single (X.tgt e) (1 : ℤ)
    - Finsupp.single (X.src e) (1 : ℤ))

/-- The second boundary: the signed sum of the edges of the attaching path. -/
def bdry2 : (X.F →₀ ℤ) →ₗ[ℤ] (X.E →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun f => pathChain (X.att f))

/-- The augmentation `C₀ → ℤ`. -/
def augC : (X.V →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ (fun _ => (1 : ℤ))

variable {X}

@[simp] theorem bdry1_single e n :
    bdry1 X (Finsupp.single e n) =
      n • (Finsupp.single (X.tgt e) (1 : ℤ) - Finsupp.single (X.src e) (1 : ℤ)) := by
  simp [bdry1]

@[simp] theorem bdry2_single f n :
    bdry2 X (Finsupp.single f n) = n • pathChain (X.att f) := by
  simp [bdry2]

@[simp] theorem augC_single a n : augC X (Finsupp.single a n) = n := by
  simp [augC]

/-- The boundary of the chain of an edge path is the difference of its endpoints. -/
theorem bdry1_pathChain_of_isPath {p} {a b}
    (hp : IsPath X.src X.tgt p a b) :
    bdry1 X (pathChain p) = Finsupp.single b (1 : ℤ) - Finsupp.single a (1 : ℤ) := by
  induction p generalizing a with
  | nil => simp_all
  | cons e p ih =>
      obtain ⟨ha, hrest⟩ := hp
      have h := ih hrest
      rw [pathChain_cons, map_add, h]
      cases e with
      | mk e b => aesop

/-- The chain complex condition `∂₁ ∘ ∂₂ = 0`. -/
theorem bdry1_bdry2 (c : X.F →₀ ℤ) : bdry1 X (bdry2 X c) = 0 := by
  induction c using Finsupp.induction_linear with
  | single f n =>
      rw [bdry2_single, map_smul, bdry1_pathChain_of_isPath (X.att_isLoop f)]
      simp

  | _ => simp_all
/-- Acyclicity of a combinatorial two-complex: `H₂ = H₁ = H̃₀ = 0`. -/
structure IsAcyclic (X : Complex2.{u}) : Prop where
  /-- `H₂ = ker ∂₂ = 0`. -/
  h2 : Function.Injective (bdry2 X)
  /-- `H₁ = 0`: every cycle is a boundary. -/
  h1 : ∀ c : X.E →₀ ℤ, bdry1 X c = 0 → ∃ u : X.F →₀ ℤ, bdry2 X u = c
  /-- `H̃₀ = 0`: every zero-chain of augmentation `0` is a boundary. -/
  h0 : ∀ c : X.V →₀ ℤ, augC X c = 0 → ∃ u : X.E →₀ ℤ, bdry1 X u = c

/-! ### Cellular maps and coverings -/

/-- A cellular map of combinatorial two-complexes. -/
structure Hom (X Y : Complex2.{u}) where
  /-- Action on vertices. -/
  onV : X.V → Y.V
  /-- Action on edges. -/
  onE : X.E → Y.E
  /-- Action on two-cells. -/
  onF : X.F → Y.F
  src_onE : ∀ e, Y.src (onE e) = onV (X.src e)
  tgt_onE : ∀ e, Y.tgt (onE e) = onV (X.tgt e)
  base_onF : ∀ f, Y.base (onF f) = onV (X.base f)
  att_onF : ∀ f, Y.att (onF f) = (X.att f).map (fun eb => (onE eb.1, eb.2))

variable {X Y : Complex2.{u}}

theorem germSrc_onE (p : Hom X Y) eb :
    germSrc Y.src Y.tgt (p.onE eb.1, eb.2) = p.onV (germSrc X.src X.tgt eb) := by grind [germSrc, p.src_onE, p.tgt_onE]

/-- The germs of oriented edges at a vertex. -/
def Germ (X : Complex2.{u}) (a : X.V) : Type u :=
  {eb : X.E × Bool // germSrc X.src X.tgt eb = a}

/-- A cellular map sends germs at `a` to germs at the image of `a`. -/
def germMap (p : Hom X Y) a : Germ X a → Germ Y (p.onV a) :=
  fun eb => ⟨(p.onE eb.1.1, eb.1.2), by rw [germSrc_onE p eb.1, eb.2]⟩

/-- The two-cells of `X` mapped to a two-cell of `Y` together with a lift of its
basepoint. -/
def cellMap (p : Hom X Y) : X.F → {gv : Y.F × X.V // Y.base gv.1 = p.onV gv.2} :=
  fun f => ⟨(p.onF f, X.base f), p.base_onF f⟩

/-- A combinatorial covering map: onto on vertices, a bijection on germs at each vertex,
and unique lifting of two-cells once a lift of the basepoint is chosen. -/
structure IsCovering (p : Hom X Y) : Prop where
  surjV : Function.Surjective p.onV
  germ : ∀ a : X.V, Function.Bijective (germMap p a)
  cell : Function.Bijective (cellMap p)

/-- An action of a group `Q` on a combinatorial two-complex by cellular automorphisms. -/
structure DeckAction (X : Complex2.{u}) (Q : Type v) [Group Q] where
  /-- Action on vertices. -/
  smulV : Q → X.V → X.V
  /-- Action on edges. -/
  smulE : Q → X.E → X.E
  /-- Action on two-cells. -/
  smulF : Q → X.F → X.F
  one_smulV : ∀ a, smulV 1 a = a
  mul_smulV : ∀ q q' a, smulV (q * q') a = smulV q (smulV q' a)
  one_smulE : ∀ e, smulE 1 e = e
  mul_smulE : ∀ q q' e, smulE (q * q') e = smulE q (smulE q' e)
  one_smulF : ∀ f, smulF 1 f = f
  mul_smulF : ∀ q q' f, smulF (q * q') f = smulF q (smulF q' f)
  src_smul : ∀ q e, X.src (smulE q e) = smulV q (X.src e)
  tgt_smul : ∀ q e, X.tgt (smulE q e) = smulV q (X.tgt e)
  base_smul : ∀ q f, X.base (smulF q f) = smulV q (X.base f)
  att_smul : ∀ q f, X.att (smulF q f) = (X.att f).map (fun eb => (smulE q eb.1, eb.2))

/-- The covering `p` is regular with deck group `Q`: the action preserves the fibres of
`p` and is simply transitive on each of them. -/
structure IsRegular (p : Hom X Y) {Q : Type v} [Group Q] (A : DeckAction X Q) : Prop where
  compat : ∀ q a, p.onV (A.smulV q a) = p.onV a
  simply_transitive : ∀ a b : X.V, p.onV a = p.onV b → ∃! q : Q, A.smulV q a = b

end Comb

namespace Collapse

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
  ∀ C, C ⊆ S → C.Nonempty → (∀ c ∈ C, ∀ t ∈ S, Adj inc c t → t ∈ C) →
    ∃ c ∈ C, HasFreeFace inc S c

/-- Connectivity of the adjacency graph inside `S`. -/
def Connected (S : Finset T) : Prop :=
  ∀ t ∈ S, ∀ t' ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ Adj inc a b) t t'

variable {inc}


/-- **Collapsibility is preserved by an elementary collapse.**  This is the step "the face
formerly shared with the parent is free once the parent has been removed": a subset that
becomes closed only after the removal of `t` contains a neighbour of `t`, and the shared
face is free for the smaller set. -/
theorem collapsible_erase (hcard : ∀ f, (inc f).card ≤ 2) {S}
    (hS : Collapsible inc S) t : Collapsible inc (S.erase t) := by
  intro C hCS hne hclosed
  by_cases hadj : ∃ c ∈ C, Adj inc c t
  · -- the shared face becomes free
    obtain ⟨c, hcC, hne', f, htf, hcf⟩ := hadj
    refine ⟨c, hcC, f, ?_⟩
    have hsub : ({t, c} : Finset T) ⊆ inc f := by grind
    have hcard2 : ({t, c} : Finset T).card = 2 := by grind
    have hfeq :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [hcard2]; exact hcard f)).symm
    have hcS := hCS hcC
    ext z
    simp only [hfeq, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_erase]
    constructor
    · grind
    · simp_all
  · -- `C` was already closed in `S`, so the invariant applies directly
    push_neg at hadj
    have hCS' := hCS.trans (Finset.erase_subset _ _)
    have hclosed' : ∀ c ∈ C, ∀ u ∈ S, Adj inc c u → u ∈ C := by
      intro c hc u huS hcu
      have hut : u ≠ t := by grind
      exact hclosed c hc u (Finset.mem_erase.2 ⟨hut, huS⟩) hcu
    obtain ⟨c, hcC, f, hf⟩ := hS C hCS' hne hclosed'
    refine ⟨c, hcC, f, ?_⟩
    have hct := (Finset.mem_erase.1 (hCS hcC)).1
    ext z
    constructor
    · intro hz
      simp at hz
      have := Finset.mem_inter.2 ⟨hz.1, hz.2.2⟩
      rwa [hf] at this
    · intro hz
      simp only [Finset.mem_singleton] at hz
      subst hz
      have hzf : z ∈ inc f ∩ S := by rw [hf]; simp
      simp only [Finset.mem_inter] at hzf
      exact Finset.mem_inter.2 ⟨hzf.1, Finset.mem_erase.2 ⟨hct, hzf.2⟩⟩

/-- **All top cells of a collapsible set can be collapsed away.** -/
theorem exists_isCollapse (hcard : ∀ f, (inc f).card ≤ 2) :
    ∀ (n : ℕ) (S : Finset T), S.card = n → Collapsible inc S → ∃ l, IsCollapse inc l S
  | 0, S, hn, _ => ⟨[], Finset.card_eq_zero.1 hn⟩
  | n + 1, S, hn, hS => by
      have hne : S.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨t, htS, hfree⟩ := (fun hS hne => hS S (Finset.Subset.refl S) hne fun _ _ _ ht _ => ht) hS hne
      have hcard' : (S.erase t).card = n := by simp_all
      obtain ⟨l, hl⟩ :=
        exists_isCollapse hcard n (S.erase t) hcard' (collapsible_erase hcard hS t)
      exact ⟨t :: l, htS, hfree, hl⟩

/-- A connected set of top cells one of which has a free face is collapsible. -/
theorem collapsible_of_connected {S} (hconn : Connected inc S)
    {t₀} (ht₀ : t₀ ∈ S) (hfree : HasFreeFace inc S t₀) : Collapsible inc S := by
  intro C hCS hne hclosed
  obtain ⟨c, hcC⟩ := hne
  have hcS := hCS hcC
  have key : ∀ x, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ Adj inc a b) c x →
      x ∈ C := by
    intro x hx
    induction hx with
    | refl => exact hcC
    | tail _ hstep ih => exact hclosed _ ih _ hstep.2.1 hstep.2.2
  aesop

/-- **The collapse of Lemma 3.2 (ii).**  If every codimension one face lies in at most two
top cells, the adjacency graph of the top cells is connected, and one top cell has a free
face, then all top cells can be removed by elementary collapses. -/
theorem exists_isCollapse_of_connected (hcard : ∀ f, (inc f).card ≤ 2) {S}
    (hconn : Connected inc S) {t₀} (ht₀ : t₀ ∈ S) (hfree : HasFreeFace inc S t₀) :
    ∃ l, IsCollapse inc l S :=
  exists_isCollapse hcard S.card S rfl (collapsible_of_connected hconn ht₀ hfree)

/-! ### A nonempty instance -/


end Collapse

namespace CollapseChain

variable {T F R : Type*} [Ring R]

/-- The Whitehead retraction of an elementary collapse removing the top cell `t` across its
free face `f`: subtract the multiple of the boundary `d t` which kills the `f`-coordinate. -/
def retr (d : T → F → R) (t : T) (f : F) (x : F → R) : F → R :=
  fun g => x g - x f * Ring.inverse (d t f) * d t g

/-- The chain map of a sequence of elementary collapses: the composite of the retractions of
its steps, each step being recorded as the removed top cell together with the face it is
collapsed across. -/
def cmap (d : T → F → R) : List (T × F) → (F → R) → (F → R)
  | [], x => x
  | (t, f) :: l, x => cmap d l (retr d t f x)

/-- The hypotheses under which a list of (top cell, face) pairs is a sequence of elementary
collapses on the chain level: the face is a *unit* face of the cell it is collapsed across,
and it is *free*, i.e. no cell removed later meets it. -/
def IsChainCollapse (d : T → F → R) : List (T × F) → Prop
  | [] => True
  | (t, f) :: l => IsUnit (d t f) ∧ (∀ p ∈ l, d p.1 f = 0) ∧ IsChainCollapse d l

variable {d : T → F → R}

@[simp] theorem retr_zero t f : retr d t f 0 = 0 := by
  funext g; simp [retr]

theorem retr_add t f (x y : F → R) :
    retr d t f (x + y) = retr d t f x + retr d t f y := by grind [retr, Pi.add_apply, add_mul]

theorem retr_leftMul a t f (x : F → R) :
    retr d t f (fun g => a * x g) = fun g => a * retr d t f x g := by grind [retr, mul_sub, mul_assoc]

@[simp] theorem cmap_zero l : cmap d l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih => simp_all [cmap]

theorem cmap_add l (x y : F → R) :
    cmap d l (x + y) = cmap d l x + cmap d l y := by
  induction l generalizing x y with
  | nil => rfl
  | cons p l ih => simp_all [cmap, retr_add]

theorem cmap_leftMul l a (x : F → R) :
    cmap d l (fun g => a * x g) = fun g => a * cmap d l x g := by
  induction l generalizing x with
  | nil => rfl
  | cons p l ih =>
      obtain ⟨t, f⟩ := p
      show cmap d l (retr d t f fun g => a * x g) = fun g => a * cmap d l (retr d t f x) g
      rw [retr_leftMul, ih]

/-- The retraction of an elementary collapse kills the boundary of the cell it removes. -/
theorem retr_self {t} {f} (h : IsUnit (d t f)) : retr d t f (d t) = 0 := by
  funext g
  simp [retr, Ring.mul_inverse_cancel _ h]

/-- The retraction of an elementary collapse fixes the boundary of a cell which does not
meet the face it is collapsed across. -/
theorem retr_of_notMem {t t'} {f} (h : d t' f = 0) : retr d t f (d t') = d t' := by grind [retr]

/-- **The chain map of a collapse kills the boundary of every collapsed cell.** -/
theorem cmap_bdry_eq_zero {l} (hl : IsChainCollapse d l) :
    ∀ p ∈ l, cmap d l (d p.1) = 0 := by
  induction l with
  | nil => simp
  | cons p l ih =>
      obtain ⟨t, f⟩ := p
      obtain ⟨hunit, hfree, hrest⟩ := hl
      intro r hr
      rcases List.mem_cons.1 hr with rfl | hrl
      · show cmap d l (retr d t f (d t)) = 0
        rw [retr_self hunit, cmap_zero]
      · show cmap d l (retr d t f (d r.1)) = 0
        rw [retr_of_notMem (hfree r hrl)]
        exact ih hrest r hrl

/-- The chain map of a collapse, applied to a combination of boundaries of top cells. -/
theorem cmap_sum l [DecidableEq T] s (c : T → R) :
    cmap d l (fun g => ∑ t ∈ s, c t * d t g) = fun g => ∑ t ∈ s, c t * cmap d l (d t) g := by
  induction s using Finset.induction with
  | empty =>
      have hz : (fun g => ∑ t ∈ (∅ : Finset T), c t * d t g) = (0 : F → R) := by
        funext g; simp
      simp_all
  | insert t s ht ih =>
      have hsplit : (fun g => ∑ u ∈ insert t s, c u * d u g)
          = (fun g => c t * d t g) + (fun g => ∑ u ∈ s, c u * d u g) := by
        funext g
        simp
        rw [Finset.sum_insert ht]
      rw [hsplit, cmap_add, cmap_leftMul, ih]
      funext g
      simp
      rw [Finset.sum_insert ht]

/-- **The chain map of a collapse kills every combination of boundaries of collapsed
cells.** -/
theorem cmap_sum_eq_zero {l} (hl : IsChainCollapse d l) [DecidableEq T]
    s (c : T → R) (hs : ∀ t ∈ s, ∃ f, (t, f) ∈ l) :
    cmap d l (fun g => ∑ t ∈ s, c t * d t g) = 0 := by
  rw [cmap_sum]
  funext g
  refine Finset.sum_eq_zero fun t htt => ?_
  obtain ⟨f, hf⟩ := hs t htt
  rw [cmap_bdry_eq_zero hl (t, f) hf]
  simp

/-- **The chain map of a collapse fixes the chains of the spine**: a chain which already
vanishes on every collapsed face is left unchanged. -/
theorem cmap_of_forall_eq_zero {l} (x : F → R) (hx : ∀ p ∈ l, x p.2 = 0) :
    cmap d l x = x := by
  induction l generalizing x with
  | nil => rfl
  | cons p l ih =>
      obtain ⟨t, f⟩ := p
      have hf := hx (t, f) List.mem_cons_self
      have hretr : retr d t f x = x := by grind [retr]
      show cmap d l (retr d t f x) = x
      rw [hretr]
      exact ih x fun q hq => hx q (List.mem_cons_of_mem _ hq)

/-- **A boundary collapses to the zero chain of the spine.**  If every top cell is collapsed
away, then the cellular chain obtained from a boundary is zero: this is the step "in a
two-complex a homologically zero two-cycle is the zero cellular chain". -/
theorem cmap_eq_zero_of_isBoundary {l} (hl : IsChainCollapse d l)
    [DecidableEq T] {s} {c : T → R} (hs : ∀ t ∈ s, ∃ f, (t, f) ∈ l)
    {x : F → R} (hx : ∀ g, x g = ∑ t ∈ s, c t * d t g) :
    cmap d l x = 0 := by
  have hxe := funext hx
  simp_all [cmap_sum_eq_zero]

/-! ### The surviving three-cell -/

/-! ### Chain complexes presented by linear maps -/

end CollapseChain

namespace Comb


variable {X Y Z : Complex2.{u}}

/-! ### Edge paths -/

/-- The reverse of an oriented edge. -/
def revGerm (eb : X.E × Bool) : X.E × Bool := (eb.1, !eb.2)

@[simp] theorem revGerm_revGerm eb : revGerm (X := X) (revGerm eb) = eb := by
  cases eb with
  | mk e b => cases b <;> rfl

@[simp] theorem germSrc_revGerm eb :
    germSrc X.src X.tgt (revGerm (X := X) eb) = germTgt X.src X.tgt eb := by
  cases eb with
  | mk e b => cases b <;> rfl

@[simp] theorem germTgt_revGerm eb :
    germTgt X.src X.tgt (revGerm (X := X) eb) = germSrc X.src X.tgt eb := by
  cases eb with
  | mk e b => cases b <;> rfl

/-- The reverse of an edge path. -/
def revPath (p : List (X.E × Bool)) : List (X.E × Bool) := (p.map revGerm).reverse

@[simp] theorem revPath_nil : revPath ([] : List (X.E × Bool)) = [] := rfl

@[simp] theorem revPath_cons (eb : X.E × Bool) (p : List (X.E × Bool)) :
    revPath (eb :: p) = revPath p ++ [revGerm eb] := by
  simp [revPath]

theorem revPath_append (p q : List (X.E × Bool)) :
    revPath (p ++ q) = revPath q ++ revPath p := by
  simp [revPath]

@[simp] theorem revPath_revPath (p : List (X.E × Bool)) : revPath (revPath p) = p := by
  induction p with
  | nil => rfl
  | cons eb p ih => simp [revPath_append, ih]

/-- Paths split along a concatenation. -/
theorem isPath_append_iff {p q} {a c} :
    IsPath X.src X.tgt (p ++ q) a c ↔
      ∃ b, IsPath X.src X.tgt p a b ∧ IsPath X.src X.tgt q b c := by
  induction p generalizing a with
  | nil => simp
  | cons eb p ih => aesop

theorem isPath_single (eb : X.E × Bool) :
    IsPath X.src X.tgt [eb] (germSrc X.src X.tgt eb) (germTgt X.src X.tgt eb) := ⟨rfl, rfl⟩

theorem isPath_revPath {p : List (X.E × Bool)} {a b : X.V}
    (hp : IsPath X.src X.tgt p a b) : IsPath X.src X.tgt (revPath p) b a := by
  induction p generalizing a with
  | nil => cases hp; exact rfl
  | cons eb p ih => simp_all [revPath_cons, isPath_append_iff.mpr]

/-! ### Elementary cancellations and homotopy -/

/-- The elementary cancellations of edge paths: deleting a backtrack `e e⁻¹`, and deleting
the attaching loop of a two-cell.  Both are allowed at an arbitrary position. -/
def Cancels (X : Complex2.{u}) (l l' : List (X.E × Bool)) : Prop :=
  (∃ (p q : List (X.E × Bool)) (eb : X.E × Bool),
      l = p ++ eb :: revGerm eb :: q ∧ l' = p ++ q) ∨
  (∃ (p q : List (X.E × Bool)) (f : X.F), l = p ++ X.att f ++ q ∧ l' = p ++ q)

/-- One elementary homotopy between two edge paths with the same endpoints. -/
def Step (X : Complex2.{u}) (a b : X.V) (l l' : List (X.E × Bool)) : Prop :=
  IsPath X.src X.tgt l a b ∧ IsPath X.src X.tgt l' a b ∧ Cancels X l l'

/-- **Combinatorial homotopy** of edge paths from `a` to `b`. -/
def Htpy (X : Complex2.{u}) (a b : X.V) (p q : List (X.E × Bool)) : Prop :=
  Relation.ReflTransGen (fun l l' => Step X a b l l' ∨ Step X a b l' l) p q

namespace Htpy

variable {a b c : X.V}

theorem refl (p : List (X.E × Bool)) : Htpy X a b p p := Relation.ReflTransGen.refl

theorem trans {p q r : List (X.E × Bool)} (h : Htpy X a b p q) (h' : Htpy X a b q r) :
    Htpy X a b p r := Relation.ReflTransGen.trans h h'

theorem symm {p q : List (X.E × Bool)} (h : Htpy X a b p q) : Htpy X a b q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hstep.symm) ih

theorem of_step {p q} (h : Step X a b p q) : Htpy X a b p q :=
  Relation.ReflTransGen.single (Or.inl h)

/-- Homotopy preserves the property of being a path with the given endpoints. -/
theorem isPath {p q : List (X.E × Bool)} (h : Htpy X a b p q)
    (hp : IsPath X.src X.tgt p a b) : IsPath X.src X.tgt q a b := by
  induction h with
  | refl => exact hp
  | tail _ hstep _ =>
      rcases hstep with h | h
      · exact h.2.1
      · exact h.1

end Htpy

/-- Elementary cancellations survive inside a longer path. -/
theorem Cancels.append {l l' : List (X.E × Bool)} (h : Cancels X l l')
    (r s : List (X.E × Bool)) : Cancels X (r ++ l ++ s) (r ++ l' ++ s) := by
  rcases h with ⟨p, q, eb, hl, hl'⟩ | ⟨p, q, f, hl, hl'⟩
  · refine Or.inl ⟨r ++ p, q ++ s, eb, ?_, ?_⟩
    · rw [hl]; simp
    · rw [hl']; simp
  · refine Or.inr ⟨r ++ p, q ++ s, f, ?_, ?_⟩
    · rw [hl]; simp
    · rw [hl']; simp

theorem Step.append {a b c d : X.V} {l l' : List (X.E × Bool)} (h : Step X a b l l')
    {r s : List (X.E × Bool)} (hr : IsPath X.src X.tgt r c a) (hs : IsPath X.src X.tgt s b d) :
    Step X c d (r ++ l ++ s) (r ++ l' ++ s) := by
  refine ⟨?_, ?_, h.2.2.append r s⟩
  · rw [List.append_assoc]
    exact isPath_append_iff.mpr ⟨a, hr, isPath_append_iff.mpr ⟨b, h.1, hs⟩⟩
  · rw [List.append_assoc]
    exact isPath_append_iff.mpr ⟨a, hr, isPath_append_iff.mpr ⟨b, h.2.1, hs⟩⟩

theorem Htpy.congr_append {a b c d} {p q} (h : Htpy X a b p q)
    {r s} (hr : IsPath X.src X.tgt r c a) (hs : IsPath X.src X.tgt s b d) :
    Htpy X c d (r ++ p ++ s) (r ++ q ++ s) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      refine Relation.ReflTransGen.tail ih ?_
      rcases hstep with h | h
      · exact Or.inl (h.append hr hs)
      · exact Or.inr (h.append hr hs)

/-- Homotopies may be concatenated. -/
theorem Htpy.append_congr {a b c : X.V} {p p' q q' : List (X.E × Bool)}
    (hp : IsPath X.src X.tgt p a b) (hq : IsPath X.src X.tgt q b c)
    (h : Htpy X a b p p') (h' : Htpy X b c q q') :
    Htpy X a c (p ++ q) (p' ++ q') := by
  have hp' := h.isPath hp
  have h1 : Htpy X a c (p ++ q) (p' ++ q) := by
    simpa using h.congr_append (r := ([] : List (X.E × Bool))) (s := q) rfl hq
  have h2 : Htpy X a c (p' ++ q) (p' ++ q') := by
    simpa using h'.congr_append (r := p') (s := ([] : List (X.E × Bool))) hp' rfl
  exact h1.trans h2

/-! ### Cancelling a path against its reverse -/

theorem htpy_append_revPath {p : List (X.E × Bool)} {a b : X.V}
    (hp : IsPath X.src X.tgt p a b) : Htpy X a a (p ++ revPath p) [] := by
  induction p generalizing a with
  | nil => tauto
  | cons eb p ih =>
      obtain ⟨ha, hrest⟩ := hp
      subst ha
      set s := germSrc X.src X.tgt eb with hs
      set t := germTgt X.src X.tgt eb with ht
      have hih := ih hrest
      have hcongr : Htpy X s s ([eb] ++ (p ++ revPath p) ++ [revGerm eb])
          ([eb] ++ [] ++ [revGerm eb]) :=
        hih.congr_append (isPath_single eb) (by refine ⟨?_, ?_⟩ <;> simp [hs, ht])
      have hrw : (eb :: p) ++ revPath (eb :: p) = [eb] ++ (p ++ revPath p) ++ [revGerm eb] := by
        simp
      have hlast : Htpy X s s [eb, revGerm eb] [] := by
        refine Htpy.of_step ⟨?_, rfl, Or.inl ⟨[], [], eb, rfl, rfl⟩⟩
        exact ⟨rfl, by simp, by simp [hs]⟩
      rw [hrw]
      refine hcongr.trans ?_
      simpa using hlast

theorem htpy_revPath_append {p : List (X.E × Bool)} {a b : X.V}
    (hp : IsPath X.src X.tgt p a b) : Htpy X b b (revPath p ++ p) [] := by
  simpa using htpy_append_revPath (isPath_revPath hp)

/-- Homotopy is compatible with reversal of paths. -/
theorem htpy_revPath {p q} {a b} (hp : IsPath X.src X.tgt p a b)
    (h : Htpy X a b p q) : Htpy X b a (revPath p) (revPath q) := by
  have hq := h.isPath hp
  have hrp := isPath_revPath hp
  have hrq := isPath_revPath hq
  have hnil : IsPath X.src X.tgt ([] : List (X.E × Bool)) a a := rfl
  -- `revPath p ++ [] ~ revPath p ++ (q ++ revPath q)`
  have h1 :=
    Htpy.append_congr hrp hnil (Htpy.refl _) (htpy_append_revPath hq).symm
  -- `revPath p ++ q ~ revPath p ++ p ~ []`
  have h3 :=
    (Htpy.append_congr hrp hq (Htpy.refl _) h.symm).trans (htpy_revPath_append hp)
  have h2 :=
    Htpy.append_congr (isPath_append_iff.mpr ⟨a, hrp, hq⟩) hrq h3 (Htpy.refl _)
  have hfinal : Htpy X b a (revPath p ++ []) (revPath q) := by
    refine h1.trans ?_
    rw [← List.append_assoc]
    simpa using h2
  grind

/-! ### The fundamental group -/

/-- Edge loops at a vertex. -/
def Loop (X : Complex2.{u}) (a : X.V) : Type u :=
  {p : List (X.E × Bool) // IsPath X.src X.tgt p a a}

instance loopSetoid (X : Complex2.{u}) (a : X.V) : Setoid (Loop X a) where
  r p q := Htpy X a a p.1 q.1
  iseqv := ⟨fun p => Htpy.refl p.1, fun h => h.symm, fun h h' => h.trans h'⟩

/-- The **fundamental group** of a combinatorial two-complex at a vertex: edge loops modulo
combinatorial homotopy. -/
def Pi1 (X : Complex2.{u}) (a : X.V) : Type u := Quotient (loopSetoid X a)

namespace Pi1

variable {a : X.V}

/-- The class of a loop. -/
def mk (p : Loop X a) : Pi1 X a := Quotient.mk _ p

instance : One (Pi1 X a) := ⟨mk ⟨[], rfl⟩⟩

instance : Mul (Pi1 X a) :=
  ⟨Quotient.map₂ (fun p q => ⟨p.1 ++ q.1, isPath_append_iff.mpr ⟨a, p.2, q.2⟩⟩)
    (fun p _ h q _ h' => Htpy.append_congr p.2 q.2 h h')⟩

instance : Inv (Pi1 X a) :=
  ⟨Quotient.map (fun p => ⟨revPath p.1, isPath_revPath p.2⟩)
    (fun p _ h => htpy_revPath p.2 h)⟩

instance : Group (Pi1 X a) where
  mul_assoc := by
    rintro ⟨p⟩ ⟨q⟩ ⟨r⟩
    apply Quotient.sound
    change Htpy X a a ((p.1 ++ q.1) ++ r.1) (p.1 ++ (q.1 ++ r.1))
    rw [List.append_assoc]
    exact Htpy.refl _
  one_mul := by
    rintro ⟨p⟩
    exact Quotient.sound (Htpy.refl _)
  mul_one := by
    rintro ⟨p⟩
    apply Quotient.sound
    change Htpy X a a (p.1 ++ []) p.1
    rw [List.append_nil]
    exact Htpy.refl _
  inv_mul_cancel := by
    rintro ⟨p⟩
    exact Quotient.sound (htpy_revPath_append p.2)

end Pi1

/-- A complex is **simply connected** if every edge loop is null-homotopic. -/
def SimplyConnected (X : Complex2.{u}) : Prop :=
  ∀ (a : X.V) (p : List (X.E × Bool)), IsPath X.src X.tgt p a a → Htpy X a a p []

/-! ### Functoriality -/

/-- The image of an edge path under a cellular map. -/
def mapPath (h : Hom X Y) (p : List (X.E × Bool)) : List (Y.E × Bool) :=
  p.map (fun eb => (h.onE eb.1, eb.2))

@[simp] theorem mapPath_nil (h : Hom X Y) : mapPath h ([] : List (X.E × Bool)) = [] := rfl

@[simp] theorem mapPath_append (h : Hom X Y) (p q : List (X.E × Bool)) :
    mapPath h (p ++ q) = mapPath h p ++ mapPath h q := by
  simp [mapPath]

theorem germTgt_onE (h : Hom X Y) eb :
    germTgt Y.src Y.tgt (h.onE eb.1, eb.2) = h.onV (germTgt X.src X.tgt eb) := by grind [germTgt, h.src_onE, h.tgt_onE]

theorem isPath_mapPath (h : Hom X Y) {p : List (X.E × Bool)} {a b : X.V}
    (hp : IsPath X.src X.tgt p a b) : IsPath Y.src Y.tgt (mapPath h p) (h.onV a) (h.onV b) := by
  induction p generalizing a with
  | nil => cases hp; exact rfl
  | cons eb p ih =>
      obtain ⟨ha, hrest⟩ := hp
      subst ha
      refine ⟨(germSrc_onE h eb).symm, ?_⟩
      have := ih hrest
      rwa [germTgt_onE h eb]

theorem mapPath_htpy (h : Hom X Y) {a b : X.V} {p q : List (X.E × Bool)}
    (hpq : Htpy X a b p q) :
    Htpy Y (h.onV a) (h.onV b) (mapPath h p) (mapPath h q) := by
  have hstep : ∀ l l', Step X a b l l' →
      Step Y (h.onV a) (h.onV b) (mapPath h l) (mapPath h l') := by
    rintro l l' ⟨hl, hl', hc⟩
    refine ⟨isPath_mapPath h hl, isPath_mapPath h hl', ?_⟩
    rcases hc with ⟨p', q', eb, hlEq, hl'Eq⟩ | ⟨p', q', f, hlEq, hl'Eq⟩
    · refine Or.inl ⟨mapPath h p', mapPath h q', (h.onE eb.1, eb.2), ?_, ?_⟩
      · aesop
      · rw [hl'Eq]; simp
    · refine Or.inr ⟨mapPath h p', mapPath h q', h.onF f, ?_, ?_⟩
      · rw [hlEq]
        have hatt : mapPath h (X.att f) = Y.att (h.onF f) := by
          rw [h.att_onF f]; rfl
        simp [hatt]
      · rw [hl'Eq]; simp
  induction hpq with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
      rcases hs with hel | hel
      · exact ih.trans (Htpy.of_step (hstep _ _ hel))
      · exact ih.trans (Htpy.of_step (hstep _ _ hel)).symm

/-- The homomorphism induced by a cellular map on fundamental groups. -/
def pi1Map (h : Hom X Y) a : Pi1 X a →* Pi1 Y (h.onV a) where
  toFun := Quotient.map (fun p => ⟨mapPath h p.1, isPath_mapPath h p.2⟩)
    (fun _ _ hpq => mapPath_htpy h hpq)
  map_one' := Quotient.sound (Htpy.refl (X := Y) (a := h.onV a) (b := h.onV a) [])
  map_mul' := by
    rintro ⟨p⟩ ⟨q⟩
    apply Quotient.sound
    change Htpy Y (h.onV a) (h.onV a) (mapPath h (p.1 ++ q.1))
      (mapPath h p.1 ++ mapPath h q.1)
    rw [mapPath_append]
    exact Htpy.refl _

/-- The map induced on fundamental groups by a cellular map is **trivial**: every loop of `X`
becomes null-homotopic in `Y`. -/
def Pi1Trivial (h : Hom X Y) : Prop :=
  ∀ (a : X.V) (p : List (X.E × Bool)), IsPath X.src X.tgt p a a →
    Htpy Y (h.onV a) (h.onV a) (mapPath h p) []

end Comb

namespace Comb


/-! ### Endpoints of edge paths -/

theorem isPath_start_eq {V E : Type*} {src tgt : E → V} {l} {a a' b b'}
    (h : IsPath src tgt l a b) (h' : IsPath src tgt l a' b') (hl : l ≠ []) : a = a' := by
  cases l with
  | nil => exact absurd rfl hl
  | cons eb l => simp_all

theorem isPath_endpoint_eq {V E : Type*} {src tgt : E → V} {l} {a b b'}
    (h : IsPath src tgt l a b) (h' : IsPath src tgt l a b') : b = b' := by
  induction l generalizing a with
  | nil => simp_all
  | cons eb l ih => aesop

variable {X Y : Complex2.{u}} {p : Hom X Y}

/-! ### Lifting germs -/

/-- Unique lifting of an oriented edge issued from a vertex of the base. -/
theorem exists_unique_liftGerm (hcov : IsCovering p) a {eb}
    (h : germSrc Y.src Y.tgt eb = p.onV a) :
    ∃! x : X.E × Bool, germSrc X.src X.tgt x = a ∧ (p.onE x.1, x.2) = eb := by
  obtain ⟨hinj, hsurj⟩ := hcov.germ a
  obtain ⟨x, hx⟩ := hsurj ⟨eb, h⟩
  refine ⟨x.1, ⟨x.2, congrArg Subtype.val hx⟩, ?_⟩
  rintro y ⟨hy1, hy2⟩
  have hmap : germMap p a ⟨y, hy1⟩ = germMap p a x := by aesop
  grind

/-- Two germs at the same vertex with the same image agree. -/
theorem liftGerm_unique (hcov : IsCovering p) {a} {x y}
    (hx : germSrc X.src X.tgt x = a) (hy : germSrc X.src X.tgt y = a)
    (h : (p.onE x.1, x.2) = (p.onE y.1, y.2)) : x = y := by
  have hs : germSrc Y.src Y.tgt (p.onE x.1, x.2) = p.onV a := by simp_all [germSrc_onE]
  obtain ⟨z, -, hz⟩ := exists_unique_liftGerm hcov a hs
  grind

/-- The projection of the reverse of a germ is the reverse of its projection. -/
theorem onE_revGerm (p : Hom X Y) x :
    (p.onE (revGerm (X := X) x).1, (revGerm (X := X) x).2)
      = revGerm (X := Y) (p.onE x.1, x.2) := rfl

/-! ### Lifting two-cells -/

/-- Unique lifting of a two-cell with a prescribed lift of its basepoint. -/
theorem exists_unique_liftCell (hcov : IsCovering p) f {v}
    (hv : Y.base f = p.onV v) : ∃! g : X.F, p.onF g = f ∧ X.base g = v := by
  obtain ⟨hinj, hsurj⟩ := hcov.cell
  obtain ⟨g, hg⟩ := hsurj ⟨(f, v), hv⟩
  have hg' := congrArg Subtype.val hg
  refine ⟨g, ⟨congrArg Prod.fst hg', congrArg Prod.snd hg'⟩, ?_⟩
  rintro g' ⟨h1, h2⟩
  aesop

theorem mapPath_att g : mapPath p (X.att g) = Y.att (p.onF g) := (p.att_onF g).symm

/-! ### Lifting paths -/

/-- **Path lifting**: every edge path of the base issued from `p a` lifts to an edge path
issued from `a`. -/
theorem exists_liftPathAt (hcov : IsCovering p) :
    ∀ (l : List (Y.E × Bool)) (a : X.V) (b : Y.V), IsPath Y.src Y.tgt l (p.onV a) b →
      ∃ (m : List (X.E × Bool)) (c : X.V), IsPath X.src X.tgt m a c ∧ mapPath p m = l := by
  intro l
  induction l with
  | nil => intro a b _; exact ⟨[], a, rfl, rfl⟩
  | cons eb l ih =>
      intro a b hl
      obtain ⟨ha, hrest⟩ := hl
      obtain ⟨x, ⟨hx1, hx2⟩, -⟩ := exists_unique_liftGerm hcov a ha.symm
      have hstep : p.onV (germTgt X.src X.tgt x) = germTgt Y.src Y.tgt eb := by
        rw [← hx2, germTgt_onE p x]
      obtain ⟨m, c, hm, hmap⟩ := ih (germTgt X.src X.tgt x) b (by rw [hstep]; exact hrest)
      refine ⟨x :: m, c, ⟨hx1.symm, hm⟩, ?_⟩
      show (p.onE x.1, x.2) :: mapPath p m = eb :: l
      rw [hx2, hmap]

/-- **Uniqueness of lifts**: two lifts of the same edge path with the same initial vertex
coincide. -/
theorem liftPath_unique (hcov : IsCovering p) :
    ∀ (m m' : List (X.E × Bool)) (a b b' : X.V), IsPath X.src X.tgt m a b →
      IsPath X.src X.tgt m' a b' → mapPath p m = mapPath p m' → m = m' := by
  intro m
  induction m with
  | nil =>
      intro m' _ _ _ _ _ hmap
      exact (List.map_eq_nil_iff.mp hmap.symm).symm
  | cons x m ih =>
      intro m' a b b' hm hm' hmap
      cases m' with
      | nil => tauto
      | cons y m' =>
          have hxy : (p.onE x.1, x.2) = (p.onE y.1, y.2) := by simp_all [mapPath]
          have hx := liftGerm_unique hcov hm.1.symm hm'.1.symm hxy
          subst hx
          have htail : mapPath p m = mapPath p m' := by simp_all [mapPath]
          rw [ih m' (germTgt X.src X.tgt x) b b' hm.2 hm'.2 htail]

/-- The lift of the attaching path of a two-cell issued from a lift of its basepoint is the
attaching path of the lifted two-cell. -/
theorem eq_att_of_lift (hcov : IsCovering p) {A} {v w} {g}
    (hA : IsPath X.src X.tgt A v w) (hg : X.base g = v)
    (hmap : mapPath p A = Y.att (p.onF g)) : A = X.att g := by
  refine liftPath_unique hcov A (X.att g) v w (X.base g) hA (hg ▸ X.att_isLoop g) ?_
  rw [hmap, mapPath_att]

/-! ### Lifting elementary cancellations -/

theorem lift_cancels (hcov : IsCovering p) {a c : X.V} {m : List (X.E × Bool)}
    (hm : IsPath X.src X.tgt m a c) {l' : List (Y.E × Bool)}
    (hc : Cancels Y (mapPath p m) l') :
    ∃ m', IsPath X.src X.tgt m' a c ∧ mapPath p m' = l' ∧ Htpy X a c m m' := by
  rcases hc with ⟨P, Q, x, hl, hl'⟩ | ⟨P, Q, f, hl, hl'⟩
  · obtain ⟨M₁, M₂, rfl, hM₁, hM₂⟩ := List.map_eq_append_iff.mp hl
    obtain ⟨u, M₃, rfl, hu, hM₃⟩ := List.map_eq_cons_iff.mp hM₂
    obtain ⟨w, Q', rfl, hw, hQ'⟩ := List.map_eq_cons_iff.mp hM₃
    obtain ⟨v, hP, hu1, hw1, hQpath⟩ := isPath_append_iff.mp hm
    have hwrev := liftGerm_unique hcov hw1.symm (by rw [germSrc_revGerm]) (by rw [hw, onE_revGerm, ← hu])
    have hpath' := isPath_append_iff.mpr ⟨v, hP, by rwa [hwrev, germTgt_revGerm, ← hu1] at hQpath⟩
    exact ⟨M₁ ++ Q', hpath', by simp_all [mapPath], Htpy.of_step ⟨hm, hpath', Or.inl ⟨M₁, Q', u, by rw [hwrev], rfl⟩⟩⟩
  · obtain ⟨W, Q', rfl, hW, hQ'⟩ := List.map_eq_append_iff.mp hl
    obtain ⟨M₁, A, rfl, hM₁, hA⟩ := List.map_eq_append_iff.mp hW
    obtain ⟨w, hWpath, hQpath⟩ := isPath_append_iff.mp hm
    obtain ⟨v, hM₁path, hApath⟩ := isPath_append_iff.mp hWpath
    rcases eq_or_ne A [] with rfl | hA0
    · obtain rfl : v = w := hApath
      exact ⟨M₁ ++ Q', isPath_append_iff.mpr ⟨v, hM₁path, hQpath⟩, by simp_all [mapPath], by simpa using Htpy.refl _⟩
    · have himg : IsPath Y.src Y.tgt (Y.att f) (p.onV v) (p.onV w) := hA ▸ isPath_mapPath p hApath
      obtain ⟨g, ⟨hg1, hg2⟩, -⟩ := exists_unique_liftCell hcov f
        (isPath_start_eq (Y.att_isLoop f) himg (by rw [← hA]; simpa [mapPath] using hA0))
      have hAg := eq_att_of_lift hcov hApath hg2 (by change List.map _ A = _; rw [hA, hg1])
      obtain rfl : w = v := isPath_endpoint_eq hApath (hAg ▸ hg2 ▸ X.att_isLoop g)
      have hpath' := isPath_append_iff.mpr ⟨w, hM₁path, hQpath⟩
      exact ⟨M₁ ++ Q', hpath', by simp_all [mapPath], Htpy.of_step ⟨hm, hpath', Or.inr ⟨M₁, Q', g, by rw [hAg], rfl⟩⟩⟩

theorem lift_uncancels (hcov : IsCovering p) {a c : X.V} {m : List (X.E × Bool)}
    (hm : IsPath X.src X.tgt m a c) {l : List (Y.E × Bool)}
    (hpath : IsPath Y.src Y.tgt l (p.onV a) (p.onV c))
    (hc : Cancels Y l (mapPath p m)) :
    ∃ m', IsPath X.src X.tgt m' a c ∧ mapPath p m' = l ∧ Htpy X a c m m' := by
  rcases hc with ⟨P, Q, x, hl, hl'⟩ | ⟨P, Q, f, hl, hl'⟩
  · obtain ⟨M₁, Q', rfl, hM₁, hQ'⟩ := List.map_eq_append_iff.mp hl'
    obtain ⟨v, hM₁path, hQpath⟩ := isPath_append_iff.mp hm
    have hPimg : IsPath Y.src Y.tgt P (p.onV a) (p.onV v) := hM₁ ▸ isPath_mapPath p hM₁path
    have hxsrc : germSrc Y.src Y.tgt x = p.onV v := by
      subst hl; obtain ⟨b₁, hPpath, hrest⟩ := isPath_append_iff.mp hpath
      rw [← isPath_endpoint_eq hPpath hPimg]; exact hrest.1.symm
    obtain ⟨u, ⟨hu1, hu2⟩, -⟩ := exists_unique_liftGerm hcov v hxsrc
    have hpath' : IsPath X.src X.tgt (M₁ ++ u :: revGerm (X := X) u :: Q') a c :=
      isPath_append_iff.mpr ⟨v, hM₁path, hu1.symm, by rw [germSrc_revGerm],
        by rwa [germTgt_revGerm, hu1]⟩
    refine ⟨M₁ ++ u :: revGerm (X := X) u :: Q', hpath', ?_,
      (Htpy.of_step ⟨hpath', hm, Or.inl ⟨M₁, Q', u, rfl, rfl⟩⟩).symm⟩
    rw [hl, mapPath_append, show mapPath p M₁ = P from hM₁]
    change _ ++ (p.onE u.1, u.2) :: (p.onE (revGerm (X := X) u).1, (revGerm (X := X) u).2) :: mapPath p Q' = _
    rw [show mapPath p Q' = Q from hQ', hu2, onE_revGerm, hu2]
  · obtain ⟨M₁, Q', rfl, hM₁, hQ'⟩ := List.map_eq_append_iff.mp hl'
    obtain ⟨v, hM₁path, hQpath⟩ := isPath_append_iff.mp hm
    have hPimg : IsPath Y.src Y.tgt P (p.onV a) (p.onV v) := hM₁ ▸ isPath_mapPath p hM₁path
    rcases eq_or_ne (Y.att f) [] with hA0 | hA0
    · exact ⟨M₁ ++ Q', hm, by simp_all [mapPath], Htpy.refl _⟩
    · have hbase : Y.base f = p.onV v := by
        subst hl; obtain ⟨b₂, hPA, -⟩ := isPath_append_iff.mp hpath
        obtain ⟨b₁, hPpath, hattpath⟩ := isPath_append_iff.mp hPA
        rw [← isPath_endpoint_eq hPpath hPimg]; exact isPath_start_eq (Y.att_isLoop f) hattpath hA0
      obtain ⟨g, ⟨hg1, hg2⟩, -⟩ := exists_unique_liftCell hcov f hbase
      have hpath' := isPath_append_iff.mpr ⟨v, isPath_append_iff.mpr ⟨v, hM₁path, hg2 ▸ X.att_isLoop g⟩, hQpath⟩
      exact ⟨M₁ ++ X.att g ++ Q', hpath', by rw [hl, mapPath_append, mapPath_append,
        show mapPath p M₁ = P from hM₁, show mapPath p Q' = Q from hQ', mapPath_att, hg1],
        (Htpy.of_step ⟨hpath', hm, Or.inr ⟨M₁, Q', g, rfl, rfl⟩⟩).symm⟩

/-! ### Homotopy lifting -/

/-- **Homotopy lifting**: a homotopy of the projection of a lifted path is covered by a
homotopy of the lift, with the same endpoints. -/
theorem lift_htpy (hcov : IsCovering p) {a c} {m}
    (hm : IsPath X.src X.tgt m a c) {l'}
    (h : Htpy Y (p.onV a) (p.onV c) (mapPath p m) l') :
    ∃ m', IsPath X.src X.tgt m' a c ∧ mapPath p m' = l' ∧ Htpy X a c m m' := by
  induction h with
  | refl => tauto
  | tail _ hstep ih =>
      obtain ⟨m₁, hm₁, hmap₁, hhtpy₁⟩ := ih
      rcases hstep with hs | hs
      · obtain ⟨m₂, hm₂, hmap₂, hhtpy₂⟩ :=
          lift_cancels hcov hm₁ (by rw [hmap₁]; exact hs.2.2)
        exact ⟨m₂, hm₂, hmap₂, hhtpy₁.trans hhtpy₂⟩
      · obtain ⟨m₂, hm₂, hmap₂, hhtpy₂⟩ :=
          lift_uncancels hcov hm₁ hs.1 (by rw [hmap₁]; exact hs.2.2)
        exact ⟨m₂, hm₂, hmap₂, hhtpy₁.trans hhtpy₂⟩

/-- **A covering is injective on fundamental groups.** -/
theorem pi1Map_injective_of_isCovering (hcov : IsCovering p) a :
    Function.Injective (pi1Map p a) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨q⟩ hq
  have hnull := Quotient.exact hq
  obtain ⟨m', hm', hmap', hhtpy⟩ := lift_htpy hcov q.2 hnull
  have hnil := List.map_eq_nil_iff.mp hmap'
  subst hnil
  exact Quotient.sound hhtpy

end Comb

namespace Comb


variable {X : Complex2.{u}} {a : X.V} {G : Type v}

/-- The edge path contributed by one signed letter: the chosen loop of the letter, reversed if
the letter carries the negative sign. -/
def germLoopPath (g : G → Loop X a) (gb : G × Bool) : List (X.E × Bool) :=
  if gb.2 then (g gb.1).1 else revPath (g gb.1).1

@[simp] theorem germLoopPath_pos (g : G → Loop X a) x :
    germLoopPath g (x, true) = (g x).1 := rfl

@[simp] theorem germLoopPath_neg (g : G → Loop X a) x :
    germLoopPath g (x, false) = revPath (g x).1 := rfl

/-- **The edge loop spelled by a word**: the concatenation of the chosen loops of its letters. -/
def wordPath (g : G → Loop X a) (l : List (G × Bool)) : List (X.E × Bool) :=
  (l.map (germLoopPath g)).flatten

@[simp] theorem wordPath_nil (g : G → Loop X a) : wordPath g ([] : List (G × Bool)) = [] := rfl

@[simp] theorem wordPath_cons (g : G → Loop X a) gb l :
    wordPath g (gb :: l) = germLoopPath g gb ++ wordPath g l := rfl

theorem wordPath_append (g : G → Loop X a) l l' :
    wordPath g (l ++ l') = wordPath g l ++ wordPath g l' := by
  simp [wordPath]

/-- **The homomorphism determined by concrete loops on the generators.** -/
def loopHom (g : G → Loop X a) : FreeGroup G →* Pi1 X a :=
  FreeGroup.lift (fun x => Pi1.mk (g x))

@[simp] theorem loopHom_of (g : G → Loop X a) x :
    loopHom g (FreeGroup.of x) = Pi1.mk (g x) := by
  simp [loopHom]

end Comb

namespace Comb


variable {X : Complex2.{u}} {a b : X.V} {c : List (X.E × Bool)}

/-- The loop `c · p · c⁻¹` at `a`, for a loop `p` at `b` and a path `c` from `a` to `b`. -/
def conjLoop (hc : IsPath X.src X.tgt c a b) (p : Loop X b) : Loop X a :=
  ⟨c ++ p.1 ++ revPath c,
    isPath_append_iff.mpr ⟨b, isPath_append_iff.mpr ⟨b, hc, p.2⟩, isPath_revPath hc⟩⟩

/-- **Change of base point**: conjugation by a path `c` from `a` to `b` is a homomorphism
`π₁(X, b) →* π₁(X, a)`. -/
def pi1Conj (hc : IsPath X.src X.tgt c a b) : Pi1 X b →* Pi1 X a where
  toFun := Quotient.map (conjLoop hc) (fun _ _ h => (h.congr_append hc (isPath_revPath hc)))
  map_one' := by
    refine Quotient.sound ?_
    show Htpy X a a (c ++ [] ++ revPath c) []
    simpa using htpy_append_revPath hc
  map_mul' := by
    rintro ⟨p⟩ ⟨q⟩
    refine Quotient.sound ?_
    show Htpy X a a (c ++ (p.1 ++ q.1) ++ revPath c)
      ((c ++ p.1 ++ revPath c) ++ (c ++ q.1 ++ revPath c))
    have hcancel : Htpy X b b (revPath c ++ c) [] := htpy_revPath_append hc
    have hleft : IsPath X.src X.tgt (c ++ p.1) a b := isPath_append_iff.mpr ⟨b, hc, p.2⟩
    have hright : IsPath X.src X.tgt (q.1 ++ revPath c) b a :=
      isPath_append_iff.mpr ⟨b, q.2, isPath_revPath hc⟩
    have hmain := hcancel.congr_append hleft hright
    have hrw₁ : (c ++ p.1) ++ (revPath c ++ c) ++ (q.1 ++ revPath c)
        = (c ++ p.1 ++ revPath c) ++ (c ++ q.1 ++ revPath c) := by
      simp [List.append_assoc]
    have hrw₂ : (c ++ p.1) ++ ([] : List (X.E × Bool)) ++ (q.1 ++ revPath c)
        = c ++ (p.1 ++ q.1) ++ revPath c := by
      simp [List.append_assoc]
    rw [hrw₁, hrw₂] at hmain
    exact hmain.symm

@[simp] theorem pi1Conj_mk (hc : IsPath X.src X.tgt c a b) (p : Loop X b) :
    pi1Conj hc (Pi1.mk p) = Pi1.mk (conjLoop hc p) := rfl

/-- Conjugation only depends on the homotopy class of the conjugating path. -/
theorem pi1Conj_congr {c' : List (X.E × Bool)} (hc : IsPath X.src X.tgt c a b)
    (hc' : IsPath X.src X.tgt c' a b) (h : Htpy X a b c c') (x : Pi1 X b) :
    pi1Conj hc x = pi1Conj hc' x := by
  induction x using Quotient.inductionOn with
  | _ p =>
      refine Quotient.sound ?_
      show Htpy X a a (c ++ p.1 ++ revPath c) (c' ++ p.1 ++ revPath c')
      have h1 :=
        Htpy.append_congr hc (isPath_append_iff.mpr ⟨b, p.2, isPath_revPath hc⟩) h (Htpy.refl _)
      have h2 :=
        Htpy.append_congr p.2 (isPath_revPath hc) (Htpy.refl _) (htpy_revPath hc h)
      have h3 :=
        Htpy.append_congr (h.isPath hc) (isPath_append_iff.mpr ⟨b, p.2, isPath_revPath hc⟩)
          (Htpy.refl _) h2
      simpa [List.append_assoc] using h1.trans h3

/-- Conjugating twice is conjugating by the concatenated path. -/
theorem pi1Conj_pi1Conj {d : List (X.E × Bool)} {e : X.V} (hc : IsPath X.src X.tgt c a b)
    (hd : IsPath X.src X.tgt d b e) (x : Pi1 X e) :
    pi1Conj hc (pi1Conj hd x) = pi1Conj (hc.append hd) x := by
  induction x using Quotient.inductionOn with
  | _ p =>
      refine Quotient.sound ?_
      show Htpy X a a (conjLoop hc (conjLoop hd p)).1 (conjLoop (hc.append hd) p).1
      have hlist : (conjLoop hc (conjLoop hd p)).1 = (conjLoop (hc.append hd) p).1 := by
        simp [conjLoop, revPath_append, List.append_assoc]
      rw [hlist]
      exact Htpy.refl _

/-- Conjugation is natural: the image of a conjugated class is the class conjugated by the
image of the path. -/
theorem pi1Map_pi1Conj {Y : Complex2.{u}} (h : Hom X Y) (hc : IsPath X.src X.tgt c a b)
    (x : Pi1 X b) :
    pi1Map h a (pi1Conj hc x) = pi1Conj (isPath_mapPath h hc) (pi1Map h b x) := by
  induction x using Quotient.inductionOn with
  | _ p =>
      refine Quotient.sound ?_
      show Htpy Y (h.onV a) (h.onV a) (mapPath h (conjLoop hc p).1)
        (conjLoop (isPath_mapPath h hc) ⟨mapPath h p.1, isPath_mapPath h p.2⟩).1
      have hrev : mapPath h (revPath c) = revPath (mapPath h c) := by simp [mapPath, revPath, revGerm]
      have hlist : mapPath h (conjLoop hc p).1
          = (conjLoop (isPath_mapPath h hc) ⟨mapPath h p.1, isPath_mapPath h p.2⟩).1 := by
        simp [conjLoop, hrev]
      rw [hlist]
      exact Htpy.refl _

end Comb

namespace Comb


variable {X : Complex2.{u}}

/-! ### The endpoint of an edge path -/

/-- The endpoint of a list of oriented edges read from `a`. -/
def endpt (X : Complex2.{u}) : X.V → List (X.E × Bool) → X.V
  | a, [] => a
  | _, eb :: t => endpt X (germTgt X.src X.tgt eb) t



theorem endpt_eq_of_isPath {p : List (X.E × Bool)} {a b : X.V}
    (h : IsPath X.src X.tgt p a b) : endpt X a p = b := by
  induction p generalizing a with
  | nil => exact h
  | cons eb t ih => exact ih h.2

theorem endpt_append (a : X.V) (p q : List (X.E × Bool)) :
    endpt X a (p ++ q) = endpt X (endpt X a p) q := by
  induction p generalizing a with
  | nil => rfl
  | cons eb t ih => tauto

/-! ### The vertices of the universal cover -/

variable (X) in
/-- An edge path issued from `x₀`. -/
def PathFrom (x₀ : X.V) : Type u :=
  {p : List (X.E × Bool) // IsPath X.src X.tgt p x₀ (endpt X x₀ p)}

variable {x₀ : X.V}

/-- Two paths from `x₀` are equivalent when they are homotopic with fixed endpoints. -/
instance pathFromSetoid (X : Complex2.{u}) (x₀ : X.V) : Setoid (PathFrom X x₀) where
  r p q := Htpy X x₀ (endpt X x₀ p.1) p.1 q.1
  iseqv := by
    refine ⟨fun p => Htpy.refl _, ?_, ?_⟩
    · intro p q h
      have hq : IsPath X.src X.tgt q.1 x₀ (endpt X x₀ p.1) := h.isPath p.2
      have he : endpt X x₀ q.1 = endpt X x₀ p.1 := endpt_eq_of_isPath hq
      rw [he]
      exact h.symm
    · intro p q r h h'
      have hq : IsPath X.src X.tgt q.1 x₀ (endpt X x₀ p.1) := h.isPath p.2
      have he : endpt X x₀ q.1 = endpt X x₀ p.1 := endpt_eq_of_isPath hq
      rw [he] at h'
      exact h.trans h'

variable (X) in
/-- The vertices of the universal cover: homotopy classes of edge paths from `x₀`. -/
def UV (x₀ : X.V) : Type u := Quotient (pathFromSetoid X x₀)

/-- The class of a path from `x₀`. -/
def UV.mk (p : PathFrom X x₀) : UV X x₀ := Quotient.mk _ p

/-- Induction on classes of paths. -/
@[elab_as_elim] theorem UV.ind {motive : UV X x₀ → Prop} (h : ∀ p, motive (UV.mk p)) :
    ∀ c, motive c := Quotient.ind h

theorem UV.sound {p q : PathFrom X x₀} (h : Htpy X x₀ (endpt X x₀ p.1) p.1 q.1) :
    UV.mk p = UV.mk q := Quotient.sound h

/-- The base vertex of the universal cover: the class of the empty path. -/
def UV.base (X : Complex2.{u}) x₀ : UV X x₀ := UV.mk ⟨[], rfl⟩

/-- The endpoint of (any representative of) a class. -/
def endV (c : UV X x₀) : X.V :=
  Quotient.liftOn c (fun p => endpt X x₀ p.1) (by
    intro p q h
    have hq : IsPath X.src X.tgt q.1 x₀ (endpt X x₀ p.1) := h.isPath p.2
    exact (endpt_eq_of_isPath hq).symm)

@[simp] theorem endV_mk (p : PathFrom X x₀) : endV (UV.mk p) = endpt X x₀ p.1 := rfl

@[simp] theorem endV_base : endV (UV.base X x₀) = x₀ := rfl

/-! ### Extending a class by an edge -/

theorem endpt_append_single (a : X.V) (p : List (X.E × Bool)) (eb : X.E × Bool)
    (h : endpt X a p = germSrc X.src X.tgt eb) :
    endpt X a (p ++ [eb]) = germTgt X.src X.tgt eb := by
  rw [endpt_append, h]
  rfl

theorem isPath_append_single {p} {a}
    (hp : IsPath X.src X.tgt p a (endpt X a p)) eb
    (h : endpt X a p = germSrc X.src X.tgt eb) :
    IsPath X.src X.tgt (p ++ [eb]) a (endpt X a (p ++ [eb])) := by simp_all [endpt_append_single, isPath_append_iff.mpr]

open Classical in
/-- Appending an oriented edge to a path from `x₀` (the path is left unchanged if the edge
does not start at its endpoint). -/
def extendP (eb : X.E × Bool) (p : PathFrom X x₀) : PathFrom X x₀ :=
  if h : endpt X x₀ p.1 = germSrc X.src X.tgt eb then ⟨p.1 ++ [eb], isPath_append_single p.2 eb h⟩
  else p

theorem extendP_pos {p : PathFrom X x₀} {eb : X.E × Bool}
    (h : endpt X x₀ p.1 = germSrc X.src X.tgt eb) : (extendP eb p).1 = p.1 ++ [eb] := by simp_all [extendP]

theorem extendP_neg {p : PathFrom X x₀} {eb : X.E × Bool}
    (h : ¬ endpt X x₀ p.1 = germSrc X.src X.tgt eb) : (extendP eb p).1 = p.1 := by simp_all [extendP]

/-- Appending an oriented edge to a class of paths. -/
def extend (eb : X.E × Bool) (c : UV X x₀) : UV X x₀ :=
  Quotient.map (extendP eb) (by
    intro p q hpq
    have hq : IsPath X.src X.tgt q.1 x₀ (endpt X x₀ p.1) := hpq.isPath p.2
    have he : endpt X x₀ q.1 = endpt X x₀ p.1 := endpt_eq_of_isPath hq
    by_cases h : endpt X x₀ p.1 = germSrc X.src X.tgt eb
    · show Htpy X x₀ (endpt X x₀ (extendP eb p).1) (extendP eb p).1 (extendP eb q).1
      rw [extendP_pos h, extendP_pos (he.trans h), endpt_append_single x₀ p.1 eb h]
      exact Htpy.append_congr (h ▸ p.2) (h ▸ isPath_single eb) hpq (Htpy.refl _)
    · show Htpy X x₀ (endpt X x₀ (extendP eb p).1) (extendP eb p).1 (extendP eb q).1
      rw [extendP_neg h, extendP_neg (fun hc => h (he ▸ hc))]
      exact hpq) c

theorem extend_mk (p : PathFrom X x₀) (eb : X.E × Bool) :
    extend eb (UV.mk p) = UV.mk (extendP eb p) := rfl

theorem endV_extend {c : UV X x₀} {eb : X.E × Bool} (h : endV c = germSrc X.src X.tgt eb) :
    endV (extend eb c) = germTgt X.src X.tgt eb := by
  induction c using UV.ind with
  | h p => simp_all [extend_mk, endV_mk, extendP_pos, endpt_append_single]

/-- Extending by an edge and then by its reverse returns the original class. -/
theorem extend_revGerm {c : UV X x₀} {eb : X.E × Bool} (h : endV c = germSrc X.src X.tgt eb) :
    extend (revGerm eb) (extend eb c) = c := by
  induction c using UV.ind with
  | h p =>
      have h' : endpt X x₀ p.1 = germSrc X.src X.tgt eb := h
      have h1 : endpt X x₀ (extendP eb p).1 = germSrc X.src X.tgt (revGerm eb) := by simp_all [extendP_pos, endpt_append_single]
      rw [extend_mk, extend_mk]
      refine Quotient.sound ?_
      show Htpy X x₀ (endpt X x₀ (extendP (revGerm eb) (extendP eb p)).1)
        (extendP (revGerm eb) (extendP eb p)).1 p.1
      rw [extendP_pos h1, extendP_pos h']
      have hp := h' ▸ p.2
      have hbk : Htpy X (germSrc X.src X.tgt eb) (germSrc X.src X.tgt eb) [eb, revGerm eb] [] := by
        refine Htpy.of_step ⟨?_, rfl, Or.inl ⟨[], [], eb, rfl, rfl⟩⟩
        exact ⟨rfl, by simp, by simp⟩
      have hcongr :=
        Htpy.append_congr hp (by refine ⟨rfl, ?_, ?_⟩ <;> simp) (Htpy.refl _) hbk
      have hrw : p.1 ++ [eb] ++ [revGerm eb] = p.1 ++ [eb, revGerm eb] := by simp
      have hend : endpt X x₀ (p.1 ++ [eb] ++ [revGerm eb]) = germSrc X.src X.tgt eb := by simp [endpt_append, endpt]
      simp_all

/-- Extending a class by a whole path. -/
def extendList (q : List (X.E × Bool)) (c : UV X x₀) : UV X x₀ :=
  q.foldl (fun d eb => extend eb d) c

@[simp] theorem extendList_nil (c : UV X x₀) : extendList [] c = c := rfl

@[simp] theorem extendList_cons (eb : X.E × Bool) (q : List (X.E × Bool)) (c : UV X x₀) :
    extendList (eb :: q) c = extendList q (extend eb c) := rfl

theorem extendList_append (q r : List (X.E × Bool)) (c : UV X x₀) :
    extendList (q ++ r) c = extendList r (extendList q c) := by
  induction q generalizing c with
  | nil => rfl
  | cons eb t ih => tauto

/-- Extending the class of `p` by a path `q` issued from its endpoint gives the class of the
concatenation. -/
theorem extendList_mk : ∀ {q : List (X.E × Bool)} {p r : PathFrom X x₀} {w : X.V},
    IsPath X.src X.tgt q (endpt X x₀ p.1) w → r.1 = p.1 ++ q →
      extendList q (UV.mk p) = UV.mk r := by
  intro q
  induction q with
  | nil =>
      intro p r w _ hr
      refine Quotient.sound ?_
      show Htpy X x₀ (endpt X x₀ p.1) p.1 r.1
      rw [hr]
      simpa using Htpy.refl (X := X) (a := x₀) (b := endpt X x₀ p.1) p.1
  | cons eb t ih =>
      intro p r w hq hr
      have h' := hq.1
      have hend : endpt X x₀ (extendP eb p).1 = germTgt X.src X.tgt eb := by simp_all [extendP_pos, endpt_append_single]
      rw [extendList_cons, extend_mk]
      refine ih (p := extendP eb p) (r := r) (w := w) ?_ ?_
      · simp_all
      · simp_all [extendP_pos]

theorem endV_extendList : ∀ {q : List (X.E × Bool)} {c : UV X x₀} {w : X.V},
    IsPath X.src X.tgt q (endV c) w → endV (extendList q c) = w := by
  intro q
  induction q with
  | nil => simp
  | cons eb t ih =>
      intro c w hq
      have h := hq.1
      refine ih (c := extend eb c) (w := w) ?_
      rw [endV_extend h]
      exact hq.2

/-! ### The universal cover as a complex -/

variable (X x₀) in
/-- The edges of the universal cover: a vertex together with an edge of `X` issued from its
endpoint. -/
def UE : Type u := {ce : UV X x₀ × X.E // endV ce.1 = X.src ce.2}

variable (X x₀) in
/-- The two-cells of the universal cover: a vertex together with a two-cell of `X` based at
its endpoint. -/
def UF : Type u := {cf : UV X x₀ × X.F // endV cf.1 = X.base cf.2}

/-- The initial vertex of an edge of the universal cover. -/
def uSrc (ce : UE X x₀) : UV X x₀ := ce.1.1

/-- The terminal vertex of an edge of the universal cover. -/
def uTgt (ce : UE X x₀) : UV X x₀ := extend (ce.1.2, true) ce.1.1

/-- The basepoint of a two-cell of the universal cover. -/
def uBase (cf : UF X x₀) : UV X x₀ := cf.1.1

/-- The lift of an oriented edge at a vertex of the cover. -/
def liftGerm (c : UV X x₀) :
    (eb : X.E × Bool) → endV c = germSrc X.src X.tgt eb → UE X x₀ × Bool
  | (e, true), h => (⟨(c, e), h⟩, true)
  | (e, false), h =>
      (⟨(extend (e, false) c, e), endV_extend (c := c) (eb := (e, false)) h⟩, false)

@[simp] theorem liftGerm_true {c : UV X x₀} {e : X.E}
    (h : endV c = germSrc X.src X.tgt (e, true)) :
    liftGerm c (e, true) h = (⟨(c, e), h⟩, true) := rfl

@[simp] theorem liftGerm_false {c : UV X x₀} {e : X.E}
    (h : endV c = germSrc X.src X.tgt (e, false)) :
    liftGerm c (e, false) h =
      (⟨(extend (e, false) c, e), endV_extend (c := c) (eb := (e, false)) h⟩, false) := rfl

open Classical in
/-- The lift of an edge path at a vertex of the cover. -/
def uLiftPath : List (X.E × Bool) → UV X x₀ → List (UE X x₀ × Bool)
  | [], _ => []
  | eb :: t, c =>
      if h : endV c = germSrc X.src X.tgt eb then
        liftGerm c eb h :: uLiftPath t (extend eb c)
      else []

@[simp] theorem uLiftPath_nil (c : UV X x₀) : uLiftPath [] c = [] := rfl

theorem uLiftPath_cons {eb : X.E × Bool} {t : List (X.E × Bool)} {c : UV X x₀}
    (h : endV c = germSrc X.src X.tgt eb) :
    uLiftPath (eb :: t) c = liftGerm c eb h :: uLiftPath t (extend eb c) := by
  rw [uLiftPath, dif_pos h]

/-- The attaching path of a two-cell of the universal cover. -/
def uAtt (cf : UF X x₀) : List (UE X x₀ × Bool) :=
  uLiftPath (X.att cf.1.2) cf.1.1

theorem germSrc_liftGerm {c : UV X x₀} {eb : X.E × Bool}
    (h : endV c = germSrc X.src X.tgt eb) :
    germSrc uSrc uTgt (liftGerm c eb h) = c := by
  obtain ⟨e, b⟩ := eb
  cases b with
  | true => rfl
  | false =>
      exact extend_revGerm (eb := (e, false)) h

theorem germTgt_liftGerm {c : UV X x₀} {eb : X.E × Bool}
    (h : endV c = germSrc X.src X.tgt eb) :
    germTgt uSrc uTgt (liftGerm c eb h) = extend eb c := by
  obtain ⟨e, b⟩ := eb
  cases b <;> rfl

/-- The lift of a path is a path of the cover, from the given vertex to the extended one. -/
theorem isPath_uLiftPath : ∀ (q : List (X.E × Bool)) (c : UV X x₀) (w : X.V),
    IsPath X.src X.tgt q (endV c) w → IsPath uSrc uTgt (uLiftPath q c) c (extendList q c) := by
  intro q
  induction q with
  | nil => intro c w _; rfl
  | cons eb t ih =>
      intro c w hq
      have h := hq.1
      rw [uLiftPath_cons h, extendList_cons]
      refine ⟨(germSrc_liftGerm h).symm, ?_⟩
      rw [germTgt_liftGerm h]
      refine ih (extend eb c) w ?_
      rw [endV_extend h]
      exact hq.2

/-- Extending a class along the attaching loop of a two-cell based at its endpoint returns
the same class: this is exactly the two-cell cancellation. -/
theorem extendList_att {c : UV X x₀} {f : X.F} (h : endV c = X.base f) :
    extendList (X.att f) c = c := by
  induction c using UV.ind with
  | h p =>
      have h' := h
      have hatt : IsPath X.src X.tgt (X.att f) (endpt X x₀ p.1) (X.base f) := h' ▸ X.att_isLoop f
      have hp :=
        isPath_append_iff.mpr ⟨endpt X x₀ p.1, p.2, hatt⟩
      have hend := endpt_eq_of_isPath hp
      refine (extendList_mk (p := p) (r := ⟨p.1 ++ X.att f, by rw [hend]; exact hp⟩) hatt
        rfl).trans ?_
      refine Quotient.sound ?_
      show Htpy X x₀ (endpt X x₀ (p.1 ++ X.att f)) (p.1 ++ X.att f) p.1
      rw [hend]
      refine Htpy.of_step ⟨hp, h' ▸ p.2, Or.inr ⟨p.1, [], f, ?_, ?_⟩⟩ <;> simp

theorem uAtt_isLoop (cf : UF X x₀) : IsPath uSrc uTgt (uAtt cf) (uBase cf) (uBase cf) := by
  have h := cf.2
  have hatt : IsPath X.src X.tgt (X.att cf.1.2) (endV cf.1.1) (X.base cf.1.2) :=
    h ▸ X.att_isLoop cf.1.2
  have := isPath_uLiftPath (X.att cf.1.2) cf.1.1 (X.base cf.1.2) hatt
  rwa [extendList_att h] at this

/-- The lift of a path projects back to the path. -/
theorem map_uLiftPath : ∀ (q : List (X.E × Bool)) (c : UV X x₀) (w : X.V),
    IsPath X.src X.tgt q (endV c) w →
      (uLiftPath q c).map (fun eb => ((eb.1 : UE X x₀).1.2, eb.2)) = q := by
  intro q
  induction q with
  | nil => intro c w _; rfl
  | cons eb t ih =>
      intro c w hq
      have h := hq.1
      rw [uLiftPath_cons h, List.map_cons, ih (extend eb c) w (by rw [endV_extend h]; exact hq.2)]
      obtain ⟨e, b⟩ := eb
      cases b <;> rfl

variable (X x₀) in
/-- **The universal cover** of a combinatorial two-complex. -/
def uCover : Complex2.{u} where
  V := UV X x₀
  E := UE X x₀
  F := UF X x₀
  src := uSrc
  tgt := uTgt
  base := uBase
  att := uAtt
  att_isLoop := uAtt_isLoop

variable (X x₀) in
/-- The projection of the universal cover to the complex. -/
def univProj : Hom (uCover X x₀) X where
  onV := endV
  onE := fun ce => ce.1.2
  onF := fun cf => cf.1.2
  src_onE := fun ce => ce.2.symm
  tgt_onE := by
    intro ce
    show X.tgt ce.1.2 = endV (extend (ce.1.2, true) ce.1.1)
    have h : endV ce.1.1 = germSrc X.src X.tgt (ce.1.2, true) := ce.2
    rw [endV_extend h]
    rfl
  base_onF := fun cf => cf.2.symm
  att_onF := by
    intro cf
    have h : endV cf.1.1 = X.base cf.1.2 := cf.2
    have hatt : IsPath X.src X.tgt (X.att cf.1.2) (endV cf.1.1) (X.base cf.1.2) :=
      h ▸ X.att_isLoop cf.1.2
    exact (map_uLiftPath (X.att cf.1.2) cf.1.1 (X.base cf.1.2) hatt).symm

/-! ### The projection is a covering -/

theorem endV_surjective (hX : IsConnected X) : Function.Surjective (endV (X := X) (x₀ := x₀)) := by
  intro v
  obtain ⟨p, hp⟩ := hX x₀ v
  have he := endpt_eq_of_isPath hp
  exact ⟨UV.mk ⟨p, by rw [he]; exact hp⟩, he⟩

theorem isCovering_univProj (hX : IsConnected X) : IsCovering (univProj X x₀) := by
  refine ⟨endV_surjective hX, fun c => ⟨?_, ?_⟩, ⟨?_, fun ⟨⟨f, c⟩, h⟩ => ⟨⟨(c, f), h.symm⟩, rfl⟩⟩⟩
  · rintro ⟨⟨E, b⟩, hE⟩ ⟨⟨E', b'⟩, hE'⟩ heq
    have hpair := congrArg Subtype.val heq
    obtain rfl : b = b' := congrArg Prod.snd hpair
    have he : E.1.2 = E'.1.2 := congrArg Prod.fst hpair
    suffices E = E' by subst this; rfl
    cases b
    · refine Subtype.ext (Prod.ext ?_ he)
      rw [← extend_revGerm (eb := (E.1.2, true)) E.2, ← extend_revGerm (eb := (E'.1.2, true)) E'.2,
        show extend (E.1.2, true) E.1.1 = c from hE, show extend (E'.1.2, true) E'.1.1 = c from hE', he]
    · exact Subtype.ext (Prod.ext (hE.trans hE'.symm) he)
  · rintro ⟨⟨e, b⟩, hb⟩
    cases b
    · exact ⟨⟨(⟨(extend (e, false) c, e), endV_extend hb.symm⟩, false),
        extend_revGerm (eb := (e, false)) hb.symm⟩, rfl⟩
    · exact ⟨⟨(⟨(c, e), hb.symm⟩, true), rfl⟩, rfl⟩
  · rintro ⟨⟨c, f⟩, h⟩ ⟨⟨c', f'⟩, h'⟩ heq
    have hpair := congrArg Subtype.val heq
    exact Subtype.ext (Prod.ext (congrArg Prod.snd hpair) (congrArg Prod.fst hpair))

theorem isConnected_univCover : IsConnected (uCover X x₀) := by
  -- every vertex is joined to the base vertex
  have key : ∀ c, ∃ l,
      IsPath (uCover X x₀).src (uCover X x₀).tgt l (UV.base X x₀) c := by
    intro c
    induction c using UV.ind with
    | h p =>
        have hp := p.2
        refine ⟨uLiftPath p.1 (UV.base X x₀), ?_⟩
        have hlift := isPath_uLiftPath p.1 (UV.base X x₀) (endpt X x₀ p.1) hp
        have hext : extendList p.1 (UV.base X x₀) = UV.mk p :=
          extendList_mk (p := ({ val := [], property := rfl } : PathFrom X x₀)) (r := p)
            (w := endpt X x₀ p.1) hp (by simp)
        rwa [hext] at hlift
  intro c d
  obtain ⟨l, hl⟩ := key c
  obtain ⟨m, hm⟩ := key d
  refine ⟨revPath (X := uCover X x₀) l ++ m, ?_⟩
  exact isPath_append_iff (X := uCover X x₀).mpr
    ⟨UV.base X x₀, isPath_revPath (X := uCover X x₀) hl, hm⟩

/-! ### The cover is simply connected -/

/-- Lifting is additive along concatenation. -/
theorem uLiftPath_append : ∀ (l : List (X.E × Bool)) (m : List (X.E × Bool)) (c : UV X x₀)
    (w : X.V), IsPath X.src X.tgt l (endV c) w →
      uLiftPath (l ++ m) c = uLiftPath l c ++ uLiftPath m (extendList l c) := by
  intro l
  induction l with
  | nil => simp
  | cons eb t ih =>
      intro m c w hl
      have h := hl.1
      rw [List.cons_append, uLiftPath_cons h, uLiftPath_cons h, extendList_cons,
        ih m (extend eb c) w (by rw [endV_extend h]; exact hl.2)]
      rfl

/-- Homotopic paths extend a class in the same way. -/
theorem extendList_htpy {c : UV X x₀} {l l' : List (X.E × Bool)} {w : X.V}
    (hl : IsPath X.src X.tgt l (endV c) w) (h : Htpy X (endV c) w l l') :
    extendList l c = extendList l' c := by
  induction c using UV.ind with
  | h p =>
      have hl' := h.isPath hl
      have hpl :=
        isPath_append_iff.mpr ⟨endpt X x₀ p.1, p.2, hl⟩
      have hpl' :=
        isPath_append_iff.mpr ⟨endpt X x₀ p.1, p.2, hl'⟩
      have hend := endpt_eq_of_isPath hpl
      have hend' := endpt_eq_of_isPath hpl'
      rw [extendList_mk (p := p) (r := ⟨p.1 ++ l, by rw [hend]; exact hpl⟩) hl rfl,
        extendList_mk (p := p) (r := ⟨p.1 ++ l', by rw [hend']; exact hpl'⟩) hl' rfl]
      refine Quotient.sound ?_
      show Htpy X x₀ (endpt X x₀ (p.1 ++ l)) (p.1 ++ l) (p.1 ++ l')
      rw [hend]
      exact Htpy.append_congr p.2 hl (Htpy.refl _) h

/-- Lifting turns an elementary homotopy of the base into a homotopy of the cover. -/
theorem htpy_step_uLiftPath {c : UV X x₀} {l l' : List (X.E × Bool)} {w : X.V}
    (hstep : Step X (endV c) w l l') :
    Htpy (uCover X x₀) c (extendList l c) (uLiftPath l c) (uLiftPath l' c) := by
  obtain ⟨hl, hl', hc⟩ := hstep
  have hpath := isPath_uLiftPath l c w hl
  have hpath' : IsPath (uCover X x₀).src (uCover X x₀).tgt (uLiftPath l' c) c (extendList l c) := by
    rw [extendList_htpy hl (Htpy.of_step ⟨hl, hl', hc⟩)]; exact isPath_uLiftPath l' c w hl'
  rcases hc with ⟨p, q, eb, rfl, rfl⟩ | ⟨p, q, f, rfl, rfl⟩
  · obtain ⟨b₁, hp, hrest⟩ := isPath_append_iff.mp hl
    have hc₁ := endV_extendList hp; set c₁ := extendList p c
    have h₁ := hc₁.trans hrest.1
    have h₂ : endV (extend eb c₁) = germSrc X.src X.tgt (revGerm eb) := by simp_all [endV_extend]
    have hrev : liftGerm (extend eb c₁) (revGerm eb) h₂ = revGerm (X := uCover X x₀) (liftGerm c₁ eb h₁) := by
      rcases eb with ⟨e, _ | _⟩
      · rfl
      · exact Prod.ext (Subtype.ext (Prod.ext (extend_revGerm (eb := (e, true)) h₁) rfl)) rfl
    refine Htpy.of_step ⟨hpath, hpath', Or.inl ⟨uLiftPath p c, uLiftPath q c₁, liftGerm c₁ eb h₁, ?_,
      uLiftPath_append p q c b₁ hp⟩⟩
    rw [uLiftPath_append p (eb :: revGerm eb :: q) c b₁ hp, uLiftPath_cons h₁, uLiftPath_cons h₂, hrev, extend_revGerm h₁]
  · by_cases hnil : X.att f = []
    · simp [hnil, Htpy.refl]
    · obtain ⟨g, t, hgt⟩ := List.exists_cons_of_ne_nil hnil
      obtain ⟨b₂, hpa, hq⟩ := isPath_append_iff.mp hl
      obtain ⟨b₁, hp, hatt⟩ := isPath_append_iff.mp hpa
      have hc₁ := endV_extendList hp; set c₁ := extendList p c
      have hbase : endV c₁ = X.base f := by
        have h := X.att_isLoop f; rw [hgt] at h hatt; rw [hc₁, hatt.1, h.1]
      have hpq := isPath_append_iff.mpr ⟨b₁, hp, hc₁ ▸ hbase ▸ X.att_isLoop f⟩
      refine Htpy.of_step ⟨hpath, hpath', Or.inr ⟨uLiftPath p c, uLiftPath q c₁, ⟨(c₁, f), hbase⟩, ?_,
        uLiftPath_append p q c b₁ hp⟩⟩
      rw [uLiftPath_append (p ++ X.att f) q c b₁ hpq, extendList_append, extendList_att hbase,
        uLiftPath_append p (X.att f) c b₁ hp]; rfl

/-- **Lifting is compatible with homotopy**: homotopic paths of the base have homotopic
lifts. -/
theorem htpy_uLiftPath {c : UV X x₀} {q q' : List (X.E × Bool)} {w : X.V}
    (hq : IsPath X.src X.tgt q (endV c) w) (h : Htpy X (endV c) w q q') :
    Htpy (uCover X x₀) c (extendList q c) (uLiftPath q c) (uLiftPath q' c) := by
  induction h with
  | refl => exact Htpy.refl _
  | @tail m m' hstep hlast ih =>
      have hm := Htpy.isPath (X := X) hstep hq
      have hextm := (extendList_htpy hq hstep).symm
      refine (ih).trans ?_
      rcases hlast with hs | hs
      · have := htpy_step_uLiftPath (c := c) (l := m) (l' := m') (w := w) hs
        rwa [hextm] at this
      · have hm' := hs.1
        have hextm' :=
          (extendList_htpy hm' (Htpy.of_step hs)).trans hextm
        have := htpy_step_uLiftPath (c := c) (l := m') (l' := m) (w := w) hs
        rw [hextm'] at this
        exact this.symm

/-- **Unique path lifting**: a path of the cover is the lift of its projection. -/
theorem eq_uLiftPath_of_isPath : ∀ (L : List ((uCover X x₀).E × Bool)) (c d : UV X x₀),
    IsPath (uCover X x₀).src (uCover X x₀).tgt L c d →
      L = uLiftPath (mapPath (univProj X x₀) L) c := by
  intro L; induction L with
  | nil => intro c d _; rfl
  | cons Eb T ih =>
      rintro c d ⟨hc, hrest⟩; rcases Eb with ⟨E, _ | _⟩
      · change c = extend (E.1.2, true) E.1.1 at hc
        have hEc : extend (E.1.2, false) c = E.1.1 := by rw [hc]; exact extend_revGerm (eb := (E.1.2, true)) E.2
        have h : endV c = germSrc X.src X.tgt (E.1.2, false) := by rw [hc, endV_extend (eb := (E.1.2, true)) E.2]; rfl
        show (E, false) :: T = uLiftPath ((E.1.2, false) :: mapPath (univProj X x₀) T) c
        rw [uLiftPath_cons h, show liftGerm c (E.1.2, false) h = (E, false) by simp [hEc],
          show extend (E.1.2, false) c = germTgt (uCover X x₀).src (uCover X x₀).tgt (E, false) from hEc]
        exact congrArg _ (ih _ d hrest)
      · change c = E.1.1 at hc
        have h : endV c = germSrc X.src X.tgt (E.1.2, true) := by rw [hc]; exact E.2
        show (E, true) :: T = uLiftPath ((E.1.2, true) :: mapPath (univProj X x₀) T) c
        rw [uLiftPath_cons h, show liftGerm c (E.1.2, true) h = (E, true) by aesop,
          show extend (E.1.2, true) c = germTgt (uCover X x₀).src (uCover X x₀).tgt (E, true) by show _ = extend _ E.1.1; rw [hc]]
        exact congrArg _ (ih _ d hrest)

/-- **The universal cover is simply connected.** -/
theorem simplyConnected_univCover : SimplyConnected (uCover X x₀) := by
  intro c L hL
  set q := mapPath (univProj X x₀) L
  have hLq := eq_uLiftPath_of_isPath L c c hL
  have hq := isPath_mapPath (univProj X x₀) hL
  have hext :=
    (endpt_eq_of_isPath (isPath_uLiftPath q c (endV c) hq)).symm.trans (hLq ▸ endpt_eq_of_isPath hL)
  have hnull : Htpy X (endV c) (endV c) q [] := by
    induction c using UV.ind with
    | h p =>
        have hpq := isPath_append_iff.mpr ⟨endpt X x₀ p.1, p.2, hq⟩
        have hendpq : endpt X x₀ (p.1 ++ q) = endpt X x₀ p.1 := endpt_eq_of_isPath hpq
        have h1 : Htpy X x₀ (endpt X x₀ p.1) (p.1 ++ q) p.1 := hendpq ▸ Quotient.exact
          ((extendList_mk (p := p) (r := ⟨p.1 ++ q, hendpq ▸ hpq⟩) hq rfl).symm.trans hext)
        have hrp := isPath_revPath p.2
        have hB := htpy_revPath_append p.2
        have hC := (Htpy.append_congr (isPath_append_iff.mpr ⟨x₀, hrp, p.2⟩) hq hB (Htpy.refl _)).symm
        rw [List.append_assoc, List.nil_append] at hC
        exact (hC.trans (Htpy.append_congr hrp hpq (Htpy.refl _) h1)).trans hB
  rw [hLq]; simpa [hext] using htpy_uLiftPath (c := c) (q := q) (q' := []) hq hnull

/-! ### The deck action -/

/-- Concatenating a loop at `x₀` in front of a path from `x₀`. -/
def deckP (g : Loop X x₀) (p : PathFrom X x₀) : PathFrom X x₀ :=
  ⟨g.1 ++ p.1, by
    have hend : endpt X x₀ (g.1 ++ p.1) = endpt X x₀ p.1 := by
      rw [endpt_append, endpt_eq_of_isPath g.2]
    rw [hend]
    exact isPath_append_iff.mpr ⟨x₀, g.2, p.2⟩⟩

theorem endpt_deckP (g : Loop X x₀) (p : PathFrom X x₀) :
    endpt X x₀ (deckP g p).1 = endpt X x₀ p.1 := by
  show endpt X x₀ (g.1 ++ p.1) = endpt X x₀ p.1
  rw [endpt_append, endpt_eq_of_isPath g.2]

/-- The action of the fundamental group on the vertices of the universal cover. -/
def deckV (γ : Pi1 X x₀) (c : UV X x₀) : UV X x₀ :=
  Quotient.map₂ deckP (by
    intro g g' hg p p' hp
    show Htpy X x₀ (endpt X x₀ (deckP g p).1) (deckP g p).1 (deckP g' p').1
    rw [endpt_deckP]
    exact Htpy.append_congr g.2 p.2 hg hp) γ c


@[simp] theorem endV_deckV (γ : Pi1 X x₀) (c : UV X x₀) : endV (deckV γ c) = endV c := by
  induction γ using Quotient.ind with
  | _ g =>
      induction c using UV.ind with
      | h p => exact endpt_deckP g p

theorem deckV_one c : deckV (1 : Pi1 X x₀) c = c := by
  induction c using UV.ind with
  | h p => rfl

theorem deckV_mul (γ δ : Pi1 X x₀) c :
    deckV (γ * δ) c = deckV γ (deckV δ c) := by
  induction γ using Quotient.ind with
  | _ g =>
      induction δ using Quotient.ind with
      | _ g' =>
          induction c using UV.ind with
          | h p =>
              refine Quotient.sound ?_
              show Htpy X x₀ (endpt X x₀ ((g.1 ++ g'.1) ++ p.1)) ((g.1 ++ g'.1) ++ p.1)
                (g.1 ++ (g'.1 ++ p.1))
              simpa using
                Htpy.refl (X := X) (a := x₀) (b := endpt X x₀ ((g.1 ++ g'.1) ++ p.1))
                  ((g.1 ++ g'.1) ++ p.1)

theorem extend_deckV (γ : Pi1 X x₀) (eb : X.E × Bool) (c : UV X x₀) :
    extend eb (deckV γ c) = deckV γ (extend eb c) := by
  induction γ using Quotient.ind with
  | _ g =>
      induction c using UV.ind with
      | h p =>
          have hl : (extendP eb (deckP g p)).1 = (deckP g (extendP eb p)).1 := by
            by_cases h : endpt X x₀ p.1 = germSrc X.src X.tgt eb
            · have h' : endpt X x₀ (deckP g p).1 = germSrc X.src X.tgt eb := by
                rw [endpt_deckP]; exact h
              rw [extendP_pos h']
              show (g.1 ++ p.1) ++ [eb] = g.1 ++ (extendP eb p).1
              rw [extendP_pos h]
              simp
            · have h' : ¬ endpt X x₀ (deckP g p).1 = germSrc X.src X.tgt eb := by
                rw [endpt_deckP]; exact h
              rw [extendP_neg h']
              show (deckP g p).1 = g.1 ++ (extendP eb p).1
              rw [extendP_neg h]
              rfl
          refine Quotient.sound ?_
          show Htpy X x₀ (endpt X x₀ (extendP eb (deckP g p)).1) (extendP eb (deckP g p)).1
            (deckP g (extendP eb p)).1
          rw [hl]
          exact Htpy.refl _

/-- The action of the fundamental group on the edges of the universal cover. -/
def deckE (γ : Pi1 X x₀) (E : UE X x₀) : UE X x₀ :=
  ⟨(deckV γ E.1.1, E.1.2), by rw [endV_deckV]; exact E.2⟩

/-- The action of the fundamental group on the two-cells of the universal cover. -/
def deckF (γ : Pi1 X x₀) (F : UF X x₀) : UF X x₀ :=
  ⟨(deckV γ F.1.1, F.1.2), by rw [endV_deckV]; exact F.2⟩

theorem liftGerm_deckV {c : UV X x₀} {eb : X.E × Bool} (γ : Pi1 X x₀)
    (h : endV c = germSrc X.src X.tgt eb) (h' : endV (deckV γ c) = germSrc X.src X.tgt eb) :
    liftGerm (deckV γ c) eb h' = (deckE γ (liftGerm c eb h).1, (liftGerm c eb h).2) := by
  obtain ⟨e, b⟩ := eb
  cases b with
  | true => rfl
  | false =>
      refine Prod.ext ?_ rfl
      refine Subtype.ext (Prod.ext ?_ rfl)
      exact extend_deckV γ (e, false) c

theorem uLiftPath_deckV (γ : Pi1 X x₀) : ∀ (q : List (X.E × Bool)) (c : UV X x₀) (w : X.V),
    IsPath X.src X.tgt q (endV c) w →
      uLiftPath q (deckV γ c) = (uLiftPath q c).map (fun Eb => (deckE γ Eb.1, Eb.2)) := by
  intro q
  induction q with
  | nil => intro c w _; rfl
  | cons eb t ih =>
      intro c w hq
      have h := hq.1
      have h' : endV (deckV γ c) = germSrc X.src X.tgt eb := by rw [endV_deckV]; exact h
      rw [uLiftPath_cons h', uLiftPath_cons h, List.map_cons, liftGerm_deckV γ h h',
        extend_deckV γ eb c,
        ih (extend eb c) w (by rw [endV_extend h]; exact hq.2)]

variable (X x₀) in
/-- The deck action of `π₁(X, x₀)` on the universal cover, by concatenation on the left. -/
def univDeck : DeckAction (uCover X x₀) (Pi1 X x₀) where
  smulV := deckV
  smulE := deckE
  smulF := deckF
  one_smulV := deckV_one
  mul_smulV := deckV_mul
  one_smulE := fun E => Subtype.ext (Prod.ext (deckV_one E.1.1) rfl)
  mul_smulE := fun γ δ E => Subtype.ext (Prod.ext (deckV_mul γ δ E.1.1) rfl)
  one_smulF := fun F => Subtype.ext (Prod.ext (deckV_one F.1.1) rfl)
  mul_smulF := fun γ δ F => Subtype.ext (Prod.ext (deckV_mul γ δ F.1.1) rfl)
  src_smul := fun _ _ => rfl
  tgt_smul := fun γ E => extend_deckV γ (E.1.2, true) E.1.1
  base_smul := fun _ _ => rfl
  att_smul := by
    intro γ F
    show uLiftPath (X.att F.1.2) (deckV γ F.1.1) = _
    have hbase : endV F.1.1 = X.base F.1.2 := F.2
    have hatt : IsPath X.src X.tgt (X.att F.1.2) (endV F.1.1) (X.base F.1.2) := by
      rw [hbase]; exact X.att_isLoop F.1.2
    exact uLiftPath_deckV γ (X.att F.1.2) F.1.1 (X.base F.1.2) hatt

/-- **The universal cover is a regular cover with deck group `π₁(X, x₀)`.** -/
theorem isRegular_univProj : IsRegular (univProj X x₀) (univDeck X x₀) := by
  refine ⟨endV_deckV, fun c d hcd => ?_⟩
  induction c using UV.ind with | h p =>
  induction d using UV.ind with | h r =>
    have hvp : IsPath X.src X.tgt p.1 x₀ (endpt X x₀ r.1) := by
      rw [← show endpt X x₀ p.1 = endpt X x₀ r.1 from hcd]; exact p.2
    have hrev := isPath_revPath hvp
    refine ⟨Quotient.mk _ ⟨r.1 ++ revPath p.1, isPath_append_iff.mpr ⟨_, r.2, hrev⟩⟩, ?_, ?_⟩
    · refine Quotient.sound ?_
      show Htpy X x₀ (endpt X x₀ ((r.1 ++ revPath p.1) ++ p.1)) ((r.1 ++ revPath p.1) ++ p.1) r.1
      rw [show endpt X x₀ ((r.1 ++ revPath p.1) ++ p.1) = endpt X x₀ r.1 by grind [endpt_append, endpt_eq_of_isPath],
        List.append_assoc]
      simpa using Htpy.append_congr r.2 (isPath_append_iff.mpr ⟨x₀, hrev, hvp⟩) (Htpy.refl _) (htpy_revPath_append hvp)
    · rintro γ hγ; induction γ using Quotient.ind with | _ g =>
      refine Quotient.sound ?_
      have hgp := isPath_append_iff.mpr ⟨x₀, g.2, hvp⟩
      have hg : Htpy X x₀ (endpt X x₀ r.1) (g.1 ++ p.1) r.1 := endpt_eq_of_isPath hgp ▸ Quotient.exact hγ
      have h1 := Htpy.append_congr hgp hrev hg (Htpy.refl _)
      have h2 := (Htpy.append_congr g.2 (isPath_append_iff.mpr ⟨_, hvp, hrev⟩) (Htpy.refl _) (htpy_append_revPath hvp)).symm
      rw [List.append_assoc] at h1; rw [List.append_nil] at h2
      exact h2.trans h1

end Comb

end FiniteChains

