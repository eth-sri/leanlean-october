module

public import RequestProject.Bundle17
public import RequestProject.Bundle10
public import RequestProject.Bundle16
public import RequestProject.Bundle03
public import Mathlib.Order.Extension.Linear
public import RequestProject.Bundle04
public import RequestProject.Bundle09
public import RequestProject.Bundle05
public import RequestProject.Bundle15
public import RequestProject.Bundle12
public import RequestProject.Bundle11

@[expose] public section
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false

/-! Recovered actual square cycles beneath each component of a strict three-boundary. -/


namespace FiniteChains.Davis
open RACG Comb
variable {V : Type} [DecidableEq V] [LinearOrder V] {A : CommRel V}

theorem qCubeLowerChain_dimension (c : QCube A) (hc : c.spx.card = 3)
    (z : (strictOrderCx (Set.Iio c)).F →₀ ℤ)
    (t : (strictOrderCx (QCube A)).F) (ht : t ∈ (chain2 (strictLowerIncl c) z).support) :
    t.1.2.2.spx.card ≤ 2 := by
  classical
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
  change s.1.2.2.1.spx.card ≤ 2
  have hd := qCube_card_lt_of_lt s.1.2.2.2
  rw [hc] at hd
  omega

/-- Recovered square coefficients of a lower-interval chain are supported on actual facets. -/
theorem qSquare_lower_coefficients_support (c : QCube A) (hc : c.spx.card = 3)
    (z : (strictOrderCx (Set.Iio c)).F →₀ ℤ) (s : QSquare A)
    (hs : s ∈ (qSquareCycleCoefficients (chain2 (strictLowerIncl c) z)).support) :
    ∃ v ∈ c.spx, s.1 = qCubeFacet c v 0 ∨ s.1 = qCubeFacet c v 1 := by
  have hn := Finsupp.mem_support_iff.mp hs
  change (chain2 (strictLowerIncl c) z)
    (squareFlag s.1 (qSquareLeft s) (qSquareRight s) (qSquare_directions_ne s)
      (qSquare_free_directions s) (false, 0, false)) ≠ 0 at hn
  have hmem := Finsupp.mem_support_iff.mpr hn
  obtain ⟨t, _, he⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
  have htop : t.1.2.2.1 = s.1 := by grind [strictLowerIncl, strictOrderCxMap, squareFlag_top]
  have hlt := t.1.2.2.2
  rw [htop] at hlt
  exact exists_qCube_zero_or_one_facet s.1 c hlt.le (by rw [hc, s.2])

/-- The isolated three-cube boundary is the negative subdivision of an actual finite
square cycle supported on that cube's six coordinate facets. -/
theorem qCube_three_component_facet_boundary (c : QCube A) (hc : c.spx.card = 3)
    (y : StrictOrdTet (QCube A) →₀ ℤ)
    (hy : ∀ t ∈ y.support, t.1.2.2.2.spx.card ≤ 3)
    (hb : ∀ s ∈ (strictOrdBoundary3 y).support, s.1.2.2.spx.card ≤ 2) :
    ∃ r,
      qSquareFacetBoundary r = 0 ∧
      (∀ s ∈ r.support, ∃ v ∈ c.spx, s.1 = qCubeFacet c v 0 ∨ s.1 = qCubeFacet c v 1) ∧
      qSquareChainSubdivision r = -strictOrdBoundary3 (y.filter (fun t => t.1.2.2.2 = c)) := by
  obtain ⟨z, hz, hfan⟩ := qCube_three_component_lower_cycle c hc y hy hb
  have hcycle : Comb.bdry2 (strictOrderCx (QCube A)) (chain2 (strictLowerIncl c) z) = 0 := by
    rw [bdry2_chain2, hz, map_zero]
  refine ⟨qSquareCycleCoefficients (chain2 (strictLowerIncl c) z),
    qCube_twoCycle_coefficients_cycle _ (qCubeLowerChain_dimension c hc z) hcycle,
    qSquare_lower_coefficients_support c hc z, ?_⟩
  rw [qCube_twoCycle_reconstruction _ (qCubeLowerChain_dimension c hc z) hcycle,
    ← hfan, strictTopConeTriangleChain_boundary, hz, map_zero, zero_sub, neg_neg]
  rfl


/-! Recovery of the actual cubical boundary of an isolated strict three-cube component. -/


theorem qCube_three_component_boundary_scalar c u v w
    (huv : v < u) (hvw : w < v) (hs : c.spx = {u, v, w})
    (y : StrictOrdTet (QCube A) →₀ ℤ)
    (hy : ∀ t ∈ y.support, t.1.2.2.2.spx.card ≤ 3)
    (hb : ∀ s ∈ (strictOrdBoundary3 y).support, s.1.2.2.spx.card ≤ 2) :
    ∃ k : ℤ, strictOrdBoundary3 (y.filter (fun t => t.1.2.2.2 = c)) =
      k • cubeThreeSquareBoundary c u v w (Ne.symm huv.ne)
        (Ne.symm (hvw.trans huv).ne) (Ne.symm hvw.ne) hs := by
  obtain ⟨r, hcycle, hsupport, he⟩ := qCube_three_component_facet_boundary c
    (qCube_three_card c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
      (Ne.symm hvw.ne) hs) y hy hb
  have hr : ∀ s ∈ r.support, s.1 < c := by
    intro s hmem
    obtain ⟨a, ha, h0 | h1⟩ := hsupport s hmem
    · simp_all [qCubeFacet_lt]
    · simp_all [qCubeFacet_lt]
  obtain ⟨k, hk⟩ := qThreeFacetCycle_subdivision c u v w huv hvw hs r hr
    ((qSquareCubicalBoundary_zero_iff r).mpr hcycle)
  refine ⟨-k, ?_⟩
  simpa using congrArg Neg.neg (he.symm.trans hk)

end FiniteChains.Davis

/-! Exact finite decomposition of a strict three-chain by its actual top cubes. -/
namespace FiniteChains.Davis
open RACG Comb
variable {V : Type} [DecidableEq V] {A : CommRel V}

theorem strictThreeChain_top_partition (y : StrictOrdTet (QCube A) →₀ ℤ) :
    y = ∑ c ∈ y.support.image (fun t => t.1.2.2.2),
      y.filter (fun t => t.1.2.2.2 = c) := by
  ext t
  simp [Finsupp.finset_sum_apply]
  by_cases ht : y t = 0
  · simp [Finsupp.filter_apply, ht]
  · rw [Finset.sum_eq_single t.1.2.2.2]
    · simp
    · simp_all [Ne.symm]
    · grind

end FiniteChains.Davis

namespace FiniteChains.Davis
section
open RACG Comb
variable {V : Type} [DecidableEq V] [LinearOrder V] {A : CommRel V}
theorem qCube_three_ordered_frame (c : QCube A) (hc : c.spx.card = 3) :
    ∃ u v w, v < u ∧ w < v ∧ c.spx = {u, v, w} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hs⟩ := Finset.card_eq_three.mp hc
  rcases lt_or_gt_of_ne hxy with hxy | hxy <;>
    rcases lt_or_gt_of_ne hxz with hxz | hxz <;>
    rcases lt_or_gt_of_ne hyz with hyz | hyz
  · grind
  · grind
  · grind
  · grind
  · grind
  · tauto
  · grind
  · tauto
end

section
open RACG Comb
variable {V : Type} [DecidableEq V] [LinearOrder V] {A : CommRel V}
abbrev QThreeCube (A : CommRel V) := {c : QCube A // c.spx.card = 3}

def qThreeFrame (c : QThreeCube A) :
    {p : V × V × V // p.2.1 < p.1 ∧ p.2.2 < p.2.1 ∧ c.1.spx = {p.1, p.2.1, p.2.2}} := by
  apply Classical.choice
  obtain ⟨u, v, w, huv, hvw, hs⟩ := qCube_three_ordered_frame c.1 c.2
  exact ⟨⟨(u, v, w), huv, hvw, hs⟩⟩

def qThreeUpper (c : QThreeCube A) : V := (qThreeFrame c).1.1
def qThreeMiddle (c : QThreeCube A) : V := (qThreeFrame c).1.2.1
def qThreeLower (c : QThreeCube A) : V := (qThreeFrame c).1.2.2

theorem qThree_middle_lt_upper (c : QThreeCube A) : qThreeMiddle c < qThreeUpper c :=
  (qThreeFrame c).2.1

theorem qThree_lower_lt_middle (c : QThreeCube A) : qThreeLower c < qThreeMiddle c :=
  (qThreeFrame c).2.2.1

theorem qThree_free_directions (c : QThreeCube A) :
    c.1.spx = {qThreeUpper c, qThreeMiddle c, qThreeLower c} := (qThreeFrame c).2.2.2

def qThreeCubeBoundary (c : QThreeCube A) :
    (strictOrderCx (QCube A)).F →₀ ℤ :=
  cubeThreeSquareBoundary c.1 (qThreeUpper c) (qThreeMiddle c) (qThreeLower c)
    (Ne.symm (qThree_middle_lt_upper c).ne)
    (Ne.symm ((qThree_lower_lt_middle c).trans (qThree_middle_lt_upper c)).ne)
    (Ne.symm (qThree_lower_lt_middle c).ne) (qThree_free_directions c)

def qThreeChainBoundary : (QThreeCube A →₀ ℤ) →ₗ[ℤ]
    ((strictOrderCx (QCube A)).F →₀ ℤ) :=
  Finsupp.linearCombination ℤ qThreeCubeBoundary

theorem qThreeCube_component_boundary (c : QThreeCube A)
    (y : StrictOrdTet (QCube A) →₀ ℤ)
    (hy : ∀ t ∈ y.support, t.1.2.2.2.spx.card ≤ 3)
    (hb : ∀ s ∈ (strictOrdBoundary3 y).support, s.1.2.2.spx.card ≤ 2) :
    ∃ k : ℤ, strictOrdBoundary3 (y.filter (fun t => t.1.2.2.2 = c.1)) =
      k • qThreeCubeBoundary c :=
  qCube_three_component_boundary_scalar c.1 _ _ _ (qThree_middle_lt_upper c)
    (qThree_lower_lt_middle c) (qThree_free_directions c) y hy hb
end

end FiniteChains.Davis

/-! Finite cubical recovery of actual strict three-boundaries in dimension three. -/
namespace FiniteChains.Davis
open RACG Comb
variable {V : Type} [DecidableEq V] [LinearOrder V] {A : CommRel V}

theorem qCube_three_boundary_reconstruction (y : StrictOrdTet (QCube A) →₀ ℤ)
    (hy : ∀ t ∈ y.support, t.1.2.2.2.spx.card ≤ 3)
    (hb : ∀ s ∈ (strictOrdBoundary3 y).support, s.1.2.2.spx.card ≤ 2) :
    ∃ r : QThreeCube A →₀ ℤ, qThreeChainBoundary r = strictOrdBoundary3 y := by
  let S := y.support.image (fun t => t.1.2.2.2)
  have hc (c : QCube A) (hmem : c ∈ S) : c.spx.card = 3 := by grind [Finset.mem_image.mp, qCube_tetrahedron_dimensions]
  let C : {c : QCube A // c ∈ S} → QThreeCube A := fun c => ⟨c.1, hc c.1 c.2⟩
  have hex (a : {c : QCube A // c ∈ S}) : ∃ k : ℤ,
      strictOrdBoundary3 (y.filter (fun t => t.1.2.2.2 = a.1)) =
        k • qThreeCubeBoundary (C a) := qThreeCube_component_boundary (C a) y hy hb
  choose k hk using hex
  refine ⟨∑ a ∈ S.attach, Finsupp.single (C a) (k a), ?_⟩
  rw [map_sum]
  simp only [qThreeChainBoundary, Finsupp.linearCombination_single]
  have hp : strictOrdBoundary3 y = ∑ c ∈ S,
      strictOrdBoundary3 (y.filter (fun t => t.1.2.2.2 = c)) := by
    conv_lhs => rw [strictThreeChain_top_partition y]
    rw [map_sum]
  rw [hp, ← Finset.sum_attach S (fun c =>
    strictOrdBoundary3 (y.filter (fun t => t.1.2.2.2 = c)))]
  apply Finset.sum_congr rfl
  intro a _
  exact (hk a).symm

end FiniteChains.Davis

namespace FiniteChains.Davis
section
open RACG Comb
variable {V : Type} [DecidableEq V] [LinearOrder V] {A : CommRel V}
def qThreeCubicalFaceBoundary (c : QThreeCube A) : QSquare A →₀ ℤ :=
  Finsupp.lmapDomain ℤ ℤ
    (qThreeFaceSquare c.1 (qThreeUpper c) (qThreeMiddle c) (qThreeLower c)
      (Ne.symm (qThree_middle_lt_upper c).ne)
      (Ne.symm ((qThree_lower_lt_middle c).trans (qThree_middle_lt_upper c)).ne)
      (Ne.symm (qThree_lower_lt_middle c).ne) (qThree_free_directions c)) threeOrientedFaces

def qThreeCubicalBoundary : (QThreeCube A →₀ ℤ) →ₗ[ℤ]
    (QSquare A →₀ ℤ) := Finsupp.linearCombination ℤ qThreeCubicalFaceBoundary

theorem qThreeCubicalFaceBoundary_subdivision (c : QThreeCube A) :
    qSquareChainSubdivision (qThreeCubicalFaceBoundary c) = qThreeCubeBoundary c :=
  qThreeOrientedFaces_subdivision c.1 _ _ _ (qThree_middle_lt_upper c)
    (qThree_lower_lt_middle c) (qThree_free_directions c)

theorem qThreeCubicalBoundary_subdivision (r : QThreeCube A →₀ ℤ) :
    qSquareChainSubdivision (qThreeCubicalBoundary r) = qThreeChainBoundary r := by
  induction r using Finsupp.induction_linear with
  | single c n =>
      rw [qThreeCubicalBoundary, Finsupp.linearCombination_single, map_smul,
        qThreeCubicalFaceBoundary_subdivision, qThreeChainBoundary,
        Finsupp.linearCombination_single]

  | _ => simp_all
/-- Every strict three-boundary with the stated actual dimension bounds is the subdivision
of an actual finite cubical three-boundary, and coefficient recovery gives that boundary. -/
theorem qCube_three_cubical_boundary_reconstruction (y : StrictOrdTet (QCube A) →₀ ℤ)
    (hy : ∀ t ∈ y.support, t.1.2.2.2.spx.card ≤ 3)
    (hb : ∀ s ∈ (strictOrdBoundary3 y).support, s.1.2.2.spx.card ≤ 2) :
    ∃ r,
      qSquareChainSubdivision (qThreeCubicalBoundary r) = strictOrdBoundary3 y ∧
      qSquareCycleCoefficients (strictOrdBoundary3 y) = qThreeCubicalBoundary r := by
  obtain ⟨r, hr⟩ := qCube_three_boundary_reconstruction y hy hb
  have he := (qThreeCubicalBoundary_subdivision r).trans hr
  grind [qSquare_coefficients_subdivision]
end

section
open RACG Comb
variable {V : Type} [DecidableEq V] [Fintype V] [LinearOrder V] {A : CommRel V}
theorem qThreeFace_coordinate_boundary_coefficient (c : QCube A) (u v w : V)
    (huv : v < u) (hvw : w < v) (hs : c.spx = {u, v, w}) (i : Fin 3 × ZMod 2) :
    cubeBdry (qCubeToCoordinate c)
      (Sum.inl (qCubeToCoordinate
        (qThreeFaceSquare c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
          (Ne.symm hvw.ne) hs i).1)) = threeFacetOrientation i := by
  change cubeBdry (qCubeToCoordinate c)
    (Sum.inl (qCubeToCoordinate (qCubeFacet c (qThreeDirection u v w i.1) i.2))) = _
  rw [cubeBdry_actual_facet c _ (qThreeDirection_mem c u v w hs i.1) i.2]
  obtain ⟨hw0, hv0, hu0⟩ := threeFacet_incidence_zero c huv hvw hs
  obtain ⟨hw1, hv1, hu1⟩ := threeFacet_incidence_one c huv hvw hs
  obtain ⟨e, s⟩ := i
  fin_cases e <;> fin_cases s <;>
    norm_num [qThreeDirection, threeFacetOrientation, fixedCoordinateSign, Fin.ext_iff] at * <;> assumption

/-- Every coefficient of the actual indexed oriented face chain is the collapse's
ordinary boundary coefficient. -/
theorem qThreeOrientedFaces_coordinate_apply (c : QCube A) (u v w : V)
    (huv : v < u) (hvw : w < v) (hs : c.spx = {u, v, w}) (g : Cube V) :
    Finsupp.mapDomain (fun i => qCubeToCoordinate
      (qThreeFaceSquare c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs i).1) threeOrientedFaces g =
      cubeBdry (qCubeToCoordinate c) (Sum.inl g) := by
  let f := fun i => qCubeToCoordinate
    (qThreeFaceSquare c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
      (Ne.symm hvw.ne) hs i).1
  have hinj : Function.Injective f := by
    intro i j h
    apply qThreeFaceSquare_injective c u v w (Ne.symm huv.ne)
      (Ne.symm (hvw.trans huv).ne) (Ne.symm hvw.ne) hs
    exact Subtype.ext (qCubeToCoordinate_injective h)
  by_cases hg : g ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hg
    rw [Finsupp.mapDomain_apply_of_injective hinj, threeOrientedFaces_apply]
    exact (qThreeFace_coordinate_boundary_coefficient c u v w huv hvw hs i).symm
  · have hzero : cubeBdry (qCubeToCoordinate c) (Sum.inl g) = 0 := by
      apply cubeBdry_zero_off_actual_facets
      intro a ha s he
      rw [hs, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with ha | ha | ha
      · subst a
        exact hg ⟨(0, s), he.symm⟩
      · subst a
        exact hg ⟨(1, s), he.symm⟩
      · subst a
        exact hg ⟨(2, s), he.symm⟩
    rw [Finsupp.mapDomain_notin_range _ _ hg, hzero]

/-- Coordinate transport of the actual six-facet boundary is the finite ordinary
coordinate boundary used by the collapse. -/
theorem qThreeCubicalFaceBoundary_coordinate (c : QThreeCube A) :
    Finsupp.lmapDomain ℤ ℤ (fun s : QSquare A => qCubeToCoordinate s.1)
      (qThreeCubicalFaceBoundary c) = qCubeCoordinateFacetChain c.1 := by
  change Finsupp.mapDomain (fun s : QSquare A => qCubeToCoordinate s.1)
    (Finsupp.mapDomain _ threeOrientedFaces) = _
  rw [← Finsupp.mapDomain_comp]
  ext g
  rw [qCubeCoordinateFacetChain_apply]
  exact qThreeOrientedFaces_coordinate_apply c.1 _ _ _ (qThree_middle_lt_upper c)
    (qThree_lower_lt_middle c) (qThree_free_directions c) g

/-- Coordinate boundary naturality for all genuine finite cubical three-chains. -/
theorem qThreeCubicalBoundary_coordinate (r : QThreeCube A →₀ ℤ) :
    Finsupp.lmapDomain ℤ ℤ (fun s => qCubeToCoordinate s.1)
      (qThreeCubicalBoundary r) =
      Finsupp.linearCombination ℤ (fun c => qCubeCoordinateFacetChain c.1) r := by
  induction r using Finsupp.induction_linear with
  | single c n =>
      rw [qThreeCubicalBoundary, Finsupp.linearCombination_single, map_smul,
        qThreeCubicalFaceBoundary_coordinate, Finsupp.linearCombination_single]

  | _ => grind
/-- Ordinary coordinate transport of every dimension-bounded strict three-boundary is
an actual finite combination of the cube boundaries used by the collapse. -/
theorem qCube_three_coordinate_boundary_reconstruction (y : StrictOrdTet (QCube A) →₀ ℤ)
    (hy : ∀ t ∈ y.support, t.1.2.2.2.spx.card ≤ 3)
    (hb : ∀ s ∈ (strictOrdBoundary3 y).support, s.1.2.2.spx.card ≤ 2) :
    ∃ r : QThreeCube A →₀ ℤ,
      Finsupp.lmapDomain ℤ ℤ (fun s : QSquare A => qCubeToCoordinate s.1)
        (qSquareCycleCoefficients (strictOrdBoundary3 y)) =
      Finsupp.linearCombination ℤ (fun c : QThreeCube A => qCubeCoordinateFacetChain c.1) r := by
  obtain ⟨r, _, hr⟩ := qCube_three_cubical_boundary_reconstruction y hy hb
  refine ⟨r, ?_⟩
  rw [hr, qThreeCubicalBoundary_coordinate]
end

section
open RACG Comb
variable {V : Type} [DecidableEq V] [Fintype V] {A : CommRel V}
theorem qCube_coordinate_pos_iff (c : QCube A) (σ : Finset V) :
    posCube σ = qCubeToCoordinate c ↔ σ = c.spx ∧ c.sgn = 0 := by
  constructor
  · intro he
    have hs : σ = c.spx := by
      have h := congrArg freeSet he
      simpa using h
    refine ⟨hs, ?_⟩
    funext v
    have h := qCubeToCoordinate_parity c v
    rw [← he] at h
    by_cases hv : v ∈ σ <;> simpa [posCube, hv] using h.symm
  · simp_all [qCubeToCoordinate_sgn_zero]

variable [LinearOrder V]

def qCubeTruncatedCoordinateBoundary (c : QCube A) :
    (Cube V ⊕ Finset V) →₀ ℤ :=
  Finsupp.lmapDomain ℤ ℤ Sum.inl (qCubeCoordinateFacetChain c) +
    if c.sgn = 0 then Finsupp.single (Sum.inr c.spx) (cutSign c.spx) else 0

/-- Every ordinary and cut-face coefficient of the genuine finite truncated boundary
is exactly the boundary used by the collapse. -/
theorem qCubeTruncatedCoordinateBoundary_apply (c : QCube A) (f : Cube V ⊕ Finset V) :
    qCubeTruncatedCoordinateBoundary c f = cubeBdry (qCubeToCoordinate c) f := by
  cases f with
  | inl g =>
      have hmap : Finsupp.mapDomain (Sum.inl : Cube V → Cube V ⊕ Finset V) (qCubeCoordinateFacetChain c) (Sum.inl g) =
          qCubeCoordinateFacetChain c g := Finsupp.mapDomain_apply_of_injective Sum.inl_injective _ g
      by_cases hsgn : c.sgn = 0 <;>
        simp [qCubeTruncatedCoordinateBoundary, Finsupp.lmapDomain_apply, hmap,
          qCubeCoordinateFacetChain_apply, hsgn]
  | inr σ =>
      have hmap : Finsupp.mapDomain (Sum.inl : Cube V → Cube V ⊕ Finset V) (qCubeCoordinateFacetChain c) (Sum.inr σ) = 0 :=
        Finsupp.mapDomain_notin_range _ _ (by rintro ⟨g, h⟩; cases h)
      simp [qCubeTruncatedCoordinateBoundary, Finsupp.add_apply,
        Finsupp.lmapDomain_apply, hmap, zero_add, cubeBdry_inr, qCube_coordinate_pos_iff]
      by_cases hsgn : c.sgn = 0
      · grind
      · simp [hsgn]

/-- For a three-cube the extra cut face has coefficient minus one precisely at the
positive corner, and is absent for every other sign pattern. -/
theorem qThreeCubeTruncatedCoordinateBoundary (c : QThreeCube A) :
    qCubeTruncatedCoordinateBoundary c.1 =
      Finsupp.lmapDomain ℤ ℤ Sum.inl (qCubeCoordinateFacetChain c.1) -
        if c.1.sgn = 0 then Finsupp.single (Sum.inr c.1.spx) 1 else 0 := by
  simp [qCubeTruncatedCoordinateBoundary, cutSign, c.2]
  by_cases hsgn : c.1.sgn = 0 <;> simp [hsgn, sub_eq_add_neg]

def qThreeTruncatedCoordinateBoundary : (QThreeCube A →₀ ℤ) →ₗ[ℤ]
    ((Cube V ⊕ Finset V) →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun c => qCubeTruncatedCoordinateBoundary c.1)

def qThreeCutFaceChain : (QThreeCube A →₀ ℤ) →ₗ[ℤ] (Finset V →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun c =>
    if c.1.sgn = 0 then Finsupp.single c.1.spx 1 else 0)

/-- The finite truncated three-boundary is its proved ordinary coordinate boundary
minus the finite chain of positive-corner cut faces. -/
theorem qThreeTruncatedCoordinateBoundary_split (r : QThreeCube A →₀ ℤ) :
    qThreeTruncatedCoordinateBoundary r =
      Finsupp.lmapDomain ℤ ℤ Sum.inl
        (Finsupp.linearCombination ℤ (fun c => qCubeCoordinateFacetChain c.1) r) -
      Finsupp.lmapDomain ℤ ℤ Sum.inr (qThreeCutFaceChain r) := by
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add r s hr hs =>
      simp [map_add, hr, hs]
      abel
  | single c n =>
      rw [qThreeTruncatedCoordinateBoundary, Finsupp.linearCombination_single,
        qThreeCubeTruncatedCoordinateBoundary, smul_sub,
        Finsupp.linearCombination_single, map_smul,
        qThreeCutFaceChain, Finsupp.linearCombination_single, map_smul]
      by_cases hsgn : c.1.sgn = 0 <;>
        simp [hsgn, Finsupp.lmapDomain_apply]
end

section
open RACG Mirror
variable {V : Type} [DecidableEq V] [Fintype V] [LinearOrder V] {A : CommRel V}
theorem qThreeTruncatedCoordinateBoundary_apply (r : QThreeCube A →₀ ℤ)
    (f : Cube V ⊕ Finset V) :
    qThreeTruncatedCoordinateBoundary r f =
      ∑ c ∈ r.support, r c * cubeBdry (qCubeToCoordinate c.1) f := by
  simp [qThreeTruncatedCoordinateBoundary, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finset_sum_apply, Finsupp.smul_apply, qCubeTruncatedCoordinateBoundary_apply]

/-- A geometric chain collapse kills every genuine finite truncated boundary whose
three-cubes occur in the actual collapse sequence. -/
theorem qThreeTruncatedBoundary_collapse_zero
    lp
    (hlp : CollapseChain.IsChainCollapse (cubeBdry (V := V)) lp)
    (r : QThreeCube A →₀ ℤ)
    (hr : ∀ c ∈ r.support, ∃ f, (qCubeToCoordinate c.1, f) ∈ lp) :
    CollapseChain.cmap (cubeBdry (V := V)) lp
      (qThreeTruncatedCoordinateBoundary r) = 0 := by
  classical
  let L : ((Cube V ⊕ Finset V) → ℤ) →+ ((Cube V ⊕ Finset V) → ℤ) :=
    { toFun := CollapseChain.cmap (cubeBdry (V := V)) lp
      map_zero' := CollapseChain.cmap_zero lp
      map_add' := CollapseChain.cmap_add lp }
  have he : (qThreeTruncatedCoordinateBoundary r : (Cube V ⊕ Finset V) → ℤ) =
      ∑ c ∈ r.support, (fun f => r c * cubeBdry (qCubeToCoordinate c.1) f) := by
    funext f
    simp [Finset.sum_apply, qThreeTruncatedCoordinateBoundary_apply]
  change L (qThreeTruncatedCoordinateBoundary r) = 0
  rw [he, map_sum]
  apply Finset.sum_eq_zero
  intro c hc
  obtain ⟨f, hf⟩ := hr c hc
  change CollapseChain.cmap (cubeBdry (V := V)) lp
    (fun g => r c * cubeBdry (qCubeToCoordinate c.1) g) = 0
  rw [CollapseChain.cmap_leftMul,
    CollapseChain.cmap_bdry_eq_zero hlp (qCubeToCoordinate c.1, f) hf]
  funext g
  simp
def qThreeCoordinateChain : (QThreeCube A →₀ ℤ) →ₗ[ℤ] (Cube V →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (fun c => qCubeToCoordinate c.1)

theorem qThreeCutFaceChain_apply (r : QThreeCube A →₀ ℤ) (σ : Finset V) :
    qThreeCutFaceChain r σ = qThreeCoordinateChain r (posCube σ) := by
  induction r using Finsupp.induction_linear with
  | single c n =>
      rw [qThreeCutFaceChain, Finsupp.linearCombination_single]
      simp [qThreeCoordinateChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      by_cases hsgn : c.1.sgn = 0
      · by_cases hσ : σ = c.1.spx
        · subst σ
          simp [hsgn, Finsupp.single_apply, qCube_coordinate_pos_iff, eq_comm]
        · simp_all [qCube_coordinate_pos_iff]
      · simp [hsgn, qCube_coordinate_pos_iff]

  | _ => simp_all
/-- The finite coordinate three-chain has precisely the ordinary boundary supplied by
its actual six-facet chains. -/
theorem qThreeCoordinateChain_boundary (r : QThreeCube A →₀ ℤ) g :
    bdry (qThreeCoordinateChain r) g =
      Finsupp.linearCombination ℤ
        (fun c => qCubeCoordinateFacetChain c.1) r g := by
  induction r using Finsupp.induction_linear with
  | single c n =>
      rw [Finsupp.linearCombination_single, Finsupp.smul_apply,
        qCubeCoordinateFacetChain_apply]
      simp [qThreeCoordinateChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, bdry, cubeBdry_inl, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases he : Function.update g j CubeCoord.free = qCubeToCoordinate c.1
      · simp [he, mul_comm]
      · simp [he]

  | _ => simp_all [map_add, Finsupp.add_apply, bdry, mul_add, Finset.sum_add_distrib]
/-- Vanishing of ordinary positive-square boundary coefficients makes the actual cut
coefficient chain a simplicial cycle. -/
theorem qThreeCutFaceChain_cycle (r : QThreeCube A →₀ ℤ)
    (hpos : ∀ σ : Finset V,
      Finsupp.linearCombination ℤ
        (fun c => qCubeCoordinateFacetChain c.1) r (posCube σ) = 0) :
    simpBdry (qThreeCutFaceChain r) = 0 := by
  funext σ
  have he := qThreeCoordinateChain_boundary r (posCube σ)
  simp_all [bdry_posCube, simpBdry, qThreeCutFaceChain_apply]

/-- Nonzero cut coefficients occur only on actual three-vertex simplices. -/
theorem qThreeCutFaceChain_support (r : QThreeCube A →₀ ℤ) (σ : Finset V)
    (hσ : qThreeCutFaceChain r σ ≠ 0) : σ.card = 3 ∧ IsSimplex A σ := by
  rw [qThreeCutFaceChain_apply] at hσ
  have hmem := Finsupp.mem_support_iff.mpr hσ
  obtain ⟨c, _, he⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
  have hs : c.1.spx = σ := by
    simpa using congrArg freeSet he
  rw [← hs]
  exact ⟨c.2, c.1.isSimplex⟩

end

section
open RACG Comb
variable {V : Type} [DecidableEq V] [Fintype V] {A : CommRel V}
theorem qSquareCoordinate_positive_zero (r : QSquare A →₀ ℤ)
    (hr : ∀ c, c.1.sgn = 0 → r c = 0) (σ : Finset V) :
    Finsupp.lmapDomain ℤ ℤ (fun c => qCubeToCoordinate c.1) r (posCube σ) = 0 := by
  classical
  let f : QSquare A → Cube V := fun c => qCubeToCoordinate c.1
  have hinj : Function.Injective f := by
    intro c d he
    exact Subtype.ext (qCubeToCoordinate_injective he)
  change Finsupp.mapDomain f r (posCube σ) = 0
  by_cases hσ : posCube σ ∈ Set.range f
  · obtain ⟨c, hc⟩ := hσ
    rw [← hc, Finsupp.mapDomain_apply_of_injective hinj]
    exact hr c ((qCube_coordinate_pos_iff c.1 σ).mp hc.symm).2
  · exact Finsupp.mapDomain_notin_range _ _ hσ
end

end FiniteChains.Davis

namespace FiniteChains.Davis.Genus
section
open Mirror Comb
variable (q : ℕ) [NeZero q]
def markedBoundaryPos (x : Fin q × Bool) (b : Bool) : Fin (8 * q) :=
  ⟨8 * x.1.val + (if x.2 then 2 else 0) + (if b then 1 else 0), by
    have := x.1.isLt
    cases x.2 <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩

theorem markedBoundaryPos_div x b :
    (markedBoundaryPos q x b).val / 2 / 4 = x.1.val := by
  obtain ⟨h, t⟩ := x
  cases t <;> cases b <;> simp [markedBoundaryPos, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem markedBoundaryPos_mod x b :
    (markedBoundaryPos q x b).val / 2 % 4 = if x.2 then 1 else 0 := by
  obtain ⟨h, t⟩ := x
  cases t <;> cases b <;> simp [markedBoundaryPos, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem markedBoundaryPos_par x b :
    (markedBoundaryPos q x b).val % 2 = if b then 1 else 0 := by
  obtain ⟨h, t⟩ := x
  cases t <;> cases b <;> simp [markedBoundaryPos, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem gvc_markedBoundaryPos_false x :
    gvc q (markedBoundaryPos q x false) = none := by
  rw [gvc, markedBoundaryPos_par]
  rfl

theorem gvc_markedBoundaryPos_true x :
    gvc q (markedBoundaryPos q x true) = some x := by
  rw [gvc, markedBoundaryPos_par]
  simp only [↓reduceIte, Nat.one_ne_zero]
  apply congrArg some
  apply Prod.ext
  · apply Fin.ext
    exact markedBoundaryPos_div q x true
  · grind [markedBoundaryPos_mod]

theorem gec_markedBoundaryPos x b :
    gec q (markedBoundaryPos q x b) = (x.1, x.2, b) := by
  apply Prod.ext
  · apply Fin.ext
    exact markedBoundaryPos_div q x b
  · change (decide ((markedBoundaryPos q x b).val / 2 % 4 % 2 = 1),
      xor (decide ((markedBoundaryPos q x b).val % 2 = 1))
        (decide (2 ≤ (markedBoundaryPos q x b).val / 2 % 4))) = (x.2, b)
    rw [markedBoundaryPos_mod, markedBoundaryPos_par]
    cases x.2 <;> cases b <;> rfl

theorem markedBoundaryPos_succ x :
    markedBoundaryPos q x false + 1 = markedBoundaryPos q x true := by
  apply Fin.ext
  rw [fin_succ_val]
  have ht := (markedBoundaryPos q x true).isLt
  change (8 * x.1.val + (if x.2 then 2 else 0) + 0 + 1) % (8 * q) =
    8 * x.1.val + (if x.2 then 2 else 0) + 1
  change 8 * x.1.val + (if x.2 then 2 else 0) + 1 < 8 * q at ht
  simpa [add_zero] using Nat.mod_eq_of_lt ht

theorem gvc_markedBoundaryPos_end x :
    gvc q (markedBoundaryPos q x true + 1) = none := by
  rw [gvc, if_pos]
  rw [fin_succ_val]
  have ht : (markedBoundaryPos q x true).val + 1 < 8 * q := by
    obtain ⟨h, t⟩ := x
    have := h.isLt
    cases t <;> simp only [markedBoundaryPos, Bool.false_eq_true, ↓reduceIte] <;> omega
  grind [Nat.mod_eq_of_lt, markedBoundaryPos_par]

theorem gvc_endpoint p :
    gvc q p = none ∨ gvc q p = some ((gec q p).1, (gec q p).2.1) := by
  unfold gvc
  split_ifs with hp
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem gvc_succ_endpoint p :
    gvc q (p + 1) = none ∨ gvc q (p + 1) = some ((gec q p).1, (gec q p).2.1) := by
  have ht := p.isLt
  have hv := fin_succ_val p
  by_cases he : (p + 1).val % 2 = 0
  · simp_all [gvc]
  · have hs : (p + 1).val = p.val + 1 := by
      rw [hv]
      apply Nat.mod_eq_of_lt
      by_contra hn
      have hn' : p.val + 1 = 8 * q := by omega
      rw [hv, hn', Nat.mod_self] at he
      exact he rfl
    have hp : p.val % 2 = 0 := by omega
    apply Or.inr
    rw [gvc, if_neg he]
    apply congrArg some
    apply Prod.ext
    · apply Fin.ext
      change (p + 1).val / 2 / 4 = p.val / 2 / 4
      omega
    · change decide ((p + 1).val / 2 % 4 % 2 = 1) = decide (p.val / 2 % 4 % 2 = 1)
      have hhalf : (p + 1).val / 2 = p.val / 2 := by omega
      rw [hhalf]

theorem gSig_boundary_path x :
    gSig q (x.1.val, x.2) =
      bdEdge (gc q) (markedBoundaryPos q x false) ++ bdEdge (gc q) (markedBoundaryPos q x true) := by
  rw [gSig, Nat.mod_eq_of_lt x.1.isLt]
  change pPath (gc q) (8 * x.1.val + (if x.2 then 2 else 0)) = _
  rw [pPath_eq]
  have h₀ : cyc (8 * q) (8 * x.1.val + (if x.2 then 2 else 0)) =
      markedBoundaryPos q x false := by
    apply Fin.ext
    have ht := (markedBoundaryPos q x false).isLt
    simpa [cyc, markedBoundaryPos, Bool.false_eq_true, ↓reduceIte, add_zero] using
      Nat.mod_eq_of_lt ht
  have h₁ : cyc (8 * q) (8 * x.1.val + (if x.2 then 2 else 0) + 1) =
      markedBoundaryPos q x true := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (markedBoundaryPos q x true).isLt
  rw [h₀, h₁]

universe v
variable {G : Type v} [Group G]
  (c : OrdCocycle (NeSpx (cmpRel (SCell (gvc q) (gec q) (gc q)))) G)

theorem read_bdEdge p :
    c.readPath (bdEdge (gc q) p) =
      (barycentricCocycle c).val (cV (gc q) p) (cE (gc q) p) *
        ((barycentricCocycle c).val (cV (gc q) (p + 1)) (cE (gc q) p))⁻¹ := by
  rw [bdEdge, OrdCocycle.readPath_append, ← revPath_edgeHop, OrdCocycle.readPath_revPath,
    barycentricCocycle_val c (cV_le_cE (gc q) p),
    barycentricCocycle_val c (cV1_le_cE (gc q) p)]

def boundaryMarkValue (d : OrdCocycle (SCell (gvc q) (gec q) (gc q)) G) (x : Fin q × Bool) : G :=
  d.val (.vtx none) (.bed (x.1, x.2, false)) *
    (d.val (.vtx (some x)) (.bed (x.1, x.2, false)))⁻¹ *
    (d.val (.vtx (some x)) (.bed (x.1, x.2, true)) *
      (d.val (.vtx none) (.bed (x.1, x.2, true)))⁻¹)

theorem read_gSig_boundaryMarkValue x :
    c.readPath (gSig q (x.1.val, x.2)) = boundaryMarkValue q (barycentricCocycle c) x := by
  rw [gSig_boundary_path, OrdCocycle.readPath_append, read_bdEdge, read_bdEdge,
    markedBoundaryPos_succ]
  simp [cV, cE, gvc_markedBoundaryPos_false, gvc_markedBoundaryPos_true,
    gvc_markedBoundaryPos_end, gec_markedBoundaryPos, boundaryMarkValue, toS]
end

section
open ASC
variable (q : ℕ) [NeZero q]
abbrev GenusVertex := SCell (gvc q) (gec q) (gc q)

instance genusVertexLinearOrder : LinearOrder (GenusVertex q) := by
  classical
  exact LinearOrder.lift' (toLinearExtension : GenusVertex q → LinearExtension (GenusVertex q))
    (fun _ _ h => h)

/-- The actual sequence of oriented cellular cancellation pairs. -/
theorem exists_genus_geometric_chainCollapse :
    ∃ lp,
      Collapse.IsPairCollapse (spineInc (orderComplex (GenusVertex q))) lp
        (topCubes (orderComplex (GenusVertex q))) ∧
      CollapseChain.IsChainCollapse (cubeBdry (V := GenusVertex q)) lp ∧
      ∀ o,
        simpBdry o = 0 →
        (∀ σ, σ.card ≠ 3 → o σ = 0) →
        (∀ σ, σ ∉ (orderComplex (GenusVertex q)).faces → o σ = 0) →
        CollapseChain.cmap (cubeBdry (V := GenusVertex q)) lp
          (Sum.elim 0 (fun τ => -o τ)) = 0 := by
  obtain ⟨l, hl⟩ := genus_spine_collapse q
  obtain ⟨lp, hm, hp, hc⟩ := exists_geometric_chainCollapse (Finset.Subset.refl _) hl
  exact ⟨lp, hp, hc, fun o hcyc hsupp hfaces =>
    cutSurface_cmap_eq_zero hcyc hsupp hfaces hl hm hc⟩

/-- Choose cut facets for all positive corner cubes while retaining both certificates and
the proved vanishing of the cut-surface cycle. -/
theorem exists_genus_cut_geometric_chainCollapse :
    ∃ lp,
      Collapse.IsPairCollapse (spineInc (orderComplex (GenusVertex q))) lp
        (topCubes (orderComplex (GenusVertex q))) ∧
      CollapseChain.IsChainCollapse (cubeBdry (V := GenusVertex q)) lp ∧
      (∀ o,
        simpBdry o = 0 →
        (∀ σ, σ.card ≠ 3 → o σ = 0) →
        (∀ σ, σ ∉ (orderComplex (GenusVertex q)).faces → o σ = 0) →
        CollapseChain.cmap (cubeBdry (V := GenusVertex q)) lp
          (Sum.elim 0 (fun τ => -o τ)) = 0) ∧
      ∀ p ∈ lp, p.1 = posCube (freeSet p.1) → p.2 = Sum.inr (freeSet p.1) := by
  obtain ⟨lp, hp, _⟩ := exists_genus_geometric_chainCollapse q
  have hn := preferCutFaces_isPairCollapse (Finset.Subset.refl _) hp
  have hc := preferCutFaces_isChainCollapse (Finset.Subset.refl _) hp
  refine ⟨preferCutFaces lp, hn, hc, ?_, ?_⟩
  · intro o hcyc hsupp hfaces
    exact cutSurface_cmap_eq_zero hcyc hsupp hfaces hn.map_fst rfl hc
  · intro p hp hpos
    exact preferCutFaces_positive_pair hp hpos

/-- The actual sequence retains geometric and oriented certificates and uses the cut facet
of every positive corner cube. -/
def genusChainCollapse := Classical.choose (exists_genus_cut_geometric_chainCollapse q)

theorem genusChainCollapse_isPairCollapse :
    Collapse.IsPairCollapse (spineInc (orderComplex (GenusVertex q))) (genusChainCollapse q)
      (topCubes (orderComplex (GenusVertex q))) :=
  (Classical.choose_spec (exists_genus_cut_geometric_chainCollapse q)).1

theorem genusChainCollapse_isChainCollapse :
    CollapseChain.IsChainCollapse (cubeBdry (V := GenusVertex q)) (genusChainCollapse q) :=
  (Classical.choose_spec (exists_genus_cut_geometric_chainCollapse q)).2.1

theorem genusChainCollapse_cutSurface_eq_zero
    o (hcyc : simpBdry o = 0)
    (hsupp : ∀ σ, σ.card ≠ 3 → o σ = 0)
    (hfaces : ∀ σ, σ ∉ (orderComplex (GenusVertex q)).faces → o σ = 0) :
    CollapseChain.cmap (cubeBdry (V := GenusVertex q)) (genusChainCollapse q)
      (Sum.elim 0 (fun τ => -o τ)) = 0 :=
  (Classical.choose_spec (exists_genus_cut_geometric_chainCollapse q)).2.2.1 o hcyc hsupp hfaces

theorem genusChainCollapse_positive_pair
    p
    (hp : p ∈ genusChainCollapse q) (hpos : p.1 = posCube (freeSet p.1)) :
    p.2 = Sum.inr (freeSet p.1) :=
  (Classical.choose_spec (exists_genus_cut_geometric_chainCollapse q)).2.2.2 p hp hpos

theorem genusChainCollapse_old_face_nonpositive
    t g
    (hp : (t, Sum.inl g) ∈ genusChainCollapse q) : t ≠ posCube (freeSet t) := by
  intro ht
  have hh := genusChainCollapse_positive_pair q (t, Sum.inl g) hp ht
  cases hh

/-- Every cut triangle is removed by its own positive corner cube. -/
theorem genusChainCollapse_removes_cut_triangle (σ : Finset (GenusVertex q))
    (hσ : IsTri (orderComplex (GenusVertex q)) σ) :
    Sum.inr σ ∈ (genusChainCollapse q).map Prod.snd := by
  have ht : posCube σ ∈ topCubes (orderComplex (GenusVertex q)) := by simp_all
  obtain ⟨f, hf⟩ := (genusChainCollapse_isPairCollapse q).covers ht
  have he : f = Sum.inr σ := by
    simpa using genusChainCollapse_positive_pair q (posCube σ, f) hf (by simp)
  subst f
  grind
end

section
open Mirror Comb BlockFamily
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (a b : ℕ → α)
  (q : ℕ) [NeZero q]
abbrev finiteSig (x : Fin q × Bool) := gSig q (x.1.val, x.2)

def finitePairs q : List ((Fin q × Bool) × (Fin q × Bool)) :=
  (List.finRange q).map fun h => ((h, false), (h, true))

/-- Reindexing the surface word by the finite set of its handles. -/
theorem commWord_finitePairs {G : Type} [Group G] (f : ℕ × Bool → G) :
    commWord (fun x => f (x.1.val, x.2)) (finitePairs q) =
      commWord f (genPairs q) := by
  simp [finitePairs, genPairs, commWord, List.map_map]
  have h := List.map_coe_finRange_eq_range (n := q)
  rw [← h, List.map_map]
  rfl

local instance genusPi1Group : Group
    (Pi1 (orderCx (NeSpx (cmpRel (SCell (gvc q) (gec q) (gc q))))) (gBase q)) :=
  @Pi1.instGroup (orderCx (NeSpx (cmpRel (SCell (gvc q) (gec q) (gc q))))) (gBase q)

/-- The finite list of marked loops bounds the canonical surface polygon. -/
theorem finite_hfilling :
    commWord (fun x =>
      Pi1.mk (⟨finiteSig q x, isPath_gSig q (x.1.val, x.2)⟩ :
        Loop (orderCx (NeSpx (cmpRel (SCell (gvc q) (gec q) (gc q))))) (gBase q)))
      (finitePairs q) = 1 :=
  (commWord_finitePairs q _).trans (genus_hfilling q)

abbrev finiteLw (_ : PUnit.{1}) (x : Fin q × Bool) : List (α × Bool) :=
  genusLw a b q (PUnit.unit.{1} : PUnit.{1}) (x.1.val, x.2)
end

section
open Mirror Comb
variable (q : ℕ) [NeZero q]
abbrev MarkingSurfaceCell := SCell (gvc q) (gec q) (gc q)
abbrev MarkingSurfaceEdge := (orderCx (NeSpx (cmpRel (MarkingSurfaceCell q)))).E

def markingBaseCell : MarkingSurfaceCell q := .vtx none
def markingMidCell (i : Fin q × Bool) : MarkingSurfaceCell q := .vtx (some i)
def markingBedCell (i : Fin q × Bool) (b : Bool) : MarkingSurfaceCell q :=
  .bed (i.1, i.2, b)

theorem markingBaseLe i b :
    markingBaseCell q ≤ markingBedCell q i b := by
  cases b with
  | false =>
    simpa [cV, cE, gvc_markedBoundaryPos_false, gec_markedBoundaryPos,
      markingBaseCell, markingBedCell, toS] using
      cV_le_cE (gc q) (markedBoundaryPos q i false)
  | true =>
    simpa [cV, cE, gvc_markedBoundaryPos_end, gec_markedBoundaryPos,
      markingBaseCell, markingBedCell, toS] using
      cV1_le_cE (gc q) (markedBoundaryPos q i true)

theorem markingMidLe i b :
    markingMidCell q i ≤ markingBedCell q i b := by
  cases b with
  | false =>
    simpa [markedBoundaryPos_succ, cV, cE, gvc_markedBoundaryPos_true,
      gec_markedBoundaryPos, markingMidCell, markingBedCell, toS] using
      cV1_le_cE (gc q) (markedBoundaryPos q i false)
  | true =>
    simpa [cV, cE, gvc_markedBoundaryPos_true, gec_markedBoundaryPos,
      markingMidCell, markingBedCell, toS] using
      cV_le_cE (gc q) (markedBoundaryPos q i true)

def markingBaseFlag (i : Fin q × Bool) (b : Bool) : MarkingSurfaceEdge q :=
  ⟨(spx1 (markingBaseCell q), spx2 (markingBaseLe q i b)),
    spx1_le_spx2_left (markingBaseLe q i b)⟩

def markingBedBaseFlag (i : Fin q × Bool) (b : Bool) : MarkingSurfaceEdge q :=
  ⟨(spx1 (markingBedCell q i b), spx2 (markingBaseLe q i b)),
    spx1_le_spx2_right (markingBaseLe q i b)⟩

def markingMidFlag (i : Fin q × Bool) (b : Bool) : MarkingSurfaceEdge q :=
  ⟨(spx1 (markingMidCell q i), spx2 (markingMidLe q i b)),
    spx1_le_spx2_left (markingMidLe q i b)⟩

def markingBedMidFlag (i : Fin q × Bool) (b : Bool) : MarkingSurfaceEdge q :=
  ⟨(spx1 (markingBedCell q i b), spx2 (markingMidLe q i b)),
    spx1_le_spx2_right (markingMidLe q i b)⟩

/-- The edge detecting the marking `i`, traversed positively at its start. -/
def markingFirstEdge (i : Fin q × Bool) : MarkingSurfaceEdge q := markingBaseFlag q i false

def markingTail (i : Fin q × Bool) : List (MarkingSurfaceEdge q × Bool) :=
  [(markingBedBaseFlag q i false, false),
    (markingBedMidFlag q i false, true),
    (markingMidFlag q i false, false),
    (markingMidFlag q i true, true),
    (markingBedMidFlag q i true, false),
    (markingBedBaseFlag q i true, true),
    (markingBaseFlag q i true, false)]

/-- This is an equality of the original geometric paths, before passing to
path chains or projecting any cover sheets. -/
theorem gSig_first_edge i :
    gSig q (i.1.val, i.2) = (markingFirstEdge q i, true) :: markingTail q i := by
  rw [gSig_boundary_path]
  simp only [bdEdge, edgeHop, edgeHopRev, hop, List.cons_append, List.nil_append,
    ordPos, ordNeg, markedBoundaryPos_succ, cV, cE,
    gvc_markedBoundaryPos_false, gvc_markedBoundaryPos_true,
    gvc_markedBoundaryPos_end, gec_markedBoundaryPos]
  rfl

theorem markingBaseFlag_eq_iff i j b c :
    markingBaseFlag q i b = markingBaseFlag q j c ↔ i = j ∧ b = c := by
  constructor
  · intro h
    have ht := congrArg (fun e => e.1.2.1) h
    change ({markingBaseCell q, markingBedCell q i b} : Finset (MarkingSurfaceCell q)) =
      {markingBaseCell q, markingBedCell q j c} at ht
    have hm : markingBedCell q i b ∈
        ({markingBaseCell q, markingBedCell q j c} : Finset (MarkingSurfaceCell q)) := by
      rw [← ht]
      simp
    simp at hm
    rcases hm with hm | hm
    · cases hm
    · have he := Cell.bed.inj hm
      exact ⟨congrArg (fun x => (x.1, x.2.1)) he,
        congrArg (fun x => x.2.2) he⟩
  · simp_all

theorem markingFirstEdge_injective : Function.Injective (markingFirstEdge q) := by
  intro i j h
  exact ((markingBaseFlag_eq_iff q i j false false).mp h).1

theorem markingFirstEdge_ne_base_true i j :
    markingFirstEdge q i ≠ markingBaseFlag q j true := by
  intro h
  have hf := ((markingBaseFlag_eq_iff q i j false true).mp h).2
  cases hf

theorem markingFirstEdge_ne_mid i j b :
    markingFirstEdge q i ≠ markingMidFlag q j b := by
  intro h
  have hs := congrArg (fun e => e.1.1.1) h
  have he := Finset.singleton_inj.mp hs
  cases he

theorem markingFirstEdge_ne_bed_base i j b :
    markingFirstEdge q i ≠ markingBedBaseFlag q j b := by
  intro h
  have hs := congrArg (fun e => e.1.1.1) h
  have he := Finset.singleton_inj.mp hs
  cases he

theorem markingFirstEdge_ne_bed_mid i j b :
    markingFirstEdge q i ≠ markingBedMidFlag q j b := by
  intro h
  have hs := congrArg (fun e => e.1.1.1) h
  have he := Finset.singleton_inj.mp hs
  cases he

/-- No marking's tail uses any distinguished edge, in either orientation. -/
theorem markingTail_avoids_firstEdge i j
    a (ha : a ∈ markingTail q j) :
    a.1 ≠ markingFirstEdge q i := by
  simp [markingTail, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · grind [markingFirstEdge_ne_bed_base]
  · grind [markingFirstEdge_ne_bed_mid]
  · grind [markingFirstEdge_ne_mid]
  · grind [markingFirstEdge_ne_mid]
  · grind [markingFirstEdge_ne_bed_mid]
  · grind [markingFirstEdge_ne_bed_base]
  · grind [markingFirstEdge_ne_base_true]
end

section
open Mirror ASC
variable (q : ℕ) [NeZero q]
abbrev GenusTruncatedCell := TruncatedCell (cmpRel (GenusVertex q))

def genusSpineCellSet : Set (GenusTruncatedCell q) :=
  {c | truncatedCellDimension c ≤ 2 ∧
    truncatedFaceIndex c ∉ (genusChainCollapse q).map Prod.snd}

/-- The cells of the actual spine, retaining their face order. -/
def GenusSpineCell := {c : GenusTruncatedCell q // c ∈ genusSpineCellSet q}

instance : PartialOrder (GenusSpineCell q) := Subtype.partialOrder _

instance : Finite (GenusSpineCell q) :=
  Finite.of_injective (fun c : GenusSpineCell q => truncatedFaceIndex c.1)
    (fun _ _ h => Subtype.ext (truncatedFaceIndex_injective h))

theorem genus_removedFace_dimension (c : GenusTruncatedCell q)
    (hc : truncatedFaceIndex c ∈ (genusChainCollapse q).map Prod.snd) :
    truncatedCellDimension c = 2 := by
  obtain ⟨p, hp, he⟩ := List.mem_map.mp hc
  have hi := (genusChainCollapse_isPairCollapse q).pair_inc hp
  rw [he] at hi
  cases c with
  | inl c =>
    have hd : (freeSet (qCubeToCoordinate c.1)).card = 2 := by grind [freeSet_qCubeToCoordinate, truncatedFaceIndex, spineInc]
    simpa [truncatedCellDimension] using hd
  | inr σ =>
    have hs : IsTri (orderComplex (GenusVertex q)) σ.1 := by grind [truncatedFaceIndex, spineInc]
    change σ.1.card - 1 = 2
    rw [hs.2]

/-- Every vertex and edge survives, since all chosen faces have dimension two. -/
theorem genusSpineCellSet_of_dimension_lt_two (c : GenusTruncatedCell q)
    (hc : truncatedCellDimension c < 2) : c ∈ genusSpineCellSet q := by
  refine ⟨Nat.le_of_lt hc, ?_⟩
  intro hm
  simp_all [genus_removedFace_dimension]

theorem genusSpineCell_dimension_le_two (c : GenusSpineCell q) :
    truncatedCellDimension c.1 ≤ 2 := c.2.1

theorem genus_simplex_mem_faces {σ : Finset (GenusVertex q)}
    (hσ : IsSimplex (cmpRel (GenusVertex q)) σ) :
    σ ∈ (orderComplex (GenusVertex q)).faces := by
  intro a ha b hb _
  exact (isSimplex_cmpRel_iff.mp hσ) a ha b hb

theorem genus_oldCell_removed_iff_dimension_three
    c :
    qCubeToCoordinate c.1 ∈ (genusChainCollapse q).map Prod.fst ↔
      truncatedCellDimension (Sum.inl c : GenusTruncatedCell q) = 3 := by
  constructor
  · intro hm
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
    have ht := (genusChainCollapse_isPairCollapse q).top_mem hp
    rw [he] at ht
    simpa [truncatedCellDimension] using (mem_topCubes.mp ht).2
  · intro hd
    have ht : qCubeToCoordinate c.1 ∈ topCubes (orderComplex (GenusVertex q)) := by
      apply mem_topCubes.mpr
      rw [freeSet_qCubeToCoordinate]
      exact ⟨genus_simplex_mem_faces q c.1.isSimplex, hd⟩
    obtain ⟨f, hf⟩ := (genusChainCollapse_isPairCollapse q).covers ht
    exact List.mem_map.mpr ⟨(qCubeToCoordinate c.1, f), hf, rfl⟩

theorem genusTruncatedCell_dimension_le_three (c : GenusTruncatedCell q) :
    truncatedCellDimension c ≤ 3 := by
  cases c with
  | inl c => exact genus_chain_card_le_three q (genus_simplex_mem_faces q c.1.isSimplex)
  | inr σ =>
    have hs := genus_chain_card_le_three q (genus_simplex_mem_faces q σ.2.2)
    change σ.1.card - 1 ≤ 3
    omega

theorem genus_cutCell_dimension_le_two (σ : CutCell (cmpRel (GenusVertex q))) :
    truncatedCellDimension (Sum.inr σ : GenusTruncatedCell q) ≤ 2 := by
  have hs := genus_chain_card_le_three q (genus_simplex_mem_faces q σ.2.2)
  change σ.1.card - 1 ≤ 2
  omega

/-- Exact survival criterion: remove precisely the chosen top cells and their chosen faces. -/
theorem genusSpineCellSet_iff_survives (c : GenusTruncatedCell q) :
    c ∈ genusSpineCellSet q ↔
      truncatedFaceIndex c ∉ (genusChainCollapse q).map Prod.snd ∧
      (match c with
        | .inl d => qCubeToCoordinate d.1 ∉ (genusChainCollapse q).map Prod.fst
        | .inr _ => True) := by
  cases c with
  | inl c =>
    have hmax := genusTruncatedCell_dimension_le_three q (Sum.inl c)
    dsimp only
    rw [genus_oldCell_removed_iff_dimension_three]
    constructor
    · intro h
      exact ⟨h.2, by have := h.1; omega⟩
    · rintro ⟨hf, ht⟩
      exact ⟨by omega, hf⟩
  | inr σ =>
    constructor
    · intro h
      exact ⟨h.2, trivial⟩
    · rintro ⟨hf, _⟩
      exact ⟨genus_cutCell_dimension_le_two q σ, hf⟩

theorem genusSpineCellDimension_strictMono :
    StrictMono (fun c : GenusSpineCell q => truncatedCellDimension c.1) := by
  intro c d hcd
  apply truncatedCellDimension_strictMono
  exact hcd

/-- The genuine finite simplicial two-complex associated with the surviving cells. -/
def genusSpineCx : Comb.Complex2 := Comb.strictOrderCx (GenusSpineCell q)

instance : Finite (genusSpineCx q).E :=
  inferInstanceAs (Finite (Comb.strictOrderCx (GenusSpineCell q)).E)
instance : Finite (genusSpineCx q).F :=
  inferInstanceAs (Finite (Comb.strictOrderCx (GenusSpineCell q)).F)

def genusSpineCellToOld (c : GenusSpineCell q) : QOld (cmpRel (GenusVertex q)) :=
  truncatedCellRetraction c.1

theorem genusSpineCellToOld_monotone : Monotone (genusSpineCellToOld q) :=
  fun _ _ h => truncatedCellRetraction_monotone h

/-- The comparison to the older cube-poset block is constructed from the actual cells. -/
def genusSpineToOld : Comb.Hom (genusSpineCx q) (Comb.orderCx (QOld (cmpRel (GenusVertex q)))) :=
  Comb.Hom.comp (Comb.orderCxMap (genusSpineCellToOld q) (genusSpineCellToOld_monotone q))
    (Comb.strictOrderIncl (GenusSpineCell q))

/-- The full cut one-skeleton survives. This supplies the cells of the canonical markings. -/
def genusSpineCutCell (σ : NeSpx (cmpRel (GenusVertex q))) (hσ : σ.1.card ≤ 2) :
    GenusSpineCell q :=
  ⟨Sum.inr ⟨σ.1, σ.2⟩, genusSpineCellSet_of_dimension_lt_two q _ (by
    change σ.1.card - 1 < 2
    omega)⟩
end

section
open RACG Mirror ASC
variable (q : ℕ) [NeZero q]

theorem genus_truncated_three_boundary_collapse_zero
    (r : QThreeCube (cmpRel (GenusVertex q)) →₀ ℤ) :
    CollapseChain.cmap (cubeBdry (V := GenusVertex q)) (genusChainCollapse q)
      (qThreeTruncatedCoordinateBoundary r) = 0 := by
  apply qThreeTruncatedBoundary_collapse_zero _ (genusChainCollapse_isChainCollapse q)
  intro c _
  apply (genusChainCollapse_isPairCollapse q).covers
  apply mem_topCubes.mpr
  rw [freeSet_qCubeToCoordinate]
  exact ⟨genus_simplex_mem_faces q c.1.isSimplex, c.2⟩

/-- Every cut cell surviving the actual genus collapse has at most two vertices. -/
theorem genusSpine_cut_card_le_two (σ : CutCell (cmpRel (GenusVertex q)))
    (hσ : (Sum.inr σ : GenusTruncatedCell q) ∈ genusSpineCellSet q) : σ.1.card ≤ 2 := by
  have hmax := genus_chain_card_le_three q (genus_simplex_mem_faces q σ.2.2)
  by_contra hnot
  have hthree : σ.1.card = 3 := by omega
  have hremoved := genusChainCollapse_removes_cut_triangle q σ.1
    ⟨genus_simplex_mem_faces q σ.2.2, hthree⟩
  exact hσ.2 hremoved

/-- The actual surviving-spine comparison lands entirely in quotient cube dimension
at most two, including its retained cut cells. -/
theorem genusSpineCellToOld_dimension_le_two c :
    (genusSpineCellToOld q c).1.spx.card ≤ 2 := by
  cases hc : c.1 with
  | inl d =>
      have hd := c.2.1
      simp_all [genusSpineCellToOld, truncatedCellRetraction, truncatedCellDimension]
  | inr σ =>
      have hσ := c.2
      rw [hc] at hσ
      have hcard := genusSpine_cut_card_le_two q σ hσ
      simp_all [genusSpineCellToOld, truncatedCellRetraction, posQCube]
end

section
open Mirror Comb
variable (q : ℕ) [NeZero q]
theorem genus_top_cell_maximal (t : QOld (cmpRel (GenusVertex q)))
    (ht : t.1.spx.card = 3) (x : GenusTruncatedCell q)
    (htx : (Sum.inl t : GenusTruncatedCell q) ≤ x) : x = Sum.inl t := by
  have hmax := genusTruncatedCell_dimension_le_three q x
  have hmono := truncatedCellDimension_monotone htx
  change t.1.spx.card ≤ truncatedCellDimension x at hmono
  have he : truncatedCellDimension (Sum.inl t : GenusTruncatedCell q) =
      truncatedCellDimension x := by
    change t.1.spx.card = truncatedCellDimension x
    omega
  exact (truncatedCell_eq_of_le_of_dimension_eq htx he).symm

/-- A top cube has a genuine old vertex on its boundary different from any deleted two-face.
Use the negative value on every free coordinate, so the removed positive vertex is avoided. -/
theorem genus_top_boundary_nonempty f
    (hf : truncatedCellDimension f = 2) t
    (ht : t.1.spx.card = 3) :
    ∃ x : GenusTruncatedCell q, x ≠ f ∧ x < Sum.inl t := by
  let v : QCube (cmpRel (GenusVertex q)) := {
    spx := ∅
    sgn := fun j => if j ∈ t.1.spx then 1 else t.1.sgn j
    isSimplex := isSimplex_empty
    sgn_eq_zero := by simp }
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < t.1.spx.card)
  have hv : ¬ (v.spx = ∅ ∧ v.sgn = 0) := by
    rintro ⟨_, hs⟩
    have hh := congrFun hs j
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    change (if j ∈ t.1.spx then (1 : ZMod 2) else t.1.sgn j) = 0 at hh
    rw [if_pos hj] at hh
    exact h10 hh
  let w : QOld (cmpRel (GenusVertex q)) := ⟨v, hv⟩
  have hw : (Sum.inl w : GenusTruncatedCell q) ≤ Sum.inl t := by
    refine ⟨Finset.empty_subset _, ?_⟩
    intro k hk
    simp [w, v, hk]
  have hdim : truncatedCellDimension (Sum.inl w : GenusTruncatedCell q) = 0 := rfl
  refine ⟨Sum.inl w, ?_, lt_of_le_of_ne hw ?_⟩
  · grind
  · grind

theorem genus_free_face_deletion_injIn
    (C : GenusTruncatedCell q → Prop) (S : Finset (Cube (GenusVertex q)))
    (f : GenusTruncatedCell q) (t : QOld (cmpRel (GenusVertex q)))
    (hf : truncatedCellDimension f = 2) (ht : t.1.spx.card = 3)
    (htC : C (Sum.inl t))
    (hactive : ∀ d, C (Sum.inl d) →
      d.1.spx.card = 3 → qCubeToCoordinate d.1 ∈ S)
    (hfree : Collapse.IsFree (spineInc (ASC.orderComplex (GenusVertex q))) S
      (truncatedFaceIndex f) (qCubeToCoordinate t.1)) :
    InjIn C (fun x => C x ∧ x ≠ f) := by
  have hinc : qCubeToCoordinate t.1 ∈
      spineInc (ASC.orderComplex (GenusVertex q)) (truncatedFaceIndex f) := by
    have hm : qCubeToCoordinate t.1 ∈
        spineInc (ASC.orderComplex (GenusVertex q)) (truncatedFaceIndex f) ∩ S := by
      rw [hfree]
      exact Finset.mem_singleton_self _
    exact (Finset.mem_inter.mp hm).1
  have hft := truncatedCell_le_of_inc f t hinc
  have hne : (Sum.inl t : GenusTruncatedCell q) ≠ f := by
    intro he
    have hh := congrArg truncatedCellDimension he
    change t.1.spx.card = truncatedCellDimension f at hh
    omega
  apply injIn_delete_free_face htC hft hne
  intro x hx hfx hxf
  have hdim : truncatedCellDimension x = 3 := by
    have hlt := truncatedCellDimension_strictMono (lt_of_le_of_ne hfx hxf.symm)
    have hmax := genusTruncatedCell_dimension_le_three q x
    omega
  cases x with
  | inr σ => grind [genus_cutCell_dimension_le_two]
  | inl d =>
    have hd := hdim
    have hL : d.1.spx ∈ (ASC.orderComplex (GenusVertex q)).faces := by
      intro a ha b hb _
      exact (isSimplex_cmpRel_iff.mp d.1.isSimplex) a ha b hb
    have hi := truncatedCell_inc_of_le f d hfx hf hd hL
    have hm := Finset.mem_inter.mpr ⟨hi, hactive d hx hd⟩
    rw [hfree] at hm
    have he :=
      Finset.mem_singleton.mp hm
    have hc := qCubeCoordinateEquiv.injective (Subtype.ext he)
    exact congrArg Sum.inl (Subtype.ext hc)

/-- The boundary of a later cube contains no face deleted in the prefix of the actual
chosen collapse. This prevents earlier steps from puncturing the next cube's boundary. -/
theorem genus_later_top_boundary_avoids_prefix_faces
    (left right : List (Cube (GenusVertex q) ×
      (Cube (GenusVertex q) ⊕ Finset (GenusVertex q))))
    (hl : genusChainCollapse q = left ++ right)
    (f : GenusTruncatedCell q) (t : QOld (cmpRel (GenusVertex q)))
    (ht : qCubeToCoordinate t.1 ∈ right.map Prod.fst)
    (hft : f ≤ Sum.inl t) : truncatedFaceIndex f ∉ left.map Prod.snd := by
  intro hf
  obtain ⟨p, hp, hpf⟩ := List.mem_map.mp hf
  obtain ⟨r, hr, hrt⟩ := List.mem_map.mp ht
  have hfullf : truncatedFaceIndex f ∈ (genusChainCollapse q).map Prod.snd := by simp_all
  have hfullt : qCubeToCoordinate t.1 ∈ (genusChainCollapse q).map Prod.fst := by simp_all
  have hdimf := genus_removedFace_dimension q f hfullf
  have hdimt :=
    (genus_oldCell_removed_iff_dimension_three q t).mp hfullt
  have hL : t.1.spx ∈ (ASC.orderComplex (GenusVertex q)).faces := by
    intro a ha b hb _
    exact (isSimplex_cmpRel_iff.mp t.1.isSimplex) a ha b hb
  have hi := truncatedCell_inc_of_le f t hft hdimf hdimt hL
  have hc := genusChainCollapse_isPairCollapse q
  rw [hl] at hc
  have hn := hc.prefix_faces_avoid_suffix_tops hp hr
  simp_all
abbrev GenusCollapsePair := Cube (GenusVertex q) ×
  (Cube (GenusVertex q) ⊕ Finset (GenusVertex q))

def genusCollapseStage (left : List (GenusCollapsePair q)) (c : GenusTruncatedCell q) : Prop :=
  truncatedFaceIndex c ∉ left.map Prod.snd ∧
    match c with
    | .inl d => qCubeToCoordinate d.1 ∉ left.map Prod.fst
    | .inr _ => True

theorem genusCollapseStage_nil c : genusCollapseStage q [] c := by grind [genusCollapseStage]

theorem genusCollapseStage_final_iff c :
    genusCollapseStage q (genusChainCollapse q) c ↔ c ∈ genusSpineCellSet q :=
  (genusSpineCellSet_iff_survives q c).symm

theorem genusCollapseStage_active_top left
    t (hc : genusCollapseStage q left (Sum.inl t))
    (ht : t.1.spx.card = 3) :
    qCubeToCoordinate t.1 ∈ Collapse.remainingTops
      (topCubes (ASC.orderComplex (GenusVertex q))) left := by
  apply (Collapse.mem_remainingTops _ _ _).mpr
  refine ⟨mem_topCubes.mpr ⟨?_, by simpa using ht⟩, hc.2⟩
  rw [freeSet_qCubeToCoordinate]
  intro a ha b hb _
  exact (isSimplex_cmpRel_iff.mp t.1.isSimplex) a ha b hb

/-- Every strict boundary cell of a remaining top cube is still present at that stage. -/
theorem genusCollapseStage_boundary_mem left right
    (hl : genusChainCollapse q = left ++ right)
    t
    (ht : qCubeToCoordinate t.1 ∈ right.map Prod.fst)
    c (hct : c < Sum.inl t) : genusCollapseStage q left c := by
  refine ⟨genus_later_top_boundary_avoids_prefix_faces q left right hl c t ht hct.le, ?_⟩
  cases c with
  | inr σ => trivial
  | inl d =>
    intro hm
    have hfull : qCubeToCoordinate d.1 ∈ (genusChainCollapse q).map Prod.fst := by simp_all
    have hd := (genus_oldCell_removed_iff_dimension_three q d).mp hfull
    have hlt := truncatedCellDimension_strictMono hct
    have hmax := genusTruncatedCell_dimension_le_three q (Sum.inl t)
    omega

theorem genusCollapseStage_suffix_certificate left right
    (hl : genusChainCollapse q = left ++ right) :
    Collapse.IsPairCollapse (spineInc (ASC.orderComplex (GenusVertex q))) right
      (Collapse.remainingTops (topCubes (ASC.orderComplex (GenusVertex q))) left) := by
  have hc := genusChainCollapse_isPairCollapse q
  rw [hl] at hc
  exact hc.suffix

theorem genusCollapseStage_ordinary_step_iff left
    f t c :
    genusCollapseStage q (left ++ [(qCubeToCoordinate t.1, Sum.inl (qCubeToCoordinate f.1))]) c ↔
      (genusCollapseStage q left c ∧ c ≠ Sum.inl f) ∧ c ≠ Sum.inl t := by
  have hinj : Function.Injective
      (fun d : QOld (cmpRel (GenusVertex q)) => qCubeToCoordinate d.1) := by
    intro d e h
    exact Subtype.ext (qCubeCoordinateEquiv.injective (Subtype.ext h))
  cases c with
  | inl d =>
    simp [genusCollapseStage, truncatedFaceIndex, List.map_append, List.map_cons,
      List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      ne_eq, Sum.inl.injEq, hinj.eq_iff]
    tauto
  | inr σ => simp [genusCollapseStage, truncatedFaceIndex]

end

section
open Mirror Comb Nerve
variable (q : ℕ) [NeZero q]
  {P : Type} [PartialOrder P] {f : P → GenusTruncatedCell q}
theorem genus_recorded_free_face_cover_homology (hf : IsPosetCover f)
    left right
    s (t : QOld (cmpRel (GenusVertex q)))
    (hsplit : genusChainCollapse q = left ++
      ((qCubeToCoordinate t.1, truncatedFaceIndex s) :: right)) :
    AcyclicRelIn (fun p => genusCollapseStage q left (f p))
      (fun p => genusCollapseStage q left (f p) ∧ f p ≠ s) ∧
      ∀ n, ReflectsBoundsIn (fun p => genusCollapseStage q left (f p))
        (fun p => genusCollapseStage q left (f p) ∧ f p ≠ s) n := by
  let pair := (qCubeToCoordinate t.1, truncatedFaceIndex s)
  have hpair : pair ∈ genusChainCollapse q := by grind
  have hs := genus_removedFace_dimension q s
    (List.mem_map.mpr ⟨pair, hpair, rfl⟩)
  have ht : t.1.spx.card = 3 := (genus_oldCell_removed_iff_dimension_three q t).mp
    (List.mem_map.mpr ⟨pair, hpair, rfl⟩)
  have htail : qCubeToCoordinate t.1 ∈ (pair :: right).map Prod.fst := by simp [pair]
  have hcert := genusCollapseStage_suffix_certificate q left (pair :: right) hsplit
  have hi : qCubeToCoordinate t.1 ∈ spineInc (ASC.orderComplex (GenusVertex q))
      (truncatedFaceIndex s) := by
    have hm : qCubeToCoordinate t.1 ∈
        spineInc (ASC.orderComplex (GenusVertex q)) (truncatedFaceIndex s) ∩
        Collapse.remainingTops (topCubes (ASC.orderComplex (GenusVertex q))) left := by
      rw [hcert.2.1]
      exact Finset.mem_singleton_self _
    exact (Finset.mem_inter.mp hm).1
  have htC : genusCollapseStage q left (Sum.inl t) :=
    ⟨genus_later_top_boundary_avoids_prefix_faces q left (pair :: right) hsplit
      (Sum.inl t) t htail (le_refl _),
      ((Collapse.mem_remainingTops _ _ _).mp hcert.1).2⟩
  have hne : (Sum.inl t : GenusTruncatedCell q) ≠ s := by
    intro he
    have hd := congrArg truncatedCellDimension he
    change t.1.spx.card = truncatedCellDimension s at hd
    omega
  apply cover_freeFace_homology hf htC (truncatedCell_le_of_inc s t hi) hne
  intro x hx hsx hxs
  have hdim : truncatedCellDimension x = 3 := by
    have hlt := truncatedCellDimension_strictMono (lt_of_le_of_ne hsx hxs.symm)
    have hmax := genusTruncatedCell_dimension_le_three q x
    omega
  cases x with
  | inr σ =>
      have hmax := genus_cutCell_dimension_le_two q σ
      omega
  | inl d =>
      have hd : d.1.spx.card = 3 := hdim
      have hinc := truncatedCell_inc_of_le s d hsx hs hd
        (genus_simplex_mem_faces q d.1.isSimplex)
      have hm := Finset.mem_inter.mpr ⟨hinc, genusCollapseStage_active_top q left d hx hd⟩
      rw [hcert.2.1] at hm
      have he : qCubeToCoordinate d.1 = qCubeToCoordinate t.1 := Finset.mem_singleton.mp hm
      exact congrArg Sum.inl (Subtype.ext (qCubeCoordinateEquiv.injective (Subtype.ext he)))
end

section
open Mirror Comb
variable (q : ℕ) [NeZero q]

/-- Every old-face pair in the chosen collapse satisfies the ordinary comparison, with
dimension and nonpositive-corner conditions derived from the actual recorded pair. -/
theorem genus_old_pair_stage_injIn
    left right
    (f t : QOld (cmpRel (GenusVertex q)))
    (hsplit : genusChainCollapse q = left ++
      ((qCubeToCoordinate t.1, Sum.inl (qCubeToCoordinate f.1)) :: right)) :
    InjIn (genusCollapseStage q left)
      (genusCollapseStage q
        (left ++ [(qCubeToCoordinate t.1, Sum.inl (qCubeToCoordinate f.1))])) := by
  have hp : (qCubeToCoordinate t.1, Sum.inl (qCubeToCoordinate f.1)) ∈ genusChainCollapse q := by simp_all
  have hf := genus_removedFace_dimension q (Sum.inl f)
    (List.mem_map.mpr ⟨(qCubeToCoordinate t.1, Sum.inl (qCubeToCoordinate f.1)), hp, rfl⟩)
  have ht := (genus_oldCell_removed_iff_dimension_three q t).mp
    (List.mem_map.mpr ⟨(qCubeToCoordinate t.1, Sum.inl (qCubeToCoordinate f.1)), hp, rfl⟩)
  have hordinary : t.1.sgn ≠ 0 := by
    intro hs
    apply genusChainCollapse_old_face_nonpositive q (qCubeToCoordinate t.1)
      (qCubeToCoordinate f.1) hp
    simpa [freeSet_qCubeToCoordinate] using qCubeToCoordinate_sgn_zero t.1 hs
  let p : GenusCollapsePair q := (qCubeToCoordinate t.1, Sum.inl (qCubeToCoordinate f.1))
  have htail : qCubeToCoordinate t.1 ∈ (p :: right).map Prod.fst := by simp [p]
  have hc := genusCollapseStage_suffix_certificate q left (p :: right) hsplit
  have hfree := hc.2.1
  have hi : qCubeToCoordinate t.1 ∈ spineInc (ASC.orderComplex (GenusVertex q))
      (Sum.inl (qCubeToCoordinate f.1)) := by
    have hm : qCubeToCoordinate t.1 ∈
        spineInc (ASC.orderComplex (GenusVertex q)) (Sum.inl (qCubeToCoordinate f.1)) ∩
          Collapse.remainingTops (topCubes (ASC.orderComplex (GenusVertex q))) left := by
      rw [hfree]
      exact Finset.mem_singleton_self _
    exact (Finset.mem_inter.mp hm).1
  have htC : genusCollapseStage q left (Sum.inl t) :=
    ⟨genus_later_top_boundary_avoids_prefix_faces q left (p :: right) hsplit
        (Sum.inl t) t htail (le_refl _),
      ((Collapse.mem_remainingTops _ _ _).mp hc.1).2⟩
  have hface := genus_free_face_deletion_injIn q (genusCollapseStage q left)
    (Collapse.remainingTops (topCubes (ASC.orderComplex (GenusVertex q))) left)
    (Sum.inl f) t hf ht htC
    (fun d hd hdim => genusCollapseStage_active_top q left d hd hdim) hfree
  have hJ (x : GenusTruncatedCell q) :
      x ≠ Sum.inl f ∧ x < Sum.inl t ↔
        (genusCollapseStage q left x ∧ x ≠ Sum.inl f) ∧ x < Sum.inl t := by
    constructor
    · grind [genusCollapseStage_boundary_mem]
    · tauto
  have htop : InjIn (fun x => genusCollapseStage q left x ∧ x ≠ Sum.inl f)
      (fun x => (genusCollapseStage q left x ∧ x ≠ Sum.inl f) ∧ x ≠ Sum.inl t) := by
    apply injIn_delete_maximal
    · intro x _ htx
      exact genus_top_cell_maximal q t ht x htx
    · obtain ⟨x, hxf, hxt⟩ := genus_top_boundary_nonempty q (Sum.inl f) hf t ht
      exact ⟨x, (hJ x).mp ⟨hxf, hxt⟩⟩
    · exact connectedIn_congr hJ (ordinaryTruncatedBoundary_connectedIn hordinary hi)
    · intro v l hv hp hl
      have hnull := ordinaryTruncatedBoundary_simplyConnectedIn hordinary hi v l
        ((hJ v).mpr hv) hp (pathIn_mono (fun x hx => (hJ x).mpr hx) hl)
      exact hnull.mono (fun x hx => (hJ x).mp hx)
  have hpair := injIn_trans (fun _ h => h.1) hface htop
  intro v l hv hp hl hh
  have hnull := hpair v l
    ((genusCollapseStage_ordinary_step_iff q left f t v).mp hv) hp
    (pathIn_mono (fun x hx => (genusCollapseStage_ordinary_step_iff q left f t x).mp hx) hl) hh
  simp [hnull.mono, genusCollapseStage_ordinary_step_iff]
theorem genusCollapseStage_cut_step_iff left
    t hne
    c :
    genusCollapseStage q (left ++ [(qCubeToCoordinate t.1, Sum.inr t.1.spx)]) c ↔
      (genusCollapseStage q left c ∧ c ≠ Sum.inr (fullCutCell t hne)) ∧ c ≠ Sum.inl t := by
  have hinj : Function.Injective
      (fun d : QOld (cmpRel (GenusVertex q)) => qCubeToCoordinate d.1) := by
    intro d e h
    exact Subtype.ext (qCubeCoordinateEquiv.injective (Subtype.ext h))
  cases c with
  | inl d =>
    simp [genusCollapseStage, truncatedFaceIndex, List.map_append, List.map_cons,
      List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      ne_eq, Sum.inl.injEq, Sum.inl_ne_inr, hinj.eq_iff]
    tauto
  | inr σ =>
    have he : σ.1 = t.1.spx ↔ σ = fullCutCell t hne :=
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp [genusCollapseStage, truncatedFaceIndex, he]

theorem genus_cut_pair_stage_injIn
    left right
    (t : QOld (cmpRel (GenusVertex q)))
    (hne : t.1.spx.Nonempty) (ht : t.1.spx.card = 3) (hpositive : t.1.sgn = 0)
    (hsplit : genusChainCollapse q = left ++
      ((qCubeToCoordinate t.1, Sum.inr t.1.spx) :: right)) :
    InjIn (genusCollapseStage q left)
      (genusCollapseStage q
        (left ++ [(qCubeToCoordinate t.1, Sum.inr t.1.spx)])) := by
  let p : GenusCollapsePair q := (qCubeToCoordinate t.1, Sum.inr t.1.spx)
  have htail : qCubeToCoordinate t.1 ∈ (p :: right).map Prod.fst := by simp [p]
  have hc := genusCollapseStage_suffix_certificate q left (p :: right) hsplit
  have hfree := hc.2.1
  have htC : genusCollapseStage q left (Sum.inl t) :=
    ⟨genus_later_top_boundary_avoids_prefix_faces q left (p :: right) hsplit
        (Sum.inl t) t htail (le_refl _),
      ((Collapse.mem_remainingTops _ _ _).mp hc.1).2⟩
  have hf : truncatedCellDimension (Sum.inr (fullCutCell t hne) : GenusTruncatedCell q) = 2 := by
    change t.1.spx.card - 1 = 2
    omega
  have hface := genus_free_face_deletion_injIn q (genusCollapseStage q left)
    (Collapse.remainingTops (topCubes (ASC.orderComplex (GenusVertex q))) left)
    (Sum.inr (fullCutCell t hne)) t hf ht htC
    (fun d hd hdim => genusCollapseStage_active_top q left d hd hdim) hfree
  have hJ (x : GenusTruncatedCell q) :
      x ≠ Sum.inr (fullCutCell t hne) ∧ x < Sum.inl t ↔
        (genusCollapseStage q left x ∧ x ≠ Sum.inr (fullCutCell t hne)) ∧ x < Sum.inl t := by
    constructor
    · grind [genusCollapseStage_boundary_mem]
    · tauto
  have htop : InjIn (fun x => genusCollapseStage q left x ∧ x ≠ Sum.inr (fullCutCell t hne))
      (fun x => (genusCollapseStage q left x ∧ x ≠ Sum.inr (fullCutCell t hne)) ∧ x ≠ Sum.inl t) := by
    apply injIn_delete_maximal
    · intro x _ htx
      exact genus_top_cell_maximal q t ht x htx
    · obtain ⟨x, hxf, hxt⟩ := genus_top_boundary_nonempty q (Sum.inr (fullCutCell t hne)) hf t ht
      exact ⟨x, (hJ x).mp ⟨hxf, hxt⟩⟩
    · exact connectedIn_congr hJ (positiveCutPuncturedBoundary_connectedIn t hne hpositive ht)
    · intro v l hv hp hl
      have hnull := positiveCutPuncturedBoundary_simplyConnectedIn t hne hpositive ht v l
        ((hJ v).mpr hv) hp (pathIn_mono (fun x hx => (hJ x).mpr hx) hl)
      exact hnull.mono (fun x hx => (hJ x).mp hx)
  have hpair := injIn_trans (fun _ h => h.1) hface htop
  intro v l hv hp hl hh
  have hnull := hpair v l
    ((genusCollapseStage_cut_step_iff q left t hne v).mp hv) hp
    (pathIn_mono (fun x hx => (genusCollapseStage_cut_step_iff q left t hne x).mp hx) hl) hh
  simp_all [hnull.mono, genusCollapseStage_cut_step_iff]


/-- Every recorded cut-face pair satisfies the local collapse comparison. -/
theorem genus_recorded_cut_pair_stage_injIn
    left right
    (σ : CutCell (cmpRel (GenusVertex q))) (t : QOld (cmpRel (GenusVertex q)))
    (hsplit : genusChainCollapse q = left ++
      ((qCubeToCoordinate t.1, Sum.inr σ.1) :: right)) :
    InjIn (genusCollapseStage q left)
      (genusCollapseStage q (left ++ [(qCubeToCoordinate t.1, Sum.inr σ.1)])) := by
  have hp : (qCubeToCoordinate t.1, Sum.inr σ.1) ∈ genusChainCollapse q := by simp_all
  have ht := (genus_oldCell_removed_iff_dimension_three q t).mp
    (List.mem_map.mpr ⟨(qCubeToCoordinate t.1, Sum.inr σ.1), hp, rfl⟩)
  have hc := genusCollapseStage_suffix_certificate q left
    ((qCubeToCoordinate t.1, Sum.inr σ.1) :: right) hsplit
  have hi : qCubeToCoordinate t.1 ∈ spineInc (ASC.orderComplex (GenusVertex q))
      (Sum.inr σ.1) := by
    have hm : qCubeToCoordinate t.1 ∈ spineInc (ASC.orderComplex (GenusVertex q))
        (Sum.inr σ.1) ∩
        Collapse.remainingTops (topCubes (ASC.orderComplex (GenusVertex q))) left := by
      rw [hc.2.1]
      exact Finset.mem_singleton_self _
    exact (Finset.mem_inter.mp hm).1
  have he : qCubeToCoordinate t.1 = posCube σ.1 := by
    simp [spineInc] at hi
    split at hi
    · simp_all
    · simp at hi
  have hs : t.1.spx = σ.1 := by
    have hh := congrArg freeSet he
    simpa using hh
  have hpositive : t.1.sgn = 0 := by
    funext v
    have hh := qCubeToCoordinate_parity t.1 v
    rw [he] at hh
    by_cases hv : v ∈ σ.1 <;> simp_all [posCube]
  have hne := hs.symm ▸ σ.2.1
  have hstep := genus_cut_pair_stage_injIn q left right t hne ht hpositive
    (by simpa [hs] using hsplit)
  simpa [hs] using hstep

end

section
open Mirror Comb Nerve
variable (q : ℕ) [NeZero q]
  {P : Type} [PartialOrder P] {f : P → GenusTruncatedCell q}
theorem genus_cut_lifted_link_fillings (hf : IsPosetCover f)
    left right
    t hne
    (ht : t.1.spx.card = 3) (hpositive : t.1.sgn = 0)
    (hsplit : genusChainCollapse q = left ++
      ((qCubeToCoordinate t.1, Sum.inr t.1.spx) :: right))
    v (hv : f v = Sum.inl t) n :
    FillsDegreeIn (fun p =>
      (genusCollapseStage q left (f p) ∧ f p ≠ Sum.inr (fullCutCell t hne)) ∧ p < v) n := by
  let pair : GenusCollapsePair q := (qCubeToCoordinate t.1, Sum.inr t.1.spx)
  have htail : qCubeToCoordinate t.1 ∈ (pair :: right).map Prod.fst := by simp [pair]
  let e : {x : GenusTruncatedCell q // x < f v ∧ x ≠ Sum.inr (fullCutCell t hne)} ≃o
      CutPuncturedBoundary t hne := {
    toFun := fun x => ⟨x.1, hv ▸ x.2.1, x.2.2⟩
    invFun := fun x => ⟨x.1, hv.symm ▸ x.2.1, x.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := by intros; rfl }
  let E := (hf.puncturedLowerOrderIso v (Sum.inr (fullCutCell t hne))).trans e
  have hfill := exists_bdry_eq_of_cycle_of_orderIso E
    (positiveCutPuncturedBoundary_acyclic t hne hpositive ht)
  have hnonempty : ∃ p : P, p < v ∧ f p ≠ Sum.inr (fullCutCell t hne) := by
    have hdim : truncatedCellDimension (Sum.inr (fullCutCell t hne) : GenusTruncatedCell q) = 2 := by
      change t.1.spx.card - 1 = 2
      omega
    obtain ⟨x, hxs, hxt⟩ := genus_top_boundary_nonempty q (Sum.inr (fullCutCell t hne))
      hdim t ht
    exact ⟨(E.symm ⟨x, hxt, hxs⟩).1, (E.symm ⟨x, hxt, hxs⟩).2⟩
  have he (p : P) : (p < v ∧ f p ≠ Sum.inr (fullCutCell t hne)) ↔
      (genusCollapseStage q left (f p) ∧ f p ≠ Sum.inr (fullCutCell t hne)) ∧ p < v := by
    constructor
    · rintro ⟨hpv, hps⟩
      refine ⟨⟨genusCollapseStage_boundary_mem q left (pair :: right) hsplit t htail
        (f p) ?_, hps⟩, hpv⟩
      rw [← hv]
      exact hf.strictMono hpv
    · tauto
  apply fillsDegreeIn_congr he
  apply fillsDegreeIn_of_subtype hnonempty
  exact fun c hc _ hcyc => hfill c hc hcyc
theorem genus_recorded_cut_pair_spec left right
    (σ : CutCell (cmpRel (GenusVertex q))) (t : QOld (cmpRel (GenusVertex q)))
    (hsplit : genusChainCollapse q = left ++ ((qCubeToCoordinate t.1, Sum.inr σ.1) :: right)) :
    t.1.spx = σ.1 ∧ t.1.sgn = 0 ∧ t.1.spx.card = 3 := by
  have hp : (qCubeToCoordinate t.1, Sum.inr σ.1) ∈ genusChainCollapse q := by simp_all
  have ht := (genus_oldCell_removed_iff_dimension_three q t).mp
    (List.mem_map.mpr ⟨(qCubeToCoordinate t.1, Sum.inr σ.1), hp, rfl⟩)
  have hc := genusCollapseStage_suffix_certificate q left ((qCubeToCoordinate t.1, Sum.inr σ.1) :: right) hsplit
  have hi : qCubeToCoordinate t.1 ∈ spineInc (ASC.orderComplex (GenusVertex q)) (Sum.inr σ.1) :=
    (Finset.mem_inter.mp (hc.2.1.symm ▸ Finset.mem_singleton_self _)).1
  have he : qCubeToCoordinate t.1 = posCube σ.1 := by simp [spineInc] at hi; split at hi <;> simp_all
  have hs : t.1.spx = σ.1 := by simpa using congrArg freeSet he
  refine ⟨hs, ?_, ht⟩
  funext v; have hh := qCubeToCoordinate_parity t.1 v; rw [he] at hh
  by_cases hv : v ∈ σ.1 <;> simp_all [posCube]

theorem genus_ordinary_lifted_link_fillings (hf : IsPosetCover f)
    left right
    s t
    (hs : s.1.spx.card = 2) (ht : t.1.spx.card = 3) (hordinary : t.1.sgn ≠ 0)
    (hsplit : genusChainCollapse q = left ++
      ((qCubeToCoordinate t.1, Sum.inl (qCubeToCoordinate s.1)) :: right))
    v (hv : f v = Sum.inl t) :
    FillsDegreeIn (fun p =>
      (genusCollapseStage q left (f p) ∧ f p ≠ Sum.inl s) ∧ p < v) 2 ∧
    FillsDegreeIn (fun p =>
      (genusCollapseStage q left (f p) ∧ f p ≠ Sum.inl s) ∧ p < v) 3 := by
  let pair : GenusCollapsePair q :=
    (qCubeToCoordinate t.1, Sum.inl (qCubeToCoordinate s.1))
  have htail : qCubeToCoordinate t.1 ∈ (pair :: right).map Prod.fst := by simp [pair]
  have hcert := genusCollapseStage_suffix_certificate q left (pair :: right) hsplit
  have hi : qCubeToCoordinate t.1 ∈ spineInc (ASC.orderComplex (GenusVertex q))
      (Sum.inl (qCubeToCoordinate s.1)) :=
    (Finset.mem_inter.mp (hcert.2.1.symm ▸ Finset.mem_singleton_self _)).1
  let e : {x : GenusTruncatedCell q // x < f v ∧ x ≠ Sum.inl s} ≃o OldPuncturedBoundary s t :=
    ⟨⟨fun x => ⟨x.1, hv ▸ x.2.1, x.2.2⟩, fun x => ⟨x.1, hv.symm ▸ x.2.1, x.2.2⟩, fun _ => rfl, fun _ => rfl⟩,
     by intros; rfl⟩
  have hcover := (hf.puncturedLower_isPosetCover v (Sum.inl s)).postcompose_orderIso e
  have hfill := ordinaryTruncatedBoundary_cover_fillings hordinary hi hcover
  have hne : ∃ p : P, p < v ∧ f p ≠ Sum.inl s := by
    obtain ⟨x, hxs, hxt⟩ := genus_top_boundary_nonempty q (Sum.inl s) hs t ht
    obtain ⟨p, _⟩ := hcover.surj ⟨x, hxt, hxs⟩; exact ⟨p.1, p.2⟩
  have he (p : P) : (p < v ∧ f p ≠ Sum.inl s) ↔ (genusCollapseStage q left (f p) ∧ f p ≠ Sum.inl s) ∧ p < v :=
    ⟨fun ⟨hpv, hps⟩ => ⟨⟨genusCollapseStage_boundary_mem q left (pair :: right) hsplit t htail (f p)
      (hv ▸ hf.strictMono hpv), hps⟩, hpv⟩, fun h => ⟨h.2, h.1.2⟩⟩
  exact ⟨fillsDegreeIn_congr he (fillsDegreeIn_of_subtype hne (nerve_oneCycle_filling_of_strict hfill.1)),
    fillsDegreeIn_congr he (fillsDegreeIn_of_subtype hne (nerve_twoCycle_filling_of_strict hfill.2))⟩

end

section
open Mirror Comb
variable (q : ℕ) [NeZero q]
def spineCutSingleton (x : GenusVertex q) : GenusSpineCell q :=
  genusSpineCutCell q (spx1 x) (by simp [spx1_val])

def spineCutPair {x y : GenusVertex q} (h : x ≤ y) : GenusSpineCell q :=
  genusSpineCutCell q (spx2 h) (by
    simpa [spx2_val] using Finset.card_insert_le x ({y} : Finset (GenusVertex q)))

theorem spineCutSingleton_le_pair_left {x y} (h : x ≤ y) :
    spineCutSingleton q x ≤ spineCutPair q h := spx1_le_spx2_left h

theorem spineCutSingleton_le_pair_right {x y} (h : x ≤ y) :
    spineCutSingleton q y ≤ spineCutPair q h := spx1_le_spx2_right h

/-- Cross the surviving cut edge, normalizing away any degenerate germs. -/
def spineEdgeHop {x y : GenusVertex q} (h : x ≤ y) :
    List ((genusSpineCx q).E × Bool) :=
  normalizeOrdPath [ordPos (spineCutSingleton_le_pair_left q h),
    ordNeg (spineCutSingleton_le_pair_right q h)]

theorem isPath_spineEdgeHop {x y} (h : x ≤ y) :
    IsPath (genusSpineCx q).src (genusSpineCx q).tgt (spineEdgeHop q h)
      (spineCutSingleton q x) (spineCutSingleton q y) := by
  apply normalizeOrdPath_isPath
  exact ⟨rfl, rfl, rfl⟩

/-- The actual spine crossing reads the same marked path in the older block model. -/
theorem spineEdgeHop_toOld_htpy {x y} (h : x ≤ y) :
    Htpy (orderCx (QOld (cmpRel (GenusVertex q)))) (posQCube (spx1 x)) (posQCube (spx1 y))
      (mapPath (genusSpineToOld q) (spineEdgeHop q h))
      (mapPath (surfCx (cmpRel (GenusVertex q))) (edgeHop h)) := by
  let p :=
    [ordPos (spineCutSingleton_le_pair_left q h), ordNeg (spineCutSingleton_le_pair_right q h)]
  have hp : IsPath (orderCx (GenusSpineCell q)).src (orderCx (GenusSpineCell q)).tgt p
      (spineCutSingleton q x) (spineCutSingleton q y) := ⟨rfl, rfl, rfl⟩
  let g := orderCxMap (genusSpineCellToOld q) (genusSpineCellToOld_monotone q)
  have hh := mapPath_htpy g (normalizeOrdPath_htpy hp)
  convert hh using 1 <;> simp [p, g, genusSpineToOld, spineEdgeHop, mapPath, Hom.comp,
    spineCutSingleton, spineCutPair, genusSpineCellToOld, genusSpineCutCell,
    truncatedCellRetraction, surfCx, edgeHop, hop, orderCxMap, spx1, spx2, Function.comp_def, ordPos, ordNeg]

/-- A polygon boundary edge, in the genuine simplicial spine. -/
def spineBdEdge (p : Fin (8 * q)) : List ((genusSpineCx q).E × Bool) :=
  spineEdgeHop q (cV_le_cE (gc q) p) ++
    revPath (spineEdgeHop q (cV1_le_cE (gc q) p))

theorem isPath_spineBdEdge p :
    IsPath (genusSpineCx q).src (genusSpineCx q).tgt (spineBdEdge q p)
      (spineCutSingleton q (cV (gc q) p)) (spineCutSingleton q (cV (gc q) (p + 1))) :=
  (isPath_spineEdgeHop q _).append (isPath_revPath (isPath_spineEdgeHop q _))

theorem marking_mapPath_rev {X Y : Complex2} (f : Hom X Y)
    (p : List (X.E × Bool)) : mapPath f (revPath p) = revPath (mapPath f p) := by simp [mapPath, revPath, revGerm]

theorem spineBdEdge_toOld_htpy (p : Fin (8 * q)) :
    Htpy (orderCx (QOld (cmpRel (GenusVertex q))))
      (posQCube (spx1 (cV (gc q) p))) (posQCube (spx1 (cV (gc q) (p + 1))))
      (mapPath (genusSpineToOld q) (spineBdEdge q p))
      (mapPath (surfCx (cmpRel (GenusVertex q))) (bdEdge (gc q) p)) := by
  have h1 := spineEdgeHop_toOld_htpy q (cV_le_cE (gc q) p)
  have h2 := spineEdgeHop_toOld_htpy q (cV1_le_cE (gc q) p)
  have hp1 := h1.symm.isPath (isPath_mapPath (surfCx _) (isPath_edgeHop (cV_le_cE (gc q) p)))
  have hp2 := h2.symm.isPath (isPath_mapPath (surfCx _) (isPath_edgeHop (cV1_le_cE (gc q) p)))
  have hh := Htpy.append_congr hp1 (isPath_revPath hp2) h1 (htpy_revPath hp2 h2)
  grind [spineBdEdge, bdEdge, mapPath_append, revPath_edgeHop, marking_mapPath_rev]

def spineSidePath (m : ℕ) : List ((genusSpineCx q).E × Bool) :=
  spineBdEdge q (cyc (8 * q) m) ++ spineBdEdge q (cyc (8 * q) (m + 1))

theorem spineSidePath_toOld_htpy m :
    Htpy (orderCx (QOld (cmpRel (GenusVertex q))))
      (posQCube (spx1 (cV (gc q) (cyc (8 * q) m))))
      (posQCube (spx1 (cV (gc q) (cyc (8 * q) (m + 1 + 1)))))
      (mapPath (genusSpineToOld q) (spineSidePath q m))
      (mapPath (surfCx (cmpRel (GenusVertex q))) (gPath q m)) := by
  have h1 := spineBdEdge_toOld_htpy q (cyc (8 * q) m)
  have h2 := spineBdEdge_toOld_htpy q (cyc (8 * q) (m + 1))
  rw [← cyc_succ] at h1 h2
  have hp1 := h1.symm.isPath (by
    have hp := isPath_mapPath (surfCx _) (isPath_bdEdge (gc q) (cyc (8 * q) m))
    rw [← cyc_succ] at hp
    exact hp)
  have hp2 := h2.symm.isPath (by
    have hp := isPath_mapPath (surfCx _) (isPath_bdEdge (gc q) (cyc (8 * q) (m + 1)))
    rw [← cyc_succ] at hp
    exact hp)
  simpa [spineSidePath, gPath, pPath, mapPath_append] using
    Htpy.append_congr hp1 hp2 h1 h2

def spineBase : (genusSpineCx q).V :=
  spineCutSingleton q (cV (gc q) (cyc (8 * q) 0))

theorem isPath_spineSidePath {m} (hm : m % 2 = 0) :
    IsPath (genusSpineCx q).src (genusSpineCx q).tgt (spineSidePath q m)
      (spineBase q) (spineBase q) := by
  have h1 := isPath_spineBdEdge q (cyc (8 * q) m)
  rw [← cyc_succ] at h1
  have h2 := isPath_spineBdEdge q (cyc (8 * q) (m + 1))
  rw [← cyc_succ] at h2
  have h3 := h1.append h2
  rw [cV_even q hm, cV_even q (k := m + 1 + 1) (by omega)] at h3
  exact h3

/-- The canonical `2q` marked loops, constructed on surviving cells. -/
def spineMarkedLoop (x : Fin q × Bool) : Loop (genusSpineCx q) (spineBase q) :=
  ⟨spineSidePath q (8 * x.1.val + if x.2 then 2 else 0),
    isPath_spineSidePath q (by cases x.2 <;> dsimp <;> omega)⟩

theorem spineMarkedLoop_toOld_htpy x :
    Htpy (orderCx (QOld (cmpRel (GenusVertex q)))) (posQCube (gBase q)) (posQCube (gBase q))
      (mapPath (genusSpineToOld q) (spineMarkedLoop q x).1)
      (mapPath (surfCx (cmpRel (GenusVertex q))) (gSig q (x.1.val, x.2))) := by
  let m := 8 * x.1.val + if x.2 then 2 else 0
  have hm : m % 2 = 0 := gIdx_even (x.1.val, x.2)
  have hh := spineSidePath_toOld_htpy q m
  grind [cV_even, spineMarkedLoop, gSig, Nat.mod_eq_of_lt, gBase]

/-- The actual spine marking maps to precisely the previously verified block marking. -/
theorem spineMarkedLoop_toOld_class x :
    pi1Map (genusSpineToOld q) (spineBase q) (Pi1.mk (spineMarkedLoop q x)) =
      Pi1.mk ⟨mapPath (surfCx (cmpRel (GenusVertex q))) (gSig q (x.1.val, x.2)),
        isPath_mapPath (surfCx _) (isPath_gSig q (x.1.val, x.2))⟩ :=
  Quotient.sound (spineMarkedLoop_toOld_htpy q x)
end

section
open Comb
variable (q : ℕ) [NeZero q]
def markedSpineCx : Complex2 := component (genusSpineCx q) (spineBase q)

def markedSpineBase : (markedSpineCx q).V :=
  ⟨spineBase q, reach_self _ _⟩


instance : Finite (markedSpineCx q).E := by
  unfold markedSpineCx
  infer_instance

instance : Finite (markedSpineCx q).F := by
  unfold markedSpineCx
  infer_instance


def markedSpineLoop (x : Fin q × Bool) :
    Loop (markedSpineCx q) (markedSpineBase q) :=
  ⟨liftGerms (genusSpineCx q) (spineBase q) (spineMarkedLoop q x).1,
    isPath_liftGerms (reach_self _ _) (reach_self _ _) (spineMarkedLoop q x).2⟩

theorem markedSpineLoop_inclusion x :
    mapPath (componentIncl (genusSpineCx q) (spineBase q)) (markedSpineLoop q x).1 =
      (spineMarkedLoop q x).1 :=
  map_cForget_liftGerms
    (reach_of_mem_path (spineMarkedLoop q x).2 (reach_self _ _))

theorem markedSpineLoop_inclusion_class x :
    pi1Map (componentIncl (genusSpineCx q) (spineBase q)) (markedSpineBase q)
      (Pi1.mk (markedSpineLoop q x)) = Pi1.mk (spineMarkedLoop q x) := by
  apply congrArg Pi1.mk
  apply Subtype.ext
  exact markedSpineLoop_inclusion q x

theorem markedSpine_exists_tree :
    ∃ T : SpanningTree (markedSpineCx q), T.root = markedSpineBase q :=
  SpanningTree.exists_of_isConnected ((component_isConnected (spineBase q))) (markedSpineBase q)

/-- Passing to the actual component loses no based homotopies. -/
theorem markedSpine_inclusion_pi1_injective :
    Function.Injective
      (pi1Map (componentIncl (genusSpineCx q) (spineBase q)) (markedSpineBase q)) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨p⟩ hp
  have h : Htpy (genusSpineCx q) (spineBase q) (spineBase q)
      (mapPath (componentIncl (genusSpineCx q) (spineBase q)) p.1) [] :=
    Quotient.exact hp
  have hl := htpy_liftGerms (reach_self (genusSpineCx q) (spineBase q))
    (reach_self (genusSpineCx q) (spineBase q)) h
  rw [mapPath_componentIncl, liftGerms_map_cForget] at hl
  exact Quotient.sound hl

theorem markedSpine_inclusion_pi1_surjective :
    Function.Surjective
      (pi1Map (componentIncl (genusSpineCx q) (spineBase q)) (markedSpineBase q)) := by
  rintro ⟨p⟩
  let lp : Loop (markedSpineCx q) (markedSpineBase q) :=
    ⟨liftGerms (genusSpineCx q) (spineBase q) p.1,
      isPath_liftGerms (reach_self _ _) (reach_self _ _) p.2⟩
  refine ⟨Pi1.mk lp, ?_⟩
  apply congrArg Pi1.mk
  apply Subtype.ext
  exact map_cForget_liftGerms (reach_of_mem_path p.2 (reach_self _ _))

/-- The marked component has precisely the fundamental group of the full spine at its base. -/
def markedSpinePi1Equiv :
    Pi1 (markedSpineCx q) (markedSpineBase q) ≃* Pi1 (genusSpineCx q) (spineBase q) :=
  MulEquiv.ofBijective
    (pi1Map (componentIncl (genusSpineCx q) (spineBase q)) (markedSpineBase q))
    ⟨markedSpine_inclusion_pi1_injective q, markedSpine_inclusion_pi1_surjective q⟩
end

section
open Mirror Comb
variable (q : ℕ) [NeZero q]
def spineSignVertex (ξ : GenusVertex q → ZMod 2) (hξ : ξ ≠ 0) : GenusSpineCell q :=
  ⟨Sum.inl (vtxCube ξ hξ), genusSpineCellSet_of_dimension_lt_two q _ (by
    simp [truncatedCellDimension, vtxCube])⟩

def spineSignEdge (v : GenusVertex q) (ξ : GenusVertex q → ZMod 2) : GenusSpineCell q :=
  ⟨Sum.inl (oneCube v ξ), genusSpineCellSet_of_dimension_lt_two q _ (by
    simp [truncatedCellDimension, oneCube])⟩

theorem spineReach_refl a :
    Reach (orderCx (GenusSpineCell q)) a a := reach_self _ _

theorem spineReach_trans {a b c}
    (h : Reach (orderCx (GenusSpineCell q)) a b)
    (h' : Reach (orderCx (GenusSpineCell q)) b c) :
    Reach (orderCx (GenusSpineCell q)) a c := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨r, hr⟩ := h'
  exact ⟨p ++ r, hp.append hr⟩

theorem spineReach_le {a b : GenusSpineCell q} (h : a ≤ b) :
    Reach (orderCx (GenusSpineCell q)) a b := ⟨[ordPos h], isPath_ordPos h⟩

theorem spineReach_ge {a b : GenusSpineCell q} (h : b ≤ a) :
    Reach (orderCx (GenusSpineCell q)) a b := ⟨[ordNeg h], isPath_ordNeg h⟩

theorem spineSignVertex_flip (ξ : GenusVertex q → ZMod 2) (hξ : ξ ≠ 0)
    v b h' :
    Reach (orderCx (GenusSpineCell q)) (spineSignVertex q ξ hξ)
      (spineSignVertex q (Function.update ξ v b) h') :=
  spineReach_trans q
    (spineReach_le q (b := spineSignEdge q v ξ) (vtxCube_le_oneCube hξ v))
    (spineReach_ge q (vtxCube_update_le_oneCube (ξ := ξ) v b h'))

/-- Sign changes stay inside the actual surviving one-skeleton. -/
theorem spineSignVertex_to_unit v₀ :
    ∀ (n : ℕ) (ξ : GenusVertex q → ZMod 2) (hξ : ξ ≠ 0),
      ξ v₀ = 1 → (sgnSupport ξ).card = n →
      Reach (orderCx (GenusSpineCell q)) (spineSignVertex q ξ hξ)
        (spineSignVertex q (unitSgn v₀) (unitSgn_ne_zero v₀)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ξ hξ hv₀ hcard
    by_cases hsupp : ∀ w, ξ w ≠ 0 → w = v₀
    · have hxi : ξ = unitSgn v₀ := by
        funext w
        by_cases hw : w = v₀
        · simp_all [unitSgn]
        · have hz : ξ w = 0 := by
            by_contra hne
            exact hw (hsupp w hne)
          simp [unitSgn, hw, hz]
      subst ξ
      exact spineReach_refl q _
    · push_neg at hsupp
      obtain ⟨w, hw, hwv⟩ := hsupp
      let ξ' := Function.update ξ w 0
      have hξ'v₀ : ξ' v₀ = 1 := by grind
      have hξ'ne : ξ' ≠ 0 := by aesop
      have hsub : sgnSupport ξ' ⊂ sgnSupport ξ := by
        constructor
        · intro x hx
          rw [mem_sgnSupport] at hx ⊢
          by_cases hxw : x = w
          · simp_all
          · grind
        · intro hle
          have hh := hle (mem_sgnSupport.2 hw)
          rw [mem_sgnSupport] at hh
          simp [ξ'] at hh
      have hlt : (sgnSupport ξ').card < n := by
        rw [← hcard]
        exact Finset.card_lt_card hsub
      exact spineReach_trans q (spineSignVertex_flip q ξ hξ w 0 hξ'ne)
        (ih _ hlt ξ' hξ'ne hξ'v₀ rfl)

theorem spineSignVertex_connected v₀
    (ξ : GenusVertex q → ZMod 2) (hξ : ξ ≠ 0) :
    Reach (orderCx (GenusSpineCell q)) (spineSignVertex q ξ hξ)
      (spineSignVertex q (unitSgn v₀) (unitSgn_ne_zero v₀)) := by
  let ξ' := Function.update ξ v₀ 1
  have hv₀ : ξ' v₀ = 1 := by simp [ξ']
  have hξ' : ξ' ≠ 0 := by
    intro h
    simpa [hv₀] using congrFun h v₀
  exact spineReach_trans q (spineSignVertex_flip q ξ hξ v₀ 1 hξ')
    (spineSignVertex_to_unit q v₀ _ ξ' hξ' hv₀ rfl)

/-- Every surviving cell reaches a retained sign vertex by genuine comparabilities. -/
theorem spineCell_to_signVertex c :
    ∃ (ξ : GenusVertex q → ZMod 2) (hξ : ξ ≠ 0),
      Reach (orderCx (GenusSpineCell q)) c (spineSignVertex q ξ hξ) := by
  obtain ⟨c, hc⟩ := c
  cases c with
  | inl c =>
      by_cases hs : c.1.spx = ∅
      · have hne := fun h => c.2 ⟨hs, h⟩
        refine ⟨c.1.sgn, hne, ?_⟩
        have he : c = vtxCube c.1.sgn hne := by
          apply Subtype.ext
          exact QCube.ext' hs (fun _ _ => rfl)
        have hv : (⟨Sum.inl c, hc⟩ : GenusSpineCell q) = spineSignVertex q c.1.sgn hne :=
          Subtype.ext (congrArg Sum.inl he)
        rw [hv]
        exact spineReach_refl q _
      · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hs
        have hne : Function.update c.1.sgn v 1 ≠ 0 := by
          intro h
          simpa using congrFun h v
        refine ⟨Function.update c.1.sgn v 1, hne, spineReach_ge q ?_⟩
        refine ⟨Finset.empty_subset _, fun w hw => ?_⟩
        have hwv : w ≠ v := fun h => hw (h ▸ hv)
        simp [vtxCube, hwv]
  | inr σ =>
      obtain ⟨v, hv⟩ := σ.2.1
      let s := spineCutSingleton q v
      let e := spineSignEdge q v 0
      have hsc : s ≤ (⟨Sum.inr σ, hc⟩ : GenusSpineCell q) := by
        change ({v} : Finset (GenusVertex q)) ⊆ σ.1
        exact Finset.singleton_subset_iff.mpr hv
      have hse : s ≤ e := by
        change ({v} : Finset (GenusVertex q)) ⊆ {v} ∧
          Function.update (0 : GenusVertex q → ZMod 2) v 0 = 0
        exact ⟨Finset.Subset.refl _, by funext w; simp⟩
      have hve : spineSignVertex q (unitSgn v) (unitSgn_ne_zero v) ≤ e := by
        refine ⟨Finset.empty_subset _, fun w hw => ?_⟩
        have hwv : w ≠ v := fun h => hw (by rw [h]; exact Finset.mem_singleton_self v)
        simp [vtxCube, oneCube, unitSgn, hwv]
      exact ⟨unitSgn v, unitSgn_ne_zero v,
        spineReach_trans q (spineReach_ge q hsc)
          (spineReach_trans q (spineReach_le q hse) (spineReach_ge q hve))⟩

theorem genusSpine_orderCx_isConnected : IsConnected (orderCx (GenusSpineCell q)) := by
  let v₀ := cV (gc q) (cyc (8 * q) 0)
  have hbase (c : GenusSpineCell q) : Reach (orderCx (GenusSpineCell q)) c
      (spineSignVertex q (unitSgn v₀) (unitSgn_ne_zero v₀)) := by
    obtain ⟨ξ, hξ, hc⟩ := spineCell_to_signVertex q c
    exact spineReach_trans q hc (spineSignVertex_connected q v₀ ξ hξ)
  intro a b
  obtain ⟨p, hp⟩ := hbase a
  obtain ⟨r, hr⟩ := hbase b
  exact ⟨p ++ revPath r, hp.append (isPath_revPath hr)⟩


theorem markedSpine_component_onF_surjective :
    Function.Surjective (componentIncl (genusSpineCx q) (spineBase q)).onF := by
  intro t
  exact ⟨⟨t, (strictOrderCx_isConnected (genusSpine_orderCx_isConnected q)) (spineBase q) ((genusSpineCx q).base t)⟩, rfl⟩
end

section
open Mirror Comb
variable (q : ℕ) [NeZero q]
def genusSpineToTruncated :
    Hom (genusSpineCx q) (orderCx (GenusTruncatedCell q)) :=
  Hom.comp (orderCxMap (fun c => c.val) monotone_subtypeVal)
    (strictOrderIncl (GenusSpineCell q))

theorem genusSpineToOld_factor :
    genusSpineToOld q = Hom.comp truncatedRetractionHom (genusSpineToTruncated q) := rfl

theorem genusSpine_pi1_factor z :
    pi1Map (genusSpineToOld q) (spineBase q) z =
      pi1Map truncatedRetractionHom ((genusSpineToTruncated q).onV (spineBase q))
        (pi1Map (genusSpineToTruncated q) (spineBase q) z) := by
  rcases z with ⟨p⟩
  apply congrArg Pi1.mk
  apply Subtype.ext
  simp [genusSpineToOld_factor, mapPath, Hom.comp, List.map_map, Function.comp_def]

/-- The remaining injectivity obligation is precisely the inclusion of the surviving spine
into the truncated complex, since truncation itself has already been proved harmless. -/
theorem genusSpine_pi1_injective_iff :
    Function.Injective (pi1Map (genusSpineToOld q) (spineBase q)) ↔
      Function.Injective (pi1Map (genusSpineToTruncated q) (spineBase q)) := by
  constructor
  · intro h x y hxy
    apply h
    rw [genusSpine_pi1_factor, genusSpine_pi1_factor, hxy]
  · intro h x y hxy
    apply h
    apply truncatedRetraction_pi1_injective_at
      ((genusSpineToTruncated q).onV (spineBase q))
    convert hxy using 1 <;> simp [← genusSpine_pi1_factor]
theorem exists_oldCell_of_coordinate c
    (hc : freeSet c ∈ (ASC.orderComplex (GenusVertex q)).faces)
    (hne : (freeSet c).Nonempty) :
    ∃ d : QOld (cmpRel (GenusVertex q)), qCubeToCoordinate d.1 = c := by
  have hs : IsSimplex (cmpRel (GenusVertex q)) (freeSet c) := by
    apply isSimplex_cmpRel_iff.mpr
    intro a ha b hb
    by_cases hab : a = b
    · tauto
    · exact hc ha hb hab
  let d := coordinateToQCube ⟨c, hs⟩
  have hd : qCubeToCoordinate d = c := coordinateToQCube_toCoordinate _
  have hold : ¬ (d.spx = ∅ ∧ d.sgn = 0) := by
    rintro ⟨he, _⟩
    exact Finset.nonempty_iff_ne_empty.mp hne he
  exact ⟨⟨d, hold⟩, hd⟩

/-- Every coordinate pair in the certificate decodes to a genuine top and facet. -/
theorem genus_pair_cells p
    (hp : p ∈ genusChainCollapse q) :
    ∃ (t : QOld (cmpRel (GenusVertex q))) (f : GenusTruncatedCell q),
      qCubeToCoordinate t.1 = p.1 ∧ truncatedFaceIndex f = p.2 := by
  have hc := genusChainCollapse_isPairCollapse q
  have ht := mem_topCubes.mp (hc.top_mem hp)
  obtain ⟨t, htc⟩ := exists_oldCell_of_coordinate q p.1 ht.1
    (Finset.card_pos.mp (by have hh := ht.2; omega))
  have hi := hc.pair_inc hp
  cases hf : p.2 with
  | inl g =>
    rw [hf] at hi
    simp [spineInc] at hi
    split at hi
    next hg =>
      obtain ⟨j, _, hjL, _⟩ := mem_cofaces.mp hi
      have hgL : freeSet g ∈ (ASC.orderComplex (GenusVertex q)).faces := by
        intro a ha b hb hab
        exact hjL (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hab
      obtain ⟨f, hfc⟩ := exists_oldCell_of_coordinate q g hgL
        (Finset.card_pos.mp (by omega))
      exact ⟨t, Sum.inl f, htc, by simp [truncatedFaceIndex, hfc]⟩
    next => simp at hi
  | inr σ =>
    rw [hf] at hi
    simp [spineInc] at hi
    split at hi
    next hσ =>
      have hs : IsSimplex (cmpRel (GenusVertex q)) σ := by
        apply isSimplex_cmpRel_iff.mpr
        intro a ha b hb
        by_cases hab : a = b
        · tauto
        · exact hσ.1 ha hb hab
      let f : CutCell (cmpRel (GenusVertex q)) :=
        ⟨σ, Finset.card_pos.mp (by have hh := hσ.2; omega), hs⟩
      exact ⟨t, Sum.inr f, htc, rfl⟩
    next => simp at hi

/-- Each pair in the chosen coordinate list reflects null homotopies at its stage. -/
theorem genus_pair_stage_injIn left right
    p
    (hsplit : genusChainCollapse q = left ++ p :: right) :
    InjIn (genusCollapseStage q left) (genusCollapseStage q (left ++ [p])) := by
  have hp : p ∈ genusChainCollapse q := by simp_all
  obtain ⟨t, f, ht, hf⟩ := genus_pair_cells q p hp
  have he : p = (qCubeToCoordinate t.1, truncatedFaceIndex f) :=
    Prod.ext ht.symm hf.symm
  rw [he] at hsplit ⊢
  cases f with
  | inl f => exact genus_old_pair_stage_injIn q left right f t hsplit
  | inr σ => exact genus_recorded_cut_pair_stage_injIn q left right σ t hsplit

theorem genusCollapseStage_append_subset left right
    c (hc : genusCollapseStage q (left ++ right) c) :
    genusCollapseStage q left c := by
  constructor
  · intro hm
    exact hc.1 (by simpa using Or.inl hm)
  · cases c with
    | inl d =>
      intro hm
      exact hc.2 (by simpa using Or.inl hm)
    | inr σ => trivial

/-- Null homotopy reflection through the entire genuine geometric collapse. -/
theorem genus_collapse_suffix_injIn right left
    (hsplit : genusChainCollapse q = left ++ right) :
    InjIn (genusCollapseStage q left) (genusCollapseStage q (left ++ right)) := by
  induction right generalizing left with
  | nil => simp [injIn_self]
  | cons p right ih =>
    have hfirst := genus_pair_stage_injIn q left right p hsplit
    have htail := ih (left ++ [p]) (by simpa [List.append_assoc,
      List.singleton_append] using hsplit)
    have hcombined := injIn_trans
      (genusCollapseStage_append_subset q (left ++ [p]) right) hfirst htail
    simpa using hcombined

/-- The actual surviving spine reflects all based null homotopies of the truncated block. -/
theorem genusSpine_injIn :
    InjIn (fun _ => True)
      (fun c => c ∈ genusSpineCellSet q) := by
  have h := genus_collapse_suffix_injIn q (genusChainCollapse q) [] (by simp)
  intro v l hv hp hl hh
  have hnull := h v l
    (by simpa [List.nil_append, genusCollapseStage_final_iff] using hv) hp
    (pathIn_mono (fun c hc => (genusCollapseStage_final_iff q c).mpr hc) hl)
    (hh.mono (fun c _ => genusCollapseStage_nil q c))
  simp [hnull.mono, genusCollapseStage_final_iff]

theorem genusSpineToTruncated_pi1_injective :
    Function.Injective (pi1Map (genusSpineToTruncated q) (spineBase q)) := by
  have hincl : Function.Injective
      (pi1Map (orderCxMap (fun c => c.1) monotone_subtypeVal)
        (spineBase q)) :=
    pi1Map_injective_of_injIn (genusSpine_injIn q) monotone_subtypeVal
      (fun c => c.2) monotone_id (fun _ => rfl) (spineBase q)
  have hfactor (z : Pi1 (genusSpineCx q) (spineBase q)) :
      pi1Map (genusSpineToTruncated q) (spineBase q) z =
        pi1Map (orderCxMap (fun c => c.1) monotone_subtypeVal)
          (spineBase q) (strictOrderPi1Equiv (P := GenusSpineCell q) (spineBase q) z) := by
    induction z using Quotient.inductionOn with
    | h p =>
      apply congrArg Pi1.mk
      apply Subtype.ext
      simp [genusSpineToTruncated, mapPath, Hom.comp, List.map_map, Function.comp_def]
  intro z w he
  apply (strictOrderPi1Equiv (P := GenusSpineCell q) (spineBase q)).injective
  apply hincl
  rwa [← hfactor z, ← hfactor w]

theorem genusSpineToOld_pi1_injective :
    Function.Injective (pi1Map (genusSpineToOld q) (spineBase q)) :=
  (genusSpine_pi1_injective_iff q).mpr (genusSpineToTruncated_pi1_injective q)

end

section
open Mirror Comb Nerve
variable (q : ℕ) [NeZero q]
  {P : Type} [PartialOrder P] {f : P → GenusTruncatedCell q}
theorem genusSpine_cover_homology (hf : IsPosetCover f) :
    GeneratesDegreeIn (fun _ => True) (fun p => f p ∈ genusSpineCellSet q) 3 ∧
    ReflectsBoundsIn (fun _ => True) (fun p => f p ∈ genusSpineCellSet q) 3 := by
  have hstep : ∀ right left, genusChainCollapse q = left ++ right →
      GeneratesDegreeIn (fun p => genusCollapseStage q left (f p))
        (fun p => genusCollapseStage q (left ++ right) (f p)) 3 ∧
      ReflectsBoundsIn (fun p => genusCollapseStage q left (f p))
        (fun p => genusCollapseStage q (left ++ right) (f p)) 3 := by
    intro right
    induction right with
    | nil =>
      intro left _; simp [List.append_nil]
      exact ⟨fun z hz _ hcyc => ⟨z, hz, 0, AddSubgroup.zero_mem _, hcyc, by simp⟩, fun _ _ _ h => h⟩
    | cons pair right ih =>
      intro left hsplit
      have hfirst : GeneratesDegreeIn (fun p => genusCollapseStage q left (f p))
          (fun p => genusCollapseStage q (left ++ [pair]) (f p)) 3 ∧
        ReflectsBoundsIn (fun p => genusCollapseStage q left (f p))
          (fun p => genusCollapseStage q (left ++ [pair]) (f p)) 3 := by
        have hp : pair ∈ genusChainCollapse q := by simp_all
        obtain ⟨t, s, ht, hs⟩ := genus_pair_cells q pair hp
        have he : pair = (qCubeToCoordinate t.1, truncatedFaceIndex s) := Prod.ext ht.symm hs.symm
        rw [he] at hsplit ⊢
        have go (s : GenusTruncatedCell q) (ht' : t.1.spx.card = 3) (hneq : Sum.inl t ≠ s)
            (hsp : genusChainCollapse q = left ++ ((qCubeToCoordinate t.1, truncatedFaceIndex s) :: right))
            (hstep : ∀ x, genusCollapseStage q (left ++ [(qCubeToCoordinate t.1, truncatedFaceIndex s)]) x ↔
              (genusCollapseStage q left x ∧ x ≠ s) ∧ x ≠ Sum.inl t)
            (hlinks : ∀ v, f v = Sum.inl t →
              FillsDegreeIn (fun p => (genusCollapseStage q left (f p) ∧ f p ≠ s) ∧ p < v) 2 ∧
              FillsDegreeIn (fun p => (genusCollapseStage q left (f p) ∧ f p ≠ s) ∧ p < v) 3) :
            GeneratesDegreeIn (fun p => genusCollapseStage q left (f p))
              (fun p => genusCollapseStage q (left ++ [(qCubeToCoordinate t.1, truncatedFaceIndex s)]) (f p)) 3 ∧
            ReflectsBoundsIn (fun p => genusCollapseStage q left (f p))
              (fun p => genusCollapseStage q (left ++ [(qCubeToCoordinate t.1, truncatedFaceIndex s)]) (f p)) 3 := by
          let pr : GenusCollapsePair q := (qCubeToCoordinate t.1, truncatedFaceIndex s)
          have hcert := genusCollapseStage_suffix_certificate q left (pr :: right) hsp
          have htC : genusCollapseStage q left (Sum.inl t) :=
            ⟨genus_later_top_boundary_avoids_prefix_faces q left (pr :: right) hsp
              (Sum.inl t) t (by simp [pr]) (le_refl _), ((Collapse.mem_remainingTops _ _ _).mp hcert.1).2⟩
          let C := fun p => genusCollapseStage q left (f p) ∧ f p ≠ s
          have htop := maximalFamily_homology (C := C) (T := fun p => f p = Sum.inl t)
            (fun p hp => ⟨hp ▸ htC, hp ▸ hneq⟩)
            (fun p hp x _ hpx => (hf.up_inj (le_refl p) hpx (hp.trans
              (genus_top_cell_maximal q t ht' (f x) (hp ▸ hf.mono hpx)).symm)).symm)
            (fun v hv => (hlinks v hv).1) (fun v hv => (hlinks v hv).2)
          have hface := genus_recorded_free_face_cover_homology q hf left right s t hsp
          rw [show (fun p => genusCollapseStage q (left ++ [pr]) (f p)) = (fun p => C p ∧ ¬ f p = Sum.inl t) from
            funext fun p => propext (hstep (f p))]
          exact ⟨generatesDegreeIn_trans (fun _ h => h.1) (generatesDegreeIn_of_acyclicRelIn hface.1) htop.1,
            reflectsBoundsIn_trans (fun _ h => h.1) (hface.2 3) htop.2⟩
        cases s with
        | inl s =>
            have hs : s.1.spx.card = 2 := genus_removedFace_dimension q (Sum.inl s) (List.mem_map.mpr ⟨_, he ▸ hp, rfl⟩)
            have ht' : t.1.spx.card = 3 := (genus_oldCell_removed_iff_dimension_three q t).mp (List.mem_map.mpr ⟨_, he ▸ hp, rfl⟩)
            have hord : t.1.sgn ≠ 0 := fun h0 => genusChainCollapse_old_face_nonpositive q _ _ (he ▸ hp)
              (by simpa using qCubeToCoordinate_sgn_zero t.1 h0)
            exact go (Sum.inl s) ht' (by intro h; cases h; omega) hsplit
              (genusCollapseStage_ordinary_step_iff q left s t)
              (genus_ordinary_lifted_link_fillings q hf left right s t hs ht' hord hsplit)
        | inr σ =>
            obtain ⟨hs', hpos, ht'⟩ := genus_recorded_cut_pair_spec q left right σ t hsplit
            have hne := hs'.symm ▸ σ.2.1
            have hsp' : genusChainCollapse q = left ++ ((qCubeToCoordinate t.1, truncatedFaceIndex (Sum.inr (fullCutCell t hne))) :: right) := by
              simpa [truncatedFaceIndex, fullCutCell, hs'] using hsplit
            simpa [truncatedFaceIndex, fullCutCell, hs'] using go (Sum.inr (fullCutCell t hne)) ht'
              (by simp) hsp' (genusCollapseStage_cut_step_iff q left t hne)
              (fun v hv => ⟨genus_cut_lifted_link_fillings q hf left right t hne ht' hpos hsp' v hv 2,
                genus_cut_lifted_link_fillings q hf left right t hne ht' hpos hsp' v hv 3⟩)
      have htail := ih (left ++ [pair]) (by simpa [List.append_assoc, List.singleton_append] using hsplit)
      simpa using And.intro
        (generatesDegreeIn_trans (fun p hp => genusCollapseStage_append_subset q left [pair] (f p) hp) hfirst.1 htail.1)
        (reflectsBoundsIn_trans (fun p hp => genusCollapseStage_append_subset q (left ++ [pair]) right (f p) hp) hfirst.2 htail.2)
  have h := hstep (genusChainCollapse q) [] (by simp)
  have hstart : (fun p => genusCollapseStage q [] (f p)) = (fun _ => True) := by simp [genusCollapseStage_nil]
  simp_all [List.nil_append, genusCollapseStage_final_iff]
end

section
open Mirror Comb
variable (q : ℕ) [NeZero q]

def genusSpineToOldPi1Equiv :
    Pi1 (genusSpineCx q) (spineBase q) ≃*
      Pi1 (orderCx (QOld (cmpRel (GenusVertex q)))) ((genusSpineToOld q).onV (spineBase q)) :=
  MulEquiv.ofBijective (pi1Map (genusSpineToOld q) (spineBase q)) ⟨genusSpineToOld_pi1_injective q, by
    intro z
    obtain ⟨v, hv⟩ := truncatedRetraction_pi1_surjective_at ((genusSpineToTruncated q).onV (spineBase q)) z
    suffices Function.Surjective (pi1Map (genusSpineToTruncated q) (spineBase q)) by
      obtain ⟨w, hw⟩ := this v; exact ⟨w, by rw [genusSpine_pi1_factor, hw]; exact hv⟩
    rintro ⟨p⟩
    have hsuf : ∀ right left, genusChainCollapse q = left ++ right →
        ∀ a loop, genusCollapseStage q (left ++ right) a →
          IsPath (orderCx (GenusTruncatedCell q)).src (orderCx (GenusTruncatedCell q)).tgt loop a a →
          PathIn (genusCollapseStage q left) loop →
          ∃ l, IsPath (orderCx (GenusTruncatedCell q)).src (orderCx (GenusTruncatedCell q)).tgt l a a ∧
            PathIn (genusCollapseStage q (left ++ right)) l ∧ Htpy (orderCx (GenusTruncatedCell q)) a a loop l := by
      intro right
      induction right with
      | nil => intro left _ a loop _ hpath hC; grind [Htpy.refl]
      | cons pr right ih =>
        intro left hsplit a loop ha hpath hC
        have haTail : genusCollapseStage q ((left ++ [pr]) ++ right) a := by simp_all
        have haFirst := genusCollapseStage_append_subset q (left ++ [pr]) right a haTail
        have hstep1 : ∃ l, IsPath (orderCx (GenusTruncatedCell q)).src (orderCx (GenusTruncatedCell q)).tgt l a a ∧
            PathIn (genusCollapseStage q (left ++ [pr])) l ∧ Htpy (orderCx (GenusTruncatedCell q)) a a loop l := by
          have hp : pr ∈ genusChainCollapse q := by simp_all
          obtain ⟨t, f, ht, hf⟩ := genus_pair_cells q pr hp
          have he : pr = (qCubeToCoordinate t.1, truncatedFaceIndex f) := Prod.ext ht.symm hf.symm
          rw [he] at hsplit haFirst ⊢
          have go (s : GenusTruncatedCell q) (hsd : truncatedCellDimension s = 2) (htd : t.1.spx.card = 3)
              (hsp : genusChainCollapse q = left ++ ((qCubeToCoordinate t.1, truncatedFaceIndex s) :: right))
              (has : genusCollapseStage q (left ++ [(qCubeToCoordinate t.1, truncatedFaceIndex s)]) a)
              (hstep : ∀ x, genusCollapseStage q (left ++ [(qCubeToCoordinate t.1, truncatedFaceIndex s)]) x ↔
                (genusCollapseStage q left x ∧ x ≠ s) ∧ x ≠ Sum.inl t)
              (hcon : ConnectedIn fun x => x ≠ s ∧ x < Sum.inl t) :
              ∃ l, IsPath (orderCx (GenusTruncatedCell q)).src (orderCx (GenusTruncatedCell q)).tgt l a a ∧
                PathIn (genusCollapseStage q (left ++ [(qCubeToCoordinate t.1, truncatedFaceIndex s)])) l ∧
                Htpy (orderCx (GenusTruncatedCell q)) a a loop l := by
            let pr' : GenusCollapsePair q := (qCubeToCoordinate t.1, truncatedFaceIndex s)
            have hc := genusCollapseStage_suffix_certificate q left (pr' :: right) hsp
            have htC : genusCollapseStage q left (Sum.inl t) :=
              ⟨genus_later_top_boundary_avoids_prefix_faces q left (pr' :: right) hsp (Sum.inl t) t (by simp [pr']) (le_refl _),
                ((Collapse.mem_remainingTops _ _ _).mp hc.1).2⟩
            have ha' := (hstep a).mp has
            have hinc : qCubeToCoordinate t.1 ∈ spineInc (ASC.orderComplex (GenusVertex q)) (truncatedFaceIndex s) :=
              (Finset.mem_inter.mp (hc.2.1.symm ▸ Finset.mem_singleton_self _)).1
            have hne : (Sum.inl t : GenusTruncatedCell q) ≠ s := fun h => by
              have hh := congrArg truncatedCellDimension h; change t.1.spx.card = truncatedCellDimension s at hh; omega
            obtain ⟨l, hl, hlf, hhl⟩ := loop_representative_delete_free_face htC (truncatedCell_le_of_inc s t hinc) hne (by
              intro x hx hsx hxs
              have hdim : truncatedCellDimension x = 3 := by
                have := truncatedCellDimension_strictMono (lt_of_le_of_ne hsx hxs.symm)
                have := genusTruncatedCell_dimension_le_three q x; omega
              cases x with
              | inr σ => have := genus_cutCell_dimension_le_two q σ; omega
              | inl d =>
                have hi := truncatedCell_inc_of_le s d hsx hsd hdim (show d.1.spx ∈ (ASC.orderComplex (GenusVertex q)).faces from fun a ha b hb _ => (isSimplex_cmpRel_iff.mp d.1.isSimplex) a ha b hb)
                have hm := Finset.mem_inter.mpr ⟨hi, genusCollapseStage_active_top q left d hx hdim⟩
                rw [hc.2.1] at hm
                exact congrArg Sum.inl (Subtype.ext (qCubeCoordinateEquiv.injective (Subtype.ext (Finset.mem_singleton.mp hm)))))
              ha'.1 hpath hC
            have hJ (x : GenusTruncatedCell q) : x ≠ s ∧ x < Sum.inl t ↔ (genusCollapseStage q left x ∧ x ≠ s) ∧ x < Sum.inl t :=
              ⟨fun ⟨h1, h2⟩ => ⟨⟨genusCollapseStage_boundary_mem q left (pr' :: right) hsp t (by simp [pr']) x h2, h1⟩, h2⟩, fun h => ⟨h.1.2, h.2⟩⟩
            obtain ⟨r, hr, hrB, hhr⟩ := maximal_path_representative (C := fun x => genusCollapseStage q left x ∧ x ≠ s)
              (t := Sum.inl t) (fun x _ htx => genus_top_cell_maximal q t htd x htx)
              (connectedIn_congr hJ hcon) l ha' ha' hl hlf
            exact ⟨r, hr, pathIn_mono (fun x hx => (hstep x).mpr hx) hrB, hhl.trans hhr⟩
          cases f with
          | inl f =>
              have hf2 := genus_removedFace_dimension q (Sum.inl f) (List.mem_map.mpr ⟨_, he ▸ hp, rfl⟩)
              have ht3 := (genus_oldCell_removed_iff_dimension_three q t).mp (List.mem_map.mpr ⟨_, he ▸ hp, rfl⟩)
              have hord : t.1.sgn ≠ 0 := fun h0 => genusChainCollapse_old_face_nonpositive q _ _ (he ▸ hp)
                (by simpa [freeSet_qCubeToCoordinate] using qCubeToCoordinate_sgn_zero t.1 h0)
              have hi : qCubeToCoordinate t.1 ∈ spineInc (ASC.orderComplex (GenusVertex q)) (Sum.inl (qCubeToCoordinate f.1)) :=
                (Finset.mem_inter.mp ((genusCollapseStage_suffix_certificate q left _ hsplit).2.1.symm ▸ Finset.mem_singleton_self _)).1
              exact go (Sum.inl f) hf2 ht3 hsplit haFirst (genusCollapseStage_ordinary_step_iff q left f t)
                (ordinaryTruncatedBoundary_connectedIn hord hi)
          | inr σ =>
              obtain ⟨hs', hpos, ht3⟩ := genus_recorded_cut_pair_spec q left right σ t hsplit
              have hne := hs'.symm ▸ σ.2.1
              simpa [truncatedFaceIndex, fullCutCell, hs'] using go (Sum.inr (fullCutCell t hne)) (by change t.1.spx.card - 1 = 2; omega) ht3
                (by simpa [truncatedFaceIndex, fullCutCell, hs'] using hsplit)
                (by simpa [truncatedFaceIndex, fullCutCell, hs'] using haFirst) (genusCollapseStage_cut_step_iff q left t hne)
                (positiveCutPuncturedBoundary_connectedIn t hne hpos ht3)
        obtain ⟨l, hl, hlC, hhl⟩ := hstep1
        obtain ⟨r, hr, hrC, hhr⟩ := ih (left ++ [pr]) (by simpa using hsplit) a l haTail hl hlC
        grind [hhl.trans]
    obtain ⟨r, hr, hrC, hh⟩ := hsuf (genusChainCollapse q) [] (by simp) (spineBase q).1 p.1
      ((genusCollapseStage_final_iff q _).mpr (spineBase q).2) p.2
      (fun e _ => ⟨genusCollapseStage_nil q e.1.1.1, genusCollapseStage_nil q e.1.1.2⟩)
    have hrB : PathIn (fun c => c ∈ genusSpineCellSet q) r :=
      pathIn_mono (fun c hc => (genusCollapseStage_final_iff q c).mp (by simpa using hc)) hrC
    let lifted : Loop (orderCx (GenusSpineCell q)) (spineBase q) :=
      ⟨liftPathIn r hrB, isPath_liftPathIn r hrB (spineBase q).2 (spineBase q).2 hr⟩
    refine ⟨(strictOrderPi1Equiv (P := GenusSpineCell q) (spineBase q)).symm (Pi1.mk lifted), ?_⟩
    have hfac (u : Pi1 (genusSpineCx q) (spineBase q)) :
        pi1Map (genusSpineToTruncated q) (spineBase q) u =
          pi1Map (orderCxMap (fun c => c.1) monotone_subtypeVal) (spineBase q)
            (strictOrderPi1Equiv (P := GenusSpineCell q) (spineBase q) u) := by
      induction u using Quotient.inductionOn with
      | h lp => exact congrArg Pi1.mk (Subtype.ext (by simp [genusSpineToTruncated, mapPath, Hom.comp, List.map_map, Function.comp_def]))
    rw [hfac, MulEquiv.apply_symm_apply]
    apply Quotient.sound
    change Htpy (orderCx (GenusTruncatedCell q)) (spineBase q).1 (spineBase q).1
      (mapPath (subposetHom (fun c => c ∈ genusSpineCellSet q)) (liftPathIn r hrB)) p.1
    rw [mapPath_liftPathIn]
    exact hh.symm⟩
end

section
open Mirror Comb Nerve
variable (q : ℕ) [NeZero q]
  {P : Type} [PartialOrder P] {f : P → GenusTruncatedCell q}
theorem genus_covered_spine_three_flags_empty (hf : IsPosetCover f) :
    IsEmpty (StrictOrdTet {p : P // f p ∈ genusSpineCellSet q}) := by
  refine ⟨fun t => ?_⟩
  have h01 := truncatedCellDimension_strictMono (hf.strictMono t.2.1)
  have h12 := truncatedCellDimension_strictMono (hf.strictMono t.2.2.1)
  have h23 := truncatedCellDimension_strictMono (hf.strictMono t.2.2.2)
  have hmax := genusSpineCell_dimension_le_two q ⟨f t.1.2.2.2.1, t.1.2.2.2.2⟩
  grind

/-- A filling in the entire covering block is reflected to its actual spine;
normalization then makes it zero because that spine has no three-flags.
The input is an actual boundary, with no asphericity or relative-homology premise. -/
theorem genus_covered_spine_chain_zero_of_boundary (hf : IsPosetCover f)
    c
    (hbound : ∃ y ∈ Inc P, Nerve.bdry y =
      cmap (Subtype.val : {p : P // f p ∈ genusSpineCellSet q} → P)
        (ordNerveChain2 (ordStrictInclusion2 c))) : c = 0 := by
  let B := fun p => f p ∈ genusSpineCellSet q
  let z := ordNerveChain2 (ordStrictInclusion2 c)
  have hz : z ∈ Inc {p : P // B p} := ordNerveChain2_mem_inc _
  have hd : lengthProjection 3 (cmap (Subtype.val : {p : P // B p} → P) z) =
      cmap (Subtype.val : {p : P // B p} → P) z := by
    rw [lengthProjection_cmap, ordNerveChain2_lengthProjection]
  have hbound' : ∃ y ∈ IncOn (fun _ => True), Nerve.bdry y = cmap Subtype.val z := by
    obtain ⟨y, hy, hdy⟩ := hbound
    refine ⟨y, ?_, hdy⟩
    simpa using
      cmap_mem_incOn_of_maps (f := id) monotone_id (fun _ => True.intro) hy
  obtain ⟨y, hy, hdy⟩ := (genusSpine_cover_homology q hf).2
    _ (cmap_val_mem_incOn B hz) hd hbound'
  have hne : ∃ p, B p := by
    obtain ⟨p, hp⟩ := hf.surj (spineBase q).1
    refine ⟨p, ?_⟩
    change f p ∈ genusSpineCellSet q
    rw [hp]
    exact (spineBase q).2
  obtain ⟨b, hb, hby⟩ := exists_preimage_of_mem_incOn B hy
  have hdb : Nerve.bdry b = z := by
    apply cmap_val_injective B hne
    rw [cmap_bdry, hby]
    exact hdy
  have he : ordBoundary3 (decodeOrdNerve3 b) = ordStrictInclusion2 c := by
    apply ordNerveChain2_injective
    rw [ordNerveChain2_ordBoundary3, ordNerveChain3_decode hb,
      ← lengthProjection_bdry, hdb, ordNerveChain2_lengthProjection]
  haveI := genus_covered_spine_three_flags_empty q hf
  have hzero : normalizeOrdChain3 (decodeOrdNerve3 b) = 0 := by
    ext t
    exact isEmptyElim t
  have hn := congrArg normalizeOrdChain2 he
  rw [normalizeOrdChain2_ordBoundary3, hzero, map_zero] at hn
  have hi := normalizeOrdChain2_inclusion c
  exact (hn.trans hi).symm
end

section
open Mirror Comb Nerve
variable (q : ℕ) [NeZero q]
  {P : Type} [PartialOrder P] (f : P → QOld (cmpRel (GenusVertex q)))
abbrev OldCoveredSpine :=
  {p : TruncatedCover f // truncatedCoverProjection f p ∈ genusSpineCellSet q}

def oldCoveredSpineToOld (p : OldCoveredSpine q f) : P := truncatedCoverRetraction f p.1

theorem oldCoveredSpineToOld_monotone : Monotone (oldCoveredSpineToOld q f) :=
  fun _ _ h => h.1

/-- The comparison is constructed in the pullback of the actual covering.
It detects a boundary after projecting to old cells, without assuming an
isomorphism of covered chain complexes. -/
theorem genus_old_cover_spine_chain_zero_of_boundary (hf : IsPosetCover f)
    c
    (hc : Comb.bdry2 (strictOrderCx (OldCoveredSpine q f)) c = 0)
    (hbound : ∃ y ∈ Inc P, Nerve.bdry y =
      cmap (oldCoveredSpineToOld q f) (ordNerveChain2 (ordStrictInclusion2 c))) : c = 0 := by
  have hp := truncatedCoverProjection_isPosetCover f hf
  apply genus_covered_spine_chain_zero_of_boundary q hp c
  let z := cmap (Subtype.val : OldCoveredSpine q f → TruncatedCover f)
    (ordNerveChain2 (ordStrictInclusion2 c))
  have hz : z ∈ Inc (TruncatedCover f) :=
    cmap_mem_inc_of_monotone monotone_subtypeVal (ordNerveChain2_mem_inc _)
  have hweak : Comb.bdry2 (orderCx (OldCoveredSpine q f)) (ordStrictInclusion2 c) = 0 := by
    change Comb.bdry2 _ (chain2 (strictOrderIncl _) c) = 0
    rw [bdry2_chain2, hc, map_zero]
  have hcyc : Nerve.bdry z = 0 := by
    rw [← cmap_bdry, (ordNerveChain2_cycle_iff _).mpr hweak, map_zero]
  apply truncatedCoverRetraction_reflects_boundaries f hf.mono z hz hcyc
  change ∃ y ∈ Inc P, Nerve.bdry y =
    cmap (fun x => truncatedCoverRetraction f x.val)
      (ordNerveChain2 (ordStrictInclusion2 c)) at hbound
  simpa [z, cmap_comp, oldCoveredSpineToOld, Function.comp_def] using hbound
theorem genus_old_cover_spine_nerve_generation (hf : IsPosetCover f)
    z (hz : z ∈ Inc P) (hd : lengthProjection 3 z = z)
    (hcyc : Nerve.bdry z = 0) :
    ∃ c ∈ Inc (OldCoveredSpine q f), lengthProjection 3 c = c ∧
      Nerve.bdry c = 0 ∧ ∃ y ∈ Inc P,
        z = cmap (oldCoveredSpineToOld q f) c + Nerve.bdry y := by
  let B := fun p => truncatedCoverProjection f p ∈ genusSpineCellSet q
  let s := truncatedCoverSection f
  let r := truncatedCoverRetraction f
  let z' := cmap s z
  have hs := truncatedCoverSection_monotone f hf.mono
  have hr := posetPullbackOriginal_monotone f truncatedCellRetraction
  have hz' : z' ∈ IncOn (fun _ => True) :=
    cmap_mem_incOn_of_maps hs (fun _ => True.intro) hz
  have hd' : lengthProjection 3 z' = z' := by
    rw [lengthProjection_cmap, hd]
  have hcyc' : Nerve.bdry z' = 0 := by
    rw [← cmap_bdry, hcyc, map_zero]
  obtain ⟨c₀, hc₀, y₀, hy₀, hcc₀, he₀⟩ :=
    (genusSpine_cover_homology q (truncatedCoverProjection_isPosetCover f hf)).1
      z' hz' hd' hcyc'
  let b := lengthProjection 3 c₀
  let y := lengthProjection 4 y₀
  have hb : b ∈ IncOn B := lengthProjection_mem_incOn _ hc₀
  have hy : y ∈ Inc (TruncatedCover f) :=
    lengthProjection_mem_inc _ (incOn_le_inc _ hy₀)
  have hbd : lengthProjection 3 b = b := lengthProjection_idempotent _ _
  have hbc : Nerve.bdry b = 0 := by
    rw [← lengthProjection_bdry, hcc₀, map_zero]
  have he : z' = b + Nerve.bdry y := by
    rw [← hd', he₀, map_add, lengthProjection_bdry]
  have hne : ∃ p, B p := by
    obtain ⟨p, hp⟩ := (truncatedCoverProjection_isPosetCover f hf).surj (spineBase q).1
    refine ⟨p, ?_⟩
    change truncatedCoverProjection f p ∈ genusSpineCellSet q
    rw [hp]
    exact (spineBase q).2
  obtain ⟨c, hc, hcb⟩ := exists_preimage_of_mem_incOn B hb
  have hcd : lengthProjection 3 c = c := by
    apply cmap_val_injective B hne
    rw [← lengthProjection_cmap, hcb, hbd]
  have hcc : Nerve.bdry c = 0 := by
    apply cmap_val_injective B hne
    rw [cmap_bdry, hcb, hbc, map_zero]
  refine ⟨c, hc, hcd, hcc, cmap r y, cmap_mem_inc_of_monotone hr hy, ?_⟩
  have hp := congrArg (cmap r) he
  have hreturn : cmap r z' = z := by
    rw [cmap_comp]
    exact cmap_id z
  rw [hreturn, map_add, cmap_bdry, ← hcb, cmap_comp] at hp
  exact hp

/-- The preceding geometric representative can be made strictly cellular.
Degenerate flags are removed with the explicit normalization three-chain. -/
theorem genus_old_cover_spine_cycle_generation (hf : IsPosetCover f)
    z (hz : z ∈ Inc P) (hd : lengthProjection 3 z = z)
    (hcyc : Nerve.bdry z = 0) :
    ∃ c : StrictOrdTri (OldCoveredSpine q f) →₀ ℤ,
      Comb.bdry2 (strictOrderCx (OldCoveredSpine q f)) c = 0 ∧
      ∃ y ∈ Inc P, z = cmap (oldCoveredSpineToOld q f)
        (ordNerveChain2 (ordStrictInclusion2 c)) + Nerve.bdry y := by
  obtain ⟨b, hb, hbd, hbc, y, hy, he⟩ :=
    genus_old_cover_spine_nerve_generation q f hf z hz hd hcyc
  let a := decodeOrdNerve2 b
  have ha : ordNerveChain2 a = b := by
    rw [ordNerveChain2_decode hb, hbd]
  have hac :=
    (ordNerveChain2_cycle_iff a).mp (by rw [ha]; exact hbc)
  let w := ordNerveChain3 (ordNormalizationHomotopy2 a)
  have hw : w ∈ Inc (OldCoveredSpine q f) := ordNerveChain3_mem_inc _
  have hwb : b - ordNerveChain2 (ordStrictInclusion2 (normalizeOrdChain2 a)) =
      Nerve.bdry w := by
    rw [← ha]
    exact ordNerve_normalization_cycle a hac
  let g := oldCoveredSpineToOld q f
  have hg := oldCoveredSpineToOld_monotone q f
  refine ⟨normalizeOrdChain2 a, normalizeOrdChain2_cycle a hac,
    cmap g w + y, (Inc _).add_mem (cmap_mem_inc_of_monotone hg hw) hy, ?_⟩
  rw [map_add, ← cmap_bdry, ← hwb, map_sub, he]
  abel

/-- Any spine filling can be adjusted by an actual spine cycle so that its
old-cover realization represents a prescribed geometric filling of the same
boundary. This is the normalization needed when choosing the marked reference
filling before arbitrary substitutions. -/
theorem genus_old_cover_spine_adjust_filling (hf : IsPosetCover f)
    d
    z (hz : z ∈ Inc P) (hd : lengthProjection 3 z = z)
    (hb : Nerve.bdry z = Nerve.bdry (cmap (oldCoveredSpineToOld q f)
      (ordNerveChain2 (ordStrictInclusion2 d)))) :
    ∃ d' : StrictOrdTri (OldCoveredSpine q f) →₀ ℤ,
      Comb.bdry2 (strictOrderCx (OldCoveredSpine q f)) d' =
        Comb.bdry2 (strictOrderCx (OldCoveredSpine q f)) d ∧
      ∃ y ∈ Inc P, z = cmap (oldCoveredSpineToOld q f)
        (ordNerveChain2 (ordStrictInclusion2 d')) + Nerve.bdry y := by
  let g := oldCoveredSpineToOld q f
  let b := cmap g (ordNerveChain2 (ordStrictInclusion2 d))
  have hbi : b ∈ Inc P := cmap_mem_inc_of_monotone
    (oldCoveredSpineToOld_monotone q f) (ordNerveChain2_mem_inc _)
  have hbd : lengthProjection 3 b = b := by
    rw [lengthProjection_cmap, ordNerveChain2_lengthProjection]
  have hzd : lengthProjection 3 (z - b) = z - b := by simp_all
  have hzc : Nerve.bdry (z - b) = 0 := by grind
  obtain ⟨c, hc, y, hy, he⟩ := genus_old_cover_spine_cycle_generation q f hf
    (z - b) ((Inc _).sub_mem hz hbi) hzd hzc
  refine ⟨d + c, ?_, y, hy, ?_⟩
  · simp_all
  · grind

end

section
open Mirror Comb BlockFamily
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (q : ℕ) [NeZero q] (u : Fin q × Bool → FreeGroup α)
def namedA (h : ℕ) : α ⊕ (Fin q × Bool) :=
  Sum.inr (⟨h % q, Nat.mod_lt _ (Nat.pos_of_neZero q)⟩, false)

def namedB (h : ℕ) : α ⊕ (Fin q × Bool) :=
  Sum.inr (⟨h % q, Nat.mod_lt _ (Nat.pos_of_neZero q)⟩, true)

abbrev namedPres := SurfaceWordExpansion.expandedRel ρ u (finitePairs q)

 theorem namedPres_surface : namedPres ρ q u (Sum.inr PUnit.unit) =
    FreeGroup.mk (surfWord (namedA (α := α) q) (namedB (α := α) q) q) := by
  change commWord (fun x => FreeGroup.of (Sum.inr x)) (finitePairs q) = _
  have h : (fun x =>
      FreeGroup.mk (genLw (namedA (α := α) q) (namedB (α := α) q) (x.1.val, x.2))) =
        (fun x => FreeGroup.of (Sum.inr x)) := by
    funext x
    obtain ⟨h, b⟩ := x
    have hm := Nat.mod_eq_of_lt h.isLt
    cases b <;> simp [genLw, namedA, namedB, hm] <;> rfl
  rw [← h, commWord_finitePairs q (fun x =>
    FreeGroup.mk (genLw (namedA (α := α) q) (namedB (α := α) q) x))]
  exact (mk_surfWord (namedA (α := α) q) (namedB (α := α) q) q).symm

 theorem namedLw_eq (s : PUnit.{1}) (x : Fin q × Bool) :
    finiteLw (namedA (α := α) q) (namedB (α := α) q) q s x = [(Sum.inr x, true)] := by
  obtain ⟨h, b⟩ := x
  have hm := Nat.mod_eq_of_lt h.isLt
  cases b
  · change [sLet (namedA (α := α) q) (namedB (α := α) q) (4 * (h.val % q) + 0)] = _
    rw [hm, sLet, if_pos (by omega), show (4 * h.val + 0) / 4 = h.val from by omega]
    simp [namedA, hm]
  · change [sLet (namedA (α := α) q) (namedB (α := α) q) (4 * (h.val % q) + 1)] = _
    rw [hm]
    rw [sLet, if_neg (by omega), if_pos (by omega),
      show (4 * h.val + 1) / 4 = h.val from by omega]
    simp [namedB, hm]

variable (T : SpanningTree (orderCx (QOld (cmpRel (SCell (gvc q) (gec q) (gc q))))))

variable (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))
end

end FiniteChains.Davis.Genus

