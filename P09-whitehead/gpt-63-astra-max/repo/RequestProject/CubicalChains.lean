module

public import RequestProject.Spines
public import RequestProject.StrictLink

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open scoped Classical

namespace FiniteChains.Davis

open RACG Mirror Comb

section
variable {V : Type} [DecidableEq V] {A : CommRel V}

/-! Actual strict barycentric subdivisions of quotient two-cubes. -/

def cubeLowerIncl (c : QCube A) :
    Hom (strictOrderCx (Set.Iio c)) (strictOrderCx (QCube A)) :=
  strictOrderCxMap Subtype.val fun _ _ h => h

def lowerFacetEdgeChain (c d : QCube A) (hd : d < c)
    v (hv : v ∈ d.spx) : (strictOrderCx (Set.Iio c)).E →₀ ℤ :=
  Finsupp.single ⟨(⟨cubeNegativeVertex d v, (cubeNegativeVertex_lt d v hv).trans hd⟩,
    ⟨d, hd⟩), cubeNegativeVertex_lt d v hv⟩ 1 -
  Finsupp.single ⟨(⟨cubePositiveVertex d, (cubePositiveVertex_lt d v hv).trans hd⟩,
    ⟨d, hd⟩), cubePositiveVertex_lt d v hv⟩ 1

theorem lowerFacetEdgeChain_projection (c d : QCube A) hd
    v hv :
    chain1 (cubeLowerIncl c) (lowerFacetEdgeChain c d hd v hv) =
      cubeEdgeSubdivision d v hv := by
  simp [lowerFacetEdgeChain, map_sub, chain1, cubeLowerIncl, strictOrderCxMap, cubeEdgeSubdivision, Finsupp.lmapDomain_apply]

def lowerSquareEdgeBoundary (c : QCube A) v w hne
    (hs : c.spx = {v, w}) :=
  lowerFacetEdgeChain c (qCubeFacet c w 0)
    (qCubeFacet_lt c w 0 (by simp_all)) v
    (by erw [squareFacet_v_spx c hne hs 0]; simp) -
  lowerFacetEdgeChain c (qCubeFacet c w 1)
    (qCubeFacet_lt c w 1 (by simp_all)) v
    (by erw [squareFacet_v_spx c hne hs 1]; simp) -
  lowerFacetEdgeChain c (qCubeFacet c v 0)
    (qCubeFacet_lt c v 0 (by simp_all)) w
    (by erw [squareFacet_w_spx c hne hs 0]; simp) +
  lowerFacetEdgeChain c (qCubeFacet c v 1)
    (qCubeFacet_lt c v 1 (by simp_all)) w
    (by erw [squareFacet_w_spx c hne hs 1]; simp)

theorem lowerSquareEdgeBoundary_projection (c : QCube A) v w hne
    hs :
    chain1 (cubeLowerIncl c) (lowerSquareEdgeBoundary c v w hne hs) =
      cubeSquareEdgeBoundary c v w hne hs := by
  simp only [lowerSquareEdgeBoundary, map_add, map_sub, lowerFacetEdgeChain_projection]
  rfl

theorem lowerSquareEdgeBoundary_cycle (c : QCube A) v w hne
    hs :
    Comb.bdry1 (strictOrderCx (Set.Iio c)) (lowerSquareEdgeBoundary c v w hne hs) = 0 := by
  apply Finsupp.mapDomain_injective Subtype.val_injective
  change chain0 (cubeLowerIncl c) (Comb.bdry1 (strictOrderCx (Set.Iio c))
    (lowerSquareEdgeBoundary c v w hne hs)) = chain0 (cubeLowerIncl c) 0
  erw [← bdry1_chain1, lowerSquareEdgeBoundary_projection, cubeSquareEdgeBoundary_cycle,
    map_zero]

/-- The actual two-cube is filled by its eight nondegenerate barycentric triangles. -/
def cubeSquareSubdivision (c : QCube A) v w hne
    hs :=
  strictTopConeEdgeChain Subtype.val (fun _ _ h => h) c (fun x : Set.Iio c => x.2)
    (lowerSquareEdgeBoundary c v w hne hs)

/-- Its actual strict cellular boundary is precisely the oriented four-facet edge chain. -/
theorem cubeSquareSubdivision_boundary c v w hne
    hs :
    Comb.bdry2 (strictOrderCx (QCube A)) (cubeSquareSubdivision c v w hne hs) =
      cubeSquareEdgeBoundary c v w hne hs := by
  erw [cubeSquareSubdivision, strictTopConeEdgeChain_cycle_boundary _ _ _ _ _
    (lowerSquareEdgeBoundary_cycle c v w hne hs)]
  exact lowerSquareEdgeBoundary_projection c v w hne hs

/-- The square subdivision uses only triangles whose largest cell is that square. -/
theorem cubeSquareSubdivision_eq_zero_off_top (c : QCube A) v w hne
    hs t (ht : t.1.2.2 ≠ c) :
    cubeSquareSubdivision c v w hne hs t = 0 :=
  strictTopConeEdgeChain_eq_zero_off_top _ _ _ _ _ t ht

/-! Restriction to the actual top cube separates square subdivisions. -/

theorem cubeSquareSubdivision_filter_top d c v w hne
    hs :
    (cubeSquareSubdivision d v w hne hs).filter
      fun t : (strictOrderCx (QCube A)).F => t.1.2.2 = c =
      if d = c then cubeSquareSubdivision d v w hne hs else 0 := by
  by_cases hdc : d = c
  · rw [if_pos hdc]
    apply (Finsupp.filter_eq_self_iff ..).mpr
    intro t ht
    by_contra h
    apply ht
    exact cubeSquareSubdivision_eq_zero_off_top d v w hne hs t (by simp_all)
  · rw [if_neg hdc]
    apply (Finsupp.filter_eq_zero_iff ..).mpr
    intro t ht
    apply cubeSquareSubdivision_eq_zero_off_top
    grind

end

section
variable {V C : Type} [DecidableEq V] {A : CommRel V} (cell : C → QCube A) (left right : C → V)
  (hne : ∀ i, left i ≠ right i) (hspx : ∀ i, (cell i).spx = {left i, right i})

/-! Faithful finite square-chain subdivision, separated by actual top cubes. -/

def squareChainSubdivision :=
  Finsupp.linearCombination ℤ
    fun i => cubeSquareSubdivision (cell i) (left i) (right i) (hne i) (hspx i)

theorem squareChainSubdivision_filter_top (hcell : Function.Injective cell)
    z i :
    (squareChainSubdivision cell left right hne hspx z).filter
      fun t : (strictOrderCx (QCube A)).F => t.1.2.2 = cell i =
      z i • cubeSquareSubdivision (cell i) (left i) (right i) (hne i) (hspx i) := by
  induction z using Finsupp.induction_linear with
  | zero => simp [Finsupp.filter_zero]
  | add z w hz hw =>
      simp_all [map_add, Finsupp.filter_add, Finsupp.add_apply, add_smul]
  | single j n =>
      rw [squareChainSubdivision, Finsupp.linearCombination_single,
        Finsupp.filter_smul, cubeSquareSubdivision_filter_top]
      by_cases hji : j = i
      · subst j
        simp
      · have hci : cell j ≠ cell i := fun h => hji (hcell h)
        simp [hci, hji]

/-! Degree-two boundary naturality of the actual finite square-chain subdivision. -/

def squareChainEdgeBoundary :=
  Finsupp.linearCombination ℤ
    fun i => cubeSquareEdgeBoundary (cell i) (left i) (right i) (hne i) (hspx i)

theorem squareChainSubdivision_boundary z :
    Comb.bdry2 (strictOrderCx (QCube A))
      (squareChainSubdivision cell left right hne hspx z) =
      squareChainEdgeBoundary cell left right hne hspx z := by
  induction z using Finsupp.induction_linear <;> simp_all [squareChainSubdivision, cubeSquareSubdivision_boundary, squareChainEdgeBoundary]

end

section
variable {V : Type} [DecidableEq V] {A : CommRel V}

/-! Actual strict subdivisions of quotient three-cubes. -/

theorem threeFacet_uv_spx (c : QCube A) {u v w : V}
    (huw : u ≠ w) (hvw : v ≠ w) (hs : c.spx = {u, v, w}) s :
    (qCubeFacet c w s).spx = {u, v} := by
  grind [qCubeFacet]

theorem threeFacet_uw_spx (c : QCube A) {u v w : V}
    (huv : u ≠ v) (hvw : v ≠ w) (hs : c.spx = {u, v, w}) s :
    (qCubeFacet c v s).spx = {u, w} := by
  apply threeFacet_uv_spx c huv (Ne.symm hvw)
  grind

theorem threeFacet_vw_spx (c : QCube A) {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hs : c.spx = {u, v, w}) s :
    (qCubeFacet c u s).spx = {v, w} := by
  apply threeFacet_uv_spx c (Ne.symm huv) (Ne.symm huw)
  grind

def cubeThreeSquareBoundary (c : QCube A) u v w
    huv huw hvw hs :=
  cubeSquareSubdivision (qCubeFacet c w 0) u v huv (threeFacet_uv_spx c huw hvw hs 0) -
  cubeSquareSubdivision (qCubeFacet c w 1) u v huv (threeFacet_uv_spx c huw hvw hs 1) -
  cubeSquareSubdivision (qCubeFacet c v 0) u w huw (threeFacet_uw_spx c huv hvw hs 0) +
  cubeSquareSubdivision (qCubeFacet c v 1) u w huw (threeFacet_uw_spx c huv hvw hs 1) +
  cubeSquareSubdivision (qCubeFacet c u 0) v w hvw (threeFacet_vw_spx c huv huw hs 0) -
  cubeSquareSubdivision (qCubeFacet c u 1) v w hvw (threeFacet_vw_spx c huv huw hs 1)

/-! Strict quotient-cube order increases dimension, and all immediate faces are actual facets. -/

theorem qCube_spx_ne_of_lt {d c : QCube A} (h : d < c) : d.spx ≠ c.spx := by
  intro hs
  apply h.ne
  apply QCube.ext' hs
  intro v hv
  exact h.le.2 v hv

theorem qCube_card_lt_of_lt {d c : QCube A} (h : d < c) : d.spx.card < c.spx.card :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨h.le.1, qCube_spx_ne_of_lt h⟩)

/-- Fixing the only removed direction reconstructs the actual face, including its sign. -/
theorem qCube_eq_facet_of_spx_erase {d c : QCube A} (h : d ≤ c) v
    (hs : d.spx = c.spx.erase v) : d = qCubeFacet c v (d.sgn v) := by
  apply QCube.ext' hs
  intro w hw
  by_cases hwv : w = v
  · subst w
    simp
  · change d.sgn w = Function.update c.sgn v (d.sgn v) w
    rw [Function.update_of_ne hwv]
    apply h.2
    intro hc
    apply hw <;> exact Finset.mem_erase.mpr ⟨hwv, hc⟩

/-- Every codimension-one face is one of the coordinate facets, with its actual fixed sign. -/
theorem exists_qCube_facet_of_card (d c : QCube A) (h : d ≤ c)
    (hcard : c.spx.card = d.spx.card + 1) :
    ∃ v ∈ c.spx, d = qCubeFacet c v (d.sgn v) := by
  have hdiff : (c.spx \ d.spx).card = 1 := by
    rw [Finset.card_sdiff_of_subset h.1, hcard]
    omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hdiff
  have hm : v ∈ c.spx \ d.spx := by rw [hv]; simp
  obtain ⟨hvc, hvd⟩ := Finset.mem_sdiff.mp hm
  refine ⟨v, hvc, qCube_eq_facet_of_spx_erase h v ?_⟩
  ext w
  constructor
  · intro hw
    exact Finset.mem_erase.mpr ⟨fun he => hvd (he ▸ hw), h.1 hw⟩
  · intro hw
    obtain ⟨hwv, hwc⟩ := Finset.mem_erase.mp hw
    by_contra hwd
    have hm := Finset.mem_sdiff.mpr ⟨hwc, hwd⟩
    rw [hv, Finset.mem_singleton] at hm
    exact hwv hm

/-- The only two signs of a codimension-one face give the two actual coordinate facets. -/
theorem exists_qCube_zero_or_one_facet (d c : QCube A) (h : d ≤ c)
    (hcard : c.spx.card = d.spx.card + 1) :
    ∃ v ∈ c.spx, d = qCubeFacet c v 0 ∨ d = qCubeFacet c v 1 := by
  obtain ⟨v, hv, he⟩ := exists_qCube_facet_of_card d c h hcard
  refine ⟨v, hv, ?_⟩
  generalize d.sgn v = s at he
  fin_cases s <;> simp_all

/-- A vertex strictly below an actual edge is one of that edge's two endpoints. -/
theorem qCube_vertex_below_edge (d c : QCube A) (h : d < c) v
    (hs : c.spx = {v}) : d = cubePositiveVertex c ∨ d = cubeNegativeVertex c v := by
  have hc : c.spx.card = 1 := by simp_all
  have hd : d.spx.card = 0 := by
    have hh := qCube_card_lt_of_lt h
    omega
  obtain ⟨w, hw, he⟩ := exists_qCube_zero_or_one_facet d c h.le (by omega)
  have hwv : w = v := by simp_all
  subst w
  rcases he with he | he
  · exact Or.inl (he.trans (qCubeFacet_zero_of_singleton c v hs))
  · exact Or.inr (he.trans (qCubeFacet_one_of_singleton c v hs))

/-- A genuine triangle below dimension two is necessarily a vertex-edge-square flag. -/
theorem qCube_triangle_dimensions (t : (strictOrderCx (QCube A)).F)
    (ht : t.1.2.2.spx.card ≤ 2) :
    t.1.1.spx.card = 0 ∧ t.1.2.1.spx.card = 1 ∧ t.1.2.2.spx.card = 2 := by
  have h01 := qCube_card_lt_of_lt t.2.1
  have h12 := qCube_card_lt_of_lt t.2.2
  omega

/-- A genuine tetrahedron below dimension three has all four successive cube dimensions. -/
theorem qCube_tetrahedron_dimensions (t : StrictOrdTet (QCube A))
    (ht : t.1.2.2.2.spx.card ≤ 3) :
    t.1.1.spx.card = 0 ∧ t.1.2.1.spx.card = 1 ∧
    t.1.2.2.1.spx.card = 2 ∧ t.1.2.2.2.spx.card = 3 := by
  have h01 := qCube_card_lt_of_lt t.2.1
  have h12 := qCube_card_lt_of_lt t.2.2.1
  have h23 := qCube_card_lt_of_lt t.2.2.2
  omega

/-! The eight actual nondegenerate vertex-edge-square flags of a square subdivision. -/

def squarePositiveFlag (c : QCube A) a b (hne : a ≠ b)
    (hs : c.spx = {a, b}) (s : ZMod 2) : (strictOrderCx (QCube A)).F :=
  ⟨(cubePositiveVertex (qCubeFacet c a s), qCubeFacet c a s, c),
    cubePositiveVertex_lt _ b (by rw [squareFacet_w_spx c hne hs s]; simp),
    qCubeFacet_lt c a s (by simp_all)⟩

def squareNegativeFlag (c : QCube A) a b (hne : a ≠ b)
    (hs : c.spx = {a, b}) (s : ZMod 2) : (strictOrderCx (QCube A)).F :=
  ⟨(cubeNegativeVertex (qCubeFacet c a s) b, qCubeFacet c a s, c),
    cubeNegativeVertex_lt _ b (by rw [squareFacet_w_spx c hne hs s]; simp),
    qCubeFacet_lt c a s (by simp_all)⟩

/-- The actual cone filling is the signed sum of its eight genuine square flags. -/
theorem cubeSquareSubdivision_flags (c : QCube A) v w hne
    hs :
    cubeSquareSubdivision c v w hne hs =
      Finsupp.single (squareNegativeFlag c w v (Ne.symm hne)
        (by simp_all [Finset.pair_comm]) 0) 1 -
      Finsupp.single (squarePositiveFlag c w v (Ne.symm hne)
        (by simp_all [Finset.pair_comm]) 0) 1 -
      (Finsupp.single (squareNegativeFlag c w v (Ne.symm hne)
        (by simp_all [Finset.pair_comm]) 1) 1 -
       Finsupp.single (squarePositiveFlag c w v (Ne.symm hne)
        (by simp_all [Finset.pair_comm]) 1) 1) -
      (Finsupp.single (squareNegativeFlag c v w hne hs 0) 1 -
       Finsupp.single (squarePositiveFlag c v w hne hs 0) 1) +
      (Finsupp.single (squareNegativeFlag c v w hne hs 1) 1 -
       Finsupp.single (squarePositiveFlag c v w hne hs 1) 1) := by
  simp [cubeSquareSubdivision, lowerSquareEdgeBoundary, lowerFacetEdgeChain,
    strictTopConeEdgeChain, strictTopConeEdgeTriangle, squarePositiveFlag, squareNegativeFlag]

/-- Every strict triangle with this square as its top cell is one of the eight actual flags. -/
theorem squareFlags_exhaustive (c : QCube A) v w hne
    hs t (ht : t.1.2.2 = c) :
    ∃ s : ZMod 2,
      t = squarePositiveFlag c v w hne hs s ∨
      t = squareNegativeFlag c v w hne hs s ∨
      t = squarePositiveFlag c w v (Ne.symm hne) (by simp_all [Finset.pair_comm]) s ∨
      t = squareNegativeFlag c w v (Ne.symm hne) (by simp_all [Finset.pair_comm]) s := by
  obtain ⟨⟨x, y, z⟩, hxy, hyz⟩ := t
  change z = c at ht
  subst z
  change x < y at hxy
  change y < c at hyz
  have hc : c.spx.card = 2 := by simp_all
  have hy : y.spx.card = 1 := by
    have hx := qCube_card_lt_of_lt hxy
    have hy := qCube_card_lt_of_lt hyz
    omega
  obtain ⟨a, ha, hface⟩ := exists_qCube_zero_or_one_facet y c hyz.le (by omega)
  rw [hs, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · rcases hface with rfl | rfl
    · rcases qCube_vertex_below_edge x _ hxy w (squareFacet_w_spx c hne hs 0) with rfl | rfl
      · exact ⟨0, Or.inl rfl⟩
      · exact ⟨0, Or.inr (Or.inl rfl)⟩
    · rcases qCube_vertex_below_edge x _ hxy w (squareFacet_w_spx c hne hs 1) with rfl | rfl
      · exact ⟨1, Or.inl rfl⟩
      · exact ⟨1, Or.inr (Or.inl rfl)⟩
  · rcases hface with rfl | rfl
    · rcases qCube_vertex_below_edge x _ hxy v (squareFacet_v_spx c hne hs 0) with rfl | rfl
      · aesop
      · aesop
    · rcases qCube_vertex_below_edge x _ hxy v (squareFacet_v_spx c hne hs 1) with rfl | rfl
      · aesop
      · aesop

/-! Faithful indexing of the actual square flags by their signs and endpoints. -/

def squareEndpointFlag (c : QCube A) a b hne
    hs (i : ZMod 2 × Bool) :=
  if i.2 then squarePositiveFlag c a b hne hs i.1 else squareNegativeFlag c a b hne hs i.1

theorem squareEndpointFlag_injective (c : QCube A) a b hne
    hs : Function.Injective (squareEndpointFlag c a b hne hs) := by
  intro ⟨s, e⟩ ⟨t, f⟩ h
  have hm := congrArg (fun z : (strictOrderCx (QCube A)).F => z.1.2.1.sgn a) h
  have hv := congrArg (fun z : (strictOrderCx (QCube A)).F => z.1.1.sgn b) h
  have hb r :=
    (qCubeFacet c a r).sgn_eq_zero b (by rw [squareFacet_w_spx c hne hs r]; simp)
  cases e <;> cases f
  · have hst : s = t := by simpa [squareEndpointFlag, squareNegativeFlag] using hm
    exact Prod.ext hst rfl
  · simp [squareEndpointFlag, squareNegativeFlag, squarePositiveFlag,
      cubeNegativeVertex, cubePositiveVertex, hb] at hv
  · simp [squareEndpointFlag, squareNegativeFlag, squarePositiveFlag,
      cubeNegativeVertex, cubePositiveVertex, hb] at hv
  · have hst : s = t := by simpa [squareEndpointFlag, squarePositiveFlag] using hm
    exact Prod.ext hst rfl

theorem squareEndpointFlag_middle (c : QCube A) a b hne
    hs i :
    (squareEndpointFlag c a b hne hs i).1.2.1 = qCubeFacet c a i.1 := by
  obtain ⟨s, e⟩ := i
  cases e <;> rfl

/-- A finite index for all eight actual flags: facet direction, fixed sign, endpoint. -/
def squareFlag (c : QCube A) a b hne
    hs (i : Bool × ZMod 2 × Bool) :=
  if i.1 then squareEndpointFlag c a b hne hs i.2 else
    squareEndpointFlag c b a (Ne.symm hne) (by simp_all [Finset.pair_comm]) i.2

theorem squareFlag_injective (c : QCube A) a b hne
    hs : Function.Injective (squareFlag c a b hne hs) := by
  intro ⟨e, i⟩ ⟨f, j⟩ h
  have hcross i j :
      squareEndpointFlag c a b hne hs i ≠
        squareEndpointFlag c b a (Ne.symm hne) (by simp_all [Finset.pair_comm]) j := by
    grind [squareEndpointFlag_middle, squareFacet_w_spx, squareFacet_v_spx]
  cases e <;> cases f
  · have hij := squareEndpointFlag_injective c b a (Ne.symm hne)
      (by simp_all [Finset.pair_comm]) h
    exact Prod.ext rfl hij
  · exact False.elim (hcross j i h.symm)
  · exact False.elim (hcross i j h)
  · exact Prod.ext rfl (squareEndpointFlag_injective c a b hne hs h)

/-- The finite index covers every strict triangle topped by the chosen square. -/
theorem squareFlag_surjective_on_top (c : QCube A) a b hne
    hs t (ht : t.1.2.2 = c) :
    ∃ i : Bool × ZMod 2 × Bool, squareFlag c a b hne hs i = t := by
  obtain ⟨s, hp | hn | hp | hn⟩ := squareFlags_exhaustive c a b hne hs t ht
  · exact ⟨(true, s, true), hp.symm⟩
  · exact ⟨(true, s, false), hn.symm⟩
  · exact ⟨(false, s, true), hp.symm⟩
  · exact ⟨(false, s, false), hn.symm⟩

/-- Extract the eight actual integer flag coefficients of a square. -/
def squareFlagCoordinates (c : QCube A) a b (hne : a ≠ b)
    (hs : c.spx = {a, b}) : ((strictOrderCx (QCube A)).F →₀ ℤ) →ₗ[ℤ]
      ((Bool × ZMod 2 × Bool) →₀ ℤ) :=
  Finsupp.lcomapDomain (squareFlag c a b hne hs) (squareFlag_injective c a b hne hs)

theorem squareFlagCoordinates_apply (c : QCube A) a b hne
    hs z
    i :
    squareFlagCoordinates c a b hne hs z i = z (squareFlag c a b hne hs i) := rfl

/-- Every actual chain supported on this square is recovered from its eight coefficients. -/
theorem squareFlagCoordinates_reconstruct (c : QCube A) (a b : V) hne
    hs z
    (hz : ∀ t ∈ z.support, t.1.2.2 = c) :
    Finsupp.mapDomain (squareFlag c a b hne hs)
      (squareFlagCoordinates c a b hne hs z) = z := by
  apply Finsupp.mapDomain_comapDomain _ (squareFlag_injective c a b hne hs)
  intro t ht
  exact squareFlag_surjective_on_top c a b hne hs t (hz t ht)

theorem squareFlagCoordinates_single (c : QCube A) a b hne
    hs i n :
    squareFlagCoordinates c a b hne hs (Finsupp.single (squareFlag c a b hne hs i) n) =
      Finsupp.single i n :=
  Finsupp.comapDomain_single _ _ _ (squareFlag_injective c a b hne hs).injOn

/-- The signed coefficient vector of the genuine square subdivision. -/
theorem squareFlagCoordinates_subdivision (c : QCube A) a b hne
    hs :
    squareFlagCoordinates c a b hne hs (cubeSquareSubdivision c a b hne hs) =
      Finsupp.single (false, 0, false) 1 - Finsupp.single (false, 0, true) 1 -
      (Finsupp.single (false, 1, false) 1 - Finsupp.single (false, 1, true) 1) -
      (Finsupp.single (true, 0, false) 1 - Finsupp.single (true, 0, true) 1) +
      (Finsupp.single (true, 1, false) 1 - Finsupp.single (true, 1, true) 1) := by
  rw [cubeSquareSubdivision_flags]
  change squareFlagCoordinates c a b hne hs
    (Finsupp.single (squareFlag c a b hne hs (false, 0, false)) 1 -
     Finsupp.single (squareFlag c a b hne hs (false, 0, true)) 1 -
     (Finsupp.single (squareFlag c a b hne hs (false, 1, false)) 1 -
      Finsupp.single (squareFlag c a b hne hs (false, 1, true)) 1) -
     (Finsupp.single (squareFlag c a b hne hs (true, 0, false)) 1 -
      Finsupp.single (squareFlag c a b hne hs (true, 0, true)) 1) +
     (Finsupp.single (squareFlag c a b hne hs (true, 1, false)) 1 -
      Finsupp.single (squareFlag c a b hne hs (true, 1, true)) 1)) = _
  simp [squareFlagCoordinates_single]

/-! The actual internal radial boundary matrix of the eight square flags. -/

def squareFlagCornerIndex (i : Bool × ZMod 2 × Bool) :=
  if i.1 then (i.2.1, if i.2.2 then 0 else 1) else
    (if i.2.2 then 0 else 1, i.2.1)

theorem squareFlag_middle (c : QCube A) a b hne
    hs i :
    (squareFlag c a b hne hs i).1.2.1 = squareFacetIndex c a b (i.1, i.2.1) := by
  obtain ⟨e, s, f⟩ := i
  cases e <;> cases f <;> rfl

theorem squareFlag_top (c : QCube A) a b hne
    hs i :
    (squareFlag c a b hne hs i).1.2.2 = c := by
  obtain ⟨e, s, f⟩ := i
  cases e <;> cases f <;> rfl

theorem squareFlag_vertex (c : QCube A) a b hne
    hs i :
    (squareFlag c a b hne hs i).1.1 =
      squareCorner c a b (squareFlagCornerIndex i).1 (squareFlagCornerIndex i).2 := by
  obtain ⟨e, s, f⟩ := i
  cases e <;> cases f
  · exact (squareCorner_negative c b a (Ne.symm hne)
      (by simp_all [Finset.pair_comm]) s).symm.trans
      (squareCorner_swap c b a (Ne.symm hne) s 1)
  · exact (squareCorner_positive c b a (Ne.symm hne)
      (by simp_all [Finset.pair_comm]) s).symm.trans
      (squareCorner_swap c b a (Ne.symm hne) s 0)
  · exact (squareCorner_negative c a b hne hs s).symm
  · exact (squareCorner_positive c a b hne hs s).symm

def squareRadialCoordinates (c : QCube A) a b (hne : a ≠ b)
    (hs : c.spx = {a, b}) : ((strictOrderCx (QCube A)).E →₀ ℤ) →ₗ[ℤ]
      (SquareRadialIndex →₀ ℤ) :=
  Finsupp.lcomapDomain (squareRadialEdge c a b hne hs)
    (squareRadialEdge_injective c a b hne hs)

theorem squareRadialCoordinates_single (c : QCube A) a b (hne : a ≠ b)
    (hs : c.spx = {a, b}) i n :
    squareRadialCoordinates c a b hne hs (Finsupp.single (squareRadialEdge c a b hne hs i) n) =
      Finsupp.single i n :=
  Finsupp.comapDomain_single _ _ _ (squareRadialEdge_injective c a b hne hs).injOn

theorem squareRadialCoordinates_off_top (c : QCube A) a b hne
    hs e (he : e.1.2 ≠ c) n :
    squareRadialCoordinates c a b hne hs (Finsupp.single e n) = 0 := by
  ext i
  change Finsupp.single e n (squareRadialEdge c a b hne hs i) = 0
  have hne : e ≠ squareRadialEdge c a b hne hs i := fun h => he (congrArg (fun e : (strictOrderCx (QCube A)).E => e.1.2) h)
  simp [hne]

def squareInternalBoundary : ((Bool × ZMod 2 × Bool) →₀ ℤ) →ₗ[ℤ]
    (SquareRadialIndex →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun i => Finsupp.single (.inl (i.1, i.2.1)) 1 -
    Finsupp.single (.inr (squareFlagCornerIndex i)) 1

/-- Each actual flag contributes its facet radial edge minus its corner radial edge. -/
theorem squareFlag_internal_boundary c a b hne
    hs i :
    squareRadialCoordinates c a b hne hs
      (Comb.bdry2 (strictOrderCx (QCube A))
        (Finsupp.single (squareFlag c a b hne hs i) 1)) =
      Finsupp.single (.inl (i.1, i.2.1)) 1 -
        Finsupp.single (.inr (squareFlagCornerIndex i)) 1 := by
  let t := squareFlag c a b hne hs i
  let e01 : (strictOrderCx (QCube A)).E := ⟨(t.1.1, t.1.2.1), t.2.1⟩
  let e12 : (strictOrderCx (QCube A)).E := ⟨(t.1.2.1, t.1.2.2), t.2.2⟩
  let e02 : (strictOrderCx (QCube A)).E := ⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩
  have h12 : e12 = squareRadialEdge c a b hne hs (.inl (i.1, i.2.1)) := by
    apply Subtype.ext
    exact Prod.ext (squareFlag_middle c a b hne hs i) (squareFlag_top c a b hne hs i)
  have h02 : e02 = squareRadialEdge c a b hne hs (.inr (squareFlagCornerIndex i)) := by
    apply Subtype.ext
    exact Prod.ext (squareFlag_vertex c a b hne hs i) (squareFlag_top c a b hne hs i)
  have h01 : e01.1.2 ≠ c := by
    change t.1.2.1 ≠ c
    rw [squareFlag_middle]
    exact (squareFacetIndex_lt c a b hs (i.1, i.2.1)).ne
  have hb : Comb.bdry2 (strictOrderCx (QCube A)) (Finsupp.single t 1) =
      Finsupp.single e01 1 + Finsupp.single e12 1 - Finsupp.single e02 1 := by
    rw [Comb.bdry2_single, one_smul]
    simp [strictOrderCx, pathChain, e01, e12, e02]
    abel
  rw [hb, map_sub, map_add, squareRadialCoordinates_off_top c a b hne hs e01 h01 1,
    h12, h02, squareRadialCoordinates_single, squareRadialCoordinates_single, zero_add]

/-- The finite radial matrix is obtained by the actual strict cellular boundary. -/
theorem squareInternalBoundary_naturality c a b hne
    hs z :
    squareRadialCoordinates c a b hne hs
      (Comb.bdry2 (strictOrderCx (QCube A))
        (Finsupp.mapDomain (squareFlag c a b hne hs) z)) = squareInternalBoundary z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp_all [Finsupp.mapDomain_add, map_add]
  | single i n =>
      rw [Finsupp.mapDomain_single]
      have hn : Finsupp.single (squareFlag c a b hne hs i) n =
          n • Finsupp.single (squareFlag c a b hne hs i) 1 := by simp
      rw [hn, map_smul, map_smul, squareFlag_internal_boundary, squareInternalBoundary,
        Finsupp.linearCombination_single]

/-! Actual coefficients of the square fundamental subdivision in its faithful flag index. -/

def squareFlagSign (i : Bool × ZMod 2 × Bool) :=
  (if i.1 then -1 else 1) * (if i.2.1 = 0 then 1 else -1) *
    (if i.2.2 then -1 else 1)

theorem squareSubdivision_flag_coefficient (c : QCube A) a b hne
    hs i :
    cubeSquareSubdivision c a b hne hs (squareFlag c a b hne hs i) = squareFlagSign i := by
  rw [← squareFlagCoordinates_apply, squareFlagCoordinates_subdivision]
  obtain ⟨e, s, f⟩ := i
  cases e <;> fin_cases s <;> cases f <;>
    norm_num [squareFlagSign, Finsupp.single_apply, Prod.mk.injEq]

end

/-! The genuine square radial boundary matrix has one-dimensional integral kernel. -/

theorem squareInternalBoundary_facet z
    e s :
    squareInternalBoundary z (.inl (e, s)) = z (e, s, false) + z (e, s, true) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp only [map_add, Finsupp.add_apply, hz, hw]; abel
  | single i n =>
      obtain ⟨f, t, b⟩ := i
      cases e <;> cases f <;> fin_cases s <;> fin_cases t <;> cases b <;>
        simp [squareInternalBoundary, Prod.mk.injEq]

theorem squareInternalBoundary_vertex z
    s t :
    squareInternalBoundary z (.inr (s, t)) =
      -(z (true, s, decide (t = 0)) + z (false, t, decide (s = 0))) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp only [map_add, Finsupp.add_apply, hz, hw]; abel
  | single i n =>
      obtain ⟨e, r, b⟩ := i
      cases e <;> fin_cases r <;> cases b <;> fin_cases s <;> fin_cases t <;>
        simp [squareInternalBoundary, squareFlagCornerIndex, Prod.mk.injEq]

theorem squareInternalBoundary_kernel z
    (hz : squareInternalBoundary z = 0) :
    ∀ i, z i = z (false, 0, false) * squareFlagSign i := by
  have hf00 := congrArg (fun w : SquareRadialIndex →₀ ℤ => w (.inl (false, 0))) hz
  have hf01 := congrArg (fun w : SquareRadialIndex →₀ ℤ => w (.inl (false, 1))) hz
  have hf10 := congrArg (fun w : SquareRadialIndex →₀ ℤ => w (.inl (true, 0))) hz
  have hf11 := congrArg (fun w : SquareRadialIndex →₀ ℤ => w (.inl (true, 1))) hz
  have hv00 := congrArg (fun w : SquareRadialIndex →₀ ℤ => w (.inr (0, 0))) hz
  have hv10 := congrArg (fun w : SquareRadialIndex →₀ ℤ => w (.inr (1, 0))) hz
  have hv01 := congrArg (fun w : SquareRadialIndex →₀ ℤ => w (.inr (0, 1))) hz
  simp only [squareInternalBoundary_facet, Finsupp.zero_apply] at hf00 hf01 hf10 hf11
  simp only [squareInternalBoundary_vertex, Finsupp.zero_apply] at hv00 hv10 hv01
  norm_num at hv00 hv10 hv01
  rintro ⟨e, s, f⟩
  cases e <;> fin_cases s <;> cases f <;> simp only [squareFlagSign] <;> norm_num <;> omega

/-- An actual square-supported chain with zero internal boundary is its coefficient times
that square's genuine strict subdivision. -/
theorem squareChain_eq_scalar_subdivision {V : Type} [DecidableEq V] {A : CommRel V}
    c a b hne hs
    z
    (hz : ∀ t ∈ z.support, t.1.2.2 = c)
    (hint : squareRadialCoordinates c a b hne hs
      (Comb.bdry2 (strictOrderCx (QCube A)) z) = 0) :
    z = z (squareFlag c a b hne hs (false, 0, false)) • cubeSquareSubdivision c a b hne hs := by
  let r := squareFlagCoordinates c a b hne hs z
  have hr : squareInternalBoundary r = 0 := by
    rw [← squareInternalBoundary_naturality c a b hne hs r]
    rw [squareFlagCoordinates_reconstruct c a b hne hs z hz]
    exact hint
  have he : r = r (false, 0, false) •
      squareFlagCoordinates c a b hne hs (cubeSquareSubdivision c a b hne hs) := by
    ext i
    rw [Finsupp.smul_apply, squareFlagCoordinates_apply c a b hne hs
      (cubeSquareSubdivision c a b hne hs) i, squareSubdivision_flag_coefficient, smul_eq_mul]
    exact squareInternalBoundary_kernel r hr i
  let f := Finsupp.lmapDomain ℤ ℤ (squareFlag c a b hne hs)
  have hzr := squareFlagCoordinates_reconstruct c a b hne hs z hz
  have hsr : f (squareFlagCoordinates c a b hne hs (cubeSquareSubdivision c a b hne hs)) =
      cubeSquareSubdivision c a b hne hs := by
    apply squareFlagCoordinates_reconstruct
    intro t ht
    by_contra htop
    exact (Finsupp.mem_support_iff.mp ht)
      (cubeSquareSubdivision_eq_zero_off_top c a b hne hs t htop)
  calc
    z = f r := hzr.symm
    _ = f (r (false, 0, false) •
        squareFlagCoordinates c a b hne hs (cubeSquareSubdivision c a b hne hs)) := congrArg f he
    _ = r (false, 0, false) • cubeSquareSubdivision c a b hne hs := by rw [map_smul, hsr]
    _ = _ := rfl

section
variable {V : Type} [DecidableEq V] {A : CommRel V}

/-! Local recovery of cubical coefficients from actual two-dimensional strict cycles. -/

theorem squareRadialBoundary_off_square c a b hne
    hs t
    (hm : t.1.2.1 ≠ c) (ht : t.1.2.2 ≠ c) n :
    squareRadialCoordinates c a b hne hs
      (Comb.bdry2 (strictOrderCx (QCube A)) (Finsupp.single t n)) = 0 := by
  let e01 : (strictOrderCx (QCube A)).E := ⟨(t.1.1, t.1.2.1), t.2.1⟩
  let e12 : (strictOrderCx (QCube A)).E := ⟨(t.1.2.1, t.1.2.2), t.2.2⟩
  let e02 : (strictOrderCx (QCube A)).E := ⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩
  have hb : Comb.bdry2 (strictOrderCx (QCube A)) (Finsupp.single t 1) =
      Finsupp.single e01 1 + Finsupp.single e12 1 - Finsupp.single e02 1 := by
    simp [Comb.bdry2, strictOrderCx, pathChain, e01, e12, e02]
    abel
  have hn : Finsupp.single t n = n • Finsupp.single t 1 := by simp
  rw [hn, map_smul, map_smul, hb, map_sub, map_add,
    squareRadialCoordinates_off_top c a b hne hs e01 hm,
    squareRadialCoordinates_off_top c a b hne hs e12 ht,
    squareRadialCoordinates_off_top c a b hne hs e02 ht]
  simp

theorem squareRadialBoundary_filter_top c a b hne
    hs z
    (hz : ∀ t ∈ z.support, t.1.2.2.spx.card ≤ 2) :
    squareRadialCoordinates c a b hne hs (Comb.bdry2 (strictOrderCx (QCube A)) z) =
    squareRadialCoordinates c a b hne hs (Comb.bdry2 (strictOrderCx (QCube A))
      (z.filter fun t => t.1.2.2 = c)) := by
  have hc : c.spx.card = 2 := by rw [hs]; simp [hne]
  conv_lhs => rw [← z.sum_single]
  conv_rhs => rw [← z.sum_single]
  simp only [Finsupp.sum, map_sum, Finsupp.filter_sum]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases he : t.1.2.2 = c
  · rw [Finsupp.filter_single_of_pos (fun t : (strictOrderCx (QCube A)).F => t.1.2.2 = c) he]
  · rw [Finsupp.filter_single_of_neg (fun t : (strictOrderCx (QCube A)).F => t.1.2.2 = c) he]
    have hm : t.1.2.1 ≠ c := by
      intro hm
      have hdim := (qCube_triangle_dimensions t (hz t ht)).2.1
      rw [hm, hc] at hdim
      omega
    rw [squareRadialBoundary_off_square c a b hne hs t hm he, map_zero, map_zero]

/-- Every genuine two-dimensional cycle has on each square exactly its cubical coefficient
 times the actual strict square subdivision. -/
theorem cubeTwoCycle_square_component c a b hne
    hs z
    (hz : ∀ t ∈ z.support, t.1.2.2.spx.card ≤ 2)
    (hcycle : Comb.bdry2 (strictOrderCx (QCube A)) z = 0) :
    z.filter fun t => t.1.2.2 = c =
      z (squareFlag c a b hne hs (false, 0, false)) • cubeSquareSubdivision c a b hne hs := by
  have hsupp : ∀ t ∈ (z.filter fun t => t.1.2.2 = c).support, t.1.2.2 = c := by
    simp
  have hint : squareRadialCoordinates c a b hne hs
      (Comb.bdry2 (strictOrderCx (QCube A)) (z.filter fun t => t.1.2.2 = c)) = 0 := by
    rw [← squareRadialBoundary_filter_top c a b hne hs z hz, hcycle, map_zero]
  have he := squareChain_eq_scalar_subdivision c a b hne hs _ hsupp hint
  simpa only [Finsupp.filter_apply, squareFlag_top, if_true] using he

end

section
variable {V C : Type} [DecidableEq V] {A : CommRel V} (cell : C → QCube A) (left right : C → V)
  (hne : ∀ i, left i ≠ right i) (hspx : ∀ i, (cell i).spx = {left i, right i})

/-! Global recovery of actual two-dimensional strict cycles as finite cubical square chains. -/

def squareCoefficientFlag i :=
  squareFlag (cell i) (left i) (right i) (hne i) (hspx i) (false, 0, false)

theorem squareCoefficientFlag_injective (hcell : Function.Injective cell) :
    Function.Injective (squareCoefficientFlag cell left right hne hspx) := by
  intro i j h
  grind [squareCoefficientFlag, squareFlag_top]

def squareCycleCoefficients (hcell : Function.Injective cell) :
    ((strictOrderCx (QCube A)).F →₀ ℤ) →ₗ[ℤ] (C →₀ ℤ) :=
  Finsupp.lcomapDomain (squareCoefficientFlag cell left right hne hspx)
    (squareCoefficientFlag_injective cell left right hne hspx hcell)

theorem squareChainSubdivision_off_cells r
    t (ht : ∀ i, t.1.2.2 ≠ cell i) :
    squareChainSubdivision cell left right hne hspx r t = 0 := by
  induction r using Finsupp.induction_linear <;> simp_all [squareChainSubdivision, cubeSquareSubdivision_eq_zero_off_top]

/-- Every actual strict two-cycle of dimension at most two is the subdivision of its
finite recovered cubical coefficient chain. -/
theorem cubeTwoCycle_is_squareSubdivision hcell
    (hcover : ∀ c : QCube A, c.spx.card = 2 → ∃ i, cell i = c)
    z
    (hz : ∀ t ∈ z.support, t.1.2.2.spx.card ≤ 2)
    (hcycle : Comb.bdry2 (strictOrderCx (QCube A)) z = 0) :
    z = squareChainSubdivision cell left right hne hspx
      (squareCycleCoefficients cell left right hne hspx hcell z) := by
  ext t
  by_cases hdim : t.1.2.2.spx.card = 2
  · obtain ⟨i, hi⟩ := hcover t.1.2.2 hdim
    have hti := hi.symm
    have hl := congrArg (fun w : (strictOrderCx (QCube A)).F →₀ ℤ => w t)
      (cubeTwoCycle_square_component (cell i) (left i) (right i) (hne i) (hspx i)
        z hz hcycle)
    have hr := congrArg (fun w : (strictOrderCx (QCube A)).F →₀ ℤ => w t)
      (squareChainSubdivision_filter_top cell left right hne hspx hcell
        (squareCycleCoefficients cell left right hne hspx hcell z) i)
    simp only [Finsupp.filter_apply, hti, Finsupp.smul_apply] at hl hr
    exact hl.trans hr.symm
  · have hzt : z t = 0 := by
      by_contra hzt
      exact hdim (qCube_triangle_dimensions t (hz t (Finsupp.mem_support_iff.mpr hzt))).2.2
    rw [hzt]
    symm
    apply squareChainSubdivision_off_cells
    intro i he
    apply hdim
    rw [he, hspx]
    simp [hne]

/-- The recovered cubical coefficients are genuine cycles for the facet boundary map. -/
theorem cubeTwoCycle_coefficients_cycle hcell
    (hcover : ∀ c : QCube A, c.spx.card = 2 → ∃ i, cell i = c)
    z
    (hz : ∀ t ∈ z.support, t.1.2.2.spx.card ≤ 2)
    (hcycle : Comb.bdry2 (strictOrderCx (QCube A)) z = 0) :
    squareChainEdgeBoundary cell left right hne hspx
      (squareCycleCoefficients cell left right hne hspx hcell z) = 0 := by
  rw [← squareChainSubdivision_boundary,
    ← cubeTwoCycle_is_squareSubdivision cell left right hne hspx hcell hcover z hz hcycle]
  exact hcycle

end

variable {V : Type} [DecidableEq V]

section
variable [LinearOrder V] {A : CommRel V}

/-! The actual square cells and their unconditional finite two-cycle subdivision dictionary. -/

abbrev QSquare (A : CommRel V) := {c : QCube A // c.spx.card = 2}

def qSquareFrame (c : QSquare A) :
    {p : V × V // p.2 < p.1 ∧ c.1.spx = {p.1, p.2}} := by
  apply Classical.choice
  obtain ⟨a, b, hne, hs⟩ := Finset.card_eq_two.mp c.2
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact ⟨⟨(b, a), hab, by simpa [Finset.pair_comm] using hs⟩⟩
  · exact ⟨⟨(a, b), hba, hs⟩⟩

def qSquareLeft (c : QSquare A) := (qSquareFrame c).1.1

def qSquareRight (c : QSquare A) := (qSquareFrame c).1.2

theorem qSquare_directions_ne (c : QSquare A) : qSquareLeft c ≠ qSquareRight c :=
  Ne.symm (qSquareFrame c).2.1.ne

theorem qSquare_directions_decreasing (c : QSquare A) : qSquareRight c < qSquareLeft c :=
  (qSquareFrame c).2.1

theorem qSquare_free_directions (c : QSquare A) : c.1.spx = {qSquareLeft c, qSquareRight c} :=
  (qSquareFrame c).2.2

def qSquareChainSubdivision : (QSquare A →₀ ℤ) →ₗ[ℤ]
    ((strictOrderCx (QCube A)).F →₀ ℤ) :=
  squareChainSubdivision Subtype.val qSquareLeft qSquareRight
    qSquare_directions_ne qSquare_free_directions

def qSquareCycleCoefficients : ((strictOrderCx (QCube A)).F →₀ ℤ) →ₗ[ℤ]
    (QSquare A →₀ ℤ) :=
  squareCycleCoefficients Subtype.val qSquareLeft qSquareRight
    qSquare_directions_ne qSquare_free_directions Subtype.val_injective

def qSquareFacetBoundary : (QSquare A →₀ ℤ) →ₗ[ℤ]
    ((strictOrderCx (QCube A)).E →₀ ℤ) :=
  squareChainEdgeBoundary Subtype.val qSquareLeft qSquareRight
    qSquare_directions_ne qSquare_free_directions

/-- Every actual strict two-cycle supported in cube dimension at most two is exactly the
subdivision of its finite integer chain on the actual square cells. -/
theorem qCube_twoCycle_reconstruction z
    (hz : ∀ t ∈ z.support, t.1.2.2.spx.card ≤ 2)
    (hcycle : Comb.bdry2 (strictOrderCx (QCube A)) z = 0) :
    qSquareChainSubdivision (qSquareCycleCoefficients z) = z :=
  (cubeTwoCycle_is_squareSubdivision Subtype.val qSquareLeft qSquareRight
    qSquare_directions_ne qSquare_free_directions Subtype.val_injective
    (fun c hc => ⟨⟨c, hc⟩, rfl⟩) z hz hcycle).symm

theorem qCube_twoCycle_coefficients_cycle z
    (hz : ∀ t ∈ z.support, t.1.2.2.spx.card ≤ 2)
    (hcycle : Comb.bdry2 (strictOrderCx (QCube A)) z = 0) :
    qSquareFacetBoundary (qSquareCycleCoefficients z) = 0 :=
  cubeTwoCycle_coefficients_cycle Subtype.val qSquareLeft qSquareRight
    qSquare_directions_ne qSquare_free_directions Subtype.val_injective
    (fun c hc => ⟨⟨c, hc⟩, rfl⟩) z hz hcycle

/-- Recovering coefficients is a left inverse on all finite chains of actual square cells. -/
theorem qSquare_coefficients_subdivision (r : QSquare A →₀ ℤ) :
    qSquareCycleCoefficients (qSquareChainSubdivision r) = r := by
  ext c
  change qSquareChainSubdivision r
    (squareFlag c.1 (qSquareLeft c) (qSquareRight c) (qSquare_directions_ne c)
      (qSquare_free_directions c) (false, 0, false)) = r c
  have he := congrArg (fun z : (strictOrderCx (QCube A)).F →₀ ℤ =>
      z (squareFlag c.1 (qSquareLeft c) (qSquareRight c) (qSquare_directions_ne c)
        (qSquare_free_directions c) (false, 0, false)))
    (squareChainSubdivision_filter_top Subtype.val qSquareLeft qSquareRight
      qSquare_directions_ne qSquare_free_directions Subtype.val_injective r c)
  have hc := squareSubdivision_flag_coefficient c.1 (qSquareLeft c) (qSquareRight c)
    (qSquare_directions_ne c) (qSquare_free_directions c) (false, 0, false)
  simp_all [squareFlagSign, if_true, qSquareChainSubdivision, Finsupp.filter_apply, squareFlag_top]

/-! A two-cycle avoiding the positive origin has no positive-square coefficients. -/

theorem qSquare_positive_flag_origin (c : QSquare A) (hsgn : c.1.sgn = 0) :
    (squareFlag c.1 (qSquareLeft c) (qSquareRight c) (qSquare_directions_ne c)
      (qSquare_free_directions c) (false, 0, true)).1.1.spx = ∅ ∧
    (squareFlag c.1 (qSquareLeft c) (qSquareRight c) (qSquare_directions_ne c)
      (qSquare_free_directions c) (false, 0, true)).1.1.sgn = 0 := by
  simp [squareFlag, squareEndpointFlag, squarePositiveFlag, cubePositiveVertex, qCubeFacet, hsgn]

/-- Actual positive-square coefficients vanish for every dimension-two cycle whose
coefficients at flags through the removed positive origin vanish. -/
theorem qSquareCycleCoefficients_positive_zero
    z
    (hz : ∀ t ∈ z.support, t.1.2.2.spx.card ≤ 2)
    (hcycle : Comb.bdry2 (strictOrderCx (QCube A)) z = 0)
    (horigin : ∀ t : (strictOrderCx (QCube A)).F,
      t.1.1.spx = ∅ ∧ t.1.1.sgn = 0 → z t = 0)
    c (hsgn : c.1.sgn = 0) : qSquareCycleCoefficients z c = 0 := by
  let t := squareFlag c.1 (qSquareLeft c) (qSquareRight c) (qSquare_directions_ne c)
    (qSquare_free_directions c) (false, 0, true)
  have ht := horigin t (qSquare_positive_flag_origin c hsgn)
  have he := congrArg (fun r => r t)
    (cubeTwoCycle_square_component c.1 (qSquareLeft c) (qSquareRight c)
      (qSquare_directions_ne c) (qSquare_free_directions c) z hz hcycle)
  simp only [t, Finsupp.filter_apply, squareFlag_top, Finsupp.smul_apply,
    squareSubdivision_flag_coefficient] at he
  rw [ht] at he
  norm_num [squareFlagSign, smul_eq_mul] at he
  exact he

/-! Decreasing square frames agree with the actual ordered coordinate directions. -/

theorem qSquare_frame_unique (c : QSquare A) {a b : V}
    (h : b < a) (hs : c.1.spx = {a, b}) : qSquareLeft c = a ∧ qSquareRight c = b := by
  have hl : qSquareLeft c ∈ ({a, b} : Finset V) := by
    rw [← hs, qSquare_free_directions]
    simp
  have hr : qSquareRight c ∈ ({a, b} : Finset V) := by
    rw [← hs, qSquare_free_directions]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl hr
  have horder := qSquare_directions_decreasing c
  grind

theorem qSquare_subdivision_ordered (c : QSquare A) {a b : V}
    (h : b < a) hs :
    cubeSquareSubdivision c.1 (qSquareLeft c) (qSquareRight c)
      (qSquare_directions_ne c) (qSquare_free_directions c) =
      cubeSquareSubdivision c.1 a b (Ne.symm h.ne) hs := by
  obtain ⟨hl, hr⟩ := qSquare_frame_unique c h hs
  subst a
  subst b
  rfl

theorem qSquare_subdivision_single (c : QSquare A) n {a b : V}
    (h : b < a) hs :
    qSquareChainSubdivision (Finsupp.single c n) =
      n • cubeSquareSubdivision c.1 a b (Ne.symm h.ne) hs := by
  rw [qSquareChainSubdivision, squareChainSubdivision, Finsupp.linearCombination_single,
    qSquare_subdivision_ordered c h hs]

/-! The actual cubical edge boundary and its faithful strict subdivision. -/

def qSquareSmallFacet (c : QSquare A) (s : ZMod 2) : QEdge A :=
  ⟨qCubeFacet c.1 (qSquareRight c) s, by
    simp [squareFacet_v_spx c.1 (qSquare_directions_ne c) (qSquare_free_directions c) s]⟩

def qSquareLargeFacet (c : QSquare A) (s : ZMod 2) : QEdge A :=
  ⟨qCubeFacet c.1 (qSquareLeft c) s, by
    simp [squareFacet_w_spx c.1 (qSquare_directions_ne c) (qSquare_free_directions c) s]⟩

def qSquareCubicalFaceBoundary (c : QSquare A) : QEdge A →₀ ℤ :=
  Finsupp.single (qSquareSmallFacet c 0) 1 - Finsupp.single (qSquareSmallFacet c 1) 1 -
    Finsupp.single (qSquareLargeFacet c 0) 1 + Finsupp.single (qSquareLargeFacet c 1) 1

def qSquareCubicalBoundary : (QSquare A →₀ ℤ) →ₗ[ℤ] (QEdge A →₀ ℤ) :=
  Finsupp.linearCombination ℤ qSquareCubicalFaceBoundary

omit [LinearOrder V] in
theorem qEdgeChainSubdivision_single (c : QEdge A) n :
    qEdgeChainSubdivision (Finsupp.single c n) = n • qEdgeSubdivision c := by
  simp [qEdgeChainSubdivision]

theorem qEdgeSubdivision_smallFacet (c : QSquare A) s :
    qEdgeSubdivision (qSquareSmallFacet c s) =
      oneCubeSubdivision (qCubeFacet c.1 (qSquareRight c) s) (qSquareLeft c)
        (squareFacet_v_spx c.1 (qSquare_directions_ne c) (qSquare_free_directions c) s) :=
  qEdgeSubdivision_eq ..

theorem qEdgeSubdivision_largeFacet (c : QSquare A) s :
    qEdgeSubdivision (qSquareLargeFacet c s) =
      oneCubeSubdivision (qCubeFacet c.1 (qSquareLeft c) s) (qSquareRight c)
        (squareFacet_w_spx c.1 (qSquare_directions_ne c) (qSquare_free_directions c) s) :=
  qEdgeSubdivision_eq ..

theorem qSquareCubicalFaceBoundary_subdivision (c : QSquare A) :
    qEdgeChainSubdivision (qSquareCubicalFaceBoundary c) =
      cubeSquareEdgeBoundary c.1 (qSquareLeft c) (qSquareRight c)
        (qSquare_directions_ne c) (qSquare_free_directions c) := by
  rw [qSquareCubicalFaceBoundary, map_add, map_sub, map_sub]
  simp only [qEdgeChainSubdivision_single, one_smul,
    qEdgeSubdivision_smallFacet, qEdgeSubdivision_largeFacet]
  rfl

/-- The actual cubical boundary commutes with the proved edge and square subdivisions. -/
theorem qSquareCubicalBoundary_subdivision (r : QSquare A →₀ ℤ) :
    qEdgeChainSubdivision (qSquareCubicalBoundary r) = qSquareFacetBoundary r := by
  induction r using Finsupp.induction_linear <;> simp_all [qSquareCubicalBoundary, qSquareCubicalFaceBoundary_subdivision, qSquareFacetBoundary, squareChainEdgeBoundary]

/-- Faithful edge subdivision reflects the actual cubical square-cycle equations. -/
theorem qSquareCubicalBoundary_zero_iff (r : QSquare A →₀ ℤ) :
    qSquareCubicalBoundary r = 0 ↔ qSquareFacetBoundary r = 0 := by
  constructor
  · intro h
    rw [← qSquareCubicalBoundary_subdivision, h, map_zero]
  · intro h
    apply qEdgeChainSubdivision_injective
    simp_all [qSquareCubicalBoundary_subdivision]

/-! Actual edges of a square in any decreasing coordinate frame. -/

theorem qSquareSmallFacet_ordered (c : QSquare A) {a b : V}
    (h : b < a) (hs : c.1.spx = {a, b}) s :
    (qSquareSmallFacet c s).1 = qCubeFacet c.1 b s := by
  obtain ⟨_, hr⟩ := qSquare_frame_unique c h hs
  change qCubeFacet c.1 (qSquareRight c) s = _
  rw [hr]

theorem qSquareLargeFacet_ordered (c : QSquare A) {a b : V}
    (h : b < a) (hs : c.1.spx = {a, b}) s :
    (qSquareLargeFacet c s).1 = qCubeFacet c.1 a s := by
  obtain ⟨hl, _⟩ := qSquare_frame_unique c h hs
  change qCubeFacet c.1 (qSquareLeft c) s = _
  rw [hl]

end

section
variable {A : CommRel V}

/-! Faithful indexing of the actual facets of a quotient cube. -/

def qCubeFacetIndex (c : QCube A) (i : {v : V // v ∈ c.spx} × ZMod 2) :=
  qCubeFacet c i.1.1 i.2

theorem qCubeFacetIndex_injective (c : QCube A) : Function.Injective (qCubeFacetIndex c) := by
  intro ⟨⟨v, hv⟩, s⟩ ⟨⟨w, hw⟩, t⟩ h
  have he : c.spx.erase v = c.spx.erase w := congrArg QCube.spx h
  have hvw : v = w := by
    by_contra hvw
    have hm := Finset.mem_erase.mpr ⟨hvw, hv⟩
    grind
  grind [qCubeFacetIndex, qCubeFacet_sgn_self]

def qThreeFacetSquare (c : QCube A) (hc : c.spx.card = 3)
    (i : {v : V // v ∈ c.spx} × ZMod 2) : QSquare A :=
  ⟨qCubeFacetIndex c i, by
    change (c.spx.erase i.1.1).card = 2
    simpa⟩

theorem qThreeFacetSquare_injective (c : QCube A) hc :
    Function.Injective (qThreeFacetSquare c hc) := fun i j h => qCubeFacetIndex_injective c (congrArg Subtype.val h)

/-! The six actual square faces in the ordered three-cube coefficient index. -/

def qThreeDirection (u v w : V) (e : Fin 3) :=
  if e = 0 then u else if e = 1 then v else w

omit [DecidableEq V] in
theorem qThreeDirection_injective (u v w : V) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    Function.Injective (qThreeDirection u v w) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [qThreeDirection, Fin.ext_iff]

theorem qThreeDirection_mem (c : QCube A) u v w (hs : c.spx = {u, v, w})
    e : qThreeDirection u v w e ∈ c.spx := by
  fin_cases e <;> simp_all [qThreeDirection]

theorem qCube_three_card (c : QCube A) u v w
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hs : c.spx = {u, v, w}) :
    c.spx.card = 3 := by simp_all

def qThreeFaceSquare (c : QCube A) u v w
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hs : c.spx = {u, v, w})
    (i : Fin 3 × ZMod 2) :=
  qThreeFacetSquare c (qCube_three_card c u v w huv huw hvw hs)
    (⟨qThreeDirection u v w i.1, qThreeDirection_mem c u v w hs i.1⟩, i.2)

theorem qThreeFaceSquare_injective (c : QCube A) u v w
    huv huw hvw hs :
    Function.Injective (qThreeFaceSquare c u v w huv huw hvw hs) := by
  intro ⟨e, s⟩ ⟨f, t⟩ h
  have hp := qThreeFacetSquare_injective c (qCube_three_card c u v w huv huw hvw hs) h
  have hd := congrArg (fun i : {v : V // v ∈ c.spx} × ZMod 2 => i.1.1) hp
  have hsign := congrArg (fun i : {v : V // v ∈ c.spx} × ZMod 2 => i.2) hp
  exact Prod.ext (qThreeDirection_injective u v w huv huw hvw hd) hsign

/-- Every actual square facet occurs in the six-entry coordinate index. -/
theorem qThreeFaceSquare_exhaustive c u v w
    huv huw hvw hs
    (s : QSquare A) (hslt : s.1 < c) :
    ∃ i : Fin 3 × ZMod 2, qThreeFaceSquare c u v w huv huw hvw hs i = s := by
  obtain ⟨a, ha, he⟩ := exists_qCube_facet_of_card s.1 c hslt.le
    (by rw [qCube_three_card c u v w huv huw hvw hs, s.2])
  rw [hs, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with ha | ha | ha
  · subst a
    exact ⟨(0, s.1.sgn u), Subtype.ext he.symm⟩
  · subst a
    exact ⟨(1, s.1.sgn v), Subtype.ext he.symm⟩
  · subst a
    refine ⟨(2, s.1.sgn w), Subtype.ext ?_⟩
    have h21 : 2 ≠ 1 := by decide
    exact he.symm

end

section
variable [LinearOrder V] {A : CommRel V}

/-! Geometric edge identifications for the six-face coefficient index. -/

theorem qThreeFaceSquare_zero_small (c : QCube A) u v w
    huv (hvw : w < v) hs s t :
    qSquareSmallFacet
      (qThreeFaceSquare c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs (0, s)) t =
      qThreeEdge c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs (1, s, t) := by
  apply Subtype.ext
  rw [qSquareSmallFacet_ordered _ hvw
    (threeFacet_vw_spx c (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne) hs s)]
  rfl

theorem qThreeFaceSquare_zero_large (c : QCube A) u v w
    huv (hvw : w < v) hs s t :
    qSquareLargeFacet
      (qThreeFaceSquare c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs (0, s)) t =
      qThreeEdge c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs (0, s, t) := by
  apply Subtype.ext
  rw [qSquareLargeFacet_ordered _ hvw
    (threeFacet_vw_spx c (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne) hs s)]
  rfl

theorem qThreeFaceSquare_one_small (c : QCube A) u v w
    huv (hvw : w < v) hs s t :
    qSquareSmallFacet
      (qThreeFaceSquare c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs (1, s)) t =
      qThreeEdge c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs (2, s, t) := by
  apply Subtype.ext
  have h21 : 2 ≠ 1 := by decide
  have hspx := threeFacet_uw_spx c (Ne.symm huv.ne) (Ne.symm hvw.ne) hs s
  have hval : (qThreeFaceSquare c u v w (Ne.symm huv.ne)
      (Ne.symm (hvw.trans huv).ne) (Ne.symm hvw.ne) hs (1, s)).1 =
      qCubeFacet c v s := rfl
  rw [qSquareSmallFacet_ordered _ (hvw.trans huv) (hval.symm ▸ hspx), hval]
  rfl

theorem qThreeFaceSquare_one_large (c : QCube A) u v w
    huv (hvw : w < v) hs s t :
    qSquareLargeFacet
      (qThreeFaceSquare c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs (1, s)) t =
      qThreeEdge c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs (0, t, s) := by
  apply Subtype.ext
  have h21 : 2 ≠ 1 := by decide
  have hspx := threeFacet_uw_spx c (Ne.symm huv.ne) (Ne.symm hvw.ne) hs s
  have hval : (qThreeFaceSquare c u v w (Ne.symm huv.ne)
      (Ne.symm (hvw.trans huv).ne) (Ne.symm hvw.ne) hs (1, s)).1 =
      qCubeFacet c v s := rfl
  simpa [qSquareLargeFacet_ordered _ (hvw.trans huv) (hval.symm ▸ hspx), hval, qThreeEdge, qThreeEdgeCell, qCubeDoubleFacet, h21] using qCubeFacet_comm c huv.ne s t

theorem qThreeFaceSquare_two_small (c : QCube A) u v w
    huv (hvw : w < v) hs s t :
    qSquareSmallFacet
      (qThreeFaceSquare c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs (2, s)) t =
      qThreeEdge c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs (2, t, s) := by
  apply Subtype.ext
  have h21 : 2 ≠ 1 := by decide
  have hspx := threeFacet_uv_spx c (Ne.symm (hvw.trans huv).ne) (Ne.symm hvw.ne) hs s
  have hval : (qThreeFaceSquare c u v w (Ne.symm huv.ne)
      (Ne.symm (hvw.trans huv).ne) (Ne.symm hvw.ne) hs (2, s)).1 =
      qCubeFacet c w s := rfl
  simpa [qSquareSmallFacet_ordered _ (huv) (hval.symm ▸ hspx), hval, qThreeEdge, qThreeEdgeCell, qCubeDoubleFacet, h21] using qCubeFacet_comm c hvw.ne s t

theorem qThreeFaceSquare_two_large (c : QCube A) u v w
    huv (hvw : w < v) hs s t :
    qSquareLargeFacet
      (qThreeFaceSquare c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs (2, s)) t =
      qThreeEdge c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs (1, t, s) := by
  apply Subtype.ext
  have h21 : 2 ≠ 1 := by decide
  have hspx := threeFacet_uv_spx c (Ne.symm (hvw.trans huv).ne) (Ne.symm hvw.ne) hs s
  have hval : (qThreeFaceSquare c u v w (Ne.symm huv.ne)
      (Ne.symm (hvw.trans huv).ne) (Ne.symm hvw.ne) hs (2, s)).1 =
      qCubeFacet c w s := rfl
  simpa [qSquareLargeFacet_ordered _ (huv) (hval.symm ▸ hspx), hval, qThreeEdge, qThreeEdgeCell, qCubeDoubleFacet, h21] using qCubeFacet_comm c (hvw.trans huv).ne s t

/-! The indexed six-face boundary is the actual geometric cubical boundary. -/

theorem qThreeFace_boundary_column (c : QCube A) (u v w : V)
    huv (hvw : w < v) hs i :
    qSquareCubicalFaceBoundary
      (qThreeFaceSquare c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs i) =
      Finsupp.lmapDomain ℤ ℤ
        (qThreeEdge c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
          (Ne.symm hvw.ne) hs) (threeFacetBoundaryColumn i) := by
  obtain ⟨e, s⟩ := i
  fin_cases e
  · change qSquareCubicalFaceBoundary
      (qThreeFaceSquare c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs (0, s)) =
      Finsupp.lmapDomain ℤ ℤ
        (qThreeEdge c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
          (Ne.symm hvw.ne) hs) (threeFacetBoundaryColumn (0, s))
    simp only [threeFacetBoundaryColumn, Fin.isValue, reduceIte]
    simp only [map_add, map_sub, map_neg, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, qSquareCubicalFaceBoundary]
    rw [qThreeFaceSquare_zero_small c u v w huv hvw hs s 0,
      qThreeFaceSquare_zero_small c u v w huv hvw hs s 1,
      qThreeFaceSquare_zero_large c u v w huv hvw hs s 0,
      qThreeFaceSquare_zero_large c u v w huv hvw hs s 1]
    abel
  · change qSquareCubicalFaceBoundary
      (qThreeFaceSquare c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs (1, s)) =
      Finsupp.lmapDomain ℤ ℤ
        (qThreeEdge c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
          (Ne.symm hvw.ne) hs) (threeFacetBoundaryColumn (1, s))
    simp only [threeFacetBoundaryColumn, Fin.isValue,
      show (1 : Fin 3) ≠ 0 by decide, reduceIte]
    simp only [map_add, map_sub, map_neg, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, qSquareCubicalFaceBoundary]
    rw [qThreeFaceSquare_one_small c u v w huv hvw hs s 0,
      qThreeFaceSquare_one_small c u v w huv hvw hs s 1,
      qThreeFaceSquare_one_large c u v w huv hvw hs s 0,
      qThreeFaceSquare_one_large c u v w huv hvw hs s 1]
    abel
  · change qSquareCubicalFaceBoundary
      (qThreeFaceSquare c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs (2, s)) =
      Finsupp.lmapDomain ℤ ℤ
        (qThreeEdge c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
          (Ne.symm hvw.ne) hs) (threeFacetBoundaryColumn (2, s))
    simp only [threeFacetBoundaryColumn, Fin.isValue,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, reduceIte]
    simp only [map_add, map_sub, map_neg, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, qSquareCubicalFaceBoundary]
    rw [qThreeFaceSquare_two_small c u v w huv hvw hs s 0,
      qThreeFaceSquare_two_small c u v w huv hvw hs s 1,
      qThreeFaceSquare_two_large c u v w huv hvw hs s 0,
      qThreeFaceSquare_two_large c u v w huv hvw hs s 1]
    abel

/-- Boundary naturality for every finite chain of actual indexed square facets. -/
theorem qThreeFace_boundary_naturality (c : QCube A) u v w
    huv (hvw : w < v) hs
    r :
    qSquareCubicalBoundary
      (Finsupp.lmapDomain ℤ ℤ
        (qThreeFaceSquare c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
          (Ne.symm hvw.ne) hs) r) =
      Finsupp.lmapDomain ℤ ℤ
        (qThreeEdge c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
          (Ne.symm hvw.ne) hs) (threeFacetBoundaryMatrix r) := by
  induction r using Finsupp.induction_linear <;> simp_all [map_add, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, qSquareCubicalBoundary, Finsupp.linearCombination_single, threeFacetBoundaryMatrix, map_smul, qThreeFace_boundary_column]

/-! The actual cubical facet-cycle equations have the oriented rank-one kernel. -/

theorem qThreeFace_cycle_coefficients (c : QCube A) (u v w : V)
    huv (hvw : w < v) hs
    r
    (hr : qSquareCubicalBoundary
      (Finsupp.lmapDomain ℤ ℤ
        (qThreeFaceSquare c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
          (Ne.symm hvw.ne) hs) r) = 0) :
    ∀ i, r i = r (0, 0) * threeFacetOrientation i := by
  apply threeFacetBoundaryMatrix_kernel
  apply Finsupp.mapDomain_injective
    (qThreeEdge_injective c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
      (Ne.symm hvw.ne) hs)
  exact (qThreeFace_boundary_naturality c u v w huv hvw hs r).symm.trans hr

end

section
variable {A : CommRel V}

/-! Exact coefficient coordinates for finite chains on the six actual facets of a three-cube. -/

def qThreeOrderedCoordinates (c : QCube A) u v w (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hs : c.spx = {u, v, w}) :
    (QSquare A →₀ ℤ) →ₗ[ℤ] ((Fin 3 × ZMod 2) →₀ ℤ) :=
  Finsupp.lcomapDomain (qThreeFaceSquare c u v w huv huw hvw hs) (qThreeFaceSquare_injective c u v w huv huw hvw hs)

/-- The six actual facet coefficients reconstruct every chain supported below the three-cube. -/
theorem qThreeOrderedCoordinates_reconstruct (c : QCube A) (u v w : V) huv huw hvw hs
    r (hr : ∀ s ∈ r.support, s.1 < c) :
    Finsupp.mapDomain (qThreeFaceSquare c u v w huv huw hvw hs) (qThreeOrderedCoordinates c u v w huv huw hvw hs r) = r := by
  apply Finsupp.mapDomain_comapDomain _ (qThreeFaceSquare_injective c u v w huv huw hvw hs)
  intro s hmem
  exact qThreeFaceSquare_exhaustive c u v w huv huw hvw hs s (hr s hmem)

end

section
variable [LinearOrder V] {A : CommRel V}

/-! The indexed oriented six-face chain subdivides to the actual three-cube boundary. -/

theorem qThreeOrientedFaces_subdivision (c : QCube A) u v w
    huv (hvw : w < v) hs :
    qSquareChainSubdivision
      (Finsupp.lmapDomain ℤ ℤ
        (qThreeFaceSquare c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
          (Ne.symm hvw.ne) hs) threeOrientedFaces) =
      cubeThreeSquareBoundary c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs := by
  let f := qThreeFaceSquare c u v w (Ne.symm huv.ne)
    (Ne.symm (hvw.trans huv).ne) (Ne.symm hvw.ne) hs
  have h0 s : qSquareChainSubdivision (Finsupp.single (f (0, s)) 1) =
      cubeSquareSubdivision (qCubeFacet c u s) v w (Ne.symm hvw.ne)
        (threeFacet_vw_spx c (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne) hs s) := by
    rw [qSquare_subdivision_single _ 1 hvw
      (threeFacet_vw_spx c (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne) hs s)]
    simp only [one_smul]
    rfl
  have h1 s : qSquareChainSubdivision (Finsupp.single (f (1, s)) 1) =
      cubeSquareSubdivision (qCubeFacet c v s) u w (Ne.symm (hvw.trans huv).ne)
        (threeFacet_uw_spx c (Ne.symm huv.ne) (Ne.symm hvw.ne) hs s) := by
    rw [qSquare_subdivision_single _ 1 (hvw.trans huv)
      (threeFacet_uw_spx c (Ne.symm huv.ne) (Ne.symm hvw.ne) hs s)]
    simp only [one_smul]
    rfl
  have h2 s : qSquareChainSubdivision (Finsupp.single (f (2, s)) 1) =
      cubeSquareSubdivision (qCubeFacet c w s) u v (Ne.symm huv.ne)
        (threeFacet_uv_spx c (Ne.symm (hvw.trans huv).ne) (Ne.symm hvw.ne) hs s) := by
    rw [qSquare_subdivision_single _ 1 huv
      (threeFacet_uv_spx c (Ne.symm (hvw.trans huv).ne) (Ne.symm hvw.ne) hs s)]
    simp only [one_smul]
    rfl
  change qSquareChainSubdivision (Finsupp.lmapDomain ℤ ℤ f threeOrientedFaces) = _
  simp only [threeOrientedFaces, map_sub, map_add,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [h0, h0, h1, h1, h2, h2]
  unfold cubeThreeSquareBoundary
  abel

/-- Every actual square cycle supported on a three-cube's facets subdivides to a scalar
multiple of its actual oriented cubical boundary. -/
theorem qThreeFacetCycle_subdivision (c : QCube A) u v w
    huv (hvw : w < v) hs
    r (hr : ∀ s ∈ r.support, s.1 < c)
    (hcycle : qSquareCubicalBoundary r = 0) :
    ∃ k : ℤ, qSquareChainSubdivision r = k •
      cubeThreeSquareBoundary c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs := by
  let f := qThreeFaceSquare c u v w (Ne.symm huv.ne)
    (Ne.symm (hvw.trans huv).ne) (Ne.symm hvw.ne) hs
  let z := qThreeOrderedCoordinates c u v w (Ne.symm huv.ne)
    (Ne.symm (hvw.trans huv).ne) (Ne.symm hvw.ne) hs r
  have hrecon : Finsupp.lmapDomain ℤ ℤ f z = r :=
    qThreeOrderedCoordinates_reconstruct c u v w (Ne.symm huv.ne)
      (Ne.symm (hvw.trans huv).ne) (Ne.symm hvw.ne) hs r hr
  have hz : qSquareCubicalBoundary (Finsupp.lmapDomain ℤ ℤ f z) = 0 := by
    rwa [hrecon]
  have hcoeff := qThreeFace_cycle_coefficients c u v w huv hvw hs z hz
  have he : z = z (0, 0) • threeOrientedFaces := by
    ext i
    rw [Finsupp.smul_apply, threeOrientedFaces_apply, hcoeff]
    rfl
  refine ⟨z (0, 0), ?_⟩
  conv_lhs => rw [← hrecon, he, map_smul, map_smul]
  exact congrArg (fun x => z (0, 0) • x) (qThreeOrientedFaces_subdivision c u v w huv hvw hs)

end

section
variable {A : CommRel V}

/-! Top-cube isolation of actual strict tetrahedron boundaries in cube dimension three. -/

theorem strictTetBoundary_filter_off_top c t
    (hm : t.1.2.2.1 ≠ c) (ht : t.1.2.2.2 ≠ c) :
    (strictOrdTetBoundary t).filter
      fun s : (strictOrderCx (QCube A)).F => s.1.2.2 = c = 0 := by
  simp_all [strictOrdTetBoundary]

theorem strictOrdBoundary3_single_filter_off_top c
    t (hm : t.1.2.2.1 ≠ c) (ht : t.1.2.2.2 ≠ c) n :
    (strictOrdBoundary3 (Finsupp.single t n)).filter
      fun s : (strictOrderCx (QCube A)).F => s.1.2.2 = c = 0 := by
  simp_all [strictOrdBoundary3, Finsupp.filter_smul, strictTetBoundary_filter_off_top]

/-- In dimension at most three, only tetrahedra topped by this cube contribute to its
internal triangle boundary. -/
theorem qCube_boundary3_filter_top c (hc : c.spx.card = 3)
    y
    (hy : ∀ t ∈ y.support, t.1.2.2.2.spx.card ≤ 3) :
    (strictOrdBoundary3 y).filter
      fun s : (strictOrderCx (QCube A)).F => s.1.2.2 = c =
    (strictOrdBoundary3 (y.filter fun t => t.1.2.2.2 = c)).filter
      fun s : (strictOrderCx (QCube A)).F => s.1.2.2 = c := by
  conv_lhs => erw [← y.sum_single]
  conv_rhs => erw [← y.sum_single]
  simp only [Finsupp.sum, map_sum, Finsupp.filter_sum]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases he : t.1.2.2.2 = c
  · erw [Finsupp.filter_single_of_pos (fun t : StrictOrdTet (QCube A) => t.1.2.2.2 = c) he]
  · erw [Finsupp.filter_single_of_neg (fun t : StrictOrdTet (QCube A) => t.1.2.2.2 = c) he,
      map_zero, Finsupp.filter_zero]
    have hm : t.1.2.2.1 ≠ c := by
      intro hm
      have hd := (qCube_tetrahedron_dimensions t (hy t ht)).2.2.1
      erw [hm, hc] at hd
      omega
    exact strictOrdBoundary3_single_filter_off_top c t hm he _

/-- A boundary supported in dimensions at most two has zero internal component at a three-cube. -/
theorem qCube_boundary3_internal_zero c (hc : c.spx.card = 3)
    y
    (hy : ∀ t ∈ y.support, t.1.2.2.2.spx.card ≤ 3)
    (hb : ∀ s ∈ (strictOrdBoundary3 y).support, s.1.2.2.spx.card ≤ 2) :
    (strictOrdBoundary3 (y.filter fun t => t.1.2.2.2 = c)).filter
      fun s : (strictOrderCx (QCube A)).F => s.1.2.2 = c = 0 := by
  erw [← qCube_boundary3_filter_top c hc y hy]
  apply (Finsupp.filter_eq_zero_iff ..).mpr
  intro s hs
  by_contra hsz
  have hd := hb s (Finsupp.mem_support_iff.mpr hsz)
  grind

/-- Every three-cube component of such a chain is a fan over a proved actual lower two-cycle. -/
theorem qCube_three_component_lower_cycle (c : QCube A) (hc : c.spx.card = 3)
    y
    (hy : ∀ t ∈ y.support, t.1.2.2.2.spx.card ≤ 3)
    (hb : ∀ s ∈ (strictOrdBoundary3 y).support, s.1.2.2.spx.card ≤ 2) :
    ∃ z : (strictOrderCx (Set.Iio c)).F →₀ ℤ,
      Comb.bdry2 (strictOrderCx (Set.Iio c)) z = 0 ∧
      strictTopConeTriangleChain Subtype.val (fun _ _ h => h) c
        (fun x : Set.Iio c => x.2) z = y.filter fun t => t.1.2.2.2 = c := by
  apply exists_strictLowerConeCycle
  · simp
  · exact qCube_boundary3_internal_zero c hc y hy hb

end

section
variable [LinearOrder V] {A : CommRel V}

/-! Recovered actual square cycles beneath each component of a strict three-boundary. -/

omit [LinearOrder V] in
theorem qCubeLowerChain_dimension (c : QCube A) (hc : c.spx.card = 3)
    z
    t (ht : t ∈ (chain2 (strictLowerIncl c) z).support) :
    t.1.2.2.spx.card ≤ 2 := by
  change t ∈ (Finsupp.mapDomain (strictLowerIncl c).onF z).support at ht
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
  change s.1.2.2.1.spx.card ≤ 2
  have hd := qCube_card_lt_of_lt s.1.2.2.2
  omega

/-- Recovered square coefficients of a lower-interval chain are supported on actual facets. -/
theorem qSquare_lower_coefficients_support c (hc : c.spx.card = 3)
    z (s : QSquare A)
    (hs : s ∈ (qSquareCycleCoefficients (chain2 (strictLowerIncl c) z)).support) :
    ∃ v ∈ c.spx, s.1 = qCubeFacet c v 0 ∨ s.1 = qCubeFacet c v 1 := by
  have hn := Finsupp.mem_support_iff.mp hs
  change (chain2 (strictLowerIncl c) z)
    (squareFlag s.1 (qSquareLeft s) (qSquareRight s) (qSquare_directions_ne s)
      (qSquare_free_directions s) (false, 0, false)) ≠ 0 at hn
  have hmem := Finsupp.mem_support_iff.mpr hn
  change _ ∈ (Finsupp.mapDomain (strictLowerIncl c).onF z).support at hmem
  obtain ⟨t, _, he⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
  have htop : t.1.2.2.1 = s.1 := by
    have h := congrArg (fun t : (strictOrderCx (QCube A)).F => t.1.2.2) he
    exact h
  have hlt := t.1.2.2.2
  erw [htop] at hlt
  exact exists_qCube_zero_or_one_facet s.1 c hlt.le (by erw [hc, s.2])

/-- The isolated three-cube boundary is the negative subdivision of an actual finite
square cycle supported on that cube's six coordinate facets. -/
theorem qCube_three_component_facet_boundary c (hc : c.spx.card = 3)
    y
    (hy : ∀ t ∈ y.support, t.1.2.2.2.spx.card ≤ 3)
    (hb : ∀ s ∈ (strictOrdBoundary3 y).support, s.1.2.2.spx.card ≤ 2) :
    ∃ r : QSquare A →₀ ℤ,
      qSquareFacetBoundary r = 0 ∧
      (∀ s ∈ r.support, ∃ v ∈ c.spx, s.1 = qCubeFacet c v 0 ∨ s.1 = qCubeFacet c v 1) ∧
      qSquareChainSubdivision r = -strictOrdBoundary3 (y.filter fun t => t.1.2.2.2 = c) := by
  obtain ⟨z, hz, hfan⟩ := qCube_three_component_lower_cycle c hc y hy hb
  have hcycle : Comb.bdry2 (strictOrderCx (QCube A)) (chain2 (strictLowerIncl c) z) = 0 := by
    erw [bdry2_chain2, hz, map_zero]
  refine ⟨qSquareCycleCoefficients (chain2 (strictLowerIncl c) z),
    qCube_twoCycle_coefficients_cycle _ (qCubeLowerChain_dimension c hc z) hcycle,
    qSquare_lower_coefficients_support c hc z, ?_⟩
  erw [qCube_twoCycle_reconstruction _ (qCubeLowerChain_dimension c hc z) hcycle,
    ← hfan, strictTopConeTriangleChain_boundary, hz, map_zero, zero_sub, neg_neg]
  rfl

/-! Recovery of the actual cubical boundary of an isolated strict three-cube component. -/

theorem qCube_three_component_boundary_scalar (c : QCube A) u v w
    huv (hvw : w < v) hs
    y
    (hy : ∀ t ∈ y.support, t.1.2.2.2.spx.card ≤ 3)
    (hb : ∀ s ∈ (strictOrdBoundary3 y).support, s.1.2.2.spx.card ≤ 2) :
    ∃ k : ℤ, strictOrdBoundary3 (y.filter fun t => t.1.2.2.2 = c) =
      k • cubeThreeSquareBoundary c u v w (Ne.symm huv.ne)
        (Ne.symm (hvw.trans huv).ne) (Ne.symm hvw.ne) hs := by
  obtain ⟨r, hcycle, hsupport, he⟩ := qCube_three_component_facet_boundary c
    (qCube_three_card c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
      (Ne.symm hvw.ne) hs) y hy hb
  have hr : ∀ s ∈ r.support, s.1 < c := by
    intro s hmem
    obtain ⟨a, ha, h0 | h1⟩ := hsupport s hmem
    · rw [h0]
      exact qCubeFacet_lt c a 0 ha
    · rw [h1]
      exact qCubeFacet_lt c a 1 ha
  obtain ⟨k, hk⟩ := qThreeFacetCycle_subdivision c u v w huv hvw hs r hr
    ((qSquareCubicalBoundary_zero_iff r).mpr hcycle)
  refine ⟨-k, ?_⟩
  have hn := congrArg Neg.neg (he.symm.trans hk)
  simpa only [neg_neg, neg_smul] using hn

/-! Actual three-cube cells and their canonical decreasing boundary frames. -/

abbrev QThreeCube (A : CommRel V) := {c : QCube A // c.spx.card = 3}

def qThreeFrame (c : QThreeCube A) :
    {p : V × V × V // p.2.1 < p.1 ∧ p.2.2 < p.2.1 ∧ c.1.spx = {p.1, p.2.1, p.2.2}} := by
  apply Classical.choice
  obtain ⟨u, v, w, huv, hvw, hs⟩ := qCube_three_ordered_frame c.1 c.2
  exact ⟨⟨(u, v, w), huv, hvw, hs⟩⟩

def qThreeUpper (c : QThreeCube A) := (qThreeFrame c).1.1

def qThreeMiddle (c : QThreeCube A) := (qThreeFrame c).1.2.1

def qThreeLower (c : QThreeCube A) := (qThreeFrame c).1.2.2

theorem qThree_middle_lt_upper (c : QThreeCube A) : qThreeMiddle c < qThreeUpper c :=
  (qThreeFrame c).2.1

theorem qThree_lower_lt_middle (c : QThreeCube A) : qThreeLower c < qThreeMiddle c :=
  (qThreeFrame c).2.2.1

theorem qThree_free_directions (c : QThreeCube A) :
    c.1.spx = {qThreeUpper c, qThreeMiddle c, qThreeLower c} := (qThreeFrame c).2.2.2

def qThreeCubeBoundary (c : QThreeCube A) :=
  cubeThreeSquareBoundary c.1 (qThreeUpper c) (qThreeMiddle c) (qThreeLower c)
    (Ne.symm (qThree_middle_lt_upper c).ne)
    (Ne.symm ((qThree_lower_lt_middle c).trans (qThree_middle_lt_upper c)).ne)
    (Ne.symm (qThree_lower_lt_middle c).ne) (qThree_free_directions c)

def qThreeChainBoundary : (QThreeCube A →₀ ℤ) →ₗ[ℤ]
    ((strictOrderCx (QCube A)).F →₀ ℤ) :=
  Finsupp.linearCombination ℤ qThreeCubeBoundary

theorem qThreeCube_component_boundary (c : QThreeCube A)
    y
    (hy : ∀ t ∈ y.support, t.1.2.2.2.spx.card ≤ 3)
    (hb : ∀ s ∈ (strictOrdBoundary3 y).support, s.1.2.2.spx.card ≤ 2) :
    ∃ k : ℤ, strictOrdBoundary3 (y.filter fun t => t.1.2.2.2 = c.1) =
      k • qThreeCubeBoundary c :=
  qCube_three_component_boundary_scalar c.1 _ _ _ (qThree_middle_lt_upper c)
    (qThree_lower_lt_middle c) (qThree_free_directions c) y hy hb

end

section
variable [Fintype V]

section
variable {A : CommRel V}

/-! Fixed coordinate facets and the actual quotient-cube coefficient boundary. -/

theorem qCubeToCoordinate_injective : Function.Injective (qCubeToCoordinate (A := A)) := by
  intro c d h
  apply qCubeCoordinateEquiv.injective
  exact Subtype.ext h

omit [Fintype V] in
/-- Freeing the fixed coordinate of an actual facet recovers its actual cube. -/
theorem qCubeFacet_coordinate_free (c : QCube A) v (hv : v ∈ c.spx)
    s :
    Function.update (qCubeToCoordinate (qCubeFacet c v s)) v CubeCoord.free =
      qCubeToCoordinate c := by
  funext x
  by_cases hx : x = v <;> simp_all [qCubeToCoordinate, qCubeFacet]

/-- A nonfree coordinate that frees to a given cube lies in that cube's free set. -/
theorem coordinate_update_free_mem g (c : QCube A) v
    (he : Function.update g v CubeCoord.free = qCubeToCoordinate c) : v ∈ c.spx := by
  have hval := congrFun he v
  have hfree : qCubeToCoordinate c v = CubeCoord.free := by simpa using hval.symm
  exact (freeSet_qCubeToCoordinate c) ▸ mem_freeSet.mpr hfree

omit [Fintype V] in
/-- Every nonfree coordinate cube that frees to an actual cube is its actual fixed facet. -/
theorem coordinate_update_free_facet g (c : QCube A) v
    (hv : g v ≠ CubeCoord.free)
    (he : Function.update g v CubeCoord.free = qCubeToCoordinate c) :
    ∃ s : ZMod 2, g = qCubeToCoordinate (qCubeFacet c v s) := by
  have hother x (hx : x ≠ v) : g x = qCubeToCoordinate c x := by
    have h := congrFun he x
    simp_all
  cases hgv : g v with
  | free => simp_all
  | pos =>
      refine ⟨0, ?_⟩
      rw [qCubeFacet_coordinate_zero]
      grind
  | neg =>
      refine ⟨1, ?_⟩
      rw [qCubeFacet_coordinate_one]
      grind

variable [LinearOrder V]

/-- The coefficient of any actual fixed facet in the collapse's cubical boundary is
exactly its coordinate incidence. -/
theorem cubeBdry_actual_facet (c : QCube A) v (hv : v ∈ c.spx) s :
    cubeBdry (qCubeToCoordinate c) (Sum.inl (qCubeToCoordinate (qCubeFacet c v s))) =
      incid (qCubeToCoordinate (qCubeFacet c v s)) v := by
  let g := qCubeToCoordinate (qCubeFacet c v s)
  have hfixed : g v ≠ CubeCoord.free := by
    by_cases hs : s = 0 <;> simp [g, qCubeToCoordinate, qCubeFacet, hs]
  have hmem : v ∈ Finset.univ.filter fun x => g x ≠ CubeCoord.free := by simp [hfixed]
  have he := qCubeFacet_coordinate_free c v hv s
  rw [cubeBdry_inl, Finset.sum_eq_single]
  · rw [he, if_pos rfl, mul_one]
  · intro k hk hkv
    have hkfixed := (Finset.mem_filter.mp hk).2
    rw [if_neg, mul_zero]
    intro hkfree
    exact hkv (update_free_injective hkfixed (hkfree.trans he.symm))
  · intro hnot
    exact False.elim (hnot hmem)

/-- The collapse's ordinary cubical boundary has no coefficient outside actual facets. -/
theorem cubeBdry_zero_off_actual_facets (c : QCube A) g
    (hg : ∀ v ∈ c.spx, ∀ s : ZMod 2, g ≠ qCubeToCoordinate (qCubeFacet c v s)) :
    cubeBdry (qCubeToCoordinate c) (Sum.inl g) = 0 := by
  rw [cubeBdry_inl]
  apply Finset.sum_eq_zero
  intro v hv
  rw [if_neg, mul_zero]
  intro he
  obtain ⟨s, hs⟩ := coordinate_update_free_facet g c v (Finset.mem_filter.mp hv).2 he
  exact hg v (coordinate_update_free_mem g c v he) s hs

end

section
variable [LinearOrder V] {A : CommRel V}

/-! Finite coordinate facet chains realize the collapse's ordinary cubical boundary. -/

def qCubeCoordinateFacetChain (c : QCube A) :=
  ∑ i : {v : V // v ∈ c.spx} × ZMod 2,
    Finsupp.single (qCubeToCoordinate (qCubeFacetIndex c i))
      (incid (qCubeToCoordinate (qCubeFacetIndex c i)) i.1.1)

/-- Every coefficient of the genuine finite coordinate facet chain is the ordinary
cubical boundary coefficient used by the truncated collapse. -/
theorem qCubeCoordinateFacetChain_apply (c : QCube A) g :
    qCubeCoordinateFacetChain c g = cubeBdry (qCubeToCoordinate c) (Sum.inl g) := by
  have hinj :=
    qCubeToCoordinate_injective.comp (qCubeFacetIndex_injective c)
  simp only [qCubeCoordinateFacetChain, Finsupp.finset_sum_apply]
  by_cases hg : ∃ i : {v : V // v ∈ c.spx} × ZMod 2,
      qCubeToCoordinate (qCubeFacetIndex c i) = g
  · obtain ⟨i, rfl⟩ := hg
    rw [Finset.sum_eq_single i]
    · simp only [Finsupp.single_eq_same]
      exact (cubeBdry_actual_facet c i.1.1 i.1.2 i.2).symm
    · intro j _ hji
      have hne : qCubeToCoordinate (qCubeFacetIndex c j) ≠
          qCubeToCoordinate (qCubeFacetIndex c i) := fun h => hji (hinj h)
      simp [hne]
    · simp
  · have hzero : cubeBdry (qCubeToCoordinate c) (Sum.inl g) = 0 := by
      apply cubeBdry_zero_off_actual_facets
      intro v hv s he
      exact hg ⟨(⟨v, hv⟩, s), he.symm⟩
    rw [hzero]
    apply Finset.sum_eq_zero
    intro i _
    have hne : qCubeToCoordinate (qCubeFacetIndex c i) ≠ g := fun h => hg ⟨i, h⟩
    simp [hne]

end

section
variable {A : CommRel V}

/-! Genuine finite truncated cube boundaries, including their cut-face coefficients. -/

theorem qCube_coordinate_pos_iff (c : QCube A) σ :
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
  · rintro ⟨rfl, hsgn⟩
    exact (qCubeToCoordinate_sgn_zero c hsgn).symm

variable [LinearOrder V]

def qCubeTruncatedCoordinateBoundary (c : QCube A) :=
  Finsupp.lmapDomain ℤ ℤ Sum.inl (qCubeCoordinateFacetChain c) +
    if c.sgn = 0 then Finsupp.single (Sum.inr c.spx) (cutSign c.spx) else 0

/-- Every ordinary and cut-face coefficient of the genuine finite truncated boundary
is exactly the boundary used by the collapse. -/
theorem qCubeTruncatedCoordinateBoundary_apply (c : QCube A) f :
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
        Finsupp.mapDomain_notin_range _ _ (by simp)
      simp only [qCubeTruncatedCoordinateBoundary, Finsupp.add_apply,
        Finsupp.lmapDomain_apply, hmap, zero_add, cubeBdry_inr, qCube_coordinate_pos_iff]
      by_cases hsgn : c.sgn = 0
      · aesop
      · simp [hsgn]

/-- For a three-cube the extra cut face has coefficient minus one precisely at the
positive corner, and is absent for every other sign pattern. -/
theorem qThreeCubeTruncatedCoordinateBoundary (c : QThreeCube A) :
    qCubeTruncatedCoordinateBoundary c.1 =
      Finsupp.lmapDomain ℤ ℤ Sum.inl (qCubeCoordinateFacetChain c.1) -
        if c.1.sgn = 0 then Finsupp.single (Sum.inr c.1.spx) 1 else 0 := by
  simp only [qCubeTruncatedCoordinateBoundary, cutSign, c.2]
  by_cases hsgn : c.1.sgn = 0 <;> simp [hsgn, sub_eq_add_neg]

def qThreeTruncatedCoordinateBoundary :=
  Finsupp.linearCombination ℤ fun c : QThreeCube A => qCubeTruncatedCoordinateBoundary c.1

def qThreeCutFaceChain : (QThreeCube A →₀ ℤ) →ₗ[ℤ] (Finset V →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun c : QThreeCube A =>
    if c.1.sgn = 0 then Finsupp.single c.1.spx 1 else 0

/-- The finite truncated three-boundary is its proved ordinary coordinate boundary
minus the finite chain of positive-corner cut faces. -/
theorem qThreeTruncatedCoordinateBoundary_split r :
    qThreeTruncatedCoordinateBoundary r =
      Finsupp.lmapDomain ℤ ℤ Sum.inl
        (Finsupp.linearCombination ℤ (fun c : QThreeCube A => qCubeCoordinateFacetChain c.1) r) -
      Finsupp.lmapDomain ℤ ℤ Sum.inr (qThreeCutFaceChain r) := by
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add r s hr hs =>
      simp only [map_add, hr, hs]
      abel
  | single c n =>
      rw [qThreeTruncatedCoordinateBoundary, Finsupp.linearCombination_single,
        qThreeCubeTruncatedCoordinateBoundary, smul_sub,
        Finsupp.linearCombination_single, map_smul,
        qThreeCutFaceChain, Finsupp.linearCombination_single, map_smul]
      by_cases hsgn : c.1.sgn = 0 <;> simp_all

end

section
variable [LinearOrder V] {A : CommRel V}

/-! Actual finite three-cube coefficients, ordinary boundary and positive cut coefficients. -/

def qThreeCoordinateChain :=
  Finsupp.lmapDomain ℤ ℤ fun c : QThreeCube A => qCubeToCoordinate c.1

omit [LinearOrder V] in
theorem qThreeCutFaceChain_apply (r : QThreeCube A →₀ ℤ) σ :
    qThreeCutFaceChain r σ = qThreeCoordinateChain r (posCube σ) := by
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add r s hr hs => simp_all
  | single c n =>
      rw [qThreeCutFaceChain, Finsupp.linearCombination_single]
      simp only [qThreeCoordinateChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      by_cases hsgn : c.1.sgn = 0
      · simp [hsgn, Finsupp.single_apply, qCube_coordinate_pos_iff, eq_comm]
      · simp [hsgn, qCube_coordinate_pos_iff]

/-- The finite coordinate three-chain has precisely the ordinary boundary supplied by
its actual six-facet chains. -/
theorem qThreeCoordinateChain_boundary r g :
    bdry (qThreeCoordinateChain r) g =
      Finsupp.linearCombination ℤ
        (fun c : QThreeCube A => qCubeCoordinateFacetChain c.1) r g := by
  induction r using Finsupp.induction_linear with
  | zero => simp [bdry]
  | add r s hr hs =>
      simp only [map_add, Finsupp.add_apply]
      rw [← hr, ← hs]
      simp only [bdry, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
  | single c n =>
      rw [Finsupp.linearCombination_single, Finsupp.smul_apply,
        qCubeCoordinateFacetChain_apply]
      simp only [qThreeCoordinateChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        bdry, cubeBdry_inl, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases he : Function.update g j CubeCoord.free = qCubeToCoordinate c.1
      · simp [he, mul_comm]
      · simp [he]

/-- Vanishing of ordinary positive-square boundary coefficients makes the actual cut
coefficient chain a simplicial cycle. -/
theorem qThreeCutFaceChain_cycle r
    (hpos : ∀ σ : Finset V,
      Finsupp.linearCombination ℤ
        (fun c : QThreeCube A => qCubeCoordinateFacetChain c.1) r (posCube σ) = 0) :
    simpBdry (qThreeCutFaceChain r) = 0 := by
  funext σ
  have he := qThreeCoordinateChain_boundary r (posCube σ)
  simp_all [hpos, bdry_posCube, simpBdry, qThreeCutFaceChain_apply]

omit [LinearOrder V] in
/-- Nonzero cut coefficients occur only on actual three-vertex simplices. -/
theorem qThreeCutFaceChain_support (r : QThreeCube A →₀ ℤ) σ
    (hσ : qThreeCutFaceChain r σ ≠ 0) : σ.card = 3 ∧ IsSimplex A σ := by
  rw [qThreeCutFaceChain_apply] at hσ
  have hmem := Finsupp.mem_support_iff.mpr hσ
  change posCube σ ∈
    (Finsupp.mapDomain (fun c : QThreeCube A => qCubeToCoordinate c.1) r).support at hmem
  obtain ⟨c, _, he⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
  have hs : c.1.spx = σ := by
    have h := congrArg freeSet he
    simpa using h
  rw [← hs]
  exact ⟨c.2, c.1.isSimplex⟩

end

/-! Ordinary positive boundary coefficients detect the simplicial cut cycle. -/

variable {A : CommRel V} in
/-- Coordinate transport preserves vanishing of all positive square coefficients. -/
theorem qSquareCoordinate_positive_zero r
    (hr : ∀ c : QSquare A, c.1.sgn = 0 → r c = 0) σ :
    Finsupp.lmapDomain ℤ ℤ (fun c : QSquare A => qCubeToCoordinate c.1) r (posCube σ) = 0 := by
  let f : QSquare A → Cube V := fun c => qCubeToCoordinate c.1
  have hinj : Function.Injective f := fun c d he => Subtype.ext (qCubeToCoordinate_injective he)
  change Finsupp.mapDomain f r (posCube σ) = 0
  by_cases hσ : posCube σ ∈ Set.range f
  · obtain ⟨c, hc⟩ := hσ
    rw [← hc, Finsupp.mapDomain_apply_of_injective hinj]
    exact hr c ((qCube_coordinate_pos_iff c.1 σ).mp hc.symm).2
  · exact Finsupp.mapDomain_notin_range _ _ hσ

variable [LinearOrder V] {A : CommRel V}

/-! The actual finite truncated three-boundaries are killed by their geometric collapse. -/

theorem qThreeTruncatedCoordinateBoundary_apply (r : QThreeCube A →₀ ℤ)
    f :
    qThreeTruncatedCoordinateBoundary r f =
      ∑ c ∈ r.support, r c * cubeBdry (qCubeToCoordinate c.1) f := by
  simp [qThreeTruncatedCoordinateBoundary, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finset_sum_apply, qCubeTruncatedCoordinateBoundary_apply]

/-- A geometric chain collapse kills every genuine finite truncated boundary whose
three-cubes occur in the actual collapse sequence. -/
theorem qThreeTruncatedBoundary_collapse_zero
    lp
    (hlp : CollapseChain.IsChainCollapse cubeBdry lp)
    (r : QThreeCube A →₀ ℤ)
    (hr : ∀ c ∈ r.support, ∃ f, (qCubeToCoordinate c.1, f) ∈ lp) :
    CollapseChain.cmap cubeBdry lp
      (qThreeTruncatedCoordinateBoundary r) = 0 := by
  let L : ((Cube V ⊕ Finset V) → ℤ) →+ ((Cube V ⊕ Finset V) → ℤ) :=
    { toFun := CollapseChain.cmap cubeBdry lp
      map_zero' := CollapseChain.cmap_zero lp
      map_add' := CollapseChain.cmap_add lp }
  have he : (qThreeTruncatedCoordinateBoundary r) =
      ∑ c ∈ r.support, (fun f => r c * cubeBdry (qCubeToCoordinate c.1) f) := by
    funext f
    simp only [Finset.sum_apply, qThreeTruncatedCoordinateBoundary_apply]
  change L (qThreeTruncatedCoordinateBoundary r) = 0
  rw [he, map_sum]
  apply Finset.sum_eq_zero
  intro c hc
  obtain ⟨f, hf⟩ := hr c hc
  change CollapseChain.cmap cubeBdry lp
    (fun g => r c * cubeBdry (qCubeToCoordinate c.1) g) = 0
  rw [CollapseChain.cmap_leftMul,
    CollapseChain.cmap_bdry_eq_zero hlp (qCubeToCoordinate c.1, f) hf]
  funext g
  simp

end

/-! Exact finite decomposition of a strict three-chain by its actual top cubes. -/

variable {A : CommRel V} in
theorem strictThreeChain_top_partition (y : StrictOrdTet (QCube A) →₀ ℤ) :
    y = ∑ c ∈ y.support.image fun t => t.1.2.2.2,
      y.filter fun t => t.1.2.2.2 = c := by
  ext t
  simp only [Finsupp.finset_sum_apply]
  by_cases ht : y t = 0
  · simp [Finsupp.filter_apply, ht]
  · rw [Finset.sum_eq_single t.1.2.2.2]
    · simp
    · intro c _ hne
      simp [Ne.symm hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_image.mpr
        ⟨t, Finsupp.mem_support_iff.mpr ht, rfl⟩))

variable [LinearOrder V] {A : CommRel V}

/-! Finite cubical recovery of actual strict three-boundaries in dimension three. -/

theorem qCube_three_boundary_reconstruction y
    (hy : ∀ t ∈ y.support, t.1.2.2.2.spx.card ≤ 3)
    (hb : ∀ s ∈ (strictOrdBoundary3 y).support, s.1.2.2.spx.card ≤ 2) :
    ∃ r : QThreeCube A →₀ ℤ, qThreeChainBoundary r = strictOrdBoundary3 y := by
  let S := y.support.image fun t => t.1.2.2.2
  have hc c (hmem : c ∈ S) : c.spx.card = 3 := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hmem
    exact (qCube_tetrahedron_dimensions t (hy t ht)).2.2.2
  let C : {c : QCube A // c ∈ S} → QThreeCube A := fun c => ⟨c.1, hc c.1 c.2⟩
  have hex a := qThreeCube_component_boundary (C a) y hy hb
  choose k hk using hex
  refine ⟨∑ a ∈ S.attach, Finsupp.single (C a) (k a), ?_⟩
  rw [map_sum]
  simp only [qThreeChainBoundary, Finsupp.linearCombination_single]
  have hp : strictOrdBoundary3 y = ∑ c ∈ S,
      strictOrdBoundary3 (y.filter fun t => t.1.2.2.2 = c) := by
    conv_lhs => rw [strictThreeChain_top_partition y]
    rw [map_sum]
  rw [hp, ← Finset.sum_attach S fun c =>
    strictOrdBoundary3 (y.filter fun t => t.1.2.2.2 = c)]
  apply Finset.sum_congr rfl
  intro a _
  exact (hk a).symm

/-! Actual cubical three-to-two boundary and its finite strict subdivision dictionary. -/

def qThreeCubicalFaceBoundary (c : QThreeCube A) :=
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
  induction r using Finsupp.induction_linear <;> simp_all [qThreeCubicalBoundary, qThreeCubicalFaceBoundary_subdivision, qThreeChainBoundary]

/-- Every strict three-boundary with the stated actual dimension bounds is the subdivision
of an actual finite cubical three-boundary, and coefficient recovery gives that boundary. -/
theorem qCube_three_cubical_boundary_reconstruction y
    (hy : ∀ t ∈ y.support, t.1.2.2.2.spx.card ≤ 3)
    (hb : ∀ s ∈ (strictOrdBoundary3 y).support, s.1.2.2.spx.card ≤ 2) :
    ∃ r : QThreeCube A →₀ ℤ,
      qSquareChainSubdivision (qThreeCubicalBoundary r) = strictOrdBoundary3 y ∧
      qSquareCycleCoefficients (strictOrdBoundary3 y) = qThreeCubicalBoundary r := by
  obtain ⟨r, hr⟩ := qCube_three_boundary_reconstruction y hy hb
  have he := (qThreeCubicalBoundary_subdivision r).trans hr
  grind [qSquare_coefficients_subdivision]

end FiniteChains.Davis
