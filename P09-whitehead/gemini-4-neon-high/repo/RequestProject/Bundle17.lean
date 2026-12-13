module

public import RequestProject.Bundle16
public import RequestProject.Bundle13
public import RequestProject.Bundle10
public import RequestProject.Bundle11
public import RequestProject.Bundle12
public import RequestProject.Bundle05
public import RequestProject.Bundle02
public import RequestProject.Bundle01

@[expose] public section
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u

/-! The actual oriented edge cycle of a two-dimensional quotient cube. -/

namespace FiniteChains.Davis
open RACG Comb
variable {V : Type} [DecidableEq V] {A : CommRel V}

theorem squareFacet_v_spx (c : QCube A) {v w : V} (hne : v ≠ w)
    (hs : c.spx = {v, w}) (s : ZMod 2) : (qCubeFacet c w s).spx = {v} := by
  ext x
  simp [qCubeFacet, hs, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  grind

theorem squareFacet_w_spx (c : QCube A) {v w : V} (hne : v ≠ w)
    (hs : c.spx = {v, w}) (s : ZMod 2) : (qCubeFacet c v s).spx = {w} := by
  simp [qCubeFacet, hs, hne]

/-- The oriented cubical boundary in the direction frame `(v, w)`.
For `w < v`, this agrees with the coordinate incidence convention in `MomentAngle`. -/
def cubeSquareEdgeBoundary (c : QCube A) (v w : V) (hne : v ≠ w)
    (hs : c.spx = {v, w}) : (strictOrderCx (QCube A)).E →₀ ℤ :=
  oneCubeSubdivision (qCubeFacet c w 0) v (squareFacet_v_spx c hne hs 0) -
  oneCubeSubdivision (qCubeFacet c w 1) v (squareFacet_v_spx c hne hs 1) -
  oneCubeSubdivision (qCubeFacet c v 0) w (squareFacet_w_spx c hne hs 0) +
  oneCubeSubdivision (qCubeFacet c v 1) w (squareFacet_w_spx c hne hs 1)

/-- Every actual oriented subdivided square boundary is a strict cellular edge cycle. -/
theorem cubeSquareEdgeBoundary_cycle (c : QCube A) (v w : V) (hne : v ≠ w)
    (hs : c.spx = {v, w}) :
    Comb.bdry1 (strictOrderCx (QCube A)) (cubeSquareEdgeBoundary c v w hne hs) = 0 := by
  rw [cubeSquareEdgeBoundary, map_add, map_sub, map_sub,
    oneCubeSubdivision_facet_boundary, oneCubeSubdivision_facet_boundary,
    oneCubeSubdivision_facet_boundary, oneCubeSubdivision_facet_boundary]
  rw [qCubeFacet_comm c (Ne.symm hne) 0 0, qCubeFacet_comm c (Ne.symm hne) 0 1,
    qCubeFacet_comm c (Ne.symm hne) 1 0, qCubeFacet_comm c (Ne.symm hne) 1 1]
  abel


/-! Top-cube isolation of actual strict tetrahedron boundaries in cube dimension three. -/


theorem strictTetBoundary_filter_off_top c t
    (hm : t.1.2.2.1 ≠ c) (ht : t.1.2.2.2 ≠ c) :
    (strictOrdTetBoundary t).filter
      (fun s : (strictOrderCx (QCube A)).F => s.1.2.2 = c) = 0 := by simp_all [strictOrdTetBoundary, Finsupp.filter_sub, Finsupp.filter_add]

theorem strictOrdBoundary3_single_filter_off_top c
    t (hm : t.1.2.2.1 ≠ c) (ht : t.1.2.2.2 ≠ c) n :
    (strictOrdBoundary3 (Finsupp.single t n)).filter
      (fun s : (strictOrderCx (QCube A)).F => s.1.2.2 = c) = 0 := by
  rw [strictOrdBoundary3, Finsupp.linearCombination_single, Finsupp.filter_smul,
    strictTetBoundary_filter_off_top c t hm ht, smul_zero]

/-- In dimension at most three, only tetrahedra topped by this cube contribute to its
internal triangle boundary. -/
theorem qCube_boundary3_filter_top c (hc : c.spx.card = 3)
    y
    (hy : ∀ t ∈ y.support, t.1.2.2.2.spx.card ≤ 3) :
    (strictOrdBoundary3 y).filter
      (fun s : (strictOrderCx (QCube A)).F => s.1.2.2 = c) =
    (strictOrdBoundary3 (y.filter (fun t => t.1.2.2.2 = c))).filter
      (fun s : (strictOrderCx (QCube A)).F => s.1.2.2 = c) := by
  conv_lhs => rw [← y.sum_single]
  conv_rhs => rw [← y.sum_single]
  simp [Finsupp.sum, map_sum, Finsupp.filter_sum]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases he : t.1.2.2.2 = c
  · simp_all
  · rw [Finsupp.filter_single_of_neg (fun t : StrictOrdTet (QCube A) => t.1.2.2.2 = c) he,
      map_zero, Finsupp.filter_zero]
    have hm : t.1.2.2.1 ≠ c := by grind [qCube_tetrahedron_dimensions]
    exact strictOrdBoundary3_single_filter_off_top c t hm he _

/-- A boundary supported in dimensions at most two has zero internal component at a three-cube. -/
theorem qCube_boundary3_internal_zero c (hc : c.spx.card = 3)
    y
    (hy : ∀ t ∈ y.support, t.1.2.2.2.spx.card ≤ 3)
    (hb : ∀ s ∈ (strictOrdBoundary3 y).support, s.1.2.2.spx.card ≤ 2) :
    (strictOrdBoundary3 (y.filter (fun t => t.1.2.2.2 = c))).filter
      (fun s : (strictOrderCx (QCube A)).F => s.1.2.2 = c) = 0 := by
  rw [← qCube_boundary3_filter_top c hc y hy]
  apply (Finsupp.filter_eq_zero_iff _ _).mpr
  intro s hs
  by_contra hsz
  have hd := hb s (Finsupp.mem_support_iff.mpr hsz)
  simp_all

/-- Every three-cube component of such a chain is a fan over a proved actual lower two-cycle. -/
theorem qCube_three_component_lower_cycle c (hc : c.spx.card = 3)
    (y : StrictOrdTet (QCube A) →₀ ℤ)
    (hy : ∀ t ∈ y.support, t.1.2.2.2.spx.card ≤ 3)
    (hb : ∀ s ∈ (strictOrdBoundary3 y).support, s.1.2.2.spx.card ≤ 2) :
    ∃ z : (strictOrderCx (Set.Iio c)).F →₀ ℤ,
      Comb.bdry2 (strictOrderCx (Set.Iio c)) z = 0 ∧
      strictTopConeTriangleChain Subtype.val (fun _ _ h => h) c
        (fun x : Set.Iio c => x.2) z = y.filter (fun t => t.1.2.2.2 = c) := by
  apply exists_strictLowerConeCycle
  · simp
  · simp_all [qCube_boundary3_internal_zero]

end FiniteChains.Davis

/-! Relative coefficient propagation in actual covers of the polygon surface. -/

namespace FiniteChains.Comb
open ASC
variable {P Q : Type} [PartialOrder P] [PartialOrder Q]
  {f : P → Q} (hf : IsPosetCover f)

theorem cover_lt_of_image {a b} (hab : a ≤ b) (h : f a < f b) : a < b :=
  lt_of_le_of_ne hab (fun he => h.ne (congrArg f he))

/-- All local surface incidences lift through a genuine poset cover. -/
def coveredSurfaceRank (S : SurfaceRank Q) : SurfaceRank P where
  rk a := S.rk (f a)
  rk_lt_of_lt h := S.rk_lt_of_lt (hf.strictMono h)
  rk_le_two a := S.rk_le_two (f a)
  two_vertices e he := by
    obtain ⟨a, b, hab, ha, hb, hall⟩ := S.two_vertices (f e) he
    obtain ⟨a', ⟨ha'e, hfa⟩, _⟩ := hf.down e a ha.le
    obtain ⟨b', ⟨hb'e, hfb⟩, _⟩ := hf.down e b hb.le
    refine ⟨a', b', fun h => hab (by grind), cover_lt_of_image ha'e (hfa.symm ▸ ha),
      cover_lt_of_image hb'e (hfb.symm ▸ hb), fun z hz => (hall (f z) (hf.strictMono hz)).imp
        (fun h => hf.down_inj hz.le ha'e (h.trans hfa.symm)) (fun h => hf.down_inj hz.le hb'e (h.trans hfb.symm))⟩
  two_faces e he := by
    obtain ⟨a, b, hab, ha, hb, hall⟩ := S.two_faces (f e) he
    obtain ⟨a', ⟨hea', hfa⟩, _⟩ := hf.up e a ha.le
    obtain ⟨b', ⟨heb', hfb⟩, _⟩ := hf.up e b hb.le
    refine ⟨a', b', fun h => hab (by grind), cover_lt_of_image hea' (hfa.symm ▸ ha),
      cover_lt_of_image heb' (hfb.symm ▸ hb), fun z hz => (hall (f z) (hf.strictMono hz)).imp
        (fun h => hf.up_inj hz.le hea' (h.trans hfa.symm)) (fun h => hf.up_inj hz.le heb' (h.trans hfb.symm))⟩
  two_edges v t hv ht hvt := by
    obtain ⟨a, b, hab, ha, hb, hall⟩ := S.two_edges (f v) (f t) hv ht (hf.strictMono hvt)
    obtain ⟨a', hva', ha't, hfa⟩ := hf.exists_interval_lift hvt.le a ha.1.le ha.2.le
    obtain ⟨b', hvb', hb't, hfb⟩ := hf.exists_interval_lift hvt.le b hb.1.le hb.2.le
    refine ⟨a', b', fun h => hab (by grind), ⟨cover_lt_of_image hva' (hfa.symm ▸ ha.1), cover_lt_of_image ha't (hfa.symm ▸ ha.2)⟩,
      ⟨cover_lt_of_image hvb' (hfb.symm ▸ hb.1), cover_lt_of_image hb't (hfb.symm ▸ hb.2)⟩,
      fun z hz => (hall (f z) ⟨hf.strictMono hz.1, hf.strictMono hz.2⟩).imp
        (fun h => hf.up_inj hz.1.le hva' (h.trans hfa.symm)) (fun h => hf.up_inj hz.1.le hvb' (h.trans hfb.symm))⟩
  exists_face x := by
    obtain ⟨t, ht, hxt⟩ := S.exists_face (f x)
    obtain ⟨t', ⟨hxt', hft⟩, _⟩ := hf.up x t hxt
    exact ⟨t', hft.symm ▸ ht, hxt'⟩
  exists_vertex t ht := by
    obtain ⟨v, hv, hvt⟩ := S.exists_vertex (f t) ht
    obtain ⟨v', ⟨hv't, hfv⟩, _⟩ := hf.down t v hvt.le
    exact ⟨v', hfv.symm ▸ hv, cover_lt_of_image hv't (hfv.symm ▸ hvt)⟩

/-- Triangular face geometry is preserved in every actual lifted face. -/
theorem coveredSurfaceRank_faceEdges S (hfe : FaceEdges S) :
    FaceEdges (coveredSurfaceRank hf S) := by
  intro v w t hv hw ht hvt hwt hvw
  have hne := fun he => hvw (hf.down_inj hvt.le hwt.le he)
  obtain ⟨e, hve, hwe, het⟩ := hfe (f v) (f w) (f t) hv hw ht
    (hf.strictMono hvt) (hf.strictMono hwt) hne
  obtain ⟨e', hve', he't, hfe'⟩ := hf.exists_interval_lift hvt.le e hve.le het.le
  have hwe' := hf.le_of_le_below hwt.le he't (hfe'.symm ▸ hwe.le)
  exact ⟨e', cover_lt_of_image hve' (hfe'.symm ▸ hve),
    cover_lt_of_image hwe' (hfe'.symm ▸ hwe),
    cover_lt_of_image he't (hfe'.symm ▸ het)⟩

section Coefficients
variable (S : SurfaceRank P)
include S

theorem triangle_rank (r : StrictOrdTri P) :
    S.rk r.1.1 = 0 ∧ S.rk r.1.2.1 = 1 ∧ S.rk r.1.2.2 = 2 :=
  S.rk_flag r.2.1 r.2.2

/-- At a fixed edge/face incidence the only boundary contributions are the
two actual flags formed with the edge's endpoints. -/
theorem surfaceBoundary_vertex_pair {a b e t}
    (hae : a < e) (hbe : b < e) (het : e < t) (hab : a ≠ b)
    (hall : ∀ x, x < e → x = a ∨ x = b)
    (c : StrictOrdTri P →₀ ℤ) :
    Comb.bdry2 (strictOrderCx P) c ⟨(e, t), het⟩ =
      c ⟨(a, e, t), hae, het⟩ + c ⟨(b, e, t), hbe, het⟩ := by
  classical
  let A : StrictOrdTri P := ⟨(a, e, t), hae, het⟩
  let B : StrictOrdTri P := ⟨(b, e, t), hbe, het⟩
  let E : StrictOrdEdge P := ⟨(e, t), het⟩
  have hAB : A ≠ B := fun h => hab (congrArg (fun r => r.1.1) h)
  have hrk := S.rk_flag hae het
  have h01 (r : StrictOrdTri P) : strictTriangleEdge01 r ≠ E := by
    intro h
    have hh := congrArg (fun d => S.rk d.1.1) h
    have hr := triangle_rank S r
    change S.rk r.1.1 = S.rk e at hh
    omega
  have h02 (r : StrictOrdTri P) : strictTriangleEdge02 r ≠ E := by
    intro h
    have hh := congrArg (fun d => S.rk d.1.1) h
    have hr := triangle_rank S r
    change S.rk r.1.1 = S.rk e at hh
    omega
  have h12 (r : StrictOrdTri P) : strictTriangleEdge12 r = E ↔ r = A ∨ r = B := by
    constructor
    · intro h
      have he : r.1.2.1 = e := congrArg (fun d => d.1.1) h
      have ht : r.1.2.2 = t := congrArg (fun d => d.1.2) h
      rcases hall r.1.1 (he ▸ r.2.1) with hv | hv
      · aesop
      · aesop
    · aesop
  change Comb.bdry2 (strictOrderCx P) c E = c A + c B
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd]; ring
  | single r n =>
    rw [strictTriangle_bdry2_single, Finsupp.sub_apply, Finsupp.add_apply]
    by_cases hA : r = A
    · simp_all [Finsupp.single_apply]
    · by_cases hB : r = B
      · subst r
        simp [Finsupp.single_apply, h01, h02, h12, hAB.symm]
      · simp [h01, h02, h12, hA, hB]

/-- At a vertex/face diagonal the two incident flags both occur negatively. -/
theorem surfaceBoundary_edge_pair {v a b t}
    (hva : v < a) (hat : a < t) (hvb : v < b) (hbt : b < t) (hab : a ≠ b)
    (hall : ∀ x, v < x ∧ x < t → x = a ∨ x = b)
    (c : StrictOrdTri P →₀ ℤ) :
    Comb.bdry2 (strictOrderCx P) c ⟨(v, t), hva.trans hat⟩ =
      -c ⟨(v, a, t), hva, hat⟩ - c ⟨(v, b, t), hvb, hbt⟩ := by
  classical
  let A : StrictOrdTri P := ⟨(v, a, t), hva, hat⟩
  let B : StrictOrdTri P := ⟨(v, b, t), hvb, hbt⟩
  let E : StrictOrdEdge P := ⟨(v, t), hva.trans hat⟩
  have hAB : A ≠ B := fun h => hab (congrArg (fun r => r.1.2.1) h)
  have hrk := S.rk_flag hva hat
  have h01 (r : StrictOrdTri P) : strictTriangleEdge01 r ≠ E := by
    intro h
    have hh := congrArg (fun d => S.rk d.1.2) h
    have hr := triangle_rank S r
    change S.rk r.1.2.1 = S.rk t at hh
    omega
  have h12 (r : StrictOrdTri P) : strictTriangleEdge12 r ≠ E := by
    intro h
    have hh := congrArg (fun d => S.rk d.1.1) h
    have hr := triangle_rank S r
    change S.rk r.1.2.1 = S.rk v at hh
    omega
  have h02 (r : StrictOrdTri P) : strictTriangleEdge02 r = E ↔ r = A ∨ r = B := by
    constructor
    · intro h
      have hv : r.1.1 = v := congrArg (fun d => d.1.1) h
      have ht : r.1.2.2 = t := congrArg (fun d => d.1.2) h
      rcases hall r.1.2.1 ⟨hv ▸ r.2.1, ht ▸ r.2.2⟩ with he | he
      · aesop
      · aesop
    · aesop
  change Comb.bdry2 (strictOrderCx P) c E = -c A - c B
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd]; ring
  | single r n =>
    rw [strictTriangle_bdry2_single, Finsupp.sub_apply, Finsupp.add_apply]
    by_cases hA : r = A
    · subst r
      simp [Finsupp.single_apply, h01, h12, h02, hAB]
    · by_cases hB : r = B
      · subst r
        simp [Finsupp.single_apply, h01, h12, h02, hAB.symm]
      · simp [h01, h12, h02, hA, hB]

/-- At a vertex/edge incidence the two flags in the adjacent faces occur positively. -/
theorem surfaceBoundary_face_pair {v e a b}
    (hve : v < e) (hea : e < a) (heb : e < b) (hab : a ≠ b)
    (hall : ∀ x, e < x → x = a ∨ x = b)
    (c : StrictOrdTri P →₀ ℤ) :
    Comb.bdry2 (strictOrderCx P) c ⟨(v, e), hve⟩ =
      c ⟨(v, e, a), hve, hea⟩ + c ⟨(v, e, b), hve, heb⟩ := by
  classical
  let A : StrictOrdTri P := ⟨(v, e, a), hve, hea⟩
  let B : StrictOrdTri P := ⟨(v, e, b), hve, heb⟩
  let E : StrictOrdEdge P := ⟨(v, e), hve⟩
  have hAB : A ≠ B := fun h => hab (congrArg (fun r => r.1.2.2) h)
  have hrk := S.rk_flag hve hea
  have h12 (r : StrictOrdTri P) : strictTriangleEdge12 r ≠ E := by
    intro h
    have hh := congrArg (fun d => S.rk d.1.1) h
    have hr := triangle_rank S r
    change S.rk r.1.2.1 = S.rk v at hh
    omega
  have h02 (r : StrictOrdTri P) : strictTriangleEdge02 r ≠ E := by
    intro h
    have hh := congrArg (fun d => S.rk d.1.2) h
    have hr := triangle_rank S r
    change S.rk r.1.2.2 = S.rk e at hh
    omega
  have h01 (r : StrictOrdTri P) : strictTriangleEdge01 r = E ↔ r = A ∨ r = B := by
    constructor
    · intro h
      have hv : r.1.1 = v := congrArg (fun d => d.1.1) h
      have he : r.1.2.1 = e := congrArg (fun d => d.1.2) h
      rcases hall r.1.2.2 (he ▸ r.2.2) with ht | ht
      · aesop
      · aesop
    · aesop
  change Comb.bdry2 (strictOrderCx P) c E = c A + c B
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd]; ring
  | single r n =>
    rw [strictTriangle_bdry2_single, Finsupp.sub_apply, Finsupp.add_apply]
    by_cases hA : r = A
    · simp_all [Finsupp.single_apply]
    · by_cases hB : r = B
      · subst r
        simp [Finsupp.single_apply, h01, h12, h02, hAB.symm]
      · simp [h01, h12, h02, hA, hB]

end Coefficients

theorem exactlyTwo_exhaust {X : Type} {R : X → Prop} (h : ExactlyTwo R)
    {a b} (ha : R a) (hb : R b) (hab : a ≠ b) :
    ∀ x, R x → x = a ∨ x = b := by
  obtain ⟨x, y, _, _, _, hall⟩ := h
  grind

section Propagation
variable (S : SurfaceRank P) (c : StrictOrdTri P →₀ ℤ)
include S

/-- A zero flag coefficient propagates across a vertex change inside a face. -/
theorem surface_zero_change_vertex {a b e t}
    (hae : a < e) (hbe : b < e) (het : e < t)
    (hd : Comb.bdry2 (strictOrderCx P) c ⟨(e, t), het⟩ = 0)
    (hz : c ⟨(a, e, t), hae, het⟩ = 0) :
    c ⟨(b, e, t), hbe, het⟩ = 0 := by
  by_cases hab : a = b
  · simp_all
  · have he := (S.rk_flag hae het).2.1
    have hpair := surfaceBoundary_vertex_pair S hae hbe het hab
      (exactlyTwo_exhaust (S.two_vertices e he) hae hbe hab) c
    rw [hd, hz] at hpair
    omega

/-- A zero flag coefficient propagates across an edge change inside a face. -/
theorem surface_zero_change_edge {v a b t}
    (hva : v < a) (hat : a < t) (hvb : v < b) (hbt : b < t)
    (hd : Comb.bdry2 (strictOrderCx P) c ⟨(v, t), hva.trans hat⟩ = 0)
    (hz : c ⟨(v, a, t), hva, hat⟩ = 0) :
    c ⟨(v, b, t), hvb, hbt⟩ = 0 := by
  by_cases hab : a = b
  · simp_all
  · have hrk := S.rk_flag hva hat
    have hpair := surfaceBoundary_edge_pair S hva hat hvb hbt hab
      (exactlyTwo_exhaust (S.two_edges v t hrk.1 hrk.2.2 (hva.trans hat))
        ⟨hva, hat⟩ ⟨hvb, hbt⟩ hab) c
    rw [hd, hz] at hpair
    omega

/-- A zero flag coefficient crosses an actual shared old edge as soon as the
relative boundary vanishes at that edge incidence. -/
theorem surface_zero_change_face {v e a b}
    (hve : v < e) (hea : e < a) (heb : e < b)
    (hd : Comb.bdry2 (strictOrderCx P) c ⟨(v, e), hve⟩ = 0)
    (hz : c ⟨(v, e, a), hve, hea⟩ = 0) :
    c ⟨(v, e, b), hve, heb⟩ = 0 := by
  by_cases hab : a = b
  · simp_all
  · have he := (S.rk_flag hve hea).2.1
    have hpair := surfaceBoundary_face_pair S hve hea heb hab
      (exactlyTwo_exhaust (S.two_faces e he) hea heb hab) c
    rw [hd, hz] at hpair
    omega

/-- One zero flag coefficient determines all flags of its actual triangular
face.  Only the internal vertex/face and edge/face boundary entries are used. -/
theorem surface_zero_in_face (hfe : FaceEdges S)
    (hrel : ∀ e, S.rk e.1.2 = 2 →
      Comb.bdry2 (strictOrderCx P) c e = 0)
    a b (htop : a.1.2.2 = b.1.2.2) (ha : c a = 0) : c b = 0 := by
  rcases a with ⟨⟨v, e, t⟩, hve, het⟩
  rcases b with ⟨⟨w, d, t'⟩, hwd, hdt⟩
  dsimp only at htop
  subst t'
  have hrk := S.rk_flag hve het
  have hrk' := S.rk_flag hwd hdt
  by_cases hvw : v = w
  · subst w
    exact surface_zero_change_edge S c hve het hwd hdt (hrel _ hrk.2.2) ha
  · obtain ⟨r, hvr, hwr, hrt⟩ := hfe v w t hrk.1 hrk'.1 hrk.2.2
      (hve.trans het) (hwd.trans hdt) hvw
    have h₁ :=
      surface_zero_change_edge S c hve het hvr hrt (hrel _ hrk.2.2) ha
    have h₂ :=
      surface_zero_change_vertex S c hvr hwr hrt (hrel _ hrk.2.2) h₁
    exact surface_zero_change_edge S c hwr hrt hwd hdt (hrel _ hrk.2.2) h₂

end Propagation
end FiniteChains.Comb

namespace FiniteChains.Davis
open Comb Cell
variable {κ ι P : Type} {M : ℕ} [NeZero M] [PartialOrder P]
  {vc : Fin M → κ} {ec : Fin M → ι} (hc : Compat vc ec)
  (hd : PolygonData vc ec) (f : P → SCell vc ec hc) (hf : IsPosetCover f)

/-- The boundary of a relative surface chain is supported on the actual
identified polygon boundary, in both endpoints of each edge. -/
def PolygonRelativeChain (c : StrictOrdTri P →₀ ℤ) : Prop :=
  ∀ e ∈ (Comb.bdry2 (strictOrderCx P) c).support,
    InPolygonBoundary hc (f e.1.1) ∧ InPolygonBoundary hc (f e.1.2)

theorem polygonBoundary_rank_le_one {a}
    (ha : InPolygonBoundary hc a) : Cell.rk a ≤ 1 := by
  cases a <;> simp_all [InPolygonBoundary, Cell.rk]

theorem polygonRelative_boundary_zero_of_target
    c (hrel : PolygonRelativeChain hc f c)
    e (he : ¬ InPolygonBoundary hc (f e.1.2)) :
    Comb.bdry2 (strictOrderCx P) c e = 0 := by
  by_contra hn
  exact he ((hrel e (Finsupp.mem_support_iff.mpr hn)).2)

theorem polygonRelative_boundary_zero_at_face
    c (hrel : PolygonRelativeChain hc f c)
    e (he : Cell.rk (f e.1.2) = 2) :
    Comb.bdry2 (strictOrderCx P) c e = 0 := by grind [polygonRelative_boundary_zero_of_target, polygonBoundary_rank_le_one]

include hd hf in
theorem polygonRelative_zero_in_face
    c (hrel : PolygonRelativeChain hc f c)
    a b (ht : a.1.2.2 = b.1.2.2) (ha : c a = 0) : c b = 0 :=
  surface_zero_in_face (coveredSurfaceRank hf (surfaceRank_SCell hc hd)) c
    (coveredSurfaceRank_faceEdges hf (surfaceRank_SCell hc hd) (faceEdges_SCell hc hd))
    (polygonRelative_boundary_zero_at_face hc f c hrel) a b ht ha

include hd in
/-- Every flag of every actual lifted inner triangle is forced by the pole
coefficients.  This propagates across all six flags, not only the two centre flags. -/
theorem polygonRelative_zero_inner
    c (hrel : PolygonRelativeChain hc f c)
    (hpoles : polygonCoverPoleCoefficients hc f hf c = 0)
    p t (ht : f t.1.2.2 = cI hc p) : c t = 0 := by
  let S := coveredSurfaceRank hf (surfaceRank_SCell hc hd)
  have hM : 2 ≤ M := by have := hd.three_le; omega
  have hsource :=
    polygonCover_boundary_vanishes_at_poles hc f c (fun e he => (hrel e he).1)
  have hpole : ∀ a, f a.1.1 = cC hc → c a = 0 := by
    intro a ha
    have he : polygonCoverPoleCoefficients hc f hf c =
        polygonCoverPoleCoefficients hc f hf 0 := by rw [map_zero]; exact hpoles
    have hh := polygonCoverPole_relative_ext hc f hf hM c 0 hsource
      (by intro e _; simp) he a ha
    exact hh
  obtain ⟨v, ⟨hvt, hfv⟩, _⟩ := hf.down t.1.2.2 (cC hc)
    (by rw [ht]; exact (ctr_lt_inn hc p).le)
  have hvT := lt_of_le_of_ne hvt (by
    intro he
    have hh := hfv.symm.trans ((congrArg f he).trans ht)
    exact (ctr_lt_inn hc p).ne hh)
  have hvrk : S.rk v = 0 := by change Cell.rk (f v) = 0; rw [hfv]; rfl
  have hTrk := (S.rk_flag t.2.1 t.2.2).2.2
  obtain ⟨e, _, _, ⟨hve, heT⟩, _, _⟩ := S.two_edges v t.1.2.2 hvrk hTrk hvT
  let a : StrictOrdTri P := ⟨(v, e, t.1.2.2), hve, heT⟩
  exact polygonRelative_zero_in_face hc hd f hf c hrel a t rfl (hpole a hfv)

include hd hf in
/-- Move a zero coefficient from all flags over one actual face across an
internal edge to all flags over its adjacent actual face. -/
theorem polygonRelative_zero_across
    (c : StrictOrdTri P →₀ ℤ) (hrel : PolygonRelativeChain hc f c)
    (t : StrictOrdTri P) (e a : SCell vc ec hc)
    (herk : Cell.rk e = 1) (het : e < f t.1.2.2) (hea : e < a)
    (heboundary : ¬ InPolygonBoundary hc e)
    (ha : ∀ z, f z.1.2.2 = a → c z = 0) : c t = 0 := by
  let S := coveredSurfaceRank hf (surfaceRank_SCell hc hd)
  obtain ⟨d, ⟨hdT, hfd⟩, _⟩ := hf.down t.1.2.2 e het.le
  have hdT' := lt_of_le_of_ne hdT (by
    intro he
    exact het.ne (hfd.symm.trans (congrArg f he)))
  obtain ⟨a', ⟨hda, hfa⟩, _⟩ := hf.up d a (by rw [hfd]; exact hea.le)
  have hda' := lt_of_le_of_ne hda (by
    intro he
    exact hea.ne (hfd.symm.trans ((congrArg f he).trans hfa)))
  have hdrk : S.rk d = 1 := by change Cell.rk (f d) = 1; rw [hfd]; exact herk
  obtain ⟨v, _, _, hvd, _, _⟩ := S.two_vertices d hdrk
  let z : StrictOrdTri P := ⟨(v, d, a'), hvd, hda'⟩
  let w : StrictOrdTri P := ⟨(v, d, t.1.2.2), hvd, hdT'⟩
  have hbd : Comb.bdry2 (strictOrderCx P) c ⟨(v, d), hvd⟩ = 0 :=
    polygonRelative_boundary_zero_of_target hc f c hrel _ (hfd.symm ▸ heboundary)
  have hw := surface_zero_change_face S c hvd hda' hdT' hbd (ha z hfa)
  exact polygonRelative_zero_in_face hc hd f hf c hrel w t rfl hw

include hd in
/-- The genuine `ced` incidence carries rigidity from the fan into every
lifted inner collar triangle. -/
theorem polygonRelative_zero_inner_collar
    c (hrel : PolygonRelativeChain hc f c)
    (hpoles : polygonCoverPoleCoefficients hc f hf c = 0)
    p t (ht : f t.1.2.2 = cT2 hc p) : c t = 0 := by
  apply polygonRelative_zero_across hc hd f hf c hrel t (cF hc p) (cI hc p) rfl
  · rw [ht]
    exact lt_of_le_of_ne (cF_le_cT2 hc p) (by intro h; cases h)
  · exact lt_of_le_of_ne (cF_le_cI hc p) (by intro h; cases h)
  · exact fun h => h
  · grind [polygonRelative_zero_inner]

include hd in
/-- The genuine `gdi` incidence carries rigidity to every lifted outer
collar triangle.  The identified boundary is never crossed. -/
theorem polygonRelative_zero_outer_collar
    c (hrel : PolygonRelativeChain hc f c)
    (hpoles : polygonCoverPoleCoefficients hc f hf c = 0)
    p t (ht : f t.1.2.2 = cT1 hc p) : c t = 0 := by
  apply polygonRelative_zero_across hc hd f hf c hrel t (cG hc p) (cT2 hc p) rfl
  · rw [ht]
    exact lt_of_le_of_ne (cG_le_cT1 hc p) (by intro h; cases h)
  · exact lt_of_le_of_ne (cG_le_cT2 hc p) (by intro h; cases h)
  · exact fun h => h
  · grind [polygonRelative_zero_inner_collar]

include hd in
/-- The complete relative two-chain in an actual surface cover is detected by
its actual pole coefficients, after propagation through every fan and collar
flag.  No global connectedness or group faithfulness premise is used. -/
theorem polygonRelative_zero_of_pole_coefficients
    c (hrel : PolygonRelativeChain hc f c)
    (hpoles : polygonCoverPoleCoefficients hc f hf c = 0) : c = 0 := by
  ext t
  have hrk := (surfaceRank_SCell hc hd).rk_flag (hf.strictMono t.2.1) (hf.strictMono t.2.2)
  have ht : Cell.rk (f t.1.2.2) = 2 := hrk.2.2
  generalize he : f t.1.2.2 = a at ht
  cases a with
  | inn p => exact polygonRelative_zero_inner hc hd f hf c hrel hpoles p t he
  | tr2 p => exact polygonRelative_zero_inner_collar hc hd f hf c hrel hpoles p t he
  | tr1 p => exact polygonRelative_zero_outer_collar hc hd f hf c hrel hpoles p t he
  | _ => simp [Cell.rk] at ht

theorem PolygonRelativeChain.sub {c d : StrictOrdTri P →₀ ℤ}
    (hc' : PolygonRelativeChain hc f c) (hd' : PolygonRelativeChain hc f d) :
    PolygonRelativeChain hc f (c - d) := by
  intro e he
  have hn := Finsupp.mem_support_iff.mp he
  by_cases hce : Comb.bdry2 (strictOrderCx P) c e = 0
  · have hde : Comb.bdry2 (strictOrderCx P) d e ≠ 0 := by
      intro hd0
      apply hn
      rw [map_sub, Finsupp.sub_apply, hce, hd0, sub_self]
    exact hd' e (Finsupp.mem_support_iff.mpr hde)
  · exact hc' e (Finsupp.mem_support_iff.mpr hce)


theorem PolygonRelativeChain.add {c d}
    (hc' : PolygonRelativeChain hc f c) (hd' : PolygonRelativeChain hc f d) :
    PolygonRelativeChain hc f (c + d) := by
  intro e he
  have hn := Finsupp.mem_support_iff.mp he
  by_cases hce : Comb.bdry2 (strictOrderCx P) c e = 0
  · have hde : Comb.bdry2 (strictOrderCx P) d e ≠ 0 := by
      intro hd0
      apply hn
      rw [map_add, Finsupp.add_apply, hce, hd0, add_zero]
    exact hd' e (Finsupp.mem_support_iff.mpr hde)
  · exact hc' e (Finsupp.mem_support_iff.mpr hce)

theorem PolygonRelativeChain.smul {c : StrictOrdTri P →₀ ℤ}
    (hc' : PolygonRelativeChain hc f c) (n : ℤ) : PolygonRelativeChain hc f (n • c) := by
  intro e he
  have hce : Comb.bdry2 (strictOrderCx P) c e ≠ 0 := by simp_all
  exact hc' e (Finsupp.mem_support_iff.mpr hce)

include hd in
/-- Full relative surface-chain reconstruction is unique for its finite family
of pole coefficients, including all six flags and both collar triangles. -/
theorem polygonRelative_ext
    c d
    (hc' : PolygonRelativeChain hc f c) (hd' : PolygonRelativeChain hc f d)
    (hpoles : polygonCoverPoleCoefficients hc f hf c =
      polygonCoverPoleCoefficients hc f hf d) : c = d := by
  apply sub_eq_zero.mp
  apply polygonRelative_zero_of_pole_coefficients hc hd f hf (c - d)
    (PolygonRelativeChain.sub hc f hc' hd')
  rw [map_sub, hpoles, sub_self]

end FiniteChains.Davis

/-! The actual polygon disk lifted from each centre of a surface poset cover. -/

namespace FiniteChains.Davis
open Comb
variable {κ ι P : Type} {M : ℕ} [NeZero M] [PartialOrder P]
  {vc : Fin M → κ} {ec : Fin M → ι} (hc : Compat vc ec)
  (f : P → SCell vc ec hc) (hf : IsPosetCover f)

/-- A lifted copy of the polygon before its boundary sides are identified.
Different boundary positions may represent different points of the cover. -/
structure CoveredPolygon (v : PolygonCoverPole hc f) where
  V : Fin M → P
  W : Fin M → P
  E : Fin M → P
  D : Fin M → P
  G : Fin M → P
  F : Fin M → P
  R : Fin M → P
  T1 : Fin M → P
  T2 : Fin M → P
  I : Fin M → P
  projV : ∀ p, f (V p) = cV hc p
  projW : ∀ p, f (W p) = cW hc p
  projE : ∀ p, f (E p) = cE hc p
  projD : ∀ p, f (D p) = cD hc p
  projG : ∀ p, f (G p) = cG hc p
  projF : ∀ p, f (F p) = cF hc p
  projR : ∀ p, f (R p) = cR hc p
  projT1 : ∀ p, f (T1 p) = cT1 hc p
  projT2 : ∀ p, f (T2 p) = cT2 hc p
  projI : ∀ p, f (I p) = cI hc p
  ve : ∀ p, V p ≤ E p
  v1e : ∀ p, V (p + 1) ≤ E p
  vd : ∀ p, V p ≤ D p
  wd : ∀ p, W p ≤ D p
  vg : ∀ p, V p ≤ G p
  w1g : ∀ p, W (p + 1) ≤ G p
  wf : ∀ p, W p ≤ F p
  w1f : ∀ p, W (p + 1) ≤ F p
  cr : ∀ p, v.1 ≤ R p
  wr : ∀ p, W p ≤ R p
  et1 : ∀ p, E p ≤ T1 p
  d1t1 : ∀ p, D (p + 1) ≤ T1 p
  gt1 : ∀ p, G p ≤ T1 p
  gt2 : ∀ p, G p ≤ T2 p
  ft2 : ∀ p, F p ≤ T2 p
  dt2 : ∀ p, D p ≤ T2 p
  ri : ∀ p, R p ≤ I p
  fi : ∀ p, F p ≤ I p
  r1i : ∀ p, R (p + 1) ≤ I p

include hf in
/-- Every actual pole determines an actual lifted disk.  Only the proved
unique upper/lower interval lifting of a poset cover is used. -/
def coveredPolygon v : CoveredPolygon hc f v := by
  have lup a b (h : f a ≤ b) := (hf.up a b h).exists
  have ldown a b (h : b ≤ f a) := (hf.down a b h).exists
  choose R hR using fun p => lup v.1 (cR hc p) (v.2.symm ▸ cC_le_cR hc p)
  choose I hI using fun p => lup v.1 (cI hc p) (v.2.symm ▸ (ctr_lt_inn hc p).le)
  have hri p := hf.le_of_le_above (hR p).1 (hI p).1 (by rw [(hR p).2, (hI p).2]; exact cR_le_cI hc p)
  have hr1i p := hf.le_of_le_above (hR (p + 1)).1 (hI p).1 (by rw [(hR (p + 1)).2, (hI p).2]; exact cR1_le_cI hc p)
  choose W hW using fun p => ldown (R p) (cW hc p) ((hR p).2.symm ▸ cW_le_cR hc p)
  choose F hF using fun p => ldown (I p) (cF hc p) ((hI p).2.symm ▸ cF_le_cI hc p)
  have hwf p := hf.le_of_le_below ((hW p).1.trans (hri p)) (hF p).1 (by rw [(hW p).2, (hF p).2]; exact cW_le_cF hc p)
  have hw1f p := hf.le_of_le_below ((hW (p + 1)).1.trans (hr1i p)) (hF p).1 (by rw [(hW (p + 1)).2, (hF p).2]; exact cW1_le_cF hc p)
  choose T2 hT2 using fun p => lup (F p) (cT2 hc p) ((hF p).2.symm ▸ cF_le_cT2 hc p)
  choose V hV using fun p => ldown (T2 p) (cV hc p) ((hT2 p).2.symm ▸ cV_le_cT2 hc p)
  choose D hD using fun p => ldown (T2 p) (cD hc p) ((hT2 p).2.symm ▸ cD_le_cT2 hc p)
  choose G hG using fun p => ldown (T2 p) (cG hc p) ((hT2 p).2.symm ▸ cG_le_cT2 hc p)
  have hvd p := hf.le_of_le_below (hV p).1 (hD p).1 (by rw [(hV p).2, (hD p).2]; exact cV_le_cD hc p)
  have hwd p := hf.le_of_le_below ((hwf p).trans (hT2 p).1) (hD p).1 (by rw [(hW p).2, (hD p).2]; exact cW_le_cD hc p)
  have hvg p := hf.le_of_le_below (hV p).1 (hG p).1 (by rw [(hV p).2, (hG p).2]; exact cV_le_cG hc p)
  have hw1g p := hf.le_of_le_below ((hw1f p).trans (hT2 p).1) (hG p).1 (by rw [(hW (p + 1)).2, (hG p).2]; exact cW1_le_cG hc p)
  choose T1 hT1 using fun p => lup (G p) (cT1 hc p) ((hG p).2.symm ▸ cG_le_cT1 hc p)
  have hd1t1 p := hf.le_of_le_above (hwd (p + 1)) ((hw1g p).trans (hT1 p).1) (by rw [(hD (p + 1)).2, (hT1 p).2]; exact cD1_le_cT1 hc p)
  choose E hE using fun p => ldown (T1 p) (cE hc p) ((hT1 p).2.symm ▸ cE_le_cT1 hc p)
  have hve p := hf.le_of_le_below ((hvg p).trans (hT1 p).1) (hE p).1 (by rw [(hV p).2, (hE p).2]; exact cV_le_cE hc p)
  have hv1e p := hf.le_of_le_below ((hvd (p + 1)).trans (hd1t1 p)) (hE p).1 (by rw [(hV (p + 1)).2, (hE p).2]; exact cV1_le_cE hc p)
  exact ⟨V, W, E, D, G, F, R, T1, T2, I, fun p => (hV p).2, fun p => (hW p).2, fun p => (hE p).2,
    fun p => (hD p).2, fun p => (hG p).2, fun p => (hF p).2, fun p => (hR p).2, fun p => (hT1 p).2,
    fun p => (hT2 p).2, fun p => (hI p).2, hve, hv1e, hvd, hwd, hvg, hw1g, hwf, hw1f,
    fun p => (hR p).1, fun p => (hW p).1, fun p => (hE p).1, hd1t1, fun p => (hT1 p).1,
    fun p => (hG p).1, fun p => (hT2 p).1, fun p => (hD p).1, hri, fun p => (hF p).1, hr1i⟩

namespace CoveredPolygon
variable {hc f}
variable {v : PolygonCoverPole hc f} (D : CoveredPolygon hc f v)

def sector (p : Fin M) : Nerve.Ch P :=
  triangleFlagChain (D.V p) (D.V (p + 1)) (D.W (p + 1))
    (D.E p) (D.D (p + 1)) (D.G p) (D.T1 p) +
  triangleFlagChain (D.V p) (D.W (p + 1)) (D.W p)
    (D.G p) (D.F p) (D.D p) (D.T2 p) +
  triangleFlagChain v.1 (D.W p) (D.W (p + 1))
    (D.R p) (D.F p) (D.R (p + 1)) (D.I p)

def fundamental : Nerve.Ch P := ∑ p : Fin M, D.sector p

theorem sector_mem_inc p : D.sector p ∈ Nerve.Inc P :=
  (Nerve.Inc _).add_mem ((Nerve.Inc _).add_mem
    (triangleFlagChain_mem_inc (D.ve p) (D.v1e p) (D.vd (p + 1)) (D.wd (p + 1))
      (D.w1g p) (D.vg p) (D.et1 p) (D.d1t1 p) (D.gt1 p))
    (triangleFlagChain_mem_inc (D.vg p) (D.w1g p) (D.w1f p) (D.wf p)
      (D.wd p) (D.vd p) (D.gt2 p) (D.ft2 p) (D.dt2 p)))
    (triangleFlagChain_mem_inc (D.cr p) (D.wr p) (D.wf p) (D.w1f p)
      (D.wr (p + 1)) (D.cr (p + 1)) (D.ri p) (D.fi p) (D.r1i p))

theorem fundamental_mem_inc : D.fundamental ∈ Nerve.Inc P :=
  (Nerve.Inc _).sum_mem (fun p _ => D.sector_mem_inc p)

theorem fundamental_degree : Nerve.lengthProjection 3 D.fundamental = D.fundamental := by
  simp [fundamental, sector, triangleFlagChain]

theorem sector_boundary p :
    Nerve.bdry (D.sector p) =
      flagEdge (D.V p) (D.V (p + 1)) (D.E p) +
      flagEdge (D.V (p + 1)) (D.W (p + 1)) (D.D (p + 1)) -
      flagEdge (D.V p) (D.W p) (D.D p) +
      flagEdge v.1 (D.W p) (D.R p) -
      flagEdge v.1 (D.W (p + 1)) (D.R (p + 1)) := by
  simp [sector, map_add, bdry_triangleFlagChain, flagEdge]
  abel

/-- All lifted collar and radial terms cancel before any projection. -/
theorem fundamental_boundary :
    Nerve.bdry D.fundamental =
      ∑ p : Fin M, flagEdge (D.V p) (D.V (p + 1)) (D.E p) := by
  have hshift (g : Fin M → Nerve.Ch P) : (∑ p : Fin M, g (p + 1)) = ∑ p : Fin M, g p :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin M)) _ _ (fun _ => rfl)
  simp [fundamental, map_sum, sector_boundary,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  grind

def cellularFundamental : StrictOrdTri P →₀ ℤ :=
  normalizeOrdChain2 (decodeOrdNerve2 D.fundamental)

theorem cellularFundamental_coefficient t :
    D.cellularFundamental t = ordTriangleCoefficient ((strictOrderIncl P).onF t)
      D.fundamental := by
  rw [cellularFundamental, normalizeOrdChain2_apply, ← ordTriangleCoefficient_encode,
    ordNerveChain2_decode D.fundamental_mem_inc, D.fundamental_degree]

def boundaryEdges : OrdEdge P →₀ ℤ :=
  ∑ p : Fin M,
    (Finsupp.single ⟨(D.V p, D.E p), D.ve p⟩ 1 -
      Finsupp.single ⟨(D.V (p + 1), D.E p), D.v1e p⟩ 1)

theorem boundaryEdges_encode : ordNerveChain1 D.boundaryEdges =
    ∑ p : Fin M, flagEdge (D.V p) (D.V (p + 1)) (D.E p) := by
  simp [boundaryEdges, ordNerveChain1, flagEdge]

theorem decodedFundamental_boundary :
    Comb.bdry2 (orderCx P) (decodeOrdNerve2 D.fundamental) = D.boundaryEdges := by
  apply ordNerveChain1_injective
  rw [ordNerveChain1_bdry2, ordNerveChain2_decode D.fundamental_mem_inc,
    D.fundamental_degree, D.fundamental_boundary, D.boundaryEdges_encode]

theorem V_ne_E p : D.V p ≠ D.E p := by
  intro h
  have hh := congrArg f h
  rw [D.projV, D.projE] at hh
  cases hh

theorem V1_ne_E p : D.V (p + 1) ≠ D.E p := by
  intro h
  have hh := congrArg f h
  rw [D.projV, D.projE] at hh
  cases hh

def boundaryEdgeLeft (p : Fin M) : StrictOrdEdge P :=
  ⟨(D.V p, D.E p), lt_of_le_of_ne (D.ve p) (D.V_ne_E p)⟩

def boundaryEdgeRight (p : Fin M) : StrictOrdEdge P :=
  ⟨(D.V (p + 1), D.E p), lt_of_le_of_ne (D.v1e p) (D.V1_ne_E p)⟩

/-- The boundary of the genuine normalized lifted filling consists exactly of
the lifted polygon sides, with their actual endpoints and coefficients. -/
theorem cellularFundamental_boundary : Comb.bdry2 (strictOrderCx P) D.cellularFundamental =
    ∑ p : Fin M, (Finsupp.single (D.boundaryEdgeLeft p) 1 -
      Finsupp.single (D.boundaryEdgeRight p) 1) := by
  rw [cellularFundamental, bdry2_normalizeOrdChain2, D.decodedFundamental_boundary]
  simp [boundaryEdges, normalizeOrdEdge, D.V_ne_E, D.V1_ne_E,
    boundaryEdgeLeft, boundaryEdgeRight]

theorem cellularFundamental_relative : PolygonRelativeChain hc f D.cellularFundamental := by
  intro e he
  have hn :=
    Finsupp.mem_support_iff.mp he
  have hleft (p : Fin M) :
      InPolygonBoundary hc (f (D.boundaryEdgeLeft p).1.1) ∧
        InPolygonBoundary hc (f (D.boundaryEdgeLeft p).1.2) := by
    erw [D.projV, D.projE]
    exact ⟨trivial, trivial⟩
  have hright (p : Fin M) :
      InPolygonBoundary hc (f (D.boundaryEdgeRight p).1.1) ∧
        InPolygonBoundary hc (f (D.boundaryEdgeRight p).1.2) := by
    erw [D.projV, D.projE]
    exact ⟨trivial, trivial⟩
  by_contra hb
  have hneL (p : Fin M) : D.boundaryEdgeLeft p ≠ e := by grind
  have hneR (p : Fin M) : D.boundaryEdgeRight p ≠ e := by grind
  apply hn
  erw [D.cellularFundamental_boundary]
  simp [hneL, hneR]

variable (hc f)

/-- The chosen lift has coefficient one at its own pole and zero at every
other pole.  This computes the full lifted coefficients before any projection. -/
theorem cellularFundamental_pole_coefficient (hM : 2 ≤ M)
    u :
    D.cellularFundamental (polygonCoverPoleFlag hc f hf u) = if v = u then 1 else 0 := by
  classical
  let t := polygonCoverPoleFlag hc f hf u
  have ht := polygonCoverPoleFlagPlus_projection hc f hf u.1 u.2 0
  have hv (p : Fin M) : D.V p ≠ t.1.1 := by
    intro h
    have hh := (D.projV p).symm.trans ((congrArg f h).trans ht.1)
    cases hh
  have hw (p : Fin M) : D.W p ≠ t.1.1 := by
    intro h
    have hh := (D.projW p).symm.trans ((congrArg f h).trans ht.1)
    cases hh
  have hplus (p : Fin M) :
      [v.1, D.R p, D.I p] = [t.1.1, t.1.2.1, t.1.2.2] ↔ v = u ∧ p = 0 := by
    constructor
    · intro h
      simp at h
      have hpu : p = 0 := by
        have hh := (D.projI p).symm.trans ((congrArg f h.2.2).trans ht.2.2)
        exact Cell.inn.inj hh
      exact ⟨Subtype.ext h.1, hpu⟩
    · rintro ⟨rfl, rfl⟩
      have hr := hf.up_inj (D.cr 0) t.2.1.le
        ((D.projR 0).trans ht.2.1.symm)
      have hi := hf.up_inj ((D.cr 0).trans (D.ri 0))
        (t.2.1.trans t.2.2).le ((D.projI 0).trans ht.2.2.symm)
      simp only [hr, hi]
      rfl
  have hminus (p : Fin M) :
      [v.1, D.R (p + 1), D.I p] ≠ [t.1.1, t.1.2.1, t.1.2.2] := by
    intro h
    simp at h
    have hp : p = 0 := by
      have hh := (D.projI p).symm.trans ((congrArg f h.2.2).trans ht.2.2)
      exact Cell.inn.inj hh
    have hp' : p + 1 = 0 := by
      have hh := (D.projR (p + 1)).symm.trans ((congrArg f h.2.1).trans ht.2.1)
      exact Cell.rad.inj hh
    exact fin_succ_ne_self hM p (hp'.trans hp.symm)
  change D.cellularFundamental t = _
  rw [D.cellularFundamental_coefficient]
  simp only [fundamental, sector, triangleFlagChain, map_sum, map_add, map_sub,
    ordTriangleCoefficient, FreeAbelianGroup.lift_apply_of, strictOrderIncl]
  simp only [hplus, hminus, if_false]
  simp only [List.cons.injEq, and_true, hv, hw, false_and, if_false,
    sub_zero, zero_add, add_zero]
  by_cases h : v = u <;> simp [h]

theorem cellularFundamental_pole_coefficients (hM : 2 ≤ M) :
    polygonCoverPoleCoefficients hc f hf D.cellularFundamental = Finsupp.single v 1 := by grind [polygonCoverPoleCoefficients_apply, CoveredPolygon.cellularFundamental_pole_coefficient]

end CoveredPolygon

/-- The actual oriented polygon filling attached to one actual pole lift. -/
def polygonCoverFilling (v : PolygonCoverPole hc f) : StrictOrdTri P →₀ ℤ :=
  (coveredPolygon hc f hf v).cellularFundamental

theorem polygonCoverFilling_relative v :
    PolygonRelativeChain hc f (polygonCoverFilling hc f hf v) :=
  (coveredPolygon hc f hf v).cellularFundamental_relative

theorem polygonCoverFilling_pole_coefficients (hM : 2 ≤ M) v :
    polygonCoverPoleCoefficients hc f hf (polygonCoverFilling hc f hf v) =
      Finsupp.single v 1 :=
  CoveredPolygon.cellularFundamental_pole_coefficients hc f hf
    (coveredPolygon hc f hf v) hM

/-- Reconstruct a finite relative two-chain from its actual polygon coefficients. -/
def polygonCoverReconstruct :
    (PolygonCoverPole hc f →₀ ℤ) →ₗ[ℤ] (StrictOrdTri P →₀ ℤ) :=
  Finsupp.linearCombination ℤ (polygonCoverFilling hc f hf)

theorem polygonCoverReconstruct_relative (a : PolygonCoverPole hc f →₀ ℤ) :
    PolygonRelativeChain hc f (polygonCoverReconstruct hc f hf a) := by
  induction a using Finsupp.induction_linear with
  | zero => tauto
  | add a b ha hb => simp_all [map_add, PolygonRelativeChain.add]
  | single v n => simp [polygonCoverReconstruct, Finsupp.linearCombination_single, PolygonRelativeChain.smul, polygonCoverFilling_relative]

theorem polygonCoverReconstruct_coefficients (hM : 2 ≤ M)
    a :
    polygonCoverPoleCoefficients hc f hf (polygonCoverReconstruct hc f hf a) = a := by
  induction a using Finsupp.induction_linear with
  | single v n =>
    rw [polygonCoverReconstruct, Finsupp.linearCombination_single, map_smul,
      polygonCoverFilling_pole_coefficients hc f hf hM]
    simp [Finsupp.smul_single]

  | _ => simp_all
/-- Every genuine relative two-chain in every actual surface cover is exactly
the finite sum of genuine lifted polygon fillings with its actual pole
coefficients.  All internal flags and the collar are included. -/
theorem polygonRelative_reconstruct (hd : PolygonData vc ec)
    c (hrel : PolygonRelativeChain hc f c) :
    c = polygonCoverReconstruct hc f hf (polygonCoverPoleCoefficients hc f hf c) := by
  apply polygonRelative_ext hc hd f hf c _ hrel (polygonCoverReconstruct_relative hc f hf _)
  symm
  apply polygonCoverReconstruct_coefficients hc f hf
  have := hd.three_le
  omega

namespace Genus
variable (q : ℕ) [NeZero q] (f : P → SCell (gvc q) (gec q) (gc q))
  (hf : IsPosetCover f)

end Genus
end FiniteChains.Davis

/-! Convert genuine universal-cover cellular chains into lifted-order nerve chains.
The conversion preserves coefficients, boundaries, projection, and subposet support.

-/


namespace FiniteChains.Comb
variable {P : Type u} [PartialOrder P] {a : P}

/-- The actual cover edges, expressed in lifted-order nerve coordinates. -/
def universalNerveChain1 :
    (UE (orderCx P) a →₀ ℤ) →ₗ[ℤ] Nerve.Ch (UOrder P a) :=
  ordNerveChain1.comp (chain1 uOrderHomInv)

/-- The actual cover faces, expressed in lifted-order nerve coordinates. -/
def universalNerveChain2 :
    (UF (orderCx P) a →₀ ℤ) →ₗ[ℤ] Nerve.Ch (UOrder P a) :=
  ordNerveChain2.comp (chain2 uOrderHomInv)

theorem uOrderHomInv_edge_projection (e : UE (orderCx P) a) :
    (orderCxMap uOrderEnd uOrderEnd_monotone).onE (uOrderHomInv.onE e) = e.1.2 :=
  congrArg (fun e => e.1.2)
    (homInv_onE_apply uOrderHom Function.bijective_id
      ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
      ⟨uOrderFace_injective, uOrderFace_surjective⟩ e)

theorem uOrderHomInv_face_projection (t : UF (orderCx P) a) :
    (orderCxMap uOrderEnd uOrderEnd_monotone).onF (uOrderHomInv.onF t) = t.1.2 := by
  exact congrArg (fun t => t.1.2)
    (homInv_onF_apply uOrderHom Function.bijective_id
      ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
      ⟨uOrderFace_injective, uOrderFace_surjective⟩ t)

/-- This is an equality for arbitrary chains, including relative chains. -/
theorem universalNerveChain2_bdry c :
    Nerve.bdry (universalNerveChain2 c) =
      universalNerveChain1 (Comb.bdry2 (uCover (orderCx P) a) c) := by
  change Nerve.bdry (ordNerveChain2 (chain2 uOrderHomInv c)) =
    ordNerveChain1 (chain1 uOrderHomInv (Comb.bdry2 (uCover (orderCx P) a) c))
  rw [← ordNerveChain1_bdry2, bdry2_chain2]

theorem universalNerveChain2_lengthProjection (c : UF (orderCx P) a →₀ ℤ) :
    Nerve.lengthProjection 3 (universalNerveChain2 c) = universalNerveChain2 c :=
  ordNerveChain2_lengthProjection _

theorem universalNerveChain2_mem_inc c :
    universalNerveChain2 c ∈ Nerve.Inc (UOrder P a) :=
  ordNerveChain2_mem_inc _

theorem universalNerveChain2_single (t : UF (orderCx P) a) (n : ℤ) :
    universalNerveChain2 (Finsupp.single t n) =
      n • FreeAbelianGroup.of [(uOrderHomInv.onF t).1.1,
        (uOrderHomInv.onF t).1.2.1, (uOrderHomInv.onF t).1.2.2] := by
  change ordNerveChain2 (Finsupp.mapDomain uOrderHomInv.onF (Finsupp.single t n)) = _
  rw [Finsupp.mapDomain_single]
  simp [ordNerveChain2, Finsupp.linearCombination_single]

/-- A face whose projection lies in a subposet has all lifted vertices over that subposet. -/
theorem universalNerveChain2_single_mem_incOn (S : P → Prop)
    (t : UF (orderCx P) a) (n : ℤ) (ht : t.1.2 ∈ ordTriOn S) :
    universalNerveChain2 (Finsupp.single t n) ∈
      Nerve.IncOn (fun v => S (uOrderEnd v)) := by
  rw [universalNerveChain2_single]
  apply AddSubgroup.zsmul_mem
  apply Nerve.of_mem_incOn
  · grind
  · rw [← uOrderHomInv_face_projection t] at ht
    intro v hv
    simp at hv
    rcases hv with rfl | rfl | rfl
    · exact ht.1
    · exact ht.2.1
    · exact ht.2.2

/-- Finite cellular support over a subposet becomes nerve support over that same subposet.
No cycle or connectedness hypothesis is required. -/
theorem universalNerveChain2_mem_incOn (S : P → Prop)
    (c : UF (orderCx P) a →₀ ℤ)
    (hc : ∀ t ∈ c.support, t.1.2 ∈ ordTriOn S) :
    universalNerveChain2 c ∈ Nerve.IncOn (fun v => S (uOrderEnd v)) := by
  have he : c = ∑ t ∈ c.support, Finsupp.single t (c t) :=
    (Finsupp.sum_single c).symm
  rw [he, map_sum]
  apply AddSubgroup.sum_mem
  intro t ht
  exact universalNerveChain2_single_mem_incOn S t (c t) (hc t ht)

end FiniteChains.Comb

namespace FiniteChains.Davis
open RACG Comb Nerve
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}
  {X : Type u} [PartialOrder X] {att : NeSpx A →o X}

/-- The relative attaching-chain theorem applied to the actual supported cellular chain
in the quotient's universal cover. Its boundary is prescribed through the exact
degree-one conversion; the original chain need not be a cycle. -/
theorem qUniversal_old_cellular_relative_chain_from_attaching x
    (hx : IsConnected (orderCx X)) (σ : NeSpx A)
    (z : UF (orderCx (Qpos A X att)) (qNew x) →₀ ℤ)
    (hz : ∀ t ∈ z.support, t.1.2 ∈ ordTriOn InQOld)
    (b : Ch (QLiftedAttaching (qNew (A := A) (att := att) x))) (hb : b ∈ Inc _)
    (hbz : universalNerveChain1 (Comb.bdry2 (uCover (orderCx (Qpos A X att)) (qNew x)) z) =
      cmap Subtype.val b) :
    ∃ c : Ch (QLiftedAttaching (qNew (A := A) (att := att) x)),
      c ∈ Inc _ ∧ lengthProjection 3 c = c ∧ Nerve.bdry c = b ∧
      ∃ y ∈ IncOn (fun p => InQOld (uOrderEnd p)),
        lengthProjection 4 y = y ∧
          universalNerveChain2 z = cmap Subtype.val c + Nerve.bdry y := by
  apply qUniversal_old_relative_chain_from_attaching x hx σ (universalNerveChain2 z)
    (universalNerveChain2_mem_incOn InQOld z hz)
    (universalNerveChain2_lengthProjection z) b hb
  rw [universalNerveChain2_bdry, hbz]

end FiniteChains.Davis

/-! The actual barycentric realization of a descended surface cover in the
original universal order cover. Pending final Lean verification. -/

namespace FiniteChains.Davis
open Mirror Comb
variable {P Q G : Type u} [PartialOrder P] [PartialOrder Q] [Group G]
  (f : NeSpx (cmpRel P) → Q) (hf : Monotone f)
  (c : OrdCocycle Q G) (a : Q) (hc : IsConnected (orderCx Q))
  (hm : Function.Bijective (c.monodromy a))

def descendedSurfaceCocycle : OrdCocycle P G :=
  barycentricCocycle (c.comap f hf)

abbrev DescendedSurfaceCover := (descendedSurfaceCocycle f hf c).Cover

def descendedSurfaceProjection : DescendedSurfaceCover f hf c → P :=
  OrdCocycle.Cover.point

theorem descendedSurfaceProjection_isPosetCover :
    IsPosetCover (descendedSurfaceProjection f hf c) :=
  (descendedSurfaceCocycle f hf c).coverProjection_isPosetCover

def descendedSurfaceSimplex
    (σ : NeSpx (cmpRel (DescendedSurfaceCover f hf c))) : NeSpx (cmpRel P) :=
  barycentricMap (descendedSurfaceProjection f hf c)
    (descendedSurfaceProjection_isPosetCover f hf c).mono σ


theorem descendedSurfaceSimplex_top
    (σ : NeSpx (cmpRel (DescendedSurfaceCover f hf c))) :
    (chainMax σ).point ∈ (descendedSurfaceSimplex f hf c σ).1 :=
  Finset.mem_image.mpr ⟨chainMax σ, chainMax_mem σ, rfl⟩

def barycentricCoverReading
    (σ : NeSpx (cmpRel (DescendedSurfaceCover f hf c))) : G :=
  (chainMax σ).sheet * c.val (f (spx1 (chainMax σ).point))
    (f (descendedSurfaceSimplex f hf c σ))

/-- The top of each lifted simplex fixes the sheet of the whole flag. -/
def barycentricCoverRealization
    (σ : NeSpx (cmpRel (DescendedSurfaceCover f hf c))) : UOrder Q a :=
  c.pointReading a hc hm (f (descendedSurfaceSimplex f hf c σ))
    (barycentricCoverReading f hf c σ)

theorem barycentricCoverRealization_end
    (σ : NeSpx (cmpRel (DescendedSurfaceCover f hf c))) :
    uOrderEnd (barycentricCoverRealization f hf c a hc hm σ) =
      f (descendedSurfaceSimplex f hf c σ) :=
  c.pointReading_end a hc hm _ _

theorem barycentricCoverRealization_read
    (σ : NeSpx (cmpRel (DescendedSurfaceCover f hf c))) :
    c.readVertex a (barycentricCoverRealization f hf c a hc hm σ) =
      barycentricCoverReading f hf c σ :=
  c.pointReading_read a hc hm _ _

theorem barycentricCoverRealization_monotone :
    Monotone (barycentricCoverRealization f hf c a hc hm) := by
  intro σ τ hστ
  have htop := chainMax_monotone hστ
  have hσ : spx1 (chainMax σ).point ≤ descendedSurfaceSimplex f hf c σ := by
    intro p hp
    simp at hp
    subst p
    exact descendedSurfaceSimplex_top f hf c σ
  have hτ : descendedSurfaceSimplex f hf c σ ≤ descendedSurfaceSimplex f hf c τ :=
    (fun f hf c => barycentricMap_monotone _ (descendedSurfaceProjection_isPosetCover f hf c).mono) f hf c hστ
  have hmσ : (chainMax σ).point ∈ (descendedSurfaceSimplex f hf c τ).1 :=
    hτ (descendedSurfaceSimplex_top f hf c σ)
  have hread := edgeHop_read_via (c.comap f hf) htop.1
    (descendedSurfaceSimplex f hf c τ) hmσ (descendedSurfaceSimplex_top f hf c τ)
  have hval : (descendedSurfaceCocycle f hf c).val (chainMax σ).point (chainMax τ).point =
      c.val (f (spx1 (chainMax σ).point)) (f (descendedSurfaceSimplex f hf c τ)) *
        (c.val (f (spx1 (chainMax τ).point)) (f (descendedSurfaceSimplex f hf c τ)))⁻¹ := by
    exact (barycentricCocycle_val (c.comap f hf) htop.1).trans hread
  apply c.pointReading_le a hc hm (hf hτ)
  change ((chainMax σ).sheet * c.val (f (spx1 (chainMax σ).point))
      (f (descendedSurfaceSimplex f hf c σ))) *
      c.val (f (descendedSurfaceSimplex f hf c σ)) (f (descendedSurfaceSimplex f hf c τ)) =
    (chainMax τ).sheet * c.val (f (spx1 (chainMax τ).point))
      (f (descendedSurfaceSimplex f hf c τ))
  calc
    _ = (chainMax σ).sheet * c.val (f (spx1 (chainMax σ).point))
        (f (descendedSurfaceSimplex f hf c τ)) := by rw [mul_assoc, c.comp (hf hσ) (hf hτ)]
    _ = ((chainMax σ).sheet *
        (descendedSurfaceCocycle f hf c).val (chainMax σ).point (chainMax τ).point) *
        c.val (f (spx1 (chainMax τ).point)) (f (descendedSurfaceSimplex f hf c τ)) := by
      rw [hval]
      group
    _ = _ := by rw [htop.2]

end FiniteChains.Davis

namespace FiniteChains.Davis
section
open RACG Comb
variable {V : Type} [DecidableEq V] {A : CommRel V}
def cubeLowerIncl (c : QCube A) :
    Hom (strictOrderCx (Set.Iio c)) (strictOrderCx (QCube A)) :=
  strictOrderCxMap Subtype.val (fun _ _ h => h)

def lowerFacetEdgeChain (c d : QCube A) (hd : d < c)
    (v : V) (hv : v ∈ d.spx) : (strictOrderCx (Set.Iio c)).E →₀ ℤ :=
  Finsupp.single ⟨(⟨cubeNegativeVertex d v, (cubeNegativeVertex_lt d v hv).trans hd⟩,
    ⟨d, hd⟩), cubeNegativeVertex_lt d v hv⟩ 1 -
  Finsupp.single ⟨(⟨cubePositiveVertex d, (cubePositiveVertex_lt d v hv).trans hd⟩,
    ⟨d, hd⟩), cubePositiveVertex_lt d v hv⟩ 1

theorem lowerFacetEdgeChain_projection (c d : QCube A) (hd : d < c)
    (v : V) (hv : v ∈ d.spx) :
    chain1 (cubeLowerIncl c) (lowerFacetEdgeChain c d hd v hv) =
      cubeEdgeSubdivision d v hv := by simp [lowerFacetEdgeChain, map_sub, chain1, cubeLowerIncl, strictOrderCxMap, cubeEdgeSubdivision]

def lowerSquareEdgeBoundary (c : QCube A) (v w : V) (hne : v ≠ w)
    (hs : c.spx = {v, w}) : (strictOrderCx (Set.Iio c)).E →₀ ℤ :=
  lowerFacetEdgeChain c (qCubeFacet c w 0)
    (qCubeFacet_lt c w 0 (by rw [hs]; simp)) v
    (by rw [squareFacet_v_spx c hne hs 0]; simp) -
  lowerFacetEdgeChain c (qCubeFacet c w 1)
    (qCubeFacet_lt c w 1 (by rw [hs]; simp)) v
    (by rw [squareFacet_v_spx c hne hs 1]; simp) -
  lowerFacetEdgeChain c (qCubeFacet c v 0)
    (qCubeFacet_lt c v 0 (by rw [hs]; simp)) w
    (by rw [squareFacet_w_spx c hne hs 0]; simp) +
  lowerFacetEdgeChain c (qCubeFacet c v 1)
    (qCubeFacet_lt c v 1 (by rw [hs]; simp)) w
    (by rw [squareFacet_w_spx c hne hs 1]; simp)

theorem lowerSquareEdgeBoundary_projection (c : QCube A) (v w : V) (hne : v ≠ w)
    (hs : c.spx = {v, w}) :
    chain1 (cubeLowerIncl c) (lowerSquareEdgeBoundary c v w hne hs) =
      cubeSquareEdgeBoundary c v w hne hs := by
  simp [lowerSquareEdgeBoundary, map_add, map_sub, lowerFacetEdgeChain_projection]
  rfl

theorem lowerSquareEdgeBoundary_cycle (c : QCube A) (v w : V) (hne : v ≠ w)
    (hs : c.spx = {v, w}) :
    Comb.bdry1 (strictOrderCx (Set.Iio c)) (lowerSquareEdgeBoundary c v w hne hs) = 0 := by
  apply Finsupp.mapDomain_injective (f := fun x => x.val) Subtype.val_injective
  change chain0 (cubeLowerIncl c) (Comb.bdry1 (strictOrderCx (Set.Iio c))
    (lowerSquareEdgeBoundary c v w hne hs)) = chain0 (cubeLowerIncl c) 0
  rw [← bdry1_chain1, lowerSquareEdgeBoundary_projection, cubeSquareEdgeBoundary_cycle,
    map_zero]

/-- The actual two-cube is filled by its eight nondegenerate barycentric triangles. -/
def cubeSquareSubdivision (c : QCube A) (v w : V) (hne : v ≠ w)
    (hs : c.spx = {v, w}) : (strictOrderCx (QCube A)).F →₀ ℤ :=
  strictTopConeEdgeChain Subtype.val (fun _ _ h => h) c (fun x : Set.Iio c => x.2)
    (lowerSquareEdgeBoundary c v w hne hs)

/-- Its actual strict cellular boundary is precisely the oriented four-facet edge chain. -/
theorem cubeSquareSubdivision_boundary (c : QCube A) (v w : V) (hne : v ≠ w)
    (hs : c.spx = {v, w}) :
    Comb.bdry2 (strictOrderCx (QCube A)) (cubeSquareSubdivision c v w hne hs) =
      cubeSquareEdgeBoundary c v w hne hs := by
  rw [cubeSquareSubdivision, strictTopConeEdgeChain_cycle_boundary _ _ _ _ _
    (lowerSquareEdgeBoundary_cycle c v w hne hs)]
  exact lowerSquareEdgeBoundary_projection c v w hne hs

/-- The square subdivision uses only triangles whose largest cell is that square. -/
theorem cubeSquareSubdivision_eq_zero_off_top (c : QCube A) (v w : V) (hne : v ≠ w)
    (hs : c.spx = {v, w}) (t : (strictOrderCx (QCube A)).F) (ht : t.1.2.2 ≠ c) :
    cubeSquareSubdivision c v w hne hs t = 0 :=
  strictTopConeEdgeChain_eq_zero_off_top _ _ _ _ _ t ht
def squarePositiveFlag (c : QCube A) (a b : V) (hne : a ≠ b)
    (hs : c.spx = {a, b}) (s : ZMod 2) : (strictOrderCx (QCube A)).F :=
  ⟨(cubePositiveVertex (qCubeFacet c a s), qCubeFacet c a s, c),
    cubePositiveVertex_lt _ b (by rw [squareFacet_w_spx c hne hs s]; simp),
    qCubeFacet_lt c a s (by rw [hs]; simp)⟩

def squareNegativeFlag (c : QCube A) (a b : V) (hne : a ≠ b)
    (hs : c.spx = {a, b}) (s : ZMod 2) : (strictOrderCx (QCube A)).F :=
  ⟨(cubeNegativeVertex (qCubeFacet c a s) b, qCubeFacet c a s, c),
    cubeNegativeVertex_lt _ b (by rw [squareFacet_w_spx c hne hs s]; simp),
    qCubeFacet_lt c a s (by rw [hs]; simp)⟩

/-- Every strict triangle with this square as its top cell is one of the eight actual flags. -/
theorem squareFlags_exhaustive (c : QCube A) (v w : V) (hne : v ≠ w)
    (hs : c.spx = {v, w}) (t : (strictOrderCx (QCube A)).F) (ht : t.1.2.2 = c) :
    ∃ s,
      t = squarePositiveFlag c v w hne hs s ∨
      t = squareNegativeFlag c v w hne hs s ∨
      t = squarePositiveFlag c w v (Ne.symm hne) (by simpa [Finset.pair_comm] using hs) s ∨
      t = squareNegativeFlag c w v (Ne.symm hne) (by simpa [Finset.pair_comm] using hs) s := by
  obtain ⟨⟨x, y, z⟩, hxy, hyz⟩ := t
  change z = c at ht
  subst z
  change x < y at hxy
  change y < c at hyz
  have hc : c.spx.card = 2 := by rw [hs]; simp [hne]
  have hy : y.spx.card = 1 := by
    have hx := qCube_card_lt_of_lt hxy
    have hy := qCube_card_lt_of_lt hyz
    omega
  obtain ⟨a, ha, hface⟩ := exists_qCube_zero_or_one_facet y c hyz.le (by omega)
  rw [hs, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · rcases hface with rfl | rfl
    · rcases qCube_vertex_below_edge x _ hxy w (squareFacet_w_spx c hne hs 0) with rfl | rfl
      · tauto
      · aesop
    · rcases qCube_vertex_below_edge x _ hxy w (squareFacet_w_spx c hne hs 1) with rfl | rfl
      · tauto
      · aesop
  · rcases hface with rfl | rfl
    · rcases qCube_vertex_below_edge x _ hxy v (squareFacet_v_spx c hne hs 0) with rfl | rfl
      · aesop
      · aesop
    · rcases qCube_vertex_below_edge x _ hxy v (squareFacet_v_spx c hne hs 1) with rfl | rfl
      · aesop
      · aesop

def squareEndpointFlag (c : QCube A) a b (hne : a ≠ b)
    (hs : c.spx = {a, b}) (i : ZMod 2 × Bool) : (strictOrderCx (QCube A)).F :=
  if i.2 then squarePositiveFlag c a b hne hs i.1 else squareNegativeFlag c a b hne hs i.1

theorem squareEndpointFlag_injective (c : QCube A) (a b : V) (hne : a ≠ b)
    (hs : c.spx = {a, b}) : Function.Injective (squareEndpointFlag c a b hne hs) := by
  intro ⟨s, e⟩ ⟨t, f⟩ h
  have hm := congrArg (fun z => z.1.2.1.sgn a) h
  have hv := congrArg (fun z => z.1.1.sgn b) h
  have hb (r : ZMod 2) :=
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

theorem squareEndpointFlag_middle (c : QCube A) (a b : V) (hne : a ≠ b)
    (hs : c.spx = {a, b}) (i : ZMod 2 × Bool) :
    (squareEndpointFlag c a b hne hs i).1.2.1 = qCubeFacet c a i.1 := by
  obtain ⟨s, e⟩ := i
  cases e <;> rfl

/-- A finite index for all eight actual flags: facet direction, fixed sign, endpoint. -/
def squareFlag (c : QCube A) a b (hne : a ≠ b)
    (hs : c.spx = {a, b}) (i : Bool × ZMod 2 × Bool) : (strictOrderCx (QCube A)).F :=
  if i.1 then squareEndpointFlag c a b hne hs i.2 else
    squareEndpointFlag c b a (Ne.symm hne) (by simpa [Finset.pair_comm] using hs) i.2

theorem squareFlag_injective (c : QCube A) (a b : V) (hne : a ≠ b)
    (hs : c.spx = {a, b}) : Function.Injective (squareFlag c a b hne hs) := by
  intro ⟨e, i⟩ ⟨f, j⟩ h
  have hcross (i j : ZMod 2 × Bool) :
      squareEndpointFlag c a b hne hs i ≠
        squareEndpointFlag c b a (Ne.symm hne) (by simpa [Finset.pair_comm] using hs) j := by
    intro he
    have hm := congrArg (fun t => t.1.2.1.spx) he
    rw [squareEndpointFlag_middle, squareEndpointFlag_middle,
      squareFacet_w_spx c hne hs, squareFacet_v_spx c hne hs] at hm
    exact hne (Finset.singleton_inj.mp hm).symm
  cases e <;> cases f
  · have hij := squareEndpointFlag_injective c b a (Ne.symm hne)
      (by simpa [Finset.pair_comm] using hs) h
    exact Prod.ext rfl hij
  · tauto
  · tauto
  · exact Prod.ext rfl (squareEndpointFlag_injective c a b hne hs h)

/-- The finite index covers every strict triangle topped by the chosen square. -/
theorem squareFlag_surjective_on_top (c : QCube A) (a b : V) (hne : a ≠ b)
    (hs : c.spx = {a, b}) (t : (strictOrderCx (QCube A)).F) (ht : t.1.2.2 = c) :
    ∃ i, squareFlag c a b hne hs i = t := by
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

theorem squareFlagCoordinates_apply (c : QCube A) (a b : V) (hne : a ≠ b)
    (hs : c.spx = {a, b}) (z : (strictOrderCx (QCube A)).F →₀ ℤ)
    (i : Bool × ZMod 2 × Bool) :
    squareFlagCoordinates c a b hne hs z i = z (squareFlag c a b hne hs i) := rfl

/-- Every actual chain supported on this square is recovered from its eight coefficients. -/
theorem squareFlagCoordinates_reconstruct (c : QCube A) (a b : V) (hne : a ≠ b)
    (hs : c.spx = {a, b}) (z : (strictOrderCx (QCube A)).F →₀ ℤ)
    (hz : ∀ t ∈ z.support, t.1.2.2 = c) :
    Finsupp.mapDomain (squareFlag c a b hne hs)
      (squareFlagCoordinates c a b hne hs z) = z := by
  apply Finsupp.mapDomain_comapDomain _ (squareFlag_injective c a b hne hs)
  intro t ht
  grind [squareFlag_surjective_on_top]

theorem squareFlagCoordinates_single (c : QCube A) (a b : V) (hne : a ≠ b)
    (hs : c.spx = {a, b}) (i : Bool × ZMod 2 × Bool) (n : ℤ) :
    squareFlagCoordinates c a b hne hs (Finsupp.single (squareFlag c a b hne hs i) n) =
      Finsupp.single i n :=
  Finsupp.comapDomain_single _ _ _ (squareFlag_injective c a b hne hs).injOn

/-- The signed coefficient vector of the genuine square subdivision. -/
theorem squareFlagCoordinates_subdivision (c : QCube A) (a b : V) (hne : a ≠ b)
    (hs : c.spx = {a, b}) :
    squareFlagCoordinates c a b hne hs (cubeSquareSubdivision c a b hne hs) =
      Finsupp.single (false, 0, false) 1 - Finsupp.single (false, 0, true) 1 -
      (Finsupp.single (false, 1, false) 1 - Finsupp.single (false, 1, true) 1) -
      (Finsupp.single (true, 0, false) 1 - Finsupp.single (true, 0, true) 1) +
      (Finsupp.single (true, 1, false) 1 - Finsupp.single (true, 1, true) 1) := by
  let sf := squareFlag c a b hne hs
  have h : cubeSquareSubdivision c a b hne hs =
      Finsupp.single (sf (false, 0, false)) 1 - Finsupp.single (sf (false, 0, true)) 1 -
      (Finsupp.single (sf (false, 1, false)) 1 - Finsupp.single (sf (false, 1, true)) 1) -
      (Finsupp.single (sf (true, 0, false)) 1 - Finsupp.single (sf (true, 0, true)) 1) +
      (Finsupp.single (sf (true, 1, false)) 1 - Finsupp.single (sf (true, 1, true)) 1) := by
    simp [sf, squareFlag, squareEndpointFlag, cubeSquareSubdivision, lowerSquareEdgeBoundary,
      lowerFacetEdgeChain, strictTopConeEdgeChain, strictTopConeEdgeTriangle,
      squarePositiveFlag, squareNegativeFlag]
  rw [h]
  simp [sf, map_add, map_sub, squareFlagCoordinates_single]

def squareFlagSign (i : Bool × ZMod 2 × Bool) : ℤ :=
  (if i.1 then -1 else 1) * (if i.2.1 = 0 then 1 else -1) *
    (if i.2.2 then -1 else 1)

theorem squareSubdivision_flag_coefficient (c : QCube A) (a b : V) (hne : a ≠ b)
    (hs : c.spx = {a, b}) (i : Bool × ZMod 2 × Bool) :
    cubeSquareSubdivision c a b hne hs (squareFlag c a b hne hs i) = squareFlagSign i := by
  rw [← squareFlagCoordinates_apply, squareFlagCoordinates_subdivision]
  obtain ⟨e, s, f⟩ := i
  cases e <;> fin_cases s <;> cases f <;>
    norm_num [squareFlagSign, Finsupp.single_apply, Prod.mk.injEq]

def squareCorner (c : QCube A) (a b : V) (s t : ZMod 2) : QCube A :=
  qCubeFacet (qCubeFacet c a s) b t

@[simp] theorem squareCorner_sgn_left (c : QCube A) (a b : V) (hne : a ≠ b)
    (s t : ZMod 2) : (squareCorner c a b s t).sgn a = s := by
  simp [squareCorner, qCubeFacet, hne]

@[simp] theorem squareCorner_sgn_right (c : QCube A) (a b : V)
    (s t : ZMod 2) : (squareCorner c a b s t).sgn b = t := by
  simp [squareCorner]

theorem squareCorner_spx (c : QCube A) (a b : V) (hne : a ≠ b)
    (hs : c.spx = {a, b}) (s t : ZMod 2) : (squareCorner c a b s t).spx = ∅ := by
  change (c.spx.erase a).erase b = ∅
  simp [hs, hne]

theorem squareCorner_lt (c : QCube A) (a b : V) (hne : a ≠ b)
    (hs : c.spx = {a, b}) (s t : ZMod 2) : squareCorner c a b s t < c :=
  (qCubeFacet_lt _ b t (by rw [squareFacet_w_spx c hne hs s]; simp)).trans
    (qCubeFacet_lt c a s (by rw [hs]; simp))

theorem squareCorner_injective (c : QCube A) (a b : V) (hne : a ≠ b) :
    Function.Injective (fun i : ZMod 2 × ZMod 2 => squareCorner c a b i.1 i.2) := by
  intro ⟨s, t⟩ ⟨u, v⟩ h
  grind [squareCorner_sgn_left, squareCorner_sgn_right, Prod.ext]

theorem squareCorner_positive (c : QCube A) (a b : V) (hne : a ≠ b)
    (hs : c.spx = {a, b}) (s : ZMod 2) :
    squareCorner c a b s 0 = cubePositiveVertex (qCubeFacet c a s) :=
  qCubeFacet_zero_of_singleton _ b (squareFacet_w_spx c hne hs s)

theorem squareCorner_negative (c : QCube A) (a b : V) (hne : a ≠ b)
    (hs : c.spx = {a, b}) (s : ZMod 2) :
    squareCorner c a b s 1 = cubeNegativeVertex (qCubeFacet c a s) b :=
  qCubeFacet_one_of_singleton _ b (squareFacet_w_spx c hne hs s)

theorem squareCorner_swap (c : QCube A) (a b : V) (hne : a ≠ b) (s t : ZMod 2) :
    squareCorner c a b s t = squareCorner c b a t s :=
  qCubeFacet_comm c hne s t

def squareFacetIndex (c : QCube A) (a b : V) (i : Bool × ZMod 2) : QCube A :=
  if i.1 then qCubeFacet c a i.2 else qCubeFacet c b i.2

theorem squareFacetIndex_spx (c : QCube A) (a b : V) (hne : a ≠ b)
    (hs : c.spx = {a, b}) (i : Bool × ZMod 2) :
    (squareFacetIndex c a b i).spx = if i.1 then {b} else {a} := by
  obtain ⟨e, s⟩ := i
  cases e
  · exact squareFacet_v_spx c hne hs s
  · exact squareFacet_w_spx c hne hs s

theorem squareFacetIndex_lt (c : QCube A) (a b : V) (hs : c.spx = {a, b})
    (i : Bool × ZMod 2) : squareFacetIndex c a b i < c := by
  obtain ⟨e, s⟩ := i
  cases e
  · exact qCubeFacet_lt c b s (by rw [hs]; simp)
  · exact qCubeFacet_lt c a s (by rw [hs]; simp)

theorem squareFacetIndex_injective (c : QCube A) (a b : V) (hne : a ≠ b)
    (hs : c.spx = {a, b}) : Function.Injective (squareFacetIndex c a b) := by
  intro ⟨e, s⟩ ⟨f, t⟩ h
  have hf := congrArg QCube.spx h
  rw [squareFacetIndex_spx c a b hne hs, squareFacetIndex_spx c a b hne hs] at hf
  cases e <;> cases f
  · have he := congrArg (fun d => d.sgn b) h
    have hst : s = t := by simpa [squareFacetIndex] using he
    exact Prod.ext rfl hst
  · simp_all
  · simp_all
  · have he := congrArg (fun d => d.sgn a) h
    have hst : s = t := by simpa [squareFacetIndex] using he
    exact Prod.ext rfl hst

abbrev SquareRadialIndex := (Bool × ZMod 2) ⊕ (ZMod 2 × ZMod 2)

def squareRadialCell (c : QCube A) (a b : V) : SquareRadialIndex → QCube A
  | .inl i => squareFacetIndex c a b i
  | .inr i => squareCorner c a b i.1 i.2

theorem squareRadialCell_injective (c : QCube A) (a b : V) (hne : a ≠ b)
    (hs : c.spx = {a, b}) : Function.Injective (squareRadialCell c a b) := by
  intro i j h
  have hf := congrArg (fun d => d.spx.card) h
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (squareFacetIndex_injective c a b hne hs h)
    | inr j =>
      simp [squareRadialCell, squareFacetIndex_spx c a b hne hs,
        squareCorner_spx c a b hne hs, Finset.card_empty] at hf
      split_ifs at hf <;> simp at hf
  | inr i =>
    cases j with
    | inl j =>
      simp [squareRadialCell, squareFacetIndex_spx c a b hne hs,
        squareCorner_spx c a b hne hs, Finset.card_empty] at hf
      split_ifs at hf <;> simp at hf
    | inr j => exact congrArg Sum.inr (squareCorner_injective c a b hne h)

def squareRadialEdge (c : QCube A) a b (hne : a ≠ b)
    (hs : c.spx = {a, b}) (i : SquareRadialIndex) : (strictOrderCx (QCube A)).E :=
  ⟨(squareRadialCell c a b i, c), by
    cases i with
    | inl i => exact squareFacetIndex_lt c a b hs i
    | inr i => exact squareCorner_lt c a b hne hs i.1 i.2⟩

theorem squareRadialEdge_injective (c : QCube A) (a b : V) (hne : a ≠ b)
    (hs : c.spx = {a, b}) : Function.Injective (squareRadialEdge c a b hne hs) := by
  intro i j h
  exact squareRadialCell_injective c a b hne hs
    (congrArg (fun e => e.1.1) h)

def squareFlagCornerIndex (i : Bool × ZMod 2 × Bool) : ZMod 2 × ZMod 2 :=
  if i.1 then (i.2.1, if i.2.2 then 0 else 1) else
    (if i.2.2 then 0 else 1, i.2.1)

theorem squareFlag_middle (c : QCube A) (a b : V) (hne : a ≠ b)
    (hs : c.spx = {a, b}) (i : Bool × ZMod 2 × Bool) :
    (squareFlag c a b hne hs i).1.2.1 = squareFacetIndex c a b (i.1, i.2.1) := by
  obtain ⟨e, s, f⟩ := i
  cases e <;> cases f <;> rfl

theorem squareFlag_top (c : QCube A) (a b : V) (hne : a ≠ b)
    (hs : c.spx = {a, b}) (i : Bool × ZMod 2 × Bool) :
    (squareFlag c a b hne hs i).1.2.2 = c := by
  obtain ⟨e, s, f⟩ := i
  cases e <;> cases f <;> rfl

theorem squareFlag_vertex (c : QCube A) (a b : V) (hne : a ≠ b)
    (hs : c.spx = {a, b}) (i : Bool × ZMod 2 × Bool) :
    (squareFlag c a b hne hs i).1.1 =
      squareCorner c a b (squareFlagCornerIndex i).1 (squareFlagCornerIndex i).2 := by
  obtain ⟨e, s, f⟩ := i
  cases e <;> cases f
  · exact (squareCorner_negative c b a (Ne.symm hne)
      (by simpa [Finset.pair_comm] using hs) s).symm.trans
      (squareCorner_swap c b a (Ne.symm hne) s 1)
  · exact (squareCorner_positive c b a (Ne.symm hne)
      (by simpa [Finset.pair_comm] using hs) s).symm.trans
      (squareCorner_swap c b a (Ne.symm hne) s 0)
  · exact (squareCorner_negative c a b hne hs s).symm
  · exact (squareCorner_positive c a b hne hs s).symm

def squareRadialCoordinates (c : QCube A) a b (hne : a ≠ b)
    (hs : c.spx = {a, b}) : ((strictOrderCx (QCube A)).E →₀ ℤ) →ₗ[ℤ]
      (SquareRadialIndex →₀ ℤ) :=
  Finsupp.lcomapDomain (squareRadialEdge c a b hne hs)
    (squareRadialEdge_injective c a b hne hs)

theorem squareRadialCoordinates_single (c : QCube A) (a b : V) (hne : a ≠ b)
    (hs : c.spx = {a, b}) (i : SquareRadialIndex) (n : ℤ) :
    squareRadialCoordinates c a b hne hs (Finsupp.single (squareRadialEdge c a b hne hs i) n) =
      Finsupp.single i n :=
  Finsupp.comapDomain_single _ _ _ (squareRadialEdge_injective c a b hne hs).injOn

theorem squareRadialCoordinates_off_top (c : QCube A) (a b : V) (hne : a ≠ b)
    (hs : c.spx = {a, b}) (e : (strictOrderCx (QCube A)).E) (he : e.1.2 ≠ c) (n : ℤ) :
    squareRadialCoordinates c a b hne hs (Finsupp.single e n) = 0 := by
  ext i
  change Finsupp.single e n (squareRadialEdge c a b hne hs i) = 0
  have hne : e ≠ squareRadialEdge c a b hne hs i := by
    intro h
    exact he (congrArg (fun e => e.1.2) h)
  simp [hne]

def squareInternalBoundary : ((Bool × ZMod 2 × Bool) →₀ ℤ) →ₗ[ℤ]
    (SquareRadialIndex →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun i => Finsupp.single (.inl (i.1, i.2.1)) 1 -
    Finsupp.single (.inr (squareFlagCornerIndex i)) 1)

/-- Each actual flag contributes its facet radial edge minus its corner radial edge. -/
theorem squareFlag_internal_boundary (c : QCube A) (a b : V) (hne : a ≠ b)
    (hs : c.spx = {a, b}) (i : Bool × ZMod 2 × Bool) :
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
  have h01 : e01.1.2 ≠ c := by grind [squareFlag_middle, squareFacetIndex_lt]
  have hb : Comb.bdry2 (strictOrderCx (QCube A)) (Finsupp.single t 1) =
      Finsupp.single e01 1 + Finsupp.single e12 1 - Finsupp.single e02 1 := by
    rw [Comb.bdry2_single (X := strictOrderCx (QCube A)), one_smul]
    simp [strictOrderCx, pathChain, e01, e12, e02]
    abel
  grind [squareRadialCoordinates_off_top, squareRadialCoordinates_single, zero_add]

/-- The finite radial matrix is obtained by the actual strict cellular boundary. -/
theorem squareInternalBoundary_naturality c a b hne
    hs z :
    squareRadialCoordinates c a b hne hs
      (Comb.bdry2 (strictOrderCx (QCube A))
        (Finsupp.mapDomain (squareFlag c a b hne hs) z)) = squareInternalBoundary z := by
  induction z using Finsupp.induction_linear with
  | single i n =>
      rw [Finsupp.mapDomain_single]
      have hn : Finsupp.single (squareFlag c a b hne hs i) n =
          n • Finsupp.single (squareFlag c a b hne hs i) 1 := by simp
      rw [hn, map_smul, map_smul, squareFlag_internal_boundary, squareInternalBoundary,
        Finsupp.linearCombination_single]

  | _ => simp_all [Finsupp.mapDomain_add, map_add]
end

section
open RACG Comb
theorem squareInternalBoundary_facet z
    e s :
    squareInternalBoundary z (.inl (e, s)) = z (e, s, false) + z (e, s, true) := by
  induction z using Finsupp.induction_linear with
  | single i n =>
      obtain ⟨f, t, b⟩ := i
      cases e <;> cases f <;> fin_cases s <;> fin_cases t <;> cases b <;>
        simp [squareInternalBoundary, Prod.mk.injEq]

  | _ => grind [Finsupp.add_apply]
theorem squareInternalBoundary_vertex z
    s t :
    squareInternalBoundary z (.inr (s, t)) =
      -(z (true, s, decide (t = 0)) + z (false, t, decide (s = 0))) := by
  induction z using Finsupp.induction_linear with
  | single i n =>
      obtain ⟨e, r, b⟩ := i
      cases e <;> fin_cases r <;> cases b <;> fin_cases s <;> fin_cases t <;>
        simp [squareInternalBoundary, squareFlagCornerIndex, Prod.mk.injEq]

  | _ => grind [Finsupp.add_apply]
theorem squareInternalBoundary_kernel z
    (hz : squareInternalBoundary z = 0) :
    ∀ i, z i = z (false, 0, false) * squareFlagSign i := by
  have hf00 := congrArg (fun w => w (.inl (false, 0))) hz
  have hf01 := congrArg (fun w => w (.inl (false, 1))) hz
  have hf10 := congrArg (fun w => w (.inl (true, 0))) hz
  have hf11 := congrArg (fun w => w (.inl (true, 1))) hz
  have hv00 := congrArg (fun w => w (.inr (0, 0))) hz
  have hv10 := congrArg (fun w => w (.inr (1, 0))) hz
  have hv01 := congrArg (fun w => w (.inr (0, 1))) hz
  simp [squareInternalBoundary_facet, Finsupp.zero_apply] at hf00 hf01 hf10 hf11
  simp [squareInternalBoundary_vertex, Finsupp.zero_apply] at hv00 hv10 hv01
  norm_num at hv00 hv10 hv01
  rintro ⟨e, s, f⟩
  cases e <;> fin_cases s <;> cases f <;> simp [squareFlagSign] <;> norm_num <;> omega

/-- An actual square-supported chain with zero internal boundary is its coefficient times
that square's genuine strict subdivision. -/
theorem squareChain_eq_scalar_subdivision {V : Type} [DecidableEq V] {A : CommRel V}
    (c : QCube A) (a b : V) (hne : a ≠ b) (hs : c.spx = {a, b})
    (z : (strictOrderCx (QCube A)).F →₀ ℤ)
    (hz : ∀ t ∈ z.support, t.1.2.2 = c)
    (hint : squareRadialCoordinates c a b hne hs
      (Comb.bdry2 (strictOrderCx (QCube A)) z) = 0) :
    z = z (squareFlag c a b hne hs (false, 0, false)) • cubeSquareSubdivision c a b hne hs := by
  let r := squareFlagCoordinates c a b hne hs z
  have hr : squareInternalBoundary r = 0 := by
    rw [← squareInternalBoundary_naturality c a b hne hs r, squareFlagCoordinates_reconstruct c a b hne hs z hz]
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
end

section
open RACG Comb
variable {V : Type} [DecidableEq V] {A : CommRel V}
theorem threeFacet_uv_spx (c : QCube A) {u v w : V}
    (huw : u ≠ w) (hvw : v ≠ w) (hs : c.spx = {u, v, w}) (s : ZMod 2) :
    (qCubeFacet c w s).spx = {u, v} := by
  ext x
  simp [qCubeFacet, hs, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  grind

theorem threeFacet_uw_spx (c : QCube A) {u v w : V}
    (huv : u ≠ v) (hvw : v ≠ w) (hs : c.spx = {u, v, w}) (s : ZMod 2) :
    (qCubeFacet c v s).spx = {u, w} := by grind [threeFacet_uv_spx]

theorem threeFacet_vw_spx (c : QCube A) {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hs : c.spx = {u, v, w}) (s : ZMod 2) :
    (qCubeFacet c u s).spx = {v, w} := by grind [threeFacet_uv_spx]

def cubeThreeSquareBoundary (c : QCube A) u v w
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hs : c.spx = {u, v, w}) :
    (strictOrderCx (QCube A)).F →₀ ℤ :=
  cubeSquareSubdivision (qCubeFacet c w 0) u v huv (threeFacet_uv_spx c huw hvw hs 0) -
  cubeSquareSubdivision (qCubeFacet c w 1) u v huv (threeFacet_uv_spx c huw hvw hs 1) -
  cubeSquareSubdivision (qCubeFacet c v 0) u w huw (threeFacet_uw_spx c huv hvw hs 0) +
  cubeSquareSubdivision (qCubeFacet c v 1) u w huw (threeFacet_uw_spx c huv hvw hs 1) +
  cubeSquareSubdivision (qCubeFacet c u 0) v w hvw (threeFacet_vw_spx c huv huw hs 0) -
  cubeSquareSubdivision (qCubeFacet c u 1) v w hvw (threeFacet_vw_spx c huv huw hs 1)
end

section
open RACG Comb
variable {V : Type} [DecidableEq V] [Fintype V] [LinearOrder V] {A : CommRel V}
theorem qCubeFacet_incidence_zero (c : QCube A) (v : V) :
    incid (qCubeToCoordinate (qCubeFacet c v 0)) v =
      (-1 : ℤ) ^ ((c.spx.erase v).filter (fun i => i < v)).card := by
  simp [incid, freeSet_qCubeToCoordinate, qCubeToCoordinate, qCubeFacet, CubeCoord.sgn]

theorem qCubeFacet_incidence_one (c : QCube A) (v : V) :
    incid (qCubeToCoordinate (qCubeFacet c v 1)) v =
      -((-1 : ℤ) ^ ((c.spx.erase v).filter (fun i => i < v)).card) := by
  simp [incid, freeSet_qCubeToCoordinate, qCubeToCoordinate, qCubeFacet, CubeCoord.sgn]

/-- The six signs of an actual three-cube in decreasing coordinate order. -/
theorem threeFacet_incidence_zero (c : QCube A) {u v w : V}
    (huv : v < u) (hvw : w < v) (hs : c.spx = {u, v, w}) :
    incid (qCubeToCoordinate (qCubeFacet c w 0)) w = 1 ∧
    incid (qCubeToCoordinate (qCubeFacet c v 0)) v = -1 ∧
    incid (qCubeToCoordinate (qCubeFacet c u 0)) u = 1 := by
  have huw := hvw.trans huv
  have he : ({v, w} : Finset V).erase u = {v, w} :=
    Finset.erase_eq_of_notMem (by simp [Ne.symm huv.ne, Ne.symm huw.ne])
  simp [qCubeFacet_incidence_zero, hs, Finset.filter_erase, Finset.filter_insert, Finset.filter_singleton,
    huv, hvw, huw, not_lt_of_ge huv.le, not_lt_of_ge hvw.le, not_lt_of_ge huw.le,
    he, Ne.symm hvw.ne]

theorem threeFacet_incidence_one (c : QCube A) {u v w : V}
    (huv : v < u) (hvw : w < v) (hs : c.spx = {u, v, w}) :
    incid (qCubeToCoordinate (qCubeFacet c w 1)) w = -1 ∧
    incid (qCubeToCoordinate (qCubeFacet c v 1)) v = 1 ∧
    incid (qCubeToCoordinate (qCubeFacet c u 1)) u = -1 := by
  obtain ⟨hw, hv, hu⟩ := threeFacet_incidence_zero c huv hvw hs
  simp_all [qCubeFacet_incidence_zero, qCubeFacet_incidence_one]
end

section
open Comb
variable {κ ι P Q : Type} {M : ℕ} [NeZero M] [PartialOrder P] [PartialOrder Q]
  {vc : Fin M → κ} {ec : Fin M → ι} (hc : Compat vc ec)
  (f : P → SCell vc ec hc) (hf : IsPosetCover f)
namespace CoveredPolygon
variable {v : PolygonCoverPole hc f} (D E : CoveredPolygon hc f v)

include hf in
/-- All positions in a lifted polygon are forced by its centre, including the
identified boundary positions. This removes all dependence on interval choices. -/
theorem fundamental_unique : D.fundamental = E.fundamental := by
  have hR := funext fun p => hf.up_inj (D.cr p) (E.cr p)
    ((D.projR p).trans (E.projR p).symm)
  have hI := funext fun p => hf.up_inj
    ((D.cr p).trans (D.ri p)) ((E.cr p).trans (E.ri p))
    ((D.projI p).trans (E.projI p).symm)
  have hW := funext fun p => hf.down_inj (D.wr p)
    (by rw [hR]; exact E.wr p) ((D.projW p).trans (E.projW p).symm)
  have hF := funext fun p => hf.down_inj (D.fi p)
    (by rw [hI]; exact E.fi p) ((D.projF p).trans (E.projF p).symm)
  have hT2 := funext fun p => hf.up_inj (D.ft2 p)
    (by rw [hF]; exact E.ft2 p) ((D.projT2 p).trans (E.projT2 p).symm)
  have hV := funext fun p => hf.down_inj
    ((D.vd p).trans (D.dt2 p))
    (by rw [hT2]; exact (E.vd p).trans (E.dt2 p))
    ((D.projV p).trans (E.projV p).symm)
  have hD := funext fun p => hf.down_inj (D.dt2 p)
    (by rw [hT2]; exact E.dt2 p) ((D.projD p).trans (E.projD p).symm)
  have hG := funext fun p => hf.down_inj (D.gt2 p)
    (by rw [hT2]; exact E.gt2 p) ((D.projG p).trans (E.projG p).symm)
  have hT1 := funext fun p => hf.up_inj (D.gt1 p)
    (by rw [hG]; exact E.gt1 p) ((D.projT1 p).trans (E.projT1 p).symm)
  have hE := funext fun p => hf.down_inj (D.et1 p)
    (by rw [hT1]; exact E.et1 p) ((D.projE p).trans (E.projE p).symm)
  simp_all [fundamental, sector]

include hf in
theorem cellularFundamental_unique : D.cellularFundamental = E.cellularFundamental := by grind [cellularFundamental, fundamental_unique]

variable (g : Q → SCell vc ec hc) (h : P → Q) (hm : Monotone h)
  (hp : ∀ p, g (h p) = f p)

def mapPole : PolygonCoverPole hc g := ⟨h v.1, (hp v.1).trans v.2⟩

/-- Mapping every actual polygon position through a map of covers preserves
the complete disk diagram. -/
def map : CoveredPolygon hc g (mapPole hc f g h hp (v := v)) where
  V := h ∘ D.V
  W := h ∘ D.W
  E := h ∘ D.E
  D := h ∘ D.D
  G := h ∘ D.G
  F := h ∘ D.F
  R := h ∘ D.R
  T1 := h ∘ D.T1
  T2 := h ∘ D.T2
  I := h ∘ D.I
  projV p := (hp _).trans (D.projV p)
  projW p := (hp _).trans (D.projW p)
  projE p := (hp _).trans (D.projE p)
  projD p := (hp _).trans (D.projD p)
  projG p := (hp _).trans (D.projG p)
  projF p := (hp _).trans (D.projF p)
  projR p := (hp _).trans (D.projR p)
  projT1 p := (hp _).trans (D.projT1 p)
  projT2 p := (hp _).trans (D.projT2 p)
  projI p := (hp _).trans (D.projI p)
  ve p := hm (D.ve p)
  v1e p := hm (D.v1e p)
  vd p := hm (D.vd p)
  wd p := hm (D.wd p)
  vg p := hm (D.vg p)
  w1g p := hm (D.w1g p)
  wf p := hm (D.wf p)
  w1f p := hm (D.w1f p)
  cr p := hm (D.cr p)
  wr p := hm (D.wr p)
  et1 p := hm (D.et1 p)
  d1t1 p := hm (D.d1t1 p)
  gt1 p := hm (D.gt1 p)
  gt2 p := hm (D.gt2 p)
  ft2 p := hm (D.ft2 p)
  dt2 p := hm (D.dt2 p)
  ri p := hm (D.ri p)
  fi p := hm (D.fi p)
  r1i p := hm (D.r1i p)

theorem map_fundamental :
    (D.map hc f g h hm hp).fundamental = Nerve.cmap h D.fundamental := by
  simp [fundamental, sector, map, triangleFlagChain, map_add, map_sub, map_sum,
    Nerve.cmap_of, List.map_cons, List.map_nil, Function.comp_apply, mapPole]

theorem map_cellularFundamental hs :
    (D.map hc f g h hm hp).cellularFundamental =
      chain2 (strictOrderCxMap h hs) D.cellularFundamental := by
  have he : decodeOrdNerve2 ((D.map hc f g h hm hp).fundamental) =
      chain2 (orderCxMap h hs.monotone) (decodeOrdNerve2 D.fundamental) := by
    apply ordNerveChain2_injective
    rw [ordNerveChain2_decode (D.map hc f g h hm hp).fundamental_mem_inc,
      (D.map hc f g h hm hp).fundamental_degree, ordNerveChain2_chain2,
      ordNerveChain2_decode D.fundamental_mem_inc, D.fundamental_degree,
      map_fundamental]
  simp_all [cellularFundamental, normalizeOrdChain2_strict_map]

end CoveredPolygon

/-- Canonical lifted polygon fillings are natural under genuine strict maps of
surface covers. No equivariant choice is imposed on interval lifts. -/
theorem polygonCoverFilling_map
    (g : Q → SCell vc ec hc) hg
    (h : P → Q) hs (hp : ∀ p, g (h p) = f p)
    v :
    chain2 (strictOrderCxMap h hs) (polygonCoverFilling hc f hf v) =
      polygonCoverFilling hc g hg ⟨h v.1, (hp v.1).trans v.2⟩ := by
  let D := coveredPolygon hc f hf v
  rw [show polygonCoverFilling hc f hf v = D.cellularFundamental from rfl,
    ← CoveredPolygon.map_cellularFundamental hc f D g h hs.monotone hp hs]
  exact CoveredPolygon.cellularFundamental_unique hc g hg _ _

/-- With an actual transitive deck parametrization of the pole fibre, the
finite sheet coefficient is precisely a group-ring multiple of one canonical
polygon filling. -/
theorem polygonRelative_eq_deck_sum (hd : PolygonData vc ec)
    {G : Type} [Group G] (deck : G → P ≃o P)
    (hdeck : ∀ g p, f (deck g p) = f p)
    (v : PolygonCoverPole hc f) (e : G ≃ PolygonCoverPole hc f)
    (he : ∀ g, (e g).1 = deck g v.1)
    (c : StrictOrdTri P →₀ ℤ) (hrel : PolygonRelativeChain hc f c) :
    c = Finsupp.linearCombination ℤ
      (fun g => chain2 (strictOrderCxMap (deck g) (deck g).strictMono)
        (polygonCoverFilling hc f hf v))
      (polygonCoverGroupCoefficient hc f hf e.symm c).coeff := by
  have hsum (a : PolygonCoverPole hc f →₀ ℤ) :
      polygonCoverReconstruct hc f hf a = Finsupp.linearCombination ℤ
        (fun g => chain2 (strictOrderCxMap (deck g) (deck g).strictMono)
          (polygonCoverFilling hc f hf v)) (Finsupp.mapDomain e.symm a) := by
    induction a using Finsupp.induction_linear with
    | single w n =>
      rw [polygonCoverReconstruct, Finsupp.linearCombination_single,
        Finsupp.mapDomain_single, Finsupp.linearCombination_single,
        polygonCoverFilling_map hc f hf f hf (deck (e.symm w))
          (deck (e.symm w)).strictMono (hdeck (e.symm w)) v]
      apply congrArg (fun x => n • polygonCoverFilling hc f hf x)
      ext
      have hh := he (e.symm w)
      simp_all
    | _ => simp_all
  exact (polygonRelative_reconstruct hc f hf hd c hrel).trans
    (hsum (polygonCoverPoleCoefficients hc f hf c))
end

end FiniteChains.Davis

/-! The boundary of the explicit subdivided polygon is its actual lifted
boundary path, with all sheets retained. Pending final Lean verification. -/

namespace FiniteChains.Davis.CoveredPolygon
open Mirror Comb
variable {κ ι P : Type} {M : ℕ} [NeZero M] [PartialOrder P]
  {vc : Fin M → κ} {ec : Fin M → ι} (hc : Compat vc ec)
  (f : P → SCell vc ec hc) (hf : IsPosetCover f)
  {v : PolygonCoverPole hc f} (D : CoveredPolygon hc f v)

def subdivisionBoundaryEdge (p : Fin M) :
    List ((orderCx (NeSpx (cmpRel P))).E × Bool) :=
  edgeHop (D.ve p) ++ revPath (edgeHop (D.v1e p))

theorem subdivisionBoundaryEdge_isPath p :
    IsPath (orderCx (NeSpx (cmpRel P))).src (orderCx (NeSpx (cmpRel P))).tgt
      (D.subdivisionBoundaryEdge hc f p) (spx1 (D.V p)) (spx1 (D.V (p + 1))) :=
  (isPath_edgeHop (D.ve p)).append (isPath_revPath (isPath_edgeHop (D.v1e p)))

def subdivisionBoundaryPath : ℕ → List ((orderCx (NeSpx (cmpRel P))).E × Bool)
  | 0 => []
  | n + 1 => subdivisionBoundaryPath n ++ D.subdivisionBoundaryEdge hc f (cyc M n)

theorem subdivisionBoundaryPath_isPath n :
    IsPath (orderCx (NeSpx (cmpRel P))).src (orderCx (NeSpx (cmpRel P))).tgt
      (D.subdivisionBoundaryPath hc f n) (spx1 (D.V (cyc M 0))) (spx1 (D.V (cyc M n))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ih.append (D.subdivisionBoundaryEdge_isPath hc f (cyc M n))
    rw [← cyc_succ] at h
    exact h

theorem barycentricChain1_boundaryEdges :
    barycentricChain1 D.boundaryEdges =
      pathChain (D.subdivisionBoundaryPath hc f M) := by
  have hstep (p : Fin M) :
      pathChain (D.subdivisionBoundaryEdge hc f p) =
        barycentricChain1 (Finsupp.single ⟨(D.V p, D.E p), D.ve p⟩ 1 -
          Finsupp.single ⟨(D.V (p + 1), D.E p), D.v1e p⟩ 1) := by
    rw [subdivisionBoundaryEdge, pathChain_append, pathChain_revPath, map_sub]
    simp [edgeHop, hop, pathChain, ordPos, ordNeg, barycentricChain1,
      barycentricEdge, sub_eq_add_neg]
  have hpath (n : ℕ) : pathChain (D.subdivisionBoundaryPath hc f n) =
      ∑ k ∈ Finset.range n, pathChain (D.subdivisionBoundaryEdge hc f (cyc M k)) := by
    induction n with
    | zero => simp [subdivisionBoundaryPath, pathChain]
    | succ n ih => rw [subdivisionBoundaryPath, pathChain_append, ih, Finset.sum_range_succ]
  have hcyc (i : Fin M) : cyc M i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [hpath, ← Fin.sum_univ_eq_sum_range]
  simp only [hcyc]
  rw [boundaryEdges, map_sum]
  exact Finset.sum_congr rfl (fun p _ => (hstep p).symm)

theorem subdivisionBoundaryEdge_projection p :
    mapPath (orderCxMap (barycentricMap f hf.mono) (barycentricMap_monotone f hf.mono))
      (D.subdivisionBoundaryEdge hc f p) = bdEdge hc p := by
  simp only [subdivisionBoundaryEdge, edgeHop, edgeHopRev, hop, bdEdge, revPath, revGerm,
    mapPath, List.map_append, List.map_cons, List.map_nil,
    List.reverse_cons, List.reverse_nil, List.nil_append]
  simp only [ordPos, ordNeg, Bool.not_false, Bool.not_true, orderCxMap,
    barycentricMap_spx1, barycentricMap_spx2, D.projV, D.projE]
  grind

theorem subdivisionBoundaryPath_projection n :
    mapPath (orderCxMap (barycentricMap f hf.mono) (barycentricMap_monotone f hf.mono))
      (D.subdivisionBoundaryPath hc f n) = bdPath hc n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [subdivisionBoundaryPath, mapPath_append, ih,
      D.subdivisionBoundaryEdge_projection hc f hf, bdPath]

theorem subdivisionFundamental_boundary :
    Comb.bdry2 (orderCx (NeSpx (cmpRel P))) (barycentricChain2 (decodeOrdNerve2 D.fundamental)) =
      pathChain (D.subdivisionBoundaryPath hc f M) := by
  rw [barycentricChain2_boundary, D.decodedFundamental_boundary,
    D.barycentricChain1_boundaryEdges hc f]

end FiniteChains.Davis.CoveredPolygon

/-! Local recovery of cubical coefficients from actual two-dimensional strict cycles. -/

namespace FiniteChains.Davis
open RACG Comb
variable {V : Type} [DecidableEq V] {A : CommRel V}

theorem squareRadialBoundary_off_square c a b (hne : a ≠ b)
    (hs : c.spx = {a, b}) t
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
      (z.filter (fun t => t.1.2.2 = c))) := by
  have hc : c.spx.card = 2 := by rw [hs]; simp [hne]
  conv_lhs => rw [← z.sum_single]
  conv_rhs => rw [← z.sum_single]
  simp only [Finsupp.sum, map_sum, Finsupp.filter_sum]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases he : t.1.2.2 = c
  · simp_all
  · rw [Finsupp.filter_single_of_neg (fun t : (strictOrderCx (QCube A)).F => t.1.2.2 = c) he]
    have hm : t.1.2.1 ≠ c := by grind [qCube_triangle_dimensions]
    rw [squareRadialBoundary_off_square c a b hne hs t hm he, map_zero, map_zero]

/-- Every genuine two-dimensional cycle has on each square exactly its cubical coefficient
 times the actual strict square subdivision. -/
theorem cubeTwoCycle_square_component c a b (hne : a ≠ b)
    (hs : c.spx = {a, b}) (z : (strictOrderCx (QCube A)).F →₀ ℤ)
    (hz : ∀ t ∈ z.support, t.1.2.2.spx.card ≤ 2)
    (hcycle : Comb.bdry2 (strictOrderCx (QCube A)) z = 0) :
    z.filter (fun t => t.1.2.2 = c) =
      z (squareFlag c a b hne hs (false, 0, false)) • cubeSquareSubdivision c a b hne hs := by
  have hsupp : ∀ t ∈ (z.filter (fun t => t.1.2.2 = c)).support, t.1.2.2 = c := by simp
  have hint : squareRadialCoordinates c a b hne hs
      (Comb.bdry2 (strictOrderCx (QCube A)) (z.filter (fun t => t.1.2.2 = c))) = 0 := by
    rw [← squareRadialBoundary_filter_top c a b hne hs z hz, hcycle, map_zero]
  simpa [Finsupp.filter_apply, squareFlag_top, if_true] using squareChain_eq_scalar_subdivision c a b hne hs _ hsupp hint


/-! Restriction to the actual top cube separates square subdivisions. -/

theorem cubeSquareSubdivision_filter_top d c v w hne
    hs :
    (cubeSquareSubdivision d v w hne hs).filter
      (fun t : (strictOrderCx (QCube A)).F => t.1.2.2 = c) =
      if d = c then cubeSquareSubdivision d v w hne hs else 0 := by
  by_cases hdc : d = c
  · rw [if_pos hdc]
    apply (Finsupp.filter_eq_self_iff _ _).mpr
    intro t ht
    by_contra h
    apply ht
    exact cubeSquareSubdivision_eq_zero_off_top d v w hne hs t (by simpa [hdc] using h)
  · rw [if_neg hdc]
    apply (Finsupp.filter_eq_zero_iff _ _).mpr
    intro t ht
    apply cubeSquareSubdivision_eq_zero_off_top
    intro he
    exact hdc (he.symm.trans ht)

end FiniteChains.Davis

/-! Faithful finite square-chain subdivision, separated by actual top cubes. -/
namespace FiniteChains.Davis
open RACG Comb
variable {V C : Type} [DecidableEq V] {A : CommRel V}
  (cell : C → QCube A) (left right : C → V)
  (hne : ∀ i, left i ≠ right i) (hspx : ∀ i, (cell i).spx = {left i, right i})

def squareChainSubdivision : (C →₀ ℤ) →ₗ[ℤ]
    ((strictOrderCx (QCube A)).F →₀ ℤ) :=
  Finsupp.linearCombination ℤ
    (fun i => cubeSquareSubdivision (cell i) (left i) (right i) (hne i) (hspx i))

theorem squareChainSubdivision_filter_top (hcell : Function.Injective cell)
    z i :
    (squareChainSubdivision cell left right hne hspx z).filter
      (fun t : (strictOrderCx (QCube A)).F => t.1.2.2 = cell i) =
      z i • cubeSquareSubdivision (cell i) (left i) (right i) (hne i) (hspx i) := by
  induction z using Finsupp.induction_linear with
  | zero => simp [Finsupp.filter_zero]
  | add z w hz hw => simp_all [map_add, Finsupp.filter_add, Finsupp.add_apply, add_smul]
  | single j n =>
      rw [squareChainSubdivision, Finsupp.linearCombination_single,
        Finsupp.filter_smul, cubeSquareSubdivision_filter_top]
      by_cases hji : j = i
      · simp_all
      · have hci : cell j ≠ cell i := fun h => hji (hcell h)
        simp [hci, hji]

end FiniteChains.Davis

namespace FiniteChains.Davis
section
open RACG Comb
variable {V C : Type} [DecidableEq V] {A : CommRel V}
  (cell : C → QCube A) (left right : C → V)
  (hne : ∀ i, left i ≠ right i) (hspx : ∀ i, (cell i).spx = {left i, right i})
def squareChainEdgeBoundary : (C →₀ ℤ) →ₗ[ℤ]
    ((strictOrderCx (QCube A)).E →₀ ℤ) :=
  Finsupp.linearCombination ℤ
    (fun i => cubeSquareEdgeBoundary (cell i) (left i) (right i) (hne i) (hspx i))

theorem squareChainSubdivision_boundary z :
    Comb.bdry2 (strictOrderCx (QCube A))
      (squareChainSubdivision cell left right hne hspx z) =
      squareChainEdgeBoundary cell left right hne hspx z := by
  induction z using Finsupp.induction_linear with
  | single i n =>
      rw [squareChainSubdivision, Finsupp.linearCombination_single, map_smul,
        cubeSquareSubdivision_boundary, squareChainEdgeBoundary,
        Finsupp.linearCombination_single]
  | _ => simp_all
def squareCoefficientFlag (i : C) : (strictOrderCx (QCube A)).F :=
  squareFlag (cell i) (left i) (right i) (hne i) (hspx i) (false, 0, false)

theorem squareCoefficientFlag_injective (hcell : Function.Injective cell) :
    Function.Injective (squareCoefficientFlag cell left right hne hspx) := by
  intro i j h
  have ht := congrArg (fun t => t.1.2.2) h
  tauto

def squareCycleCoefficients (hcell : Function.Injective cell) :
    ((strictOrderCx (QCube A)).F →₀ ℤ) →ₗ[ℤ] (C →₀ ℤ) :=
  Finsupp.lcomapDomain (squareCoefficientFlag cell left right hne hspx)
    (squareCoefficientFlag_injective cell left right hne hspx hcell)

theorem squareChainSubdivision_off_cells r
    t (ht : ∀ i, t.1.2.2 ≠ cell i) :
    squareChainSubdivision cell left right hne hspx r t = 0 := by
  induction r using Finsupp.induction_linear with
  | single i n =>
      rw [squareChainSubdivision, Finsupp.linearCombination_single, Finsupp.smul_apply,
        cubeSquareSubdivision_eq_zero_off_top _ _ _ _ _ _ (ht i), smul_zero]

  | _ => simp_all
/-- Every actual strict two-cycle of dimension at most two is the subdivision of its
finite recovered cubical coefficient chain. -/
theorem cubeTwoCycle_is_squareSubdivision hcell
    (hcover : ∀ c, c.spx.card = 2 → ∃ i, cell i = c)
    z
    (hz : ∀ t ∈ z.support, t.1.2.2.spx.card ≤ 2)
    (hcycle : Comb.bdry2 (strictOrderCx (QCube A)) z = 0) :
    z = squareChainSubdivision cell left right hne hspx
      (squareCycleCoefficients cell left right hne hspx hcell z) := by
  ext t
  by_cases hdim : t.1.2.2.spx.card = 2
  · obtain ⟨i, hi⟩ := hcover t.1.2.2 hdim
    have hti := hi.symm
    have hl := congrArg (fun w => w t)
      (cubeTwoCycle_square_component (cell i) (left i) (right i) (hne i) (hspx i)
        z hz hcycle)
    have hr := congrArg (fun w => w t)
      (squareChainSubdivision_filter_top cell left right hne hspx hcell
        (squareCycleCoefficients cell left right hne hspx hcell z) i)
    simp [hti, Finsupp.smul_apply] at hl hr
    exact hl.trans hr.symm
  · have hzt : z t = 0 := by
      by_contra hzt
      exact hdim (qCube_triangle_dimensions t (hz t (Finsupp.mem_support_iff.mpr hzt))).2.2
    rw [hzt]
    symm
    apply squareChainSubdivision_off_cells
    intro i he
    apply hdim
    rw [he, hspx i]
    simp [hne i]

/-- The recovered cubical coefficients are genuine cycles for the facet boundary map. -/
theorem cubeTwoCycle_coefficients_cycle hcell
    (hcover : ∀ c, c.spx.card = 2 → ∃ i, cell i = c)
    z
    (hz : ∀ t ∈ z.support, t.1.2.2.spx.card ≤ 2)
    (hcycle : Comb.bdry2 (strictOrderCx (QCube A)) z = 0) :
    squareChainEdgeBoundary cell left right hne hspx
      (squareCycleCoefficients cell left right hne hspx hcell z) = 0 := by
  rw [← squareChainSubdivision_boundary,
    ← cubeTwoCycle_is_squareSubdivision cell left right hne hspx hcell hcover z hz hcycle]
  exact hcycle

end

section
open RACG Comb
variable {V : Type} [DecidableEq V] [LinearOrder V] {A : CommRel V}
abbrev QSquare (A : CommRel V) := {c : QCube A // c.spx.card = 2}

def qSquareFrame (c : QSquare A) :
    {p : V × V // p.2 < p.1 ∧ c.1.spx = {p.1, p.2}} := by
  apply Classical.choice
  obtain ⟨a, b, hne, hs⟩ := Finset.card_eq_two.mp c.2
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact ⟨⟨(b, a), hab, by simpa [Finset.pair_comm] using hs⟩⟩
  · exact ⟨⟨(a, b), hba, hs⟩⟩

def qSquareLeft (c : QSquare A) : V := (qSquareFrame c).1.1
def qSquareRight (c : QSquare A) : V := (qSquareFrame c).1.2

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
theorem qCube_twoCycle_reconstruction (z : (strictOrderCx (QCube A)).F →₀ ℤ)
    (hz : ∀ t ∈ z.support, t.1.2.2.spx.card ≤ 2)
    (hcycle : Comb.bdry2 (strictOrderCx (QCube A)) z = 0) :
    qSquareChainSubdivision (qSquareCycleCoefficients z) = z :=
  (cubeTwoCycle_is_squareSubdivision Subtype.val qSquareLeft qSquareRight
    qSquare_directions_ne qSquare_free_directions Subtype.val_injective
    (fun c hc => ⟨⟨c, hc⟩, rfl⟩) z hz hcycle).symm

theorem qCube_twoCycle_coefficients_cycle (z : (strictOrderCx (QCube A)).F →₀ ℤ)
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
  have he := congrArg (fun z =>
      z (squareFlag c.1 (qSquareLeft c) (qSquareRight c) (qSquare_directions_ne c)
        (qSquare_free_directions c) (false, 0, false)))
    (squareChainSubdivision_filter_top Subtype.val qSquareLeft qSquareRight
      qSquare_directions_ne qSquare_free_directions Subtype.val_injective r c)
  have hc := squareSubdivision_flag_coefficient c.1 (qSquareLeft c) (qSquareRight c)
    (qSquare_directions_ne c) (qSquare_free_directions c) (false, 0, false)
  simp [squareFlagSign] at hc
  norm_num at hc
  simpa [if_true, qSquareChainSubdivision, Finsupp.filter_apply, squareFlag_top, Finsupp.smul_apply, hc,
    smul_eq_mul, mul_one] using he
end

section
open RACG Comb
variable {V : Type} [DecidableEq V] {A : CommRel V}
def qCubeFacetIndex (c : QCube A) (i : {v : V // v ∈ c.spx} × ZMod 2) : QCube A :=
  qCubeFacet c i.1.1 i.2

theorem qCubeFacetIndex_injective (c : QCube A) : Function.Injective (qCubeFacetIndex c) := by
  intro ⟨⟨v, hv⟩, s⟩ ⟨⟨w, hw⟩, t⟩ h
  have he : c.spx.erase v = c.spx.erase w := congrArg QCube.spx h
  have hvw : v = w := by grind [Finset.mem_erase.mpr, Finset.notMem_erase]
  subst w
  have hst := congrArg (fun d => d.sgn v) h
  grind [qCubeFacetIndex, qCubeFacet_sgn_self, Prod.ext]

def qThreeFacetSquare (c : QCube A) (hc : c.spx.card = 3)
    (i : {v : V // v ∈ c.spx} × ZMod 2) : QSquare A :=
  ⟨qCubeFacetIndex c i, by
    change (c.spx.erase i.1.1).card = 2
    rw [Finset.card_erase_of_mem i.1.2, hc]⟩

theorem qThreeFacetSquare_injective (c : QCube A) (hc : c.spx.card = 3) :
    Function.Injective (qThreeFacetSquare c hc) := by
  intro i j h
  exact qCubeFacetIndex_injective c (congrArg Subtype.val h)
end

def fixedCoordinateSign (s : ZMod 2) : ℤ := if s = 0 then 1 else -1

def threeFacetBoundaryColumn (i : Fin 3 × ZMod 2) :
    (Fin 3 × ZMod 2 × ZMod 2) →₀ ℤ :=
  if i.1 = 0 then
    -Finsupp.single (0, i.2, 0) 1 + Finsupp.single (0, i.2, 1) 1 +
      Finsupp.single (1, i.2, 0) 1 - Finsupp.single (1, i.2, 1) 1
  else if i.1 = 1 then
    -Finsupp.single (0, 0, i.2) 1 + Finsupp.single (0, 1, i.2) 1 +
      Finsupp.single (2, i.2, 0) 1 - Finsupp.single (2, i.2, 1) 1
  else
    -Finsupp.single (1, 0, i.2) 1 + Finsupp.single (1, 1, i.2) 1 +
      Finsupp.single (2, 0, i.2) 1 - Finsupp.single (2, 1, i.2) 1

def threeFacetBoundaryMatrix : ((Fin 3 × ZMod 2) →₀ ℤ) →ₗ[ℤ]
    ((Fin 3 × ZMod 2 × ZMod 2) →₀ ℤ) :=
  Finsupp.linearCombination ℤ threeFacetBoundaryColumn


theorem threeFacetBoundaryMatrix_row0 r s t :
    threeFacetBoundaryMatrix r (0, s, t) =
      -fixedCoordinateSign t * r (0, s) - fixedCoordinateSign s * r (1, t) := by
  induction r using Finsupp.induction_linear with
  | single i n =>
      obtain ⟨e, u⟩ := i
      fin_cases e <;> fin_cases u <;> fin_cases s <;> fin_cases t <;>
        norm_num [threeFacetBoundaryMatrix, threeFacetBoundaryColumn, fixedCoordinateSign,
          Finsupp.single_apply, Prod.mk.injEq]

  | _ => grind [Finsupp.add_apply]
theorem threeFacetBoundaryMatrix_row1 r s t :
    threeFacetBoundaryMatrix r (1, s, t) =
      fixedCoordinateSign t * r (0, s) - fixedCoordinateSign s * r (2, t) := by
  induction r using Finsupp.induction_linear with
  | single i n =>
      obtain ⟨e, u⟩ := i
      fin_cases e <;> fin_cases u <;> fin_cases s <;> fin_cases t <;>
        norm_num [threeFacetBoundaryMatrix, threeFacetBoundaryColumn, fixedCoordinateSign,
          Finsupp.single_apply, Prod.mk.injEq]

  | _ => grind [Finsupp.add_apply]
def threeFacetOrientation (i : Fin 3 × ZMod 2) : ℤ :=
  (if i.1 = 1 then -1 else 1) * fixedCoordinateSign i.2

theorem threeFacetBoundaryMatrix_kernel r
    (hr : threeFacetBoundaryMatrix r = 0) :
    ∀ i, r i = r (0, 0) * threeFacetOrientation i := by
  have h00 := congrArg (fun z => z (0, 0, 0)) hr
  have h10 := congrArg (fun z => z (1, 0, 0)) hr
  have h01 := congrArg (fun z => z (0, 1, 0)) hr
  have h02 := congrArg (fun z => z (0, 0, 1)) hr
  have h12 := congrArg (fun z => z (1, 0, 1)) hr
  simp [threeFacetBoundaryMatrix_row0, threeFacetBoundaryMatrix_row1,
    Finsupp.zero_apply] at h00 h10 h01 h02 h12
  norm_num [fixedCoordinateSign] at h00 h10 h01 h02 h12
  rintro ⟨e, s⟩
  fin_cases e
  · fin_cases s
    · change r (0, 0) = r (0, 0) * (1 : ℤ)
      norm_num
    · change r (0, 1) = r (0, 0) * (-1 : ℤ)
      norm_num
      omega
  · fin_cases s
    · change r (1, 0) = r (0, 0) * (-1 : ℤ)
      norm_num
      omega
    · change r (1, 1) = r (0, 0) * (1 : ℤ)
      norm_num
      omega
  · fin_cases s
    · change r (2, 0) = r (0, 0) * (1 : ℤ)
      norm_num
      omega
    · change r (2, 1) = r (0, 0) * (-1 : ℤ)
      norm_num
      omega

def threeOrientedFaces : (Fin 3 × ZMod 2) →₀ ℤ :=
  Finsupp.single (0, 0) 1 - Finsupp.single (0, 1) 1 -
  Finsupp.single (1, 0) 1 + Finsupp.single (1, 1) 1 +
  Finsupp.single (2, 0) 1 - Finsupp.single (2, 1) 1

theorem threeOrientedFaces_apply i :
    threeOrientedFaces i = threeFacetOrientation i := by
  obtain ⟨e, s⟩ := i
  fin_cases e <;> fin_cases s <;>
    norm_num [threeOrientedFaces, threeFacetOrientation, fixedCoordinateSign, Fin.ext_iff,
      Finsupp.single_apply, Prod.mk.injEq]

section
open RACG Comb
variable {V : Type} [DecidableEq V] [Fintype V] [LinearOrder V] {A : CommRel V}
def qCubeCoordinateFacetChain (c : QCube A) : Cube V →₀ ℤ :=
  ∑ i : {v : V // v ∈ c.spx} × ZMod 2,
    Finsupp.single (qCubeToCoordinate (qCubeFacetIndex c i))
      (incid (qCubeToCoordinate (qCubeFacetIndex c i)) i.1.1)

/-- Every coefficient of the genuine finite coordinate facet chain is the ordinary
cubical boundary coefficient used by the truncated collapse. -/
theorem qCubeCoordinateFacetChain_apply (c : QCube A) (g : Cube V) :
    qCubeCoordinateFacetChain c g = cubeBdry (qCubeToCoordinate c) (Sum.inl g) := by
  have hinj :=
    qCubeToCoordinate_injective.comp (qCubeFacetIndex_injective c)
  simp [qCubeCoordinateFacetChain, Finsupp.finset_sum_apply]
  by_cases hg : ∃ i : {v : V // v ∈ c.spx} × ZMod 2,
      qCubeToCoordinate (qCubeFacetIndex c i) = g
  · obtain ⟨i, rfl⟩ := hg
    rw [Finset.sum_eq_single i]
    · simp [Finsupp.single_eq_same]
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
open RACG Comb
variable {V : Type} [DecidableEq V] {A : CommRel V}
def qCubeDoubleFacet (c : QCube A) (a b : V) (s t : ZMod 2) : QCube A :=
  qCubeFacet (qCubeFacet c a s) b t

@[simp] theorem qCubeDoubleFacet_sgn_first (c : QCube A) (a b : V) (hne : a ≠ b)
    (s t : ZMod 2) : (qCubeDoubleFacet c a b s t).sgn a = s := by
  simp [qCubeDoubleFacet, qCubeFacet, hne]

@[simp] theorem qCubeDoubleFacet_sgn_second (c : QCube A) (a b : V)
    (s t : ZMod 2) : (qCubeDoubleFacet c a b s t).sgn b = t := by
  simp [qCubeDoubleFacet]

theorem qCubeDoubleFacet_signs_injective (c : QCube A) (a b : V) (hne : a ≠ b) :
    Function.Injective (fun i : ZMod 2 × ZMod 2 => qCubeDoubleFacet c a b i.1 i.2) := by
  intro ⟨s, t⟩ ⟨u, v⟩ h
  grind [qCubeDoubleFacet_sgn_first, qCubeDoubleFacet_sgn_second, Prod.ext]

theorem qCubeDoubleFacet_spx (c : QCube A) (a b : V) (s t : ZMod 2) :
    (qCubeDoubleFacet c a b s t).spx = (c.spx.erase a).erase b := rfl

def qThreeEdgeCell (c : QCube A) (u v w : V) (i : Fin 3 × ZMod 2 × ZMod 2) : QCube A :=
  if i.1 = 0 then qCubeDoubleFacet c u v i.2.1 i.2.2
  else if i.1 = 1 then qCubeDoubleFacet c u w i.2.1 i.2.2
  else qCubeDoubleFacet c v w i.2.1 i.2.2

theorem qThreeEdgeCell_spx (c : QCube A) (u v w : V)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hs : c.spx = {u, v, w})
    (i : Fin 3 × ZMod 2 × ZMod 2) :
    (qThreeEdgeCell c u v w i).spx = if i.1 = 0 then {w} else if i.1 = 1 then {v} else {u} := by
  have h0 : (c.spx.erase u).erase v = {w} := by simp_all
  have h1 : (c.spx.erase u).erase w = {v} := by grind
  have h2 : (c.spx.erase v).erase w = {u} := by grind
  obtain ⟨e, s, t⟩ := i
  fin_cases e
  · tauto
  · tauto
  · have h21 : (2 : Fin 3) ≠ 1 := by decide
    simpa [qThreeEdgeCell, qCubeDoubleFacet_spx, h21] using h2

theorem qThreeEdgeCell_injective (c : QCube A) (u v w : V)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hs : c.spx = {u, v, w}) :
    Function.Injective (qThreeEdgeCell c u v w) := by
  intro ⟨e, s, t⟩ ⟨f, a, b⟩ h
  have he := congrArg QCube.spx h
  rw [qThreeEdgeCell_spx c u v w huv huw hvw hs,
    qThreeEdgeCell_spx c u v w huv huw hvw hs] at he
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  fin_cases e <;> fin_cases f
  · have hp := qCubeDoubleFacet_signs_injective c u v huv h
    exact Prod.ext rfl hp
  · simp_all
  · simp_all
  · simp_all
  · have hp := qCubeDoubleFacet_signs_injective c u w huw h
    exact Prod.ext rfl hp
  · simp_all
  · simp_all
  · simp_all
  · have hp : (s, t) = (a, b) := qCubeDoubleFacet_signs_injective c v w hvw
      (by simpa [qThreeEdgeCell, h21] using h)
    exact Prod.ext rfl hp

/-- Each indexed codimension-two face is an actual edge cube. -/
def qThreeEdge (c : QCube A) u v w
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hs : c.spx = {u, v, w})
    (i : Fin 3 × ZMod 2 × ZMod 2) : QEdge A :=
  ⟨qThreeEdgeCell c u v w i, by
    rw [qThreeEdgeCell_spx c u v w huv huw hvw hs i]
    split_ifs <;> simp⟩

theorem qThreeEdge_injective (c : QCube A) (u v w : V)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hs : c.spx = {u, v, w}) :
    Function.Injective (qThreeEdge c u v w huv huw hvw hs) := by
  intro i j h
  exact qThreeEdgeCell_injective c u v w huv huw hvw hs (congrArg Subtype.val h)
end

section
open RACG Comb
variable {V : Type} [DecidableEq V] [LinearOrder V] {A : CommRel V}
theorem qSquare_positive_flag_origin (c : QSquare A) (hsgn : c.1.sgn = 0) :
    (squareFlag c.1 (qSquareLeft c) (qSquareRight c) (qSquare_directions_ne c)
      (qSquare_free_directions c) (false, 0, true)).1.1.spx = ∅ ∧
    (squareFlag c.1 (qSquareLeft c) (qSquareRight c) (qSquare_directions_ne c)
      (qSquare_free_directions c) (false, 0, true)).1.1.sgn = 0 := by
  constructor
  · rfl
  · funext x
    simp [squareFlag, squareEndpointFlag, squarePositiveFlag, cubePositiveVertex,
      qCubeFacet, hsgn]

/-- Actual positive-square coefficients vanish for every dimension-two cycle whose
coefficients at flags through the removed positive origin vanish. -/
theorem qSquareCycleCoefficients_positive_zero
    (z : (strictOrderCx (QCube A)).F →₀ ℤ)
    (hz : ∀ t ∈ z.support, t.1.2.2.spx.card ≤ 2)
    (hcycle : Comb.bdry2 (strictOrderCx (QCube A)) z = 0)
    (horigin : ∀ t,
      t.1.1.spx = ∅ ∧ t.1.1.sgn = 0 → z t = 0)
    (c : QSquare A) (hsgn : c.1.sgn = 0) : qSquareCycleCoefficients z c = 0 := by
  let t := squareFlag c.1 (qSquareLeft c) (qSquareRight c) (qSquare_directions_ne c)
    (qSquare_free_directions c) (false, 0, true)
  have ht := horigin t (qSquare_positive_flag_origin c hsgn)
  have he := congrArg (fun r => r t)
    (cubeTwoCycle_square_component c.1 (qSquareLeft c) (qSquareRight c)
      (qSquare_directions_ne c) (qSquare_free_directions c) z hz hcycle)
  simp [t, squareFlag_top, Finsupp.smul_apply, squareSubdivision_flag_coefficient] at he
  rw [ht] at he
  norm_num [squareFlagSign, smul_eq_mul] at he
  exact he
theorem qSquare_frame_unique (c : QSquare A) {a b : V}
    (h : b < a) (hs : c.1.spx = {a, b}) : qSquareLeft c = a ∧ qSquareRight c = b := by
  have hl : qSquareLeft c ∈ ({a, b} : Finset V) := by grind [qSquare_free_directions]
  have hr : qSquareRight c ∈ ({a, b} : Finset V) := by grind [qSquare_free_directions]
  simp at hl hr
  have horder := qSquare_directions_decreasing c
  grind

theorem qSquare_subdivision_ordered (c : QSquare A) {a b : V}
    (h : b < a) (hs : c.1.spx = {a, b}) :
    cubeSquareSubdivision c.1 (qSquareLeft c) (qSquareRight c)
      (qSquare_directions_ne c) (qSquare_free_directions c) =
      cubeSquareSubdivision c.1 a b (Ne.symm h.ne) hs := by
  obtain ⟨hl, hr⟩ := qSquare_frame_unique c h hs
  grind

theorem qSquare_subdivision_single (c : QSquare A) (n : ℤ) {a b : V}
    (h : b < a) (hs : c.1.spx = {a, b}) :
    qSquareChainSubdivision (Finsupp.single c n) =
      n • cubeSquareSubdivision c.1 a b (Ne.symm h.ne) hs := by
  rw [qSquareChainSubdivision, squareChainSubdivision, Finsupp.linearCombination_single,
    qSquare_subdivision_ordered c h hs]

def qSquareSmallFacet (c : QSquare A) (s : ZMod 2) : QEdge A :=
  ⟨qCubeFacet c.1 (qSquareRight c) s, by
    rw [squareFacet_v_spx c.1 (qSquare_directions_ne c) (qSquare_free_directions c) s]
    simp⟩

def qSquareLargeFacet (c : QSquare A) (s : ZMod 2) : QEdge A :=
  ⟨qCubeFacet c.1 (qSquareLeft c) s, by
    rw [squareFacet_w_spx c.1 (qSquare_directions_ne c) (qSquare_free_directions c) s]
    simp⟩

def qSquareCubicalFaceBoundary (c : QSquare A) : QEdge A →₀ ℤ :=
  Finsupp.single (qSquareSmallFacet c 0) 1 - Finsupp.single (qSquareSmallFacet c 1) 1 -
    Finsupp.single (qSquareLargeFacet c 0) 1 + Finsupp.single (qSquareLargeFacet c 1) 1

def qSquareCubicalBoundary : (QSquare A →₀ ℤ) →ₗ[ℤ] (QEdge A →₀ ℤ) :=
  Finsupp.linearCombination ℤ qSquareCubicalFaceBoundary

theorem qEdgeChainSubdivision_single (c : QEdge A) (n : ℤ) :
    qEdgeChainSubdivision (Finsupp.single c n) = n • qEdgeSubdivision c := by
  rw [qEdgeChainSubdivision, Finsupp.linearCombination_single]

theorem qEdgeSubdivision_smallFacet (c : QSquare A) (s : ZMod 2) :
    qEdgeSubdivision (qSquareSmallFacet c s) =
      oneCubeSubdivision (qCubeFacet c.1 (qSquareRight c) s) (qSquareLeft c)
        (squareFacet_v_spx c.1 (qSquare_directions_ne c) (qSquare_free_directions c) s) :=
  qEdgeSubdivision_eq _ _ _

theorem qEdgeSubdivision_largeFacet (c : QSquare A) (s : ZMod 2) :
    qEdgeSubdivision (qSquareLargeFacet c s) =
      oneCubeSubdivision (qCubeFacet c.1 (qSquareLeft c) s) (qSquareRight c)
        (squareFacet_w_spx c.1 (qSquare_directions_ne c) (qSquare_free_directions c) s) :=
  qEdgeSubdivision_eq _ _ _

theorem qSquareCubicalFaceBoundary_subdivision (c : QSquare A) :
    qEdgeChainSubdivision (qSquareCubicalFaceBoundary c) =
      cubeSquareEdgeBoundary c.1 (qSquareLeft c) (qSquareRight c)
        (qSquare_directions_ne c) (qSquare_free_directions c) := by
  rw [qSquareCubicalFaceBoundary, map_add, map_sub, map_sub]
  simp [qEdgeChainSubdivision_single, one_smul,
    qEdgeSubdivision_smallFacet, qEdgeSubdivision_largeFacet]
  rfl

/-- The actual cubical boundary commutes with the proved edge and square subdivisions. -/
theorem qSquareCubicalBoundary_subdivision (r : QSquare A →₀ ℤ) :
    qEdgeChainSubdivision (qSquareCubicalBoundary r) = qSquareFacetBoundary r := by
  induction r using Finsupp.induction_linear with
  | single c n =>
      rw [qSquareCubicalBoundary, Finsupp.linearCombination_single, map_smul,
        qSquareCubicalFaceBoundary_subdivision, qSquareFacetBoundary,
        squareChainEdgeBoundary, Finsupp.linearCombination_single]

  | _ => simp_all
/-- Faithful edge subdivision reflects the actual cubical square-cycle equations. -/
theorem qSquareCubicalBoundary_zero_iff (r : QSquare A →₀ ℤ) :
    qSquareCubicalBoundary r = 0 ↔ qSquareFacetBoundary r = 0 := by
  constructor
  · intro h
    rw [← qSquareCubicalBoundary_subdivision, h, map_zero]
  · intro h
    apply qEdgeChainSubdivision_injective
    rwa [map_zero, qSquareCubicalBoundary_subdivision]

theorem qSquareSmallFacet_ordered (c : QSquare A) {a b : V}
    (h : b < a) (hs : c.1.spx = {a, b}) (s : ZMod 2) :
    (qSquareSmallFacet c s).1 = qCubeFacet c.1 b s := by
  obtain ⟨_, hr⟩ := qSquare_frame_unique c h hs
  aesop

theorem qSquareLargeFacet_ordered (c : QSquare A) {a b : V}
    (h : b < a) (hs : c.1.spx = {a, b}) (s : ZMod 2) :
    (qSquareLargeFacet c s).1 = qCubeFacet c.1 a s := by
  obtain ⟨hl, _⟩ := qSquare_frame_unique c h hs
  aesop

end

section
open RACG Comb
variable {V : Type} [DecidableEq V] {A : CommRel V}
def qThreeDirection (u v w : V) (e : Fin 3) : V :=
  if e = 0 then u else if e = 1 then v else w

theorem qThreeDirection_injective (u v w : V) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    Function.Injective (qThreeDirection u v w) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [qThreeDirection, Fin.ext_iff]

theorem qThreeDirection_mem (c : QCube A) u v w (hs : c.spx = {u, v, w})
    e : qThreeDirection u v w e ∈ c.spx := by
  fin_cases e <;> simp [qThreeDirection, hs, Fin.ext_iff]

theorem qCube_three_card (c : QCube A) u v w
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hs : c.spx = {u, v, w}) :
    c.spx.card = 3 := by simp [hs, huv, huw, hvw]

def qThreeFaceSquare (c : QCube A) u v w
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hs : c.spx = {u, v, w})
    (i : Fin 3 × ZMod 2) : QSquare A :=
  qThreeFacetSquare c (qCube_three_card c u v w huv huw hvw hs)
    (⟨qThreeDirection u v w i.1, qThreeDirection_mem c u v w hs i.1⟩, i.2)

theorem qThreeFaceSquare_injective (c : QCube A) (u v w : V)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hs : c.spx = {u, v, w}) :
    Function.Injective (qThreeFaceSquare c u v w huv huw hvw hs) := by
  intro ⟨e, s⟩ ⟨f, t⟩ h
  have hp := qThreeFacetSquare_injective c (qCube_three_card c u v w huv huw hvw hs) h
  grind [Prod.ext, qThreeDirection_injective]

/-- Every actual square facet occurs in the six-entry coordinate index. -/
theorem qThreeFaceSquare_exhaustive (c : QCube A) (u v w : V)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hs : c.spx = {u, v, w})
    (s : QSquare A) (hslt : s.1 < c) :
    ∃ i, qThreeFaceSquare c u v w huv huw hvw hs i = s := by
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
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simpa [qThreeFaceSquare, qThreeFacetSquare, qCubeFacetIndex, qThreeDirection, h21] using he.symm
end

section
open RACG Comb
variable {V : Type} [DecidableEq V] [LinearOrder V] {A : CommRel V}
theorem qThreeFaceSquare_zero_small (c : QCube A) (u v w : V)
    (huv : v < u) (hvw : w < v) (hs : c.spx = {u, v, w}) (s t : ZMod 2) :
    qSquareSmallFacet
      (qThreeFaceSquare c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs (0, s)) t =
      qThreeEdge c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs (1, s, t) := by
  ext
  rw [qSquareSmallFacet_ordered _ hvw
    (threeFacet_vw_spx c (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne) hs s)]
  rfl

theorem qThreeFaceSquare_zero_large (c : QCube A) (u v w : V)
    (huv : v < u) (hvw : w < v) (hs : c.spx = {u, v, w}) (s t : ZMod 2) :
    qSquareLargeFacet
      (qThreeFaceSquare c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs (0, s)) t =
      qThreeEdge c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs (0, s, t) := by
  ext
  rw [qSquareLargeFacet_ordered _ hvw
    (threeFacet_vw_spx c (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne) hs s)]
  rfl

theorem qThreeFaceSquare_one_small (c : QCube A) (u v w : V)
    (huv : v < u) (hvw : w < v) (hs : c.spx = {u, v, w}) (s t : ZMod 2) :
    qSquareSmallFacet
      (qThreeFaceSquare c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs (1, s)) t =
      qThreeEdge c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs (2, s, t) := by
  ext
  have hspx := threeFacet_uw_spx c (Ne.symm huv.ne) (Ne.symm hvw.ne) hs s
  have hval : (qThreeFaceSquare c u v w (Ne.symm huv.ne)
      (Ne.symm (hvw.trans huv).ne) (Ne.symm hvw.ne) hs (1, s)).1 =
      qCubeFacet c v s := by
    simp [qThreeFaceSquare, qThreeFacetSquare, qCubeFacetIndex, qThreeDirection]
  rw [qSquareSmallFacet_ordered _ (hvw.trans huv) (hval.symm ▸ hspx), hval]
  rfl

theorem qThreeFaceSquare_one_large (c : QCube A) (u v w : V)
    (huv : v < u) (hvw : w < v) (hs : c.spx = {u, v, w}) (s t : ZMod 2) :
    qSquareLargeFacet
      (qThreeFaceSquare c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs (1, s)) t =
      qThreeEdge c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs (0, t, s) := by
  ext
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hspx := threeFacet_uw_spx c (Ne.symm huv.ne) (Ne.symm hvw.ne) hs s
  have hval : (qThreeFaceSquare c u v w (Ne.symm huv.ne)
      (Ne.symm (hvw.trans huv).ne) (Ne.symm hvw.ne) hs (1, s)).1 =
      qCubeFacet c v s := by
    simp [qThreeFaceSquare, qThreeFacetSquare, qCubeFacetIndex, qThreeDirection]
  rw [qSquareLargeFacet_ordered _ (hvw.trans huv) (hval.symm ▸ hspx), hval]
  simpa [qThreeEdge, qThreeEdgeCell, qCubeDoubleFacet, h21] using qCubeFacet_comm c huv.ne s t

theorem qThreeFaceSquare_two_small (c : QCube A) (u v w : V)
    (huv : v < u) (hvw : w < v) (hs : c.spx = {u, v, w}) (s t : ZMod 2) :
    qSquareSmallFacet
      (qThreeFaceSquare c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs (2, s)) t =
      qThreeEdge c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs (2, t, s) := by
  ext
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hspx := threeFacet_uv_spx c (Ne.symm (hvw.trans huv).ne) (Ne.symm hvw.ne) hs s
  have hval : (qThreeFaceSquare c u v w (Ne.symm huv.ne)
      (Ne.symm (hvw.trans huv).ne) (Ne.symm hvw.ne) hs (2, s)).1 =
      qCubeFacet c w s := by
    simp [qThreeFaceSquare, qThreeFacetSquare, qCubeFacetIndex, qThreeDirection, h21]
  rw [qSquareSmallFacet_ordered _ (huv) (hval.symm ▸ hspx), hval]
  simpa [qThreeEdge, qThreeEdgeCell, qCubeDoubleFacet, h21] using qCubeFacet_comm c hvw.ne s t

theorem qThreeFaceSquare_two_large (c : QCube A) (u v w : V)
    (huv : v < u) (hvw : w < v) (hs : c.spx = {u, v, w}) (s t : ZMod 2) :
    qSquareLargeFacet
      (qThreeFaceSquare c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs (2, s)) t =
      qThreeEdge c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs (1, t, s) := by
  ext
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hspx := threeFacet_uv_spx c (Ne.symm (hvw.trans huv).ne) (Ne.symm hvw.ne) hs s
  have hval : (qThreeFaceSquare c u v w (Ne.symm huv.ne)
      (Ne.symm (hvw.trans huv).ne) (Ne.symm hvw.ne) hs (2, s)).1 =
      qCubeFacet c w s := by
    simp [qThreeFaceSquare, qThreeFacetSquare, qCubeFacetIndex, qThreeDirection, h21]
  rw [qSquareLargeFacet_ordered _ (huv) (hval.symm ▸ hspx), hval]
  simpa [qThreeEdge, qThreeEdgeCell, qCubeDoubleFacet, h21] using qCubeFacet_comm c (hvw.trans huv).ne s t
theorem qThreeFace_boundary_column (c : QCube A) (u v w : V)
    (huv : v < u) (hvw : w < v) (hs : c.spx = {u, v, w}) (i : Fin 3 × ZMod 2) :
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
theorem qThreeFace_boundary_naturality (c : QCube A) (u v w : V)
    (huv : v < u) (hvw : w < v) (hs : c.spx = {u, v, w})
    (r : (Fin 3 × ZMod 2) →₀ ℤ) :
    qSquareCubicalBoundary
      (Finsupp.lmapDomain ℤ ℤ
        (qThreeFaceSquare c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
          (Ne.symm hvw.ne) hs) r) =
      Finsupp.lmapDomain ℤ ℤ
        (qThreeEdge c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
          (Ne.symm hvw.ne) hs) (threeFacetBoundaryMatrix r) := by
  induction r using Finsupp.induction_linear with
  | single i n =>
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        qSquareCubicalBoundary, Finsupp.linearCombination_single,
        threeFacetBoundaryMatrix, Finsupp.linearCombination_single, map_smul,
        qThreeFace_boundary_column c u v w huv hvw hs i]

  | _ => grind
theorem qThreeFace_cycle_coefficients (c : QCube A) (u v w : V)
    (huv : v < u) (hvw : w < v) (hs : c.spx = {u, v, w})
    (r : (Fin 3 × ZMod 2) →₀ ℤ)
    (hr : qSquareCubicalBoundary
      (Finsupp.lmapDomain ℤ ℤ
        (qThreeFaceSquare c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
          (Ne.symm hvw.ne) hs) r) = 0) :
    ∀ i, r i = r (0, 0) * threeFacetOrientation i := by
  apply threeFacetBoundaryMatrix_kernel
  apply Finsupp.mapDomain_injective
    (qThreeEdge_injective c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
      (Ne.symm hvw.ne) hs)
  rw [Finsupp.mapDomain_zero]
  exact (qThreeFace_boundary_naturality c u v w huv hvw hs r).symm.trans hr

end

section
open RACG Comb
variable {V : Type} [DecidableEq V] {A : CommRel V}
def qThreeOrderedCoordinates (c : QCube A) u v w (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hs : c.spx = {u, v, w}) :
    (QSquare A →₀ ℤ) →ₗ[ℤ] ((Fin 3 × ZMod 2) →₀ ℤ) :=
  Finsupp.lcomapDomain (qThreeFaceSquare c u v w huv huw hvw hs) (qThreeFaceSquare_injective c u v w huv huw hvw hs)

/-- The six actual facet coefficients reconstruct every chain supported below the three-cube. -/
theorem qThreeOrderedCoordinates_reconstruct (c : QCube A) (u v w : V) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hs : c.spx = {u, v, w})
    (r : QSquare A →₀ ℤ) (hr : ∀ s ∈ r.support, s.1 < c) :
    Finsupp.mapDomain (qThreeFaceSquare c u v w huv huw hvw hs) (qThreeOrderedCoordinates c u v w huv huw hvw hs r) = r := by
  apply Finsupp.mapDomain_comapDomain _ (qThreeFaceSquare_injective c u v w huv huw hvw hs)
  intro s hmem
  grind [qThreeFaceSquare_exhaustive]
end

section
open RACG Comb
variable {V : Type} [DecidableEq V] [LinearOrder V] {A : CommRel V}
theorem qThreeOrientedFaces_subdivision (c : QCube A) (u v w : V)
    (huv : v < u) (hvw : w < v) (hs : c.spx = {u, v, w}) :
    qSquareChainSubdivision
      (Finsupp.lmapDomain ℤ ℤ
        (qThreeFaceSquare c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
          (Ne.symm hvw.ne) hs) threeOrientedFaces) =
      cubeThreeSquareBoundary c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs := by
  let f := qThreeFaceSquare c u v w (Ne.symm huv.ne)
    (Ne.symm (hvw.trans huv).ne) (Ne.symm hvw.ne) hs
  have h0 (s : ZMod 2) : qSquareChainSubdivision (Finsupp.single (f (0, s)) 1) =
      cubeSquareSubdivision (qCubeFacet c u s) v w (Ne.symm hvw.ne)
        (threeFacet_vw_spx c (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne) hs s) := by
    rw [qSquare_subdivision_single _ 1 hvw
      (threeFacet_vw_spx c (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne) hs s)]
    simp [one_smul]
    rfl
  have h1 (s : ZMod 2) : qSquareChainSubdivision (Finsupp.single (f (1, s)) 1) =
      cubeSquareSubdivision (qCubeFacet c v s) u w (Ne.symm (hvw.trans huv).ne)
        (threeFacet_uw_spx c (Ne.symm huv.ne) (Ne.symm hvw.ne) hs s) := by
    rw [qSquare_subdivision_single _ 1 (hvw.trans huv)
      (threeFacet_uw_spx c (Ne.symm huv.ne) (Ne.symm hvw.ne) hs s)]
    simp [one_smul]
    rfl
  have h2 (s : ZMod 2) : qSquareChainSubdivision (Finsupp.single (f (2, s)) 1) =
      cubeSquareSubdivision (qCubeFacet c w s) u v (Ne.symm huv.ne)
        (threeFacet_uv_spx c (Ne.symm (hvw.trans huv).ne) (Ne.symm hvw.ne) hs s) := by
    rw [qSquare_subdivision_single _ 1 huv
      (threeFacet_uv_spx c (Ne.symm (hvw.trans huv).ne) (Ne.symm hvw.ne) hs s)]
    simp [one_smul]
    rfl
  simp [threeOrientedFaces, map_sub, map_add,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [h0, h0, h1, h1, h2, h2]
  unfold cubeThreeSquareBoundary
  abel

/-- Every actual square cycle supported on a three-cube's facets subdivides to a scalar
multiple of its actual oriented cubical boundary. -/
theorem qThreeFacetCycle_subdivision (c : QCube A) (u v w : V)
    (huv : v < u) (hvw : w < v) (hs : c.spx = {u, v, w})
    (r : QSquare A →₀ ℤ) (hr : ∀ s ∈ r.support, s.1 < c)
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
  have hz : qSquareCubicalBoundary (Finsupp.lmapDomain ℤ ℤ f z) = 0 := by grind
  have hcoeff := qThreeFace_cycle_coefficients c u v w huv hvw hs z hz
  have he : z = z (0, 0) • threeOrientedFaces := by
    ext i
    rw [Finsupp.smul_apply, threeOrientedFaces_apply, hcoeff i]
    rfl
  refine ⟨z (0, 0), ?_⟩
  conv_lhs => rw [← hrecon, he, map_smul, map_smul]
  exact congrArg (fun x => z (0, 0) • x) (qThreeOrientedFaces_subdivision c u v w huv hvw hs)
end

end FiniteChains.Davis

