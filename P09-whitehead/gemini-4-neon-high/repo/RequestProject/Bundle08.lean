module

public import RequestProject.Bundle07
public import RequestProject.Bundle05
public import RequestProject.Bundle06
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.Subpath
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
public import RequestProject.Bundle03
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import RequestProject.Bundle01
public import RequestProject.Bundle04
public import RequestProject.Bundle00
public import RequestProject.Bundle02

@[expose] public section
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u v w x

section
/-! Cellular representatives for actual attaching circle maps, including
maps whose chosen starting point is not in the one-skeleton. Four endpoint
motions are extended over the sides, then genuine path cellularization
and corner-compatible homotopy pasting finish the construction. -/

open scoped Topology unitInterval
open Topology

namespace FiniteChains.ClassicalCW
open RelativeAttachment

def pointVertexInOneSkeleton (K : Whitehead.TwoComplex) (x : K) : OneSkeleton K :=
  ⟨vertexPoint (pointVertex x), by
    apply CWComplex.skeletonLT_mono (C := (Set.univ : Set K))
      (show (0 : ℕ∞) + 1 ≤ 2 by norm_num)
    apply CWComplex.closedCell_subset_skeletonLT 0 (pointVertex x)
    rw [RelCWComplex.closedCell_zero_eq_singleton]
    rfl⟩

/-- Any continuous square-boundary map can be moved into the original
one-skeleton, without any initial condition on its corner values. -/
theorem squareBoundary_into_oneSkeleton (K : Whitehead.TwoComplex)
    (r : C(SquareBoundary, K)) :
    ∃ q : C(SquareBoundary, OneSkeleton K),
      r.Homotopic ((⟨Subtype.val, continuous_subtype_val⟩ : C(OneSkeleton K, K)).comp q) := by
  let v := fun z => pointVertexInOneSkeleton K (r z)
  let p (z : SquareBoundary) := pointVertexPath (r z)
  let E (s : SquareSide) := intervalEndpointExtension (r.comp (squareSideMap s))
    (p (squareSideMap s 0)) (p (squareSideMap s 1))
  have hE : ∀ s τ t, t = 0 ∨ t = 1 →
      (E s).map (τ, t) = p (squareSideMap s t) τ := by
    intro s τ t ht
    rcases ht with rfl | rfl
    · exact (E s).side_zero τ
    · exact (E s).side_one τ
  let G := squareBoundaryHomotopyPasting (fun s => (E s).map) (fun τ z => p z τ) hE
  let r₁ : C(SquareBoundary, K) := G.comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩
  have hG₀ : ∀ z, G (0, z) = r z := by
    intro z
    obtain ⟨⟨s, t⟩, rfl⟩ := squareSideQuotient_surjective z
    erw [squareBoundaryHomotopyPasting_side]
    exact (E s).zero t
  let H₀ : r.Homotopy r₁ := {
    toContinuousMap := G
    map_zero_left := hG₀
    map_one_left := fun _ => rfl }
  let l (s : SquareSide) : Path (v (squareSideMap s 0)).val (v (squareSideMap s 1)).val := {
    toFun := fun t => (E s).map (1, t)
    continuous_toFun := (E s).map.continuous.comp (continuous_const.prodMk continuous_id)
    source' := ((E s).side_zero 1).trans (p (squareSideMap s 0)).target
    target' := ((E s).side_one 1).trans (p (squareSideMap s 1)).target }
  have hl : ∀ s, ∃ q : Path (v (squareSideMap s 0)) (v (squareSideMap s 1)),
      (l s).Homotopic (q.map continuous_subtype_val) := by
    intro s
    exact path_into_oneSkeleton K _ _ (l s)
  choose q hq using hl
  have hqV : ∀ s t, t = 0 ∨ t = 1 → q s t = v (squareSideMap s t) := by simp_all
  let Q := squareBoundaryPasting (fun s => (q s).toContinuousMap) v hqV
  let H (s : SquareSide) := Classical.choice (hq s)
  have hHV : ∀ s τ t, t = 0 ∨ t = 1 →
      H s (τ, t) = (v (squareSideMap s t)).val := by
    intro s τ t ht
    rcases ht with rfl | rfl
    · simp
    · simp
  let G₁ := squareBoundaryHomotopyPasting (fun s => (H s).toHomotopy.toContinuousMap)
    (fun _ z => (v z).val) hHV
  let ι : C(OneSkeleton K, K) := ⟨Subtype.val, continuous_subtype_val⟩
  let H₁ : r₁.Homotopy (ι.comp Q) := {
    toContinuousMap := G₁
    map_zero_left := by
      intro z
      obtain ⟨⟨s, t⟩, rfl⟩ := squareSideQuotient_surjective z
      change G₁ (0, squareSideMap s t) = G (1, squareSideMap s t)
      rw [squareBoundaryHomotopyPasting_side, squareBoundaryHomotopyPasting_side]
      exact (H s).apply_zero t
    map_one_left := by
      intro z
      obtain ⟨⟨s, t⟩, rfl⟩ := squareSideQuotient_surjective z
      change G₁ (1, squareSideMap s t) = (Q (squareSideMap s t)).val
      rw [squareBoundaryHomotopyPasting_side, squareBoundaryPasting_side]
      exact (H s).apply_one t }
  exact ⟨Q, ⟨H₀.trans H₁⟩⟩

/-- This is the actual normed circle used by classical CW attachments,
not a replacement of the attaching domain by a combinatorial loop. -/
theorem boundary_into_oneSkeleton (K : Whitehead.TwoComplex)
    (r : C(UnitBoundary (Fin 2 → ℝ), K)) :
    ∃ q,
      r.Homotopic ((⟨Subtype.val, continuous_subtype_val⟩ : C(OneSkeleton K, K)).comp q) := by
  let e := unitBoundarySquareHomeomorph
  obtain ⟨q, hq⟩ := squareBoundary_into_oneSkeleton K (r.comp e.symm.toContinuousMap)
  refine ⟨q.comp e.toContinuousMap, ?_⟩
  have h := hq.comp (ContinuousMap.Homotopic.refl e.toContinuousMap)
  simp_all

/-- Arbitrary families are cellularized simultaneously. Each new boundary
has finite support in the original lower-dimensional cells; the whole
family and the old CW complex may both be infinite. -/
theorem boundaryFamily_into_oneSkeleton (K : Whitehead.TwoComplex) {J : Type}
    (r : C(BoundaryFamily J (Fin 2 → ℝ), K)) :
    ∃ q,
      r.Homotopic q ∧ FiniteLowerBoundary 2 q := by
  let rj (j : J) :=
    r.comp (⟨fun a => ⟨j, a⟩, by
      exact continuous_sigmaMk («σ» := fun _ => UnitBoundary (Fin 2 → ℝ)) (i := j)⟩ :
        C(UnitBoundary (Fin 2 → ℝ), BoundaryFamily J (Fin 2 → ℝ)))
  have hj := fun j => boundary_into_oneSkeleton K (rj j)
  choose q hq using hj
  let ι : C(OneSkeleton K, K) := ⟨Subtype.val, continuous_subtype_val⟩
  let Q : C(BoundaryFamily J (Fin 2 → ℝ), K) :=
    ⟨fun a => (q a.1 a.2).val,
      continuous_sigma (fun j => continuous_subtype_val.comp (q j).continuous)⟩
  refine ⟨Q, ⟨sigmaHomotopyOf hq⟩, ?_⟩
  letI : CompactSpace (UnitBoundary (Fin 2 → ℝ)) := isCompact_iff_compactSpace.mp (by
    convert isCompact_sphere (0 : Fin 2 → ℝ) 1 using 1
    ext x
    simp
    rfl)
  intro j
  obtain ⟨support, hsupport⟩ := IsCompact.finite_lower_support (isCompact_range (ι.comp (q j)).continuous) 2
    (by rintro _ ⟨a, rfl⟩; exact (q j a).property)
  tauto

end FiniteChains.ClassicalCW
end

section
/-! Genuine attaching-circle maps into a graph can be replaced by finite
words in its actual edges, through homotopies entirely in that graph. Four
side words retain their exact parametrized attaching map. Pending Lean
verification. -/

open scoped unitInterval
open Set Topology

namespace FiniteChains.ClassicalGraphModel
open RelativeAttachment ContinuousEdgeWords

variable {V J : Type} [TopologicalSpace V]
  (r : BoundaryFamily J (Fin 1 → ℝ) → V)

/-- Finite words on the four sides, with their exact corner incidences. -/
structure BoundaryWords where
  vertex : SquareBoundary → V
  word : SquareSide → List (J × Bool)
  isPath : ∀ s, Comb.IsPath (graphSrc r) (graphTgt r) (word s)
    (vertex (squareSideMap s 0)) (vertex (squareSideMap s 1))

namespace BoundaryWords

variable {r} (W : BoundaryWords r)

def sidePath s :
    Path (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)) (W.vertex (squareSideMap s 0)))
      (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)) (W.vertex (squareSideMap s 1))) :=
  realize (graphSrc r) (graphTgt r) (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)))
    (graphEdgePath r) (W.word s) (W.isPath s)

theorem sidePath_endpoint s t (ht : t = 0 ∨ t = 1) :
    W.sidePath s t = old r (boundaryFamilyInclusion J (Fin 1 → ℝ))
      (W.vertex (squareSideMap s t)) := by
  rcases ht with rfl | rfl
  · simp
  · simp

def squareMap : C(SquareBoundary, DiskAttachment r) :=
  squareBoundaryPasting (fun s => (W.sidePath s).toContinuousMap)
    (fun z => old r (boundaryFamilyInclusion J (Fin 1 → ℝ)) (W.vertex z))
    W.sidePath_endpoint

@[simp] theorem squareMap_side s t :
    W.squareMap (squareSideMap s t) = W.sidePath s t :=
  squareBoundaryPasting_side _ _ _ s t

def boundaryMap : C(UnitBoundary (Fin 2 → ℝ), DiskAttachment r) :=
  W.squareMap.comp unitBoundarySquareHomeomorph.toContinuousMap

/-- The based combinatorial word obtained by travelling around the four
sides, reversing the two sides whose coordinate direction opposes travel. -/
def loopWord : List (J × Bool) :=
  List.append (α := J × Bool)
    (List.append (α := J × Bool)
      (List.append (W.word (0, false)) (W.word (1, true)))
      (Comb.revPath (X := graphCx r) (W.word (0, true))))
    (Comb.revPath (X := graphCx r) (W.word (1, false)))

theorem corner01 : squareSideMap (0, false) 1 = squareSideMap (1, true) 0 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

theorem corner11 : squareSideMap (1, true) 1 = squareSideMap (0, true) 1 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

theorem corner10 : squareSideMap (0, true) 0 = squareSideMap (1, false) 1 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

theorem corner00 : squareSideMap (1, false) 0 = squareSideMap (0, false) 0 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

theorem loopWord_isPath : Comb.IsPath (graphSrc r) (graphTgt r) W.loopWord
    (W.vertex (squareSideMap (0, false) 0)) (W.vertex (squareSideMap (0, false) 0)) := by
  have h₀ := W.isPath (0, false)
  have h₁ := W.isPath (1, true)
  have h₂ := Comb.isPath_revPath (X := graphCx r) (W.isPath (0, true))
  have h₃ := Comb.isPath_revPath (X := graphCx r) (W.isPath (1, false))
  rw [← corner01] at h₁
  rw [← corner11] at h₂
  rw [← corner10, corner00] at h₃
  exact ((h₀.append h₁).append h₂).append h₃

end BoundaryWords

/-- The endpoint motions and edge-word homotopies descend through the
actual four-side quotient. No cellular approximation premise is assumed. -/
theorem squareMap_homotopic_boundaryWords [DiscreteTopology V] (hr : Continuous r)
    (f : C(SquareBoundary, DiskAttachment r)) :
    ∃ W : BoundaryWords r, f.Homotopic W.squareMap := by
  let v := fun z => graphSnap r (f z)
  let p (z : SquareBoundary) := graphConnector r (f z)
  let E (s : SquareSide) := intervalEndpointExtension (f.comp (squareSideMap s))
    (p (squareSideMap s 0)) (p (squareSideMap s 1))
  have hE : ∀ s τ t, t = 0 ∨ t = 1 →
      (E s).map (τ, t) = p (squareSideMap s t) τ := by
    intro s τ t ht
    rcases ht with rfl | rfl
    · exact (E s).side_zero τ
    · exact (E s).side_one τ
  let G := squareBoundaryHomotopyPasting (fun s => (E s).map) (fun τ z => p z τ) hE
  let f₁ : C(SquareBoundary, DiskAttachment r) :=
    G.comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩
  let H₀ : f.Homotopy f₁ := {
    toContinuousMap := G
    map_zero_left := by
      intro z
      obtain ⟨⟨s, t⟩, rfl⟩ := squareSideQuotient_surjective z
      change G (0, squareSideMap s t) = f (squareSideMap s t)
      rw [squareBoundaryHomotopyPasting_side]
      exact (E s).zero t
    map_one_left := fun _ => rfl }
  let l (s : SquareSide) :
      Path (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)) (v (squareSideMap s 0)))
        (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)) (v (squareSideMap s 1))) := {
    toFun := fun t => (E s).map (1, t)
    continuous_toFun := (E s).map.continuous.comp (continuous_const.prodMk continuous_id)
    source' := ((E s).side_zero 1).trans (p (squareSideMap s 0)).target
    target' := ((E s).side_one 1).trans (p (squareSideMap s 1)).target }
  have hwords := fun s => graph_path_isWord r hr _ _ (l s)
  choose w hw Hwords using hwords
  let W : BoundaryWords r := ⟨v, w, hw⟩
  let H (s : SquareSide) := Classical.choice (Hwords s)
  have hHV : ∀ s τ t, t = 0 ∨ t = 1 →
      H s (τ, t) = old r (boundaryFamilyInclusion J (Fin 1 → ℝ))
        (v (squareSideMap s t)) := by
    intro s τ t ht
    rcases ht with rfl | rfl
    · simp
    · simp
  let G₁ := squareBoundaryHomotopyPasting (fun s => (H s).toHomotopy.toContinuousMap)
    (fun _ z => old r (boundaryFamilyInclusion J (Fin 1 → ℝ)) (v z)) hHV
  let H₁ : f₁.Homotopy W.squareMap := {
    toContinuousMap := G₁
    map_zero_left := by
      intro z
      obtain ⟨⟨s, t⟩, rfl⟩ := squareSideQuotient_surjective z
      change G₁ (0, squareSideMap s t) = G (1, squareSideMap s t)
      rw [squareBoundaryHomotopyPasting_side, squareBoundaryHomotopyPasting_side]
      exact (H s).apply_zero t
    map_one_left := by
      intro z
      obtain ⟨⟨s, t⟩, rfl⟩ := squareSideQuotient_surjective z
      change G₁ (1, squareSideMap s t) = W.squareMap (squareSideMap s t)
      rw [squareBoundaryHomotopyPasting_side, BoundaryWords.squareMap_side]
      exact (H s).apply_one t }
  exact ⟨W, ⟨H₀.trans H₁⟩⟩

theorem boundaryMap_homotopic_boundaryWords [DiscreteTopology V] (hr : Continuous r)
    (f : C(UnitBoundary (Fin 2 → ℝ), DiskAttachment r)) :
    ∃ W : BoundaryWords r, f.Homotopic W.boundaryMap := by
  let e := unitBoundarySquareHomeomorph
  obtain ⟨W, hW⟩ := squareMap_homotopic_boundaryWords r hr (f.comp e.symm.toContinuousMap)
  refine ⟨W, ?_⟩
  have H := hW.comp (ContinuousMap.Homotopic.refl e.toContinuousMap)
  aesop

end FiniteChains.ClassicalGraphModel
end

section
/-! Explicit disk coordinates for strict order triangles. The bottom
edge of the square is collapsed to vertex 0, while its other three sides
read edges 01, 12, and 02. The map is a quotient on the closed disk and a
homeomorphism on interiors. No orientation of the previously chosen
convex-simplex homeomorphism is assumed. Pending final Lean verification. -/

open scoped unitInterval Topology
namespace FiniteChains.OrderTriangleDisk
open RelativeAttachment Topology

abbrev Triangle := stdSimplex ℝ (Fin 3)
abbrev Square := Fin 2 → I

def parametrization : C(Square, Triangle) where
  toFun z := ⟨![1 - (z 1 : ℝ), (z 1 : ℝ) * (1 - (z 0 : ℝ)),
      (z 1 : ℝ) * (z 0 : ℝ)], by
    constructor
    · intro i
      fin_cases i
      · exact sub_nonneg.mpr (z 1).property.2
      · exact mul_nonneg (z 1).property.1 (sub_nonneg.mpr (z 0).property.2)
      · exact mul_nonneg (z 1).property.1 (z 0).property.1
    · rw [Fin.sum_univ_three]
      dsimp
      ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp <;> fun_prop

theorem coordinate_sum (z : Triangle) : z.val 0 + z.val 1 + z.val 2 = 1 :=
  (Fin.sum_univ_three z.val).symm.trans z.property.2

theorem remaining_nonneg (z : Triangle) : 0 ≤ 1 - z.val 0 := by
  have hs := coordinate_sum z
  linarith [z.property.1 1, z.property.1 2]

theorem remaining_zero (z : Triangle) (h : 1 - z.val 0 = 0) :
    z.val 1 = 0 ∧ z.val 2 = 0 := by
  have hs := coordinate_sum z
  constructor <;> linarith [z.property.1 1, z.property.1 2]

def sectionPoint (z : Triangle) : Square :=
  ![⟨z.val 2 / (1 - z.val 0), by
      constructor
      · exact div_nonneg (z.property.1 2) (remaining_nonneg z)
      · by_cases h : 1 - z.val 0 = 0
        · simp [h]
        · apply (div_le_one (lt_of_le_of_ne (remaining_nonneg z) (Ne.symm h))).mpr
          have hs := coordinate_sum z
          linarith [z.property.1 1]⟩,
    ⟨1 - z.val 0, remaining_nonneg z, by linarith [z.property.1 0]⟩]

theorem parametrization_section z : parametrization (sectionPoint z) = z := by
  apply Subtype.ext
  funext i
  have hs := coordinate_sum z
  by_cases h : 1 - z.val 0 = 0
  · obtain ⟨h₁, h₂⟩ := remaining_zero z h
    fin_cases i <;> simp [parametrization, sectionPoint, h, h₁, h₂]
    linarith
  · fin_cases i
    · change 1 - (1 - z.val 0) = z.val 0
      ring
    · change (1 - z.val 0) * (1 - z.val 2 / (1 - z.val 0)) = z.val 1
      rw [mul_sub, mul_one, mul_div_cancel₀ _ h]
      linarith
    · change (1 - z.val 0) * (z.val 2 / (1 - z.val 0)) = z.val 2
      exact mul_div_cancel₀ _ h



def SquareInterior (z : Square) : Prop := ∀ i, 0 < (z i : ℝ) ∧ (z i : ℝ) < 1

theorem parametrization_positive_iff z :
    (∀ i, 0 < (parametrization z).val i) ↔ SquareInterior z := by
  constructor
  · intro h
    have h₀ : 0 < 1 - (z 1 : ℝ) := h 0
    have h₁ : 0 < (z 1 : ℝ) * (1 - (z 0 : ℝ)) := h 1
    have h₂ : 0 < (z 1 : ℝ) * (z 0 : ℝ) := h 2
    have hxy :=
      (mul_pos_iff.mp h₂).resolve_right
        (fun hneg => (not_lt_of_ge (z 1).property.1) hneg.1)
    have hy := hxy.1
    have hx := hxy.2
    have hx' := (mul_pos_iff_of_pos_left hy).mp h₁
    intro i
    fin_cases i <;> dsimp <;> constructor <;> linarith
  · intro h i
    fin_cases i
    · exact sub_pos.mpr (h 1).2
    · exact mul_pos (h 1).1 (sub_pos.mpr (h 0).2)
    · exact mul_pos (h 1).1 (h 0).1

theorem parametrization_injective_off_collapsed_side {z w}
    (hz : (z 1 : ℝ) ≠ 0) (h : parametrization z = parametrization w) : z = w := by
  have hy : (z 1 : ℝ) = (w 1 : ℝ) := by
    have he := congrArg (fun t => t.val 0) h
    change 1 - (z 1 : ℝ) = 1 - (w 1 : ℝ) at he
    linarith
  have hx : (z 0 : ℝ) = (w 0 : ℝ) := by
    have he := congrArg (fun t => t.val 2) h
    change (z 1 : ℝ) * (z 0 : ℝ) = (w 1 : ℝ) * (w 0 : ℝ) at he
    rw [← hy] at he
    exact (mul_left_cancel₀ hz) he
  funext i
  ext
  fin_cases i
  · exact hx
  · exact hy

def squareBallHomeomorph : ClosedUnitBall (Fin 2 → ℝ) ≃ₜ Square where
  toFun x i := ⟨(x.val i + 1) / 2, by
    have hi : |x.val i| ≤ 1 := by
      simpa using (norm_le_pi_norm x.val i).trans x.property
    obtain ⟨hl, hu⟩ := abs_le.mp hi
    constructor <;> linarith⟩
  invFun z := ⟨fun i => 2 * (z i : ℝ) - 1, by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    have hi := (z i).property
    constructor <;> linarith [hi.1, hi.2]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    dsimp
    ring
  right_inv z := by
    funext i
    apply Subtype.ext
    dsimp
    ring
  continuous_toFun := by
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    exact (((continuous_apply i).comp continuous_subtype_val).add continuous_const).div_const 2
  continuous_invFun := by fun_prop

theorem squareBallHomeomorph_interior x :
    SquareInterior (squareBallHomeomorph x) ↔ ‖x.val‖ < 1 := by
  rw [pi_norm_lt_iff zero_lt_one]
  constructor
  · intro h i
    have hi := h i
    rw [Real.norm_eq_abs]
    apply abs_lt.mpr
    change 0 < (x.val i + 1) / 2 ∧ (x.val i + 1) / 2 < 1 at hi
    constructor <;> linarith [hi.1, hi.2]
  · intro h i
    have hi := abs_lt.mp (by simpa [Real.norm_eq_abs] using h i)
    change 0 < (x.val i + 1) / 2 ∧ (x.val i + 1) / 2 < 1
    constructor <;> linarith [hi.1, hi.2]

theorem squareBallHomeomorph_boundary z :
    squareBallHomeomorph (unitBoundaryInclusion _ z) =
      (unitBoundarySquareHomeomorph z).val := rfl

def disk : C(ClosedUnitBall (Fin 2 → ℝ), Triangle) :=
  parametrization.comp squareBallHomeomorph.toContinuousMap

theorem disk_positive_iff x :
    (∀ i, 0 < (disk x).val i) ↔ ‖x.val‖ < 1 :=
  (parametrization_positive_iff _).trans (squareBallHomeomorph_interior x)

theorem disk_isQuotientMap : IsQuotientMap disk :=
  (parametrization.continuous.isClosedMap.isQuotientMap
        parametrization.continuous (fun z => ⟨sectionPoint z, parametrization_section z⟩)).comp squareBallHomeomorph.isQuotientMap

theorem disk_injOn_interior : Set.InjOn disk {x | ‖x.val‖ < 1} := by
  intro x hx y _ h
  apply squareBallHomeomorph.injective
  exact parametrization_injective_off_collapsed_side
    (ne_of_gt (((squareBallHomeomorph_interior x).mpr hx) 1).1) h

end FiniteChains.OrderTriangleDisk
end

section
/-! Elementary simple-arc gluing and an explicit homeomorphism from the
actual normed-circle boundary onto a once-traversed Hausdorff simple loop.
The proof uses the concrete interval quotient, not a classification theorem.
Pending Lean verification. -/

open scoped unitInterval
open Topology

namespace FiniteChains.RelativeAttachment

variable {X : Type} [TopologicalSpace X]

theorem path_trans_injective {a b c : X} (p : Path a b) (q : Path b c)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hmeet : ∀ s t : I, p s = q t → p s = b) : Function.Injective (p.trans q) := by
  intro s t h
  by_cases hs : (s : ℝ) ≤ 1 / 2 <;> by_cases ht : (t : ℝ) ≤ 1 / 2
  · grind
  · rw [Path.trans_apply, Path.trans_apply, dif_pos hs, dif_neg ht] at h
    have hb := hmeet _ _ h
    have hv := congrArg (fun z : I => (z : ℝ)) (hp (hb.trans p.target.symm))
    have hw := congrArg (fun z : I => (z : ℝ)) (hq ((h.symm.trans hb).trans q.source.symm))
    apply Subtype.ext
    dsimp at hv hw
    linarith
  · rw [Path.trans_apply, Path.trans_apply, dif_neg hs, dif_pos ht] at h
    have hb := hmeet _ _ h.symm
    have hv := congrArg (fun z : I => (z : ℝ)) (hp (hb.trans p.target.symm))
    have hw := congrArg (fun z : I => (z : ℝ)) (hq ((h.trans hb).trans q.source.symm))
    apply Subtype.ext
    dsimp at hv hw
    linarith
  · grind

/-- Two arcs meeting only at their endpoints form a loop with exactly the
expected endpoint identification. -/
theorem path_trans_loop_fiber {a b : X} (p : Path a b) (q : Path b a)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hmeet : ∀ s t : I, p s = q t → p s = a ∨ p s = b)
    {s t : I} (h : (p.trans q) s = (p.trans q) t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  by_cases hs : (s : ℝ) ≤ 1 / 2 <;> by_cases ht : (t : ℝ) ≤ 1 / 2
  · grind
  · rw [Path.trans_apply, Path.trans_apply, dif_pos hs, dif_neg ht] at h
    rcases hmeet _ _ h with ha | hb
    · have hv := congrArg (fun z : I => (z : ℝ)) (hp (ha.trans p.source.symm))
      have hw := congrArg (fun z : I => (z : ℝ)) (hq ((h.symm.trans ha).trans q.target.symm))
      exact Or.inr (Or.inl ⟨Subtype.ext (by change (s : ℝ) = 0; dsimp at hv; linarith),
        Subtype.ext (by change (t : ℝ) = 1; dsimp at hw; linarith)⟩)
    · have hv := congrArg (fun z : I => (z : ℝ)) (hp (hb.trans p.target.symm))
      have hw := congrArg (fun z : I => (z : ℝ)) (hq ((h.symm.trans hb).trans q.source.symm))
      exact Or.inl (Subtype.ext (by dsimp at hv hw; linarith))
  · rw [Path.trans_apply, Path.trans_apply, dif_neg hs, dif_pos ht] at h
    rcases hmeet _ _ h.symm with ha | hb
    · have hv := congrArg (fun z : I => (z : ℝ)) (hp (ha.trans p.source.symm))
      have hw := congrArg (fun z : I => (z : ℝ)) (hq ((h.trans ha).trans q.target.symm))
      exact Or.inr (Or.inr ⟨Subtype.ext (by change (s : ℝ) = 1; dsimp at hw; linarith),
        Subtype.ext (by change (t : ℝ) = 0; dsimp at hv; linarith)⟩)
    · have hv := congrArg (fun z : I => (z : ℝ)) (hp (hb.trans p.target.symm))
      have hw := congrArg (fun z : I => (z : ℝ)) (hq ((h.trans hb).trans q.source.symm))
      exact Or.inl (Subtype.ext (by dsimp at hv hw; linarith))
  · grind

theorem squareLoopDesc_bijective {a : X} (p : Path a a)
    (hsur : Function.Surjective p)
    (hfiber : ∀ s t, p s = p t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) :
    Function.Bijective (squareLoopDesc p) := by
  constructor
  · intro x y h
    obtain ⟨s, rfl⟩ := squareBoundaryTraversal_surjective x
    obtain ⟨t, rfl⟩ := squareBoundaryTraversal_surjective y
    rw [squareLoopDesc_traversal, squareLoopDesc_traversal] at h
    rcases hfiber s t h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · simp
    · simp
  · intro x
    obtain ⟨t, rfl⟩ := hsur x
    exact ⟨squareBoundaryTraversal t, squareLoopDesc_traversal p t⟩

def simpleLoopSquareHomeomorph [T2Space X] {a : X} (p : Path a a)
    (hsur : Function.Surjective p)
    (hfiber : ∀ s t : I, p s = p t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) :
    SquareBoundary ≃ₜ X := by
  letI : CompactSpace SquareBoundary := ⟨by
    simpa only [Set.range_eq_univ.mpr squareBoundaryTraversal_surjective] using
      (isCompact_range squareBoundaryTraversal.continuous)⟩
  exact Continuous.homeoOfEquivCompactToT2 (f :=
    Equiv.ofBijective (squareLoopDesc p) (squareLoopDesc_bijective p hsur hfiber))
    (squareLoopDesc p).continuous

def simpleLoopBoundaryHomeomorph [T2Space X] {a : X} (p : Path a a)
    (hsur : Function.Surjective p)
    (hfiber : ∀ s t : I, p s = p t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) :
    UnitBoundary (Fin 2 → ℝ) ≃ₜ X :=
  unitBoundarySquareHomeomorph.trans (simpleLoopSquareHomeomorph p hsur hfiber)

@[simp] theorem simpleLoopSquareHomeomorph_traversal [T2Space X] {a : X} (p : Path a a)
    (hsur : Function.Surjective p)
    (hfiber : ∀ s t, p s = p t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) (t : I) :
    simpleLoopSquareHomeomorph p hsur hfiber (squareBoundaryTraversal t) = p t :=
  squareLoopDesc_traversal p t

end FiniteChains.RelativeAttachment
end

section
/-! Nonempty finite concatenation without an inserted constant initial or
terminal segment. It preserves injectivity when different arcs only meet
at consecutive endpoints. This is the parameter used for actual finite
circle homeomorphisms. Pending Lean verification. -/

open scoped unitInterval
open Set

namespace FiniteChains.RelativeAttachment

variable {X : Type} [TopologicalSpace X]

/-- `n+1` arcs, with no artificial stationary part. -/
def arcConcat : (n : ℕ) → (v : Fin (n + 2) → X) →
    (∀ i : Fin (n + 1), Path (v i.castSucc) (v i.succ)) → Path (v 0) (v (Fin.last (n + 1)))
  | 0, _, F => F 0
  | n + 1, v, F =>
      (arcConcat n (v ∘ Fin.castSucc) (fun i => F i.castSucc)).trans (F (Fin.last (n + 1)))

theorem arcConcat_homotopic_concat n (v : Fin (n + 2) → X)
    (F : ∀ i : Fin (n + 1), Path (v i.castSucc) (v i.succ)) :
    (arcConcat n v F).Homotopic (Path.concat v F) := by
  induction n with
  | zero =>
    rw [Path.concat_succ, Path.concat_zero]
    exact (Path.Homotopic.refl_trans (F 0)).symm
  | succ n ih =>
    rw [Path.concat_succ]
    exact (ih (v ∘ Fin.castSucc) (fun i => F i.castSucc)).hcomp
      (Path.Homotopic.refl (F (Fin.last (n + 1))))

theorem arcConcat_range n (v : Fin (n + 2) → X)
    (F : ∀ i : Fin (n + 1), Path (v i.castSucc) (v i.succ)) x :
    x ∈ Set.range (arcConcat n v F) ↔ ∃ i, x ∈ Set.range (F i) := by
  induction n with
  | zero => aesop
  | succ n ih =>
    erw [Path.trans_range, Set.mem_union, ih]
    constructor
    · rintro (⟨i, hi⟩ | hlast)
      · tauto
      · tauto
    · rintro ⟨i, hi⟩
      refine Fin.lastCases (fun hi => Or.inr hi)
        (fun j hj => Or.inl ⟨j, hj⟩) i hi

theorem arcConcat_injective (n : ℕ) (v : Fin (n + 2) → X)
    (F : ∀ i : Fin (n + 1), Path (v i.castSucc) (v i.succ))
    (hF : ∀ i, Function.Injective (F i))
    (hmeet : ∀ i j : Fin (n + 1), i < j → ∀ s t : I,
      F i s = F j t → s = 1 ∧ t = 0) : Function.Injective (arcConcat n v F) := by
  induction n with
  | zero => exact hF 0
  | succ n ih =>
    apply path_trans_injective
    · exact ih (v ∘ Fin.castSucc) (fun i => F i.castSucc)
        (fun i => hF i.castSucc)
        (fun i j hij s t h => hmeet i.castSucc j.castSucc hij s t h)
    · exact hF (Fin.last (n + 1))
    · intro s t h
      obtain ⟨i, u, hu⟩ := (arcConcat_range n (v ∘ Fin.castSucc)
        (fun i => F i.castSucc) _).mp ⟨s, rfl⟩
      have ht := (hmeet i.castSucc (Fin.last (n + 1))
        (by exact Fin.castSucc_lt_last i) u t (hu.trans h)).2
      rw [ht, (F (Fin.last (n + 1))).source] at h
      exact h

end FiniteChains.RelativeAttachment
end

namespace FiniteChains.ClassicalGraphModel.BoundaryWords
section
open RelativeAttachment ContinuousEdgeWords
open scoped unitInterval
variable {V J : Type} [TopologicalSpace V]
    {r : BoundaryFamily J (Fin 1 → ℝ) → V} (W : BoundaryWords r)
theorem corner01Eq : squareSideMap (0, false) 1 = squareSideMap (1, true) 0 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

theorem corner11Eq : squareSideMap (1, true) 1 = squareSideMap (0, true) 1 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

theorem corner10Eq : squareSideMap (0, true) 0 = squareSideMap (1, false) 1 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

theorem corner00Eq : squareSideMap (1, false) 0 = squareSideMap (0, false) 0 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

theorem realize_cast_eq {V E X : Type} [TopologicalSpace X]
    (src tgt : E → V) (v : V → X) (edge : ∀ e, Path (v (src e)) (v (tgt e)))
    l {a b a' b'}
    hl hl'
    (ha : a' = a) (hb : b' = b) :
    (realize src tgt v edge l hl).cast (congrArg v ha) (congrArg v hb) =
      realize src tgt v edge l hl' := by
  cases ha
  cases hb
  rfl

def loopRealization :
    Path (old r (boundaryFamilyInclusion J _) (W.vertex squareCorner00))
      (old r (boundaryFamilyInclusion J _) (W.vertex squareCorner00)) :=
  realize (graphSrc r) (graphTgt r) (old r (boundaryFamilyInclusion J _))
    (graphEdgePath r) W.loopWord W.loopWord_isPath

theorem corner_value s t (ht : t = 0 ∨ t = 1) :
    W.squareMap (squareSideMap s t) =
      old r (boundaryFamilyInclusion J _) (W.vertex (squareSideMap s t)) :=
  (W.squareMap_side s t).trans (W.sidePath_endpoint s t ht)

def baseEquality : old r (boundaryFamilyInclusion J _) (W.vertex squareCorner00) =
    W.squareMap squareCorner00 := (corner_value W (0, false) 0 (Or.inl rfl)).symm

def basedTraversal :
    Path (old r (boundaryFamilyInclusion J _) (W.vertex squareCorner00))
      (old r (boundaryFamilyInclusion J _) (W.vertex squareCorner00)) :=
  (squareBoundaryTraversal.map W.squareMap.continuous).cast W.baseEquality W.baseEquality

theorem basedTraversal_homotopic_loopRealization : W.basedTraversal.Homotopic W.loopRealization := by
  let vG := old r (boundaryFamilyInclusion J (Fin 1 → ℝ))
  let rel := realize (graphSrc r) (graphTgt r) vG (graphEdgePath r)
  let e₀ : vG (W.vertex squareCorner00) = W.squareMap squareCorner00 := W.baseEquality
  let e₁ : vG (W.vertex squareCorner01) = W.squareMap squareCorner01 := (corner_value W (0, false) 1 (Or.inr rfl)).symm
  let e₂ : vG (W.vertex squareCorner11) = W.squareMap squareCorner11 := (corner_value W (0, true) 1 (Or.inr rfl)).symm
  let e₃ : vG (W.vertex squareCorner10) = W.squareMap squareCorner10 := (corner_value W (0, true) 0 (Or.inl rfl)).symm
  let D₀ := (squareTraversalLeft.map W.squareMap.continuous).cast e₀ e₁
  let D₁ := (squareTraversalTop.map W.squareMap.continuous).cast e₁ e₂
  let D₂ := (squareTraversalRight.map W.squareMap.continuous).cast e₂ e₃
  let D₃ := (squareTraversalBottom.map W.squareMap.continuous).cast e₃ e₀
  have ht : W.basedTraversal = (D₀.trans D₁).trans (D₂.trans D₃) := by
    unfold basedTraversal squareBoundaryTraversal; simp_rw [Path.map_trans]; rfl
  let l₀ := W.word (0, false); let l₁ := W.word (1, true)
  let l₂ := Comb.revPath (X := graphCx r) (W.word (0, true))
  let l₃ := Comb.revPath (X := graphCx r) (W.word (1, false))
  have hw₀ := W.isPath (0, false)
  have hw₁ : Comb.IsPath (graphSrc r) (graphTgt r) l₁ (W.vertex squareCorner01) (W.vertex squareCorner11) := by
    have hh := W.isPath (1, true); rwa [← corner01Eq, corner11Eq] at hh
  have hw₂ := Comb.isPath_revPath (X := graphCx r) (W.isPath (0, true))
  have hw₃ : Comb.IsPath (graphSrc r) (graphTgt r) l₃ (W.vertex squareCorner10) (W.vertex squareCorner00) := by
    have hh := Comb.isPath_revPath (X := graphCx r) (W.isPath (1, false)); rwa [← corner10Eq, corner00Eq] at hh
  have H₀ : D₀.Homotopic (rel l₀ hw₀) := by
    have he : D₀ = rel l₀ hw₀ := Path.ext (funext (W.squareMap_side (0, false)))
    rw [he]
  have H₁ : D₁.Homotopic (rel l₁ hw₁) := by
    have he : D₁ = rel l₁ hw₁ :=
      (Path.ext (funext (W.squareMap_side (1, true)))).trans
        (realize_cast_eq _ _ vG (graphEdgePath r) l₁ (W.isPath (1, true)) hw₁
          (congrArg W.vertex corner01Eq) (congrArg W.vertex corner11Eq.symm))
    rw [he]
  have H₂ : D₂.Homotopic (rel l₂ hw₂) := by
    rw [show D₂ = (W.sidePath (0, true)).symm from Path.ext (funext fun t => W.squareMap_side (0, true) (unitInterval.symm t))]
    exact realize_revPath (K := graphCx r) vG (graphEdgePath r) (W.word (0, true)) (W.isPath (0, true))
  have H₃ : D₃.Homotopic (rel l₃ hw₃) := by
    have ha := congrArg W.vertex corner10Eq; have hb := congrArg W.vertex corner00Eq.symm
    have hd : (W.sidePath (1, false)).symm.cast (congrArg vG ha) (congrArg vG hb) = D₃ :=
      Path.ext (funext fun t => (W.squareMap_side (1, false) (unitInterval.symm t)).symm)
    have hr := realize_cast_eq _ _ vG (graphEdgePath r) l₃ (Comb.isPath_revPath (X := graphCx r) (W.isPath (1, false))) hw₃ ha hb
    have HH := (realize_revPath (K := graphCx r) vG (graphEdgePath r) (W.word (1, false)) (W.isPath (1, false))).pathCast (congrArg vG ha) (congrArg vG hb)
    change ((W.sidePath (1, false)).symm.cast _ _).Homotopic ((rel l₃ _).cast _ _) at HH
    rwa [hd, hr] at HH
  have Hs : W.basedTraversal.Homotopic ((rel l₀ hw₀ |>.trans (rel l₁ hw₁)).trans ((rel l₂ hw₂).trans (rel l₃ hw₃))) := by
    rw [ht]; exact (H₀.hcomp H₁).hcomp (H₂.hcomp H₃)
  simpa [loopRealization, loopWord, rel, l₀, l₁, l₂, l₃, List.append_eq, List.append_assoc] using
    Hs.trans (((realize_append _ _ vG (graphEdgePath r) l₀ l₁ hw₀ hw₁).hcomp
      (realize_append _ _ vG (graphEdgePath r) l₂ l₃ hw₂ hw₃)).trans
      (realize_append _ _ vG (graphEdgePath r) (l₀ ++ l₁) (l₂ ++ l₃) (hw₀.append hw₁) (hw₂.append hw₃)))

theorem squareLoopDesc_basedTraversal : squareLoopDesc W.basedTraversal = W.squareMap := by
  have hc : squareLoopDesc W.basedTraversal =
      squareLoopDesc (squareBoundaryTraversal.map W.squareMap.continuous) := by
    apply ContinuousMap.ext
    intro z
    rfl
  simp_all [squareLoopDesc_map]

def loopBoundaryMap : C(UnitBoundary (Fin 2 → ℝ), DiskAttachment r) :=
  (squareLoopDesc W.loopRealization).comp unitBoundarySquareHomeomorph.toContinuousMap

theorem boundaryMap_homotopic_loopBoundaryMap : W.boundaryMap.Homotopic W.loopBoundaryMap := by
  have H := squareLoopDesc_homotopic W.basedTraversal_homotopic_loopRealization
  rw [W.squareLoopDesc_basedTraversal] at H
  exact H.comp (ContinuousMap.Homotopic.refl unitBoundarySquareHomeomorph.toContinuousMap)

theorem boundaryMap_homotopic_word : W.boundaryMap.Homotopic
    ((squareLoopDesc (realize (graphSrc r) (graphTgt r)
      (old r (boundaryFamilyInclusion J _)) (graphEdgePath r)
      W.loopWord W.loopWord_isPath)).comp unitBoundarySquareHomeomorph.toContinuousMap) :=
  W.boundaryMap_homotopic_loopBoundaryMap
end

end FiniteChains.ClassicalGraphModel.BoundaryWords

namespace MonoidAlgebra
section
variable {R M N P : Type*} [Semiring R]
theorem mapDomain_comp (f : M → N) (g : N → P) (x : MonoidAlgebra R M) :
    mapDomain (g ∘ f) x = mapDomain g (mapDomain f x) := by
  apply coeff_injective
  exact Finsupp.mapDomain_comp

@[simp] theorem mapDomain_id (x : MonoidAlgebra R M) : mapDomain id x = x := by
  apply coeff_injective
  exact Finsupp.mapDomain_id
end

end MonoidAlgebra

section
/-!
# The chain complex of the cover `K_N` and the Crowell exact sequence

Let `K` be the two-complex of a finite presentation `⟨x_1, …, x_n | r_1, …, r_m⟩`, let `F`
be the free group on the generators and let `Ñ ◁ F` be the normal subgroup corresponding
(Remark 1 of the paper) to a normal subgroup `N` of `G = π₁(K)`; write `Q = F/Ñ` for the
deck group of the cover `K_N`.  The cellular chain complex of `K_N` is the complex of free
left `ℤ[Q]`-modules

`ℤ[Q]^m --∂₂--> ℤ[Q]^n --∂₁--> ℤ[Q]`,
`∂₂(e_j) = (π(∂r_j/∂x_i))_i`,  `∂₁(e_i) = x_i - 1`,

where `π : ℤ[F] → ℤ[Q]` is the projection and `∂r/∂x` are the Fox derivatives.

This file builds that complex and proves everything about it that the paper uses:

* `FiniteChains.bdry1_bdry2` : it is a complex, `∂₁ ∘ ∂₂ = 0`;
* `FiniteChains.exists_bdry1_preimage` : the image of `∂₁` is the augmentation ideal, i.e.
  `H̃₀(K_N) = 0` — the cover is connected;
* `FiniteChains.exists_mem_of_bdry1_eq_zero` : **the Crowell exact sequence**, `ker ∂₁`
  consists exactly of the Fox vectors `(π(∂w/∂x_i))_i` of the elements `w ∈ Ñ`;
* `FiniteChains.exists_bdry2_preimage` : if `N` is perfect, i.e.
  `Ñ ≤ ⟪r_1, …, r_m⟫ ⊔ [Ñ, Ñ]`, then `ker ∂₁ = im ∂₂`, i.e. `H₁(K_N) = 0`;
* `FiniteChains.cover_acyclic` : consequently, if moreover `∂₂` is injective (that is
  `H₂(K_N) = ker ∂₂ = 0`, the requirements (2.2) of Section 2), the chain complex of the
  cover is acyclic.

This is the algebraic content of the passage "`N` perfect and `ker ∂_{2,N} = 0` implies
`K_N` acyclic" used in the proof of `(1) ⇒ (2)` of Theorem A.
-/

open scoped commutatorElement

namespace FiniteChains

open MonoidAlgebra

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (Nsub : Subgroup (FreeGroup α)) [Nsub.Normal]

/-- The group ring `ℤ[Q]` of the deck group `Q = F/Ñ` of the cover. -/
abbrev CoverRing : Type _ := MonoidAlgebra ℤ (FreeGroup α ⧸ Nsub)

/-- The projection `π : ℤ[F] → ℤ[Q]`. -/
def proj : FreeGroupRing α →+* CoverRing Nsub :=
  MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' Nsub)

/-- The image of a word in `ℤ[Q]`. -/
def qgrp (g : FreeGroup α) : CoverRing Nsub :=
  MonoidAlgebra.single (QuotientGroup.mk g) 1

/-- The augmentation `ℤ[Q] → ℤ`. -/
def augQ : CoverRing Nsub →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ (FreeGroup α ⧸ Nsub) 1).toRingHom

/-- A set-theoretic lift `ℤ[Q] → ℤ[F]` of the projection. -/
def liftQ (z : CoverRing Nsub) : FreeGroupRing α :=
  MonoidAlgebra.mapDomain (fun q => Quotient.out q) z

omit [Fintype α] [DecidableEq α] in
theorem proj_apply b :
    proj Nsub b = MonoidAlgebra.mapDomain (fun g => (QuotientGroup.mk g : FreeGroup α ⧸ Nsub)) b := rfl

omit [Fintype α] [DecidableEq α] in
@[simp] theorem proj_single g n :
    proj Nsub (single g n) = single (QuotientGroup.mk g : FreeGroup α ⧸ Nsub) n := by
  rw [proj_apply]
  exact MonoidAlgebra.mapDomain_single

omit [Fintype α] [DecidableEq α] in
theorem proj_grp (g : FreeGroup α) : proj Nsub (grp g) = qgrp Nsub g := by
  rw [grp_eq_single, proj_single, qgrp]

omit [Fintype α] [DecidableEq α] in
theorem qgrp_eq_one_of_mem {g} (hg : g ∈ Nsub) : qgrp Nsub g = 1 := by
  have h := (QuotientGroup.eq_one_iff g).2 hg
  rw [qgrp, h]
  rfl

omit [Fintype α] [DecidableEq α] in
theorem proj_grp_of_mem {g} (hg : g ∈ Nsub) : proj Nsub (grp g) = 1 := by
  rw [proj_grp, qgrp_eq_one_of_mem Nsub hg]

omit [Fintype α] [DecidableEq α] in
@[simp] theorem augQ_single q n : augQ Nsub (single q n) = n := by
  simp [augQ]

omit [Fintype α] [DecidableEq α] in
theorem augQ_proj b : augQ Nsub (proj Nsub b) = aug b := by
  induction b using MonoidAlgebra.induction_linear with
  | single g n => simp

  | _ => simp_all
omit [Fintype α] [DecidableEq α] in
theorem proj_liftQ (z : CoverRing Nsub) : proj Nsub (liftQ Nsub z) = z := by
  have hcomp : (fun q => (QuotientGroup.mk (Quotient.out q) : FreeGroup α ⧸ Nsub))
      = id := funext fun q => QuotientGroup.out_eq' q
  rw [proj_apply, liftQ, ← MonoidAlgebra.mapDomain_comp]
  show MonoidAlgebra.mapDomain (fun q =>
    (QuotientGroup.mk (Quotient.out q) : FreeGroup α ⧸ Nsub)) z = z
  simp_all

/-! ### The Fox vector of a word -/

/-- The Fox vector `(π(∂w/∂x_i))_i ∈ ℤ[Q]^n` of a word. -/
def foxVec (w : FreeGroup α) : α → CoverRing Nsub :=
  fun i => proj Nsub (fox i w)

omit [Fintype α] in
@[simp] theorem foxVec_one : foxVec Nsub 1 = 0 := rfl

variable {Nsub}

omit [Fintype α] in
theorem foxVec_mul {v} (hv : v ∈ Nsub) w :
    foxVec Nsub (v * w) = foxVec Nsub v + foxVec Nsub w := by
  funext i
  simp [foxVec, fox_mul, map_add, map_mul, proj_grp_of_mem Nsub hv, one_mul, Pi.add_apply]

omit [Fintype α] in
theorem foxVec_inv {v} (hv : v ∈ Nsub) :
    foxVec Nsub v⁻¹ = - foxVec Nsub v := by
  have h := foxVec_mul (Subgroup.inv_mem _ hv) v
  rw [inv_mul_cancel, foxVec_one] at h
  grind

omit [Fintype α] in
theorem foxVec_conj {r : FreeGroup α} (hr : r ∈ Nsub) (f : FreeGroup α) :
    foxVec Nsub (f * r * f⁻¹) = proj Nsub (grp f) • foxVec Nsub r := by
  funext i
  have hfox : fox i (f * r * f⁻¹)
      = fox i f + grp f * fox i r + grp (f * r) * fox i f⁻¹ := by
    rw [fox_mul, fox_mul]
  have hff : proj Nsub (grp f) * proj Nsub (grp f⁻¹) = 1 := by
    rw [← map_mul, ← grp_mul, mul_inv_cancel, grp_one, map_one]
  simp only [foxVec, Pi.smul_apply, smul_eq_mul, hfox, fox_inv i f, grp_mul, map_add, map_mul,
    map_neg, proj_grp_of_mem Nsub hr, mul_one]
  rw [mul_neg, ← mul_assoc, hff, one_mul]
  abel

omit [Fintype α] in
theorem foxVec_zpow {r : FreeGroup α} (hr : r ∈ Nsub) (n : ℤ) :
    foxVec Nsub (r ^ n) = n • foxVec Nsub r := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
      have hmem : r ^ (k : ℤ) ∈ Nsub := Subgroup.zpow_mem _ hr _
      rw [zpow_add_one, foxVec_mul hmem, ih, add_smul, one_smul]
  | pred k ih =>
      have hmem : r ^ (-(k : ℤ)) ∈ Nsub := Subgroup.zpow_mem _ hr _
      rw [zpow_sub_one, foxVec_mul hmem, foxVec_inv hr, ih, sub_smul, one_smul, sub_eq_add_neg]

/-! ### The module of Fox vectors -/

/-- The set of Fox vectors of the elements of `Ñ`; by the Crowell exact sequence this is
exactly the module of `1`-cycles of the cover. -/
def foxMod : Submodule (CoverRing Nsub) (α → CoverRing Nsub) where
  carrier := {c | ∃ r ∈ Nsub, c = foxVec Nsub r}
  zero_mem' := ⟨1, Subgroup.one_mem _, by simp⟩
  add_mem' := by
    rintro a b ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩
    exact ⟨r * s, Subgroup.mul_mem _ hr hs, by rw [foxVec_mul hr]⟩
  smul_mem' := by
    rintro u a ⟨r, hr, rfl⟩
    induction u using MonoidAlgebra.induction_linear with
    | zero => exact ⟨1, Subgroup.one_mem _, by simp⟩
    | add u₁ u₂ h₁ h₂ =>
        obtain ⟨r₁, hr₁, e₁⟩ := h₁
        obtain ⟨r₂, hr₂, e₂⟩ := h₂
        refine ⟨r₁ * r₂, Subgroup.mul_mem _ hr₁ hr₂, ?_⟩
        rw [foxVec_mul hr₁, ← e₁, ← e₂, add_smul]
    | single q n =>
        obtain ⟨f, rfl⟩ := Quotient.exists_rep q
        have hconj : f * r * f⁻¹ ∈ Nsub := Subgroup.Normal.conj_mem ‹Nsub.Normal› r hr f
        refine ⟨(f * r * f⁻¹) ^ n, Subgroup.zpow_mem _ hconj n, ?_⟩
        have hsingle : (single (QuotientGroup.mk f : FreeGroup α ⧸ Nsub) n : CoverRing Nsub)
            = n • proj Nsub (grp f) := by
          rw [proj_grp, qgrp, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [foxVec_zpow hconj, foxVec_conj hr, hsingle, smul_assoc]

/-! ### The kernel of the projection `ℤ[F] → ℤ[Q]` -/

/-- Reindexing of a group-ring element along a map of the free group, viewed on `ℤ[F]`. -/
def mapDom (φ : FreeGroup α → FreeGroup α) (c : FreeGroupRing α) :
    FreeGroupRing α := MonoidAlgebra.mapDomain φ c

omit [Fintype α] [DecidableEq α] in
theorem mapDom_add (φ : FreeGroup α → FreeGroup α) c d :
    mapDom φ (c + d) = mapDom φ c + mapDom φ d := MonoidAlgebra.mapDomain_add φ c d

omit [Fintype α] [DecidableEq α] in
theorem mapDom_single (φ : FreeGroup α → FreeGroup α) g n :
    mapDom φ (single g n) = single (φ g) n := MonoidAlgebra.mapDomain_single

variable (Nsub)

/-- The left ideal of `ℤ[F]` generated by the elements `r - 1` with `r ∈ Ñ`. -/
def relIdeal : Submodule (FreeGroupRing α) (FreeGroupRing α) :=
  Submodule.span (FreeGroupRing α) {y | ∃ r ∈ Nsub, y = grp r - 1}

omit [Fintype α] [DecidableEq α] in
theorem mem_relIdeal_of_proj_eq_zero (b : FreeGroupRing α) (hb : proj Nsub b = 0) :
    b ∈ relIdeal Nsub := by
  classical
  set φ : FreeGroup α → FreeGroup α :=
    fun g => Quotient.out (QuotientGroup.mk g : FreeGroup α ⧸ Nsub) with hφ
  have hmap : mapDom φ b = 0 := by
    show MonoidAlgebra.mapDomain φ b = 0
    have hcomp : MonoidAlgebra.mapDomain φ b
        = MonoidAlgebra.mapDomain (fun q => Quotient.out q)
            (MonoidAlgebra.mapDomain (fun g => (QuotientGroup.mk g : FreeGroup α ⧸ Nsub)) b) :=
      MonoidAlgebra.mapDomain_comp _ _ b
    rw [hcomp, ← proj_apply, hb, MonoidAlgebra.mapDomain_zero]
  have key : ∀ c, c - mapDom φ c ∈ relIdeal Nsub := by
    intro c
    induction c using MonoidAlgebra.induction_linear with
    | zero =>
        have hz : (0 : FreeGroupRing α) - mapDom φ 0 = 0 := by aesop
        simp_all
    | add c₁ c₂ h₁ h₂ =>
        have hsplit : (c₁ + c₂) - mapDom φ (c₁ + c₂)
            = (c₁ - mapDom φ c₁) + (c₂ - mapDom φ c₂) := by
          rw [mapDom_add]; abel
        aesop
    | single g n =>
        have hmk : (QuotientGroup.mk (φ g) : FreeGroup α ⧸ Nsub) = QuotientGroup.mk g :=
          QuotientGroup.out_eq' _
        have hmem := QuotientGroup.eq.1 hmk
        have hmapd : mapDom φ (single g n : FreeGroupRing α) = single (φ g) n :=
          mapDom_single φ g n
        have hgrp : grp (φ g) * (grp ((φ g)⁻¹ * g) - 1) = grp g - grp (φ g) := by grind [mul_sub, grp_mul, mul_inv_cancel_left]
        have hrewrite : (single g n : FreeGroupRing α) - mapDom φ (single g n : FreeGroupRing α)
            = ((n : ℤ) : FreeGroupRing α) * (grp (φ g) * (grp ((φ g)⁻¹ * g) - 1)) := by
          rw [hmapd, hgrp, single_eq_smul_grp, single_eq_smul_grp, ← smul_sub, zsmul_eq_mul]
        rw [hrewrite]
        have hgen : grp ((φ g)⁻¹ * g) - 1 ∈ relIdeal Nsub :=
          Submodule.subset_span ⟨_, hmem, rfl⟩
        have h1 : grp (φ g) * (grp ((φ g)⁻¹ * g) - 1) ∈ relIdeal Nsub := by
          simpa [smul_eq_mul] using Submodule.smul_mem (relIdeal Nsub) (grp (φ g)) hgen
        simpa [smul_eq_mul] using
          Submodule.smul_mem (relIdeal Nsub) (((n : ℤ) : FreeGroupRing α)) h1
  have hb' := key b
  simp_all

/-! ### The Fox vector of a ring element -/

/-- The Fox vector of an element of `ℤ[F]`, i.e. the vector of the linearly extended Fox
derivatives, projected to `ℤ[Q]`. -/
def foxProj (b : FreeGroupRing α) : α → CoverRing Nsub :=
  fun i => proj Nsub (foxLin i b)


omit [Fintype α] in
theorem foxProj_add b₁ b₂ :
    foxProj Nsub (b₁ + b₂) = foxProj Nsub b₁ + foxProj Nsub b₂ := by
  funext i; simp [foxProj]

omit [Fintype α] in
theorem foxProj_mul_of_aug_zero u b (hb : aug b = 0) :
    foxProj Nsub (u * b) = proj Nsub u • foxProj Nsub b := by
  funext i
  simp [foxProj, foxLin_mul, hb, zero_smul, zero_add, map_mul, Pi.smul_apply, smul_eq_mul]

omit [Fintype α] in
theorem foxProj_mem_foxMod b (hb : proj Nsub b = 0) :
    foxProj Nsub b ∈ foxMod (Nsub := Nsub) := by
  have hmem := mem_relIdeal_of_proj_eq_zero Nsub b hb
  refine (Submodule.span_induction
    (p := fun y _ => aug y = 0 ∧ foxProj Nsub y ∈ foxMod (Nsub := Nsub)) ?_ ?_ ?_ ?_ hmem).2
  · rintro y ⟨r, hr, rfl⟩
    refine ⟨by simp [map_sub], ?_⟩
    have hval : foxProj Nsub (grp r - 1) = foxVec Nsub r := by
      funext i
      have h1 : foxLin i (1 : FreeGroupRing α) = 0 := by
        rw [← grp_one, foxLin_grp, fox_one]
      simp [foxProj, foxVec, map_sub, foxLin_grp, h1, sub_zero]
    rw [hval]
    exact ⟨r, hr, rfl⟩
  · exact ⟨by simp, Submodule.zero_mem _⟩
  · rintro x y hx hy ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    exact ⟨by rw [map_add, hx1, hy1, add_zero], by
      rw [foxProj_add]; exact Submodule.add_mem _ hx2 hy2⟩
  · rintro a x hx ⟨hx1, hx2⟩
    refine ⟨by rw [smul_eq_mul, map_mul, hx1, mul_zero], ?_⟩
    rw [smul_eq_mul, foxProj_mul_of_aug_zero Nsub a x hx1]
    exact Submodule.smul_mem _ _ hx2

/-! ### The boundary maps of the cover -/

/-! ### The second boundary and the homology of the cover -/

variable {J : Type*} [Fintype J] (ρ : J → FreeGroup α)

/-- The boundary `∂₂ : ℤ[Q]^m → ℤ[Q]^n`, `∂₂(e_j) = (π(∂r_j/∂x_i))_i`. -/
def bdry2 (u : J → CoverRing Nsub) : α → CoverRing Nsub :=
  fun i => ∑ j : J, u j * proj Nsub (fox i (ρ j))

theorem bdry2_add u v :
    bdry2 Nsub ρ (u + v) = bdry2 Nsub ρ u + bdry2 Nsub ρ v := by
  funext i
  simp [bdry2, add_mul, Finset.sum_add_distrib]

theorem bdry2_zero : bdry2 Nsub ρ 0 = 0 := by
  funext i; simp [bdry2]

end FiniteChains
end

namespace FiniteChains
section
variable {α : Type*} [Fintype α] [DecidableEq α] {J : Type*} [Fintype J]
variable (Nsub : Subgroup (FreeGroup α)) [Nsub.Normal] (ρ : J → FreeGroup α)
theorem proj_eq_quotRingHom : proj Nsub = quotRingHom ℤ Nsub := rfl
end

namespace Comb



variable {α J : Type u} [DecidableEq α]

/-! ### Paths in a complex with one vertex -/

theorem isPath_of_subsingleton {V E : Type*} [Subsingleton V] (src tgt : E → V)
    p a b : IsPath src tgt p a b := by
  induction p generalizing a with
  | nil => exact Subsingleton.elim _ _
  | cons e p ih => exact ⟨Subsingleton.elim _ _, ih _⟩

/-! ### The presentation complex -/

/-- The two-complex of the presentation `⟨x_i | r_j⟩`: one vertex, an edge for every
generator and a two-cell for every relator, attached along the relator word. -/
abbrev presComplex (ρ : J → FreeGroup α) : Complex2.{u} where
  V := PUnit.{u + 1}
  E := α
  F := J
  src _ := PUnit.unit
  tgt _ := PUnit.unit
  base _ := PUnit.unit
  att j := FreeGroup.toWord (ρ j)
  att_isLoop _ := isPath_of_subsingleton _ _ _ _ _

/-! ### The cover attached to a normal subgroup of the free group -/

variable (Nsub : Subgroup (FreeGroup α)) [Nsub.Normal]

/-- The image of a generator in the deck group `Q = F/Ñ`. -/
def qof (i : α) : FreeGroup α ⧸ Nsub := QuotientGroup.mk (FreeGroup.of i)

variable {Nsub}

/-- The lift at the vertex `q` of the edge path spelled by a word. -/
def liftPath : List (α × Bool) → (FreeGroup α ⧸ Nsub) →
    List (((FreeGroup α ⧸ Nsub) × α) × Bool)
  | [], _ => []
  | (i, true) :: L, q => ((q, i), true) :: liftPath L (q * qof Nsub i)
  | (i, false) :: L, q => ((q * (qof Nsub i)⁻¹, i), false) :: liftPath L (q * (qof Nsub i)⁻¹)


@[simp] theorem liftPath_cons_true i L q :
    liftPath ((i, true) :: L) q = ((q, i), true) :: liftPath L (q * qof Nsub i) := rfl

@[simp] theorem liftPath_cons_false i L q :
    liftPath ((i, false) :: L) q
      = ((q * (qof Nsub i)⁻¹, i), false) :: liftPath L (q * (qof Nsub i)⁻¹) := rfl

theorem mk_cons_true (i : α) (L : List (α × Bool)) :
    FreeGroup.mk ((i, true) :: L) = FreeGroup.of i * FreeGroup.mk L :=
  FreeGroup.toWord_inj.mp rfl

theorem mk_cons_false (i : α) (L : List (α × Bool)) :
    FreeGroup.mk ((i, false) :: L) = (FreeGroup.of i)⁻¹ * FreeGroup.mk L :=
  FreeGroup.toWord_inj.mp rfl

/-- The projection of the lift of a word is the word itself. -/
theorem map_liftPath (L : List (α × Bool)) (q : FreeGroup α ⧸ Nsub) :
    (liftPath L q).map (fun eb => (eb.1.2, eb.2)) = L := by
  induction L generalizing q with
  | nil => rfl
  | cons a L ih =>
      obtain ⟨i, b⟩ := a
      cases b <;> simp_all

variable (Nsub)

/-- The lift at `q` of the word `w` is an edge path from `q` to `q · w`. -/
theorem liftPath_isPath (L : List (α × Bool)) (q : FreeGroup α ⧸ Nsub) :
    IsPath (fun e => e.1)
      (fun e => e.1 * qof Nsub e.2) (liftPath L q) q
      (q * QuotientGroup.mk (FreeGroup.mk L)) := by
  induction L generalizing q with
  | nil =>
      rw [show FreeGroup.mk ([] : List (α × Bool)) = 1 from rfl]
      simp [liftPath]
  | cons a L ih =>
      obtain ⟨i, b⟩ := a
      cases b
      · have hmk : (QuotientGroup.mk (FreeGroup.mk ((i, false) :: L)) : FreeGroup α ⧸ Nsub)
            = (qof Nsub i)⁻¹ * QuotientGroup.mk (FreeGroup.mk L) := by
          rw [mk_cons_false, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
          rfl
        refine ⟨?_, ?_⟩
        · simp
        · have h := ih (q * (qof Nsub i)⁻¹)
          rw [hmk, ← mul_assoc]
          exact h
      · have hmk : (QuotientGroup.mk (FreeGroup.mk ((i, true) :: L)) : FreeGroup α ⧸ Nsub)
            = qof Nsub i * QuotientGroup.mk (FreeGroup.mk L) := by
          rw [mk_cons_true, QuotientGroup.mk_mul]
          rfl
        refine ⟨rfl, ?_⟩
        have h := ih (q * qof Nsub i)
        rw [hmk, ← mul_assoc]
        exact h

variable (ρ : J → FreeGroup α)

/-- The cover `K_N` of the presentation complex attached to `Ñ ◁ F`: vertices the deck
group `Q = F/Ñ`, one edge `(q, x_i)` from `q` to `q x_i` for every `q` and every generator,
one two-cell `(q, r_j)` attached along the lift at `q` of the relator `r_j`. -/
abbrev coverComplex (hρ : ∀ j, ρ j ∈ Nsub) : Complex2.{u} where
  V := FreeGroup α ⧸ Nsub
  E := (FreeGroup α ⧸ Nsub) × α
  F := (FreeGroup α ⧸ Nsub) × J
  src e := e.1
  tgt e := e.1 * qof Nsub e.2
  base f := f.1
  att f := liftPath (FreeGroup.toWord (ρ f.2)) f.1
  att_isLoop f := by
    have h := liftPath_isPath Nsub (FreeGroup.toWord (ρ f.2)) f.1
    rw [FreeGroup.mk_toWord] at h
    rwa [(QuotientGroup.eq_one_iff (ρ f.2)).2 (hρ f.2), mul_one] at h

variable {Nsub ρ}

/-! ### Coordinates: the cellular chains of the cover as free `ℤ[Q]`-modules -/

variable (Nsub)

/-- The cellular chains on the cells `Q × β` of the cover, read as the free `ℤ[Q]`-module
on `β`. -/
def coords (β : Type u) [Fintype β] [DecidableEq β] :
    (((FreeGroup α ⧸ Nsub) × β) →₀ ℤ) ≃ₗ[ℤ] (β → CoverRing Nsub) :=
  (Finsupp.domLCongr (Equiv.prodComm (FreeGroup α ⧸ Nsub) β)).trans
    ((Finsupp.curryLinearEquiv (R := ℤ)).trans
      ((Finsupp.linearEquivFunOnFinite ℤ ((FreeGroup α ⧸ Nsub) →₀ ℤ) β).trans
        (LinearEquiv.piCongrRight (fun _ => (MonoidAlgebra.coeffLinearEquiv ℤ).symm))))

variable {Nsub}

/-- The coordinates of a cellular chain: the coefficient of the cell `(q, i)`. -/
theorem coords_apply (β : Type u) [Fintype β] [DecidableEq β]
    c i q :
    ((coords Nsub β c) i).coeff q = c (q, i) := rfl

theorem coords_single (β : Type u) [Fintype β] [DecidableEq β] q
    i n :
    coords Nsub β (Finsupp.single (q, i) n) = Pi.single i (MonoidAlgebra.single q n) := by
  funext k
  apply MonoidAlgebra.coeff_injective
  refine Finsupp.ext fun q' => ?_
  rw [coords_apply, Finsupp.single_apply]
  by_cases h : k = i
  · aesop
  · aesop

section
variable [Fintype α]

/-- **The dictionary between the cellular boundary and the Fox derivative.**  In the
coordinates above, the cellular chain carried by the lift at `q` of the word `w` is the
Fox vector `q · (∂w/∂x_i)_i`. -/
theorem coords_pathChain_liftPath (L : List (α × Bool)) (q : FreeGroup α ⧸ Nsub) :
    coords Nsub α (pathChain (liftPath L q))
      = fun i => (MonoidAlgebra.single q (1 : ℤ) : CoverRing Nsub) *
          proj Nsub (fox i (FreeGroup.mk L)) := by
  induction L generalizing q with
  | nil => aesop
  | cons a L ih =>
      obtain ⟨i₀, b⟩ := a
      cases b
      · -- the letter `x_{i₀}⁻¹`
        have hq : (MonoidAlgebra.single (q * (qof Nsub i₀)⁻¹) (1 : ℤ) : CoverRing Nsub)
            = (MonoidAlgebra.single q (1 : ℤ) : CoverRing Nsub) *
              proj Nsub (grp (FreeGroup.of i₀)⁻¹) := by
          rw [proj_grp, qgrp, QuotientGroup.mk_inv, MonoidAlgebra.single_mul_single, mul_one]
          rfl
        rw [liftPath_cons_false, pathChain_cons]
        simp
        rw [ih (q * (qof Nsub i₀)⁻¹)]
        funext i
        rw [Pi.add_apply, Pi.neg_apply, coords_single, mk_cons_false, fox_mul, fox_inv,
          map_add, map_neg, map_mul, map_mul, mul_add, mul_neg, ← mul_assoc, ← mul_assoc, ← hq]
        congr 1
        by_cases h : i = i₀ <;> simp_all
      · -- the letter `x_{i₀}`
        have hq : (MonoidAlgebra.single (q * qof Nsub i₀) (1 : ℤ) : CoverRing Nsub)
            = (MonoidAlgebra.single q (1 : ℤ) : CoverRing Nsub) *
              proj Nsub (grp (FreeGroup.of i₀)) := by
          rw [proj_grp, qgrp, MonoidAlgebra.single_mul_single, mul_one]
          rfl
        rw [liftPath_cons_true, pathChain_cons]
        simp
        rw [ih (q * qof Nsub i₀)]
        funext i
        rw [Pi.add_apply, coords_single, mk_cons_true, fox_mul, map_add, map_mul, mul_add,
          ← mul_assoc, ← hq]
        congr 1
        by_cases h : i = i₀ <;> simp_all

/-! ### The cellular chain complex of the cover is the Fox complex -/

variable [Fintype J] [DecidableEq J] (hρ : ∀ j, ρ j ∈ Nsub)

include hρ in
/-- `∂₂` of the cover complex is the Fox boundary `∂₂(e_j) = (∂r_j/∂x_i)_i`. -/
theorem coverComplex_bdry2 u :
    _root_.FiniteChains.bdry2 Nsub ρ (coords Nsub J u)
      = coords Nsub α (Comb.bdry2 (coverComplex Nsub ρ hρ) u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp [map_zero, _root_.FiniteChains.bdry2_zero]
  | add u₁ u₂ h₁ h₂ =>
      rw [map_add, _root_.FiniteChains.bdry2_add, h₁, h₂, map_add, ← map_add]
  | single f n =>
      obtain ⟨q, j⟩ := f
      rw [coords_single, bdry2_single, map_smul, coords_pathChain_liftPath, FreeGroup.mk_toWord]
      funext i
      show ∑ j' : J, (Pi.single j (MonoidAlgebra.single q n) : J → CoverRing Nsub) j' *
          proj Nsub (fox i (ρ j')) = _
      rw [Finset.sum_eq_single j (fun j' _ h => by simp [Pi.single_eq_of_ne h])
        (fun h => absurd (Finset.mem_univ j) h)]
      simp only [Pi.single_eq_same, Pi.smul_apply]
      rw [show (MonoidAlgebra.single q n : CoverRing Nsub)
          = n • (MonoidAlgebra.single q (1 : ℤ) : CoverRing Nsub) by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], smul_mul_assoc]
end

variable (hρ : ∀ j, ρ j ∈ Nsub)

/-- The projection of the cover onto the presentation complex. -/
def coverProj : Hom (coverComplex Nsub ρ hρ) (presComplex ρ) where
  onV _ := PUnit.unit
  onE e := e.2
  onF f := f.2
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF _ := rfl
  att_onF f := (map_liftPath (FreeGroup.toWord (ρ f.2)) f.1).symm

/-! ### The topological input of Section 2, as a theorem -/

end Comb

section
variable {α : Type*} [DecidableEq α]
  (N : Subgroup (FreeGroup α)) [N.Normal]
theorem coverFox_mk_prefix_sum i l :
    proj N (fox i (FreeGroup.mk l)) =
      ∑ k : Fin l.length,
        if i = l[k.val].1 then
          MonoidAlgebra.single
            ((QuotientGroup.mk (FreeGroup.mk (l.take k.val)) : FreeGroup α ⧸ N) *
              (if l[k.val].2 then 1 else
                (QuotientGroup.mk (FreeGroup.of l[k.val].1) : FreeGroup α ⧸ N)⁻¹))
            (if l[k.val].2 then (1 : ℤ) else -1)
        else 0 := by
  rw [fox_mk_prefix_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hi : i = l[k.val].1
  · cases hb : l[k.val].2 <;>
      simp [foxWordIncidence, hi, hb, map_neg,
        MonoidAlgebra.single_mul_single, grp_eq_single, proj_single,
        QuotientGroup.mk_inv]
  · simp [foxWordIncidence, hi]
theorem coverFox_translated_prefix_sum g
    i l :
    MonoidAlgebra.single g (1 : ℤ) * proj N (fox i (FreeGroup.mk l)) =
      ∑ k : Fin l.length,
        if i = l[k.val].1 then
          MonoidAlgebra.single
            (g * ((QuotientGroup.mk (FreeGroup.mk (l.take k.val)) : FreeGroup α ⧸ N) *
              (if l[k.val].2 then 1 else
                (QuotientGroup.mk (FreeGroup.of l[k.val].1) : FreeGroup α ⧸ N)⁻¹)))
            (if l[k.val].2 then (1 : ℤ) else -1)
        else 0 := by simp [coverFox_mk_prefix_sum, Finset.mul_sum, MonoidAlgebra.single_mul_single]

end

section
open MonoidAlgebra
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (Nsub : Subgroup (FreeGroup α)) [Nsub.Normal]
variable {J : Type*} [Fintype J] (ρ : J → FreeGroup α)
variable {Nsub ρ}
omit [Fintype α] in
/-- A `ℤ[Q]`-multiple of the Fox vector of an element of a normal subgroup `P ≤ Ñ` is again
the Fox vector of an element of `P`. -/
theorem exists_mem_smul_foxVec {P : Subgroup (FreeGroup α)} [P.Normal] (hP : P ≤ Nsub)
    {r : FreeGroup α} (hr : r ∈ P) (x : CoverRing Nsub) :
    ∃ w ∈ P, x • foxVec Nsub r = foxVec Nsub w := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => aesop
  | add x₁ x₂ h₁ h₂ =>
      obtain ⟨w₁, hw₁, e₁⟩ := h₁
      obtain ⟨w₂, hw₂, e₂⟩ := h₂
      exact ⟨w₁ * w₂, Subgroup.mul_mem _ hw₁ hw₂, by
        rw [foxVec_mul (hP hw₁), ← e₁, ← e₂, add_smul]⟩
  | single q n =>
      obtain ⟨f, rfl⟩ := Quotient.exists_rep q
      have hconj := Subgroup.Normal.conj_mem ‹P.Normal› r hr f
      refine ⟨(f * r * f⁻¹) ^ n, Subgroup.zpow_mem _ hconj n, ?_⟩
      have hsingle : (single (QuotientGroup.mk f : FreeGroup α ⧸ Nsub) n : CoverRing Nsub)
          = n • proj Nsub (grp f) := by
        rw [proj_grp, qgrp, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [foxVec_zpow (Nsub := Nsub) (hP hconj) n, foxVec_conj (Nsub := Nsub) (hP hr),
        hsingle, smul_assoc]

variable (Nsub ρ)
end

section
variable {α : Type*} [DecidableEq α] (Nsub : Subgroup (FreeGroup α)) [Nsub.Normal]
theorem qgrp_mul u v :
    qgrp Nsub (u * v) = qgrp Nsub u * qgrp Nsub v := by simp [qgrp, MonoidAlgebra.single_mul_single, QuotientGroup.mk_mul]

/-- The coefficient of the coset of `s` in an element of `ℤ[Q]`. -/
def coefAt (s : FreeGroup α) (z : CoverRing Nsub) : ℤ :=
  z.coeff (QuotientGroup.mk s : FreeGroup α ⧸ Nsub)

@[simp] theorem coefAt_zero s : coefAt Nsub s 0 = 0 := rfl

theorem coefAt_add s z w :
    coefAt Nsub s (z + w) = coefAt Nsub s z + coefAt Nsub s w := rfl

theorem coefAt_neg s z :
    coefAt Nsub s (-z) = -coefAt Nsub s z := rfl

theorem coefAt_sub s z w :
    coefAt Nsub s (z - w) = coefAt Nsub s z - coefAt Nsub s w := rfl

theorem coefAt_qgrp_self u : coefAt Nsub u (qgrp Nsub u) = 1 :=
  Finsupp.single_eq_same

theorem coefAt_qgrp_of_ne {s u}
    (h : (QuotientGroup.mk u : FreeGroup α ⧸ Nsub) ≠ QuotientGroup.mk s) :
    coefAt Nsub s (qgrp Nsub u) = 0 :=
  Finsupp.single_eq_of_ne (Ne.symm h)

/-- The product rule for Fox vectors, valid for arbitrary words. -/
theorem foxVec_mul' u v x :
    foxVec Nsub (u * v) x = foxVec Nsub u x + qgrp Nsub u * foxVec Nsub v x := by
  show proj Nsub (fox x (u * v)) = proj Nsub (fox x u) + qgrp Nsub u * proj Nsub (fox x v)
  rw [fox_mul, map_add, _root_.map_mul (proj Nsub), proj_grp]

/-- The rule for inverses, valid for arbitrary words. -/
theorem foxVec_inv' u x :
    foxVec Nsub u⁻¹ x = -(qgrp Nsub u⁻¹ * foxVec Nsub u x) := by
  show proj Nsub (fox x u⁻¹) = -(qgrp Nsub u⁻¹ * proj Nsub (fox x u))
  rw [fox_inv, map_neg, _root_.map_mul (proj Nsub), proj_grp]

@[simp] theorem foxVec_of x y :
    foxVec Nsub (FreeGroup.of y) x = if x = y then 1 else 0 := by
  show proj Nsub (fox x (FreeGroup.of y)) = _
  rw [fox_of]
  split <;> simp

/-! ### Triangularity of the Fox vectors of the Schreier generators -/

/-- **Claim A.**  The Fox derivative of a transversal element only involves basis elements
`π(s)·e_x` coming from pairs with `s ∈ T` *and* `s·x ∈ T`. -/
theorem coefAt_foxVec_rep q {s} (hs : s ∈ repSet Nsub)
    x (hsx : s * FreeGroup.of x ∉ repSet Nsub) :
    coefAt Nsub s (foxVec Nsub (rep Nsub q) x) = 0 := by
  have key : ∀ n, ∀ q, clen Nsub q ≤ n →
      coefAt Nsub s (foxVec Nsub (rep Nsub q) x) = 0 := by
    intro n
    induction n with
    | zero => simp_all [rep_of_clen_eq_zero, foxVec_one]
    | succ n ih =>
        intro q hq
        by_cases h : clen Nsub q = 0
        · simp_all
        · have hlt := parentData_clen Nsub h
          have hIH : coefAt Nsub s (foxVec Nsub (rep Nsub (parentData Nsub h).1) x) = 0 :=
            ih _ (by omega)
          set t' := rep Nsub (parentData Nsub h).1 with ht'
          have ht'mem : t' ∈ repSet Nsub := rep_mem_repSet Nsub _
          have hstep := rep_mul_letter Nsub h
          rw [← ht'] at hstep
          rcases hy : (parentData Nsub h).2 with ⟨y, b⟩
          rw [hy] at hstep
          cases b with
          | true =>
              have hqrep : rep Nsub q = t' * FreeGroup.of y := hstep
              rw [hqrep, foxVec_mul' Nsub, coefAt_add, hIH, zero_add]
              by_cases hxy : x = y
              · subst hxy
                rw [foxVec_of, if_pos rfl, mul_one]
                by_cases hst : (QuotientGroup.mk t' : FreeGroup α ⧸ Nsub) = QuotientGroup.mk s
                · exfalso
                  have hts : s = t' := eq_of_mk_eq Nsub hs ht'mem hst.symm
                  rw [hts] at hsx
                  exact hsx (by rw [← hqrep]; exact rep_mem_repSet Nsub q)
                · exact coefAt_qgrp_of_ne Nsub hst
              · rw [foxVec_of, if_neg hxy, mul_zero]
                exact coefAt_zero Nsub s
          | false =>
              have hqrep : rep Nsub q = t' * (FreeGroup.of y)⁻¹ := hstep
              rw [hqrep, foxVec_mul' Nsub, coefAt_add, hIH, zero_add]
              by_cases hxy : x = y
              · subst hxy
                rw [foxVec_inv' Nsub, foxVec_of, if_pos rfl, mul_one, mul_neg, ← qgrp_mul,
                  coefAt_neg]
                by_cases hst : (QuotientGroup.mk (t' * (FreeGroup.of x)⁻¹) :
                    FreeGroup α ⧸ Nsub) = QuotientGroup.mk s
                · exfalso
                  have hmem : t' * (FreeGroup.of x)⁻¹ ∈ repSet Nsub := by tauto
                  have hts : s = t' * (FreeGroup.of x)⁻¹ := eq_of_mk_eq Nsub hs hmem hst.symm
                  rw [hts] at hsx
                  refine hsx ?_
                  rw [inv_mul_cancel_right]
                  exact ht'mem
                · rw [coefAt_qgrp_of_ne Nsub hst, neg_zero]
              · rw [foxVec_inv' Nsub, foxVec_of, if_neg hxy, mul_zero, neg_zero, mul_zero]
                exact coefAt_zero Nsub s
  exact key (clen Nsub q) q le_rfl

/-- **Claim B.**  Triangularity of the Fox vectors of the Schreier generators: at the
"leading" coefficient of its own Schreier pair a generator has coefficient `1`, and at the
leading coefficient of any other Schreier pair it has coefficient `0`. -/
theorem coefAt_foxVec_schreierGen {t} (ht : t ∈ repSet Nsub) y
    {s} (hs : s ∈ repSet Nsub) x (hsx : s * FreeGroup.of x ∉ repSet Nsub) :
    coefAt Nsub s (foxVec Nsub (schreierGen Nsub t y) x)
      = if s = t ∧ x = y then 1 else 0 := by
  obtain ⟨qt, rfl⟩ := ht
  set t := rep Nsub qt with ht
  set u := rep Nsub (QuotientGroup.mk (t * FreeGroup.of y)) with hu
  have hprod : schreierGen Nsub t y = t * FreeGroup.of y * u⁻¹ := rfl
  have hone : qgrp Nsub (t * FreeGroup.of y * u⁻¹) = 1 :=
    qgrp_eq_one_of_mem Nsub (schreierGen_mem Nsub t y)
  have hexp : foxVec Nsub (schreierGen Nsub t y) x
      = foxVec Nsub t x + qgrp Nsub t * foxVec Nsub (FreeGroup.of y) x
        - foxVec Nsub u x := by
    rw [hprod, foxVec_mul' Nsub, foxVec_mul' Nsub, foxVec_inv' Nsub, mul_neg, ← mul_assoc, ← qgrp_mul, hone, one_mul, ← sub_eq_add_neg]
  rw [hexp, coefAt_sub, coefAt_add, coefAt_foxVec_rep Nsub qt hs x hsx, coefAt_foxVec_rep Nsub _ hs x hsx, zero_add, sub_zero]
  by_cases hxy : x = y
  · subst hxy
    rw [foxVec_of, if_pos rfl, mul_one]
    by_cases hst : s = t
    · simp_all [coefAt_qgrp_self]
    · have hne : (QuotientGroup.mk t : FreeGroup α ⧸ Nsub) ≠ QuotientGroup.mk s := fun hq =>
        hst (eq_of_mk_eq Nsub hs ⟨qt, rfl⟩ hq.symm)
      rw [coefAt_qgrp_of_ne Nsub hne, if_neg (by tauto)]
  · simp_all

/-! ### The Schreier generators of the proper pairs -/

/-- A Schreier generator attached to a pair with `t·x ∈ T` is trivial. -/
theorem schreierGen_eq_one {t} x
    (h : t * FreeGroup.of x ∈ repSet Nsub) : schreierGen Nsub t x = 1 := by
  rw [schreierGen, rep_mk_of_mem Nsub h, mul_inv_cancel]

/-- The Schreier generators attached to the pairs `(t, x)` with `t ∈ T` and `t·x ∉ T`; the
remaining Schreier generators are trivial. -/
def properSchreierSet : Set (FreeGroup α) :=
  {g | ∃ (q : FreeGroup α ⧸ Nsub) (x : α),
    rep Nsub q * FreeGroup.of x ∉ repSet Nsub ∧ g = schreierGen Nsub (rep Nsub q) x}

theorem properSchreierSet_subset : properSchreierSet Nsub ⊆ (Nsub : Set (FreeGroup α)) := by
  rintro g ⟨q, x, -, rfl⟩
  exact schreierGen_mem Nsub _ _


/-! ### A triangularity criterion in an abelian group -/

/-- If an abelian group is generated by a family `g` and carries functionals `c` with
`c i (g j) = δ_{ij}`, then an element killed by all the functionals is zero. -/
theorem eq_zero_of_forall_coefHom {M : Type*} [AddCommGroup M] {Idx : Type*} (g : Idx → M)
    (hgen : ∀ a : M, a ∈ AddSubgroup.closure (Set.range g))
    (c : Idx → (M →+ ℤ)) (hdiag : ∀ i, c i (g i) = 1)
    (hoff : ∀ i j, j ≠ i → c i (g j) = 0)
    {a} (ha : ∀ i, c i a = 0) : a = 0 := by
  have key : ∀ b ∈ AddSubgroup.closure (Set.range g),
      ∃ d : Idx →₀ ℤ, b = d.sum fun i n => n • g i := by
    intro b hb
    induction hb using AddSubgroup.closure_induction with
    | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact ⟨Finsupp.single i 1, by simp⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ ihx ihy =>
        obtain ⟨d₁, h₁⟩ := ihx
        obtain ⟨d₂, h₂⟩ := ihy
        refine ⟨d₁ + d₂, ?_⟩
        rw [h₁, h₂, Finsupp.sum_add_index' (by simp) (fun i n m => by rw [add_smul])]
    | neg x _ ih =>
        obtain ⟨d, hd⟩ := ih
        refine ⟨-d, ?_⟩
        rw [hd, Finsupp.sum_neg_index (by simp)]
        simp [neg_smul, Finsupp.sum_neg]
  obtain ⟨d, rfl⟩ := key a (hgen a)
  have hd : ∀ i, d i = 0 := by
    intro i
    have h0 := ha i
    rw [map_finsuppSum] at h0
    have hterm : ∀ j : Idx, ∀ n : ℤ, c i (n • g j) = if j = i then n else 0 := by
      intro j n
      rw [map_zsmul]
      by_cases hji : j = i
      · simp_all
      · rw [hoff i j hji, if_neg hji, smul_zero]
    rw [Finsupp.sum_congr (g2 := fun j n => if j = i then n else 0)
      (fun j _ => hterm j (d j))] at h0
    rw [Finsupp.sum_ite_eq' d i (fun _ n => n)] at h0
    by_cases hi : i ∈ d.support
    · rwa [if_pos hi] at h0
    · exact Finsupp.notMem_support_iff.1 hi
  have hzero : d = 0 := Finsupp.ext hd
  rw [hzero]
  simp

/-! ### The Fox vector map on `Ñ` and its kernel -/

/-- The Fox vector map, as a homomorphism on `Ñ`. -/
def foxHomNsub : Nsub →* Multiplicative (α → CoverRing Nsub) where
  toFun w := Multiplicative.ofAdd (foxVec Nsub (w : FreeGroup α))
  map_one' := by
    show Multiplicative.ofAdd (foxVec Nsub (1 : FreeGroup α)) = 1
    rw [foxVec_one]
    rfl

  map_mul' := fun a b => by
    show Multiplicative.ofAdd (foxVec Nsub ((a : FreeGroup α) * (b : FreeGroup α))) = _
    rw [foxVec_mul a.2]
    rfl

/-- The Fox vector map on the abelianization of `Ñ`. -/
def foxAb : Abelianization Nsub →* Multiplicative (α → CoverRing Nsub) :=
  Abelianization.lift (foxHomNsub Nsub)

/-- The Fox vector map on the abelianization of `Ñ`, written additively. -/
def foxAbAdd : Additive (Abelianization Nsub) →+ (α → CoverRing Nsub) where
  toFun a := Multiplicative.toAdd (foxAb Nsub (Additive.toMul a))
  map_zero' := by
    show Multiplicative.toAdd (foxAb Nsub 1) = 0
    rw [_root_.map_one]
    rfl
  map_add' := fun a b => by
    show Multiplicative.toAdd (foxAb Nsub (Additive.toMul a * Additive.toMul b)) = _
    rw [_root_.map_mul]
    rfl

theorem foxAbAdd_of w :
    foxAbAdd Nsub (Additive.ofMul (Abelianization.of w)) = foxVec Nsub (w : FreeGroup α) := rfl

/-- The index set of the Schreier generators: pairs `(q, x)` with `rep q · x ∉ T`. -/
def SchreierIdx : Type _ :=
  {p : (FreeGroup α ⧸ Nsub) × α // rep Nsub p.1 * FreeGroup.of p.2 ∉ repSet Nsub}

/-- The image in the abelianization of `Ñ` of the Schreier generator of a proper pair. -/
def schreierClass (i : SchreierIdx Nsub) : Additive (Abelianization Nsub) :=
  Additive.ofMul (Abelianization.of
    ⟨schreierGen Nsub (rep Nsub i.1.1) i.1.2, schreierGen_mem Nsub _ _⟩)

/-- The functional reading off the leading coefficient of a Schreier pair. -/
def schreierCoef (i : SchreierIdx Nsub) :
    Additive (Abelianization Nsub) →+ ℤ :=
  (Finsupp.applyAddHom (QuotientGroup.mk (rep Nsub i.1.1) : FreeGroup α ⧸ Nsub)).comp
    ((MonoidAlgebra.coeffAddEquiv).toAddMonoidHom.comp
      ((Pi.evalAddMonoidHom (fun _ => CoverRing Nsub) i.1.2).comp (foxAbAdd Nsub)))

theorem schreierCoef_apply i a :
    schreierCoef Nsub i a = coefAt Nsub (rep Nsub i.1.1) (foxAbAdd Nsub a i.1.2) := rfl

/-- **The triangularity relation** between the Schreier generators and the leading
coefficients. -/
theorem schreierCoef_schreierClass_self i :
    schreierCoef Nsub i (schreierClass Nsub i) = 1 := by
  rw [schreierCoef_apply, schreierClass, foxAbAdd_of]
  rw [coefAt_foxVec_schreierGen Nsub (rep_mem_repSet Nsub i.1.1) i.1.2
    (rep_mem_repSet Nsub i.1.1) i.1.2 i.2, if_pos ⟨rfl, rfl⟩]

theorem schreierCoef_schreierClass_of_ne i j (hij : j ≠ i) :
    schreierCoef Nsub i (schreierClass Nsub j) = 0 := by
  rw [schreierCoef_apply, schreierClass, foxAbAdd_of]
  rw [coefAt_foxVec_schreierGen Nsub (rep_mem_repSet Nsub j.1.1) j.1.2
    (rep_mem_repSet Nsub i.1.1) i.1.2 i.2]
  rw [if_neg ?_]
  rintro ⟨h1, h2⟩
  refine hij ?_
  have hq : i.1.1 = j.1.1 := by
    have := congrArg (fun t => (QuotientGroup.mk t : FreeGroup α ⧸ Nsub)) h1
    simpa [mk_rep] using this
  grind [Subtype.ext, Prod.ext]

/-- The Schreier classes generate the abelianization of `Ñ`. -/
theorem closure_schreierClass a :
    a ∈ AddSubgroup.closure (Set.range (schreierClass Nsub)) := by
  obtain ⟨u, hu⟩ := Quotient.exists_rep (Additive.toMul a)
  have ha : a = Additive.ofMul (Abelianization.of u) := by tauto
  subst ha
  have hmem : u ∈ Subgroup.closure ((Nsub.subtype) ⁻¹' properSchreierSet Nsub) := by
    have hmap : Subgroup.map Nsub.subtype
        (Subgroup.closure ((Nsub.subtype) ⁻¹' properSchreierSet Nsub)) = Nsub := by
      have hsub : properSchreierSet Nsub ⊆ Set.range ⇑Nsub.subtype := fun g hg =>
        ⟨⟨g, properSchreierSet_subset Nsub hg⟩, rfl⟩
      rw [MonoidHom.map_closure, Set.image_preimage_eq_inter_range,
        Set.inter_eq_self_of_subset_left hsub]
      refine le_antisymm ?_ ?_
      · simp_all
      · have hle : Subgroup.closure (schreierSet Nsub) ≤ Subgroup.closure (properSchreierSet Nsub) := by
          rw [Subgroup.closure_le]
          rintro _ ⟨⟨q, x⟩, rfl⟩
          by_cases h : rep Nsub q * FreeGroup.of x ∈ repSet Nsub
          · simp_all [schreierGen_eq_one]
          · exact Subgroup.subset_closure ⟨q, x, h, rfl⟩
        intro w hw
        refine hle ?_
        rw [closure_schreierGen Nsub]
        exact hw
    have htop : Subgroup.map Nsub.subtype (⊤ : Subgroup Nsub) = Nsub := by aesop
    have := Subgroup.map_injective (f := Nsub.subtype) Subtype.val_injective (hmap.trans htop.symm)
    rw [this]
    trivial
  clear hu
  induction hmem using Subgroup.closure_induction with
  | mem v hv =>
      obtain ⟨q, x, hnot, hval⟩ := hv
      refine AddSubgroup.subset_closure (Set.mem_range.2 ⟨⟨(q, x), hnot⟩, ?_⟩)
      unfold schreierClass
      congr 2
      exact Subtype.ext hval.symm
  | one => simp_all
  | mul v w _ _ ihv ihw =>
      have : Additive.ofMul (Abelianization.of (v * w))
          = Additive.ofMul (Abelianization.of v) + Additive.ofMul (Abelianization.of w) := by
        show Additive.ofMul (Abelianization.of (v * w))
          = Additive.ofMul (Abelianization.of v * Abelianization.of w)
        rw [_root_.map_mul]
      aesop
  | inv v _ ihv => simp_all

/-- **The Magnus/Blanchfield theorem.**  For `w ∈ Ñ`, the Fox vector of `w` vanishes exactly
when `w` lies in the commutator subgroup `[Ñ, Ñ]`. -/
theorem foxVec_eq_zero_iff {w} (hw : w ∈ Nsub) :
    foxVec Nsub w = 0 ↔ w ∈ ⁅Nsub, Nsub⁆ := by
  constructor
  · intro h0
    have hzero : Additive.ofMul (Abelianization.of (⟨w, hw⟩ : Nsub)) = 0 := by
      refine eq_zero_of_forall_coefHom (schreierClass Nsub) (closure_schreierClass Nsub)
        (schreierCoef Nsub) (schreierCoef_schreierClass_self Nsub)
        (schreierCoef_schreierClass_of_ne Nsub) ?_
      intro i
      rw [schreierCoef_apply, foxAbAdd_of, h0]
      rfl
    have hcomm : (⟨w, hw⟩ : Nsub) ∈ commutator Nsub := by
      have h1 : Abelianization.of (⟨w, hw⟩ : Nsub) = 1 := by simp_all
      rw [Abelianization.of] at h1
      exact (QuotientGroup.eq_one_iff _).1 h1
    rw [← Subgroup.map_subtype_commutator Nsub]
    exact ⟨⟨w, hw⟩, hcomm, rfl⟩
  · intro hcomm
    have hker : ⁅Nsub, Nsub⁆ ≤ (foxHomNsub Nsub).ker.map Nsub.subtype := by
      rw [← Subgroup.map_subtype_commutator Nsub]
      exact Subgroup.map_mono (Abelianization.commutator_subset_ker (foxHomNsub Nsub))
    obtain ⟨u, hu, huw⟩ := hker hcomm
    have hu' := hu
    have hzero := hu'
    rw [← huw]
    exact hzero
end

section
variable {G : Type u} [Group G] {I J : Type u}
def HasCellChainsLift (b : I → J → MonoidAlgebra ℤ G) : Prop :=
  ∀ n, ∃ (Fund : ℕ → Type u) (_ : ∀ r, Group (Fund r)) (Gen Cell : ℕ → Type u)
    (h : ChainInput b n Fund Gen Cell), ∀ m, CycleLiftsMod h m

variable {b : I → J → MonoidAlgebra ℤ G}

/-- The index set of the requirements (2.2): a coefficient vector together with either `0`
(the integral requirement) or a prime `p` (the requirement modulo `p`). -/
abbrev ReqIndex (G : Type u) [Group G] (J : Type u) : Type u :=
  (J →₀ MonoidAlgebra ℤ G) × {m : ℕ // m = 0 ∨ m.Prime}

/-- The requirement attached to an index. -/
def SatIndex (b : I → J → MonoidAlgebra ℤ G) (N : Subgroup G) (vm : ReqIndex G J) : Prop :=
  FoxSatMod vm.2.1 b vm.1 N

/-- **Steps 1–2 of Section 2, with the full family of requirements.**  Any finite family of
requirements is satisfied by a single normal subgroup of `G`. -/
theorem exists_normal_forall_finset_mod (hchains : HasCellChainsLift b)
    (S : Finset (ReqIndex G J)) :
    ∃ N, N.Normal ∧ ∀ vm ∈ S, SatIndex b N vm := by
  obtain ⟨Fund, inst, Gen, Cell, h, hlift⟩ := hchains S.card
  letI := inst
  obtain ⟨r, -, hr⟩ :=
    exists_stage_satisfying_all S le_rfl (fun r vm => SatIndex b (h.phi r).ker vm)
      (fun r vm hv s hrs hsn =>
        h.foxSatMod_of_not_foxSatMod vm.2.1 (hlift vm.2.1) vm.1 r hv s hrs hsn)
  exact ⟨(h.phi r).ker, inferInstance, hr⟩

end

section
theorem fox_generator_support_finite {α : Type*} [DecidableEq α] w :
    {i : α | fox i w ≠ 0}.Finite := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of k => simp
  | inv_of k hk =>
      apply hk.subset
      intro i hi
      simp_all [fox_inv]
  | mul a b ha hb =>
      apply (ha.union hb).subset
      intro i hi
      grind [fox_mul]

variable {G I J : Type*} [Group G] (b : I → J → MonoidAlgebra ℤ G)

/-- A finite chain has finite boundary whenever each individual cell has finite boundary. -/
theorem foxBoundary_support_finite
    (hcol : ∀ j, {i : I | b i j ≠ 0}.Finite) v :
    {i : I | foxBoundary b v i ≠ 0}.Finite := by
  apply (v.support.finite_toSet.biUnion (fun j _ => hcol j)).subset
  intro i hi
  simp at hi
  simp [Set.mem_iUnion]
  by_contra h
  apply hi
  apply Finset.sum_eq_zero
  simp_all

theorem exists_perfect_normal_foxSatMod_of_finite_columns
    {G I J : Type u} [Group G] (b : I → J → MonoidAlgebra ℤ G)
    (hchains : HasCellChainsLift b)
    (hcol : ∀ j, {i : I | b i j ≠ 0}.Finite)
    (htf : ∀ (N : Subgroup G) [N.Normal],
      (∀ p, p.Prime → ∀ v, FoxSatMod p b v N) →
        IsMulTorsionFree (N.map (QuotientGroup.mk' ⁅N, N⁆))) :
    ∃ N, N.Normal ∧
      (∀ p, p.Prime → ∀ v, FoxSatMod p b v N) ∧
      (∀ v, FoxSat b v N) ∧ ⁅N, N⁆ = N := by
  have hdet : FinitelyDetermined (SatIndex b) := fun vm =>
    foxSatMod_finitelyDetermined vm.2.1 b vm.1 (foxBoundary_support_finite b hcol vm.1)
  obtain ⟨M, hMnormal, hM⟩ :=
    exists_normal_subgroup_forall (SatIndex b) hdet (exists_normal_forall_finset_mod hchains)
  obtain ⟨N, -, hNnormal, hN, hNmin⟩ :=
    exists_minimal_normal_sat (fun N => ∀ vm, SatIndex b N vm)
      (fun C hchain hne hC =>
        sat_sInf_of_finitelyDetermined (SatIndex b) hdet hchain hne
          (fun N hNmem => (hC N hNmem).2))
      M hMnormal hM
  haveI := hNnormal
  have hmod := fun p hp v => hN (v, ⟨p, Or.inr hp⟩)
  have hint := fun v => (foxSatMod_zero_iff b v N).1 (hN (v, ⟨0, Or.inl rfl⟩))
  haveI := htf N hmod
  have hsatcomm : ∀ vm, SatIndex b ⁅N, N⁆ vm := by
    rintro ⟨v, m, hm⟩
    rcases hm with rfl | hp
    · exact (foxSatMod_zero_iff b v ⁅N, N⁆).2 (foxSat_commutator b hcol N hint v)
    · haveI := Fact.mk hp
      exact foxSatMod_commutator m b hcol N (fun w => hmod m hp w) v
  exact ⟨N, hNnormal, hmod, hint,
    hNmin ⁅N, N⁆ (Subgroup.commutator_le_left N N) inferInstance hsatcomm⟩
end

section
variable {α : Type*} [DecidableEq α]
def foxGradient (w : FreeGroup α) : α →₀ FreeGroupRing α :=
  Finsupp.ofSupportFinite (fun i => fox i w) (fox_generator_support_finite w)

@[simp] theorem foxGradient_apply (w : FreeGroup α) (i : α) :
    foxGradient w i = fox i w := rfl

@[simp] theorem foxGradient_one : foxGradient (1 : FreeGroup α) = 0 := by
  ext i
  simp

@[simp] theorem foxGradient_of (i : α) :
    foxGradient (FreeGroup.of i) = Finsupp.single i 1 := by aesop

theorem foxGradient_mul (a b : FreeGroup α) :
    foxGradient (a * b) = foxGradient a + grp a • foxGradient b := by
  ext i
  simp [fox_mul]

theorem foxGradient_inv (a : FreeGroup α) :
    foxGradient a⁻¹ = -(grp a⁻¹ • foxGradient a) := by
  ext i
  simp [fox_inv]

def freeFirstBoundary :
    (α →₀ FreeGroupRing α) →ₗ[FreeGroupRing α] FreeGroupRing α :=
  Finsupp.linearCombination _ (fun i => grp (FreeGroup.of i) - 1)

/-- The fundamental Fox identity without a finite-generator hypothesis. -/
theorem fox_fundamental_finsupp (w : FreeGroup α) :
    freeFirstBoundary (foxGradient w) = grp w - 1 := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of k => simp [freeFirstBoundary]
  | inv_of k hk =>
      rw [foxGradient_inv, map_neg, map_smul, hk]
      change -(grp (FreeGroup.of k)⁻¹ * (grp (FreeGroup.of k) - 1)) = _
      rw [mul_sub, grp_inv_mul_grp, mul_one]
      noncomm_ring
  | mul a b ha hb =>
      rw [foxGradient_mul, map_add, map_smul, ha, hb, grp_mul]
      change (grp a - 1) + grp a * (grp b - 1) = _
      noncomm_ring

variable (N : Subgroup (FreeGroup α)) [N.Normal]

def coverFoxGradient (w : FreeGroup α) : α →₀ CoverRing N :=
  (foxGradient w).mapRange (proj N) (map_zero _)

def coverFirstBoundary :
    (α →₀ CoverRing N) →ₗ[CoverRing N] CoverRing N :=
  Finsupp.linearCombination _ (fun i => qgrp N (FreeGroup.of i) - 1)

/-- Projection of the group ring commutes with the finitely supported first boundary. -/
theorem coverFirstBoundary_mapRange c :
    coverFirstBoundary N (c.mapRange (proj N) (map_zero _)) =
      proj N (freeFirstBoundary c) := by
  simp [coverFirstBoundary, freeFirstBoundary, Finsupp.linearCombination_apply,
    smul_eq_mul]
  rw [Finsupp.sum_mapRange_index (fun i => zero_mul _), map_finsuppSum]
  apply Finsupp.sum_congr
  intro i ci
  simp [map_mul, map_sub, map_one, proj_grp]

theorem coverFirstBoundary_gradient w :
    coverFirstBoundary N (coverFoxGradient N w) = qgrp N w - 1 := by
  rw [coverFoxGradient, coverFirstBoundary_mapRange, fox_fundamental_finsupp,
    map_sub, proj_grp, map_one]

theorem coverFoxGradient_isCycle {w} (hw : w ∈ N) :
    coverFirstBoundary N (coverFoxGradient N w) = 0 := by
  rw [coverFirstBoundary_gradient, qgrp_eq_one_of_mem N hw, sub_self]

def coverSecondBoundary {J : Type*} (ρ : J → FreeGroup α) :
    (J →₀ CoverRing N) →ₗ[CoverRing N] (α →₀ CoverRing N) :=
  Finsupp.linearCombination _ (fun j => coverFoxGradient N (ρ j))

/-- The finitely supported cover boundaries form a chain complex, with no finite-cell
assumptions on either the generators or relators. -/
theorem coverFirstBoundary_coverSecondBoundary {J : Type*} (ρ : J → FreeGroup α)
    (hρ : ∀ j, ρ j ∈ N) c :
    coverFirstBoundary N (coverSecondBoundary N ρ c) = 0 := by simp_all [coverSecondBoundary, Finsupp.linearCombination_apply, map_finsuppSum, map_smul, coverFoxGradient_isCycle]
end

section
variable {α : Type*} [DecidableEq α] (N : Subgroup (FreeGroup α)) [N.Normal]
@[simp] theorem coe_coverFoxGradient w :
    (coverFoxGradient N w : α → CoverRing N) = foxVec N w := rfl

theorem coverFoxGradient_mul {v} (hv : v ∈ N) w :
    coverFoxGradient N (v * w) = coverFoxGradient N v + coverFoxGradient N w := by
  apply Finsupp.ext
  intro i
  exact congrFun (foxVec_mul hv w) i

theorem coverFoxGradient_inv {v} (hv : v ∈ N) :
    coverFoxGradient N v⁻¹ = -coverFoxGradient N v := by
  apply Finsupp.ext
  intro i
  exact congrFun (foxVec_inv hv) i

theorem coverFoxGradient_zpow {v : FreeGroup α} (hv : v ∈ N) (n : ℤ) :
    coverFoxGradient N (v ^ n) = n • coverFoxGradient N v := by
  apply Finsupp.ext
  intro i
  exact congrFun (foxVec_zpow hv n) i

theorem coverFoxGradient_conj {r} (hr : r ∈ N) f :
    coverFoxGradient N (f * r * f⁻¹) = qgrp N f • coverFoxGradient N r := by
  apply Finsupp.ext
  intro i
  simp_all [proj_grp, Pi.smul_apply, smul_eq_mul, foxVec_conj]

@[simp] theorem coverFoxGradient_one : coverFoxGradient N (1 : FreeGroup α) = 0 := by
  ext i
  simp [coverFoxGradient]

theorem coverFoxGradient_eq_zero_iff {w} (hw : w ∈ N) :
    coverFoxGradient N w = 0 ↔ w ∈ ⁅N, N⁆ := by
  rw [← foxVec_eq_zero_iff N hw]
  exact ⟨fun h => congrArg (fun c : α →₀ CoverRing N => (c : α → CoverRing N)) h,
    fun h => Finsupp.ext (congrFun h)⟩

/-- Every finite one-cycle of a cover is the Fox vector of a word in its defining subgroup.
There is no assumption that the set of generators is finite. -/
theorem exists_mem_of_coverFirstBoundary_eq_zero c
    (hc : coverFirstBoundary N c = 0) :
    ∃ r ∈ N, c = coverFoxGradient N r := by
  let a := fun i => liftQ N (c i)
  let b := ∑ i ∈ c.support, a i * (grp (FreeGroup.of i) - 1)
  have hproja := fun i => proj_liftQ N (c i)
  have hprojb : proj N b = 0 := by
    rw [map_sum]
    have he : ∑ i ∈ c.support, proj N (a i * (grp (FreeGroup.of i) - 1)) =
        coverFirstBoundary N c := by
      change _ = ∑ i ∈ c.support, c i * (qgrp N (FreeGroup.of i) - 1)
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_mul, map_sub, proj_grp, map_one, hproja]
    rw [he, hc]
  have hfoxb : foxProj N b = (c : α → CoverRing N) := by
    funext j
    have hterm : ∀ i, foxLin j (a i * (grp (FreeGroup.of i) - 1)) =
        a i * (if j = i then 1 else 0) := by
      intro i
      rw [foxLin_mul, map_sub, aug_grp, map_one, sub_self,
        zero_smul, zero_add, map_sub]
      have h1 : foxLin j (1 : FreeGroupRing α) = 0 := by
        rw [← grp_one, foxLin_grp, fox_one]
      rw [h1, foxLin_grp, fox_of, sub_zero]
    change proj N (foxLin j b) = c j
    rw [map_sum]
    simp_rw [hterm]
    by_cases hj : j ∈ c.support
    · aesop
    · simp_all
  obtain ⟨r, hr, he⟩ := foxProj_mem_foxMod N b hprojb
  refine ⟨r, hr, ?_⟩
  apply Finsupp.ext
  intro i
  simp_all

variable {J : Type*} (ρ : J → FreeGroup α)

@[simp] theorem coverSecondBoundary_single j x :
    coverSecondBoundary N ρ (Finsupp.single j x) = x • coverFoxGradient N (ρ j) :=
  Finsupp.linearCombination_single _ x j

/-- The Fox vector of every consequence of the relators is a finite two-boundary. -/
theorem exists_coverSecondBoundary_of_mem_normalClosure (hρ : ∀ j, ρ j ∈ N)
    {w} (hw : w ∈ Subgroup.normalClosure (Set.range ρ)) :
    ∃ c, coverSecondBoundary N ρ c = coverFoxGradient N w := by
  let T : Subgroup (FreeGroup α) :=
    { carrier := {v | v ∈ N ∧ ∃ c,
        coverSecondBoundary N ρ c = coverFoxGradient N v}
      one_mem' := ⟨N.one_mem, 0, by simp⟩
      mul_mem' := by
        rintro v w ⟨hv, c, hc⟩ ⟨hw, d, hd⟩
        exact ⟨N.mul_mem hv hw, c + d, by
          rw [map_add, hc, hd, coverFoxGradient_mul N hv]⟩
      inv_mem' := by
        rintro w ⟨hw, c, hc⟩
        exact ⟨N.inv_mem hw, -c, by rw [map_neg, hc, coverFoxGradient_inv N hw]⟩ }
  haveI : T.Normal := by
    constructor
    rintro w ⟨hw, c, hc⟩ f
    refine ⟨Subgroup.Normal.conj_mem ‹N.Normal› w hw f, qgrp N f • c, ?_⟩
    rw [map_smul, hc, coverFoxGradient_conj N hw]
  have hrange : Set.range ρ ⊆ (T : Set (FreeGroup α)) := by
    rintro _ ⟨j, rfl⟩
    exact ⟨hρ j, Finsupp.single j 1, by rw [coverSecondBoundary_single, one_smul]⟩
  exact ((Subgroup.normalClosure_le_normal hrange) hw).2

/-- Every finite two-boundary is the Fox vector of a consequence of the relators. -/
theorem exists_mem_normalClosure_of_coverSecondBoundary (hρ : ∀ j, ρ j ∈ N)
    c :
    ∃ w ∈ Subgroup.normalClosure (Set.range ρ),
      coverSecondBoundary N ρ c = coverFoxGradient N w := by
  have hRle : Subgroup.normalClosure (Set.range ρ) ≤ N := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j, rfl⟩
    exact hρ j
  induction c using Finsupp.induction_linear with
  | zero => aesop
  | add c d hc hd =>
      obtain ⟨v, hv, he⟩ := hc
      obtain ⟨w, hw, hf⟩ := hd
      exact ⟨v * w, Subgroup.mul_mem _ hv hw, by
        rw [map_add, he, hf, coverFoxGradient_mul N (hRle hv)]⟩
  | single j x =>
      obtain ⟨w, hw, he⟩ := exists_mem_smul_foxVec hRle
        (Subgroup.subset_normalClosure (Set.mem_range_self j)) x
      refine ⟨w, hw, ?_⟩
      rw [coverSecondBoundary_single]
      apply Finsupp.ext
      intro i
      exact congrFun he i

/-- The integral Hurewicz membership calculation for arbitrary presentations. -/
theorem coverFoxGradient_mem_range_iff (hρ : ∀ j, ρ j ∈ N)
    {w : FreeGroup α} (hw : w ∈ N) :
    (∃ c, coverSecondBoundary N ρ c = coverFoxGradient N w) ↔
      w ∈ Subgroup.normalClosure (Set.range ρ) ⊔ ⁅N, N⁆ := by
  have hRle : Subgroup.normalClosure (Set.range ρ) ≤ N := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j, rfl⟩
    exact hρ j
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨r, hr, he⟩ := exists_mem_normalClosure_of_coverSecondBoundary N ρ hρ c
    have hh : coverFoxGradient N (w * r⁻¹) = 0 := by
      rw [coverFoxGradient_mul N hw, coverFoxGradient_inv N (hRle hr), ← hc, ← he]
      exact add_neg_cancel _
    have hm := (coverFoxGradient_eq_zero_iff N (N.mul_mem hw (N.inv_mem (hRle hr)))).mp hh
    have hw' : w = (w * r⁻¹) * r := by group
    rw [hw']
    exact Subgroup.mul_mem _
      ((le_sup_right : ⁅N, N⁆ ≤ Subgroup.normalClosure (Set.range ρ) ⊔ ⁅N, N⁆) hm)
      ((le_sup_left : Subgroup.normalClosure (Set.range ρ) ≤
        Subgroup.normalClosure (Set.range ρ) ⊔ ⁅N, N⁆) hr)
  · intro hw'
    obtain ⟨r, hr, t, ht, he⟩ := Subgroup.mem_sup_of_normal_right.mp hw'
    obtain ⟨c, hc⟩ := exists_coverSecondBoundary_of_mem_normalClosure N ρ hρ hr
    refine ⟨c, ?_⟩
    rw [← he, coverFoxGradient_mul N (hRle hr),
      (coverFoxGradient_eq_zero_iff N (Subgroup.commutator_le_left N N ht)).mpr ht, add_zero]
    exact hc

/-- Perfectness of the quotient covering subgroup gives exactness in degree one,
without any finite-presentation restriction. -/
theorem exists_coverSecondBoundary_preimage (hρ : ∀ j, ρ j ∈ N)
    (hperfect : N ≤ Subgroup.normalClosure (Set.range ρ) ⊔ ⁅N, N⁆)
    c (hc : coverFirstBoundary N c = 0) :
    ∃ d, coverSecondBoundary N ρ d = c := by
  obtain ⟨w, hw, rfl⟩ := exists_mem_of_coverFirstBoundary_eq_zero N c hc
  exact (coverFoxGradient_mem_range_iff N ρ hρ hw).mpr (hperfect hw)
end

section
variable {α J : Type*} [DecidableEq α]
  (N : Subgroup (FreeGroup α)) [N.Normal] (ρ : J → FreeGroup α)
theorem fs_mem_relComm_of_pow_mem (hρ : ∀ j, ρ j ∈ N)
    (hmod : ∀ p, p.Prime →
      LiftsMod (coverSecondBoundary N ρ).toAddMonoidHom p)
    {w : FreeGroup α} (hw : w ∈ N) {n : ℕ} (hn : n ≠ 0)
    (hpow : w ^ n ∈ Subgroup.normalClosure (Set.range ρ) ⊔ ⁅N, N⁆) :
    w ∈ Subgroup.normalClosure (Set.range ρ) ⊔ ⁅N, N⁆ := by
  have he : coverFoxGradient N (w ^ n) = n • coverFoxGradient N w := by
    simpa using coverFoxGradient_zpow N hw (n : ℤ)
  obtain ⟨c, hc⟩ := (coverFoxGradient_mem_range_iff N ρ hρ (N.pow_mem hw n)).mpr hpow
  have hr : n • coverFoxGradient N w ∈ (coverSecondBoundary N ρ).toAddMonoidHom.range :=
    ⟨c, hc.trans he⟩
  have hmem := mem_range_of_nsmul_mem_range (coverSecondBoundary N ρ).toAddMonoidHom
    hmod n hn (coverFoxGradient N w) hr
  simp_all [coverFoxGradient_mem_range_iff]
end

section
open MonoidAlgebra
theorem liftsMod_of_addEquiv {U V U' V' : Type*} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup U'] [AddCommGroup V'] (f : U →+ V) (f' : U' →+ V')
    (eU : U ≃+ U') (eV : V ≃+ V') (hcomm : ∀ u, f' (eU u) = eV (f u)) (n : ℕ)
    (h : LiftsMod f n) : LiftsMod f' n := by
  intro u' ⟨w', hw'⟩
  obtain ⟨u, rfl⟩ : ∃ u, eU u = u' := ⟨eU.symm u', eU.apply_symm_apply u'⟩
  have hfu : eV (f u) = n • w' := by rw [← hcomm u]; exact hw'
  have : f u = n • eV.symm w' := by
    apply eV.injective
    rw [hfu, map_nsmul, eV.apply_symm_apply]
  obtain ⟨u₀, hu₀⟩ := h u ⟨eV.symm w', this⟩
  simp_all

/-! ### A torsion-freeness criterion -/

/-- If, in a normal subgroup `N`, a power of an element lying in `[N, N]` forces the element
itself into `[N, N]`, then the abelian group `N/[N, N]` is torsion free. -/
theorem isMulTorsionFree_map_commutator_of_pow {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] (hkey : ∀ g ∈ N, ∀ n, n ≠ 0 → g ^ n ∈ ⁅N, N⁆ → g ∈ ⁅N, N⁆) :
    IsMulTorsionFree (N.map (QuotientGroup.mk' ⁅N, N⁆)) := by
  haveI hcomm : IsMulCommutative (N.map (QuotientGroup.mk' ⁅N, N⁆)) :=
    isMulCommutative_map_commutator N
  constructor
  intro n hn a b hab
  have hab' : a ^ n = b ^ n := hab
  have hcab : Commute a b⁻¹ := hcomm.is_comm.comm a b⁻¹
  have hone : (a * b⁻¹) ^ n = 1 := by
    rw [hcab.mul_pow, hab', inv_pow, mul_inv_cancel]
  obtain ⟨z, hz, hzeq⟩ := (a * b⁻¹).2
  have hzn : z ^ n ∈ ⁅N, N⁆ := by
    have hz1 : (QuotientGroup.mk' ⁅N, N⁆) (z ^ n) = 1 := by
      rw [map_pow, hzeq]
      exact congrArg Subtype.val hone
    rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hz1
  have hzmem : z ∈ ⁅N, N⁆ := hkey z hz n hn hzn
  have hab1 : (a * b⁻¹) = 1 := by
    ext
    rw [Subgroup.coe_one, ← hzeq, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact hzmem
  exact mul_inv_eq_one.1 hab1

/-! ### The presented complex -/

variable {α : Type*} [DecidableEq α] {J : Type*} (ρ : J → FreeGroup α)

/-- The relator subgroup `R = ⟪r_1, …, r_m⟫ ◁ F`. -/
def relSub : Subgroup (FreeGroup α) := Subgroup.normalClosure (Set.range ρ)

instance relSub_normal : (relSub ρ).Normal := Subgroup.normalClosure_normal

/-- The fundamental group `G = π₁(K) = F/R` of the presented complex. -/
abbrev PresGroup : Type _ := FreeGroup α ⧸ relSub ρ

/-- The Fox boundary matrix of the presentation, read in `ℤ[G]`. -/
def foxMatrixPres (i : α) (j : J) : MonoidAlgebra ℤ (PresGroup ρ) :=
  quotRingHom ℤ (relSub ρ) (fox i (ρ j))

theorem foxMatrixPres_col_finite (j : J) : {i : α | foxMatrixPres ρ i j ≠ 0}.Finite :=
  (fox_generator_support_finite (ρ j)).subset (by
    intro i hi
    by_contra hz
    simp at hz
    exact hi (by simp only [foxMatrixPres, hz, map_zero]))

section Subgroups

variable (Nt : Subgroup (FreeGroup α)) [Nt.Normal] (hR : relSub ρ ≤ Nt)

/-- The normal subgroup `N = Ñ/R ◁ G` attached to `Ñ ◁ F`. -/
def presSub : Subgroup (PresGroup ρ) := Nt.map (QuotientGroup.mk' (relSub ρ))

instance presSub_normal : (presSub ρ Nt).Normal :=
  Subgroup.Normal.map ‹Nt.Normal› _ (QuotientGroup.mk'_surjective _)

/-- The identification `G/N ≅ F/Ñ` of the deck group of the cover. -/
def quotQuotEquivPres :
    (PresGroup ρ ⧸ presSub ρ Nt) ≃* (FreeGroup α ⧸ Nt) :=
  QuotientGroup.quotientQuotientEquivQuotient (relSub ρ) Nt hR

omit [DecidableEq α] in
theorem quotQuotEquivPres_mk w :
    quotQuotEquivPres ρ Nt hR
        (QuotientGroup.mk (QuotientGroup.mk w : PresGroup ρ) : PresGroup ρ ⧸ presSub ρ Nt)
      = (QuotientGroup.mk w : FreeGroup α ⧸ Nt) :=
  (MulEquiv.eq_symm_apply (quotQuotEquivPres ρ Nt hR)).mp rfl

/-- The induced isomorphism of group rings `ℤ[G/N] ≅ ℤ[F/Ñ]`. -/
def ringEquivPres :
    MonoidAlgebra ℤ (PresGroup ρ ⧸ presSub ρ Nt) ≃ₐ[ℤ] MonoidAlgebra ℤ (FreeGroup α ⧸ Nt) :=
  MonoidAlgebra.domCongr ℤ ℤ (quotQuotEquivPres ρ Nt hR)

omit [DecidableEq α] in
/-- The reduction of the group ring of the free group to `ℤ[F/Ñ]` factors through the two
successive quotients. -/
theorem ringEquivPres_quot x :
    ringEquivPres ρ Nt hR (quotRingHom ℤ (presSub ρ Nt) (quotRingHom ℤ (relSub ρ) x))
      = proj Nt x := by
  induction x using MonoidAlgebra.induction_linear with
  | single g n =>
      rw [quotRingHom_single, quotRingHom_single, proj_single]
      show MonoidAlgebra.domCongr ℤ ℤ (quotQuotEquivPres ρ Nt hR) (single _ n) = _
      rw [MonoidAlgebra.domCongr_single, quotQuotEquivPres_mk]

  | _ => simp_all
end Subgroups
end

section
variable {α : Type*} [DecidableEq α] {J : Type*} (ρ : J → FreeGroup α)
abbrev augPres : MonoidAlgebra ℤ (PresGroup ρ) →+* ℤ := augQ (relSub ρ)

/-- The entries `M_{ij}` of the exponent-sum matrix of the presentation: the exponent sum of
`x_i` in the relator `r_j`. -/
def expEntry (i : α) (j : J) : ℤ := Multiplicative.toAdd (expSum i (ρ j))

/-- Augmenting the Fox matrix gives the exponent-sum matrix. -/
theorem augPres_foxMatrixPres i j :
    augPres ρ (foxMatrixPres ρ i j) = expEntry ρ i j := by
  have h : foxMatrixPres ρ i j = proj (relSub ρ) (fox i (ρ j)) := rfl
  rw [h, augQ_proj, aug_fox, expEntry]

variable [Fintype α] [Fintype J]

/-- A **Fox cycle**: an element of `π₂` of the presentation complex, in the coordinates of
`RequestProject/UniversalCoverPi2.lean`. -/
def IsFoxCycle (v : J → MonoidAlgebra ℤ (PresGroup ρ)) : Prop :=
  ∀ i, ∑ j, v j * foxMatrixPres ρ i j = 0

/-- **The Cockcroft property.**  The Hurewicz map of the presentation complex is zero: every
Fox cycle (i.e. every element of `π₂`) has zero augmentation in every coordinate. -/
def IsCockcroft : Prop :=
  ∀ v, IsFoxCycle ρ v → ∀ j, augPres ρ (v j) = 0
end

namespace Comb


variable {α : Type u} [DecidableEq α] {J : Type u}

/-! ### From edge loops to the presented group -/

section

variable (ρ : J → FreeGroup α)

/-- The class in `G = F/R` of the word spelled by an edge path of the presentation
complex. -/
def presWord (l : List (α × Bool)) : PresGroup ρ := QuotientGroup.mk (FreeGroup.mk l)

@[simp] theorem presWord_nil : presWord ρ [] = 1 := rfl

theorem presWord_append l l' :
    presWord ρ (l ++ l') = presWord ρ l * presWord ρ l' := rfl

theorem presWord_att j : presWord ρ ((presComplex ρ).att j) = 1 := by
  have h : presWord ρ ((presComplex ρ).att j) = QuotientGroup.mk (ρ j) := by
    unfold presWord
    rw [show (presComplex ρ).att j = (ρ j).toWord from rfl, FreeGroup.mk_toWord]
  rw [h, QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure ⟨j, rfl⟩

/-- Elementary cancellations of edge paths do not change the class of the spelled word. -/
theorem presWord_cancels {l l'} (h : Cancels (presComplex ρ) l l') :
    presWord ρ l = presWord ρ l' := by
  rcases h with ⟨p, q, eb, hl, hl'⟩ | ⟨p, q, j, hl, hl'⟩
  · obtain ⟨x, b⟩ := eb
    subst hl; subst hl'
    exact congrArg QuotientGroup.mk (Quot.sound FreeGroup.Red.Step.not)
  · subst hl; subst hl'
    rw [presWord_append, presWord_append, presWord_append, presWord_att, mul_one]

/-- Homotopic edge paths spell the same element of `G`. -/
theorem presWord_htpy {a b} {l l'}
    (h : Htpy (presComplex ρ) a b l l') : presWord ρ l = presWord ρ l' := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
      rcases hstep with hs | hs
      · exact ih.trans (presWord_cancels ρ hs.2.2)
      · exact ih.trans (presWord_cancels ρ hs.2.2).symm

/-- The homomorphism `π₁(K) → G` reading off the word spelled by an edge loop. -/
def pi1ToPres : Pi1 (presComplex ρ) PUnit.unit →* PresGroup ρ where
  toFun := Quotient.lift (fun p => presWord ρ p.1) (fun _ _ h => presWord_htpy ρ h)
  map_one' := rfl
  map_mul' := by
    rintro ⟨p⟩ ⟨q⟩
    exact presWord_append ρ p.1 q.1

/-! ### From the presented group to edge loops -/

/-- The class of an arbitrary word, read as an edge loop of the presentation complex. -/
def loopClass (l : List (α × Bool)) : Pi1 (presComplex ρ) PUnit.unit :=
  Pi1.mk ⟨l, isPath_of_subsingleton _ _ _ _ _⟩

theorem loopClass_append l l' :
    loopClass ρ (l ++ l') = loopClass ρ l * loopClass ρ l' := rfl


/-- The edge loop of a generator. -/
def genLoop (i : α) : Pi1 (presComplex ρ) PUnit.unit := loopClass ρ [(i, true)]

theorem loopClass_inv_gen i : loopClass ρ [(i, false)] = (genLoop ρ i)⁻¹ := rfl

/-- Attaching words are null-homotopic, so they give the trivial loop class. -/
theorem loopClass_att j : loopClass ρ ((presComplex ρ).att j) = 1 := by
  refine Quotient.sound ?_
  refine Htpy.of_step ⟨isPath_of_subsingleton _ _ _ _ _, isPath_of_subsingleton _ _ _ _ _, ?_⟩
  exact Or.inr ⟨[], [], j, by simp, rfl⟩

/-- The homomorphism `F → π₁(K)` sending a generator to its edge loop. -/
def freeToPi1 : FreeGroup α →* Pi1 (presComplex ρ) PUnit.unit := FreeGroup.lift (genLoop ρ)

theorem freeToPi1_mk l :
    freeToPi1 ρ (FreeGroup.mk l) = loopClass ρ l := by
  induction l with
  | nil => rfl
  | cons eb l ih =>
      obtain ⟨i, b⟩ := eb
      have hsplit : ((i, b) :: l) = [(i, b)] ++ l := rfl
      rw [hsplit, ← FreeGroup.mul_mk, map_mul, ih, loopClass_append]
      congr 1
      cases b
      · rfl
      · simp [freeToPi1, genLoop]

theorem freeToPi1_relator j : freeToPi1 ρ (ρ j) = 1 := by
  have h : freeToPi1 ρ (ρ j) = loopClass ρ ((presComplex ρ).att j) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := ρ j)]
    rw [freeToPi1_mk]
  rw [h, loopClass_att]

theorem relSub_le_ker_freeToPi1 : relSub ρ ≤ (freeToPi1 ρ).ker := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro x ⟨j, rfl⟩
  exact freeToPi1_relator ρ j

/-- The homomorphism `G → π₁(K)` induced by `F → π₁(K)`. -/
def presToPi1 : PresGroup ρ →* Pi1 (presComplex ρ) PUnit.unit :=
  QuotientGroup.lift (relSub ρ) (freeToPi1 ρ) (fun _ hx => relSub_le_ker_freeToPi1 ρ hx)

@[simp] theorem presToPi1_mk w :
    presToPi1 ρ (QuotientGroup.mk w) = freeToPi1 ρ w := rfl

/-! ### The isomorphism -/

theorem presToPi1_pi1ToPres x :
    presToPi1 ρ (pi1ToPres ρ x) = x := by
  induction x using Quotient.inductionOn with
  | h p =>
      obtain ⟨l, hl⟩ := p
      show presToPi1 ρ (presWord ρ l) = loopClass ρ l
      rw [show presWord ρ l = QuotientGroup.mk (FreeGroup.mk l) from rfl, presToPi1_mk,
        freeToPi1_mk]

theorem pi1ToPres_presToPi1 g : pi1ToPres ρ (presToPi1 ρ g) = g := by
  induction g using QuotientGroup.induction_on with
  | H w =>
      rw [presToPi1_mk, ← FreeGroup.mk_toWord (x := w), freeToPi1_mk]
      show presWord ρ w.toWord = _
      rw [show presWord ρ w.toWord = QuotientGroup.mk (FreeGroup.mk w.toWord) from rfl,
        FreeGroup.mk_toWord]

/-- **The fundamental group of a presentation complex is the presented group**: the edge-path
group of `presComplex ρ` at its unique vertex is `F/⟪r_j⟫`. -/
def pi1PresEquiv : Pi1 (presComplex ρ) PUnit.unit ≃* PresGroup ρ where
  toFun := pi1ToPres ρ
  invFun := presToPi1 ρ
  left_inv := presToPi1_pi1ToPres ρ
  right_inv := pi1ToPres_presToPi1 ρ
  map_mul' := (pi1ToPres ρ).map_mul

end

end Comb

namespace Comb


variable {α : Type u} [DecidableEq α] {J : Type u}

/-! ### The exponent-sum homomorphism -/

/-- The exponent-sum vector of a word in the free group. -/
def expVec : FreeGroup α →* Multiplicative (α →₀ ℤ) :=
  FreeGroup.lift fun a => Multiplicative.ofAdd (Finsupp.single a (1 : ℤ))

@[simp] theorem expVec_of (a : α) :
    expVec (FreeGroup.of a) = Multiplicative.ofAdd (Finsupp.single a (1 : ℤ)) := by
  simp [expVec]

theorem pathChain_append (l l' : List (α × Bool)) :
    pathChain (l ++ l') = pathChain l + pathChain l' := by
  simp [pathChain]

theorem expVec_single_germ (x : α × Bool) :
    expVec (FreeGroup.mk [x]) = Multiplicative.ofAdd (pathChain [x]) := by
  obtain ⟨a, b⟩ := x
  cases b
  · rfl
  · rfl

/-- The exponent-sum vector of a word is the one-chain carried by the edge path spelling
it. -/
theorem expVec_pathChain (L : List (α × Bool)) :
    expVec (FreeGroup.mk L) = Multiplicative.ofAdd (pathChain L) := by
  induction L with
  | nil => simp [expVec, pathChain]
  | cons x L ih =>
      rw [show (x :: L) = [x] ++ L from rfl, ← FreeGroup.mul_mk, map_mul, ih,
        pathChain_append, expVec_single_germ]
      rfl

/-! ### The presentation complex -/

variable (ρ : J → FreeGroup α)

@[simp] theorem bdry1_presComplex c : bdry1 (presComplex ρ) c = 0 := by
  induction c using Finsupp.induction_linear with
  | single a n => simp [bdry1]

  | _ => simp_all
theorem bdry2_pres_single (j : J) :
    bdry2 (presComplex ρ) (Finsupp.single j (1 : ℤ))
      = Multiplicative.toAdd (expVec (ρ j)) := by
  rw [bdry2_single, one_smul]
  have h : (presComplex ρ).att j = (ρ j).toWord := rfl
  rw [h]
  conv_rhs => rw [← FreeGroup.mk_toWord (x := ρ j)]
  rw [expVec_pathChain]
  rfl

/-! ### The Hurewicz isomorphism -/

end Comb

section
variable {β : Type*} [Fintype β] [DecidableEq β]
variable {K : Type*} [Fintype K] [DecidableEq K] (σ : K → FreeGroup β)
omit [Fintype β] [DecidableEq β] [Fintype K] [DecidableEq K] in
/-- The relators lie in the relator subgroup. -/
theorem rel_mem_relSub' j : σ j ∈ relSub σ :=
  Subgroup.subset_normalClosure (Set.mem_range_self j)

/-- A group ring over `ℤ` has no additive torsion. -/
theorem nsmul_eq_zero_iff_of_ne {G : Type*} (m : ℕ) (hm : m ≠ 0) (x : MonoidAlgebra ℤ G) :
    m • x = 0 ↔ x = 0 := by
  constructor
  · simp_all
  · simp_all
end

section
variable {α J : Type*} [DecidableEq α] (ρ : J → FreeGroup α)
theorem fs_coverSecondBoundary_apply u i :
    coverSecondBoundary (relSub ρ) ρ u i =
      ∑ j ∈ u.support, u j * foxMatrixPres ρ i j := by
  rw [coverSecondBoundary, Finsupp.linearCombination_apply, Finsupp.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  rfl

/-- A finitely supported chain whose boundary is divisible by `m` differs from a cycle
by `m` times a finitely supported chain. -/
theorem fs_exists_cycle_of_boundary_nsmul (m : ℕ)
    (u : J →₀ CoverRing (relSub ρ))
    (hu : ∀ i, ∃ w, coverSecondBoundary (relSub ρ) ρ u i = m • w) :
    ∃ u',
      coverSecondBoundary (relSub ρ) ρ u' = 0 ∧
      ∃ z, u = u' + m • z := by
  let d := coverSecondBoundary (relSub ρ) ρ
  have hρ := rel_mem_relSub' ρ
  by_cases hm : m = 0
  · aesop
  choose w hw using hu
  have hs : (Function.support w).Finite := by
    apply (d u).support.finite_toSet.subset
    intro i hi
    by_contra hn
    have hz : d u i = 0 := by simpa using hn
    have he := (hw i).symm.trans hz
    exact hi ((nsmul_eq_zero_iff_of_ne m hm (w i)).mp he)
  let wf := Finsupp.ofSupportFinite w hs
  have hd : d u = m • wf := by aesop
  have hwc : coverFirstBoundary (relSub ρ) wf = 0 := by
    have hz := coverFirstBoundary_coverSecondBoundary (relSub ρ) ρ hρ u
    rw [hd, map_nsmul] at hz
    exact (nsmul_eq_zero_iff_of_ne m hm _).mp hz
  obtain ⟨z, hz⟩ := exists_coverSecondBoundary_preimage
    (relSub ρ) ρ hρ le_sup_left wf hwc
  refine ⟨u - m • z, ?_, z, by abel⟩
  grind
end

section
open MonoidAlgebra
section Regular

variable {k G : Type*} [Ring k] [Group G]

/-- **`1 - t` is right-regular when `t` has infinite order.**  If `x (1 - t) = 0` then `x` is
invariant under right translation by `t`, so its support is a union of infinite `t`-orbits,
hence empty.  This is the algebraic form of the paper's remark that the associated elements
of the HNN extension have infinite order. -/
theorem mul_one_sub_single_eq_zero {t : G} (ht : ¬ IsOfFinOrder t)
    (x : MonoidAlgebra k G) (hx : x * (1 - single t 1) = 0) : x = 0 := by
  have hstep : ∀ h, x.coeff h = x.coeff (h * t⁻¹) := by
    intro h
    have hxt := (sub_eq_zero.mp (by simpa [mul_sub] using hx)).symm
    have h2 := DFunLike.congr_fun (congrArg (fun f => f.coeff) hxt) h
    simpa [MonoidAlgebra.mul_single_apply] using h2.symm
  by_contra hne
  obtain ⟨g, hg⟩ : ∃ g, x.coeff g ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hne (MonoidAlgebra.coeff_injective (Finsupp.ext hall))
  have key : ∀ n, x.coeff (g * (t ^ n)⁻¹) ≠ 0 := by
    intro n
    induction n with
    | zero => simpa using hg
    | succ m ih =>
        have hrw : g * (t ^ (m + 1))⁻¹ = g * (t ^ m)⁻¹ * t⁻¹ := by group
        rw [hrw, ← hstep (g * (t ^ m)⁻¹)]
        exact ih
  have hsub : Set.range (fun n => g * (t ^ n)⁻¹) ⊆ (x.coeff.support : Set G) := by grind
  have hinj : Function.Injective (fun n => g * (t ^ n)⁻¹) := by
    intro a b hab
    simp at hab
    exact injective_pow_iff_not_isOfFinOrder.mpr ht hab
  exact (Set.infinite_range_of_injective hinj) (Set.Finite.subset x.coeff.support.finite_toSet hsub)

end Regular


variable {α : Type u} [Fintype α] [DecidableEq α] {J : Type u} [Fintype J] [DecidableEq J]
variable (ρ : J → FreeGroup α) (w₀ : FreeGroup (Option α))







/-! ### The two relators used in rule 1 -/
end

section
variable {α : Type u} [Fintype α] [DecidableEq α] {J : Type u} [Fintype J] [DecidableEq J]
variable (ρ : J → FreeGroup α) (w₀ : FreeGroup (Option α))
/-- The augmentation is unchanged by pushing coefficients along a homomorphism of groups. -/
theorem augQ_mapDomain {G G' : Type*} [Group G] [Group G'] f
    x :
    (MonoidAlgebra.lift ℤ ℤ G' 1).toRingHom (MonoidAlgebra.mapDomainRingHom ℤ f x)
      = (MonoidAlgebra.lift ℤ ℤ G 1).toRingHom x := by
  induction x using MonoidAlgebra.induction_linear with
  | single g m => simp
  | _ => grind
end

section
variable {α γ : Type u} [DecidableEq γ]
variable {J L : Type u}
variable (ρ : J → FreeGroup α) (τ : L → FreeGroup γ) (f : α → γ) (g : J → L)
variable (r : FreeGroup γ →* FreeGroup α)
structure IsBlock : Prop where
  /-- the generators of the block are included injectively -/
  gen_injective : Function.Injective f
  /-- the two-cells of the block are included injectively -/
  cell_injective : Function.Injective g
  /-- an old relator is read as the same word -/
  rel_eq : ∀ j, τ (g j) = FreeGroup.map f (ρ j)
  /-- no relator outside the block involves a generator of the block -/
  fox_outside : ∀ (i : α) (l : L), l ∉ Set.range g → @fox γ _ (f i) (τ l) = 0
  /-- the retraction restricts to the identity on the block -/
  retract_map : ∀ w : FreeGroup α, r (FreeGroup.map f w) = w
  /-- the retraction carries relators to relators -/
  retract_rel : ∀ l, r (τ l) ∈ relSub ρ

variable {ρ τ f g r} (hb : IsBlock ρ τ f g r)

include hb

theorem IsBlock.relSub_le_comap : relSub ρ ≤ (relSub τ).comap (FreeGroup.map f) := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨j, rfl⟩
  refine Subgroup.mem_comap.2 ?_
  rw [← hb.rel_eq j]
  exact Subgroup.subset_normalClosure (Set.mem_range_self _)

/-- The map of fundamental groups induced by the inclusion of the block. -/
def IsBlock.hom : PresGroup ρ →* PresGroup τ :=
  QuotientGroup.map _ _ (FreeGroup.map f) hb.relSub_le_comap

@[simp] theorem IsBlock.hom_mk w :
    hb.hom (QuotientGroup.mk w) = QuotientGroup.mk (FreeGroup.map f w) := rfl

theorem IsBlock.relSub_le_comap_retract : relSub τ ≤ (relSub ρ).comap r := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨l, rfl⟩
  exact Subgroup.mem_comap.2 (hb.retract_rel l)

/-- The retraction of the ambient presented group onto the block. -/
def IsBlock.retract : PresGroup τ →* PresGroup ρ :=
  QuotientGroup.map _ _ r hb.relSub_le_comap_retract

/-- The ring map of group rings induced by the inclusion of the block. -/
def IsBlock.ringHom :
    MonoidAlgebra ℤ (PresGroup ρ) →+* MonoidAlgebra ℤ (PresGroup τ) :=
  MonoidAlgebra.mapDomainRingHom ℤ hb.hom

theorem IsBlock.quot_freeRingMap x :
    quotRingHom ℤ (relSub τ) (freeRingMap f x) = hb.ringHom (quotRingHom ℤ (relSub ρ) x) := by
  induction x using MonoidAlgebra.induction_linear with
  | single w m =>
      show quotRingHom ℤ (relSub τ)
          (MonoidAlgebra.mapDomain (FreeGroup.map f) (MonoidAlgebra.single w m)) = _
      rw [MonoidAlgebra.mapDomain_single, quotRingHom_single]
      show _ = MonoidAlgebra.mapDomain hb.hom (quotRingHom ℤ (relSub ρ) (MonoidAlgebra.single w m))
      rw [quotRingHom_single, MonoidAlgebra.mapDomain_single, IsBlock.hom_mk]

  | _ => simp_all
section FoxMatrix

variable [DecidableEq α]

/-- Inside the block the Fox matrix of `τ` is the image of the Fox matrix of `ρ`. -/
theorem IsBlock.foxMatrix_block i j :
    foxMatrixPres τ (f i) (g j) = hb.ringHom (foxMatrixPres ρ i j) := by
  have hfox : @fox γ _ (f i) (τ (g j)) = freeRingMap f (fox i (ρ j)) := by
    rw [hb.rel_eq j]
    exact fox_map f hb.gen_injective i (ρ j)
  show quotRingHom ℤ (relSub τ) (fox (f i) (τ (g j))) = _
  rw [hfox, hb.quot_freeRingMap]
  rfl

variable [Fintype J] [Fintype L]

end FoxMatrix
end

section
variable {α J α' J' α'' J'' : Type u}
  [DecidableEq α] [DecidableEq α'] [DecidableEq α'']
def FSIsFoxCycle (ρ : J → FreeGroup α)
    (y : J →₀ MonoidAlgebra ℤ (PresGroup ρ)) : Prop :=
  coverSecondBoundary (relSub ρ) ρ y = 0

/-- Vanishing of the Hurewicz image, with finite support in both coordinates. -/
def FSIsCockcroft (ρ : J → FreeGroup α) : Prop :=
  ∀ y, FSIsFoxCycle ρ y →
    ∀ j, augPres ρ (y j) = 0

/-- A structural map of presentation chain modules, without finiteness of
the set of cells. Its coefficient homomorphism is part of the data. -/
structure PresMorFS (ρ : J → FreeGroup α) (τ : J' → FreeGroup α') where
  hom : PresGroup ρ →* PresGroup τ
  cells : (J →₀ MonoidAlgebra ℤ (PresGroup ρ)) →
    (J' →₀ MonoidAlgebra ℤ (PresGroup τ))
  cells_add : ∀ y z, cells (y + z) = cells y + cells z
  cells_smul : ∀ (a : MonoidAlgebra ℤ (PresGroup ρ)) y,
    cells (a • y) = MonoidAlgebra.mapDomainRingHom ℤ hom a • cells y
  cells_cycle : ∀ y, FSIsFoxCycle ρ y → FSIsFoxCycle τ (cells y)
  cells_aug : ∀ y, (∀ j, augPres ρ (y j) = 0) →
    ∀ j', augPres τ (cells y j') = 0

namespace PresMorFS

variable {ρ : J → FreeGroup α} {τ : J' → FreeGroup α'}
  {υ : J'' → FreeGroup α''}

@[simp] theorem cells_zero (f : PresMorFS ρ τ) : f.cells 0 = 0 := by
  have h := f.cells_smul 0 0
  simp_all

@[simp] theorem cells_neg (f : PresMorFS ρ τ)
    x : f.cells (-x) = -f.cells x := by
  have h := f.cells_smul (-1) x
  simp_all [map_neg, map_one]

theorem cells_sub (f : PresMorFS ρ τ)
    x y :
    f.cells (x - y) = f.cells x - f.cells y := by
  rw [sub_eq_add_neg, f.cells_add, f.cells_neg, sub_eq_add_neg]

def comp (g : PresMorFS τ υ) (f : PresMorFS ρ τ) : PresMorFS ρ υ where
  hom := g.hom.comp f.hom
  cells := fun y => g.cells (f.cells y)
  cells_add := fun y z => by rw [f.cells_add, g.cells_add]
  cells_smul := fun a y => by simp [f.cells_smul, g.cells_smul]
  cells_cycle := fun y hy => g.cells_cycle _ (f.cells_cycle y hy)
  cells_aug := fun y hy => g.cells_aug _ (f.cells_aug y hy)


def castTarget {τ' : J' → FreeGroup α'} (f : PresMorFS ρ τ) (h : τ = τ') :
    PresMorFS ρ τ' := h ▸ f

/-- A semilinear structural map sends a span into the span of its image. -/
theorem cells_mem_span (g : PresMorFS τ υ)
    {S}
    {y}
    (hy : y ∈ Submodule.span (MonoidAlgebra ℤ (PresGroup τ)) S) :
    g.cells y ∈ Submodule.span (MonoidAlgebra ℤ (PresGroup υ)) (g.cells '' S) := by
  induction hy using Submodule.span_induction with
  | mem y hy => aesop
  | zero => simp
  | add y z _ _ hy hz => rw [g.cells_add]; exact Submodule.add_mem _ hy hz
  | smul a y _ hy => rw [g.cells_smul]; exact Submodule.smul_mem _ _ hy

end PresMorFS

/-- Equation (3.3), retaining finite support even for an infinite core. -/
def FSGenerates {ρ : J → FreeGroup α} {τ : J' → FreeGroup α'}
    (f : PresMorFS ρ τ) : Prop :=
  ∀ y, FSIsFoxCycle τ y →
    y ∈ Submodule.span (MonoidAlgebra ℤ (PresGroup τ))
      {z | ∃ x, FSIsFoxCycle ρ x ∧ z = f.cells x}

variable {ρ : J → FreeGroup α} {τ : J' → FreeGroup α'}
  {υ : J'' → FreeGroup α''}

/-- Arbitrarily large individual presentations cause no problem with
composition: every element of the generated module is still a finite sum. -/
theorem FSGenerates.comp {g : PresMorFS τ υ} {f : PresMorFS ρ τ}
    (hg : FSGenerates g) (hf : FSGenerates f) : FSGenerates (g.comp f) := by
  intro y hy
  refine Submodule.span_le.2 ?_ (hg y hy)
  rintro _ ⟨z, hz, rfl⟩
  refine Submodule.span_le.2 ?_ (g.cells_mem_span (hf z hz))
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  aesop

theorem FSGenerates.castTarget {τ' : J' → FreeGroup α'} {f : PresMorFS ρ τ}
    (hf : FSGenerates f) (h : τ = τ') : FSGenerates (f.castTarget h) := by
  cases h
  exact hf

/-- Equation (3.3) transports Cockcroftness for arbitrary presentations. -/
theorem fsIsCockcroft_of_generates (f : PresMorFS ρ τ) (hf : FSGenerates f)
    (hρ : FSIsCockcroft ρ) : FSIsCockcroft τ := by
  intro y hy
  have hspan := hf y hy
  clear hy
  induction hspan using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨x, hx, rfl⟩ := hz
      exact f.cells_aug x (hρ x hx)
  | zero => intro j; simp
  | add x z _ _ hx hz => simp_all
  | smul a x _ hx => simp_all

/-- The terminal use of (3.3): killing the original cycle images suffices
to kill every cycle of the replacement. -/
theorem fsCells_eq_zero_of_generates_comp f (g : PresMorFS τ υ)
    (hf : FSGenerates f)
    (hcomp : ∀ x, FSIsFoxCycle ρ x → g.cells (f.cells x) = 0)
    {y} (hy : FSIsFoxCycle τ y) :
    g.cells y = 0 := by
  have hspan := hf y hy
  clear hy
  induction hspan using Submodule.span_induction with
  | mem z hz => grind
  | zero => exact g.cells_zero
  | add x z _ _ hx hz => rw [g.cells_add, hx, hz, add_zero]
  | smul a x _ hx => rw [g.cells_smul, hx, smul_zero]

/-- The fixed-core induction transports each old zero arrow through a
commuting replacement square. It does not require `P` to include in `T(P)`. -/
theorem fsCells_eq_zero_of_generates {β K β' K' : Type u}
    [DecidableEq β] [DecidableEq β']
    {σ : K → FreeGroup β} {σ' : K' → FreeGroup β'}
    eta (eta' : PresMorFS τ σ')
    (j : PresMorFS ρ τ) (Tj : PresMorFS σ σ')
    (hsq : ∀ x, Tj.cells (eta.cells x) = eta'.cells (j.cells x))
    (hzero : ∀ x, FSIsFoxCycle ρ x → j.cells x = 0)
    (hgen : FSGenerates eta)
    {y} (hy : FSIsFoxCycle σ y) :
    Tj.cells y = 0 := by
  apply fsCells_eq_zero_of_generates_comp eta Tj hgen ?_ hy
  simp_all

end

namespace PresModel

open Comb


variable {α J : Type u} (w : J → List (α × Bool))

/-! ### The attaching circle as a path -/

theorem isPath_segAt j {k} (hk : k < (w j).length) :
    IsPath (orderCx (TCirc w)).src (orderCx (TCirc w)).tgt (segAt w j k)
      (TCirc.pt w j k CPos.cor) (TCirc.pt w j (TCirc.csucc w j k) CPos.cor) := by
  rw [segAt, dif_pos hk]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem isPath_circPath j : ∀ {m}, m ≤ (w j).length →
    IsPath (orderCx (TCirc w)).src (orderCx (TCirc w)).tgt (circPath w j m)
      (TCirc.pt w j 0 CPos.cor) (TCirc.pt w j (m % (w j).length) CPos.cor) := by
  intro m
  induction m with
  | zero => tauto
  | succ m ih =>
      intro hm
      have hlt := lt_of_lt_of_le (Nat.lt_succ_self m) hm
      have hmod := Nat.mod_eq_of_lt hlt
      have hprev := ih (le_of_lt hlt)
      rw [hmod] at hprev
      exact isPath_append_iff.mpr ⟨_, hprev, isPath_segAt w j hlt⟩

/-- The attaching loop of a relator is a loop at the corner in front of its first letter. -/
theorem isPath_circLoop j :
    IsPath (orderCx (TCirc w)).src (orderCx (TCirc w)).tgt (circLoop w j)
      (TCirc.pt w j 0 CPos.cor) (TCirc.pt w j 0 CPos.cor) := by
  have h := isPath_circPath w j (le_refl (w j).length)
  rwa [Nat.mod_self] at h

/-! ### The attaching circle lies under the two-cell -/

theorem pathIn_mapPath_segAt j {k} (hk : k < (w j).length) :
    PathIn (fun x => x ≤ apexOf w j)
      (mapPath (orderCxMap (iCirc w) (iCirc_monotone w)) (segAt w j k)) := by
  have hcs : TCirc.csucc w j k < (w j).length :=
    Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le k) hk)
  rw [segAt, dif_pos hk]
  intro e he
  simp only [mapPath, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain ⟨g, hg, rfl⟩ := he
  rcases hg with rfl | rfl | rfl | rfl
  · exact ⟨iCirc_le_apexOf w CPos.cor hk, iCirc_le_apexOf w CPos.cedgL hk⟩
  · exact ⟨iCirc_le_apexOf w CPos.cmid hk, iCirc_le_apexOf w CPos.cedgL hk⟩
  · exact ⟨iCirc_le_apexOf w CPos.cmid hk, iCirc_le_apexOf w CPos.cedgR hk⟩
  · exact ⟨iCirc_le_apexOf w CPos.cor hcs, iCirc_le_apexOf w CPos.cedgR hk⟩

theorem pathIn_mapPath_circPath j : ∀ {m}, m ≤ (w j).length →
    PathIn (fun x => x ≤ apexOf w j)
      (mapPath (orderCxMap (iCirc w) (iCirc_monotone w)) (circPath w j m)) := by
  intro m
  induction m with
  | zero => intro _; exact pathIn_nil _
  | succ m ih =>
      intro hm
      have hlt := lt_of_lt_of_le (Nat.lt_succ_self m) hm
      show PathIn _ (mapPath _ (circPath w j m ++ segAt w j m))
      rw [mapPath_append]
      intro e he
      rcases List.mem_append.1 he with h | h
      · exact ih (le_of_lt hlt) e h
      · exact pathIn_mapPath_segAt w j hlt e h

/-! ### The attaching circle is carried onto the loop of its word -/

theorem mapPath_segAt j {k} (hk : k < (w j).length) :
    mapPath (orderCxMap (fun x => iRose w (aFun w x)) (iRose_aFun_monotone w)) (segAt w j k)
      = letterLoop w (w j)[k] := by
  have hp := List.getElem?_eq_getElem hk
  have hmid : iRose w (aFun w (TCirc.pt w j k CPos.cmid))
      = iRose w (Rose.mid (w j)[k].1) := by rw [aFun_pt_cmid_of_get w hp]
  have hL : iRose w (aFun w (TCirc.pt w j k CPos.cedgL))
      = iRose w (Rose.edg (w j)[k].1 (!(w j)[k].2)) := by rw [aFun_pt_cedgL_of_get w hp]
  have hR : iRose w (aFun w (TCirc.pt w j k CPos.cedgR))
      = iRose w (Rose.edg (w j)[k].1 (w j)[k].2) := by rw [aFun_pt_cedgR_of_get w hp]
  rw [segAt, dif_pos hk]
  show [ordPos ((iRose_aFun_monotone w) (TCirc.cor_le_cedgL w hk)),
      ordNeg ((iRose_aFun_monotone w) (TCirc.cmid_le_cedgL w hk)),
      ordPos ((iRose_aFun_monotone w) (TCirc.cmid_le_cedgR w hk)),
      ordNeg ((iRose_aFun_monotone w) (TCirc.cor_csucc_le_cedgR w hk))]
    = letterLoop w (w j)[k]
  rcases hpair : (w j)[k] with ⟨i, b⟩
  rw [hpair] at hmid hL hR
  cases b <;> aesop

theorem mapPath_circPath j : ∀ {m}, m ≤ (w j).length →
    mapPath (orderCxMap (fun x => iRose w (aFun w x)) (iRose_aFun_monotone w)) (circPath w j m)
      = wordLoop w ((w j).take m) := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
      intro hm
      have hlt := lt_of_lt_of_le (Nat.lt_succ_self m) hm
      have hsplit : (w j).take (m + 1) = (w j).take m ++ [(w j)[m]] := by simp
      show mapPath _ (circPath w j m ++ segAt w j m) = _
      rw [mapPath_append, ih (le_of_lt hlt), mapPath_segAt w j hlt, hsplit, wordLoop_append]
      congr 1
      simp [wordLoop]

/-! ### The loop of a relator word is null-homotopic in the model -/

theorem htpy_wordLoop_nil j :
    Htpy (orderCx (PresPos w)) (ptBase w) (ptBase w) (wordLoop w (w j)) [] := by
  by_cases h0 : 0 < (w j).length
  case neg =>
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0)]
    exact Htpy.refl _
  case pos =>
  set u := TCirc.pt w j 0 CPos.cor with hu
  have hloop :=
    isPath_circLoop w j
  have hfg := iCirc_le_iRose_aFun w
  -- the image of the attaching circle in the base copy is the loop of the word
  have himg : mapPath (orderCxMap (fun x => iRose w (aFun w x)) (iRose_aFun_monotone w))
      (circLoop w j) = wordLoop w (w j) := by
    have h := mapPath_circPath w j (le_refl (w j).length)
    rwa [List.take_length] at h
  -- the attaching circle itself dies under the cone point of the two-cell
  have hcone :=
    htpy_nil_of_pathIn_le (apexOf w j) (iCirc_le_apexOf w CPos.cor h0)
      (isPath_mapPath (orderCxMap (iCirc w) (iCirc_monotone w)) hloop)
      (pathIn_mapPath_circPath w j (le_refl (w j).length))
  -- the naturality homotopy relates the two images
  have hnat := htpy_loop_mapPath_le (iCirc_monotone w) (iRose_aFun_monotone w) hfg hloop
  rw [himg] at hnat
  have h1 :=
    hcone.congr_append (isPath_ordNeg (hfg u)) (isPath_ordPos (hfg u))
  have h2 := htpy_ordNeg_ordPos (hfg u)
  refine hnat.trans (h1.trans ?_)
  simpa using h2

/-! ### The comparison homomorphism -/

/-- The class of the loop of a word. -/
def wordClass (l : List (α × Bool)) : Pi1 (orderCx (PresPos w)) (ptBase w) :=
  Pi1.mk ⟨wordLoop w l, isPath_wordLoop w l⟩

/-- The class of the loop of a generator. -/
def genClass (i : α) : Pi1 (orderCx (PresPos w)) (ptBase w) :=
  Pi1.mk ⟨genLoop w i, isPath_genLoop w i⟩

theorem wordClass_append l l' :
    wordClass w (l ++ l') = wordClass w l * wordClass w l' := by
  refine Quotient.sound ?_
  show Htpy (orderCx (PresPos w)) (ptBase w) (ptBase w) (wordLoop w (l ++ l'))
    (wordLoop w l ++ wordLoop w l')
  rw [wordLoop_append]
  exact Htpy.refl _

theorem wordClass_single_true i : wordClass w [(i, true)] = genClass w i := rfl

theorem wordClass_single_false i : wordClass w [(i, false)] = (genClass w i)⁻¹ := rfl

/-- The homomorphism of the free group into the fundamental group of the model. -/
def alphaFree : FreeGroup α →* Pi1 (orderCx (PresPos w)) (ptBase w) :=
  FreeGroup.lift (genClass w)

theorem alphaFree_of i : alphaFree w (FreeGroup.of i) = genClass w i := by
  simp [alphaFree]

theorem alphaFree_mk l : alphaFree w (FreeGroup.mk l) = wordClass w l := by
  induction l with
  | nil => rfl
  | cons eb l ih =>
      obtain ⟨i, b⟩ := eb
      have hsplit : ((i, b) :: l) = [(i, b)] ++ l := rfl
      rw [hsplit, ← FreeGroup.mul_mk, map_mul, ih, wordClass_append]
      congr 1
      cases b <;> rfl

/-- **The relators die in the model.** -/
theorem alphaFree_relator j : alphaFree w (FreeGroup.mk (w j)) = 1 := by
  rw [alphaFree_mk]
  exact Quotient.sound (htpy_wordLoop_nil w j)

/-! ### The model of a presentation -/

/-- A word representing each relator of the presentation `ρ`. -/
def presWords (ρ : J → FreeGroup α) : J → List (α × Bool) := fun j => Quot.out (ρ j)

theorem mk_presWords (ρ : J → FreeGroup α) j :
    FreeGroup.mk (presWords ρ j) = ρ j := Quot.out_eq _

open Comb


variable {α J : Type u} (w : J → List (α × Bool)) {G : Type v} [Group G] (gen : α → G)

/-! ### The values of letters and words -/

/-- The value of a letter. -/
def letterVal (p : α × Bool) : G := if p.2 then gen p.1 else (gen p.1)⁻¹

/-- The value of a word. -/
def wordVal (l : List (α × Bool)) : G := FreeGroup.lift gen (FreeGroup.mk l)

@[simp] theorem wordVal_nil : wordVal (gen := gen) [] = 1 := by
  simp [wordVal]

theorem wordVal_append l l' :
    wordVal gen (l ++ l') = wordVal gen l * wordVal gen l' := by simp [wordVal]

theorem wordVal_single p : wordVal gen [p] = letterVal gen p := by simp [wordVal, letterVal, FreeGroup.lift_mk]

/-! ### The cocycle of the rose -/

/-- The cocycle of the subdivided rose: the generator is read off the second half of its loop. -/
def roseVal : Rose α → Rose α → G
  | Rose.base, Rose.edg i b => if b then (gen i)⁻¹ else 1
  | _, _ => 1

@[simp] theorem roseVal_base_edg i b :
    roseVal gen Rose.base (Rose.edg i b) = if b then (gen i)⁻¹ else 1 := rfl

@[simp] theorem roseVal_mid_edg i i' b :
    roseVal gen (Rose.mid i) (Rose.edg i' b) = 1 := rfl

@[simp] theorem roseVal_self x : roseVal gen x x = 1 := by
  cases x <;> rfl

/-- The cocycle of the rose. -/
def roseCoc : OrdCocycle (Rose α) G where
  val := roseVal gen
  comp := by
    intro a b c hab hbc
    cases b with
    | base =>
        cases a with
        | base => rw [roseVal_self, one_mul]
        | mid i => exact hab.elim
        | edg i b => exact hab.elim
    | mid i =>
        cases a with
        | base => exact hab.elim
        | mid i' =>
            have hii : i' = i := hab
            subst hii
            rw [roseVal_self, one_mul]
        | edg i' b => exact hab.elim
    | edg i bb =>
        cases c with
        | base => exact hbc.elim
        | mid i' => exact hbc.elim
        | edg i' b' =>
            obtain ⟨hi, hb⟩ := hbc
            subst hi
            subst hb
            rw [roseVal_self, mul_one]

/-- The cocycle of the mapping cylinder: the cocycle of the rose read through the retraction. -/
def cylCoc : OrdCocycle (CylBase w) G :=
  (roseCoc gen).comap (cylRetr (aHom w)) (cylRetr_monotone (aHom w))

/-! ### The trivialisation over a two-cell -/

/-- The prefix product of the first `k` letters of the relator `j`. -/
def prefixVal (j : J) (k : ℕ) : G := wordVal gen ((w j).take k)

@[simp] theorem prefixVal_zero j : prefixVal w gen j 0 = 1 := by
  simp [prefixVal]

theorem prefixVal_succ j {k} (hk : k < (w j).length) :
    prefixVal w gen j (k + 1) = prefixVal w gen j k * letterVal gen (w j)[k] := by
  have hsplit : (w j).take (k + 1) = (w j).take k ++ [(w j)[k]] := by simp
  rw [prefixVal, prefixVal, hsplit, wordVal_append, wordVal_single]

/-- The value of the trivialisation at a point of a circle. -/
def trivVal (j : J) (k : ℕ) (t : CPos) : G :=
  match t with
  | CPos.cor => (prefixVal w gen j k)⁻¹
  | _ => (roseVal gen Rose.base (aFun w (j, k, CPos.cedgL)))⁻¹ * (prefixVal w gen j k)⁻¹

/-- The trivialisation of the cocycle under the cone point of the relator `j`. -/
def trivFun (_j : J) : CylBase w → G :=
  Sum.elim (fun _ => 1) (fun x => trivVal w gen x.1 x.2.1 x.2.2)

/-- The prefix product at the cyclic successor of a position: the relator word closes up
because it evaluates to `1`. -/
theorem prefixVal_csucc (hrel : ∀ j, wordVal gen (w j) = 1) j {k}
    (hk : k < (w j).length) :
    prefixVal w gen j (TCirc.csucc w j k) = prefixVal w gen j (k + 1) := by
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk) with hlt | heq
  · rw [TCirc.csucc, Nat.mod_eq_of_lt hlt]
  · have hlen : (w j).length = k + 1 := heq.symm
    have h0 : TCirc.csucc w j k = 0 := by rw [TCirc.csucc, hlen, Nat.mod_self]
    rw [h0, prefixVal_zero, prefixVal, ← hlen, List.take_length, hrel j]

/-- **The trivialisation is parallel for the cocycle**: this is the cocycle identity for a
comparability of the attaching circle and the cone point over it. -/
theorem trivVal_step (hrel : ∀ j, wordVal gen (w j) = 1) {x y} (h : x ≤ y) :
    roseVal gen (aFun w x) (aFun w y) * trivVal w gen y.1 y.2.1 y.2.2
      = trivVal w gen x.1 x.2.1 x.2.2 := by
  rcases h with rfl | hlt
  · rw [roseVal_self, one_mul]
  obtain ⟨j, k, t⟩ := x
  obtain ⟨j', k', t'⟩ := y
  obtain ⟨hj, hk', hcase⟩ := hlt
  subst hj
  obtain ⟨p, hp⟩ := exists_get_of_lt w hk'
  have hL := aFun_cedgL_of_get w hp
  have hR := aFun_cedgR_of_get w hp
  have hM := aFun_cmid_of_get w hp
  rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · -- corner ≤ left half
    show roseVal gen Rose.base (aFun w (j, k, CPos.cedgL))
        * ((roseVal gen Rose.base (aFun w (j, k, CPos.cedgL)))⁻¹
          * (prefixVal w gen j k)⁻¹) = (prefixVal w gen j k)⁻¹
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  · aesop
  · aesop
  · -- the corner in front of the next letter ≤ right half: here the letter is read
    show roseVal gen Rose.base (aFun w (j, k', CPos.cedgR))
        * ((roseVal gen Rose.base (aFun w (j, k', CPos.cedgL)))⁻¹
          * (prefixVal w gen j k')⁻¹) = (prefixVal w gen j (TCirc.csucc w j k'))⁻¹
    rw [prefixVal_csucc w gen hrel j hk', prefixVal_succ w gen j hk', hL, hR,
      roseVal_base_edg, roseVal_base_edg]
    have hpk : (w j)[k'] = p := by simp_all
    rw [hpk, letterVal]
    cases hp2 : p.2 with
    | true => simp [mul_inv_rev]
    | false => simp [mul_inv_rev]

/-- **The cocycle of the model.**  The hypothesis is that every relator word evaluates to `1`,
which is what makes the trivialisation over a two-cell consistent. -/
def presCoc (hrel : ∀ j, wordVal gen (w j) = 1) : OrdCocycle (PresPos w) G :=
  (cylCoc w gen).coneAdj (trivFun w gen) (by
    intro t p q hpq hq
    obtain ⟨r, hr, hqr⟩ := hq
    obtain ⟨k0, t0, hk0, rfl⟩ := hr
    -- the elements under a cone point are the points of its circle
    cases q with
    | inl y => exact hqr.elim
    | inr y =>
        cases p with
        | inl x => exact hpq.elim
        | inr x => exact trivVal_step w gen hrel hpq)

/-! ### The reading homomorphism -/

/-- **The reading homomorphism** of the model: the monodromy of the cocycle. -/
def reading (hrel : ∀ j, wordVal gen (w j) = 1) :
    Pi1 (orderCx (PresPos w)) (ptBase w) →* G :=
  (presCoc w gen hrel).monodromy (ptBase w)

/-- **The reading homomorphism reads the generators.** -/
theorem reading_genClass hrel i :
    reading w gen hrel (genClass w i) = gen i := by
  show roseVal gen Rose.base (Rose.edg i false) *
      ((roseVal gen (Rose.mid i) (Rose.edg i false))⁻¹ *
        (roseVal gen (Rose.mid i) (Rose.edg i true) *
          ((roseVal gen Rose.base (Rose.edg i true))⁻¹ * 1))) = gen i
  simp

/-! ### Injectivity of the comparison -/

end PresModel

namespace PresModel

open Comb


variable {α J : Type u} (ρ : J → FreeGroup α) (w : J → List (α × Bool))
  (hw : ∀ j, FreeGroup.mk (w j) = ρ j)

include hw

/-- **The marked comparison homomorphism** of the presentation `ρ` with the model built on the
prescribed relator words `w`. -/
def alphaHomW : PresGroup ρ →* Pi1 (orderCx (PresPos w)) (ptBase w) :=
  QuotientGroup.lift _ (alphaFree w) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    have h := alphaFree_relator w j
    rwa [hw j] at h)

@[simp] theorem alphaHomW_mk x :
    alphaHomW ρ w hw (QuotientGroup.mk x) = alphaFree w x := rfl

theorem alphaHomW_gen i :
    alphaHomW ρ w hw (QuotientGroup.mk (FreeGroup.of i)) = genClass w i := by
  rw [alphaHomW_mk, alphaFree_of]

/-- The reading homomorphism of the model with values in the presentation group. -/
def readingPresW : Pi1 (orderCx (PresPos w)) (ptBase w) →* PresGroup ρ :=
  reading w (fun i => QuotientGroup.mk (FreeGroup.of i)) (by
    intro j
    have hlift : (FreeGroup.lift fun i => (QuotientGroup.mk (FreeGroup.of i) : PresGroup ρ))
        = QuotientGroup.mk' (relSub ρ) := by
      refine FreeGroup.ext_hom _ _ fun i => ?_
      simp
    show FreeGroup.lift _ (FreeGroup.mk (w j)) = 1
    rw [hlift, hw j]
    exact (QuotientGroup.eq_one_iff _).2
      (Subgroup.subset_normalClosure (Set.mem_range.2 ⟨j, rfl⟩)))

theorem readingPresW_alphaHomW x :
    readingPresW ρ w hw (alphaHomW ρ w hw x) = x := by
  induction x using QuotientGroup.induction_on with
  | _ y =>
      have key : ((readingPresW ρ w hw).comp (alphaHomW ρ w hw)).comp
          (QuotientGroup.mk' (relSub ρ)) = QuotientGroup.mk' (relSub ρ) := by
        refine FreeGroup.ext_hom _ _ fun i => ?_
        show readingPresW ρ w hw (alphaHomW ρ w hw (QuotientGroup.mk (FreeGroup.of i)))
          = QuotientGroup.mk (FreeGroup.of i)
        rw [alphaHomW_gen]
        exact reading_genClass _ _ _ i
      exact DFunLike.congr_fun key y

/-- **The presentation group embeds into the fundamental group of the model built on the
prescribed relator words.** -/
theorem alphaHomW_injective : Function.Injective (alphaHomW ρ w hw) :=
  Function.LeftInverse.injective (readingPresW_alphaHomW ρ w hw)

end PresModel

section
variable {α J : Type*} [DecidableEq α] (ρ : J → FreeGroup α)
  (Nt : Subgroup (FreeGroup α)) [Nt.Normal] (hR : relSub ρ ≤ Nt)
include hR in
theorem fs_bdry2_ringEquivPres
    (c : J →₀ MonoidAlgebra ℤ (PresGroup ρ ⧸ presSub ρ Nt)) i :
    coverSecondBoundary Nt ρ (c.mapRange (ringEquivPres ρ Nt hR) (map_zero _)) i =
      ringEquivPres ρ Nt hR
        (boundaryMap (foxMatrixPres ρ) (foxMatrixPres_col_finite ρ) (presSub ρ Nt) c i) := by
  rw [coverSecondBoundary, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (fun j =>
      zero_smul (CoverRing Nt) (coverFoxGradient Nt (ρ j)))]
  rw [boundaryMap_apply_coord, map_sum, Finsupp.sum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  change (∑ j ∈ c.support,
      ringEquivPres ρ Nt hR (c j) * proj Nt (fox i (ρ j))) = _
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_mul]
  congr 1
  exact (ringEquivPres_quot ρ Nt hR (fox i (ρ j))).symm

include hR in
theorem fs_liftsMod_of_foxSatMod p
    (h : ∀ v,
      FoxSatMod p (foxMatrixPres ρ) v (presSub ρ Nt)) :
    LiftsMod (coverSecondBoundary Nt ρ).toAddMonoidHom p := by
  let E := ringEquivPres ρ Nt hR
  apply liftsMod_of_addEquiv
    (boundaryMap (foxMatrixPres ρ) (foxMatrixPres_col_finite ρ) (presSub ρ Nt))
    (coverSecondBoundary Nt ρ).toAddMonoidHom
    (Finsupp.mapRange.addEquiv E.toAddEquiv) (Finsupp.mapRange.addEquiv E.toAddEquiv)
    ?_ p (liftsMod_of_foxSatMod (foxMatrixPres ρ) (foxMatrixPres_col_finite ρ)
      (presSub ρ Nt) p h)
  intro c
  apply Finsupp.ext
  intro i
  exact fs_bdry2_ringEquivPres ρ Nt hR c i

include hR in
theorem fs_injective_boundary_of_foxSat
    (h : ∀ v,
      FoxSat (foxMatrixPres ρ) v (presSub ρ Nt)) :
    Function.Injective (coverSecondBoundary Nt ρ) := by
  let E := ringEquivPres ρ Nt hR
  let EC := Finsupp.mapRange.addEquiv (ι := J) E.toAddEquiv
  let ED := Finsupp.mapRange.addEquiv (ι := α) E.toAddEquiv
  have hcomm : ∀ c, coverSecondBoundary Nt ρ (EC c) =
      ED (boundaryMap (foxMatrixPres ρ) (foxMatrixPres_col_finite ρ) (presSub ρ Nt) c) := by
    intro c
    apply Finsupp.ext
    intro i
    exact fs_bdry2_ringEquivPres ρ Nt hR c i
  have hinj := (forall_foxSat_iff_injective (foxMatrixPres ρ)
    (foxMatrixPres_col_finite ρ) (presSub ρ Nt)).mp h
  intro c d he
  obtain ⟨x, rfl⟩ := EC.surjective c
  obtain ⟨y, rfl⟩ := EC.surjective d
  apply congrArg EC
  apply hinj
  simp_all

include hR in
theorem fs_hkey_presSub
    (hmod : ∀ p, p.Prime → ∀ v,
      FoxSatMod p (foxMatrixPres ρ) v (presSub ρ Nt)) (hρ : ∀ j, ρ j ∈ Nt) :
    ∀ g ∈ presSub ρ Nt, ∀ n, n ≠ 0 →
      g ^ n ∈ ⁅presSub ρ Nt, presSub ρ Nt⁆ → g ∈ ⁅presSub ρ Nt, presSub ρ Nt⁆ := by
  have hlift :=
    fun p hp => fs_liftsMod_of_foxSatMod ρ Nt hR p (hmod p hp)
  rintro _ ⟨w, hw, rfl⟩ n hn hpow
  have hcommmap : ⁅presSub ρ Nt, presSub ρ Nt⁆ =
      ⁅Nt, Nt⁆.map (QuotientGroup.mk' (relSub ρ)) := by
    rw [presSub, ← Subgroup.map_commutator]
  have hcomap : w ^ n ∈ Subgroup.normalClosure (Set.range ρ) ⊔ ⁅Nt, Nt⁆ := by
    have hmem : (QuotientGroup.mk' (relSub ρ)) (w ^ n) ∈
        ⁅Nt, Nt⁆.map (QuotientGroup.mk' (relSub ρ)) := by
      rw [← hcommmap, map_pow]
      exact hpow
    have hh : w ^ n ∈ ⁅Nt, Nt⁆ ⊔ (QuotientGroup.mk' (relSub ρ)).ker := by
      rw [← Subgroup.comap_map_eq]
      exact hmem
    rw [QuotientGroup.ker_mk', relSub, sup_comm] at hh
    exact hh
  have hw' := fs_mem_relComm_of_pow_mem Nt ρ hρ hlift hw hn hcomap
  have hh : w ∈ ⁅Nt, Nt⁆ ⊔ (QuotientGroup.mk' (relSub ρ)).ker := by
    rw [QuotientGroup.ker_mk', relSub, sup_comm]
    exact hw'
  rw [← Subgroup.comap_map_eq] at hh
  rw [hcommmap]
  exact hh

/-- The required torsion-freeness follows from all prime cycle tests for an arbitrary
presentation. Neither the generator set nor the relator set is assumed finite. -/
theorem fs_isMulTorsionFree_of_foxSatMod_pres (N : Subgroup (PresGroup ρ)) [N.Normal]
    (hmod : ∀ p, p.Prime → ∀ v,
      FoxSatMod p (foxMatrixPres ρ) v N) :
    IsMulTorsionFree (N.map (QuotientGroup.mk' ⁅N, N⁆)) := by
  let Nt := N.comap (QuotientGroup.mk' (relSub ρ))
  have hR : relSub ρ ≤ Nt := by
    intro r hr
    change (QuotientGroup.mk' (relSub ρ)) r ∈ N
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff r).mpr hr]
    exact N.one_mem
  have hNeq : presSub ρ Nt = N :=
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) N
  have hρ : ∀ j, ρ j ∈ Nt := fun j =>
    hR (Subgroup.subset_normalClosure (Set.mem_range_self j))
  have hm : ∀ p, p.Prime → ∀ v,
      FoxSatMod p (foxMatrixPres ρ) v (presSub ρ Nt) := by
    rw [hNeq]
    exact hmod
  have hk := fs_hkey_presSub ρ Nt hR hm hρ
  apply isMulTorsionFree_map_commutator_of_pow N
  rwa [hNeq] at hk

section Compactness


/-- The algebraic necessity conclusion for an arbitrary presentation, with the homological
torsion-freeness input discharged by the finitely supported Hurewicz calculation. -/
theorem fs_exists_perfect_normal_of_cellChains
    {α J : Type u} [DecidableEq α] (ρ : J → FreeGroup α)
    (hchains : HasCellChainsLift (foxMatrixPres ρ)) :
    ∃ N, N.Normal ∧
      (∀ p, p.Prime → ∀ v,
        FoxSatMod p (foxMatrixPres ρ) v N) ∧
      (∀ v, FoxSat (foxMatrixPres ρ) v N) ∧
      ⁅N, N⁆ = N :=
  exists_perfect_normal_foxSatMod_of_finite_columns (foxMatrixPres ρ) hchains
    (foxMatrixPres_col_finite ρ) (fun N _ h => fs_isMulTorsionFree_of_foxSatMod_pres ρ N h)

end Compactness
end

section
variable {H : Type u} {G : Type v} [Group H] [Group G]
  {J : Type w} [Fintype J] {I : Type x}
theorem principal_cycles_baseChange (f : H →* G) (hf : Function.Injective f)
    (A : I → J → MonoidAlgebra ℤ H) (c : J → MonoidAlgebra ℤ H)
    (hgen : ∀ y : J → MonoidAlgebra ℤ H,
      (∀ i, ∑ j, y j * A i j = 0) →
        ∃ r : MonoidAlgebra ℤ H, ∀ j, y j = r * c j)
    (v : J → MonoidAlgebra ℤ G)
    (hv : ∀ i, ∑ j, v j * MonoidAlgebra.mapDomainRingHom ℤ f (A i j) = 0) :
    ∃ r : MonoidAlgebra ℤ G,
      ∀ j, v j = r * MonoidAlgebra.mapDomainRingHom ℤ f (c j) := by
  classical
  let e := MonoidHom.ofInjective hf
  let er :=
    MonoidAlgebra.mapDomainRingHom ℤ e.toMonoidHom
  let eri :=
    MonoidAlgebra.mapDomainRingHom ℤ e.symm.toMonoidHom
  have hinc (z : MonoidAlgebra ℤ H) :
      subRingHom f.range (er z) = MonoidAlgebra.mapDomainRingHom ℤ f z := by
    show MonoidAlgebra.mapDomain f.range.subtype (MonoidAlgebra.mapDomain e.toMonoidHom z) =
      MonoidAlgebra.mapDomain f z
    rw [← MonoidAlgebra.mapDomain_comp]
    rfl
  have her_inj : Function.Injective er := MonoidAlgebra.mapDomain_injective e.injective
  have her_eri (z : MonoidAlgebra ℤ f.range) : er (eri z) = z := by
    show MonoidAlgebra.mapDomain e.toMonoidHom
      (MonoidAlgebra.mapDomain e.symm.toMonoidHom z) = z
    rw [← MonoidAlgebra.mapDomain_comp]
    have he : (e.toMonoidHom : H → f.range) ∘
        (e.symm.toMonoidHom : f.range → H) = id := by
      funext g
      exact e.apply_symm_apply g
    rw [he, MonoidAlgebra.mapDomain_id]
  let Ar : I → J → MonoidAlgebra ℤ f.range := fun i j => er (A i j)
  have hvr : ∀ i, ∑ j, v j * subRingHom f.range (Ar i j) = 0 := by aesop
  have hspan := cycle_mem_span_subgroup_cycles f.range Ar v hvr
  refine Submodule.span_induction
    (p := fun z _ => ∃ r : MonoidAlgebra ℤ G,
      ∀ j, z j = r * MonoidAlgebra.mapDomainRingHom ℤ f (c j))
    ?_ ?_ ?_ ?_ hspan
  · rintro z ⟨y, hy, rfl⟩
    have hy' : ∀ i, ∑ j, eri (y j) * A i j = 0 := by
      intro i
      apply her_inj
      rw [map_sum, map_zero, ← hy i]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, her_eri]
    obtain ⟨r, hr⟩ := hgen (fun j => eri (y j)) hy'
    refine ⟨MonoidAlgebra.mapDomainRingHom ℤ f r, fun j => ?_⟩
    calc
      subRingHom f.range (y j) = MonoidAlgebra.mapDomainRingHom ℤ f (eri (y j)) := by
        rw [← hinc, her_eri]
      _ = MonoidAlgebra.mapDomainRingHom ℤ f (r * c j) :=
        congrArg (MonoidAlgebra.mapDomainRingHom ℤ f) (hr j)
      _ = MonoidAlgebra.mapDomainRingHom ℤ f r *
          MonoidAlgebra.mapDomainRingHom ℤ f (c j) := map_mul _ _ _
  · refine ⟨0, fun j => ?_⟩
    simp
  · rintro a b _ _ ⟨r, hr⟩ ⟨s, hs⟩
    refine ⟨r + s, fun j => ?_⟩
    change a j + b j = (r + s) * MonoidAlgebra.mapDomainRingHom ℤ f (c j)
    rw [hr j, hs j, add_mul]
  · rintro a z _ ⟨r, hr⟩
    refine ⟨a * r, fun j => ?_⟩
    change a * z j = (a * r) * MonoidAlgebra.mapDomainRingHom ℤ f (c j)
    rw [hr j, mul_assoc]
end

namespace Comb
namespace SpanningTree


variable {K : Complex2.{u}} (T : SpanningTree K)

/-! ### The word spelled by an edge path -/

/-- The edges of `K` outside the spanning tree: the generators of the presentation. -/
abbrev NonTree (T : SpanningTree K) : Type u := {e : K.E // ¬ T.isTree e}

open Classical in
/-- The letter contributed by an oriented edge: nothing for a tree edge, the generator (or its
inverse) for an edge outside the tree. -/
def germWord (g : K.E × Bool) : FreeGroup (NonTree T) :=
  if h : T.isTree g.1 then 1 else
    if g.2 then FreeGroup.of (⟨g.1, h⟩ : NonTree T) else (FreeGroup.of (⟨g.1, h⟩ : NonTree T))⁻¹

/-- The word in the non-tree edges spelled by an edge path. -/
def pathWord (l : List (K.E × Bool)) : FreeGroup (NonTree T) :=
  (l.map (germWord T)).prod

/-- The relator of a two-cell: the word spelled by its attaching path. -/
def treeRel (f : K.F) : FreeGroup (NonTree T) := pathWord T (K.att f)

@[simp] theorem pathWord_nil : pathWord T [] = 1 := rfl

theorem pathWord_cons g l :
    pathWord T (g :: l) = germWord T g * pathWord T l := by
  simp [pathWord]

theorem pathWord_append l l' :
    pathWord T (l ++ l') = pathWord T l * pathWord T l' := by
  simp [pathWord, List.prod_append]

theorem germWord_revGerm g :
    germWord T (revGerm g) = (germWord T g)⁻¹ := by
  obtain ⟨e, b⟩ := g
  by_cases h : T.isTree e
  · simp [germWord, revGerm, h]
  · cases b <;> simp [germWord, revGerm, h]

theorem pathWord_revPath l :
    pathWord T (revPath l) = (pathWord T l)⁻¹ := by
  induction l with
  | nil => simp [revPath]
  | cons g l ih => simp_all [revPath_cons, germWord_revGerm, pathWord]

theorem germWord_of_isTree {g} (h : T.isTree g.1) : germWord T g = 1 := by simp_all [germWord]

theorem pathWord_eq_one_of_tree {l} (hl : ∀ g ∈ l, T.isTree g.1) :
    pathWord T l = 1 := by
  induction l with
  | nil => simp
  | cons g l ih => simp_all [pathWord_cons, germWord_of_isTree]

/-- Tree paths spell the empty word. -/
@[simp] theorem pathWord_treePath a : pathWord T (T.treePath a) = 1 :=
  pathWord_eq_one_of_tree T (fun _ hg => T.isTree_of_mem_treePath a hg)

/-! ### From edge loops to the presented group -/

/-- The class of the word spelled by an edge path, in the presented group. -/
def wordClass (l : List (K.E × Bool)) : PresGroup (treeRel T) :=
  QuotientGroup.mk (pathWord T l)

theorem wordClass_append l l' :
    wordClass T (l ++ l') = wordClass T l * wordClass T l' := by
  unfold wordClass
  rw [pathWord_append, QuotientGroup.mk_mul]

theorem wordClass_att f : wordClass T (K.att f) = 1 := by
  rw [show wordClass T (K.att f) = QuotientGroup.mk (treeRel T f) from rfl,
    QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure ⟨f, rfl⟩

theorem wordClass_cancels {l l'} (h : Cancels K l l') :
    wordClass T l = wordClass T l' := by
  rcases h with ⟨p, q, g, hl, hl'⟩ | ⟨p, q, f, hl, hl'⟩
  · subst hl; subst hl'
    rw [wordClass_append, wordClass_append]
    congr 1
    show QuotientGroup.mk (pathWord T (g :: revGerm g :: q)) = QuotientGroup.mk (pathWord T q)
    rw [pathWord_cons, pathWord_cons, germWord_revGerm]
    group
  · simp_all [wordClass_append, wordClass_att]

theorem wordClass_htpy {a b} {l l'} (h : Htpy K a b l l') :
    wordClass T l = wordClass T l' := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
      rcases hstep with hs | hs
      · exact ih.trans (wordClass_cancels T hs.2.2)
      · exact ih.trans (wordClass_cancels T hs.2.2).symm

/-- The homomorphism `π₁(K) → ⟨E ∖ T | r⟩` reading off the word spelled by an edge loop. -/
def pi1ToPres : Pi1 K T.root →* PresGroup (treeRel T) where
  toFun := Quotient.lift (fun p => wordClass T p.1) (fun _ _ h => wordClass_htpy T h)
  map_one' := rfl
  map_mul' := by
    rintro ⟨p⟩ ⟨q⟩
    exact wordClass_append T p.1 q.1


/-! ### From the presented group to edge loops -/

/-- The loop obtained from a path by prefixing and suffixing tree paths. -/
def conjPath (l : List (K.E × Bool)) (a b : K.V) : List (K.E × Bool) :=
  T.treePath a ++ l ++ revPath (T.treePath b)

theorem conjPath_isLoop {l} {a b}
    (hl : IsPath K.src K.tgt l a b) :
    IsPath K.src K.tgt (conjPath T l a b) T.root T.root :=
  isPath_append_iff.mpr ⟨b, isPath_append_iff.mpr ⟨a, T.treePath_isPath a, hl⟩,
    isPath_revPath (T.treePath_isPath b)⟩

/-- The class in `π₁(K, root)` of a path, conjugated into a loop by the tree paths. -/
def loopOf {l} {a b}
    (hl : IsPath K.src K.tgt l a b) : Pi1 K T.root :=
  Pi1.mk ⟨conjPath T l a b, conjPath_isLoop T hl⟩

@[simp] theorem loopOf_nil a :
    loopOf T (l := []) (a := a) (b := a) rfl = 1 := by
  refine Quotient.sound ?_
  show Htpy K T.root T.root (conjPath T [] a a) []
  simpa [conjPath] using htpy_append_revPath (T.treePath_isPath a)

/-- Concatenation of paths corresponds to multiplication of their classes. -/
theorem loopOf_mul {p q : List (K.E × Bool)} {a m b : K.V}
    (hp : IsPath K.src K.tgt p a m) (hq : IsPath K.src K.tgt q m b) :
    loopOf T hp * loopOf T hq = loopOf T (hp.append hq) := by
  refine Quotient.sound ?_
  have hcancel :=
    htpy_revPath_append (T.treePath_isPath m)
  have hleft :=
    isPath_append_iff.mpr ⟨a, T.treePath_isPath a, hp⟩
  have hright :=
    isPath_append_iff.mpr ⟨b, hq, isPath_revPath (T.treePath_isPath b)⟩
  have hmain := hcancel.congr_append hleft hright
  have hrw₁ : (T.treePath a ++ p) ++ (revPath (T.treePath m) ++ T.treePath m) ++
      (q ++ revPath (T.treePath b)) = conjPath T p a m ++ conjPath T q m b := by
    simp [conjPath, List.append_assoc]
  have hrw₂ : (T.treePath a ++ p) ++ ([] : List (K.E × Bool)) ++
      (q ++ revPath (T.treePath b)) = conjPath T (p ++ q) a b := by
    simp [conjPath, List.append_assoc]
  aesop

/-- Reversing a path inverts its class. -/
theorem loopOf_rev {l : List (K.E × Bool)} {a b : K.V} (hl : IsPath K.src K.tgt l a b) :
    loopOf T (isPath_revPath hl) = (loopOf T hl)⁻¹ := by
  refine Quotient.sound ?_
  show Htpy K T.root T.root (conjPath T (revPath l) b a) (revPath (conjPath T l a b))
  have hrw : revPath (conjPath T l a b) = conjPath T (revPath l) b a := by
    simp [conjPath, revPath_append, List.append_assoc, revPath_revPath]
  rw [hrw]
  exact Htpy.refl _

/-- `loopOf` depends only on the path and its endpoints. -/
theorem loopOf_eq {l l' : List (K.E × Bool)} {a b a' b' : K.V}
    (hl : IsPath K.src K.tgt l a b) (hl' : IsPath K.src K.tgt l' a' b')
    (hll : l = l') (ha : a = a') (hb : b = b') : loopOf T hl = loopOf T hl' := by simp_all

/-- The loop of a single non-tree edge: the generator of the presentation. -/
def genLoop (e : NonTree T) : Pi1 K T.root :=
  loopOf T (isPath_single ((e : K.E), true))

/-- The homomorphism from the free group on the non-tree edges to `π₁(K)`. -/
def freeToPi1 : FreeGroup (NonTree T) →* Pi1 K T.root :=
  FreeGroup.lift (genLoop T)

@[simp] theorem freeToPi1_of e :
    freeToPi1 T (FreeGroup.of e) = genLoop T e := by
  simp [freeToPi1]

/-- A tree edge, traversed from the vertex towards the root, gives the trivial class. -/
theorem loopOf_up {a} ha :
    loopOf T (isPath_single (T.up a ha)) = 1 := by
  set u := T.up a ha with hu
  set m := T.parent a ha with hm
  have hsrc := T.up_src a ha
  have htgt : germTgt K.src K.tgt u = m := rfl
  have hpar : T.treePath a = T.treePath m ++ [revGerm u] := T.treePath_of_ne ha
  refine Quotient.sound ?_
  show Htpy K T.root T.root
    (conjPath T [u] (germSrc K.src K.tgt u) (germTgt K.src K.tgt u)) []
  have hrw : conjPath T [u] (germSrc K.src K.tgt u) (germTgt K.src K.tgt u) =
      (T.treePath m ++ [revGerm u, u]) ++ revPath (T.treePath m) := by
    rw [conjPath, hsrc, htgt, hpar]
    simp
  rw [hrw]
  have hpath : IsPath K.src K.tgt [revGerm u, u] m m := by simp_all
  have hstep : Htpy K m m [revGerm u, u] [] := by
    refine Htpy.of_step ⟨hpath, rfl, Or.inl ⟨[], [], revGerm u, ?_, rfl⟩⟩
    simp
  have hbig := hstep.congr_append (T.treePath_isPath m) (isPath_revPath (T.treePath_isPath m))
  refine hbig.trans ?_
  simpa using htpy_append_revPath (T.treePath_isPath m)

/-- A tree edge, traversed in either direction, gives the trivial class. -/
theorem loopOf_single_eq_one_of_isTree {g : K.E × Bool} (hg : T.isTree g.1) :
    loopOf T (isPath_single g) = 1 := by
  obtain ⟨a, ha, hae⟩ := (T.isTree_iff g.1).1 hg
  by_cases hb : g.2 = (T.up a ha).2
  · have hgeq := Prod.ext hae.symm hb
    subst hgeq
    exact loopOf_up T ha
  · have hgeq : g = revGerm (T.up a ha) := by
      refine Prod.ext hae.symm ?_
      show g.2 = !(T.up a ha).2
      cases hg2 : g.2 <;> cases hu2 : (T.up a ha).2 <;> simp_all
    subst hgeq
    have h := loopOf_rev T (isPath_single (T.up a ha))
    rw [loopOf_up T ha, inv_one] at h
    rw [loopOf_eq T (isPath_single (revGerm (T.up a ha)))
      (isPath_revPath (isPath_single (T.up a ha))) (by simp [revPath]) (by simp) (by simp)]
    exact h

theorem freeToPi1_germWord g :
    freeToPi1 T (germWord T g) = loopOf T (isPath_single g) := by
  by_cases h : T.isTree g.1
  · simp_all [germWord_of_isTree, map_one, loopOf_single_eq_one_of_isTree]
  · obtain ⟨e, b⟩ := g
    cases b
    · have hgw : germWord T (e, false) = (FreeGroup.of (⟨e, h⟩ : NonTree T))⁻¹ := by
        simp [germWord, h]
      rw [hgw, map_inv, freeToPi1_of, genLoop]
      have h1 := loopOf_rev T (isPath_single ((e, true) : K.E × Bool))
      rw [← h1]

    · have hgw : germWord T (e, true) = FreeGroup.of (⟨e, h⟩ : NonTree T) := by
        simp [germWord, h]
      rw [hgw, freeToPi1_of, genLoop]

/-- **The image of an arbitrary edge path**: the free group element it spells is sent to the
class of the path, conjugated into a loop by the tree paths. -/
theorem freeToPi1_pathWord {l : List (K.E × Bool)} {a b : K.V}
    (hl : IsPath K.src K.tgt l a b) :
    freeToPi1 T (pathWord T l) = loopOf T hl := by
  induction l generalizing a with
  | nil =>
      cases hl
      simp [pathWord]
  | cons g l ih =>
      obtain ⟨ha, hrest⟩ := hl
      subst ha
      grind [pathWord_cons, freeToPi1_germWord, loopOf_mul, isPath_single]

theorem freeToPi1_treeRel (f : K.F) : freeToPi1 T (treeRel T f) = 1 := by
  have hf := K.att_isLoop f
  rw [show treeRel T f = pathWord T (K.att f) from rfl, freeToPi1_pathWord T hf]
  refine Quotient.sound ?_
  show Htpy K T.root T.root (conjPath T (K.att f) (K.base f) (K.base f)) []
  have hstep : Htpy K (K.base f) (K.base f) (K.att f) [] :=
    Htpy.of_step ⟨hf, rfl, Or.inr ⟨[], [], f, by simp, rfl⟩⟩
  have hbig := hstep.congr_append (T.treePath_isPath (K.base f))
    (isPath_revPath (T.treePath_isPath (K.base f)))
  rw [conjPath]
  refine hbig.trans ?_
  simpa using htpy_append_revPath (T.treePath_isPath (K.base f))

theorem relSub_le_ker_freeToPi1 : relSub (treeRel T) ≤ (freeToPi1 T).ker := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro x ⟨f, rfl⟩
  exact freeToPi1_treeRel T f

/-- The homomorphism `⟨E ∖ T | r⟩ → π₁(K)`. -/
def presToPi1 : PresGroup (treeRel T) →* Pi1 K T.root :=
  QuotientGroup.lift (relSub (treeRel T)) (freeToPi1 T)
    (fun _ hx => relSub_le_ker_freeToPi1 T hx)

@[simp] theorem presToPi1_mk w :
    presToPi1 T (QuotientGroup.mk w) = freeToPi1 T w := rfl

/-! ### The isomorphism -/

theorem presToPi1_pi1ToPres (x : Pi1 K T.root) : presToPi1 T (pi1ToPres T x) = x := by
  induction x using Quotient.inductionOn with
  | h p =>
      obtain ⟨l, hl⟩ := p
      show presToPi1 T (wordClass T l) = Pi1.mk ⟨l, hl⟩
      rw [show wordClass T l = QuotientGroup.mk (pathWord T l) from rfl, presToPi1_mk,
        freeToPi1_pathWord T hl]
      refine Quotient.sound ?_
      simp [conjPath]

theorem pi1ToPres_presToPi1 g :
    pi1ToPres T (presToPi1 T g) = g := by
  induction g using QuotientGroup.induction_on with
  | H w =>
      rw [presToPi1_mk]
      induction w using FreeGroup.induction_on with
      | one => simp
      | of e =>
          rw [freeToPi1_of, genLoop]
          show wordClass T (conjPath T [((e : K.E), true)] _ _) = _
          rw [conjPath, wordClass_append, wordClass_append]
          have h1 : wordClass T (T.treePath (germSrc K.src K.tgt ((e : K.E), true))) = 1 := by
            simp [wordClass]
          have h2 : wordClass T
              (revPath (T.treePath (germTgt K.src K.tgt ((e : K.E), true)))) = 1 := by
            simp [wordClass, pathWord_revPath]
          rw [h1, h2, one_mul, mul_one]
          show QuotientGroup.mk (pathWord T [((e : K.E), true)]) = _
          have hw : pathWord T [((e : K.E), true)] = FreeGroup.of e := by
            simp [pathWord, germWord, dif_neg e.2]
          rw [hw]
      | inv_of e ih => simp_all
      | mul x y hx hy => simp_all

/-- **The fundamental group of a two-complex is presented by the non-tree edges and the
attaching words.**  For any spanning tree `T` of the one-skeleton, `π₁(K, root)` is isomorphic
to `⟨E ∖ T | the attaching words of the two-cells, with the tree letters deleted⟩`. -/
def pi1EquivPres : Pi1 K T.root ≃* PresGroup (treeRel T) where
  toFun := pi1ToPres T
  invFun := presToPi1 T
  left_inv := presToPi1_pi1ToPres T
  right_inv := pi1ToPres_presToPi1 T
  map_mul' := (pi1ToPres T).map_mul

end SpanningTree
end Comb

namespace Comb
namespace SpanningTree


variable {K : Complex2.{u}} (T : SpanningTree K)
variable (N : Subgroup (FreeGroup (NonTree T))) [N.Normal]

/-- The deck group of the cover: the presented group of the collapse modulo `N`. -/
abbrev CovQ : Type u := FreeGroup (NonTree T) ⧸ N

/-- The translation of the cover attached to an oriented edge: trivial for a tree edge, the
class of the generator otherwise. -/
def germQ (g : K.E × Bool) : CovQ T N := QuotientGroup.mk (germWord T g)

/-- The translation attached to an edge path. -/
def wordQ (p : List (K.E × Bool)) : CovQ T N :=
  QuotientGroup.mk (pathWord T p)

variable {T N}

@[simp] theorem wordQ_nil : wordQ T N ([] : List (K.E × Bool)) = 1 := rfl

theorem wordQ_cons g p :
    wordQ T N (g :: p) = germQ T N g * wordQ T N p := rfl

theorem wordQ_append p p' :
    wordQ T N (p ++ p') = wordQ T N p * wordQ T N p' := by
  unfold wordQ
  rw [pathWord_append, QuotientGroup.mk_mul]

theorem germQ_revGerm g : germQ T N (revGerm g) = (germQ T N g)⁻¹ := by
  unfold germQ
  rw [germWord_revGerm, QuotientGroup.mk_inv]

theorem germQ_false_eq_inv e :
    germQ T N (e, false) = (germQ T N (e, true))⁻¹ := by
  simpa [revGerm] using germQ_revGerm (T := T) (N := N) (e, true)

theorem germQ_false_mul_true e :
    germQ T N (e, false) * germQ T N (e, true) = 1 := by
  rw [germQ_false_eq_inv]
  group

@[simp] theorem wordQ_treePath a : wordQ T N (T.treePath a) = 1 := by
  unfold wordQ
  rw [pathWord_treePath]
  rfl

variable (T N)

/-! ### The vertices, the edges and their endpoints -/

/-- The source of an edge of the cover. -/
def covSrc (x : CovQ T N × K.E) : CovQ T N × K.V := (x.1, K.src x.2)

/-- The target of an edge of the cover. -/
def covTgt (x : CovQ T N × K.E) : CovQ T N × K.V :=
  (x.1 * germQ T N (x.2, true), K.tgt x.2)

/-- The lift at the vertex `q` of an oriented edge of `K`. -/
def liftGerm (q : CovQ T N) (g : K.E × Bool) : (CovQ T N × K.E) × Bool :=
  if g.2 then ((q, g.1), true) else ((q * germQ T N g, g.1), false)

/-- The lift at the vertex `q` of an edge path of `K`. -/
def liftK : List (K.E × Bool) → CovQ T N → List ((CovQ T N × K.E) × Bool)
  | [], _ => []
  | g :: L, q => liftGerm T N q g :: liftK L (q * germQ T N g)

variable {T N}


@[simp] theorem liftK_cons g L q :
    liftK T N (g :: L) q = liftGerm T N q g :: liftK T N L (q * germQ T N g) := rfl

@[simp] theorem liftGerm_fst_snd q g :
    ((liftGerm T N q g).1.2, (liftGerm T N q g).2) = g := by grind [liftGerm]

theorem germSrc_liftGerm q g :
    germSrc (covSrc T N) (covTgt T N) (liftGerm T N q g) = (q, germSrc K.src K.tgt g) := by
  obtain ⟨e, b⟩ := g
  cases b
  · show covTgt T N (q * germQ T N (e, false), e) = (q, K.tgt e)
    show (q * germQ T N (e, false) * germQ T N (e, true), K.tgt e) = (q, K.tgt e)
    rw [mul_assoc, germQ_false_mul_true, mul_one]
  · rfl

theorem germTgt_liftGerm q g :
    germTgt (covSrc T N) (covTgt T N) (liftGerm T N q g) =
      (q * germQ T N g, germTgt K.src K.tgt g) := by
  obtain ⟨e, b⟩ := g
  cases b
  · rfl
  · rfl

/-- The projection of a lifted path is the path itself. -/
theorem map_liftK L q :
    (liftK T N L q).map (fun eb => (eb.1.2, eb.2)) = L := by
  induction L generalizing q with
  | nil => rfl
  | cons g L ih => simp [ih]

/-- The lift at `q` of a path from `a` to `b` is a path from `(q, a)` to `(q · w, b)`, where
`w` is the word spelled by the path. -/
theorem liftK_isPath {L} {a b} (hL : IsPath K.src K.tgt L a b)
    q :
    IsPath (covSrc T N) (covTgt T N) (liftK T N L q) (q, a) (q * wordQ T N L, b) := by
  induction L generalizing a q with
  | nil => aesop
  | cons g L ih =>
      obtain ⟨ha, hrest⟩ := hL
      subst ha
      refine ⟨?_, ?_⟩
      · rw [germSrc_liftGerm]
      · grind [germTgt_liftGerm, wordQ_cons, mul_assoc]

/-! ### The cover -/

variable (T N)

/-- **The cover of `K` attached to `N ◁ F(E ∖ T)`**: vertices `Q × V`, edges `Q × E`,
two-cells `Q × F`, with the two-cell `(q, f)` attached along the lift at `q` of the attaching
path of `f`. -/
def treeCover (hN : ∀ f, treeRel T f ∈ N) : Complex2.{u} where
  V := CovQ T N × K.V
  E := CovQ T N × K.E
  F := CovQ T N × K.F
  src := covSrc T N
  tgt := covTgt T N
  base f := (f.1, K.base f.2)
  att f := liftK T N (K.att f.2) f.1
  att_isLoop f := by
    have h := liftK_isPath (T := T) (N := N) (K.att_isLoop f.2) f.1
    have hw : wordQ T N (K.att f.2) = 1 := by
      show QuotientGroup.mk (pathWord T (K.att f.2)) = 1
      rw [QuotientGroup.eq_one_iff]
      exact hN f.2
    rwa [hw, mul_one] at h

variable {T N}

@[simp] theorem treeCover_src hN x :
    (treeCover T N hN).src x = covSrc T N x := rfl

@[simp] theorem treeCover_tgt hN x :
    (treeCover T N hN).tgt x = covTgt T N x := rfl

variable (T N)

/-- The projection of the cover onto `K`. -/
def treeCoverProj hN : Hom (treeCover T N hN) K where
  onV x := x.2
  onE x := x.2
  onF x := x.2
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF _ := rfl
  att_onF f := by
    exact (map_liftK (T := T) (N := N) (K.att f.2) f.1).symm

/-! ### The projection is a covering -/

/-! ### The deck action -/

/-! ### Connectedness -/

/-- Every element of the free group on the non-tree edges is spelled by a loop of `K` at the
root. -/
theorem exists_loop_spelling w :
    ∃ p, IsPath K.src K.tgt p T.root T.root ∧ pathWord T p = w := by
  induction w using FreeGroup.induction_on with
  | one => tauto
  | of e =>
      refine ⟨conjPath T [((e : K.E), true)] (K.src (e : K.E)) (K.tgt (e : K.E)), ?_, ?_⟩
      · exact conjPath_isLoop T (isPath_single _)
      · rw [conjPath, pathWord_append, pathWord_append, pathWord_treePath, pathWord_revPath,
          pathWord_treePath]
        simp [pathWord, germWord, dif_neg e.2]
  | inv_of e ih =>
      obtain ⟨p, hp, hw⟩ := ih
      exact ⟨revPath p, isPath_revPath hp, by rw [pathWord_revPath, hw]⟩
  | mul x y hx hy =>
      obtain ⟨p, hp, hpw⟩ := hx
      obtain ⟨p', hp', hpw'⟩ := hy
      exact ⟨p ++ p', hp.append hp', by rw [pathWord_append, hpw, hpw']⟩

end SpanningTree
end Comb

end FiniteChains

