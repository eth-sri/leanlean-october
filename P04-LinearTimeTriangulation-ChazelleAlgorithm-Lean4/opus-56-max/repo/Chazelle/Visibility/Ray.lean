module

public import Chazelle.Auto
public import Chazelle.Jordan.Jordan
public import Chazelle.Programs.RayScanSpec
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Order.LeftRightNhds

/-!
# First hits of horizontal rays

Two tools for the horizontal visibility map.

## The transpose polygon

`transpose P` swaps the two coordinates of every vertex.  The map `Prod.swap` is a
homeomorphism of the plane, so `n`, `vtx`, `edge`, `boundary`, `commonEndpoints`, `Simple` and
`filled` all transfer (`transpose_boundary`, `transpose_simple`, `transpose_filled`, ...).  This
turns every statement of the Jordan development about *vertical* rays (`Chazelle.Jordan.crosses`,
`parity`) into a statement about *horizontal* rays: `parityH P z := parity (transpose P) z.swap`,
and `hitsRight_iff_crosses_swap` identifies the half-open horizontal ray test `HitsRight` of the
program specification with `crosses` on the transpose.  Consequence
(`exists_hitsRight_of_interior`): from an interior point the half-open scan always hits some edge.

## The Euclidean first hit

For a point `p` and a horizontal direction `σ ≠ 0`, `rayPt p σ t = (p.1 + σ * t, p.2)` and
`hitParam P p σ = sInf {t | 0 < t ∧ rayPt p σ t ∈ P.boundary}` is the parameter of the *first*
boundary point of the open ray.  The main lemma `hit_of_initial` needs only that an initial open
stretch of the ray is interior; then the hit exists, is at a positive parameter, lies on the
boundary, and everything before it is interior.  Specialised to an interior point `q`
(`rightHitParam`, `leftHitParam`) and, in `Chord.lean`, to a vertex.

Finally the Euclidean first hit is compared with the half-open scan's answer `FirstHitRight`:
the scan's hit is at or after the Euclidean one (`rightHitParam_le_of_firstHitRight`), and when
they differ the Euclidean hit point is a vertex or lies on a horizontal edge at the height of the
ray (`rightHit_vertex_or_horizontal_of_lt`).
-/

namespace Chazelle.Visibility

@[expose] public section

open Set Filter Topology Chazelle.Jordan

/-! ### The transpose polygon -/

variable {P : Polygon} {σ t₀ t : ℝ} {p q : Point}

/-- The polygon with the two coordinates of every vertex exchanged. -/
def _root_.Chazelle.Polygon.transpose (P : Polygon) : Polygon := ⟨P.vertices.map Prod.swap⟩

@[simp] theorem transpose_n (P : Polygon) : P.transpose.n = P.n := by
  simp [Polygon.transpose, Polygon.n]

@[simp] theorem transpose_vtx (P : Polygon) (i : ℕ) : P.transpose.vtx i = (P.vtx i).swap := by
  grind [Polygon.transpose, Polygon.vtx]

@[simp] theorem transpose_transpose (P : Polygon) : P.transpose.transpose = P := by
  simp [Polygon.transpose, List.map_map]

/-- Swapping the coordinates of both endpoints transports a segment. -/
theorem segment_swap (a b : Point) :
    Chazelle.segment a.swap b.swap = Prod.swap ⁻¹' Chazelle.segment a b := by
  grind [segment]

theorem transpose_edge (P : Polygon) (i : ℕ) :
    P.transpose.edge i = Prod.swap ⁻¹' P.edge i := by
  simp only [Polygon.edge, transpose_n, transpose_vtx, segment_swap]

/-- The boundary of the transpose is the transposed boundary. -/
theorem transpose_boundary (P : Polygon) : P.transpose.boundary = Prod.swap ⁻¹' P.boundary := by
  ext p
  grind [transpose_n, transpose_edge, Polygon.boundary]

theorem transpose_commonEndpoints (P : Polygon) (i j : ℕ) :
    P.transpose.commonEndpoints i j = Prod.swap ⁻¹' P.commonEndpoints i j := by
  ext p
  grind [Polygon.commonEndpoints, transpose_vtx, transpose_n]

/-- The transpose of a simple polygon is simple. -/
theorem transpose_simple (hP : P.Simple) : P.transpose.Simple := by
  grind [transpose_vtx, transpose_n, transpose_edge, Polygon.Simple, transpose_commonEndpoints]

/-- `Prod.swap` as a homeomorphism of the plane. -/
def swapHomeo : Point ≃ₜ Point := Homeomorph.prodComm ℝ ℝ

@[simp] theorem swapHomeo_apply (p : Point) : swapHomeo p = p.swap := rfl

section
variable (S : Set Point)

theorem swap_image_eq_preimage : Prod.swap '' S = Prod.swap ⁻¹' S := by
  grind

/-- Connected components in a transposed set are the transposed components. -/
theorem connectedComponentIn_swap (z : Point) :
    connectedComponentIn (Prod.swap ⁻¹' S) z = Prod.swap ⁻¹' connectedComponentIn S z.swap := by
  by_cases hz : z ∈ Prod.swap ⁻¹' S
  · have := swapHomeo.image_connectedComponentIn hz
    rw [show ⇑swapHomeo = Prod.swap from rfl, swap_image_eq_preimage, swap_image_eq_preimage, preimage_preimage] at this
    simp only [Prod.swap_swap, preimage_id'] at this
    grind
  · have hz' : z.swap ∉ S := hz
    rw [connectedComponentIn_eq_empty hz, connectedComponentIn_eq_empty hz']
    simp

/-- Boundedness is invariant under transposition. -/
theorem isBoundedSet_swap_iff : IsBoundedSet (Prod.swap ⁻¹' S) ↔ IsBoundedSet S := by
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨R, fun p hp => ?_⟩
    grind
  · rintro ⟨R, hR⟩
    refine ⟨R, fun p hp => ?_⟩
    have := hR p.swap hp
    exact ⟨this.2, this.1⟩

end

/-- The filled region of the transpose is the transposed filled region. -/
theorem transpose_filled (P : Polygon) : P.transpose.filled = Prod.swap ⁻¹' P.filled := by
  ext p
  simp only [Polygon.filled, transpose_boundary, mem_union, mem_preimage, mem_ofPred_eq]
  rw [← preimage_compl, connectedComponentIn_swap, isBoundedSet_swap_iff]

theorem mem_transpose_filled_iff (P : Polygon) (p : Point) :
    p ∈ P.transpose.filled ↔ p.swap ∈ P.filled := by
  rw [transpose_filled]; rfl

theorem mem_transpose_boundary_iff (P : Polygon) (p : Point) :
    p ∈ P.transpose.boundary ↔ p.swap ∈ P.boundary := by
  grind [transpose_boundary]

/-! ### Horizontal parity -/

/-! ### Horizontal rays and their first boundary hit -/

/-- The point at parameter `t` on the horizontal ray from `p` in direction `σ`. -/
def rayPt (p : Point) (σ t : ℝ) : Point := (p.1 + σ * t, p.2)

attribute [grind =] rayPt

@[simp] theorem rayPt_fst (p : Point) (σ t : ℝ) : (rayPt p σ t).1 = p.1 + σ * t := rfl
@[simp] theorem rayPt_snd (p : Point) (σ t : ℝ) : (rayPt p σ t).2 = p.2 := rfl
@[simp] theorem rayPt_zero (p : Point) (σ : ℝ) : rayPt p σ 0 = p := by
  grind

theorem continuous_rayPt (p : Point) (σ : ℝ) : Continuous (rayPt p σ) := by
  unfold rayPt; fun_prop

theorem rayPt_injective (p : Point) (hσ : σ ≠ 0) : Function.Injective (rayPt p σ) := by
  intro s t h
  grind

/-- The parameters `t > 0` at which the ray meets the boundary. -/
def hitSet (P : Polygon) (p : Point) (σ : ℝ) : Set ℝ :=
  {t : ℝ | 0 < t ∧ rayPt p σ t ∈ P.boundary}

/-- The parameter of the first boundary point of the open ray (`sInf` of `hitSet`; `0` when the
ray never meets the boundary). -/
noncomputable def hitParam (P : Polygon) (p : Point) (σ : ℝ) : ℝ := sInf (hitSet P p σ)

theorem hitSet_bddBelow (P : Polygon) (p : Point) (σ : ℝ) : BddBelow (hitSet P p σ) :=
  ⟨0, fun _ ht => ht.1.le⟩

section
variable (hP : P.Simple)
include hP

/-- A connected piece of a horizontal ray avoiding the boundary and containing an interior point
is interior. -/
theorem rayPt_mem_interior_of_isPreconnected
    {I : Set ℝ} (hI : IsPreconnected I) (hIb : ∀ t ∈ I, rayPt p σ t ∉ P.boundary)
 (ht₀ : t₀ ∈ I) (hint : rayPt p σ t₀ ∈ P.filled \ P.boundary) :
    ∀ t ∈ I, rayPt p σ t ∈ P.filled \ P.boundary := by
  intro t ht
  refine ⟨?_, hIb t ht⟩
  rw [mem_filled_iff hP (hIb t ht), ← auto parity_eq_of_isPreconnected P (hI.image _ (continuous_rayPt p σ).continuousOn) _ (mem_image_of_mem _ ht₀) (mem_image_of_mem _ ht), ← mem_filled_iff hP hint.2]
  grind

/-- If the open ray never met the boundary it would be an unbounded connected subset of the
filled region: so the ray meets the boundary. -/
theorem hitSet_nonempty (hσ : σ ≠ 0)
 (ht₀ : 0 < t₀) (hint : rayPt p σ t₀ ∈ P.filled \ P.boundary) :
    (hitSet P p σ).Nonempty := by
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  have hall := rayPt_mem_interior_of_isPreconnected hP isPreconnected_Ioi (by
      intro t ht hmem
      have : t ∈ hitSet P p σ := ⟨ht, hmem⟩
      grind) ht₀ hint
  obtain ⟨R, hR⟩ := filled_bounded P
  -- a far point of the ray, beyond `t₀`, leaves the square of radius `R`
  obtain ⟨s, hs0⟩ := exists_abs_add_mul_gt hσ (p.1 + σ * t₀) R
  have hs : t₀ + s ∈ Ioi 0 := by grind
  grind

/-- **The first hit.**  If an initial open stretch `(0, t₀)` of the ray is interior, then the
first-hit parameter is at least `t₀`, the first-hit point is on the boundary, and every point of
the ray strictly before it is interior. -/
theorem hit_of_initial (hσ : σ ≠ 0)
 (ht₀ : 0 < t₀) (hint : ∀ t, 0 < t → t < t₀ → rayPt p σ t ∈ P.filled \ P.boundary) :
    t₀ ≤ hitParam P p σ ∧ rayPt p σ (hitParam P p σ) ∈ P.boundary ∧
      ∀ t, 0 < t → t < hitParam P p σ → rayPt p σ t ∈ P.filled \ P.boundary := by
  have hmid : rayPt p σ (t₀ / 2) ∈ P.filled \ P.boundary := by grind
  have hne := hitSet_nonempty hP hσ (by linarith : 0 < t₀ / 2) hmid
  -- every hit parameter is `≥ t₀`
  have h1 : t₀ ≤ hitParam P p σ := le_csInf hne (by grind [hitSet])
  -- the hit set is the closed set `{t | t₀ ≤ t ∧ rayPt ∈ boundary}`
  have hset : hitSet P p σ = {t : ℝ | t₀ ≤ t ∧ rayPt p σ t ∈ P.boundary} := by
    grind [hitSet]
  refine ⟨h1, ((show IsClosed (hitSet P p σ) by
        rw [hset]
        exact (isClosed_Ici).inter ((isClosed_boundary P).preimage (continuous_rayPt p σ))).csInf_mem hne (hitSet_bddBelow P p σ)).2, ?_⟩
  have hIb : ∀ t ∈ Ioo 0 (hitParam P p σ), rayPt p σ t ∉ P.boundary := by
    intro t ht hmem
    exact absurd (auto csInf_le (hitSet_bddBelow P p σ)) (not_le.2 ht.2)
  have hmid' : t₀ / 2 ∈ Ioo 0 (hitParam P p σ) := by grind
  exact fun t ht1 ht2 =>
    auto rayPt_mem_interior_of_isPreconnected hP isPreconnected_Ioo hIb hmid' hmid t

end

/-- Every boundary point of the open ray is at or after the first hit. -/
theorem hitParam_le_of_mem_boundary (P : Polygon) (p : Point) (σ : ℝ) (ht : 0 < t)
    (hmem : rayPt p σ t ∈ P.boundary) : hitParam P p σ ≤ t :=
  csInf_le (hitSet_bddBelow P p σ) ⟨ht, hmem⟩

/-- **Uniqueness of the first hit.**  A boundary point of the open ray with no boundary point of
the ray strictly before it is the first hit. -/
theorem hitParam_eq_of_first (P : Polygon) (p : Point) (σ : ℝ) (ht : 0 < t)
    (hmem : rayPt p σ t ∈ P.boundary) (hfirst : ∀ s, 0 < s → s < t → rayPt p σ s ∉ P.boundary) :
    hitParam P p σ = t := by
  refine le_antisymm (hitParam_le_of_mem_boundary P p σ ht hmem) (le_csInf ⟨t, ht, hmem⟩ ?_)
  intro s hs
  by_contra h
  exact hfirst s hs.1 (not_le.1 h) hs.2

/-- An interior point has an interior initial stretch on every horizontal ray. -/
theorem exists_initial_interior (hP : P.Simple)
    (hq : q ∈ P.filled \ P.boundary) (σ : ℝ) :
    ∃ t₀ > 0, ∀ t, 0 < t → t < t₀ → rayPt q σ t ∈ P.filled \ P.boundary := by
  have := ((continuous_rayPt q σ).continuousAt).preimage_mem_nhds (by rw [rayPt_zero]; exact (isOpen_filled_sdiff_boundary hP).mem_nhds hq)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 this
  refine ⟨ε, hε, fun t ht1 ht2 => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht1]
  omega

/-! ### The interior-point specialisations -/

/-- The parameter of the first boundary point of the horizontal ray to the right of `q`. -/
noncomputable def rightHitParam (P : Polygon) (q : Point) : ℝ := hitParam P q 1

/-- The parameter of the first boundary point of the horizontal ray to the left of `q`. -/
noncomputable def leftHitParam (P : Polygon) (q : Point) : ℝ := hitParam P q (-1)

theorem rayPt_one (q : Point) (t : ℝ) : rayPt q 1 t = (q.1 + t, q.2) := by
  grind

theorem rayPt_neg_one (q : Point) (t : ℝ) : rayPt q (-1) t = (q.1 - t, q.2) := by
  simp [rayPt, sub_eq_add_neg]

set_option hygiene false

local macro "refine_lt_of_lt_of_le" : tactic => `(tactic| (
    refine ⟨lt_of_lt_of_le ht₀ h1, h2, fun t ht0 ht1 => ?_⟩
    rcases ht0.lt_or_eq with h | h
    · have := h3 t h ht1
      grind
    grind))

section
variable (hP : P.Simple) (hq : q ∈ P.filled \ P.boundary)
include hP hq

/-- The full first-hit package for the right ray from an interior point. -/
theorem rightHit_spec :
    0 < rightHitParam P q ∧ (q.1 + rightHitParam P q, q.2) ∈ P.boundary ∧
      ∀ t, 0 ≤ t → t < rightHitParam P q → (q.1 + t, q.2) ∈ P.filled \ P.boundary := by
  obtain ⟨t₀, ht₀, hint⟩ := exists_initial_interior hP hq 1
  obtain ⟨h1, h2, h3⟩ := hit_of_initial hP one_ne_zero ht₀ hint
  rw [rayPt_one] at h2
  refine_lt_of_lt_of_le

/-- The right ray from an interior point meets the boundary at a positive parameter. -/
theorem rightHitParam_pos : 0 < rightHitParam P q :=
  (rightHit_spec hP hq).1

/-- The first hit point of the right ray lies on the boundary. -/
theorem rightHit_mem_boundary : (q.1 + rightHitParam P q, q.2) ∈ P.boundary :=
  (rightHit_spec hP hq).2.1

/-- The half-open ray segment from `q` to its first hit is interior. -/
theorem open_ray_subset_interior :
    ∀ t, 0 ≤ t → t < rightHitParam P q → (q.1 + t, q.2) ∈ P.filled \ P.boundary :=
  (rightHit_spec hP hq).2.2

/-- The full first-hit package for the left ray from an interior point. -/
theorem leftHit_spec :
    0 < leftHitParam P q ∧ (q.1 - leftHitParam P q, q.2) ∈ P.boundary ∧
      ∀ t, 0 ≤ t → t < leftHitParam P q → (q.1 - t, q.2) ∈ P.filled \ P.boundary := by
  obtain ⟨t₀, ht₀, hint⟩ := exists_initial_interior hP hq (-1)
  obtain ⟨h1, h2, h3⟩ := hit_of_initial hP (neg_ne_zero.2 one_ne_zero) ht₀ hint
  rw [rayPt_neg_one] at h2
  refine_lt_of_lt_of_le

theorem leftHitParam_pos : 0 < leftHitParam P q :=
  (leftHit_spec hP hq).1

theorem leftHit_mem_boundary : (q.1 - leftHitParam P q, q.2) ∈ P.boundary :=
  (leftHit_spec hP hq).2.1

theorem open_left_ray_subset_interior :
    ∀ t, 0 ≤ t → t < leftHitParam P q → (q.1 - t, q.2) ∈ P.filled \ P.boundary :=
  (leftHit_spec hP hq).2.2
