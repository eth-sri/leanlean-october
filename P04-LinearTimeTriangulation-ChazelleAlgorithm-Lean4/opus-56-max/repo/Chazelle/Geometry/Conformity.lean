module

public import Chazelle.Auto
public import Chazelle.Geometry.Triangle
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# The conformity criterion

Two nondegenerate triangles with disjoint interiors such that no vertex of either lies in
the other triangle except at a common vertex meet exactly in the convex hull of their
common vertices (`conforming_of_disjoint_interiors`), and the same for the specification's
`Polygon.triSet` (`triSet_inter_triSet_of_disjoint_interiors`).

Proof route.  The two open convex interiors are separated by a line `{φ = u}`
(`geometric_hahn_banach_open_open`); by density of the interior in the triangle, `φ ≤ u` on
the first closed triangle and `φ ≥ u` on the second, so the intersection lies on the line.
A triangle contained in a half-plane meets the boundary line in the convex hull of its
vertices on the line (`convexHull_inter_level_le`, a general fact about finite sets).
Finally the intersection of two convex hulls of finite subsets of a line, such that no point
of either set lies in the other hull unless it belongs to both, is the hull of the common
points (`convexHull_inter_convexHull_real` on `ℝ`, transported to the line by a linear
functional injective on it, `convexHull_inter_convexHull_of_injOn`).
-/

namespace Chazelle.Geometry

open Topology

@[expose] public section

/-! ### Linear functionals on the plane -/

variable {A B : Set ℝ} {x a₁ a₂ y : ℝ}

/-- The linear functional `p ↦ α * p.1 + β * p.2`. -/
def lin (α β : ℝ) : Point →ₗ[ℝ] ℝ where
  toFun p := α * p.1 + β * p.2
  map_add' := by intro p q; simp only [add_fst, add_snd]; ring
  map_smul' := by intro t p; simp only [smul_fst, smul_snd, smul_eq_mul, RingHom.id_apply]; ring

@[simp] theorem lin_apply (α β : ℝ) (p : Point) : lin α β p = α * p.1 + β * p.2 := rfl

section
variable (φ : Point →ₗ[ℝ] ℝ)

/-- Every linear functional on the plane is `lin α β` with `α = φ (1,0)`, `β = φ (0,1)`. -/
theorem linearMap_apply_eq (p : Point) :
    φ p = φ (1, 0) * p.1 + φ (0, 1) * p.2 := by
  conv_lhs => rw [show p = p.1 • ((1, 0) : Point) + p.2 • ((0, 1) : Point) by
      ext <;> simp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- A level set `{φ = u}` of a linear functional is convex. -/
theorem convex_level (u : ℝ) : Convex ℝ {x : Point | φ x = u} :=
  (convex_singleton u).linear_preimage φ

end

/-- For a nonzero linear functional `φ` there is a linear functional injective on every level
set of `φ`. -/
theorem exists_injOn_level {φ : Point →ₗ[ℝ] ℝ} (hφ : φ ≠ 0) (u : ℝ) :
    ∃ ψ : Point →ₗ[ℝ] ℝ, Set.InjOn ψ {x : Point | φ x = u} := by
  set α := φ (1, 0) with hα
  set β := φ (0, 1) with hβ
  have hαβ : α ^ 2 + β ^ 2 ≠ 0 := by
    intro h0
    apply (show ¬ (α = 0 ∧ β = 0) by
        rintro ⟨h1, h2⟩
        apply hφ
        apply LinearMap.ext
        intro p
        rw [linearMap_apply_eq φ p, ← hα, ← hβ, h1, h2]
        simp)
    constructor <;> nlinarith [sq_nonneg α, sq_nonneg β]
  refine ⟨lin (-β) α, ?_⟩
  intro x hx y hy hxy
  simp only [Set.mem_ofPred_eq] at hx hy
  rw [linearMap_apply_eq φ x, ← hα, ← hβ] at hx
  rw [linearMap_apply_eq φ y, ← hα, ← hβ] at hy
  simp only [lin_apply] at hxy
  grind

/-! ### Faces: a hull in a half-plane meets the boundary line in a face -/

section
variable (s : Finset Point) (φ : Point →ₗ[ℝ] ℝ) (u : ℝ)

/-- If a finite set `s` lies in the half-plane `{φ ≤ u}`, then the part of its convex hull
on the line `{φ = u}` is the convex hull of the points of `s` on that line. -/
theorem convexHull_inter_level_le
    (hs : ∀ y ∈ s, φ y ≤ u) :
    convexHull ℝ s ∩ {x | φ x = u} =
      convexHull ℝ (s ∩ {x | φ x = u}) := by
  classical
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hxu⟩
    obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hx
    -- all weight sits on vertices with `φ y = u`
    have hzero : ∀ y ∈ s, w y * (u - φ y) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        fun y hy => auto mul_nonneg (hw0 y hy)).1 (by
        have hφx : φ x = ∑ y ∈ s, w y * φ y := by
          rw [← hwx, map_sum]
          simp only [map_smul, smul_eq_mul]
        have : ∑ y ∈ s, w y * (u - φ y) = u * ∑ y ∈ s, w y - ∑ y ∈ s, w y * φ y := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          grind
        grind)
    have hw' : ∀ y ∈ s, w y ≠ 0 → φ y = u := by
      grind
    rw [← show ((s.filter (fun y => φ y = u) : Finset Point)) =
        (s : Set Point) ∩ {x | φ x = u} by
        grind, Finset.mem_convexHull']
    refine ⟨w, by grind, ?_, ?_⟩
    · rw [auto Finset.sum_filter_of_ne, hw1]
    · rw [Finset.sum_filter_of_ne, hwx]
      intro y hy hne
      apply hw' y hy
      intro h0
      apply hne
      rw [h0, zero_smul]
  · apply Set.subset_inter
    · exact convexHull_mono Set.inter_subset_left
    · exact convexHull_min Set.inter_subset_right (convex_level φ u)

/-- The half-plane `{φ ≥ u}` version of `convexHull_inter_level_le`. -/
theorem convexHull_inter_level_ge
    (hs : ∀ y ∈ s, u ≤ φ y) :
    convexHull ℝ s ∩ {x | φ x = u} =
      convexHull ℝ (s ∩ {x | φ x = u}) := by
  rw [← show {x : Point | (-φ) x = -u} = {x | φ x = u} by
      ext x; simp only [Set.mem_ofPred_eq, LinearMap.neg_apply, neg_inj]]
  exact convexHull_inter_level_le s (-φ) (-u)
    fun y hy => by rw [LinearMap.neg_apply]; grind

end

section
variable (a b c : Point) (φ : Point →ₗ[ℝ] ℝ) (u : ℝ)

/-- The triangle version of `convexHull_inter_level_le`. -/
theorem triangle_inter_level_le
    (ha : φ a ≤ u) (hb : φ b ≤ u) (hc : φ c ≤ u) :
    convexHull ℝ ({a, b, c} : Set Point) ∩ {x | φ x = u} =
      convexHull ℝ (({a, b, c} : Set Point) ∩ {x | φ x = u}) := by
  classical
  simpa only [Finset.coe_insert, Finset.coe_singleton] using auto convexHull_inter_level_le ({a, b, c} : Finset Point) φ u

/-- The triangle version of `convexHull_inter_level_ge`. -/
theorem triangle_inter_level_ge
    (ha : u ≤ φ a) (hb : u ≤ φ b) (hc : u ≤ φ c) :
    convexHull ℝ ({a, b, c} : Set Point) ∩ {x | φ x = u} =
      convexHull ℝ (({a, b, c} : Set Point) ∩ {x | φ x = u}) := by
  classical
  simpa only [Finset.coe_insert, Finset.coe_singleton] using auto convexHull_inter_level_ge ({a, b, c} : Finset Point) φ u

end

/-! ### Intersections of convex hulls on a line -/

/-- A point of the convex hull of `A ⊆ ℝ` is bracketed by two points of `A`. -/
theorem exists_le_le_of_mem_convexHull_real (hx : x ∈ convexHull ℝ A) :
    ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ ≤ x ∧ x ≤ a₂ := by
  suffices hS : convexHull ℝ A ⊆ {y : ℝ | ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ ≤ y ∧ y ≤ a₂} from hS hx
  refine convexHull_min ?_ ?_
  · grind
  · rw [convex_iff_ordConnected]
    refine ⟨?_⟩
    grind

/-- A real number between two points of `A` lies in the convex hull of `A`. -/
theorem mem_convexHull_real_of_between (h₁ : a₁ ∈ A) (h₂ : a₂ ∈ A)
    (hy₁ : a₁ ≤ y) (hy₂ : y ≤ a₂) : y ∈ convexHull ℝ A := by
  exact _root_.segment_subset_convexHull h₁ h₂ (by rw [segment_eq_Icc (hy₁.trans hy₂)]; grind)

/-- On the real line: if no point of `B` lies in the hull of `A` unless it belongs to `A`,
and symmetrically, then the two hulls meet exactly in the hull of `A ∩ B`. -/
theorem convexHull_inter_convexHull_real
    (hAB : ∀ y ∈ B, y ∈ convexHull ℝ A → y ∈ A)
    (hBA : ∀ y ∈ A, y ∈ convexHull ℝ B → y ∈ B) :
    convexHull ℝ A ∩ convexHull ℝ B = convexHull ℝ (A ∩ B) := by
  apply Set.Subset.antisymm
  · rintro x ⟨hxA, hxB⟩
    obtain ⟨a₁, ha₁, a₂, ha₂, hxa₁, hxa₂⟩ := exists_le_le_of_mem_convexHull_real hxA
    obtain ⟨b₁, hb₁, b₂, hb₂, hxb₁, hxb₂⟩ := exists_le_le_of_mem_convexHull_real hxB
    exact mem_convexHull_real_of_between (by grind [mem_convexHull_real_of_between]) (by
        rcases le_total a₂ b₂ with h | h
        · grind [mem_convexHull_real_of_between]
        · grind [mem_convexHull_real_of_between]) (max_le hxa₁ hxb₁) (le_min hxa₂ hxb₂)
  · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
      (convexHull_mono Set.inter_subset_right)

/-- Transport of `convexHull_inter_convexHull_real` to a convex set `L` of the plane on which
some linear functional `ψ` is injective (e.g. a line). -/
theorem convexHull_inter_convexHull_of_injOn {L : Set Point} (hL : Convex ℝ L)
    (ψ : Point →ₗ[ℝ] ℝ) (hψ : Set.InjOn ψ L) {A B : Set Point} (hA : A ⊆ L) (hB : B ⊆ L)
    (hAB : ∀ y ∈ B, y ∈ convexHull ℝ A → y ∈ A)
    (hBA : ∀ y ∈ A, y ∈ convexHull ℝ B → y ∈ B) :
    convexHull ℝ A ∩ convexHull ℝ B = convexHull ℝ (A ∩ B) := by
  have hAL := convexHull_min hA hL
  apply Set.Subset.antisymm
  · rintro x ⟨hxA, hxB⟩
    -- the images under `ψ`
    have hx' : ψ x ∈ convexHull ℝ (ψ '' A) ∩ convexHull ℝ (ψ '' B) := by
      rw [← LinearMap.image_convexHull, ← LinearMap.image_convexHull]
      grind
    rw [convexHull_inter_convexHull_real (by
        rintro _ ⟨y, hy, rfl⟩ hmem
        rw [← LinearMap.image_convexHull] at hmem
        obtain ⟨z, hz, hzy⟩ := hmem
        have := hψ (hAL hz) (hB hy) hzy
        grind) (by
        rintro _ ⟨y, hy, rfl⟩ hmem
        rw [← LinearMap.image_convexHull] at hmem
        obtain ⟨z, hz, hzy⟩ := hmem
        have := hψ ((convexHull_min hB hL) hz) (hA hy) hzy
        grind), ← hψ.image_inter hA hB,
      ← LinearMap.image_convexHull] at hx'
    obtain ⟨z, hz, hzx⟩ := hx'
    have := hψ ((convexHull_min (Set.inter_subset_left.trans hA) hL) hz) (hAL hxA) hzx
    grind
  · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
      (convexHull_mono Set.inter_subset_right)

/-! ### The conformity criterion -/

/-- **Conformity criterion.**  Two nondegenerate triangles with disjoint interiors, such that
every vertex of either lying in the other triangle is a vertex of it, meet exactly in the
convex hull of their common vertices. -/
theorem conforming_of_disjoint_interiors {a b c d e f : Point}
    (habc : det a b c ≠ 0) (hdef : det d e f ≠ 0)
    (hdisj : Disjoint (interior (convexHull ℝ ({a, b, c} : Set Point)))
      (interior (convexHull ℝ ({d, e, f} : Set Point))))
    (hv₁ : ∀ v ∈ ({d, e, f} : Set Point),
      v ∈ convexHull ℝ ({a, b, c} : Set Point) → v ∈ ({a, b, c} : Set Point))
    (hv₂ : ∀ v ∈ ({a, b, c} : Set Point),
      v ∈ convexHull ℝ ({d, e, f} : Set Point) → v ∈ ({d, e, f} : Set Point)) :
    convexHull ℝ ({a, b, c} : Set Point) ∩ convexHull ℝ ({d, e, f} : Set Point) =
      convexHull ℝ (({a, b, c} : Set Point) ∩ {d, e, f}) := by
  -- separate the interiors by a line
  obtain ⟨φ, u, h₁, h₂⟩ := geometric_hahn_banach_open_open
    (convex_triangle a b c).interior isOpen_interior
    (convex_triangle d e f).interior isOpen_interior hdisj
  set φl : Point →ₗ[ℝ] ℝ := (φ : Point →ₗ[ℝ] ℝ) with hφl
  have hT₁ : ∀ x ∈ convexHull ℝ ({a, b, c} : Set Point), φl x ≤ u := by
    intro x hx
    rw [← closure_interior_triangle habc] at hx
    exact closure_minimal (fun y hy => (h₁ y hy).le)
      (isClosed_le φ.continuous continuous_const) hx
  have hT₂ : ∀ x ∈ convexHull ℝ ({d, e, f} : Set Point), u ≤ φl x := by
    intro x hx
    rw [← closure_interior_triangle hdef] at hx
    exact closure_minimal (fun y hy => (h₂ y hy).le)
      (isClosed_le continuous_const φ.continuous) hx
  -- `φ` is not zero
  set L := {x | φl x = u} with hLdef
  have hL : Convex ℝ L := convex_level φl u
  obtain ⟨ψ, hψ⟩ := exists_injOn_level (show φl ≠ 0 by
      intro h0
      obtain ⟨p, hp⟩ := interior_triangle_nonempty habc
      obtain ⟨q, hq⟩ := interior_triangle_nonempty hdef
      have h1 := h₁ p hp
      have h2 := h₂ q hq
      rw [← show ∀ x, φl x = φ x from fun _ => rfl, h0] at h1 h2
      simp at h1 h2
      linarith) u
  -- the intersection lies on the line
  have hV : ({a, b, c} : Set Point) ∩ {d, e, f} ⊆ L :=
    fun x ⟨hx₁, hx₂⟩ => (show convexHull ℝ ({a, b, c} : Set Point) ∩ convexHull ℝ ({d, e, f} : Set Point) ⊆ L by grind) ⟨subset_convexHull ℝ _ hx₁, subset_convexHull ℝ _ hx₂⟩
  -- rewrite the intersection through the line
  have hface₁ := triangle_inter_level_le a b c φl u
    (hT₁ a (vertex_mem_triangle_left a b c)) (hT₁ b (vertex_mem_triangle_mid a b c))
    (hT₁ c (vertex_mem_triangle_right a b c))
  have hface₂ := triangle_inter_level_ge d e f φl u
    (hT₂ d (vertex_mem_triangle_left d e f)) (hT₂ e (vertex_mem_triangle_mid d e f))
    (hT₂ f (vertex_mem_triangle_right d e f))
  rw [show convexHull ℝ ({a, b, c} : Set Point) ∩ convexHull ℝ ({d, e, f} : Set Point) =
      (convexHull ℝ ({a, b, c} : Set Point) ∩ L) ∩ (convexHull ℝ ({d, e, f} : Set Point) ∩ L) by
      grind, hface₁, hface₂]
  -- the two faces on the line
  rw [auto convexHull_inter_convexHull_of_injOn hL ψ hψ Set.inter_subset_right Set.inter_subset_right]
  congr 1
  grind

/-- The conformity criterion for the specification's triangles: two valid triangles of `P`
with disjoint interiors, such that every vertex of either lying in the other triangle is one
of its vertices, meet exactly in the convex hull of their common vertices. -/
theorem triSet_inter_triSet_of_disjoint_interiors {P : Polygon} {s t : Polygon.Triangle}
    (hs : P.validTriangle s) (ht : P.validTriangle t)
    (hdisj : Disjoint (interior (P.triSet s)) (interior (P.triSet t)))
    (hv₁ : ∀ v ∈ P.triVertices t, v ∈ P.triSet s → v ∈ P.triVertices s)
    (hv₂ : ∀ v ∈ P.triVertices s, v ∈ P.triSet t → v ∈ P.triVertices t) :
    P.triSet s ∩ P.triSet t = convexHull ℝ (P.triVertices s ∩ P.triVertices t) :=
  conforming_of_disjoint_interiors (det_ne_zero_of_validTriangle hs)
    (det_ne_zero_of_validTriangle ht) hdisj hv₁ hv₂
