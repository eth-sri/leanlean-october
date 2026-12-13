module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.Bounded
public import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# Quantitative domain predicates

The compatibility boundedness predicate is retained alongside an explicit
Euclidean-diameter bound for quantitative Sobolev estimates.
-/

@[expose] public noncomputable section

open scoped Pointwise

namespace PDE

section
variable {d : ℕ}

/-- Coordinatewise boundedness, compatible with the existing LIH API. -/
def IsBoundedDomain (U : Set (Vec d)) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ x ∈ U, ∀ i, |x i| ≤ R

/-- The minimal measurable bounded domain class used by Sobolev integration. -/
def IsSobolevRegularDomain (U : Set (Vec d)) : Prop :=
  MeasurableSet U ∧ IsBoundedDomain U

end

namespace IsSobolevRegularDomain

section
variable {d : ℕ} {U : Set (Vec d)} (hU : IsSobolevRegularDomain U)
include hU

theorem measurableSet :
    MeasurableSet U :=
  hU.1

theorem isBoundedDomain :
    IsBoundedDomain U :=
  hU.2

end

end IsSobolevRegularDomain

end PDE

/-!
# Bounded open convex domains

The shared domain class for mean-zero Poincaré and Sobolev--Poincaré
estimates. It contains explicit round balls and axis-aligned cubes.
-/

open scoped Pointwise

namespace PDE

section
variable {d : ℕ}

section
variable {U : Set (Vec d)}

theorem Bornology.IsBounded.isBoundedDomain (hU : Bornology.IsBounded U) :
    IsBoundedDomain U := by
  classical
  by_cases hd : d = 0
  · refine ⟨1, zero_lt_one, ?_⟩
    subst hd
    intro x hx i
    exact Fin.elim0 i
  · have : NeZero d := ⟨hd⟩
    have hcoordBound :
        ∀ i, ∃ R, 0 < R ∧
          ∀ y ∈ Function.eval i '' U, ‖y‖ ≤ R := by
      intro i
      rcases isBounded_iff_forall_norm_le.1 (hU.image_eval i) with
        ⟨R, hR⟩
      refine
        ⟨max R 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
      intro y hy
      grind
    choose R hRpos hR using hcoordBound
    let Rmax := Finset.univ.sup' Finset.univ_nonempty R
    refine ⟨Rmax, by
      let i₀ : Fin d := 0
      have hi₀ : i₀ ∈ Finset.univ := by
        simp
      exact lt_of_lt_of_le (hRpos i₀) (Finset.le_sup' (f := R) hi₀), ?_⟩
    intro x hx i
    have hxi :=
      hR i (x i) ⟨x, hx, rfl⟩
    have hRi := Finset.le_sup' (f := R) (Finset.mem_univ i)
    simpa [Real.norm_eq_abs] using! hxi.trans hRi

theorem IsBoundedDomain.isBounded (hU : IsBoundedDomain U) :
    Bornology.IsBounded U := by
  rcases hU with ⟨R, hRpos, hR⟩
  refine isBounded_iff_forall_norm_le.2 ⟨R, ?_⟩
  intro x hx
  refine (pi_norm_le_iff_of_nonneg hRpos.le).2 ?_
  intro i
  exact hR x hx i

end

/-- Bounded open convex sets in the native ambient space.

This is definitionally compatible with LIH's existing predicate and therefore
does not encode nonemptiness. Results involving an integral mean add a
nonemptiness or positive-volume hypothesis at their theorem boundary. -/
def IsOpenBoundedConvexDomain
    (U : Set (Vec d)) : Prop :=
  IsOpen U ∧ IsBoundedDomain U ∧ Convex ℝ U

end

namespace IsOpenBoundedConvexDomain

section
variable {d : ℕ} {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
include hU

theorem isOpen :
    IsOpen U :=
  hU.1

theorem isBoundedDomain :
    IsBoundedDomain U :=
  hU.2.1

theorem convex :
    Convex ℝ U :=
  hU.2.2

theorem measurableSet :
    MeasurableSet U :=
  hU.isOpen.measurableSet

theorem isSobolevRegularDomain :
    IsSobolevRegularDomain U :=
  ⟨hU.measurableSet, hU.isBoundedDomain⟩

theorem translateSet (z : Vec d) :
    IsOpenBoundedConvexDomain (PDE.translateSet z U) := by
  refine ⟨?_, ?_, ?_⟩
  · have hopen :
        IsOpen ((· - z) ⁻¹' U) :=
      hU.isOpen.preimage (continuous_id.sub continuous_const)
    simpa [preimage_subRight_eq_translateSet] using hopen
  · rcases hU.isBoundedDomain with ⟨R, hRpos, hR⟩
    refine ⟨R + ‖z‖ + 1, ?_, ?_⟩
    · linarith [norm_nonneg z]
    · intro x hx i
      have hcoord :=
        hR (x - z) (mem_translateSet_iff_sub_mem.1 hx) i
      have hzcoord := norm_le_pi_norm z i
      calc
        |x i| = |(x - z) i + z i| := by
          simp
        _ ≤ |(x - z) i| + |z i| := abs_add_le _ _
        _ ≤ R + ‖z‖ := add_le_add hcoord hzcoord
        _ ≤ R + ‖z‖ + 1 := by
          linarith
  · simpa [preimage_addNeg_eq_translateSet] using hU.convex.translate_preimage_left (-z)

end

end IsOpenBoundedConvexDomain

end PDE

namespace PDE

/-!
# Segment geometry in convex domains

This file provides the affine parametrization of a segment and the elementary
lemmas needed to keep that segment inside a convex domain. It contains no
Sobolev or Poincaré theory.

## Main definitions

- `PDE.segmentBlend`: the point with parameter `t` on the segment from `y` to `x`.

## Main results

- `PDE.segmentBlend_mem`: a segment between two points of a convex set stays in the set.
- `PDE.segmentBlend_mapsTo`: the corresponding `Set.MapsTo` statement.
- `PDE.ray_mem_of_endpoint_mem_of_isOpenBoundedConvexDomain`: a shorter point on a
  nonnegative ray remains in the domain when the endpoint does.
-/

section
variable {d : ℕ}

/-- The point on the segment from `y` to `x` with parameter `t`. -/
def segmentBlend (x : Vec d) (t : ℝ) (y : Vec d) : Vec d :=
  AffineMap.lineMap y x t

section
variable (x y : Vec d)

/-- The segment parametrization as an affine combination of its endpoints. -/
theorem segmentBlend_eq_smul_add t :
    segmentBlend x t y = (1 - t) • y + t • x := AffineMap.lineMap_apply_module y x t

theorem segmentBlend_sub_right t :
    segmentBlend x t y - y = t • (x - y) := by
  ext i
  simp [segmentBlend, AffineMap.lineMap_apply_module']

theorem norm_segmentBlend_sub_right t :
    ‖segmentBlend x t y - y‖ = |t| * ‖x - y‖ := by
  rw [segmentBlend_sub_right, norm_smul, Real.norm_eq_abs]

end

/-- A segment between two points of a convex set remains in the set. -/
theorem segmentBlend_mem {U} (hU : Convex ℝ U)
    {x y : Vec d} (hx : x ∈ U) (hy : y ∈ U) {t}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    segmentBlend x t y ∈ U := hU.lineMap_mem hy hx ⟨ht0, ht1⟩

end

/-!
# Axis-aligned cubes

Open coordinate cubes as instances of the bounded open convex domain API.
-/

/-!
# Axis-aligned boxes

This file extracts the open coordinate-box geometry already used by the
application repositories into the shared native-vector foundation. An
`axisBox a b` is the product `∏ i, (a i, b i)`. Axis cubes remain the
equal-side special case.
-/

section
variable {d : ℕ}

/-- The open axis box `∏ i, (a i, b i)` in the native `Vec d` ambient
space. -/
def axisBox (a b : Vec d) : Set (Vec d) :=
  Set.pi Set.univ fun i => Set.Ioo (a i) (b i)

section
variable (a b : Vec d)

theorem isBoundedDomain_axisBox :
    IsBoundedDomain (axisBox a b) := Bornology.IsBounded.isBoundedDomain <|
    Bornology.IsBounded.pi fun _ => Metric.isBounded_Ioo _ _

end

end

end PDE
