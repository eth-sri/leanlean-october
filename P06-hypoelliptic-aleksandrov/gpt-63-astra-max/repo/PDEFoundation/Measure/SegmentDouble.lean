module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import PDEFoundation.Geometry.AxisBox

/-!
# Restricted Lebesgue volume

One restricted-volume convention for every later `Lp`, Sobolev, and weak PDE
module.
-/

@[expose] public noncomputable section

namespace PDE

section
variable {d : ℕ}

/-- Lebesgue volume restricted to a native-vector domain. -/
abbrev volumeOn (U : Set (Vec d)) :=
  MeasureTheory.volume.restrict U

section
variable {U : Set (Vec d)} (hU : IsBoundedDomain U)
include hU

theorem IsBoundedDomain.volume_lt_top :
    MeasureTheory.volume U < ⊤ :=
  hU.isBounded.measure_lt_top

theorem IsBoundedDomain.isFiniteMeasure_volumeOn :
    MeasureTheory.IsFiniteMeasure (volumeOn U) := by
  let : Fact (MeasureTheory.volume U < ⊤) :=
    ⟨hU.volume_lt_top⟩
  infer_instance

end

end

namespace IsOpenBoundedConvexDomain

section
variable {d : ℕ} {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
include hU

theorem isFiniteMeasure_volumeOn :
    MeasureTheory.IsFiniteMeasure (PDE.volumeOn U) :=
  hU.isBoundedDomain.isFiniteMeasure_volumeOn

end

end IsOpenBoundedConvexDomain

namespace IsSobolevRegularDomain

theorem isFiniteMeasure_volumeOn {d} {U : Set (Vec d)}
    (hU : IsSobolevRegularDomain U) :
    MeasureTheory.IsFiniteMeasure (PDE.volumeOn U) :=
  hU.isBoundedDomain.isFiniteMeasure_volumeOn

end IsSobolevRegularDomain

end PDE

namespace PDE

open scoped ENNReal

/-!
# Quotient `L^p` spaces on restricted volume

This file names the scalar and internal Hilbert-vector `L^p` spaces used by
closed Sobolev graph constructions. Their measure is always volume restricted
to the displayed domain.
-/

section
variable {d : ℕ}

/-- Scalar `L^p(U)` modulo equality almost everywhere. -/
abbrev ScalarLp (U : Set (Vec d)) (p : ℝ≥0∞) :=
  MeasureTheory.Lp ℝ p (volumeOn U)

/-- `L^p(U)` fields valued in the internal Euclidean Hilbert realization.

Native vector representatives are recovered through the exact bridges in
`PDEFoundation.Ambient.HilbertVec`.
-/
abbrev HilbertVectorLp (U : Set (Vec d)) (p : ℝ≥0∞) :=
  MeasureTheory.Lp (HilbertVec d) p (volumeOn U)

end

open MeasureTheory

/-!
# Volume of axis-aligned cubes

Exact volume, positivity, and finiteness for the cube geometry shared with the
application repositories.
-/

open scoped Pointwise

/-!
# Translation and dilation of volume

Exact change-of-variable statements for native vectors. These are the
measure-level foundation of all later scale-invariant norms.
-/

section
variable {d : ℕ}

theorem measurePreserving_addRight_restrict_translateSet
    z U :
    MeasurePreserving (fun x : Vec d => x + z)
      (volumeOn U) (volumeOn (translateSet z U)) := by
  simpa [volumeOn, preimage_addNeg_eq_translateSet, image_addRight_eq_translateSet, sub_eq_add_neg] using
    MeasurePreserving.restrict_image_emb (measurePreserving_add_right
      volume z)
      (Homeomorph.addRight z).measurableEmbedding U

theorem setIntegral_comp_addRight_translateSet {E}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    z U (f : Vec d → E) :
    ∫ y in U, f (y + z) ∂volume =
      ∫ x in translateSet z U, f x ∂volume :=
        (measurePreserving_addRight_restrict_translateSet z U).integral_comp
          (Homeomorph.addRight z).measurableEmbedding f

theorem volume_translateSet_eq
    (z : Vec d) U :
    volume (translateSet z U) = volume U := by
  simpa [preimage_addRight_translateSet_eq] using (MeasurePreserving.measure_preimage_emb
    (measurePreserving_add_right
      volume z)
    (Homeomorph.addRight z).measurableEmbedding
    (translateSet z U)).symm

theorem volume_smul_set_of_nonneg
    {r} (hr : 0 ≤ r) (U : Set (Vec d)) :
    volume (r • U) =
      ENNReal.ofReal (r ^ d) * volume U := by
  simpa [Vec] using
    Measure.addHaar_smul_of_nonneg
      (μ := volume) hr U

end

/-!
# Volume of explicit round balls

Positivity, finiteness, and exact affine scaling for the native round-ball
geometry.
-/

section
variable {d : ℕ} (x : Vec d) {R : ℝ}

theorem volume_euclideanBall_ne_top (hR : 0 ≤ R) :
    volume (euclideanBall x R) ≠ ⊤ := by
  refine ne_top_of_le_ne_top
    ((isCompact_euclideanClosedBall x hR).measure_ne_top
      (μ := volume)) ?_
  exact measure_mono
    (euclideanBall_subset_euclideanClosedBall x R)

section
variable (hR : 0 < R)
include hR

theorem volume_euclideanBall_pos :
    0 < volume (euclideanBall x R) :=
  (isOpen_euclideanBall x R).measure_pos volume
    ⟨x, center_mem_euclideanBall x hR⟩

theorem volume_euclideanBall_toReal_pos :
    0 < (volume (euclideanBall x R)).toReal := ENNReal.toReal_pos
    (volume_euclideanBall_pos x hR).ne'
    (volume_euclideanBall_ne_top x hR.le)

theorem volume_euclideanBall_eq_unit_mul_of_pos :
    volume (euclideanBall x R) =
      ENNReal.ofReal (R ^ d) *
        volume (euclideanBall (0 : Vec d) 1) := by
  rw [(show euclideanBall x R = translateSet x (R • euclideanBall (0 : Vec d) 1) from by
      ext z
      rw [mem_translateSet_iff_sub_mem]
      constructor
      · intro hz
        refine Set.mem_smul_set.2 ⟨R⁻¹ • (z - x), ?_, ?_⟩
        · refine         (affine_mem_euclideanBall_iff_of_pos
              x (R⁻¹ • (z - x)) hR).1 ?_
          have hpointEq :
              R • (R⁻¹ • (z - x)) + x = z := by
            ext i
            simp [hR.ne', sub_eq_add_neg]
          simpa [hpointEq] using hz
        · ext i
          simp [hR.ne']
      · intro hz
        rcases Set.mem_smul_set.1 hz with ⟨y, hy, hyEq⟩
        have hpointEq : R • y + x = z := by
          ext i
          simp [hyEq]
        simpa [hpointEq] using (affine_mem_euclideanBall_iff_of_pos x y hR).2 hy),
    volume_translateSet_eq,
    volume_smul_set_of_nonneg hR.le]

end

end

/-!
# Restricted and normalized `L^p` norms

This file defines raw extended-real `L^p` norms on restricted volume and on
normalized restricted volume. Real-valued facades require a `MemLp` proof, so
an infinite extended-real norm can never be silently converted to zero.

Vector-field norms are scalarized with `PDE.vecEuclideanNorm`; they do not use
the inherited finite-product supremum norm on `PDE.Vec`.
-/

open scoped Topology
open Filter

/-!
# Convergence between normalized and unnormalized `L^p` norms

On a positive finite-volume domain, normalized and unnormalized `L^p`
convergence are equivalent. The proofs retain the exact volume factors.
-/

open Set

/-!
# Native one-coordinate transport

This module identifies the project's native `Vec 1` carrier with scalar
Lebesgue measure.  The identification is the measurable equivalence supplied
by Mathlib for functions from a unique index type, so it preserves volume
exactly rather than merely up to an unspecified normalization.
-/

/-- The sole-coordinate measurable equivalence from native `Vec 1` to
scalars. -/
def vecOneEquivReal : Vec 1 ≃ᵐ ℝ :=
  MeasurableEquiv.funUnique (Fin 1) ℝ

/-- The scalar coordinate of a native one-coordinate vector. -/
def vecOneCoordinate (x : Vec 1) : ℝ := x 0

/-- The native one-coordinate lift of a scalar. -/
def scalarToVecOne (t : ℝ) : Vec 1 := fun _ => t

/-- The native one-coordinate realization of a scalar open interval. -/
def oneDimensionalAxisBox (a b : ℝ) : Set (Vec 1) :=
  axisBox (fun _ => a) (fun _ => b)

/-- The native coordinate equivalence preserves the project's volume measure
exactly. -/
theorem volumePreserving_vecOneEquivReal :
    MeasurePreserving vecOneEquivReal
      volume volume := by
  simpa only [vecOneEquivReal] using!
    volume_preserving_funUnique (Fin 1) ℝ

/-- Membership in a native one-coordinate interval is precisely membership
of the scalar coordinate in the corresponding open interval. -/
@[simp] theorem mem_oneDimensionalAxisBox_iff {a b} {x} :
    x ∈ oneDimensionalAxisBox a b ↔ vecOneCoordinate x ∈ Ioo a b := by
  constructor
  · intro hx
    exact hx 0 (Set.mem_univ 0)
  · intro hx i _
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact hx

/-!
# Integration along affine segment maps

Exact change of variables for the map sending `y` to the point with parameter
`t` on the segment from `y` to a fixed point `x`.  Convexity then controls the
image of the first half of every such segment.
-/

end PDE

/-!
# Double-integral bounds along convex segments

A nonnegative continuous function sampled along every segment in a bounded
open convex domain satisfies a dimensionally explicit double-integral bound.
The first half of the parameter interval follows from the one-sided segment
estimate. The second half follows by reversing the segment and applying
Fubini.
-/

