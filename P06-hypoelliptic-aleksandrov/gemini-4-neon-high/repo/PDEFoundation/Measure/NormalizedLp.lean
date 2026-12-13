module

public import PDEFoundation.Geometry.Affine
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import PDEFoundation.Geometry.EuclideanBall.Basic
public import PDEFoundation.Geometry.EuclideanBall.Topology
public import Mathlib.MeasureTheory.Measure.OpenPos
public import PDEFoundation.Ambient.HilbertVec
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import PDEFoundation.Ambient.EuclideanNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section
noncomputable section
namespace PDE

section
open MeasureTheory
open scoped Pointwise
section
variable {d : ℕ}

abbrev volumeOn (U : Set (Vec d)) : Measure (Vec d) := volume.restrict U

theorem measurePreserving_addRight_restrict_translateSet
    (z : Vec d) (U : Set (Vec d)) :
    MeasurePreserving (fun x : Vec d => x + z)
      (volumeOn U) (volumeOn (translateSet z U)) := by
  let hμ :=
    measurePreserving_add_right
      (volume : Measure (Vec d)) z
  simpa [volumeOn, preimage_addNeg_eq_translateSet (z := z) U,
    image_addRight_eq_translateSet (z := z) U, sub_eq_add_neg] using
    MeasurePreserving.restrict_image_emb hμ
      (Homeomorph.addRight z).measurableEmbedding U

theorem setIntegral_comp_addRight_translateSet {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (z : Vec d) (U : Set (Vec d)) (f : Vec d → E) :
    ∫ y in U, f (y + z) ∂volume =
      ∫ x in translateSet z U, f x ∂volume := by
  simpa using
    (measurePreserving_addRight_restrict_translateSet z U).integral_comp
      (Homeomorph.addRight z).measurableEmbedding f

theorem volume_translateSet_eq
    (z : Vec d) (U : Set (Vec d)) :
    volume (translateSet z U) = volume U := by
  have h :=
    MeasurePreserving.measure_preimage_emb
      (measurePreserving_add_right
        (volume : Measure (Vec d)) z)
      (Homeomorph.addRight z).measurableEmbedding
      (translateSet z U)
  simpa [preimage_addRight_translateSet_eq] using h.symm

theorem volume_smul_set_of_nonneg
    {r : ℝ} (hr : 0 ≤ r) (U : Set (Vec d)) :
    volume (r • U) =
      ENNReal.ofReal (r ^ d) * volume U := by
  simpa [Vec] using
    (Measure.addHaar_smul_of_nonneg
      (μ := volume) (E := Vec d) hr U)
end

end

section
open MeasureTheory
section
variable {d : ℕ} (x : Vec d) {R : ℝ}

theorem volume_euclideanBall_ne_top (hR : 0 ≤ R) :
    volume (euclideanBall x R) ≠ ⊤ := by
  refine ne_top_of_le_ne_top
    ((isCompact_euclideanClosedBall x hR).measure_ne_top
      (μ := volume)) ?_
  exact measure_mono
    (euclideanBall_subset_euclideanClosedBall x R)

theorem volume_euclideanBall_pos (hR : 0 < R) :
    0 < volume (euclideanBall x R) :=
  (isOpen_euclideanBall x R).measure_pos volume
    (euclideanBall_nonempty x hR)

theorem volume_euclideanBall_toReal_pos (hR : 0 < R) :
    0 < (volume (euclideanBall x R)).toReal := by
  exact ENNReal.toReal_pos
    (volume_euclideanBall_pos x hR).ne'
    (volume_euclideanBall_ne_top x hR.le)

theorem volume_euclideanBall_eq_unit_mul_of_pos (hR : 0 < R) :
    volume (euclideanBall x R) =
      ENNReal.ofReal (R ^ d) *
        volume (euclideanBall (0 : Vec d) 1) := by
  rw [euclideanBall_eq_translateSet_smul_unit_of_pos x hR,
    volume_translateSet_eq,
    volume_smul_set_of_nonneg hR.le]
end

end

section
open scoped ENNReal
/-- Scalar `L^p(U)` modulo equality almost everywhere. -/
abbrev ScalarLp {d : ℕ} (U : Set (Vec d)) (p : ℝ≥0∞) :=
  MeasureTheory.Lp ℝ p (volumeOn U)

/-- `L^p(U)` fields valued in the internal Euclidean Hilbert realization.

Native vector representatives are recovered through the exact bridges in
`PDEFoundation.Ambient.HilbertVec`.
-/
abbrev HilbertVectorLp {d : ℕ} (U : Set (Vec d)) (p : ℝ≥0∞) :=
  MeasureTheory.Lp (HilbertVec d) p (volumeOn U)
end

section
open MeasureTheory
open scoped ENNReal
/-- The raw extended-real `L^p` norm with respect to volume restricted to `U`. -/
def eLpNormOn
    {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (U : Set (Vec d)) (p : ℝ≥0∞) (f : Vec d → E) : ℝ≥0∞ :=
  eLpNorm f p (volumeOn U)
end

end PDE
