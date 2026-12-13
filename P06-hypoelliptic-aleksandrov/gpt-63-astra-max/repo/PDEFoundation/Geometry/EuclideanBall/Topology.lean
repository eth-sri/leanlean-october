module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Pointwise
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import PDEFoundation.Geometry.Affine

/-!
# Round balls on native vectors

Round balls are defined through the explicit Euclidean squared distance, not
the inherited finite-product metric. The squared-radius convention agrees
with the established homogenization API. Consequently, norm-membership and
radius-monotonicity lemmas state the required radius sign assumptions.
-/

@[expose] public noncomputable section

namespace PDE

open scoped Pointwise

section
variable {d : ℕ}

/-- Euclidean squared distance on native vectors. -/
def euclideanSqDist (x y : Vec d) : ℝ :=
  vecNormSq (x - y)

/-- The explicit round Euclidean open ball. -/
def euclideanBall (x₀ : Vec d) (R : ℝ) : Set (Vec d) :=
  {x | euclideanSqDist x x₀ < R ^ 2}

/-- The explicit round Euclidean closed ball. -/
def euclideanClosedBall (x₀ : Vec d) (R : ℝ) : Set (Vec d) :=
  {x | euclideanSqDist x x₀ ≤ R ^ 2}

/-- The explicit Euclidean sphere. -/
def euclideanSphere (x₀ : Vec d) (R : ℝ) : Set (Vec d) :=
  {x | euclideanSqDist x x₀ = R ^ 2}

@[simp]
theorem euclideanSqDist_self (x : Vec d) :
    euclideanSqDist x x = 0 := by
  simp [euclideanSqDist, vecNormSq, vecDot]

theorem euclideanSqDist_nonneg (x y : Vec d) :
    0 ≤ euclideanSqDist x y :=
  vecNormSq_nonneg _

theorem euclideanSqDist_add_right (x y z : Vec d) :
    euclideanSqDist (x + z) (y + z) = euclideanSqDist x y := by
  have hsub : x + z - (y + z) = x - y := by simp
  simp [euclideanSqDist, hsub]

theorem euclideanSqDist_affine_center
    (x₀ y : Vec d) r :
    euclideanSqDist (r • y + x₀) x₀ =
      r ^ 2 * euclideanSqDist y 0 := by
  calc
    euclideanSqDist (r • y + x₀) x₀ =
        euclideanSqDist (r • y) 0 := by
      simpa using euclideanSqDist_add_right (r • y) 0 x₀
    _ = r ^ 2 * euclideanSqDist y 0 := by
      have euclideanSqDist_smul_smul : euclideanSqDist (r • y) (r • 0) = r ^ 2 * euclideanSqDist y 0 := by
        have hsub : r • y - r • 0 = r • (y - 0) := by
          ext i
          simp [sub_eq_add_neg, mul_add]
        rw [euclideanSqDist, hsub, vecNormSq_smul]
        rfl
      simpa using euclideanSqDist_smul_smul

section
variable {x₀ x : Vec d} {R : ℝ}

theorem mem_euclideanBall_iff_vecEuclideanNorm_lt (hR : 0 < R) :
    x ∈ euclideanBall x₀ R ↔
      vecEuclideanNorm (x - x₀) < R := (Real.sqrt_lt' hR).symm

theorem mem_euclideanClosedBall_iff_vecEuclideanNorm_le (hR : 0 ≤ R) :
    x ∈ euclideanClosedBall x₀ R ↔
      vecEuclideanNorm (x - x₀) ≤ R := (Real.sqrt_le_left hR).symm

end

theorem affine_mem_euclideanBall_iff_of_pos
    x₀ y {r} (hr : 0 < r) :
    r • y + x₀ ∈ euclideanBall x₀ r ↔
      y ∈ euclideanBall (0 : Vec d) 1 := by
  change euclideanSqDist (r • y + x₀) x₀ < r ^ 2 ↔
    euclideanSqDist y 0 < 1 ^ 2
  rw [euclideanSqDist_affine_center]
  have hr2 := sq_pos_of_pos hr
  norm_num
  constructor <;> intro h <;> nlinarith

theorem affine_mem_euclideanClosedBall_iff_of_pos
    x₀ y {r} (hr : 0 < r) :
    r • y + x₀ ∈ euclideanClosedBall x₀ r ↔
      y ∈ euclideanClosedBall (0 : Vec d) 1 := by
  change euclideanSqDist (r • y + x₀) x₀ ≤ r ^ 2 ↔
    euclideanSqDist y 0 ≤ 1 ^ 2
  rw [euclideanSqDist_affine_center]
  have hr2 := sq_pos_of_pos hr
  norm_num
  constructor <;> intro h <;> nlinarith

section
variable (x₀ : Vec d)

section
variable {R : ℝ} (hR : 0 < R)
include hR

theorem center_mem_euclideanBall :
    x₀ ∈ euclideanBall x₀ R := by
  change _ < R ^ 2
  rw [euclideanSqDist_self]
  exact sq_pos_of_pos hR

end

theorem euclideanBall_subset_euclideanClosedBall R :
    euclideanBall x₀ R ⊆ euclideanClosedBall x₀ R := by
  intro x hx
  change euclideanSqDist x x₀ ≤ R ^ 2
  exact le_of_lt hx

end

section
variable {x₀ : Vec d} {r R : ℝ} (hr : 0 ≤ r)
include hr

theorem euclideanBall_mono (hrR : r ≤ R) :
    euclideanBall x₀ r ⊆ euclideanBall x₀ R := by
  intro x hx
  change _ < R ^ 2
  change _ < r ^ 2 at hx
  nlinarith

theorem euclideanClosedBall_subset_euclideanBall (hrR : r < R) :
    euclideanClosedBall x₀ r ⊆ euclideanBall x₀ R := by
  intro x hx
  change _ < R ^ 2
  change _ ≤ r ^ 2 at hx
  nlinarith

end

theorem convex_euclideanBall
    (x₀ : Vec d) R :
    Convex ℝ (euclideanBall x₀ R) := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  have hconv :
    euclideanSqDist (a • x + b • y) x₀ ≤
    a * euclideanSqDist x x₀ +
      b * euclideanSqDist y x₀ := by
    have hsub :
        a • x + b • y - x₀ =
          a • (x - x₀) + b • (y - x₀) := by
      ext i
      calc
        a * x i + b * y i - x₀ i =
            a * x i + b * y i - (a + b) * x₀ i := by
          rw [hab]
          ring
        _ = a * (x i - x₀ i) + b * (y i - x₀ i) := by
          ring
    rw [euclideanSqDist, hsub, euclideanSqDist]
    let v := x - x₀
    let w := y - x₀
    calc
      ∑ i : Fin d, (a • v + b • w) i * (a • v + b • w) i
          ≤ ∑ i : Fin d,
              (a * (v i * v i) + b * (w i * w i)) := by
        refine Finset.sum_le_sum ?_
        intro i _hi
        have hnonneg :
            0 ≤ a * b * (v i - w i) ^ 2 :=
          mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
        simp
        nlinarith
      _ = a * (∑ i : Fin d, v i * v i) +
          b * (∑ i : Fin d, w i * w i) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  by_cases ha_zero : a = 0
  · simp_all
  · exact hconv.trans_lt ((add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx (lt_of_le_of_ne ha (Ne.symm ha_zero))) (mul_le_mul_of_nonneg_left (le_of_lt hy) hb)).trans_eq (by
      nlinarith))

end

open Set

/-!
# Topology of round balls on native vectors

Continuity, openness, closedness, and compactness for the explicit round
balls. Any occurrence of the inherited metric below is explicitly a
finite-product supremum-metric comparison.
-/

section
variable {d : ℕ}

theorem contDiff_vecNormSq :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec d => vecNormSq x) :=
      ContDiff.sum (s := Finset.univ) fun i _hi =>
        (contDiff_apply ℝ ℝ i).mul (contDiff_apply ℝ ℝ i)

theorem continuous_vecNormSq :
    Continuous (fun x : Vec d => vecNormSq x) :=
  contDiff_vecNormSq.continuous

theorem continuous_vecEuclideanNorm :
    Continuous (fun x : Vec d => vecEuclideanNorm x) := Real.continuous_sqrt.comp continuous_vecNormSq

section
variable (x₀ : Vec d)

theorem continuous_euclideanSqDist_left :
    Continuous (fun x : Vec d => euclideanSqDist x x₀) :=
  (contDiff_vecNormSq.comp (contDiff_id.sub contDiff_const)).continuous

theorem isOpen_euclideanBall R :
    IsOpen (euclideanBall x₀ R) := isOpen_Iio.preimage (continuous_euclideanSqDist_left x₀)

theorem measurableSet_euclideanBall R :
    MeasurableSet (euclideanBall x₀ R) :=
  (isOpen_euclideanBall x₀ R).measurableSet

theorem isClosed_euclideanClosedBall R :
    IsClosed (euclideanClosedBall x₀ R) := isClosed_Iic.preimage (continuous_euclideanSqDist_left x₀)

theorem isClosed_euclideanSphere R :
    IsClosed (euclideanSphere x₀ R) := isClosed_singleton.preimage
    (continuous_euclideanSqDist_left x₀)

end

theorem sq_coord_sub_le_euclideanSqDist
    x y (i : Fin d) :
    (x i - y i) ^ 2 ≤ euclideanSqDist x y := sq_apply_le_vecNormSq (x - y) i

section
variable {x₀ : Vec d} {R : ℝ}

/-- A round closed ball is contained in the inherited supremum-metric
closed ball with the same nonnegative radius. -/
theorem euclideanClosedBall_subset_supClosedBall (hR : 0 ≤ R) :
    euclideanClosedBall x₀ R ⊆ Metric.closedBall x₀ R := by
  intro x hx
  rw [Metric.mem_closedBall, dist_pi_le_iff hR]
  intro i
  have habs :=
    abs_le_of_sq_le_sq ((sq_coord_sub_le_euclideanSqDist x x₀ i).trans hx) hR
  exact habs

/-- A round open ball is contained in the inherited supremum-metric open
ball with the same positive radius. -/
theorem euclideanBall_subset_supBall (hR : 0 < R) :
    euclideanBall x₀ R ⊆ Metric.ball x₀ R := by
  intro x hx
  rw [Metric.mem_ball, dist_pi_lt_iff hR]
  intro i
  have habs :=
    abs_lt_of_sq_lt_sq ((sq_coord_sub_le_euclideanSqDist x x₀ i).trans_lt hx) hR.le
  exact habs

end

theorem isCompact_euclideanClosedBall
    (x₀ : Vec d) {R} (hR : 0 ≤ R) :
    IsCompact (euclideanClosedBall x₀ R) :=
  (ProperSpace.isCompact_closedBall x₀ R).of_isClosed_subset
    (isClosed_euclideanClosedBall x₀ R)
    (euclideanClosedBall_subset_supClosedBall hR)

end

end PDE
