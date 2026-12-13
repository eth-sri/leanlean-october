module

public import PDEFoundation.Ambient.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Explicit Euclidean norm on native vectors

`Vec d = Fin d → ℝ` inherits the finite-product supremum norm. This
module supplies the distinct Euclidean dot product, squared norm, and norm
needed by energy estimates.
-/

@[expose] public section

open scoped BigOperators

namespace PDE
open Real Finset

section
variable {d : ℕ}

/-- The Euclidean dot product on native project vectors. -/
def vecDot (x y : Vec d) : ℝ :=
  ∑ i, x i * y i

/-- The square of the Euclidean norm on native project vectors. -/
def vecNormSq (x : Vec d) : ℝ :=
  vecDot x x

/-- The Euclidean norm on native project vectors. -/
noncomputable def vecEuclideanNorm (x : Vec d) : ℝ :=
  sqrt (vecNormSq x)

theorem vecDot_comm (x y : Vec d) :
    vecDot x y = vecDot y x := by
  unfold vecDot
  refine sum_congr rfl ?_
  intro i _hi
  ring

theorem vecNormSq_eq_sum_sq (x : Vec d) :
    vecNormSq x = ∑ i, x i ^ 2 := by
  simp [vecNormSq, vecDot, pow_two]

theorem vecNormSq_nonneg (x : Vec d) :
    0 ≤ vecNormSq x := by
  rw [vecNormSq_eq_sum_sq]
  exact sum_nonneg fun i _hi => sq_nonneg (x i)

theorem sq_apply_le_vecNormSq (x : Vec d) (i : Fin d) :
    x i ^ 2 ≤ vecNormSq x := by
  rw [vecNormSq_eq_sum_sq]
  exact single_le_sum
    (fun j _hj => sq_nonneg (x j))
    (mem_univ i)

theorem sq_vecDot_le_vecNormSq_mul_vecNormSq (x y : Vec d) :
    vecDot x y ^ 2 ≤ vecNormSq x * vecNormSq y := by
  simpa [vecDot, vecNormSq, pow_two] using
    (sum_mul_sq_le_sq_mul_sq
      (s := univ) (f := x) (g := y))

theorem vecNormSq_eq_zero {x : Vec d}
    (h : vecNormSq x = 0) :
    x = 0 := by
  funext i
  have hi : x i ^ 2 ≤ 0 := by
    simpa [h] using sq_apply_le_vecNormSq x i
  exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg (x i)))

theorem vecNormSq_smul (c : ℝ) (x : Vec d) :
    vecNormSq (c • x) = c ^ 2 * vecNormSq x := by
  rw [vecNormSq_eq_sum_sq, vecNormSq_eq_sum_sq]
  calc
    (∑ i, (c • x) i ^ 2) = ∑ i, c ^ 2 * x i ^ 2 := by
      refine sum_congr rfl ?_
      intro i _hi
      simp
      ring
    _ = c ^ 2 * ∑ i, x i ^ 2 := by
      rw [mul_sum]

theorem vecNormSq_add_expand (x y : Vec d) :
    vecNormSq (x + y) =
      vecNormSq x + 2 * vecDot x y + vecNormSq y := by
  simp only [vecNormSq, vecDot, Pi.add_apply]
  rw [sum_congr rfl (fun i (_hi : i ∈ univ) =>
    show (x i + y i) * (x i + y i) =
      x i * x i + 2 * (x i * y i) + y i * y i by ring)]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum]

theorem vecNormSq_add_le (x y : Vec d) :
    vecNormSq (x + y) ≤
      2 * (vecNormSq x + vecNormSq y) := by
  rw [vecNormSq_eq_sum_sq, vecNormSq_eq_sum_sq,
    vecNormSq_eq_sum_sq]
  calc
    (∑ i, (x + y) i ^ 2) ≤
        ∑ i, 2 * (x i ^ 2 + y i ^ 2) := by
      refine sum_le_sum ?_
      intro i _hi
      simp
      nlinarith [sq_nonneg (x i - y i)]
    _ = 2 * ∑ i, (x i ^ 2 + y i ^ 2) := by
      rw [mul_sum]
    _ = 2 * (∑ i, x i ^ 2 + ∑ i, y i ^ 2) := by
      rw [sum_add_distrib]

theorem vecNormSq_weighted_add_le
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (v w : Vec d) :
    vecNormSq (a • v + b • w) ≤
      a * vecNormSq v + b * vecNormSq w := by
  unfold vecNormSq vecDot
  calc
    ∑ i : Fin d, (a • v + b • w) i * (a • v + b • w) i
        ≤ ∑ i : Fin d,
            (a * (v i * v i) + b * (w i * w i)) := by
      refine sum_le_sum ?_
      intro i _hi
      have hnonneg :
          0 ≤ a * b * (v i - w i) ^ 2 :=
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      simp
      nlinarith
    _ = a * (∑ i : Fin d, v i * v i) +
        b * (∑ i : Fin d, w i * w i) := by
      rw [sum_add_distrib, mul_sum, mul_sum]

theorem vecNormSq_neg (x : Vec d) :
    vecNormSq (-x) = vecNormSq x := by
  rw [← neg_one_smul ℝ x, vecNormSq_smul]
  norm_num

theorem vecNormSq_sub_comm (x y : Vec d) :
    vecNormSq (x - y) = vecNormSq (y - x) := by
  have hxy : x - y = -(y - x) := by
    ext i
    simp only [Pi.sub_apply, Pi.neg_apply]
    ring
  rw [hxy, vecNormSq_neg]

theorem vecEuclideanNorm_nonneg (x : Vec d) :
    0 ≤ vecEuclideanNorm x :=
  sqrt_nonneg _

theorem vecEuclideanNorm_sq (x : Vec d) :
    vecEuclideanNorm x ^ 2 = vecNormSq x := by
  exact sq_sqrt (vecNormSq_nonneg x)

theorem vecEuclideanNorm_eq_zero_iff {x : Vec d} :
    vecEuclideanNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply vecNormSq_eq_zero
    rw [← vecEuclideanNorm_sq, h]
    norm_num
  · intro hx
    rw [hx]
    simp [vecEuclideanNorm, vecNormSq, vecDot]

theorem vecEuclideanNorm_pos_iff {x : Vec d} :
    0 < vecEuclideanNorm x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_eq, eq_comm,
    vecEuclideanNorm_eq_zero_iff]
  exact and_iff_right (vecEuclideanNorm_nonneg x)

theorem abs_apply_le_vecEuclideanNorm
    (x : Vec d) (i : Fin d) :
    |x i| ≤ vecEuclideanNorm x := by
  unfold vecEuclideanNorm
  exact abs_le_sqrt (sq_apply_le_vecNormSq x i)

/-- The Euclidean norm is bounded by the coordinate `ℓ¹` norm. -/
theorem vecEuclideanNorm_le_sum_abs (x : Vec d) :
    vecEuclideanNorm x ≤ ∑ i : Fin d, |x i| := by
  have hsumNonneg : 0 ≤ ∑ i : Fin d, |x i| :=
    sum_nonneg fun i _hi => abs_nonneg (x i)
  have hsq :
      vecNormSq x ≤ (∑ i : Fin d, |x i|) ^ 2 := by
    rw [vecNormSq_eq_sum_sq]
    simpa only [sq_abs] using
      (sum_sq_le_sq_sum_of_nonneg
        (s := univ) (f := fun i : Fin d => |x i|)
        (fun i _hi => abs_nonneg (x i)))
  calc
    vecEuclideanNorm x =
        sqrt (vecNormSq x) :=
      rfl
    _ ≤ sqrt ((∑ i : Fin d, |x i|) ^ 2) :=
      sqrt_le_sqrt hsq
    _ = ∑ i : Fin d, |x i| :=
      sqrt_sq hsumNonneg

theorem abs_vecDot_le_vecEuclideanNorm_mul
    (x y : Vec d) :
    |vecDot x y| ≤ vecEuclideanNorm x * vecEuclideanNorm y := by
  calc
    |vecDot x y| = sqrt (vecDot x y ^ 2) :=
      (sqrt_sq_eq_abs _).symm
    _ ≤ sqrt (vecNormSq x * vecNormSq y) :=
      sqrt_le_sqrt
        (sq_vecDot_le_vecNormSq_mul_vecNormSq x y)
    _ = sqrt (vecNormSq x) * sqrt (vecNormSq y) :=
      sqrt_mul (vecNormSq_nonneg x) _
    _ = vecEuclideanNorm x * vecEuclideanNorm y := rfl

theorem vecEuclideanNorm_smul (c : ℝ) (x : Vec d) :
    vecEuclideanNorm (c • x) = |c| * vecEuclideanNorm x := by
  rw [vecEuclideanNorm, vecEuclideanNorm, vecNormSq_smul, sqrt_mul (sq_nonneg c), sqrt_sq_eq_abs]

theorem vecEuclideanNorm_neg (x : Vec d) :
    vecEuclideanNorm (-x) = vecEuclideanNorm x := by
  rw [← neg_one_smul ℝ x, vecEuclideanNorm_smul]
  norm_num

theorem vecEuclideanNorm_sub_comm (x y : Vec d) :
    vecEuclideanNorm (x - y) = vecEuclideanNorm (y - x) := by
  unfold vecEuclideanNorm
  rw [vecNormSq_sub_comm]

theorem vecEuclideanNorm_add_le (x y : Vec d) :
    vecEuclideanNorm (x + y) ≤
      vecEuclideanNorm x + vecEuclideanNorm y := by
  have hdot :=
    (le_abs_self _).trans (abs_vecDot_le_vecEuclideanNorm_mul x y)
  have hsq :
      vecNormSq (x + y) ≤
        (vecEuclideanNorm x + vecEuclideanNorm y) ^ 2 := by
    have hx :=
      vecEuclideanNorm_sq x
    have hy :=
      vecEuclideanNorm_sq y
    rw [vecNormSq_add_expand]
    nlinarith [hdot, hx, hy]
  calc
    vecEuclideanNorm (x + y)
        = sqrt (vecNormSq (x + y)) := rfl
    _ ≤ sqrt
          ((vecEuclideanNorm x + vecEuclideanNorm y) ^ 2) :=
      sqrt_le_sqrt hsq
    _ = vecEuclideanNorm x + vecEuclideanNorm y :=
      sqrt_sq
        (add_nonneg
          (vecEuclideanNorm_nonneg x)
          (vecEuclideanNorm_nonneg y))

theorem norm_le_vecEuclideanNorm (x : Vec d) :
    ‖x‖ ≤ vecEuclideanNorm x := by
  rw [pi_norm_le_iff_of_nonneg (vecEuclideanNorm_nonneg x)]
  intro i
  simpa using
    abs_apply_le_vecEuclideanNorm x i

theorem vecNormSq_le_natCast_mul_norm_sq (x : Vec d) :
    vecNormSq x ≤ (d : ℝ) * ‖x‖ ^ 2 := by
  rw [vecNormSq_eq_sum_sq]
  calc
    (∑ i : Fin d, x i ^ 2) ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := by
      refine sum_le_sum ?_
      intro i _hi
      have hi : |x i| ≤ ‖x‖ := by
        simpa [norm_eq_abs] using norm_le_pi_norm x i
      nlinarith [abs_nonneg (x i), norm_nonneg x, sq_abs (x i)]
    _ = (d : ℝ) * ‖x‖ ^ 2 := by
      simp [sum_const, nsmul_eq_mul]

theorem vecEuclideanNorm_le_sqrt_natCast_mul_norm
    (x : Vec d) :
    vecEuclideanNorm x ≤ sqrt d * ‖x‖ := by
  calc
    vecEuclideanNorm x = sqrt (vecNormSq x) := rfl
    _ ≤ sqrt ((d : ℝ) * ‖x‖ ^ 2) :=
      sqrt_le_sqrt (vecNormSq_le_natCast_mul_norm_sq x)
    _ = sqrt d * ‖x‖ := by
      rw [sqrt_mul (Nat.cast_nonneg d), sqrt_sq (norm_nonneg x)]

end

end PDE
