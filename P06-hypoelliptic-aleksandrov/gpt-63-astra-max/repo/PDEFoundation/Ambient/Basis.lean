module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Ambient carriers

The common finite-dimensional carriers used by the PDE libraries. The
inherited norm on `Vec d` is the finite-product supremum norm; Euclidean
quadratic structure is defined explicitly in `PDEFoundation.Ambient.EuclideanNorm`.
-/

@[expose] public noncomputable section

namespace PDE

/-- The native coordinate model of `ℝ^d`. -/
abbrev Vec (d : ℕ) := Fin d → ℝ

/-- Real `d × d` matrices acting on project vectors. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

open scoped BigOperators

/-!
# Explicit Euclidean norm on native vectors

`PDE.Vec d = Fin d → ℝ` inherits the finite-product supremum norm. This
module supplies the distinct Euclidean dot product, squared norm, and norm
needed by energy estimates.
-/

section
variable {d : ℕ}

/-- The Euclidean dot product on native project vectors. -/
def vecDot (x y : Vec d) : ℝ :=
  ∑ i, x i * y i

/-- The square of the Euclidean norm on native project vectors. -/
def vecNormSq (x : Vec d) : ℝ :=
  vecDot x x

/-- The Euclidean norm on native project vectors. -/
def vecEuclideanNorm (x : Vec d) : ℝ :=
  Real.sqrt (vecNormSq x)

theorem vecDot_comm (x y : Vec d) :
    vecDot x y = vecDot y x := by
  refine Finset.sum_congr rfl ?_
  intro i _hi
  ring

section
variable (x : Vec d)

theorem vecNormSq_eq_sum_sq :
    vecNormSq x = ∑ i, x i ^ 2 := by
  simp [vecNormSq, vecDot, pow_two]

theorem vecNormSq_nonneg :
    0 ≤ vecNormSq x := by
  rw [vecNormSq_eq_sum_sq]
  exact Finset.sum_nonneg fun i _hi => sq_nonneg (x i)

theorem sq_apply_le_vecNormSq (i : Fin d) :
    x i ^ 2 ≤ vecNormSq x := by
  rw [vecNormSq_eq_sum_sq]
  exact Finset.single_le_sum
    (fun j _hj => sq_nonneg (x j))
    (Finset.mem_univ i)

end

theorem sq_vecDot_le_vecNormSq_mul_vecNormSq (x y : Vec d) :
    vecDot x y ^ 2 ≤ vecNormSq x * vecNormSq y := by
  simpa [vecDot, vecNormSq, pow_two] using
    Finset.sum_mul_sq_le_sq_mul_sq
      (s := Finset.univ) (f := x) (g := y)

section
variable {x : Vec d}

theorem vecNormSq_eq_zero
    (h : vecNormSq x = 0) :
    x = 0 := by
  funext i
  exact sq_eq_zero_iff.mp (le_antisymm (by
    simpa [h] using sq_apply_le_vecNormSq x i) (sq_nonneg (x i)))

theorem vecNormSq_eq_zero_iff :
    vecNormSq x = 0 ↔ x = 0 := by
  constructor
  · exact vecNormSq_eq_zero
  · intro hx
    rw [hx]
    simp [vecNormSq, vecDot]

end

theorem vecNormSq_smul c (x : Vec d) :
    vecNormSq (c • x) = c ^ 2 * vecNormSq x := by
  rw [vecNormSq_eq_sum_sq, vecNormSq_eq_sum_sq]
  calc
    (∑ i, (c • x) i ^ 2) = ∑ i, c ^ 2 * x i ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro i _hi
      simp
      ring
    _ = c ^ 2 * ∑ i, x i ^ 2 := by
      rw [Finset.mul_sum]

section
variable (x y : Vec d)

theorem vecNormSq_add_expand :
    vecNormSq (x + y) =
      vecNormSq x + 2 * vecDot x y + vecNormSq y := by
  simp [vecNormSq, vecDot]
  rw [Finset.sum_congr rfl (fun i _hi =>
    show (x i + y i) * (x i + y i) =
      x i * x i + 2 * (x i * y i) + y i * y i by ring)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem vecNormSq_add_le :
    vecNormSq (x + y) ≤
      2 * (vecNormSq x + vecNormSq y) := by
  rw [vecNormSq_eq_sum_sq, vecNormSq_eq_sum_sq,
    vecNormSq_eq_sum_sq]
  calc
    (∑ i, (x + y) i ^ 2) ≤
        ∑ i, 2 * (x i ^ 2 + y i ^ 2) := by
      refine Finset.sum_le_sum ?_
      intro i _hi
      simp [Pi.add_apply]
      nlinarith [sq_nonneg (x i - y i)]
    _ = 2 * ∑ i, (x i ^ 2 + y i ^ 2) := by
      rw [Finset.mul_sum]
    _ = 2 * (∑ i, x i ^ 2 + ∑ i, y i ^ 2) := by
      rw [Finset.sum_add_distrib]

end

theorem vecNormSq_neg (x : Vec d) :
    vecNormSq (-x) = vecNormSq x := by
  rw [← neg_one_smul ℝ x, vecNormSq_smul]
  norm_num

section
variable (x : Vec d)

theorem vecEuclideanNorm_nonneg :
    0 ≤ vecEuclideanNorm x :=
  Real.sqrt_nonneg _

theorem vecEuclideanNorm_sq :
    vecEuclideanNorm x ^ 2 = vecNormSq x := Real.sq_sqrt (vecNormSq_nonneg x)

end

section
variable {x : Vec d}

theorem vecEuclideanNorm_eq_zero_iff :
    vecEuclideanNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply vecNormSq_eq_zero
    rw [← vecEuclideanNorm_sq, h]
    norm_num
  · intro hx
    rw [hx]
    simp [vecEuclideanNorm, vecNormSq, vecDot]

theorem vecEuclideanNorm_pos_iff :
    0 < vecEuclideanNorm x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_eq, eq_comm,
    vecEuclideanNorm_eq_zero_iff]
  exact and_iff_right (vecEuclideanNorm_nonneg x)

end

theorem abs_apply_le_vecEuclideanNorm
    x (i : Fin d) :
    |x i| ≤ vecEuclideanNorm x := Real.abs_le_sqrt (sq_apply_le_vecNormSq x i)

/-- The Euclidean norm is bounded by the coordinate `ℓ¹` norm. -/
theorem vecEuclideanNorm_le_sum_abs x :
    vecEuclideanNorm x ≤ ∑ i : Fin d, |x i| := by
  have hsumNonneg : 0 ≤ ∑ i : Fin d, |x i| :=
    Finset.sum_nonneg fun i _hi => abs_nonneg (x i)
  have hsq :
      vecNormSq x ≤ (∑ i : Fin d, |x i|) ^ 2 := by
    rw [vecNormSq_eq_sum_sq]
    simpa using
      Finset.sum_sq_le_sq_sum_of_nonneg
        (s := Finset.univ)
        (fun i _hi => abs_nonneg (x i))
  calc
    vecEuclideanNorm x =
        Real.sqrt (vecNormSq x) :=
      rfl
    _ ≤ Real.sqrt ((∑ i : Fin d, |x i|) ^ 2) :=
      Real.sqrt_le_sqrt hsq
    _ = ∑ i : Fin d, |x i| :=
      Real.sqrt_sq hsumNonneg

theorem abs_vecDot_le_vecEuclideanNorm_mul
    (x y : Vec d) :
    |vecDot x y| ≤ vecEuclideanNorm x * vecEuclideanNorm y := by
  calc
    |vecDot x y| = Real.sqrt (vecDot x y ^ 2) :=
      (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (vecNormSq x * vecNormSq y) :=
      Real.sqrt_le_sqrt
        (sq_vecDot_le_vecNormSq_mul_vecNormSq x y)
    _ = Real.sqrt (vecNormSq x) * Real.sqrt (vecNormSq y) :=
      Real.sqrt_mul (vecNormSq_nonneg x) _
    _ = vecEuclideanNorm x * vecEuclideanNorm y := rfl

theorem vecEuclideanNorm_smul c (x : Vec d) :
    vecEuclideanNorm (c • x) = |c| * vecEuclideanNorm x := by
  rw [vecEuclideanNorm, vecEuclideanNorm, vecNormSq_smul]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem vecEuclideanNorm_neg (x : Vec d) :
    vecEuclideanNorm (-x) = vecEuclideanNorm x := by
  rw [← neg_one_smul ℝ x, vecEuclideanNorm_smul]
  norm_num

section
variable (x y : Vec d)

theorem vecEuclideanNorm_sub_comm :
    vecEuclideanNorm (x - y) = vecEuclideanNorm (y - x) := by
  unfold vecEuclideanNorm
  rw [show vecNormSq (x - y) = vecNormSq (y - x) from by
      have hxy : x - y = -(y - x) := by ring
      rw [hxy, vecNormSq_neg]]

theorem vecEuclideanNorm_add_le :
    vecEuclideanNorm (x + y) ≤
      vecEuclideanNorm x + vecEuclideanNorm y := by
  have hsq :
      vecNormSq (x + y) ≤
        (vecEuclideanNorm x + vecEuclideanNorm y) ^ 2 := by
    rw [vecNormSq_add_expand]
    nlinarith [(le_abs_self _).trans (abs_vecDot_le_vecEuclideanNorm_mul x y), vecEuclideanNorm_sq x, vecEuclideanNorm_sq y]
  calc
    vecEuclideanNorm (x + y)
        = Real.sqrt (vecNormSq (x + y)) := rfl
    _ ≤ Real.sqrt
          ((vecEuclideanNorm x + vecEuclideanNorm y) ^ 2) :=
      Real.sqrt_le_sqrt hsq
    _ = vecEuclideanNorm x + vecEuclideanNorm y :=
      Real.sqrt_sq
        (add_nonneg
          (vecEuclideanNorm_nonneg x)
          (vecEuclideanNorm_nonneg y))

end

section
variable (x : Vec d)

theorem norm_le_vecEuclideanNorm :
    ‖x‖ ≤ vecEuclideanNorm x := by
  rw [pi_norm_le_iff_of_nonneg (vecEuclideanNorm_nonneg x)]
  intro i
  exact abs_apply_le_vecEuclideanNorm x i

theorem vecEuclideanNorm_le_sqrt_natCast_mul_norm :
    vecEuclideanNorm x ≤ Real.sqrt d * ‖x‖ := by
  calc
    vecEuclideanNorm x = Real.sqrt (vecNormSq x) := rfl
    _ ≤ Real.sqrt (d * ‖x‖ ^ 2) :=
      Real.sqrt_le_sqrt (by
          rw [vecNormSq_eq_sum_sq]
          calc
            (∑ i : Fin d, x i ^ 2) ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := by
              refine Finset.sum_le_sum ?_
              intro i _hi
              have hi := by
                simpa using norm_le_pi_norm x i
              nlinarith [abs_nonneg (x i), norm_nonneg x, sq_abs (x i)]
            _ = d * ‖x‖ ^ 2 := by simp)
    _ = Real.sqrt d * ‖x‖ := by simp

end

end

/-!
# Internal Hilbert realization of native vectors

Functional-analytic constructions sometimes need the Euclidean norm as the
typeclass norm. This file provides an internal `PiLp 2` realization together
with exact conversions to the native carrier `PDE.Vec`.

The native carrier remains the public ambient-space API. The wrapper in this
file is used only behind the conversion and norm identities below.
-/

/-- Internal Hilbert realization of a native `d`-vector. -/
abbrev HilbertVec (d : ℕ) :=
  PiLp 2 (fun _ : Fin d => ℝ)

section
variable {d : ℕ}

/-- Put a native vector into the internal Hilbert realization. -/
def Vec.toHilbertVec (x : Vec d) : HilbertVec d :=
  WithLp.toLp 2 x

/-- Return an internal Hilbert vector to the native coordinate carrier. -/
def HilbertVec.toVec (x : HilbertVec d) : Vec d :=
  WithLp.ofLp x

@[simp]
theorem HilbertVec.toVec_apply (x : HilbertVec d) i :
    x.toVec i = x i :=
  rfl

@[simp]
theorem HilbertVec.toVec_toHilbertVec (x : Vec d) :
    x.toHilbertVec.toVec = x :=
  rfl

/-- The internal Hilbert norm is exactly the explicit Euclidean norm on the
native carrier. -/
theorem HilbertVec.norm_eq_vecEuclideanNorm (x : HilbertVec d) :
    ‖x‖ = vecEuclideanNorm x.toVec := by
  rw [PiLp.norm_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs, vecEuclideanNorm, vecNormSq_eq_sum_sq, HilbertVec.toVec_apply]

/-- The explicit Euclidean norm of a native vector is the norm of its internal
Hilbert realization. -/
theorem Vec.vecEuclideanNorm_eq_norm_toHilbertVec (x : Vec d) :
    vecEuclideanNorm x = ‖x.toHilbertVec‖ := by
  rw [HilbertVec.norm_eq_vecEuclideanNorm,
    HilbertVec.toVec_toHilbertVec]

end

/-!
# Coordinate basis of the native ambient space

The coordinate basis and its exact dot-product and Euclidean-length formulas.
-/

section
variable {d : ℕ}

/-- The `i`th coordinate basis vector in the native ambient space. -/
def basisVec (i : Fin d) : Vec d :=
  Pi.single i (1 : ℝ)

@[simp]
theorem basisVec_apply (i j : Fin d) :
    basisVec i j = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst h
    simp [basisVec]
  · simp [basisVec, h]

theorem vecDot_basisVec_right x (i : Fin d) :
    vecDot x (basisVec i) = x i := by
  unfold vecDot basisVec
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _hj hji
    simp [hji]
  · intro hi
    simp at hi

/-- Coordinate reconstruction in the native basis. -/
theorem sum_smul_basisVec x :
    ∑ i : Fin d, x i • basisVec i = x := by
  funext j
  simp

end

end PDE
