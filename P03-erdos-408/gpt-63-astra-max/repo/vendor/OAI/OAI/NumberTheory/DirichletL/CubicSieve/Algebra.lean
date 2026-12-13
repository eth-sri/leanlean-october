module

public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Positivity

@[expose] public noncomputable section

namespace OAI.SevenEighths.CubicSieve

section
open scoped Classical

theorem square_eq_star_of_fourth_eq (z : ℂ) (hz : z ^ 4 = z) : z ^ 2 = star z := by
  by_cases h0 : z = 0
  · simp [h0]
  have h3 : z ^ 3 = 1 := by
    apply mul_right_cancel₀ h0
    simpa only [← pow_succ, one_mul] using hz
  have hn := Complex.norm_eq_one_of_pow_eq_one h3 (by decide : (3 : ℕ) ≠ 0)
  change z ^ 2 = starRingEnd ℂ z
  rw [← Complex.inv_eq_conj hn]
  apply mul_right_cancel₀ h0
  rw [inv_mul_cancel₀ h0]
  exact h3

variable {R : Type*} [CommRing R] [Finite Rˣ]

variable (χ : MulChar R ℂ) (hχ : χ ^ 3 = 1) (x : R)
include hχ

omit [Finite Rˣ] in
theorem cubic_fourth_eq :
    χ x ^ 4 = χ x := by
  rw [← MulChar.pow_apply' χ (by decide : (4 : ℕ) ≠ 0), show χ ^ 4 = χ by
    rw [show (4 : ℕ) = 3 + 1 by decide, pow_add, hχ, one_mul, pow_one]]

omit [Finite Rˣ] in
theorem cubic_cube_eq_mask :
    χ (x ^ 3) = if IsUnit x then 1 else 0 := by
  classical
  rw [map_pow, ← MulChar.pow_apply' χ (by decide : (3 : ℕ) ≠ 0), hχ]
  by_cases hx : IsUnit x
  · rfl
  rfl

end

section
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

section
variable (A : Matrix m n ℂ)

def operator : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ m :=
  A.toEuclideanLin.toContinuousLinearMap

omit [DecidableEq m] in
@[simp] theorem operator_apply (x : EuclideanSpace ℂ n) (i : m) :
    operator A x i = ∑ j, A i j * x j := rfl

def squaredNorm : ℝ := ‖operator A‖ ^ 2

end

section
variable (x : EuclideanSpace ℂ n)

def conjugateVector : EuclideanSpace ℂ n :=
  WithLp.toLp 2 fun j => star <| x j

omit [Fintype n] [DecidableEq n] in
@[simp] theorem conjugateVector_apply (j : n) :
    conjugateVector x j = star (x j) := rfl

omit [DecidableEq n] in
@[simp] theorem norm_conjugateVector :
    ‖conjugateVector x‖ = ‖x‖ := by
  apply sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
  simp only [EuclideanSpace.norm_sq_eq, conjugateVector_apply, norm_star]

end

variable (A : Matrix m n ℂ)

omit [DecidableEq m] in
theorem operator_conjugate_apply (x : EuclideanSpace ℂ n) :
    operator (fun i j => star <| A i j) x = conjugateVector (operator A <| conjugateVector x) := by
  ext i
  change (∑ j, star (A i j) * x j) = star (∑ j, A i j * star (x j))
  simp

omit [DecidableEq m] in
theorem operator_conjugate_norm_le :
    ‖operator fun i j => star <| A i j‖ ≤ ‖operator A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ <| norm_nonneg _
  intro x
  rw [operator_conjugate_apply, norm_conjugateVector]
  simpa using operator A |>.le_opNorm <| conjugateVector x

omit [DecidableEq m] in
theorem operator_conjugate_norm :
    ‖operator fun i j => star <| A i j‖ = ‖operator A‖ := by
  apply le_antisymm <| operator_conjugate_norm_le A
  simpa using operator_conjugate_norm_le fun i j => star <| A i j

theorem operator_conjTranspose_norm :
    ‖operator A.conjTranspose‖ = ‖operator A‖ := by
  rw [show operator A.conjTranspose = (operator A).adjoint by
    unfold operator
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_toContinuousLinearMap]]
  exact ContinuousLinearMap.adjoint.norm_map _

theorem squaredNorm_transpose :
    squaredNorm A.transpose = squaredNorm A := by
  unfold squaredNorm
  have h := operator_conjugate_norm A.transpose
  change ‖operator A.conjTranspose‖ = ‖operator A.transpose‖ at h
  rw [operator_conjTranspose_norm] at h
  exact congrArg (· ^ 2) h.symm

theorem squaredNorm_reciprocity (B : Matrix n m ℂ)
    (hrecip : ∀ i j, A i j = B j i) : squaredNorm A = squaredNorm B := by
  rw [show A = B.transpose by ext i j; exact hrecip i j, squaredNorm_transpose]

omit [DecidableEq m] in
theorem energy_le_squaredNorm (c : n → ℂ) :
    (∑ i, ‖∑ j, A i j * c j‖ ^ 2) ≤ squaredNorm A * ∑ j, ‖c j‖ ^ 2 := by
  let x := WithLp.toLp 2 c
  have hs := pow_le_pow_left₀ (norm_nonneg _) (operator A |>.le_opNorm x) 2
  simpa only [squaredNorm, mul_pow, EuclideanSpace.norm_sq_eq, operator_apply, x] using hs

end

section
open scoped Classical
open UniqueFactorizationMonoid
variable {M : Type*} [CommMonoidWithZero M] [UniqueFactorizationMonoid M]
  [NormalizationMonoid M] [Subsingleton Mˣ]

section
variable (x : M)

def firstPart : M :=
  ∏ p ∈ normalizedFactors x |>.toFinset.filter
    fun p => (normalizedFactors x).count p % 3 = 1, p

def secondPart : M :=
  ∏ p ∈ normalizedFactors x |>.toFinset.filter
    fun p => (normalizedFactors x).count p % 3 = 2, p

def cubePart : M :=
  ∏ p ∈ normalizedFactors x |>.toFinset, p ^ ((normalizedFactors x).count p / 3)

end

theorem count_mod_three (k : ℕ) :
    k = (if k % 3 = 1 then 1 else 0) +
      2 * (if k % 3 = 2 then 1 else 0) + 3 * (k / 3) := by
  grind

variable (x : M)

omit [Subsingleton Mˣ] in
private theorem residual_squarefree (r : ℕ) :
    Squarefree (∏ p ∈ normalizedFactors x |>.toFinset.filter
      ((normalizedFactors x).count · % 3 = r), p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    have hp' := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hp).1
    apply irreducible_of_normalized_factor p hp' |>.isRelPrime_iff_not_dvd.mpr
    intro hd
    exact hpq <| normalizedFactors_eq_of_dvd x p hp' q (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hq).1) hd
  · intro p hp
    exact irreducible_of_normalized_factor p
      (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hp).1) |>.squarefree

omit [Subsingleton Mˣ] in
theorem firstPart_squarefree : Squarefree <| firstPart x :=
  residual_squarefree x 1

omit [Subsingleton Mˣ] in
theorem secondPart_squarefree : Squarefree <| secondPart x :=
  residual_squarefree x 2

theorem cubic_factorization (hx : x ≠ 0) :
    x = firstPart x * secondPart x ^ 2 * cubePart x ^ 3 := by
  have hp : (∏ p ∈ normalizedFactors x |>.toFinset,
      p ^ (normalizedFactors x).count p) = x := by
    rw [← Finset.prod_multiset_count]
    exact associated_iff_eq.mp <| prod_normalizedFactors hx
  have hper (p : M) : p ^ (normalizedFactors x).count p =
      (if (normalizedFactors x).count p % 3 = 1 then p else 1) *
      (if (normalizedFactors x).count p % 3 = 2 then p else 1) ^ 2 *
      (p ^ ((normalizedFactors x).count p / 3)) ^ 3 := by
    conv_lhs => rw [count_mod_three <| normalizedFactors x |>.count p]
    rw [pow_add, pow_add, Nat.mul_comm 3, pow_mul]
    split_ifs <;> simp [pow_mul]
  exact Eq.trans hp.symm <| by
      simp_rw [hper]
      simp only [Finset.prod_mul_distrib, Finset.prod_pow]
      simp only [firstPart, secondPart, cubePart, Finset.prod_filter]

end
variable {a b n : Type*} [Fintype a] [Fintype b] [Fintype n]
  [DecidableEq n]

section
variable (A : Matrix a n ℂ)

theorem squaredNorm_nonneg : 0 ≤ squaredNorm A := sq_nonneg _

theorem masked_energy_le (coef phase : n → ℂ)
    (hphase : ∀ j, ‖phase j‖ ≤ 1) :
    (∑ i, ‖∑ j, A i j * (coef j * phase j)‖ ^ 2) ≤
      squaredNorm A * ∑ j, ‖coef j‖ ^ 2 := by
  apply energy_le_squaredNorm A (fun j => coef j * phase j) |>.trans
  apply mul_le_mul_of_nonneg_left _ <| squaredNorm_nonneg A
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul]
  bound

theorem rectangular_block_energy_le (B : Matrix b n ℂ) (coef mask : n → ℂ)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ k j, ‖B k j‖ ≤ 1)
    (hmask : ∀ j, ‖mask j‖ ≤ 1) :
    (∑ k, ∑ i, ‖∑ j, A i j * star (B k j) * coef j * mask j‖ ^ 2) ≤
      min ((Fintype.card b : ℝ) * squaredNorm A)
        ((Fintype.card a : ℝ) * squaredNorm B) * ∑ j, ‖coef j‖ ^ 2 := by
  have hleft :
      (∑ k, ∑ i, ‖∑ j, A i j * star (B k j) * coef j * mask j‖ ^ 2) ≤
        (Fintype.card b : ℝ) * squaredNorm A * ∑ j, ‖coef j‖ ^ 2 := by
    calc
      _ ≤ ∑ k : b, squaredNorm A * ∑ j, ‖coef j‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        have h := masked_energy_le A coef (fun j => star (B k j) * mask j) <| by
          intro j
          rw [norm_mul, norm_star]
          bound
        simpa only [mul_assoc, mul_left_comm, mul_comm] using h
      _ = _ := by simp [mul_assoc]
  have hright :
      (∑ k, ∑ i, ‖∑ j, A i j * star (B k j) * coef j * mask j‖ ^ 2) ≤
        (Fintype.card a : ℝ) * squaredNorm B * ∑ j, ‖coef j‖ ^ 2 := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ i : a, squaredNorm (fun k j => star <| B k j) * ∑ j, ‖coef j‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have h := masked_energy_le (fun k j => star <| B k j) coef
          (fun j => A i j * mask j) <| by
            intro j
            rw [norm_mul]
            bound
        simpa only [mul_assoc, mul_left_comm, mul_comm] using h
      _ = _ := by
        rw [show squaredNorm (fun k j => star <| B k j) = squaredNorm B by
          unfold squaredNorm
          rw [operator_conjugate_norm]]
        simp [mul_assoc]
  rcases le_total ((Fintype.card b : ℝ) * squaredNorm A)
      <| (Fintype.card a : ℝ) * squaredNorm B with h | h
  · rw [min_eq_left h]
    exact hleft
  · rw [min_eq_right h]
    exact hright

end

theorem cube_family_block_energy_le {c : Type*} [Fintype c]
    (A : Matrix a n ℂ) (B : Matrix b n ℂ) (coef : n → ℂ) (mask : c → n → ℂ)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ k j, ‖B k j‖ ≤ 1)
    (hmask : ∀ l j, ‖mask l j‖ ≤ 1) :
    (∑ l, ∑ k, ∑ i, ‖∑ j, A i j * star (B k j) * coef j * mask l j‖ ^ 2) ≤
      (Fintype.card c : ℝ) *
        min ((Fintype.card b : ℝ) * squaredNorm A)
          ((Fintype.card a : ℝ) * squaredNorm B) * ∑ j, ‖coef j‖ ^ 2 := by
  calc
    _ ≤ ∑ l : c, min ((Fintype.card b : ℝ) * squaredNorm A)
        ((Fintype.card a : ℝ) * squaredNorm B) * ∑ j, ‖coef j‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro l _
      exact rectangular_block_energy_le A B coef (mask l) hA hB <| hmask l
    _ = _ := by simp [mul_assoc]

end OAI.SevenEighths.CubicSieve
