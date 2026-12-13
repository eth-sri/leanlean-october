module

public import RoughRegime.Upper

@[expose] public section

noncomputable section

section
/-!
Matrix spectral ingredients and the inverse-only (`N = 0`) specialization of Lemma 5(a).
The determinant-product case of that lemma is deliberately not claimed here.
-/

open scoped Matrix.Norms.L2Operator
open Polynomial RoughRegime.Upper
namespace RoughRegime.MatrixUpper

/-- The `k`th normalized Chebyshev polynomial on the positive interval. -/
def normalizedChebyshev (lo hi : ℝ) (k : ℕ) : ℝ[X] :=
  (Polynomial.Chebyshev.T ℝ (k : ℤ)).comp
    (C (intervalHalfWidth lo hi)⁻¹ * (X - C (intervalCenter lo hi)))

theorem normalizedChebyshev_eval (lo hi x : ℝ) (k : ℕ) :
    (normalizedChebyshev lo hi k).eval x =
      (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval
        ((x - intervalCenter lo hi) / intervalHalfWidth lo hi) := by
  simp [normalizedChebyshev, div_eq_mul_inv, mul_comm]

/-- The Chebyshev coefficient has ℓ² operator norm at most one whenever the matrix spectrum
lies in the interval, exactly the spectral bound used before Lemma 5. -/
theorem matrix_chebyshev_norm_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {M : Matrix n n ℝ} (hM : M.IsHermitian)
    (hSpec : spectrum ℝ M ⊆ Set.Icc lo hi) (k : ℕ) :
    ‖Polynomial.aeval M (normalizedChebyshev lo hi k)‖ ≤ 1 := by
  rw [← cfc_polynomial _ M (Matrix.isHermitian_iff_isSelfAdjoint.mp hM)]
  apply norm_cfc_le (by norm_num)
  intro x hx
  rw [normalizedChebyshev_eval, Real.norm_eq_abs]
  exact chebyshev_abs_le_one (interval_argument_mem hlo hlt (hSpec hx))

/-- Matrix whose entries are independent multivariate polynomial variables. -/
def variableMatrix (n : Type*) : Matrix n n (MvPolynomial (n × n) ℝ) :=
  fun i j => MvPolynomial.X (i, j)

theorem variableMatrix_power_degree {n : Type*} [Fintype n] [DecidableEq n]
    {k : ℕ} (i j : n) :
    ((variableMatrix n ^ k) i j).totalDegree ≤ k := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro a _
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (ih i a) (by simp [variableMatrix]))

theorem variableMatrix_power_eval {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (k : ℕ) (i j : n) :
    MvPolynomial.eval (fun ij : n × n => M ij.1 ij.2) ((variableMatrix n ^ k) i j) =
      (M ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    simp
  | succ k ih =>
    simp only [pow_succ, Matrix.mul_apply, map_sum, map_mul, ih]
    simp [variableMatrix]

/-- Explicit entry polynomial for a univariate polynomial in a matrix. -/
def matrixEntryPolynomial {n : Type*} [Fintype n] [DecidableEq n]
    (q : ℝ[X]) (i j : n) : MvPolynomial (n × n) ℝ :=
  ∑ k ∈ Finset.range (q.natDegree + 1),
    MvPolynomial.C (q.coeff k) * (variableMatrix n ^ k) i j

theorem matrixEntryPolynomial_degree {n : Type*} [Fintype n] [DecidableEq n]
    {q : ℝ[X]} (i j : n) :
    (matrixEntryPolynomial q i j).totalDegree ≤ q.natDegree := by
  unfold matrixEntryPolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k hk
  trans (MvPolynomial.C (q.coeff k) : MvPolynomial (n × n) ℝ).totalDegree +
    ((variableMatrix n ^ k) i j).totalDegree
  · exact MvPolynomial.totalDegree_mul _ _
  trans 0 + k
  · exact Nat.add_le_add (by simp) (variableMatrix_power_degree i j)
  grind

end RoughRegime.MatrixUpper
end

section
/-!
The combined-index coefficient and tail estimates used in Lemma 5(a).
These generic results are separated from the unproved determinant power-series bridge.
-/

namespace RoughRegime.SeriesBounds

theorem weighted_geometric_summable (ν : ℕ) {ρ : ℝ} (hp : 0 < ρ) (h1 : ρ < 1) :
    Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ ν * ρ ^ k) := by
  have hn : ‖ρ‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hp] using h1
  have hraw := summable_pow_mul_geometric_of_norm_lt_one ν hn
  convert ((summable_nat_add_iff 1).mpr hraw).mul_right ρ⁻¹ using 1
  grind

/-- The exact tail bound used in Lemma 5(a), valid in every complete normed space. -/
theorem series_truncation_bound {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℕ → E} (ν m : ℕ) {ρ A : ℝ} (hp : 0 < ρ) (h1 : ρ < 1) (hA : 0 ≤ A)
    (hcoeff : ∀ k : ℕ, ‖f k‖ ≤ A * ((k + 1 : ℕ) : ℝ) ^ ν * ρ ^ k) :
    ‖(∑' k : ℕ, f k) - ∑ k ∈ Finset.range (m + 1), f k‖ ≤
      A * ((m + 1 : ℕ) : ℝ) ^ ν * ρ ^ m *
        ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ ν * ρ ^ k := by
  let w := fun k => ((k + 1 : ℕ) : ℝ) ^ ν * ρ ^ k
  have hw := weighted_geometric_summable ν hp h1
  have hmajor := hw.mul_left A
  have hcoeff' (k : ℕ) : ‖f k‖ ≤ A * w k := by
    grind
  have hnorm :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hcoeff' hmajor
  have htail : (∑' k : ℕ, f k) - ∑ k ∈ Finset.range (m + 1), f k =
      ∑' k : ℕ, f (k + (m + 1)) := by
    have h := (hmajor.of_norm_bounded hcoeff').sum_add_tsum_nat_add (m + 1)
    grind
  have hn0 :=
    (summable_nat_add_iff (f := fun k => ‖f k‖) m).mpr hnorm
  have hn1 :=
    (summable_nat_add_iff (f := fun k => ‖f k‖) (m + 1)).mpr hnorm
  have htmono : (∑' k : ℕ, ‖f (k + (m + 1))‖) ≤ ∑' k : ℕ, ‖f (k + m)‖ := by
    have h := hn0.tsum_eq_zero_add
    simp only [zero_add] at h
    have he : (fun k : ℕ => ‖f (k + 1 + m)‖) = (fun k : ℕ => ‖f (k + (m + 1))‖) := by
      ext k
      congr 2
      omega
    simp [*]
  let C := A * ((m + 1 : ℕ) : ℝ) ^ ν * ρ ^ m
  have htbound (k : ℕ) : ‖f (k + m)‖ ≤ C * w k := by
    apply (hcoeff (k + m)).trans
    have hindex : (k + m + 1 : ℝ) ≤ (m + 1) * (k + 1) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
        (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hpow' : (((k + m + 1 : ℕ) : ℝ)) ^ ν ≤
        ((m + 1 : ℕ) : ℝ) ^ ν * ((k + 1 : ℕ) : ℝ) ^ ν := by
      simpa [mul_pow] using pow_le_pow_left₀ (by positivity : 0 ≤ (k + m + 1 : ℝ)) hindex ν
    have hmul := mul_le_mul_of_nonneg_left hpow' hA
    dsimp [C, w]
    convert mul_le_mul_of_nonneg_right hmul (pow_nonneg hp.le (k + m)) using 1 <;> rw [pow_add] <;> ring
  have hsbound :=
    Summable.tsum_le_tsum htbound hn0 (hw.mul_left C)
  rw [htail]
  apply le_trans (norm_tsum_le_tsum_norm hn1)
  apply le_trans htmono
  apply LE.le.trans_eq hsbound
  rw [tsum_mul_left]

/-- Combined-index Cauchy product. -/
def convolution {R : Type*} [NonUnitalNonAssocSemiring R] (f g : ℕ → R) (k : ℕ) : R :=
  ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, f ij.1 * g ij.2

section
variable {R : Type*} [NormedRing R]

/-- Adding one reciprocal factor increases the polynomial coefficient weight by one.
This proves the counting estimate in Lemma 5(a) without using eigenvalue-defined polynomials. -/
theorem convolution_coefficient_bound
    {f g : ℕ → R} {ν k : ℕ} {ρ A B : ℝ} (hp : 0 < ρ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ i : ℕ, ‖f i‖ ≤ A * ((i + 1 : ℕ) : ℝ) ^ ν * ρ ^ i)
    (hg : ∀ j : ℕ, ‖g j‖ ≤ B * ρ ^ j) :
    ‖convolution f g k‖ ≤ A * B * ((k + 1 : ℕ) : ℝ) ^ (ν + 1) * ρ ^ k := by
  have hterm (ij : ℕ × ℕ) (hij : ij ∈ Finset.HasAntidiagonal.antidiagonal k) :
      ‖f ij.1 * g ij.2‖ ≤ A * B * ((k + 1 : ℕ) : ℝ) ^ ν * ρ ^ k := by
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have hpow : (((ij.1 + 1 : ℕ) : ℝ)) ^ ν ≤ ((k + 1 : ℕ) : ℝ) ^ ν :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast by omega) ν
    have hnorm := (norm_mul_le (f ij.1) (g ij.2)).trans
      (mul_le_mul (hf ij.1) (hg ij.2) (norm_nonneg _) (by positivity))
    refine le_trans hnorm <| Eq.trans_le ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (mul_nonneg hA hB)) (pow_nonneg hp.le k))
    grind
  unfold convolution
  apply le_trans (norm_sum_le _ _)
  apply LE.le.trans_eq (Finset.sum_le_sum hterm)
  simp only [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]; ring

/-- Exact Cauchy product identity used for the scalar factors of Lemma 5(a). -/
theorem convolution_tsum [CompleteSpace R]
    {f g : ℕ → R} (hf : Summable (fun i => ‖f i‖)) (hg : Summable (fun i => ‖g i‖)) :
    ∑' k : ℕ, convolution f g k = (∑' i : ℕ, f i) * ∑' j : ℕ, g j := (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg).symm

end

/-- Form a combined-index product, starting with a distinguished matrix-valued factor. -/
def addFactors {R : Type*} [NonUnitalNonAssocSemiring R] (f : ℕ → R) :
    List (ℕ → R) → ℕ → R
  | [] => f
  | g :: gs => convolution (addFactors f gs) g

/-- Coefficient bound for any finite number of reciprocal-type factors. -/
theorem addFactors_coefficient_bound {R : Type*} [NormedRing R]
    {f : ℕ → R} {gs : List (ℕ → R)} {ρ A B : ℝ} (hp : 0 < ρ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ k : ℕ, ‖f k‖ ≤ A * ρ ^ k)
    (hg : ∀ g ∈ gs, ∀ k : ℕ, ‖g k‖ ≤ B * ρ ^ k) (k : ℕ) :
    ‖addFactors f gs k‖ ≤ A * B ^ gs.length * ((k + 1 : ℕ) : ℝ) ^ gs.length * ρ ^ k := by
  induction gs generalizing k with
  | nil => simpa [addFactors] using hf k
  | cons g gs ih =>
    have hh := convolution_coefficient_bound (k := k) (ρ := ρ)
      (A := A * B ^ gs.length) hp (by positivity) hB
        (fun k =>
        ih (fun q hq => hg q (List.mem_cons_of_mem g hq)) k) (hg g (List.mem_cons_self ..))
    change ‖convolution (addFactors f gs) g k‖ ≤ _
    convert hh using 1
    grind

end RoughRegime.SeriesBounds
end

section
/-!
# Determinant coefficients of the matrix reciprocal kernel

The formal determinant series is built from entry polynomials in the actual
matrix variables. Its kth coefficient has total degree at most k.
-/

open scoped Matrix.Norms.L2Operator
open Polynomial

namespace RoughRegime.MatrixDeterminant

open RoughRegime.Upper RoughRegime.MatrixUpper

section
variable {V n : Type*} [Fintype n] [DecidableEq n]
  (M : Matrix n n (PowerSeries (MvPolynomial V ℝ)))
  (hM : ∀ i j k, (PowerSeries.coeff k (M i j)).totalDegree ≤ k)
  (f g : PowerSeries (MvPolynomial V ℝ))
  (hf : ∀ k, (PowerSeries.coeff k f).totalDegree ≤ k)
  (hg : ∀ k, (PowerSeries.coeff k g).totalDegree ≤ k) (k : ℕ)
include hf hg in
/-- Degree-compatible products of polynomial-valued power series. -/
theorem coeff_totalDegree_mul_le :
    (PowerSeries.coeff k (f * g)).totalDegree ≤ k := by
  rw [PowerSeries.coeff_mul]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro ij hij
  exact (MvPolynomial.totalDegree_mul _ _).trans
    ((Nat.add_le_add (hf ij.1) (hg ij.2)).trans_eq
      (Finset.HasAntidiagonal.mem_antidiagonal.mp hij))

/-- Finite products preserve total degree bounded by the series index. -/
theorem coeff_totalDegree_prod_le {I : Type*} [DecidableEq I]
    {s : Finset I} {f : I → PowerSeries (MvPolynomial V ℝ)}
    (hf : ∀ i ∈ s, ∀ k, (PowerSeries.coeff k (f i)).totalDegree ≤ k) (k : ℕ) :
    (PowerSeries.coeff k (∏ i ∈ s, f i)).totalDegree ≤ k := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs <;> simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    apply coeff_totalDegree_mul_le
    · exact hf a (Finset.mem_insert_self ..)
    grind

include hM

/-- Taking a determinant does not increase the total degree of its kth coefficient. -/
theorem determinant_coefficient_totalDegree_le :
    (PowerSeries.coeff k M.det).totalDegree ≤ k := by
  rw [Matrix.det_apply, map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro σ _
  simp only [Units.smul_def]
  exact (MvPolynomial.totalDegree_smul_le _ _).trans
    (coeff_totalDegree_prod_le (by
      simp [*]) k)

end

/-- Scalar Chebyshev polynomial giving the kth normalized reciprocal-kernel coefficient. -/
def kernelCoefficientPolynomial (lo hi : ℝ) (k : ℕ) : ℝ[X] :=
  C (if k = 0 then 1 else 2 * (-intervalRho lo hi) ^ k) * normalizedChebyshev lo hi k

theorem kernelCoefficientPolynomial_natDegree {lo hi : ℝ} {k : ℕ} :
    (kernelCoefficientPolynomial lo hi k).natDegree ≤ k :=
  (natDegree_C_mul_le _ _).trans (by
      unfold normalizedChebyshev
      apply le_trans natDegree_comp_le
      calc
        _ ≤ k * 1 := by
          apply Nat.mul_le_mul
          · simp
          · exact (natDegree_C_mul_le _ _).trans (by simp)
        _ = k := by simp)

section
variable (lo hi : ℝ) {n : Type*} [Fintype n] [DecidableEq n]

/-- Reciprocal-kernel entry series in independent matrix-entry variables. -/
def variableKernelSeries :
    Matrix n n (PowerSeries (MvPolynomial (n × n) ℝ)) := fun i j =>
  PowerSeries.mk (fun k => matrixEntryPolynomial (kernelCoefficientPolynomial lo hi k) i j)

/-- The determinant coefficient is an actual polynomial in all the matrix entries. -/
def determinantCoefficientPolynomial
    (k : ℕ) : MvPolynomial (n × n) ℝ :=
  PowerSeries.coeff k (variableKernelSeries lo hi (n := n)).det

/-- The actual matrix kernel as a matrix of formal real power series. -/
def kernelSeries
    (M : Matrix n n ℝ) : Matrix n n (PowerSeries ℝ) := fun i j =>
  PowerSeries.mk (fun k => (Polynomial.aeval M (kernelCoefficientPolynomial lo hi k)) i j)

end

variable {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (lo hi x : ℝ)
  (hlo : 0 < lo) (hlt : lo < hi) (hx : x ∈ Set.Icc lo hi) {M : Matrix n n ℝ}
  (hM : M.IsHermitian) (hSpec : spectrum ℝ M ⊆ Set.Icc lo hi) (k : ℕ)

/-- Evaluation of all matrix variables produces the actual kernel entry series. -/
theorem variableKernelSeries_map_eval :
    (PowerSeries.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) (fun ij : n × n => M ij.1 ij.2))).mapMatrix
      (variableKernelSeries lo hi (n := n)) = kernelSeries lo hi M := by
  ext i j k
  change PowerSeries.coeff k ((PowerSeries.map
    (MvPolynomial.eval₂Hom (RingHom.id ℝ) (fun ij : n × n => M ij.1 ij.2)))
      (PowerSeries.mk (fun t => matrixEntryPolynomial (kernelCoefficientPolynomial lo hi t) i j))) = _
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
  change MvPolynomial.eval (fun ij : n × n => M ij.1 ij.2)
    (matrixEntryPolynomial (kernelCoefficientPolynomial lo hi k) i j) = _
  simp only [kernelSeries, PowerSeries.coeff_mk]
  rw [Polynomial.aeval_eq_sum_range]
  unfold matrixEntryPolynomial
  simp only [map_sum, map_mul, MvPolynomial.eval_C, variableMatrix_power_eval,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Scalar series corresponding to one eigenvalue of the reciprocal kernel. -/
def scalarKernelSeries : PowerSeries ℝ :=
  PowerSeries.mk (fun k => (kernelCoefficientPolynomial lo hi k).eval x)

private theorem aeval_diagonal
    (q : ℝ[X]) (d : n → ℝ) :
    Polynomial.aeval (Matrix.diagonal d) q = Matrix.diagonal (fun i => q.eval (d i)) := by
  change Polynomial.aeval ((Matrix.diagonalAlgHom ℝ) d) q = _
  rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_pi_apply]
  rfl

def coefficientMatrix {n : Type*} (k : ℕ) (M : Matrix n n (PowerSeries ℝ)) :
    Matrix n n ℝ := fun i j => PowerSeries.coeff k (M i j)

theorem coefficientMatrix_constant_mul
    (M : Matrix n n (PowerSeries ℝ)) (k : ℕ) :
    coefficientMatrix k ((PowerSeries.C.mapMatrix A) * M) = A * coefficientMatrix k M := by
  ext i j
  simp [coefficientMatrix, Matrix.mul_apply, map_sum, PowerSeries.coeff_C_mul]

theorem coefficientMatrix_mul_constant
    (M : Matrix n n (PowerSeries ℝ)) (k : ℕ) :
    coefficientMatrix k (M * (PowerSeries.C.mapMatrix A)) = coefficientMatrix k M * A := by
  ext i j
  simp [coefficientMatrix, Matrix.mul_apply, map_sum, PowerSeries.coeff_mul_C]

theorem coefficientMatrix_diagonal {n : Type*} [DecidableEq n]
    (d : n → PowerSeries ℝ) (k : ℕ) :
    coefficientMatrix k (Matrix.diagonal d) = Matrix.diagonal (fun i => PowerSeries.coeff k (d i)) := by
  ext i j
  simp only [coefficientMatrix, Matrix.diagonal_apply]
  split_ifs <;> simp

include hM

/-- The actual formal matrix kernel diagonalizes in the same fixed eigenbasis as its argument. -/
theorem kernelSeries_spectral :
    kernelSeries lo hi M =
      (PowerSeries.C.mapMatrix (hM.eigenvectorUnitary : Matrix n n ℝ)) *
      Matrix.diagonal (fun i => scalarKernelSeries lo hi (hM.eigenvalues i)) *
      (PowerSeries.C.mapMatrix (star (hM.eigenvectorUnitary : Matrix n n ℝ))) := by
  ext i j k
  change (coefficientMatrix k (kernelSeries lo hi M)) i j =
    (coefficientMatrix k (_ * _ * _)) i j
  rw [coefficientMatrix_mul_constant, coefficientMatrix_constant_mul, coefficientMatrix_diagonal]
  simp only [coefficientMatrix, kernelSeries, scalarKernelSeries, PowerSeries.coeff_mk]
  have hp := Polynomial.aeval_algHom_apply
    (Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hM.eigenvectorUnitary)
    (Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues))
    (kernelCoefficientPolynomial lo hi k)
  rw [← hM.spectral_theorem, aeval_diagonal] at hp
  simp [*]

/-- The formal determinant is exactly the product of the scalar eigenvalue reciprocal series. -/
theorem kernelSeries_det_spectral :
    (kernelSeries lo hi M).det = ∏ i, scalarKernelSeries lo hi (hM.eigenvalues i) := by
  rw [kernelSeries_spectral lo hi hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hu :
      (PowerSeries.C.mapMatrix (hM.eigenvectorUnitary : Matrix n n ℝ)).det *
      (PowerSeries.C.mapMatrix (star (hM.eigenvectorUnitary : Matrix n n ℝ))).det = 1 := by
    rw [← Matrix.det_mul, ← map_mul]
    rw [Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.property, map_one, Matrix.det_one]
  grind

omit hM
include hlo hlt hx

variable {lo hi x}

/-- Scalar kernel coefficients have the same geometric bound as in the paper. -/
theorem scalarKernelSeries_coefficient_norm_le :
    ‖PowerSeries.coeff k (scalarKernelSeries lo hi x)‖ ≤ 2 * intervalRho lo hi ^ k := by
  have hr := intervalRho_pos hlo hlt
  have ht : |(normalizedChebyshev lo hi k).eval x| ≤ 1 := by
    rw [normalizedChebyshev_eval]
    exact chebyshev_abs_le_one (interval_argument_mem hlo hlt hx)
  simp only [scalarKernelSeries, PowerSeries.coeff_mk, kernelCoefficientPolynomial,
    Polynomial.eval_mul, Polynomial.eval_C]
  by_cases hk : k = 0
  · subst k
    simp [normalizedChebyshev]
  · simp only [hk, ite_false, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow, abs_neg,
      abs_of_pos hr]
    bound

/-- Absolute summability of every scalar eigenvalue kernel. -/
theorem scalarKernelSeries_summable_norm :
    Summable (fun k => ‖PowerSeries.coeff k (scalarKernelSeries lo hi x)‖) := by
  exact Summable.of_nonneg_of_le (fun k => norm_nonneg _)
    (scalarKernelSeries_coefficient_norm_le hlo hlt hx)
      ((summable_geometric_of_lt_one (intervalRho_pos hlo hlt).le
        (intervalRho_lt_one hlo hlt)).mul_left (2 : ℝ))

/-- At z=1 the scalar formal kernel sums to the normalized reciprocal. -/
theorem scalarKernelSeries_tsum :
    (∑' k, PowerSeries.coeff k (scalarKernelSeries lo hi x)) = intervalGeometricMean lo hi / x := by
  rw [(scalarKernelSeries_summable_norm hlo hlt hx).of_norm.tsum_eq_zero_add]
  simp only [scalarKernelSeries, PowerSeries.coeff_mk, kernelCoefficientPolynomial,
    Polynomial.eval_mul, Polynomial.eval_C, Nat.add_one_ne_zero, ite_false,
    normalizedChebyshev_eval]
  norm_num only [Int.natCast_zero, Polynomial.Chebyshev.T_zero, Polynomial.eval_one,
    ite_true, one_mul]
  simp_rw [mul_assoc]
  rw [tsum_mul_left]
  have h := reciprocal_expansion_at_one hlo hlt hx
  unfold reciprocalSeries at h
  simp only [mul_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_tsum, ← Complex.ofReal_ofNat, ← Complex.ofReal_div] at h
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_add, Complex.ofReal_one] using h

omit hlo hlt hx

/-- Absolute convergence is stable under the genuine finite Cauchy product. -/
theorem powerSeries_prod_summable_norm {R I : Type*} [NormedCommRing R] [DecidableEq I]
    {s : Finset I} {f : I → PowerSeries R}
    (hf : ∀ i ∈ s, Summable (fun k => ‖PowerSeries.coeff k (f i)‖)) :
    Summable (fun k => ‖PowerSeries.coeff k (∏ i ∈ s, f i)‖) := by
  induction s using Finset.induction_on with
  | empty =>
    apply summable_of_ne_finset_zero (s := {0})
    intro k hk
    simp only [Finset.mem_singleton] at hk
    simp [*]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    convert summable_norm_sum_mul_antidiagonal_of_summable_norm
        (hf a (Finset.mem_insert_self ..))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))) using 1
    funext k
    rw [PowerSeries.coeff_mul]

/-- The sum of the coefficients of a finite product is the product of their sums. -/
theorem powerSeries_prod_tsum {R I : Type*} [NormedCommRing R] [CompleteSpace R] [DecidableEq I]
    (s : Finset I) (f : I → PowerSeries R)
    (hf : ∀ i ∈ s, Summable (fun k => ‖PowerSeries.coeff k (f i)‖)) :
    (∑' k, PowerSeries.coeff k (∏ i ∈ s, f i)) = ∏ i ∈ s, ∑' k, PowerSeries.coeff k (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hc : (fun k => PowerSeries.coeff k (f a * ∏ i ∈ s, f i)) =
        RoughRegime.SeriesBounds.convolution
          (fun k => PowerSeries.coeff k (f a))
          (fun k => PowerSeries.coeff k (∏ i ∈ s, f i)) := by
      funext k
      exact PowerSeries.coeff_mul k _ _
    rw [hc, RoughRegime.SeriesBounds.convolution_tsum]
    · rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    · simp [*]
    · exact powerSeries_prod_summable_norm
        (fun i hi => hf i (Finset.mem_insert_of_mem hi))

include hlo hlt hM hSpec

/-- Absolute convergence of the actual formal determinant coefficients. -/
theorem kernelSeries_det_summable_norm :
    Summable (fun k => ‖PowerSeries.coeff k (kernelSeries lo hi M).det‖) := by
  rw [kernelSeries_det_spectral lo hi hM]
  apply powerSeries_prod_summable_norm
  intro i _
  exact scalarKernelSeries_summable_norm hlo hlt
    (hSpec (hM.eigenvalues_mem_spectrum_real i))

/-- The actual determinant series sums to the normalized determinant reciprocal. -/
theorem kernelSeries_det_tsum :
    (∑' k, PowerSeries.coeff k (kernelSeries lo hi M).det) =
      intervalGeometricMean lo hi ^ Fintype.card n / M.det := by
  rw [kernelSeries_det_spectral lo hi hM, powerSeries_prod_tsum]
  · simp_rw [scalarKernelSeries_tsum hlo hlt
      (hSpec (hM.eigenvalues_mem_spectrum_real _))]
    rw [Finset.prod_div_distrib]
    simp only [Finset.prod_const, Finset.card_univ]
    rw [hM.det_eq_prod_eigenvalues]
    rfl
  · intro i _
    exact scalarKernelSeries_summable_norm hlo hlt
      (hSpec (hM.eigenvalues_mem_spectrum_real i))

end RoughRegime.MatrixDeterminant
end

section
/-!
# Absolute convergence and exact matrix reciprocal kernel sum

All matrices carry the genuine ℓ² operator norm.
-/

open scoped Matrix.Norms.L2Operator
open Polynomial
namespace RoughRegime.MatrixKernel
open RoughRegime.Upper RoughRegime.MatrixUpper RoughRegime.MatrixDeterminant

variable {n : Type*} [Fintype n] [DecidableEq n] (lo hi : ℝ) (hlo : 0 < lo)
  (hlt : lo < hi) (M : Matrix n n ℝ) (hM : M.IsHermitian)
  (hSpec : spectrum ℝ M ⊆ Set.Icc lo hi) (k : ℕ)

/-- Matrix coefficient of the normalized reciprocal kernel. -/
def matrixKernelCoefficient : Matrix n n ℝ :=
  Polynomial.aeval M (kernelCoefficientPolynomial lo hi k)

include hlo hlt hM hSpec

/-- The matrix coefficients have the paper's geometric operator norm bound. -/
theorem matrixKernelCoefficient_norm_le :
    ‖matrixKernelCoefficient lo hi M k‖ ≤ 2 * intervalRho lo hi ^ k := by
  have hr := intervalRho_pos hlo hlt
  have he : matrixKernelCoefficient lo hi M k =
      (if k = 0 then 1 else 2 * (-intervalRho lo hi) ^ k) •
        Polynomial.aeval M (normalizedChebyshev lo hi k) := by
    simp [matrixKernelCoefficient, kernelCoefficientPolynomial, Algebra.smul_def]
  rw [he, norm_smul]
  by_cases hk : k = 0
  · subst k
    simp only [ite_true, norm_one, one_mul, pow_zero]
    exact (matrix_chebyshev_norm_le_one hlo hlt hM hSpec 0).trans (by norm_num)
  · simp only [hk, ite_false, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow, abs_neg, abs_of_pos hr]
    simpa using mul_le_mul_of_nonneg_left
      (matrix_chebyshev_norm_le_one hlo hlt hM hSpec k)
      (by positivity : 0 ≤ 2 * intervalRho lo hi ^ k)

omit hlo hlt hSpec

/-- Each matrix coefficient is diagonal in the fixed spectral eigenbasis. -/
theorem matrixKernelCoefficient_spectral :
    matrixKernelCoefficient lo hi M k =
      (hM.eigenvectorUnitary : Matrix n n ℝ) *
      Matrix.diagonal (fun i => PowerSeries.coeff k (scalarKernelSeries lo hi (hM.eigenvalues i))) *
      star (hM.eigenvectorUnitary : Matrix n n ℝ) := by
  have he : matrixKernelCoefficient lo hi M k = coefficientMatrix k (kernelSeries lo hi M) := by
    ext i j
    simp only [matrixKernelCoefficient, coefficientMatrix, kernelSeries, PowerSeries.coeff_mk]
  rw [he, kernelSeries_spectral, coefficientMatrix_mul_constant,
    coefficientMatrix_constant_mul, coefficientMatrix_diagonal]

include hlo hlt hSpec

/-- The actual matrix series sums to ḡ M⁻¹. -/
theorem matrixKernelCoefficient_tsum :
    (∑' k, matrixKernelCoefficient lo hi M k) = intervalGeometricMean lo hi • M⁻¹ := by
  have hd : Summable (fun k i => PowerSeries.coeff k (scalarKernelSeries lo hi (hM.eigenvalues i))) := by
    rw [Pi.summable]
    intro i
    exact (scalarKernelSeries_summable_norm hlo hlt
      (hSpec (hM.eigenvalues_mem_spectrum_real i))).of_norm
  have hds : (∑' k, fun i => PowerSeries.coeff k (scalarKernelSeries lo hi (hM.eigenvalues i))) =
      fun i => intervalGeometricMean lo hi / hM.eigenvalues i := by
    funext i
    rw [Pi.tsum_apply hd]
    exact scalarKernelSeries_tsum hlo hlt (hSpec (hM.eigenvalues_mem_spectrum_real i))
  have hdmat := hd.matrix_diagonal
  simp_rw [matrixKernelCoefficient_spectral lo hi M hM]
  rw [(hdmat.mul_left (hM.eigenvectorUnitary : Matrix n n ℝ)).tsum_mul_right,
    hdmat.tsum_mul_left, ← Matrix.diagonal_tsum, hds]
  have matrix_inverse_spectral :
      M⁻¹ = (hM.eigenvectorUnitary : Matrix n n ℝ) *
        Matrix.diagonal (fun i => (hM.eigenvalues i)⁻¹) *
        star (hM.eigenvectorUnitary : Matrix n n ℝ) := by
    let U : Matrix n n ℝ := hM.eigenvectorUnitary
    have hU := Unitary.star_mul_self_of_mem hM.eigenvectorUnitary.property
    have hU' := Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.property
    have hM' : M = U * Matrix.diagonal hM.eigenvalues * star U := by
      simpa only [U, Unitary.conjStarAlgAut_apply, Function.comp_apply,
        RCLike.ofReal_real_eq_id, Function.id_comp] using hM.spectral_theorem
    apply Matrix.inv_eq_left_inv
    change (U * _ * star U) * M = 1
    conv_lhs => arg 2; rw [hM']
    trans U * Matrix.diagonal (fun i => (hM.eigenvalues i)⁻¹) *
        (star U * U) * Matrix.diagonal hM.eigenvalues * star U
    · noncomm_ring
    trans U * (Matrix.diagonal (fun i => (hM.eigenvalues i)⁻¹) *
        Matrix.diagonal hM.eigenvalues) * star U
    · grind
    rw [Matrix.diagonal_mul_diagonal]
    have hd : Matrix.diagonal (fun i => (hM.eigenvalues i)⁻¹ * hM.eigenvalues i) =
        (1 : Matrix n n ℝ) := by
      simp only [inv_mul_cancel₀ ((fun i => ne_of_gt (hlo.trans_le (hSpec (hM.eigenvalues_mem_spectrum_real
        i)).1)) _), Matrix.diagonal_one]
    grind
  rw [matrix_inverse_spectral, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  rfl

end RoughRegime.MatrixKernel
end

section
/-! The exact entry polynomials for the matrix-inverse/determinant product in
Lemma 5(a), with all matrix entries represented as independent variables. -/

namespace RoughRegime.CombinedPolynomial

open MatrixDeterminant MatrixUpper Upper

section
variable {N : ℕ} (n0 : ℕ) (dims : Fin N → ℕ) (lo hi : ℝ) (a b : Fin n0)

abbrev Variables :=
  (Fin n0 × Fin n0) ⊕ ((i : Fin N) × (Fin (dims i) × Fin (dims i)))

def inverseVariableSeries : PowerSeries (MvPolynomial (Variables n0 dims) ℝ) :=
  PowerSeries.map (MvPolynomial.rename
    (fun ab : Fin n0 × Fin n0 => (Sum.inl ab : Variables n0 dims))).toRingHom
    (variableKernelSeries lo hi a b)

def determinantVariableSeries
    (i : Fin N) : PowerSeries (MvPolynomial (Variables n0 dims) ℝ) :=
  PowerSeries.map (MvPolynomial.rename
    (fun ab : Fin (dims i) × Fin (dims i) => (Sum.inr ⟨i, ab⟩ : Variables n0 dims))).toRingHom
    (variableKernelSeries lo hi (n := Fin (dims i))).det

variable {n0}

def combinedVariableSeries : PowerSeries (MvPolynomial (Variables n0 dims) ℝ) :=
  inverseVariableSeries n0 dims lo hi a b * ∏ i, determinantVariableSeries n0 dims lo hi i

def combinedCoefficientPolynomial
    (k : ℕ) : MvPolynomial (Variables n0 dims) ℝ :=
  PowerSeries.coeff k (combinedVariableSeries dims lo hi a b)

end

theorem inverseVariableSeries_degree {N : ℕ} {n0 : ℕ} {dims : Fin N → ℕ} {lo hi : ℝ}
    {a b : Fin n0} (k : ℕ) :
    (PowerSeries.coeff k (inverseVariableSeries n0 dims lo hi a b)).totalDegree ≤ k := by
  rw [inverseVariableSeries, PowerSeries.coeff_map]
  apply (MvPolynomial.totalDegree_rename_le _ _).trans
  simp only [variableKernelSeries, PowerSeries.coeff_mk]
  exact (matrixEntryPolynomial_degree a b).trans (kernelCoefficientPolynomial_natDegree)

theorem determinantVariableSeries_degree {N : ℕ} {n0 : ℕ} {dims : Fin N → ℕ} {lo hi : ℝ}
    {i : Fin N} (k : ℕ) :
    (PowerSeries.coeff k (determinantVariableSeries n0 dims lo hi i)).totalDegree ≤ k := by
  rw [determinantVariableSeries, PowerSeries.coeff_map]
  exact (MvPolynomial.totalDegree_rename_le _ _).trans
    (by
      apply determinant_coefficient_totalDegree_le
      intro i j t
      simp only [variableKernelSeries, PowerSeries.coeff_mk]
      exact (matrixEntryPolynomial_degree i j).trans (kernelCoefficientPolynomial_natDegree))

section
variable {N : ℕ} {n0 : ℕ} (dims : Fin N → ℕ) (lo hi : ℝ) (a b : Fin n0) (m : ℕ)

def truncationEntryPolynomial : MvPolynomial (Variables n0 dims) ℝ :=
  MvPolynomial.C ((intervalGeometricMean lo hi ^ ((∑ i, dims i) + 1))⁻¹) *
    ∑ k ∈ Finset.range (m + 1), combinedCoefficientPolynomial dims lo hi a b k

variable {dims}

theorem truncationEntryPolynomial_degree :
    (truncationEntryPolynomial dims lo hi a b m).totalDegree ≤ m := by
  apply (MvPolynomial.totalDegree_mul _ _).trans
  simp only [MvPolynomial.totalDegree_C, zero_add]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k hk
  have combinedCoefficientPolynomial_degree :
      (combinedCoefficientPolynomial dims lo hi a b k).totalDegree ≤ k := by
    apply coeff_totalDegree_mul_le
    · exact inverseVariableSeries_degree
    · intro j
      exact coeff_totalDegree_prod_le
        (fun i _ => determinantVariableSeries_degree) j
  exact combinedCoefficientPolynomial_degree.trans
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

end

def entryValuation {N : ℕ} {n0 : ℕ} {dims : Fin N → ℕ}
    (M0 : Matrix (Fin n0) (Fin n0) ℝ)
    (M : (i : Fin N) → Matrix (Fin (dims i)) (Fin (dims i)) ℝ) : Variables n0 dims → ℝ
  | Sum.inl ab => M0 ab.1 ab.2
  | Sum.inr ⟨i, ab⟩ => M i ab.1 ab.2

theorem eval_renamed_series {V W : Type*} (f : V → W) (values : W → ℝ)
    (P : PowerSeries (MvPolynomial V ℝ)) :
    PowerSeries.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) values)
      (PowerSeries.map (MvPolynomial.rename f).toRingHom P) =
    PowerSeries.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) (values ∘ f)) P := by
  ext k
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
  change MvPolynomial.eval values (MvPolynomial.rename f (PowerSeries.coeff k P)) = _
  exact MvPolynomial.eval_rename f values _

theorem determinantVariableSeries_eval {N : ℕ} (n0 : ℕ) (dims : Fin N → ℕ) (lo hi : ℝ)
    (M0 : Matrix (Fin n0) (Fin n0) ℝ)
    (M : (i : Fin N) → Matrix (Fin (dims i)) (Fin (dims i)) ℝ) (i : Fin N) :
    PowerSeries.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) (entryValuation M0 M))
      (determinantVariableSeries n0 dims lo hi i) = (kernelSeries lo hi (M i)).det := by
  rw [determinantVariableSeries, eval_renamed_series]
  ext k
  rw [PowerSeries.coeff_map]
  let n := Fin (dims i)
  have he := congrArg (fun f : PowerSeries ℝ => PowerSeries.coeff k f)
    ((PowerSeries.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) (fun ij : n × n => (M i) ij.1 ij.2))).map_det (variableKernelSeries lo hi (n := n)))
  rw [variableKernelSeries_map_eval, PowerSeries.coeff_map] at he
  exact he

variable {N : ℕ} {n0 : ℕ} {dims : Fin N → ℕ} (lo hi : ℝ) (M0 : Matrix (Fin n0) (Fin n0) ℝ)
  (M : (i : Fin N) → Matrix (Fin (dims i)) (Fin (dims i)) ℝ) (a b : Fin n0)

theorem combinedVariableSeries_eval :
    PowerSeries.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) (entryValuation M0 M))
      (combinedVariableSeries dims lo hi a b) =
      kernelSeries lo hi M0 a b * ∏ i, (kernelSeries lo hi (M i)).det := by
  simp only [combinedVariableSeries, map_mul, map_prod,
    (show PowerSeries.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) (entryValuation M0 M))
      (inverseVariableSeries n0 dims lo hi a b) = kernelSeries lo hi M0 a b by
      rw [inverseVariableSeries, eval_renamed_series]
      exact congrArg (fun A => A a b) (variableKernelSeries_map_eval lo hi)), determinantVariableSeries_eval]

theorem combinedCoefficientPolynomial_eval
    (k : ℕ) :
    MvPolynomial.eval (entryValuation M0 M)
      (combinedCoefficientPolynomial dims lo hi a b k) =
      PowerSeries.coeff k (kernelSeries lo hi M0 a b * ∏ i, (kernelSeries lo hi (M i)).det) := by
  have he := congrArg (fun P : PowerSeries ℝ => PowerSeries.coeff k P)
    (combinedVariableSeries_eval lo hi M0 M a b)
  rw [PowerSeries.coeff_map] at he
  exact he

end RoughRegime.CombinedPolynomial
end

section
/-! Operator norm and convergence bridge for the full matrix/determinant
combined-index reciprocal truncation of Lemma 5(a). -/

open scoped Matrix.Norms.L2Operator

namespace RoughRegime.CombinedAnalytic
open RoughRegime.MatrixDeterminant RoughRegime.MatrixKernel RoughRegime.SeriesBounds
open RoughRegime.Upper RoughRegime.CombinedPolynomial

/-- Convert entrywise scalar formal series to a matrix-valued formal series. -/
def matrixSeries {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n (PowerSeries ℝ)) : PowerSeries (Matrix n n ℝ) :=
  PowerSeries.mk (fun k => coefficientMatrix k K)

theorem matrixSeries_coefficient {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n (PowerSeries ℝ)) (k : ℕ) :
    PowerSeries.coeff k (matrixSeries K) = coefficientMatrix k K := PowerSeries.coeff_mk ..

section
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Entrywise multiplication by a scalar series is matrix multiplication by its scalar matrix. -/
theorem matrixSeries_scalar_mul
    (K : Matrix n n (PowerSeries ℝ)) (g : PowerSeries ℝ) :
    matrixSeries (fun i j => K i j * g) =
      matrixSeries K * PowerSeries.map (Matrix.scalar n) g := by
  ext k i j
  simp only [matrixSeries, PowerSeries.coeff_mk, coefficientMatrix, PowerSeries.coeff_mul,
    PowerSeries.coeff_map, Matrix.sum_apply, Matrix.scalar_apply, Matrix.mul_diagonal]

/-- A scalar coefficient embedded as a scalar matrix has the same operator norm. -/
theorem scalarMatrix_coefficient_norm [Nonempty n]
    (g : PowerSeries ℝ) (k : ℕ) :
    ‖PowerSeries.coeff k (PowerSeries.map (Matrix.scalar n) g)‖ = ‖PowerSeries.coeff k g‖ := by
  simp [*]

end

section
variable {N n0 : ℕ} {dims : Fin N → ℕ} (lo hi : ℝ) (M0 : Matrix (Fin n0) (Fin n0) ℝ)
  (M : (i : Fin N) → Matrix (Fin (dims i)) (Fin (dims i)) ℝ)

/-- The genuine matrix/determinant combined generating series. -/
def combinedSeries :
    PowerSeries (Matrix (Fin n0) (Fin n0) ℝ) :=
  matrixSeries (kernelSeries lo hi M0) *
    PowerSeries.map (Matrix.scalar (Fin n0)) (∏ i, (kernelSeries lo hi (M i)).det)

/-- The matrix-valued coefficients evaluate exactly the entry polynomials. -/
theorem combinedSeries_coefficient_entry
    (a b : Fin n0) (k : ℕ) :
    (PowerSeries.coeff k (combinedSeries lo hi M0 M)) a b =
      MvPolynomial.eval (entryValuation M0 M)
        (combinedCoefficientPolynomial dims lo hi a b k) := by
  rw [combinedCoefficientPolynomial_eval, combinedSeries, ← matrixSeries_scalar_mul]
  simp only [matrixSeries, PowerSeries.coeff_mk, coefficientMatrix]

variable {M}

/-- Flatten all reciprocal eigenvalue factors, including zero-dimensional determinant blocks. -/
def eigenvalueSeriesList
    (hM : ∀ i, (M i).IsHermitian) : List (PowerSeries ℝ) :=
  (Finset.univ : Finset ((i : Fin N) × Fin (dims i))).toList.map
    (fun ij => scalarKernelSeries lo hi ((hM ij.1).eigenvalues ij.2))

end

/-- The actual combined series coefficients are the Cauchy products of all eigenvalue kernels. -/
theorem combinedSeries_coefficient_eq_addFactors {N n0 : ℕ} {dims : Fin N → ℕ}
    {lo hi : ℝ} {M0 : Matrix (Fin n0) (Fin n0) ℝ}
    {M : (i : Fin N) → Matrix (Fin (dims i)) (Fin (dims i)) ℝ}
    {hM : ∀ i, (M i).IsHermitian} (k : ℕ) :
    PowerSeries.coeff k (combinedSeries lo hi M0 M) =
      addFactors (matrixKernelCoefficient lo hi M0)
        ((eigenvalueSeriesList lo hi hM).map
          (fun g j => (Matrix.scalar (Fin n0)) (PowerSeries.coeff j g))) k := by
  let f := matrixSeries (kernelSeries lo hi M0)
  let gs := (eigenvalueSeriesList lo hi hM).map (PowerSeries.map (Matrix.scalar (Fin n0)))
  have he :
      addFactors (fun j => PowerSeries.coeff j f)
        (gs.map (fun g j => PowerSeries.coeff j g)) k =
        PowerSeries.coeff k (f * gs.reverse.prod) := by
    induction gs generalizing k with
    | nil => simp [addFactors]
    | cons g gs ih =>
      simp only [List.map_cons, addFactors, List.reverse_cons, List.prod_append,
        List.prod_singleton]
      rw [← mul_assoc, PowerSeries.coeff_mul]
      apply Finset.sum_congr rfl
      simp [*]
  have eigenvalueSeriesList_prod :
      (eigenvalueSeriesList lo hi hM).prod = ∏ i, (kernelSeries lo hi (M i)).det := by
    rw [eigenvalueSeriesList, Finset.prod_map_toList, Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro i _
    exact (kernelSeries_det_spectral lo hi (hM i)).symm
  let n := Fin n0
  let gs := RoughRegime.CombinedAnalytic.eigenvalueSeriesList lo hi hM
  rw [← List.map_reverse, ← map_list_prod, List.prod_reverse, eigenvalueSeriesList_prod] at he
  have hf : (fun j => PowerSeries.coeff j (matrixSeries (kernelSeries lo hi M0))) =
      matrixKernelCoefficient lo hi M0 := by
    funext j
    ext a b
    simp only [matrixSeries, PowerSeries.coeff_mk, coefficientMatrix, kernelSeries,
      matrixKernelCoefficient]
  rw [hf] at he
  have hg : ((eigenvalueSeriesList lo hi hM).map
      (PowerSeries.map (Matrix.scalar (Fin n0)))).map (fun g j => PowerSeries.coeff j g) =
      (eigenvalueSeriesList lo hi hM).map
        (fun g j => (Matrix.scalar (Fin n0)) (PowerSeries.coeff j g)) := by
    simp
  rw [hg] at he
  exact he.symm

variable {N n0 : ℕ} [Nonempty (Fin n0)] {dims : Fin N → ℕ} {lo hi : ℝ} (hlo : 0 < lo)
  (hlt : lo < hi) {M0 : Matrix (Fin n0) (Fin n0) ℝ} (hM0 : M0.IsHermitian)
  (hSpec0 : spectrum ℝ M0 ⊆ Set.Icc lo hi)
  {M : (i : Fin N) → Matrix (Fin (dims i)) (Fin (dims i)) ℝ} (hM : ∀ i, (M i).IsHermitian)
  (hSpec : ∀ i, spectrum ℝ (M i) ⊆ Set.Icc lo hi)
include hlo hlt hM0 hSpec0 hM hSpec in
/-- Full factor-count coefficient bound of Lemma 5(a), in the actual operator norm. -/
theorem combinedSeries_coefficient_norm_le
    (k : ℕ) :
    ‖PowerSeries.coeff k (combinedSeries lo hi M0 M)‖ ≤
      2 ^ ((∑ i, dims i) + 1) * ((k + 1 : ℕ) : ℝ) ^ (∑ i, dims i) * intervalRho lo hi ^ k := by
  rw [combinedSeries_coefficient_eq_addFactors]
  have hg : ∀ g ∈ (eigenvalueSeriesList lo hi hM).map
      (fun g j => (Matrix.scalar (Fin n0)) (PowerSeries.coeff j g)),
      ∀ j, ‖g j‖ ≤ 2 * intervalRho lo hi ^ j := by
    intro g hg j
    rcases List.mem_map.mp hg with ⟨q, hq, rfl⟩
    rcases List.mem_map.mp hq with ⟨ij, _, rfl⟩
    change ‖PowerSeries.coeff j (PowerSeries.map (Matrix.scalar (Fin n0))
      (scalarKernelSeries lo hi ((hM ij.1).eigenvalues ij.2)))‖ ≤ _
    rw [scalarMatrix_coefficient_norm]
    exact scalarKernelSeries_coefficient_norm_le hlo hlt
      (hSpec ij.1 ((hM ij.1).eigenvalues_mem_spectrum_real ij.2)) j
  simpa only [List.length_map, (show (eigenvalueSeriesList lo hi hM).length = ∑ i, dims i by
      simp only [eigenvalueSeriesList, List.length_map, Finset.length_toList, Finset.card_univ,
        Fintype.card_sigma, Fintype.card_fin]), pow_succ, mul_assoc,
    mul_left_comm, mul_comm] using addFactors_coefficient_bound (intervalRho_pos hlo hlt) (by norm_num) (by norm_num)
        (matrixKernelCoefficient_norm_le lo hi hlo hlt M0 hM0 hSpec0) hg k

/-- Scalar matrices commute with coefficient summation. -/
theorem scalarMatrix_tsum {n : Type*} [Fintype n] [DecidableEq n]
    {f : ℕ → ℝ} (hf : Summable f) :
    (∑' k, (Matrix.scalar n) (f k)) = (Matrix.scalar n) (∑' k, f k) := by
  refine (hf.hasSum.map (Matrix.scalar n) ?_).tsum_eq
  change Continuous (fun x : ℝ => Matrix.diagonal (fun _ : n => x))
  fun_prop

include hlo hlt hM hSpec

include hM0 hSpec0

/-- The actual combined generating series sums to ḡ^(ν'+1) times the inverse/determinant target. -/
theorem combinedSeries_tsum :
    (∑' k, PowerSeries.coeff k (combinedSeries lo hi M0 M)) =
      (intervalGeometricMean lo hi ^ ((∑ i, dims i) + 1) / ∏ i, (M i).det) • M0⁻¹ := by
  let D := ∏ i, (kernelSeries lo hi (M i)).det
  have hDn : Summable (fun k => ‖PowerSeries.coeff k D‖) := powerSeries_prod_summable_norm (fun i _ =>
      kernelSeries_det_summable_norm hlo hlt (hM i) (hSpec i))
  have hcoef : (fun k => PowerSeries.coeff k (combinedSeries lo hi M0 M)) =
      convolution (matrixKernelCoefficient lo hi M0)
        (fun k => PowerSeries.coeff k (PowerSeries.map (Matrix.scalar (Fin n0)) D)) := by
    funext k
    rw [combinedSeries, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro ij _
    congr 1
    ext a b
    simp only [matrixSeries, PowerSeries.coeff_mk, coefficientMatrix, kernelSeries,
      matrixKernelCoefficient]
  rw [hcoef, convolution_tsum
    (by
      apply Summable.of_nonneg_of_le (fun k => norm_nonneg _)
        (matrixKernelCoefficient_norm_le lo hi hlo hlt M0 hM0 hSpec0)
      exact (summable_geometric_of_lt_one (intervalRho_pos hlo hlt).le
        (intervalRho_lt_one hlo hlt)).mul_left (2 : ℝ)) (by
          simpa only [scalarMatrix_coefficient_norm] using hDn),
    matrixKernelCoefficient_tsum lo hi hlo hlt M0 hM0 hSpec0]
  simp only [PowerSeries.coeff_map]
  have determinantProduct_tsum :
      (∑' k, PowerSeries.coeff k (∏ i, (kernelSeries lo hi (M i)).det)) =
        intervalGeometricMean lo hi ^ (∑ i, dims i) / ∏ i, (M i).det := by
    rw [powerSeries_prod_tsum]
    · simp_rw [kernelSeries_det_tsum hlo hlt (hM _) (hSpec _), Fintype.card_fin]
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    · intro i _
      exact kernelSeries_det_summable_norm hlo hlt (hM i) (hSpec i)
  rw [scalarMatrix_tsum hDn.of_norm, determinantProduct_tsum,
    Matrix.scalar_apply, ← Matrix.smul_eq_mul_diagonal, smul_smul]
  grind

/-- Finite matrix polynomial with the exact combined-index truncation and normalization. -/
def truncationMatrix {n0 : ℕ} {dims : Fin N → ℕ}
    (lo hi : ℝ) (M0 : Matrix (Fin n0) (Fin n0) ℝ)
    (M : (i : Fin N) → Matrix (Fin (dims i)) (Fin (dims i)) ℝ) (m : ℕ) :
    Matrix (Fin n0) (Fin n0) ℝ :=
  fun a b => MvPolynomial.eval (entryValuation M0 M) (truncationEntryPolynomial dims lo hi a b m)

omit hlo hlt hM0 hSpec0 hM hSpec in
/-- Exact identification of the concrete entry polynomials with the formal combined-index truncation. -/
theorem truncationMatrix_eq_scaled_sum {n0 : ℕ} {dims : Fin N → ℕ}
    (lo hi : ℝ) (M0 : Matrix (Fin n0) (Fin n0) ℝ)
    (M : (i : Fin N) → Matrix (Fin (dims i)) (Fin (dims i)) ℝ) (m : ℕ) :
    truncationMatrix lo hi M0 M m =
      (intervalGeometricMean lo hi ^ ((∑ i, dims i) + 1))⁻¹ •
        ∑ k ∈ Finset.range (m + 1), PowerSeries.coeff k (combinedSeries lo hi M0 M) := by
  ext a b
  have truncationEntryPolynomial_eval :
      MvPolynomial.eval (entryValuation M0 M) (truncationEntryPolynomial dims lo hi a b m) =
        (intervalGeometricMean lo hi ^ ((∑ i, dims i) + 1))⁻¹ *
          ∑ k ∈ Finset.range (m + 1),
            PowerSeries.coeff k (kernelSeries lo hi M0 a b * ∏ i, (kernelSeries lo hi (M i)).det) := by
    simp [truncationEntryPolynomial, combinedCoefficientPolynomial_eval]
  simp only [truncationMatrix, truncationEntryPolynomial_eval, Matrix.smul_apply,
    smul_eq_mul, Matrix.sum_apply, combinedSeries_coefficient_entry,
    combinedCoefficientPolynomial_eval]

/-- Full Lemma 5(a): the arbitrary determinant-product approximation error in operator norm.
Together with `truncationEntryPolynomial_degree`, this proves the matrix polynomial assertion. -/
theorem matrix_determinant_truncation_error
    (m : ℕ) :
    ‖(∏ i, (M i).det)⁻¹ • M0⁻¹ - truncationMatrix lo hi M0 M m‖ ≤
      2 ^ ((∑ i, dims i) + 1) * (intervalGeometricMean lo hi ^ ((∑ i, dims i) + 1))⁻¹ *
        ((m + 1 : ℕ) : ℝ) ^ (∑ i, dims i) * intervalRho lo hi ^ m *
        ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (∑ i, dims i) * intervalRho lo hi ^ k := by
  let ν := ∑ i, dims i
  let α := (intervalGeometricMean lo hi ^ (ν + 1))⁻¹
  have hg : intervalGeometricMean lo hi ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (mul_pos hlo (hlo.trans hlt)))
  have hα : 0 ≤ α := by dsimp [α, intervalGeometricMean]; positivity
  have htarget : (∏ i, (M i).det)⁻¹ • M0⁻¹ =
      α • ∑' k, PowerSeries.coeff k (combinedSeries lo hi M0 M) := by
    rw [combinedSeries_tsum hlo hlt hM0 hSpec0 hM hSpec, smul_smul]
    congr 1
    dsimp [α, ν]
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hg), one_mul]
  rw [htarget, truncationMatrix_eq_scaled_sum]
  change ‖α • _ - α • _‖ ≤ _
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]
  have he := series_truncation_bound ν m (intervalRho_pos hlo hlt) (intervalRho_lt_one hlo hlt)
    (by positivity) (combinedSeries_coefficient_norm_le hlo hlt hM0 hSpec0 hM hSpec)
  nlinarith

end RoughRegime.CombinedAnalytic
end

section
/-!
Cauchy bounds needed for Lemma 5(c). No bounds on derivatives are assumed.
The bounds follow from the function's holomorphicity and its supremum bound.
-/

open Complex Metric
namespace RoughRegime.Cauchy

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- A Banach-valued first derivative Cauchy estimate obtained on complex lines. -/
theorem norm_fderiv_le_div {f : E → F} (hf : Differentiable ℂ f)
    {x : E} {R A : ℝ} (hR : 0 < R)
    (hbound : ∀ y ∈ closedBall x R, ‖f y‖ ≤ A) :
    ‖fderiv ℂ f x‖ ≤ A / R := by
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg
    ((norm_nonneg (f x)).trans (hbound x (mem_closedBall_self hR.le))) hR.le)
  intro v
  by_cases hv : v = 0
  · simp [hv]
  let g : ℂ → F := fun z => f (x + z • v)
  have hg : Differentiable ℂ g := by
    fun_prop
  have hd : deriv g 0 = (fderiv ℂ f x) v := by
    have hline : HasDerivAt (fun z : ℂ => x + z • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
    have hfx : HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • v) := by
      simpa using (hf x).hasFDerivAt
    simpa [g, Function.comp_def] using (hfx.comp_hasDerivAt 0 hline).deriv
  have hc : ‖deriv g 0‖ ≤ A / (R / ‖v‖) := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (div_pos hR (norm_pos_iff.mpr hv)) hg.diffContOnCl
    intro z hz
    apply hbound
    rw [mem_closedBall, dist_eq_norm]
    change ‖x + z • v - x‖ ≤ R
    rw [add_sub_cancel_left, norm_smul]
    have hz' : ‖z‖ = R / ‖v‖ := by simpa [mem_sphere, dist_eq_norm] using hz
    simp [*]
  rw [hd] at hc
  convert hc using 1
  field_simp

section
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [CompleteSpace F] (n : ℕ) (hn : 0 < n) (f : E → F)
  (hf : AnalyticOnNhd ℂ f Set.univ) (x : E) (ε δ A : ℝ)
include hf

/-- Iterating the first derivative estimate on equal-width nested balls. -/
theorem iteratedFDeriv_closedBall_aux
    (hδ : 0 < δ)
    (hbound : ∀ y ∈ closedBall x ((n : ℝ) * δ), ‖f y‖ ≤ A) :
    ‖iteratedFDeriv ℂ n f x‖ ≤ A / δ ^ n := by
  induction n generalizing F A with
  | zero =>
    simp [*]
  | succ n ih =>
    have hgbound : ∀ y ∈ closedBall x ((n : ℝ) * δ), ‖fderiv ℂ f y‖ ≤ A / δ := by
      intro y hy
      apply norm_fderiv_le_div (fun y => (hf y (Set.mem_univ y)).differentiableAt) hδ
      intro z hz
      apply hbound
      rw [mem_closedBall] at *
      have htri := dist_triangle z y x
      push_cast
      linarith
    have h := ih (A := A / δ) (fderiv ℂ f) hf.fderiv hgbound
    rw [norm_iteratedFDeriv_fderiv] at h
    convert h using 1
    rw [pow_succ]
    field_simp

include hn

end

/-- Lemma 5(c) for arbitrary entire analytic maps of complex normed spaces. -/
theorem iteratedFDeriv_direction_bound {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {n : ℕ} (hn : 0 < n) {f : E → F} (hf : AnalyticOnNhd ℂ f Set.univ)
    {x : E} {ε A : ℝ} (hε : 0 < ε)
    (hbound : ∀ y ∈ ball x ε, ‖f y‖ ≤ A) (v : Fin n → E) :
    ‖iteratedFDeriv ℂ n f x v‖ ≤
      A * (n.factorial : ℝ) * (Real.exp 1 / ε) ^ n * ∏ i, ‖v i‖ := by
  have hA := (norm_nonneg (f x)).trans (hbound x (mem_ball_self hε))
  have hnorm : ‖iteratedFDeriv ℂ n f x‖ ≤ A * ((n : ℝ) / ε) ^ n := by
    have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
    have hinner (R : ℝ) (hR : 0 < R) (hRε : R < ε) :
        ‖iteratedFDeriv ℂ n f x‖ ≤ A * ((n : ℝ) / R) ^ n := by
      have h := iteratedFDeriv_closedBall_aux n f hf x (R / n) A (div_pos hR hnreal) (by
        intro y hy
        apply hbound
        rw [mem_closedBall] at hy
        rw [mem_ball]
        have heq : (n : ℝ) * (R / n) = R := by field_simp
        rw [heq] at hy
        exact hy.trans_lt hRε)
      convert h using 1
      simp_rw [div_pow]
      field_simp
    have hc : ContinuousAt (fun R : ℝ => A * ((n : ℝ) / R) ^ n) ε := by
      fun_prop (disch := positivity)
    have hl : Filter.Tendsto (fun R : ℝ => A * ((n : ℝ) / R) ^ n)
        (nhdsWithin ε (Set.Iio ε)) (nhds (A * ((n : ℝ) / ε) ^ n)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hε),
      (self_mem_nhdsWithin : Set.Iio ε ∈ nhdsWithin ε (Set.Iio ε))] with R hR hRε
    bound
  refine (ContinuousMultilinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right (hnorm.trans ?_) (Finset.prod_nonneg (fun i _ => norm_nonneg _)))
  have h := mul_le_mul_of_nonneg_left (show (n : ℝ) ^ n ≤ (n.factorial : ℝ) * Real.exp 1 ^ n by
      have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n)
      have he : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
        simpa using Real.exp_nat_mul 1 n
      nlinarith)
    (div_nonneg hA (pow_nonneg hε.le n))
  convert h using 1 <;> rw [div_pow] <;> ring

/-- Full polynomial statement of Lemma 5(c). The norm on `Fin p → ℂ` is its coordinate
supremum norm, and complex directions include the real directions in the manuscript. -/
theorem polynomial_derivative_bound {p : ℕ} {P : MvPolynomial (Fin p) ℂ}
    {x : Fin p → ℂ} {ε A : ℝ} (hε : 0 < ε)
    (hbound : ∀ y : Fin p → ℂ, ‖y - x‖ < ε → ‖MvPolynomial.eval y P‖ ≤ A)
    {n : ℕ} (hn : 0 < n) (v : Fin n → (Fin p → ℂ)) :
    ‖iteratedFDeriv ℂ n (fun y => MvPolynomial.eval y P) x v‖ ≤
      A * (n.factorial : ℝ) * (Real.exp 1 / ε) ^ n * ∏ i, ‖v i‖ := by
  apply iteratedFDeriv_direction_bound hn (AnalyticOnNhd.eval_mvPolynomial P) hε
  intro y hy
  exact hbound y (by simpa [mem_ball, dist_eq_norm] using hy)

end RoughRegime.Cauchy
end

section
/-! Real derivatives of a real polynomial obey the complex Cauchy bound of Lemma 5(c). -/

namespace RoughRegime.ComplexDerivativeBridge

section
variable {p q : ℕ} (σ : Fin q → Fin p)

def complexMonomial (x : Fin p → ℂ) : ℂ := ∏ i, x (σ i)

def complexSlotMap : (Fin p → ℂ) →L[ℂ] (Fin q → ℂ) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (σ i))

end

@[simp] theorem complexSlotMap_apply {p q : ℕ} (σ : Fin q → Fin p) (x : Fin p → ℂ) (i : Fin q) :
    complexSlotMap σ x i = x (σ i) := rfl

@[fun_prop] theorem complexMonomial_contDiff {p q : ℕ} {σ : Fin q → Fin p} :
    ContDiff ℂ ⊤ (complexMonomial σ) := by unfold complexMonomial; fun_prop

theorem monomial_derivative_ofReal {p q r : ℕ} (σ : Fin q → Fin p)
    (m : Fin p → ℝ) (v : Fin r → Fin p → ℝ) :
    iteratedFDeriv ℂ r (complexMonomial σ) (fun j => (m j : ℂ))
        (fun i j => (v i j : ℂ)) =
      (iteratedFDeriv ℝ r (RoughRegime.PolynomialDerivatives.monomial σ) m v : ℂ) := by
  classical
  have complexMonomial_iteratedFDeriv (σ : Fin q → Fin p) (m : Fin p → ℂ) (v : Fin r → Fin p → ℂ) :
      iteratedFDeriv ℂ r (complexMonomial σ) m v =
        ∑ a : Fin r ↪ Fin q, ∏ j : Fin q,
          if h : j ∈ Set.range a then v (a.toEquivRange.symm ⟨j, h⟩) (σ j) else m (σ j) := by
    classical
    let H := ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin q) ℂ
    have he : complexMonomial σ = H ∘ complexSlotMap σ := by funext x; simp [complexMonomial, H]
    rw [he, (complexSlotMap σ).iteratedFDeriv_comp_right H.contDiff m
      (show (r : WithTop ℕ∞) ≤ ⊤ from le_top), H.iteratedFDeriv_eq]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.iteratedFDeriv, sum_apply,
      ContinuousMultilinearMap.iteratedFDerivComponent_apply, H,
      ContinuousMultilinearMap.mkPiAlgebra_apply, complexSlotMap_apply, Pi.compRightL_apply]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.prod_congr rfl
    intro j _
    split_ifs with h
    · rcases h with ⟨k, rfl⟩
      simp
    rfl
  rw [complexMonomial_iteratedFDeriv, RoughRegime.PolynomialDerivatives.monomial_iteratedFDeriv]
  simp only [Complex.ofReal_sum, Complex.ofReal_prod]
  grind

/-- Canonical complexification of the paper's real polynomial. -/
def complexify {p : ℕ} (F : MvPolynomial (Fin p) ℝ) : MvPolynomial (Fin p) ℂ :=
  MvPolynomial.map Complex.ofRealHom F

theorem complexify_eval_monomials {p : ℕ} (F : MvPolynomial (Fin p) ℝ) :
    (fun x => MvPolynomial.eval x (complexify F)) =
      fun x => ∑ α ∈ F.support, (F.coeff α : ℂ) *
        complexMonomial (RoughRegime.Upper.exponentCoordinates α) x := by
  funext x
  rw [complexify, MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
  apply Finset.sum_congr rfl
  intro α _
  have complex_exponentCoordinates_prod :
      (∏ j, x (RoughRegime.Upper.exponentCoordinates α j)) = ∏ i : Fin p, x i ^ α i := by
    change (∏ j : Fin (Fintype.card (RoughRegime.Upper.ExponentSlots α)),
      x (((Fintype.equivFin (RoughRegime.Upper.ExponentSlots α)).symm j).1)) = _
    rw [Fintype.prod_equiv (Fintype.equivFin (RoughRegime.Upper.ExponentSlots α)).symm
      (fun j => x (((Fintype.equivFin (RoughRegime.Upper.ExponentSlots α)).symm j).1))
      (fun s : RoughRegime.Upper.ExponentSlots α => x s.1) (fun _ => rfl)]
    unfold RoughRegime.Upper.ExponentSlots
    rw [Fintype.prod_sigma]
    simp
  rw [complexMonomial, complex_exponentCoordinates_prod]
  rfl

variable {p r : ℕ} {F : MvPolynomial (Fin p) ℝ} {m : Fin p → ℝ} {ε A : ℝ} (hε : 0 < ε)
  (hA : 0 ≤ A)
  (hbound : ∀ y : Fin p → ℂ, ‖y - (fun j => (m j : ℂ))‖ < ε →
      ‖MvPolynomial.eval y (complexify F)‖ ≤ A) (hr : 0 < r)
include hε hbound hr

/-- Actual real polynomial derivatives satisfy the source Cauchy direction bound. -/
theorem real_polynomial_derivative_bound
    (v : Fin r → Fin p → ℝ) :
    ‖iteratedFDeriv ℝ r (fun x => MvPolynomial.eval x F) m v‖ ≤
      A * (r.factorial : ℝ) * (Real.exp 1 / ε) ^ r * ∏ i, ‖v i‖ := by
  have hc := RoughRegime.Cauchy.polynomial_derivative_bound hε hbound hr (fun i j => (v i j : ℂ))
  have complexify_iteratedFDeriv :
      iteratedFDeriv ℂ r (fun x => MvPolynomial.eval x (complexify F))
          (fun j => (m j : ℂ)) (fun i j => (v i j : ℂ)) =
        (iteratedFDeriv ℝ r (fun x => MvPolynomial.eval x F) m v : ℂ) := by
    rw [complexify_eval_monomials, iteratedFDeriv_fun_sum_apply]
    · rw [RoughRegime.PolynomialDerivatives.polynomial_iteratedFDeriv_monomial_sum]
      simp only [sum_apply, Complex.ofReal_sum, Complex.ofReal_mul]
      apply Finset.sum_congr rfl
      intro α _
      change (iteratedFDeriv ℂ r ((F.coeff α : ℂ) • complexMonomial
        (RoughRegime.Upper.exponentCoordinates α)) _ _) = _
      rw [iteratedFDeriv_const_smul_apply
        ((complexMonomial_contDiff).contDiffAt.of_le (show (r : WithTop ℕ∞) ≤ ⊤ from le_top)), smul_apply, smul_eq_mul, monomial_derivative_ofReal]
    · intro α _
      exact (contDiff_const.mul (complexMonomial_contDiff)).contDiffAt.of_le
        (show (r : WithTop ℕ∞) ≤ ⊤ from le_top)
  rw [complexify_iteratedFDeriv, Complex.norm_real] at hc
  have norm_ofReal_pi (v : Fin p → ℝ) : ‖fun j => (v j : ℂ)‖ = ‖v‖ := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
      intro j
      rw [Complex.norm_real]
      exact norm_le_pi_norm v j
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (fun j => (v j : ℂ)))]
      intro j
      simpa only [Complex.norm_real] using norm_le_pi_norm (fun j => (v j : ℂ)) j
  simpa only [norm_ofReal_pi] using hc

include hA

/-- The corresponding operator norm bound used in Lemma 8. -/
theorem real_polynomial_derivative_norm_bound :
    ‖iteratedFDeriv ℝ r (fun x => MvPolynomial.eval x F) m‖ ≤
      A * (r.factorial : ℝ) * (Real.exp 1 / ε) ^ r := by
  apply ContinuousMultilinearMap.opNorm_le_bound
  · positivity
  · exact real_polynomial_derivative_bound hε hbound hr

end RoughRegime.ComplexDerivativeBridge
end
