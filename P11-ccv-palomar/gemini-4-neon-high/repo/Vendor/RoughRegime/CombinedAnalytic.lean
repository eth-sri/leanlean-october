module

public import RoughRegime.Upper

@[expose] public section

noncomputable section
open scoped BigOperators

namespace RoughRegime.SeriesBounds

lemma weighted_geometric_summable (ν : ℕ) (ρ : ℝ) (hp : 0 < ρ) (h1 : ρ < 1) :
    Summable fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ ν * ρ ^ k := by
  have hn : ‖ρ‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hp] using h1
  have hraw := summable_pow_mul_geometric_of_norm_lt_one ν hn
  have hshift : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ ν * ρ ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr hraw
  exact (hshift.mul_right ρ⁻¹).congr fun k => by
    rw [pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]

theorem series_truncation_bound {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : ℕ → E) (ν m : ℕ) (ρ A : ℝ) (hp : 0 < ρ) (h1 : ρ < 1) (hA : 0 ≤ A)
    (hcoeff : ∀ k : ℕ, ‖f k‖ ≤ A * ((k + 1 : ℕ) : ℝ) ^ ν * ρ ^ k) :
    ‖(∑' k : ℕ, f k) - ∑ k ∈ Finset.range (m + 1), f k‖ ≤
      A * ((m + 1 : ℕ) : ℝ) ^ ν * ρ ^ m *
        ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ ν * ρ ^ k := by
  let w : ℕ → ℝ := fun k => ((k + 1 : ℕ) : ℝ) ^ ν * ρ ^ k
  have hw := weighted_geometric_summable ν ρ hp h1
  have hcoeff' (k : ℕ) : ‖f k‖ ≤ A * w k := by simpa only [w, mul_assoc] using hcoeff k
  have hnorm : Summable fun k => ‖f k‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hcoeff' (hw.mul_left A)
  have hf : Summable f := (hw.mul_left A).of_norm_bounded hcoeff'
  have htail : (∑' k, f k) - ∑ k ∈ Finset.range (m + 1), f k = ∑' k, f (k + (m + 1)) := by
    rw [← hf.sum_add_tsum_nat_add (m + 1)]; abel
  have hn0 : Summable fun k => ‖f (k + m)‖ := (summable_nat_add_iff m).mpr hnorm
  have hn1 : Summable fun k => ‖f (k + (m + 1))‖ := (summable_nat_add_iff (m + 1)).mpr hnorm
  have htmono : (∑' k, ‖f (k + (m + 1))‖) ≤ ∑' k, ‖f (k + m)‖ := by
    rw [hn0.tsum_eq_zero_add]
    have he : (fun k => ‖f (k + 1 + m)‖) = fun k => ‖f (k + (m + 1))‖ := by
      ext k; congr 2; omega
    rw [he]; exact le_add_of_nonneg_left (norm_nonneg _)
  let C := A * ((m + 1 : ℕ) : ℝ) ^ ν * ρ ^ m
  have htbound (k : ℕ) : ‖f (k + m)‖ ≤ C * w k := by
    refine (hcoeff (k + m)).trans ?_
    have hindex : (k + m + 1 : ℝ) ≤ (m + 1) * (k + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]
    have hpow : (((k + m + 1 : ℕ) : ℝ)) ^ ν ≤ ((m + 1 : ℕ) : ℝ) ^ ν * ((k + 1 : ℕ) : ℝ) ^ ν := by
      simpa [mul_pow] using pow_le_pow_left₀ (by positivity : 0 ≤ (k + m + 1 : ℝ)) hindex ν
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hA) (pow_nonneg hp.le (k + m))
    dsimp [C, w]; convert hmul using 1; rw [pow_add]; ring
  rw [htail]
  exact (norm_tsum_le_tsum_norm hn1).trans <| htmono.trans <|
    (Summable.tsum_le_tsum htbound hn0 (hw.mul_left C)).trans_eq (tsum_mul_left)

def convolution {R : Type*} [NonUnitalNonAssocSemiring R] (f g : ℕ → R) (k : ℕ) : R :=
  ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, f ij.1 * g ij.2

theorem convolution_coefficient_bound {R : Type*} [NormedRing R]
    (f g : ℕ → R) (ν k : ℕ) (ρ A B : ℝ) (hp : 0 < ρ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ i : ℕ, ‖f i‖ ≤ A * ((i + 1 : ℕ) : ℝ) ^ ν * ρ ^ i)
    (hg : ∀ j : ℕ, ‖g j‖ ≤ B * ρ ^ j) :
    ‖convolution f g k‖ ≤ A * B * ((k + 1 : ℕ) : ℝ) ^ (ν + 1) * ρ ^ k := by
  refine (norm_sum_le _ _).trans <|
    (Finset.sum_le_sum (g := fun _ => A * B * ((k + 1 : ℕ) : ℝ) ^ ν * ρ ^ k) fun ij hij => ?_).trans_eq
      (by simp only [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]; rw [pow_succ]; ring)
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  have hpow : (((ij.1 + 1 : ℕ) : ℝ)) ^ ν ≤ ((k + 1 : ℕ) : ℝ) ^ ν :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : ij.1 + 1 ≤ k + 1)) ν
  calc ‖f ij.1 * g ij.2‖
    _ ≤ (A * ((ij.1 + 1 : ℕ) : ℝ) ^ ν * ρ ^ ij.1) * (B * ρ ^ ij.2) :=
        (norm_mul_le _ _).trans (mul_le_mul (hf ij.1) (hg ij.2) (norm_nonneg _) (by positivity))
    _ = A * B * ((ij.1 + 1 : ℕ) : ℝ) ^ ν * ρ ^ k := by rw [← he, pow_add]; ring
    _ ≤ _ := by gcongr

theorem convolution_tsum {R : Type*} [NormedRing R] [CompleteSpace R]
    (f g : ℕ → R) (hf : Summable fun i => ‖f i‖) (hg : Summable fun i => ‖g i‖) :
    ∑' k : ℕ, convolution f g k = (∑' i : ℕ, f i) * ∑' j : ℕ, g j :=
  (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg).symm

def addFactors {R : Type*} [NonUnitalNonAssocSemiring R] (f : ℕ → R) : List (ℕ → R) → ℕ → R
  | [] => f
  | g :: gs => convolution (addFactors f gs) g

theorem addFactors_coefficient_bound {R : Type*} [NormedRing R]
    (f : ℕ → R) (gs : List (ℕ → R)) (ρ A B : ℝ) (hp : 0 < ρ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ k : ℕ, ‖f k‖ ≤ A * ρ ^ k) (hg : ∀ g ∈ gs, ∀ k : ℕ, ‖g k‖ ≤ B * ρ ^ k) (k : ℕ) :
    ‖addFactors f gs k‖ ≤ A * B ^ gs.length * ((k + 1 : ℕ) : ℝ) ^ gs.length * ρ ^ k := by
  induction gs generalizing k with
  | nil => simpa [addFactors] using hf k
  | cons g gs ih =>
    have hh := convolution_coefficient_bound (addFactors f gs) g gs.length k ρ
      (A * B ^ gs.length) B hp (by positivity) hB
      (fun j => ih (fun q hq => hg q (List.mem_cons_of_mem g hq)) j) (hg g (List.mem_cons_self ..))
    change ‖convolution (addFactors f gs) g k‖ ≤ _
    convert hh using 1; simp only [List.length_cons, pow_succ]; ring

end RoughRegime.SeriesBounds

namespace RoughRegime.MatrixUpper
open scoped Matrix.Norms.L2Operator
open Polynomial RoughRegime.Upper

def normalizedChebyshev (lo hi : ℝ) (k : ℕ) : ℝ[X] :=
  (Polynomial.Chebyshev.T ℝ (k : ℤ)).comp
    (C (intervalHalfWidth lo hi)⁻¹ * (X - C (intervalCenter lo hi)))

lemma normalizedChebyshev_natDegree (lo hi : ℝ) (k : ℕ) :
    (normalizedChebyshev lo hi k).natDegree ≤ k :=
  natDegree_comp_le.trans <| (Nat.mul_le_mul (n₂ := k) (m₂ := 1)
    (by simp [Polynomial.Chebyshev.natDegree_T])
    ((natDegree_C_mul_le _ _).trans (by simp))).trans_eq (mul_one k)

lemma normalizedChebyshev_eval (lo hi x : ℝ) (k : ℕ) :
    (normalizedChebyshev lo hi k).eval x =
      (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval ((x - intervalCenter lo hi) / intervalHalfWidth lo hi) := by
  simp [normalizedChebyshev, div_eq_mul_inv, mul_comm]

theorem matrix_chebyshev_norm_le_one {n : Type*} [Fintype n] [DecidableEq n]
    (lo hi : ℝ) (hlo : 0 < lo) (hlt : lo < hi) (M : Matrix n n ℝ) (hM : M.IsHermitian)
    (hSpec : spectrum ℝ M ⊆ Set.Icc lo hi) (k : ℕ) :
    ‖Polynomial.aeval M (normalizedChebyshev lo hi k)‖ ≤ 1 := by
  rw [← cfc_polynomial _ M (Matrix.isHermitian_iff_isSelfAdjoint.mp hM)]
  refine norm_cfc_le (by norm_num) fun x hx => ?_
  rw [normalizedChebyshev_eval, Real.norm_eq_abs]
  exact chebyshev_abs_le_one _ (interval_argument_mem lo hi x hlo hlt (hSpec hx)) k

def variableMatrix (n : Type*) : Matrix n n (MvPolynomial (n × n) ℝ) :=
  fun i j => MvPolynomial.X (i, j)

lemma variableMatrix_power_degree {n : Type*} [Fintype n] [DecidableEq n] (k : ℕ) (i j : n) :
    ((variableMatrix n ^ k) i j).totalDegree ≤ k := by
  induction k generalizing i j with
  | zero => simp only [pow_zero, Matrix.one_apply]; split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact MvPolynomial.totalDegree_finsetSum_le fun a _ =>
      (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (ih i a) (by simp [variableMatrix]))

lemma variableMatrix_power_eval {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (k : ℕ) (i j : n) :
    MvPolynomial.eval (fun ij : n × n => M ij.1 ij.2) ((variableMatrix n ^ k) i j) = (M ^ k) i j := by
  induction k generalizing i j with
  | zero => simp only [pow_zero, Matrix.one_apply]; split_ifs <;> simp
  | succ k ih => simp [pow_succ, Matrix.mul_apply, ih, variableMatrix]

def matrixEntryPolynomial {n : Type*} [Fintype n] [DecidableEq n]
    (q : ℝ[X]) (i j : n) : MvPolynomial (n × n) ℝ :=
  ∑ k ∈ Finset.range (q.natDegree + 1), MvPolynomial.C (q.coeff k) * (variableMatrix n ^ k) i j

lemma matrixEntryPolynomial_degree {n : Type*} [Fintype n] [DecidableEq n]
    (q : ℝ[X]) (i j : n) : (matrixEntryPolynomial q i j).totalDegree ≤ q.natDegree :=
  MvPolynomial.totalDegree_finsetSum_le fun k hk =>
    (MvPolynomial.totalDegree_mul _ _).trans <|
      (Nat.add_le_add (b := 0) (by simp) (variableMatrix_power_degree k i j)).trans
        (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hk))

lemma matrixEntryPolynomial_eval {n : Type*} [Fintype n] [DecidableEq n]
    (q : ℝ[X]) (M : Matrix n n ℝ) (i j : n) :
    MvPolynomial.eval (fun ij : n × n => M ij.1 ij.2) (matrixEntryPolynomial q i j) =
      (Polynomial.aeval M q) i j := by
  rw [Polynomial.aeval_eq_sum_range]
  simp [matrixEntryPolynomial, variableMatrix_power_eval, Matrix.sum_apply]

end RoughRegime.MatrixUpper

namespace RoughRegime.MatrixDeterminant
open scoped Matrix.Norms.L2Operator
open Polynomial RoughRegime.Upper RoughRegime.MatrixUpper

theorem coeff_totalDegree_mul_le {V : Type*} (f g : PowerSeries (MvPolynomial V ℝ))
    (hf : ∀ k, (PowerSeries.coeff k f).totalDegree ≤ k)
    (hg : ∀ k, (PowerSeries.coeff k g).totalDegree ≤ k) (k : ℕ) :
    (PowerSeries.coeff k (f * g)).totalDegree ≤ k := by
  rw [PowerSeries.coeff_mul]
  exact MvPolynomial.totalDegree_finsetSum_le fun ij hij =>
    (MvPolynomial.totalDegree_mul _ _).trans
      ((Nat.add_le_add (hf ij.1) (hg ij.2)).trans_eq (Finset.HasAntidiagonal.mem_antidiagonal.mp hij))

theorem coeff_totalDegree_prod_le {V I : Type*} [DecidableEq I]
    (s : Finset I) (f : I → PowerSeries (MvPolynomial V ℝ))
    (hf : ∀ i ∈ s, ∀ k, (PowerSeries.coeff k (f i)).totalDegree ≤ k) (k : ℕ) :
    (PowerSeries.coeff k (∏ i ∈ s, f i)).totalDegree ≤ k := by
  induction s using Finset.induction_on generalizing k with
  | empty => simp only [Finset.prod_empty, PowerSeries.coeff_one]; split_ifs <;> simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeff_totalDegree_mul_le _ _ (hf a (Finset.mem_insert_self ..))
      (fun j => ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) j) k

def kernelCoefficientPolynomial (lo hi : ℝ) (k : ℕ) : ℝ[X] :=
  C (if k = 0 then 1 else 2 * (-intervalRho lo hi) ^ k) * normalizedChebyshev lo hi k

lemma kernelCoefficientPolynomial_natDegree (lo hi : ℝ) (k : ℕ) :
    (kernelCoefficientPolynomial lo hi k).natDegree ≤ k :=
  (natDegree_C_mul_le _ _).trans (normalizedChebyshev_natDegree lo hi k)

def variableKernelSeries (lo hi : ℝ) {n : Type*} [Fintype n] [DecidableEq n] :
    Matrix n n (PowerSeries (MvPolynomial (n × n) ℝ)) := fun i j =>
  PowerSeries.mk fun k => matrixEntryPolynomial (kernelCoefficientPolynomial lo hi k) i j

def determinantCoefficientPolynomial (lo hi : ℝ) {n : Type*} [Fintype n] [DecidableEq n]
    (k : ℕ) : MvPolynomial (n × n) ℝ :=
  PowerSeries.coeff k (variableKernelSeries lo hi (n := n)).det

theorem determinantCoefficientPolynomial_totalDegree {n : Type*} [Fintype n] [DecidableEq n]
    (lo hi : ℝ) (k : ℕ) :
    (determinantCoefficientPolynomial lo hi (n := n) k).totalDegree ≤ k := by
  rw [determinantCoefficientPolynomial, Matrix.det_apply, map_sum]
  exact MvPolynomial.totalDegree_finsetSum_le fun σ _ =>
    (MvPolynomial.totalDegree_smul_le _ _).trans <|
      coeff_totalDegree_prod_le Finset.univ _ (fun i _ t => by
        simp only [variableKernelSeries, PowerSeries.coeff_mk]
        exact (matrixEntryPolynomial_degree _ _ _).trans (kernelCoefficientPolynomial_natDegree lo hi t)) k

def kernelSeries (lo hi : ℝ) {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : Matrix n n (PowerSeries ℝ) := fun i j =>
  PowerSeries.mk fun k => (Polynomial.aeval M (kernelCoefficientPolynomial lo hi k)) i j

theorem variableKernelSeries_map_eval {n : Type*} [Fintype n] [DecidableEq n]
    (lo hi : ℝ) (M : Matrix n n ℝ) :
    (PowerSeries.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) (fun ij : n × n => M ij.1 ij.2))).mapMatrix
      (variableKernelSeries lo hi (n := n)) = kernelSeries lo hi M := by
  ext i j k
  change PowerSeries.coeff k (PowerSeries.map
    (MvPolynomial.eval₂Hom (RingHom.id ℝ) (fun ij : n × n => M ij.1 ij.2))
    (variableKernelSeries lo hi i j)) = _
  rw [PowerSeries.coeff_map]
  simp only [variableKernelSeries, kernelSeries, PowerSeries.coeff_mk]
  exact matrixEntryPolynomial_eval _ M i j

theorem determinantCoefficientPolynomial_eval {n : Type*} [Fintype n] [DecidableEq n]
    (lo hi : ℝ) (M : Matrix n n ℝ) (k : ℕ) :
    MvPolynomial.eval (fun ij : n × n => M ij.1 ij.2)
      (determinantCoefficientPolynomial lo hi (n := n) k) =
      PowerSeries.coeff k (kernelSeries lo hi M).det := by
  have he := congrArg (PowerSeries.coeff (R := ℝ) k)
    ((PowerSeries.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) (fun ij : n × n => M ij.1 ij.2))).map_det
      (variableKernelSeries lo hi (n := n)))
  rw [variableKernelSeries_map_eval, PowerSeries.coeff_map] at he
  exact he

def scalarKernelSeries (lo hi x : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k => (kernelCoefficientPolynomial lo hi k).eval x

def coefficientMatrix {n : Type*} (k : ℕ) (M : Matrix n n (PowerSeries ℝ)) : Matrix n n ℝ :=
  fun i j => PowerSeries.coeff k (M i j)

theorem coefficientMatrix_constant_mul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (M : Matrix n n (PowerSeries ℝ)) (k : ℕ) :
    coefficientMatrix k ((PowerSeries.C.mapMatrix A) * M) = A * coefficientMatrix k M := by
  ext i j; simp [coefficientMatrix, Matrix.mul_apply, map_sum, PowerSeries.coeff_C_mul]

theorem coefficientMatrix_mul_constant {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (M : Matrix n n (PowerSeries ℝ)) (k : ℕ) :
    coefficientMatrix k (M * (PowerSeries.C.mapMatrix A)) = coefficientMatrix k M * A := by
  ext i j; simp [coefficientMatrix, Matrix.mul_apply, map_sum, PowerSeries.coeff_mul_C]

theorem coefficientMatrix_diagonal {n : Type*} [DecidableEq n]
    (d : n → PowerSeries ℝ) (k : ℕ) :
    coefficientMatrix k (Matrix.diagonal d) = Matrix.diagonal fun i => PowerSeries.coeff k (d i) := by
  ext i j; simp only [coefficientMatrix, Matrix.diagonal_apply]; split_ifs <;> simp

theorem kernelSeries_spectral {n : Type*} [Fintype n] [DecidableEq n]
    (lo hi : ℝ) (M : Matrix n n ℝ) (hM : M.IsHermitian) :
    kernelSeries lo hi M =
      (PowerSeries.C.mapMatrix (hM.eigenvectorUnitary : Matrix n n ℝ)) *
      Matrix.diagonal (fun i => scalarKernelSeries lo hi (hM.eigenvalues i)) *
      (PowerSeries.C.mapMatrix (star (hM.eigenvectorUnitary : Matrix n n ℝ))) := by
  ext i j k
  change (coefficientMatrix k (kernelSeries lo hi M)) i j = (coefficientMatrix k (_ * _ * _)) i j
  rw [coefficientMatrix_mul_constant, coefficientMatrix_constant_mul, coefficientMatrix_diagonal]
  simp only [coefficientMatrix, kernelSeries, scalarKernelSeries, PowerSeries.coeff_mk]
  have hp := Polynomial.aeval_algHom_apply
    (Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hM.eigenvectorUnitary)
    (Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues)) (kernelCoefficientPolynomial lo hi k)
  rw [← hM.spectral_theorem] at hp
  have hdiag : Polynomial.aeval (Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues))
      (kernelCoefficientPolynomial lo hi k) =
      Matrix.diagonal fun i => (kernelCoefficientPolynomial lo hi k).eval (hM.eigenvalues i) := by
    change Polynomial.aeval ((Matrix.diagonalAlgHom ℝ) hM.eigenvalues) _ = _
    rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_pi_apply]; rfl
  rw [hdiag] at hp
  exact congrArg (fun A : Matrix n n ℝ => A i j) (by simpa [Unitary.conjStarAlgAut_apply] using hp)

theorem kernelSeries_det_spectral {n : Type*} [Fintype n] [DecidableEq n]
    (lo hi : ℝ) (M : Matrix n n ℝ) (hM : M.IsHermitian) :
    (kernelSeries lo hi M).det = ∏ i, scalarKernelSeries lo hi (hM.eigenvalues i) := by
  rw [kernelSeries_spectral lo hi M hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hu : (PowerSeries.C.mapMatrix (hM.eigenvectorUnitary : Matrix n n ℝ)).det *
      (PowerSeries.C.mapMatrix (star (hM.eigenvectorUnitary : Matrix n n ℝ))).det = 1 := by
    rw [← Matrix.det_mul, ← map_mul, Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.property,
      map_one, Matrix.det_one]
  linear_combination (∏ i, scalarKernelSeries lo hi (hM.eigenvalues i)) * hu

theorem scalarKernelSeries_coefficient_norm_le (lo hi x : ℝ) (hlo : 0 < lo)
    (hlt : lo < hi) (hx : x ∈ Set.Icc lo hi) (k : ℕ) :
    ‖PowerSeries.coeff k (scalarKernelSeries lo hi x)‖ ≤ 2 * intervalRho lo hi ^ k := by
  have hr := intervalRho_pos lo hi hlo hlt
  have ht : |(normalizedChebyshev lo hi k).eval x| ≤ 1 := by
    rw [normalizedChebyshev_eval]; exact chebyshev_abs_le_one _ (interval_argument_mem lo hi x hlo hlt hx) k
  simp only [scalarKernelSeries, PowerSeries.coeff_mk, kernelCoefficientPolynomial,
    Polynomial.eval_mul, Polynomial.eval_C]
  by_cases hk : k = 0
  · subst k; simp [normalizedChebyshev]
  · simp only [hk, ite_false, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_pow, abs_neg, abs_of_pos hr]
    simpa using mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * intervalRho lo hi ^ k)

theorem scalarKernelSeries_summable_norm (lo hi x : ℝ) (hlo : 0 < lo)
    (hlt : lo < hi) (hx : x ∈ Set.Icc lo hi) :
    Summable fun k => ‖PowerSeries.coeff k (scalarKernelSeries lo hi x)‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (scalarKernelSeries_coefficient_norm_le lo hi x hlo hlt hx)
    ((summable_geometric_of_lt_one (intervalRho_pos lo hi hlo hlt).le
      (intervalRho_lt_one lo hi hlo hlt)).mul_left 2)

theorem scalarKernelSeries_tsum (lo hi x : ℝ) (hlo : 0 < lo)
    (hlt : lo < hi) (hx : x ∈ Set.Icc lo hi) :
    (∑' k, PowerSeries.coeff k (scalarKernelSeries lo hi x)) = intervalGeometricMean lo hi / x := by
  rw [(scalarKernelSeries_summable_norm lo hi x hlo hlt hx).of_norm.tsum_eq_zero_add]
  simp only [scalarKernelSeries, PowerSeries.coeff_mk, kernelCoefficientPolynomial,
    Polynomial.eval_mul, Polynomial.eval_C, Nat.add_one_ne_zero, ite_false, normalizedChebyshev_eval]
  norm_num only [Int.natCast_zero, Polynomial.Chebyshev.T_zero, Polynomial.eval_one, ite_true, one_mul]
  simp_rw [mul_assoc]; rw [tsum_mul_left]
  exact reciprocal_real_series lo hi x hlo hlt hx

theorem powerSeries_prod_summable_norm {R I : Type*} [NormedCommRing R] [DecidableEq I]
    (s : Finset I) (f : I → PowerSeries R)
    (hf : ∀ i ∈ s, Summable fun k => ‖PowerSeries.coeff k (f i)‖) :
    Summable fun k => ‖PowerSeries.coeff k (∏ i ∈ s, f i)‖ := by
  induction s using Finset.induction_on with
  | empty => exact summable_of_ne_finset_zero (s := {0}) fun k hk => by simp [PowerSeries.coeff_one, Finset.mem_singleton.not.mp hk]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    convert summable_norm_sum_mul_antidiagonal_of_summable_norm
      (hf a (Finset.mem_insert_self ..)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) using 1
    funext k; rw [PowerSeries.coeff_mul]

theorem powerSeries_prod_tsum {R I : Type*} [NormedCommRing R] [CompleteSpace R] [DecidableEq I]
    (s : Finset I) (f : I → PowerSeries R)
    (hf : ∀ i ∈ s, Summable fun k => ‖PowerSeries.coeff k (f i)‖) :
    (∑' k, PowerSeries.coeff k (∏ i ∈ s, f i)) = ∏ i ∈ s, ∑' k, PowerSeries.coeff k (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [PowerSeries.coeff_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hc : (fun k => PowerSeries.coeff k (f a * ∏ i ∈ s, f i)) =
        SeriesBounds.convolution (fun k => PowerSeries.coeff k (f a))
          (fun k => PowerSeries.coeff k (∏ i ∈ s, f i)) := funext fun k => PowerSeries.coeff_mul k _ _
    rw [hc, SeriesBounds.convolution_tsum _ _ (hf a (Finset.mem_insert_self ..))
      (powerSeries_prod_summable_norm s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem kernelSeries_det_summable_norm {n : Type*} [Fintype n] [DecidableEq n]
    (lo hi : ℝ) (hlo : 0 < lo) (hlt : lo < hi) (M : Matrix n n ℝ) (hM : M.IsHermitian)
    (hSpec : spectrum ℝ M ⊆ Set.Icc lo hi) :
    Summable fun k => ‖PowerSeries.coeff k (kernelSeries lo hi M).det‖ := by
  rw [kernelSeries_det_spectral lo hi M hM]
  exact powerSeries_prod_summable_norm _ _ fun i _ =>
    scalarKernelSeries_summable_norm lo hi _ hlo hlt (hSpec (hM.eigenvalues_mem_spectrum_real i))

theorem kernelSeries_det_tsum {n : Type*} [Fintype n] [DecidableEq n]
    (lo hi : ℝ) (hlo : 0 < lo) (hlt : lo < hi) (M : Matrix n n ℝ) (hM : M.IsHermitian)
    (hSpec : spectrum ℝ M ⊆ Set.Icc lo hi) :
    (∑' k, PowerSeries.coeff k (kernelSeries lo hi M).det) =
      intervalGeometricMean lo hi ^ Fintype.card n / M.det := by
  rw [kernelSeries_det_spectral lo hi M hM, powerSeries_prod_tsum _ _ fun i _ =>
    scalarKernelSeries_summable_norm lo hi _ hlo hlt (hSpec (hM.eigenvalues_mem_spectrum_real i))]
  simp_rw [scalarKernelSeries_tsum lo hi _ hlo hlt (hSpec (hM.eigenvalues_mem_spectrum_real _))]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, hM.det_eq_prod_eigenvalues]; rfl

end RoughRegime.MatrixDeterminant

namespace RoughRegime.MatrixKernel
open scoped Matrix.Norms.L2Operator
open Polynomial RoughRegime.Upper RoughRegime.MatrixUpper RoughRegime.MatrixDeterminant

def matrixKernelCoefficient {n : Type*} [Fintype n] [DecidableEq n]
    (lo hi : ℝ) (M : Matrix n n ℝ) (k : ℕ) : Matrix n n ℝ :=
  Polynomial.aeval M (kernelCoefficientPolynomial lo hi k)

theorem matrixKernelCoefficient_norm_le {n : Type*} [Fintype n] [DecidableEq n]
    (lo hi : ℝ) (hlo : 0 < lo) (hlt : lo < hi) (M : Matrix n n ℝ) (hM : M.IsHermitian)
    (hSpec : spectrum ℝ M ⊆ Set.Icc lo hi) (k : ℕ) :
    ‖matrixKernelCoefficient lo hi M k‖ ≤ 2 * intervalRho lo hi ^ k := by
  have hr := intervalRho_pos lo hi hlo hlt
  have he : matrixKernelCoefficient lo hi M k =
      (if k = 0 then 1 else 2 * (-intervalRho lo hi) ^ k) •
        Polynomial.aeval M (normalizedChebyshev lo hi k) := by
    simp [matrixKernelCoefficient, kernelCoefficientPolynomial, Algebra.smul_def]
  rw [he, norm_smul]
  by_cases hk : k = 0
  · subst k; simpa using (matrix_chebyshev_norm_le_one lo hi hlo hlt M hM hSpec 0).trans (by norm_num)
  · simp only [hk, ite_false, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_pow, abs_neg, abs_of_pos hr]
    simpa using mul_le_mul_of_nonneg_left (matrix_chebyshev_norm_le_one lo hi hlo hlt M hM hSpec k)
      (by positivity : 0 ≤ 2 * intervalRho lo hi ^ k)

theorem matrixKernelCoefficient_tsum {n : Type*} [Fintype n] [DecidableEq n]
    (lo hi : ℝ) (hlo : 0 < lo) (hlt : lo < hi) (M : Matrix n n ℝ) (hM : M.IsHermitian)
    (hSpec : spectrum ℝ M ⊆ Set.Icc lo hi) :
    (∑' k, matrixKernelCoefficient lo hi M k) = intervalGeometricMean lo hi • M⁻¹ := by
  have hspec_k (k : ℕ) : matrixKernelCoefficient lo hi M k =
      (hM.eigenvectorUnitary : Matrix n n ℝ) *
      Matrix.diagonal (fun i => PowerSeries.coeff k (scalarKernelSeries lo hi (hM.eigenvalues i))) *
      star (hM.eigenvectorUnitary : Matrix n n ℝ) := by
    have he : matrixKernelCoefficient lo hi M k = coefficientMatrix k (kernelSeries lo hi M) := by
      ext i j; simp [matrixKernelCoefficient, coefficientMatrix, kernelSeries]
    rw [he, kernelSeries_spectral lo hi M hM, coefficientMatrix_mul_constant,
      coefficientMatrix_constant_mul, coefficientMatrix_diagonal]
  have hd : Summable fun k i => PowerSeries.coeff k (scalarKernelSeries lo hi (hM.eigenvalues i)) :=
    Pi.summable.mpr fun i => (scalarKernelSeries_summable_norm lo hi _ hlo hlt
      (hSpec (hM.eigenvalues_mem_spectrum_real i))).of_norm
  have hds : (∑' k, fun i => PowerSeries.coeff k (scalarKernelSeries lo hi (hM.eigenvalues i))) =
      fun i => intervalGeometricMean lo hi / hM.eigenvalues i := funext fun i => by
    rw [Pi.tsum_apply hd]
    exact scalarKernelSeries_tsum lo hi _ hlo hlt (hSpec (hM.eigenvalues_mem_spectrum_real i))
  have hinv : M⁻¹ = (hM.eigenvectorUnitary : Matrix n n ℝ) *
      Matrix.diagonal (fun i => (hM.eigenvalues i)⁻¹) *
      star (hM.eigenvectorUnitary : Matrix n n ℝ) := by
    let U : Matrix n n ℝ := hM.eigenvectorUnitary
    have hU : star U * U = 1 := Unitary.star_mul_self_of_mem hM.eigenvectorUnitary.property
    have hU' : U * star U = 1 := Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.property
    have hM' : M = U * Matrix.diagonal hM.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hM.spectral_theorem
    refine Matrix.inv_eq_left_inv ?_
    change (U * _ * star U) * M = 1
    conv_lhs => arg 2; rw [hM']
    calc _ = U * (Matrix.diagonal (fun i => (hM.eigenvalues i)⁻¹) *
          (star U * U) * Matrix.diagonal hM.eigenvalues) * star U := by noncomm_ring
      _ = 1 := by
        rw [hU, mul_one, Matrix.diagonal_mul_diagonal]
        have hn (i : n) : hM.eigenvalues i ≠ 0 :=
          (hlo.trans_le (hSpec (hM.eigenvalues_mem_spectrum_real i)).1).ne'
        simp [inv_mul_cancel₀ (hn _), hU']
  simp_rw [hspec_k]
  rw [(hd.matrix_diagonal.mul_left _).tsum_mul_right, hd.matrix_diagonal.tsum_mul_left,
    ← Matrix.diagonal_tsum, hds, hinv, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  congr 2

end RoughRegime.MatrixKernel

namespace RoughRegime.CombinedPolynomial
open MatrixDeterminant MatrixUpper Upper

abbrev Variables {N : ℕ} (n0 : ℕ) (dims : Fin N → ℕ) :=
  (Fin n0 × Fin n0) ⊕ ((i : Fin N) × (Fin (dims i) × Fin (dims i)))

def inverseVariableSeries {N : ℕ} (n0 : ℕ) (dims : Fin N → ℕ) (lo hi : ℝ)
    (a b : Fin n0) : PowerSeries (MvPolynomial (Variables n0 dims) ℝ) :=
  PowerSeries.map (MvPolynomial.rename
    (fun ab : Fin n0 × Fin n0 => (Sum.inl ab : Variables n0 dims))).toRingHom
    (variableKernelSeries lo hi a b)

def determinantVariableSeries {N : ℕ} (n0 : ℕ) (dims : Fin N → ℕ) (lo hi : ℝ)
    (i : Fin N) : PowerSeries (MvPolynomial (Variables n0 dims) ℝ) :=
  PowerSeries.map (MvPolynomial.rename
    (fun ab : Fin (dims i) × Fin (dims i) => (Sum.inr ⟨i, ab⟩ : Variables n0 dims))).toRingHom
    (variableKernelSeries lo hi (n := Fin (dims i))).det

def combinedVariableSeries {N : ℕ} (n0 : ℕ) (dims : Fin N → ℕ) (lo hi : ℝ)
    (a b : Fin n0) : PowerSeries (MvPolynomial (Variables n0 dims) ℝ) :=
  inverseVariableSeries n0 dims lo hi a b * ∏ i, determinantVariableSeries n0 dims lo hi i

def combinedCoefficientPolynomial {N : ℕ} (n0 : ℕ) (dims : Fin N → ℕ) (lo hi : ℝ)
    (a b : Fin n0) (k : ℕ) : MvPolynomial (Variables n0 dims) ℝ :=
  PowerSeries.coeff k (combinedVariableSeries n0 dims lo hi a b)

def truncationEntryPolynomial {N : ℕ} (n0 : ℕ) (dims : Fin N → ℕ) (lo hi : ℝ)
    (a b : Fin n0) (m : ℕ) : MvPolynomial (Variables n0 dims) ℝ :=
  MvPolynomial.C ((intervalGeometricMean lo hi ^ ((∑ i, dims i) + 1))⁻¹) *
    ∑ k ∈ Finset.range (m + 1), combinedCoefficientPolynomial n0 dims lo hi a b k

theorem truncationEntryPolynomial_degree {N : ℕ} (n0 : ℕ) (dims : Fin N → ℕ) (lo hi : ℝ)
    (a b : Fin n0) (m : ℕ) : (truncationEntryPolynomial n0 dims lo hi a b m).totalDegree ≤ m := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp only [MvPolynomial.totalDegree_C, zero_add]
  refine MvPolynomial.totalDegree_finsetSum_le fun k hk =>
    (coeff_totalDegree_mul_le _ _ (fun j => ?_) (fun j => coeff_totalDegree_prod_le Finset.univ _ (fun i _ t => ?_) j) k).trans
      (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  · rw [inverseVariableSeries, PowerSeries.coeff_map]
    refine (MvPolynomial.totalDegree_rename_le _ _).trans ?_
    simp only [variableKernelSeries, PowerSeries.coeff_mk]
    exact (matrixEntryPolynomial_degree _ a b).trans (kernelCoefficientPolynomial_natDegree lo hi j)
  · rw [determinantVariableSeries, PowerSeries.coeff_map]
    exact (MvPolynomial.totalDegree_rename_le _ _).trans (determinantCoefficientPolynomial_totalDegree lo hi t)

def entryValuation {N : ℕ} {n0 : ℕ} {dims : Fin N → ℕ}
    (M0 : Matrix (Fin n0) (Fin n0) ℝ)
    (M : (i : Fin N) → Matrix (Fin (dims i)) (Fin (dims i)) ℝ) : Variables n0 dims → ℝ
  | Sum.inl ab => M0 ab.1 ab.2
  | Sum.inr ⟨i, ab⟩ => M i ab.1 ab.2

lemma eval_renamed_series {V W : Type*} (f : V → W) (values : W → ℝ)
    (P : PowerSeries (MvPolynomial V ℝ)) :
    PowerSeries.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) values)
      (PowerSeries.map (MvPolynomial.rename f).toRingHom P) =
    PowerSeries.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) (values ∘ f)) P := by
  ext k; rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
  exact MvPolynomial.eval_rename f values _

theorem combinedCoefficientPolynomial_eval {N : ℕ} (n0 : ℕ) (dims : Fin N → ℕ) (lo hi : ℝ)
    (M0 : Matrix (Fin n0) (Fin n0) ℝ)
    (M : (i : Fin N) → Matrix (Fin (dims i)) (Fin (dims i)) ℝ) (a b : Fin n0) (k : ℕ) :
    MvPolynomial.eval (entryValuation M0 M) (combinedCoefficientPolynomial n0 dims lo hi a b k) =
      PowerSeries.coeff k (kernelSeries lo hi M0 a b * ∏ i, (kernelSeries lo hi (M i)).det) := by
  have he : PowerSeries.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) (entryValuation M0 M))
      (inverseVariableSeries n0 dims lo hi a b * ∏ i, determinantVariableSeries n0 dims lo hi i) =
      kernelSeries lo hi M0 a b * ∏ i, (kernelSeries lo hi (M i)).det := by
    simp only [map_mul, map_prod, inverseVariableSeries, determinantVariableSeries, eval_renamed_series]
    congr 1
    · exact congrArg (fun A => A a b) (variableKernelSeries_map_eval lo hi M0)
    · refine Finset.prod_congr rfl fun i _ => ?_
      ext t; rw [PowerSeries.coeff_map]; exact determinantCoefficientPolynomial_eval lo hi (M i) t
  have h := congrArg (PowerSeries.coeff k) he
  rw [PowerSeries.coeff_map] at h; exact h

theorem truncationEntryPolynomial_eval {N : ℕ} (n0 : ℕ) (dims : Fin N → ℕ) (lo hi : ℝ)
    (M0 : Matrix (Fin n0) (Fin n0) ℝ)
    (M : (i : Fin N) → Matrix (Fin (dims i)) (Fin (dims i)) ℝ) (a b : Fin n0) (m : ℕ) :
    MvPolynomial.eval (entryValuation M0 M) (truncationEntryPolynomial n0 dims lo hi a b m) =
      (intervalGeometricMean lo hi ^ ((∑ i, dims i) + 1))⁻¹ *
        ∑ k ∈ Finset.range (m + 1),
          PowerSeries.coeff k (kernelSeries lo hi M0 a b * ∏ i, (kernelSeries lo hi (M i)).det) := by
  simp [truncationEntryPolynomial, combinedCoefficientPolynomial_eval]

end RoughRegime.CombinedPolynomial

namespace RoughRegime.CombinedAnalytic
open scoped Matrix.Norms.L2Operator
open MatrixDeterminant MatrixKernel SeriesBounds Upper CombinedPolynomial

def matrixSeries {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n (PowerSeries ℝ)) :
    PowerSeries (Matrix n n ℝ) := PowerSeries.mk fun k => coefficientMatrix k K

lemma matrixSeries_coefficient {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n (PowerSeries ℝ)) (k : ℕ) :
    PowerSeries.coeff k (matrixSeries K) = coefficientMatrix k K := PowerSeries.coeff_mk ..

theorem addFactors_eq_powerSeries_coeff {R : Type*} [Semiring R]
    (f : PowerSeries R) (gs : List (PowerSeries R)) (k : ℕ) :
    addFactors (fun j => PowerSeries.coeff j f) (gs.map fun g j => PowerSeries.coeff j g) k =
      PowerSeries.coeff k (f * gs.reverse.prod) := by
  induction gs generalizing k with
  | nil => simp [addFactors]
  | cons g gs ih =>
    simp only [List.map_cons, addFactors, List.reverse_cons, List.prod_append, List.prod_singleton]
    rw [← mul_assoc, PowerSeries.coeff_mul]
    exact Finset.sum_congr rfl fun ij _ => by rw [ih]

def combinedSeries {N n0 : ℕ} {dims : Fin N → ℕ} (lo hi : ℝ)
    (M0 : Matrix (Fin n0) (Fin n0) ℝ)
    (M : (i : Fin N) → Matrix (Fin (dims i)) (Fin (dims i)) ℝ) :
    PowerSeries (Matrix (Fin n0) (Fin n0) ℝ) :=
  matrixSeries (kernelSeries lo hi M0) *
    PowerSeries.map (Matrix.scalar (Fin n0)) (∏ i, (kernelSeries lo hi (M i)).det)

def truncationMatrix {N n0 : ℕ} {dims : Fin N → ℕ} (lo hi : ℝ)
    (M0 : Matrix (Fin n0) (Fin n0) ℝ)
    (M : (i : Fin N) → Matrix (Fin (dims i)) (Fin (dims i)) ℝ) (m : ℕ) :
    Matrix (Fin n0) (Fin n0) ℝ :=
  fun a b => MvPolynomial.eval (entryValuation M0 M) (truncationEntryPolynomial n0 dims lo hi a b m)

theorem truncationMatrix_eq_scaled_sum {N n0 : ℕ} {dims : Fin N → ℕ}
    (lo hi : ℝ) (M0 : Matrix (Fin n0) (Fin n0) ℝ)
    (M : (i : Fin N) → Matrix (Fin (dims i)) (Fin (dims i)) ℝ) (m : ℕ) :
    truncationMatrix lo hi M0 M m =
      (intervalGeometricMean lo hi ^ ((∑ i, dims i) + 1))⁻¹ •
        ∑ k ∈ Finset.range (m + 1), PowerSeries.coeff k (combinedSeries lo hi M0 M) := by
  ext a b
  simp only [truncationMatrix, truncationEntryPolynomial_eval, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsm : matrixSeries (fun i j => kernelSeries lo hi M0 i j * ∏ i, (kernelSeries lo hi (M i)).det) =
      combinedSeries lo hi M0 M := by
    ext t i j
    simp only [combinedSeries, matrixSeries, PowerSeries.coeff_mk, coefficientMatrix,
      PowerSeries.coeff_mul, PowerSeries.coeff_map, Matrix.sum_apply, Matrix.scalar_apply,
      Matrix.mul_diagonal]
  rw [← hsm]; simp [matrixSeries, coefficientMatrix]

theorem matrix_determinant_truncation_error {N n0 : ℕ} [Nonempty (Fin n0)] {dims : Fin N → ℕ}
    (lo hi : ℝ) (hlo : 0 < lo) (hlt : lo < hi)
    (M0 : Matrix (Fin n0) (Fin n0) ℝ) (hM0 : M0.IsHermitian) (hSpec0 : spectrum ℝ M0 ⊆ Set.Icc lo hi)
    (M : (i : Fin N) → Matrix (Fin (dims i)) (Fin (dims i)) ℝ)
    (hM : ∀ i, (M i).IsHermitian) (hSpec : ∀ i, spectrum ℝ (M i) ⊆ Set.Icc lo hi) (m : ℕ) :
    ‖(∏ i, (M i).det)⁻¹ • M0⁻¹ - truncationMatrix lo hi M0 M m‖ ≤
      2 ^ ((∑ i, dims i) + 1) * (intervalGeometricMean lo hi ^ ((∑ i, dims i) + 1))⁻¹ *
        ((m + 1 : ℕ) : ℝ) ^ (∑ i, dims i) * intervalRho lo hi ^ m *
        ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (∑ i, dims i) * intervalRho lo hi ^ k := by
  let ν : ℕ := ∑ i, dims i
  let α : ℝ := (intervalGeometricMean lo hi ^ (ν + 1))⁻¹
  let D : PowerSeries ℝ := ∏ i, (kernelSeries lo hi (M i)).det
  have hscnorm (g : PowerSeries ℝ) (k : ℕ) :
      ‖PowerSeries.coeff k (PowerSeries.map (Matrix.scalar (Fin n0)) g)‖ = ‖PowerSeries.coeff k g‖ := by
    rw [PowerSeries.coeff_map]; exact norm_algebraMap' (Matrix (Fin n0) (Fin n0) ℝ) _
  have hM0coeff : (fun j => PowerSeries.coeff j (matrixSeries (kernelSeries lo hi M0))) =
      matrixKernelCoefficient lo hi M0 := funext fun j => by
    ext a b; simp [matrixSeries, coefficientMatrix, kernelSeries, matrixKernelCoefficient]
  have hcomb_norm (k : ℕ) : ‖PowerSeries.coeff k (combinedSeries lo hi M0 M)‖ ≤
      2 ^ (ν + 1) * ((k + 1 : ℕ) : ℝ) ^ ν * intervalRho lo hi ^ k := by
    let gs : List (PowerSeries ℝ) := (Finset.univ : Finset ((i : Fin N) × Fin (dims i))).toList.map
      fun ij => scalarKernelSeries lo hi ((hM ij.1).eigenvalues ij.2)
    have hlen : gs.length = ν := by simp [gs, ν, Fintype.card_sigma]
    have hprod : gs.prod = D := by
      rw [Finset.prod_map_toList, Fintype.prod_sigma]
      exact Finset.prod_congr rfl fun i _ => (kernelSeries_det_spectral lo hi (M i) (hM i)).symm
    have he := addFactors_eq_powerSeries_coeff (matrixSeries (kernelSeries lo hi M0))
      (gs.map (PowerSeries.map (Matrix.scalar (Fin n0)))) k
    rw [← List.map_reverse, ← map_list_prod, List.prod_reverse, hprod, hM0coeff, List.map_map] at he
    have hcoef_eq : PowerSeries.coeff k (combinedSeries lo hi M0 M) =
        addFactors (matrixKernelCoefficient lo hi M0)
          (gs.map fun g j => (Matrix.scalar (Fin n0)) (PowerSeries.coeff j g)) k := by
      have hg : (gs.map (PowerSeries.map (Matrix.scalar (Fin n0)))).map (fun g j => PowerSeries.coeff j g) =
          gs.map fun g j => (Matrix.scalar (Fin n0)) (PowerSeries.coeff j g) := by
        rw [List.map_map]; congr 1
      rw [← hg]
      simpa only [combinedSeries, D, List.map_map] using he.symm
    rw [hcoef_eq]
    have hh := addFactors_coefficient_bound (matrixKernelCoefficient lo hi M0)
      (gs.map fun g j => (Matrix.scalar (Fin n0)) (PowerSeries.coeff j g))
      (intervalRho lo hi) 2 2 (intervalRho_pos lo hi hlo hlt) (by norm_num) (by norm_num)
      (matrixKernelCoefficient_norm_le lo hi hlo hlt M0 hM0 hSpec0) (fun g hg j => by
        rcases List.mem_map.mp hg with ⟨q, hq, rfl⟩
        rcases List.mem_map.mp hq with ⟨ij, _, rfl⟩
        have h1 := hscnorm (scalarKernelSeries lo hi ((hM ij.1).eigenvalues ij.2)) j
        rw [PowerSeries.coeff_map] at h1
        rw [h1]
        exact scalarKernelSeries_coefficient_norm_le lo hi _ hlo hlt
          (hSpec ij.1 ((hM ij.1).eigenvalues_mem_spectrum_real ij.2)) j) k
    simpa only [List.length_map, hlen, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hh
  have hDn : Summable fun k => ‖PowerSeries.coeff k D‖ :=
    powerSeries_prod_summable_norm Finset.univ _ fun i _ =>
      kernelSeries_det_summable_norm lo hi hlo hlt (M i) (hM i) (hSpec i)
  have hM0n : Summable fun k => ‖matrixKernelCoefficient lo hi M0 k‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (matrixKernelCoefficient_norm_le lo hi hlo hlt M0 hM0 hSpec0)
      ((summable_geometric_of_lt_one (intervalRho_pos lo hi hlo hlt).le
        (intervalRho_lt_one lo hi hlo hlt)).mul_left 2)
  have htsum : (∑' k, PowerSeries.coeff k (combinedSeries lo hi M0 M)) =
      (intervalGeometricMean lo hi ^ (ν + 1) / ∏ i, (M i).det) • M0⁻¹ := by
    have hcoef : (fun k => PowerSeries.coeff k (combinedSeries lo hi M0 M)) =
        convolution (matrixKernelCoefficient lo hi M0)
          (fun k => PowerSeries.coeff k (PowerSeries.map (Matrix.scalar (Fin n0)) D)) := funext fun k => by
      rw [combinedSeries, PowerSeries.coeff_mul]
      exact Finset.sum_congr rfl fun ij _ => by rw [← hM0coeff]
    have hDsum : (∑' k, PowerSeries.coeff k D) = intervalGeometricMean lo hi ^ ν / ∏ i, (M i).det := by
      rw [powerSeries_prod_tsum _ _ fun i _ =>
        kernelSeries_det_summable_norm lo hi hlo hlt (M i) (hM i) (hSpec i)]
      simp_rw [kernelSeries_det_tsum lo hi hlo hlt _ (hM _) (hSpec _), Fintype.card_fin]
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    have hsc_tsum : (∑' k, (Matrix.scalar (Fin n0)) (PowerSeries.coeff k D)) =
        (Matrix.scalar (Fin n0)) (∑' k, PowerSeries.coeff k D) :=
      (hDn.of_norm.hasSum.map (Matrix.scalar (Fin n0))
        ((continuous_pi fun _ => continuous_id).matrix_diagonal)).tsum_eq
    rw [hcoef, convolution_tsum _ _ hM0n (by simpa only [hscnorm] using hDn),
      matrixKernelCoefficient_tsum lo hi hlo hlt M0 hM0 hSpec0]
    simp only [PowerSeries.coeff_map]
    rw [hsc_tsum, hDsum, Matrix.scalar_apply, ← Matrix.smul_eq_mul_diagonal, smul_smul]
    congr 1; rw [pow_succ, div_eq_mul_inv, div_eq_mul_inv]; ring
  have hg : intervalGeometricMean lo hi ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hlo (hlo.trans hlt))).ne'
  have hα : 0 ≤ α := by dsimp [α, intervalGeometricMean]; positivity
  have htarget : (∏ i, (M i).det)⁻¹ • M0⁻¹ = α • ∑' k, PowerSeries.coeff k (combinedSeries lo hi M0 M) := by
    rw [htsum, smul_smul]; congr 1; dsimp [α]
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hg), one_mul]
  rw [htarget, truncationMatrix_eq_scaled_sum]
  change ‖α • _ - α • _‖ ≤ _
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]
  refine (mul_le_mul_of_nonneg_left (series_truncation_bound _ ν m (intervalRho lo hi)
    (2 ^ (ν + 1)) (intervalRho_pos lo hi hlo hlt) (intervalRho_lt_one lo hi hlo hlt)
    (by positivity) hcomb_norm) hα).trans_eq ?_
  dsimp [α, ν]; ring

end RoughRegime.CombinedAnalytic
