module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part27
public import NearlyMinimax.Part28
public import NearlyMinimax.Part29

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax
section
open Polynomial RoughRegime.Upper RoughRegime.MatrixDeterminant
open scoped Matrix.Norms.L2Operator
section Similarity
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

def complexMatrixSimilarity (Q : (Matrix n n ℂ)ˣ) : Matrix n n ℂ →ₐ[ℝ] Matrix n n ℂ where
  toFun A := Q * A * (↑Q⁻¹ : Matrix n n ℂ)
  map_one' := by simp
  map_mul' A B := by simp [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' A B := by grind
  commutes' c := by rw [Algebra.algebraMap_eq_smul_one]; simp

theorem complexMatrixSimilarity_norm_le (Q) (A : Matrix n n ℂ) :
    ‖complexMatrixSimilarity Q A‖ ≤ ‖(Q : Matrix n n ℂ)‖ * ‖(↑Q⁻¹ : Matrix n n ℂ)‖ * ‖A‖ := by
  calc
    _ ≤ _ := norm_mul_le _ _
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = _ := by ring

@[simp] theorem complexMatrixSimilarity_inverse (Q) (A : Matrix n n ℂ) :
    complexMatrixSimilarity Q (complexMatrixSimilarity Q⁻¹ A) = A := by
  simp [complexMatrixSimilarity, Matrix.mul_assoc]

theorem similar_complex_kernel_coefficient_bound (lo hi) (hlo : 0 < lo) (hlt : lo < hi)
    (A B) (Q : (Matrix n n ℂ)ˣ) (χ) (hχ : 0 ≤ χ)
    (hQ : ‖(Q : Matrix n n ℂ)‖ * ‖(↑Q⁻¹ : Matrix n n ℂ)‖ ≤ χ)
    (hA : (complexMatrixSimilarity Q⁻¹ A).IsHermitian)
    (hSpec : spectrum ℝ (complexMatrixSimilarity Q⁻¹ A) ⊆ Set.Icc lo hi)
    (η δ) (hη : 0 < η) (hη1 : η < 1) (hδ : 0 ≤ δ)
    (hsmall : 4 * δ * perturbationConstant η ≤ 1)
    (hd : χ * ‖normalizeMatrix lo hi B - normalizeMatrix lo hi A‖ ≤ δ) (k) :
    ‖aeval B (kernelCoefficientPolynomial lo hi k)‖ ≤
      4 * χ * (intervalRho lo hi / η) ^ k := by
  have hd' : ‖normalizeMatrix lo hi (complexMatrixSimilarity Q⁻¹ B) -
      normalizeMatrix lo hi (complexMatrixSimilarity Q⁻¹ A)‖ ≤ δ := by
    have normalizeMatrix_similarity (Q) (A : Matrix n n ℂ) : normalizeMatrix lo hi (complexMatrixSimilarity Q A) =
      complexMatrixSimilarity Q (normalizeMatrix lo hi A) := by simp [normalizeMatrix]
    rw [normalizeMatrix_similarity, normalizeMatrix_similarity, ← map_sub]
    apply (complexMatrixSimilarity_norm_le _ _).trans
    apply (mul_le_mul_of_nonneg_right _ (norm_nonneg _)).trans hd
    simpa [mul_comm] using hQ
  have hc := complex_kernel_coefficient_bound lo hi hlo hlt
    _ _ hA hSpec
    η δ hη hη1 hδ hsmall hd' k
  have he : aeval B (kernelCoefficientPolynomial lo hi k) =
      complexMatrixSimilarity Q (aeval (complexMatrixSimilarity Q⁻¹ B) (kernelCoefficientPolynomial lo hi k)) := by
    rw [← Polynomial.aeval_algHom_apply, complexMatrixSimilarity_inverse]
  rw [he]
  calc
    _ ≤ _ :=
      complexMatrixSimilarity_norm_le _ _
    _ ≤ χ * (4 * (intervalRho lo hi / η) ^ k) := by gcongr
    _ = _ := by ring

end Similarity

section RealCharts
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- Real-to-complex matrix extension preserves the genuine operator norm. -/
theorem complexify_matrix_norm (A : Matrix n n ℝ) : ‖A.map Complex.ofReal‖ = ‖A‖ := by
  let φ := ofRealMatrixStarAlgHom (n := n)
  have hs : IsSelfAdjoint _ := .star_mul_self A
  have hspec : spectrum ℝ (φ _) = spectrum ℝ _ :=
    complexify_matrix_spectrum _ (Matrix.isHermitian_iff_isSelfAdjoint.mpr hs)
  have hgC := IsometricContinuousFunctionalCalculus.isGreatest_norm_spectrum (𝕜 := ℝ) _ (hs.map φ)
  rw [hspec] at hgC
  have he := hgC.unique (IsometricContinuousFunctionalCalculus.isGreatest_norm_spectrum (𝕜 := ℝ) _ hs)
  have hm : φ (star A * A) = star (φ A) * φ A := by rw [map_mul, map_star]
  rw [hm, CStarRing.norm_star_mul_self, CStarRing.norm_star_mul_self] at he
  exact (mul_self_inj_of_nonneg (norm_nonneg _) (norm_nonneg _)).mp he

def complexifyMatrixUnit (Q : (Matrix n n ℝ)ˣ) :=
  Units.map Complex.ofRealHom.mapMatrix.toMonoidHom Q

@[simp] theorem complexifyMatrixUnit_coe (Q : (Matrix n n ℝ)ˣ) :
    complexifyMatrixUnit Q = (Q : Matrix n n ℝ).map Complex.ofReal := rfl

@[simp] theorem complexifyMatrixUnit_inv (Q : (Matrix n n ℝ)ˣ) :
    complexifyMatrixUnit Q⁻¹ = (complexifyMatrixUnit Q)⁻¹ := by
  rfl

theorem complexifyMatrixUnit_condition (Q : (Matrix n n ℝ)ˣ) :
    ‖(complexifyMatrixUnit Q : Matrix n n ℂ)‖ * ‖(↑(complexifyMatrixUnit Q)⁻¹ : Matrix n n ℂ)‖ =
      ‖(Q : Matrix n n ℝ)‖ * ‖(↑Q⁻¹ : Matrix n n ℝ)‖ := by
  rw [← complexifyMatrixUnit_inv, complexifyMatrixUnit_coe, complexifyMatrixUnit_coe,
    complexify_matrix_norm, complexify_matrix_norm]

theorem complexify_matrix_similarity (Q) (A : Matrix n n ℝ) :
    complexMatrixSimilarity (complexifyMatrixUnit Q) (A.map Complex.ofReal) =
      (matrixSimilarity Q A).map Complex.ofReal := by
  change _ * _ * _ = (Q * A * (↑Q⁻¹ : Matrix n n ℝ)).map Complex.ofReal
  change Complex.ofRealHom.mapMatrix (Q : Matrix n n ℝ) * Complex.ofRealHom.mapMatrix A *
    Complex.ofRealHom.mapMatrix (↑Q⁻¹ : Matrix n n ℝ) =
    Complex.ofRealHom.mapMatrix _
  simp

end RealCharts

section Neighborhood
variable (r : ℕ) [NeZero r]

def similarInverseCoordinateRadius (lo hi η χ) :=
  min 1 ((4 * perturbationConstant η)⁻¹ /
    (χ * max 1 (|(intervalHalfWidth lo hi)⁻¹| *
      (‖currentCoordinateCLM r‖ + ‖parentCoordinateCLM r‖))))

def similarInverseEnvelope (lo hi q χ : ℝ) :=
  |(intervalGeometricMean lo hi ^ (r + 1))⁻¹| *
    (Fintype.card (Equiv.Perm (Fin r)) * (4 * χ) ^ (r + 1)) *
    ∑' k : ℕ, (k + 1 : ℕ) ^ (r + 1) * q ^ k

def boundedNumeratorEnvelope (L Y T) :=
  ∑ j : Fin r, (
    polynomialCoordinateBound (rawNumeratorPolynomial r T false j) (L + 1) +
      Y * polynomialCoordinateBound (rawNumeratorPolynomial r T true j) (L + 1))

def similarIncrementEnvelope (lo hi q χ L Y T) :=
  similarInverseEnvelope r lo hi q χ * boundedNumeratorEnvelope r L Y T

theorem bounded_numerator_complex_bound (L Y) (hL : 0 ≤ L) (hY : 0 ≤ Y)
    (T y) (hy : |y| ≤ Y)
    (z) (hz : ∀ j, ‖z j‖ ≤ L + 1) (i) :
    ‖MvPolynomial.eval₂ Complex.ofRealHom z (numeratorPolynomial r T y i)‖ ≤
      polynomialCoordinateBound (rawNumeratorPolynomial r T false i) (L + 1) +
        Y * polynomialCoordinateBound (rawNumeratorPolynomial r T true i) (L + 1) := by
  simp [numeratorPolynomial]
  calc
    _ ≤ _ :=
      norm_sub_le _ _
    _ ≤ _ := by
      apply add_le_add (polynomial_complex_coordinate_bound _ z _ (by positivity) hz)
      rw [norm_mul]
      change ‖(y : ℂ)‖ * _ ≤ _
      rw [Complex.norm_real]
      exact mul_le_mul hy (polynomial_complex_coordinate_bound _ z _ (by positivity) hz)
        (norm_nonneg _) hY

theorem actual_similar_increment_complex_neighborhood (lo hi) (hlo : 0 < lo) (hlt : lo < hi)
    (η) (hρη : intervalRho lo hi < η) (hη1 : η < 1)
    (χ) (hχ : 0 < χ) (L Y) (hL : 0 ≤ L) (hY : 0 ≤ Y)
    (T y) (hy : |y| ≤ Y)
    (z₀ z) (hz₀ : ‖z₀‖ ≤ L)
    (Q S : (Matrix _ _ ℂ)ˣ)
    (hQ : ‖(Q : Matrix (Fin r) (Fin r) ℂ)‖ * ‖(↑Q⁻¹ : Matrix (Fin r) (Fin r) ℂ)‖ ≤ χ)
    (hS : ‖(S : Matrix (Fin r) (Fin r) ℂ)‖ * ‖(↑S⁻¹ : Matrix (Fin r) (Fin r) ℂ)‖ ≤ χ)
    (hA : (complexMatrixSimilarity Q⁻¹ (currentCoordinateCLM r z₀)).IsHermitian)
    (hC : (complexMatrixSimilarity S⁻¹ (parentCoordinateCLM r z₀)).IsHermitian)
    (hASpec : spectrum ℝ (complexMatrixSimilarity Q⁻¹ (currentCoordinateCLM r z₀)) ⊆ Set.Icc lo hi)
    (hCSpec : spectrum ℝ (complexMatrixSimilarity S⁻¹ (parentCoordinateCLM r z₀)) ⊆ Set.Icc lo hi)
    (hz : ‖z - z₀‖ < similarInverseCoordinateRadius r lo hi η χ) (m i) :
    ‖MvPolynomial.eval₂ Complex.ofRealHom z (incrementEntryPolynomial r lo hi T y m i)‖ ≤
      similarIncrementEnvelope r lo hi (intervalRho lo hi / η) χ L Y T := by
  have hρ := intervalRho_pos lo hi hlo hlt
  have hη := hρ.trans hρη
  have hq := div_pos hρ hη
  have hδ : 0 ≤ (4 * perturbationConstant η)⁻¹ :=
    (inv_pos.mpr (mul_pos (by norm_num) (perturbationConstant_pos η hη hη1))).le
  have hsmall : 4 * (4 * perturbationConstant η)⁻¹ * perturbationConstant η ≤ 1 := by
    have hK := ne_of_gt (perturbationConstant_pos η hη hη1)
    grind
  have coordinate_similar_perturbation (F : (incrementVariables r → ℂ) →L[ℂ] Matrix (Fin r) (Fin r) ℂ) (hF : ‖F‖ ≤ ‖currentCoordinateCLM r‖ + ‖parentCoordinateCLM r‖) : χ * ‖normalizeMatrix lo hi (F z) - normalizeMatrix lo hi (F z₀)‖ ≤
    (4 * perturbationConstant η)⁻¹ := by
    let D := max 1 (|(intervalHalfWidth lo hi)⁻¹| *
      (‖currentCoordinateCLM r‖ + ‖parentCoordinateCLM r‖))
    have hz' : ‖z - z₀‖ ≤ (4 * perturbationConstant η)⁻¹ / (χ * D) :=
      hz.le.trans (min_le_right _ _)
    rw [(by
      simp only [normalizeMatrix, ← smul_sub]
      simp : normalizeMatrix lo hi (F z) - normalizeMatrix lo hi (F z₀) =
      (intervalHalfWidth lo hi)⁻¹ • ((F z) - (F z₀))), norm_smul, Real.norm_eq_abs, ← map_sub]
    calc
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (F.le_opNorm _) (abs_nonneg _)) hχ.le
      _ ≤ χ * D * ‖z - z₀‖ := by
        have hc : |(intervalHalfWidth lo hi)⁻¹| * ‖F‖ ≤ D :=
          (mul_le_mul_of_nonneg_left hF (abs_nonneg _)).trans (le_max_right _ _)
        have hh := mul_le_mul_of_nonneg_right hc (mul_nonneg hχ.le (norm_nonneg (z - z₀)))
        linarith
      _ ≤ _ := by simpa [mul_comm] using (le_div_iff₀ (by positivity)).mp hz'
  have hK a b k :
      ‖PowerSeries.coeff k (complexKernelSeries lo hi (currentCoordinateCLM r z) a b)‖ ≤
        4 * χ * (intervalRho lo hi / η) ^ k := by
    simp [complexKernelSeries]
    exact (matrix_entry_norm_le_l2 _ a b).trans
      (similar_complex_kernel_coefficient_bound lo hi hlo hlt _ _ Q χ hχ.le hQ hA hASpec
        η _ hη hη1 hδ hsmall (coordinate_similar_perturbation
    (currentCoordinateCLM r) (by simp)) k)
  have hD a b k :
      ‖PowerSeries.coeff k (complexKernelSeries lo hi (parentCoordinateCLM r z) a b)‖ ≤
        4 * χ * (intervalRho lo hi / η) ^ k := by
    simp [complexKernelSeries]
    exact (matrix_entry_norm_le_l2 _ a b).trans
      (similar_complex_kernel_coefficient_bound lo hi hlo hlt _ _ S χ hχ.le hS hC hCSpec
        η _ hη hη1 hδ hsmall (coordinate_similar_perturbation
    (parentCoordinateCLM r) (by simp)) k)
  have hI j :
      ‖MvPolynomial.eval₂ Complex.ofRealHom z
        (MvPolynomial.rename Sum.inl (parentInverseEntryPolynomial lo hi r m i j))‖ ≤
        similarInverseEnvelope r lo hi (intervalRho lo hi / η) χ := by
    rw [MvPolynomial.eval₂_rename, (by
      funext v
      cases v with
      | inl ij => rfl
      | inr t =>
        rcases t with ⟨t, ij⟩
        have ht : t = 0 := Subsingleton.elim _ _
        subst t
        rfl : z ∘ Sum.inl = complexParentValuation r (currentCoordinateCLM r z) (parentCoordinateCLM r z)),
      parentInverseEntryPolynomial_eval_complex, norm_mul, Complex.norm_real]
    exact (mul_le_mul_of_nonneg_left
      (combined_truncation_uniform_bound _ _ _ _ hq ((div_lt_one hη).mpr hρη) (by positivity) hK hD i j m)
      (abs_nonneg _)).trans_eq (by simp [similarInverseEnvelope, mul_assoc])
  simp [incrementEntryPolynomial]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ j : Fin r, similarInverseEnvelope r lo hi _ χ *
        (polynomialCoordinateBound _ _ +
          Y * polynomialCoordinateBound _ _) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul]
      exact mul_le_mul (hI j) (bounded_numerator_complex_bound r L Y hL hY T y hy z (by
    intro j
    apply (norm_le_pi_norm z j).trans
    calc
      _ ≤ _ := norm_le_norm_sub_add _ _
      _ ≤ _ := add_le_add (hz.le.trans (min_le_left _ _)) hz₀
      _ = _ := by ring) j)
        (norm_nonneg _) ((by
          unfold similarInverseEnvelope
          positivity))
    _ = _ := by rw [← Finset.mul_sum]; rfl

end Neighborhood

section Derivatives
open RoughRegime.ComplexDerivativeBridge
variable (r : ℕ) [NeZero r]

private theorem norm_reindex_le [Fintype V] [Fintype W]
    (z : V → ℂ) (f : W → V) : ‖z ∘ f‖ ≤ ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr
  intro j
  exact norm_le_pi_norm z _

theorem similarInverseCoordinateRadius_pos (lo hi η χ)
    (hη : 0 < η) (hη1 : η < 1) (hχ : 0 < χ) :
    0 < similarInverseCoordinateRadius r lo hi η χ := by
  have hK := perturbationConstant_pos η hη hη1
  unfold similarInverseCoordinateRadius
  positivity

/-- All positive-order real derivatives of the actual free-moment increment obey a
single factorial bound, uniformly in truncation degree, bounded response, and center. -/
theorem actual_similar_increment_derivative_bound (lo hi) (hlo : 0 < lo) (hlt : lo < hi)
    (η) (hρη : intervalRho lo hi < η) (hη1 : η < 1)
    (χ) (hχ : 0 < χ) (L Y) (hL : 0 ≤ L) (hY : 0 ≤ Y)
    (T y) (hy : |y| ≤ Y)
    (u : incrementVariables r → ℝ) (hu : ‖u‖ ≤ L)
    (Q S : (Matrix _ _ ℂ)ˣ)
    (hQ : ‖(Q : Matrix (Fin r) (Fin r) ℂ)‖ * ‖(↑Q⁻¹ : Matrix (Fin r) (Fin r) ℂ)‖ ≤ χ)
    (hS : ‖(S : Matrix (Fin r) (Fin r) ℂ)‖ * ‖(↑S⁻¹ : Matrix (Fin r) (Fin r) ℂ)‖ ≤ χ)
    (hA : (complexMatrixSimilarity Q⁻¹ (currentCoordinateCLM r fun j => u j)).IsHermitian)
    (hC : (complexMatrixSimilarity S⁻¹ (parentCoordinateCLM r fun j => u j)).IsHermitian)
    (hASpec : spectrum ℝ (complexMatrixSimilarity Q⁻¹ (currentCoordinateCLM r fun j => u j)) ⊆ Set.Icc lo hi)
    (hCSpec : spectrum ℝ (complexMatrixSimilarity S⁻¹ (parentCoordinateCLM r fun j => u j)) ⊆ Set.Icc lo hi)
    (m k) (hk : 0 < k) (i v) :
    ‖iteratedFDeriv ℝ k (fun x => MvPolynomial.eval x (incrementFinPolynomial r lo hi T y m i))
      (fun j => u ((Fintype.equivFin _).symm j)) v‖ ≤
      similarIncrementEnvelope r lo hi (intervalRho lo hi / η) χ L Y T * k.factorial *
        (Real.exp 1 / similarInverseCoordinateRadius r lo hi η χ) ^ k * ∏ j, ‖v j‖ := by
  have hη : 0 < η := (intervalRho_pos lo hi hlo hlt).trans hρη
  let uFin := fun j => u ((Fintype.equivFin _).symm j)
  let z₀ := fun j => (u j : ℂ)
  apply real_polynomial_derivative_bound _ uFin _ _
    (by grind [similarInverseCoordinateRadius_pos]) _ hk v
  intro z hz
  rw [complexify, MvPolynomial.eval_map, incrementFinPolynomial, MvPolynomial.eval₂_rename]
  apply actual_similar_increment_complex_neighborhood r lo hi hlo hlt η hρη hη1 χ hχ L Y hL hY T y hy
    z₀ _ (by
    apply (pi_norm_le_iff_of_nonneg hL).mpr
    intro j
    have hj : ‖z₀ j‖ ≤ ‖u‖ := by simpa [z₀] using norm_le_pi_norm u j
    linarith) Q S hQ hS hA hC hASpec hCSpec _ m i
  have he : z ∘ Fintype.equivFin _ - z₀ =
      (z - fun j => (uFin j : ℂ)) ∘ Fintype.equivFin _ := by
    funext j
    simp [z₀, uFin]
  grind [norm_reindex_le]

/-- The zeroth-order endpoint uses the same envelope as every derivative order. -/
theorem actual_similar_increment_order_zero_bound (lo hi) (hlo : 0 < lo) (hlt : lo < hi)
    (η) (hρη : intervalRho lo hi < η) (hη1 : η < 1)
    (χ) (hχ : 0 < χ) (L Y) (hL : 0 ≤ L) (hY : 0 ≤ Y)
    (T y) (hy : |y| ≤ Y)
    (u) (hu : ‖u‖ ≤ L)
    (Q S : (Matrix _ _ ℂ)ˣ)
    (hQ : ‖(Q : Matrix (Fin r) (Fin r) ℂ)‖ * ‖(↑Q⁻¹ : Matrix (Fin r) (Fin r) ℂ)‖ ≤ χ)
    (hS : ‖(S : Matrix (Fin r) (Fin r) ℂ)‖ * ‖(↑S⁻¹ : Matrix (Fin r) (Fin r) ℂ)‖ ≤ χ)
    (hA : (complexMatrixSimilarity Q⁻¹ (currentCoordinateCLM r fun j => u j)).IsHermitian)
    (hC : (complexMatrixSimilarity S⁻¹ (parentCoordinateCLM r fun j => u j)).IsHermitian)
    (hASpec : spectrum ℝ (complexMatrixSimilarity Q⁻¹ (currentCoordinateCLM r fun j => u j)) ⊆ Set.Icc lo hi)
    (hCSpec : spectrum ℝ (complexMatrixSimilarity S⁻¹ (parentCoordinateCLM r fun j => u j)) ⊆ Set.Icc lo hi)
    (m i) :
    ‖MvPolynomial.eval u (incrementEntryPolynomial r lo hi T y m i)‖ ≤
      similarIncrementEnvelope r lo hi (intervalRho lo hi / η) χ L Y T := by
  have hc := actual_similar_increment_complex_neighborhood r lo hi hlo hlt η hρη hη1 χ hχ L Y hL hY T y hy
    _ (fun j => u j) (by
    apply (pi_norm_le_iff_of_nonneg hL).mpr
    intro j
    have hj : ‖(u j : ℂ)‖ ≤ ‖u‖ := by simpa using norm_le_pi_norm u j
    linarith) Q S hQ hS hA hC hASpec hCSpec
    (by simpa using (by
      have hK := perturbationConstant_pos η (((intervalRho_pos lo hi hlo hlt).trans hρη)) hη1
      unfold similarInverseCoordinateRadius
      positivity)) m i
  have he : MvPolynomial.eval₂ Complex.ofRealHom (fun j => u j)
      _ =
      MvPolynomial.eval u (incrementEntryPolynomial r lo hi T y m i) :=
    (MvPolynomial.eval₂_comp Complex.ofRealHom u _).symm
  simp_all

end Derivatives

section PaperEndpoint
variable (r : ℕ) [NeZero r]

/-- Primitive center conditions: real free moments, a fixed bound, and the two
real similarity charts with the manuscript's common spectral interval. -/
structure InverseDerivativeCenter (lo hi χ L : ℝ) where
  moments : incrementVariables r → ℝ
  normBound : ‖moments‖ ≤ L
  currentChart : (Matrix (Fin r) (Fin r) ℝ)ˣ
  parentChart : (Matrix (Fin r) (Fin r) ℝ)ˣ
  currentCondition : ‖(currentChart : Matrix (Fin r) (Fin r) ℝ)‖ *
    ‖(↑currentChart⁻¹ : Matrix (Fin r) (Fin r) ℝ)‖ ≤ χ
  parentCondition : ‖(parentChart : Matrix (Fin r) (Fin r) ℝ)‖ *
    ‖(↑parentChart⁻¹ : Matrix (Fin r) (Fin r) ℝ)‖ ≤ χ
  currentHermitian : (matrixSimilarity currentChart⁻¹ (currentRealCoordinateMatrix r moments)).IsHermitian
  parentHermitian : (matrixSimilarity parentChart⁻¹ (parentRealCoordinateMatrix r moments)).IsHermitian
  currentSpectrum : spectrum ℝ (matrixSimilarity currentChart⁻¹ (currentRealCoordinateMatrix r moments)) ⊆ Set.Icc lo hi
  parentSpectrum : spectrum ℝ (matrixSimilarity parentChart⁻¹ (parentRealCoordinateMatrix r moments)) ⊆ Set.Icc lo hi

def inverseDerivativeRate (lo hi η χ) :=
  Real.exp 1 / similarInverseCoordinateRadius r lo hi η χ

theorem inverseDerivativeRate_pos (lo hi η χ) (hη : 0 < η) (hη1 : η < 1) (hχ : 0 < χ) :
    0 < inverseDerivativeRate r lo hi η χ :=
  div_pos (Real.exp_pos _) (by grind [similarInverseCoordinateRadius_pos])

theorem similarInverseEnvelope_nonneg (lo hi q χ) (hq : 0 ≤ q) (hχ : 0 ≤ χ) :
    0 ≤ similarInverseEnvelope r lo hi q χ := by
  unfold similarInverseEnvelope
  positivity

theorem similarIncrementEnvelope_nonneg (lo hi q χ L Y)
    (hq : 0 ≤ q) (hχ : 0 ≤ χ) (hL : 0 ≤ L) (hY : 0 ≤ Y)
    (T) : 0 ≤ similarIncrementEnvelope r lo hi q χ L Y T := by
  apply mul_nonneg (by grind [similarInverseEnvelope_nonneg])
  exact Finset.sum_nonneg fun j hj => add_nonneg
    (polynomialCoordinateBound_nonneg _ _ (by positivity))
    (mul_nonneg hY (polynomialCoordinateBound_nonneg _ _ (by positivity)))

/-- The complete U5 analytic input: every order, the actual complexified polynomials,
and constants independent of truncation degree and the admissible center. -/
theorem paper_inverse_derivative_bound (lo hi) (hlo : 0 < lo) (hlt : lo < hi)
    (η) (hρη : intervalRho lo hi < η) (hη1 : η < 1)
    (χ) (hχ : 0 < χ) (L Y) (hL : 0 ≤ L) (hY : 0 ≤ Y)
    (T y) (hy : |y| ≤ Y)
    (c : InverseDerivativeCenter r lo hi χ L) (m k i v) :
    ‖iteratedFDeriv ℝ k (fun x => MvPolynomial.eval x (incrementFinPolynomial r lo hi T y m i))
      (fun j => c.moments ((Fintype.equivFin _).symm j)) v‖ ≤
      similarIncrementEnvelope r lo hi (intervalRho lo hi / η) χ L Y T * k.factorial *
        inverseDerivativeRate r lo hi η χ ^ k * ∏ j, ‖v j‖ := by
  let Q := complexifyMatrixUnit c.currentChart
  let S := complexifyMatrixUnit c.parentChart
  have hQ : ‖(Q : Matrix (Fin r) (Fin r) ℂ)‖ * ‖(↑Q⁻¹ : Matrix (Fin r) (Fin r) ℂ)‖ ≤ χ := by
    rw [complexifyMatrixUnit_condition]
    exact c.currentCondition
  have hS : ‖(S : Matrix (Fin r) (Fin r) ℂ)‖ * ‖(↑S⁻¹ : Matrix (Fin r) (Fin r) ℂ)‖ ≤ χ := by
    rw [complexifyMatrixUnit_condition]
    exact c.parentCondition
  have hAeq : complexMatrixSimilarity Q⁻¹ (currentCoordinateCLM r fun j => c.moments j) =
      (matrixSimilarity c.currentChart⁻¹ (currentRealCoordinateMatrix r c.moments)).map Complex.ofReal := by
    change complexMatrixSimilarity _
      ((currentRealCoordinateMatrix r c.moments).map Complex.ofReal) = _
    rw [← complexifyMatrixUnit_inv, complexify_matrix_similarity]
  have hCeq : complexMatrixSimilarity S⁻¹ (parentCoordinateCLM r fun j => c.moments j) =
      (matrixSimilarity c.parentChart⁻¹ (parentRealCoordinateMatrix r c.moments)).map Complex.ofReal := by
    change complexMatrixSimilarity _
      ((parentRealCoordinateMatrix r c.moments).map Complex.ofReal) = _
    rw [← complexifyMatrixUnit_inv, complexify_matrix_similarity]
  have hA : (complexMatrixSimilarity Q⁻¹ (currentCoordinateCLM r fun j => c.moments j)).IsHermitian := by
    rw [hAeq]
    exact c.currentHermitian.map _ fun x => by simp
  have hC : (complexMatrixSimilarity S⁻¹ (parentCoordinateCLM r fun j => c.moments j)).IsHermitian := by
    rw [hCeq]
    exact c.parentHermitian.map _ fun x => by simp
  have hASpec : spectrum ℝ (complexMatrixSimilarity Q⁻¹ (currentCoordinateCLM r fun j => c.moments j)) ⊆ Set.Icc lo hi := by
    rw [hAeq, complexify_matrix_spectrum _ c.currentHermitian]
    exact c.currentSpectrum
  have hCSpec : spectrum ℝ (complexMatrixSimilarity S⁻¹ (parentCoordinateCLM r fun j => c.moments j)) ⊆ Set.Icc lo hi := by
    rw [hCeq, complexify_matrix_spectrum _ c.parentHermitian]
    exact c.parentSpectrum
  cases k with
  | zero =>
    simp [incrementFinPolynomial, MvPolynomial.eval_rename]
    have he : (fun j => c.moments ((Fintype.equivFin _).symm j)) ∘
      Fintype.equivFin _ = c.moments := by grind
    rw [he]
    exact actual_similar_increment_order_zero_bound r lo hi hlo hlt η hρη hη1 χ hχ L Y hL hY
      T y hy c.moments c.normBound Q S hQ hS hA hC hASpec hCSpec m i
  | succ k =>
    exact actual_similar_increment_derivative_bound r lo hi hlo hlt η hρη hη1 χ hχ L Y hL hY
      T y hy c.moments c.normBound Q S hQ hS hA hC hASpec hCSpec m _ (by omega) i v

def incrementFinVector (lo hi : ℝ) (T : Matrix (Fin r) (Fin r) ℝ) (y : ℝ) (m : ℕ) :
    (Fin (Fintype.card (incrementVariables r)) → ℝ) → Fin r → ℝ :=
  fun x i => MvPolynomial.eval x (incrementFinPolynomial r lo hi T y m i)

theorem incrementFinVector_contDiff (lo hi T y m) :
    ContDiff ℝ ⊤ (incrementFinVector r lo hi T y m) :=
  contDiff_pi.mpr fun i => RoughRegime.PolynomialDerivatives.polynomial_contDiff _

/-- Vector-valued derivative endpoint in the fixed finite-coordinate norm. -/
theorem paper_inverse_vector_derivative_bound (lo hi) (hlo : 0 < lo) (hlt : lo < hi)
    (η) (hρη : intervalRho lo hi < η) (hη1 : η < 1)
    (χ) (hχ : 0 < χ) (L Y) (hL : 0 ≤ L) (hY : 0 ≤ Y)
    (T y) (hy : |y| ≤ Y)
    (c : InverseDerivativeCenter r lo hi χ L) (m k v) :
    ‖iteratedFDeriv ℝ k (incrementFinVector r lo hi T y m)
      (fun j => c.moments ((Fintype.equivFin _).symm j)) v‖ ≤
      similarIncrementEnvelope r lo hi (intervalRho lo hi / η) χ L Y T * k.factorial *
        inverseDerivativeRate r lo hi η χ ^ k * ∏ j, ‖v j‖ := by
  have hη := (intervalRho_pos lo hi hlo hlt).trans hρη
  have hM := similarIncrementEnvelope_nonneg r lo hi _ χ L Y
    (div_pos (intervalRho_pos lo hi hlo hlt) hη).le hχ.le hL hY T
  have hRate := inverseDerivativeRate_pos r lo hi η χ hη hη1 hχ
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have he := congrArg (fun D => D v) ((ContinuousLinearMap.proj i).iteratedFDeriv_comp_left
    (x := fun j => c.moments ((Fintype.equivFin _).symm j))
    (incrementFinVector_contDiff r lo hi T y m).contDiffAt (show (k : WithTop ℕ∞) ≤ ⊤ from le_top))
  change iteratedFDeriv ℝ k _
      _ v =
    iteratedFDeriv ℝ k (incrementFinVector r lo hi T y m)
      _ v i at he
  rw [← he]
  exact paper_inverse_derivative_bound r lo hi hlo hlt η hρη hη1 χ hχ L Y hL hY T y hy c m k i v

end PaperEndpoint
end

section
open Matrix
open scoped Matrix.Norms.L2Operator
section Reindex
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    [Nonempty n] [Nonempty m]

/-- Canonical matrix reindexing preserves the operator norm. -/
theorem reindex_matrix_norm (e : n ≃ m) (A : Matrix n n ℝ) : ‖A.reindex e e‖ = ‖A‖ := by
  let φ := Matrix.reindexAlgEquiv ℝ ℝ e
  change ‖φ A‖ = ‖A‖
  have hs : IsSelfAdjoint _ := .star_mul_self A
  have hs' := Matrix.isHermitian_iff_isSelfAdjoint.mp
    ((Matrix.isHermitian_iff_isSelfAdjoint.mpr hs).reindex e)
  have hgS := IsometricContinuousFunctionalCalculus.isGreatest_norm_spectrum (𝕜 := ℝ) (φ (star A * A)) hs'
  rw [AlgEquiv.spectrum_eq φ _] at hgS
  have he := hgS.unique (IsometricContinuousFunctionalCalculus.isGreatest_norm_spectrum (𝕜 := ℝ) _ hs)
  have hm : φ (star A * A) = star (φ A) * φ A := by
    rw [map_mul]
    rfl
  rw [hm, CStarRing.norm_star_mul_self, CStarRing.norm_star_mul_self] at he
  exact (mul_self_inj_of_nonneg (norm_nonneg _) (norm_nonneg _)).mp he

end Reindex

abbrev anchoredDimension (d ℓ) := Fintype.card (AnchoredIndex d ℓ)

instance anchoredDimension_neZero {d ℓ : ℕ} [Nonempty (AnchoredIndex d ℓ)] :
    NeZero (anchoredDimension d ℓ) := ⟨Fintype.card_ne_zero⟩

def anchoredFinReindex (d ℓ) : Matrix (AnchoredIndex d ℓ) (AnchoredIndex d ℓ) ℝ ≃ₐ[ℝ]
    Matrix (Fin (anchoredDimension d ℓ)) (Fin (anchoredDimension d ℓ)) ℝ :=
  Matrix.reindexAlgEquiv ℝ ℝ (Fintype.equivFin _)

def anchoredFinNormalizedGram (u : Covariate d) (p : Covariate d → ℝ) :
    Matrix (Fin (anchoredDimension d ℓ)) (Fin (anchoredDimension d ℓ)) ℝ :=
  anchoredFinReindex d ℓ ((anchoredGram u)⁻¹ * anchoredDensityGram u p)

def anchoredFinSimilarityUnit (u : Covariate d) :
    (Matrix (Fin (anchoredDimension d ℓ)) (Fin (anchoredDimension d ℓ)) ℝ)ˣ :=
  Units.map (anchoredFinReindex d ℓ).toMonoidHom (anchoredSimilarityUnit u)

@[simp] theorem anchoredFinSimilarityUnit_val (u) :
    (anchoredFinSimilarityUnit u).val = anchoredFinReindex d ℓ (anchoredSimilarityUnit u).val := rfl

@[simp] theorem anchoredFinSimilarityUnit_inv_val (u) :
    (anchoredFinSimilarityUnit u)⁻¹.val =
      anchoredFinReindex d ℓ (anchoredSimilarityUnit u)⁻¹.val := rfl

theorem anchoredFin_similarity (u p) :
    matrixSimilarity (anchoredFinSimilarityUnit u)⁻¹ (anchoredFinNormalizedGram u p) =
      anchoredFinReindex d ℓ (anchoredWhitenedGram u p) := by
  change anchoredFinReindex d ℓ _ * anchoredFinReindex d ℓ _ * anchoredFinReindex d ℓ _ = _
  simpa using congrArg (anchoredFinReindex d ℓ) (anchored_preconditioned_similarity u p)

theorem anchoredFin_similarity_isHermitian (u) (p : Covariate d → ℝ) :
    (matrixSimilarity (anchoredFinSimilarityUnit (ℓ := ℓ) u)⁻¹ (anchoredFinNormalizedGram u p)).IsHermitian := by
  rw [anchoredFin_similarity]
  exact (anchoredWhitenedGram_isHermitian u p).reindex _

theorem anchoredFin_similarity_spectrum (u p) (hpmeas : Measurable p) (a b) (ha : 0 ≤ a)
    (hp : ∀ᵐ w ∂cubeVolume d, a ≤ p w ∧ p w ≤ b) :
    spectrum ℝ (matrixSimilarity (anchoredFinSimilarityUnit (ℓ := ℓ) u)⁻¹ (anchoredFinNormalizedGram u p)) ⊆ Set.Icc a b := by
  simpa [anchoredFin_similarity] using anchoredWhitenedGram_spectrum u p hpmeas a b ha hp

theorem anchoredFinSimilarityUnit_uniform_condition [Nonempty (AnchoredIndex d ℓ)] :
    ∃ χ, 0 < χ ∧ ∀ u ∈ unitCube d,
      ‖(anchoredFinSimilarityUnit (ℓ := ℓ) u).val‖ *
        ‖(anchoredFinSimilarityUnit (ℓ := ℓ) u)⁻¹.val‖ ≤ χ := by
  obtain ⟨χ, hχ, hQ⟩ := (by
    obtain ⟨M, hM⟩ := (unitCube_isCompact d).bddAbove_image (anchoredWhitening_continuous (ℓ := ℓ).norm.mul
        (anchoredGram_sqrt_continuous (d := d) (ℓ := ℓ)).norm).continuousOn
    use max 1 M, by simp
    intro u hu
    rw [anchoredSimilarityUnit_val]
    exact (hM (by tauto)).trans (by simp) : ∃ χ, 0 < χ ∧ ∀ u ∈ unitCube d,
    ‖(anchoredSimilarityUnit (ℓ := ℓ) u).val‖ *
      ‖(anchoredSimilarityUnit (ℓ := ℓ) u)⁻¹.val‖ ≤ χ)
  use χ, hχ
  intro u hu
  change ‖(anchoredSimilarityUnit u).val.reindex _ _‖ *
    ‖(anchoredSimilarityUnit u)⁻¹.val.reindex _ _‖ ≤ χ
  grind [reindex_matrix_norm]

theorem positive_spectral_matrix_norm_le [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.IsHermitian) (a b) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hSpec : spectrum ℝ A ⊆ Set.Icc a b) : ‖A‖ ≤ b := by
  rw [← cfc_id ℝ A (Matrix.isHermitian_iff_isSelfAdjoint.mp hA)]
  apply norm_cfc_le hb
  intro t ht
  rw [id_eq, Real.norm_eq_abs, abs_of_nonneg (by grind)]
  grind

theorem anchoredFinNormalizedGram_norm_le [Nonempty (AnchoredIndex d ℓ)]
    (u p) (hpmeas : Measurable p)
    (a b χ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hχ : 0 ≤ χ)
    (hp : ∀ᵐ w ∂cubeVolume d, a ≤ p w ∧ p w ≤ b)
    (hQ : ‖(anchoredFinSimilarityUnit (ℓ := ℓ) u).val‖ *
      ‖(anchoredFinSimilarityUnit (ℓ := ℓ) u)⁻¹.val‖ ≤ χ) :
    ‖anchoredFinNormalizedGram (ℓ := ℓ) u p‖ ≤ χ * b := by
  let Q := anchoredFinSimilarityUnit (ℓ := ℓ) u
  let A := anchoredFinNormalizedGram (ℓ := ℓ) u p
  have he : matrixSimilarity Q (matrixSimilarity Q⁻¹ A) = A := by
    simp [matrixSimilarity, Matrix.mul_assoc]
  change ‖A‖ ≤ χ * b
  rw [← he]
  apply (matrixSimilarity_norm_le Q _).trans
  exact mul_le_mul hQ
    (by grind [positive_spectral_matrix_norm_le, anchoredFin_similarity_isHermitian, anchoredFin_similarity_spectrum]) (norm_nonneg _) hχ

theorem matrix_real_entry_norm_le [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℝ) (i j) : ‖A i j‖ ≤ ‖A‖ := by
  rw [← complexify_matrix_norm A, ← Complex.norm_real _]
  exact matrix_entry_norm_le_l2 (A.map Complex.ofReal) i j

/-- The population center is constructed from actual normalized density Grams.
Only the four vector-moment bounds remain as explicit input to this constructor. -/
def populationInverseDerivativeCenter [Nonempty (AnchoredIndex d ℓ)]
    (u v : Covariate d) (p q) (hpmeas : Measurable p) (hqmeas : Measurable q)
    (a b χ W) (ha : 0 ≤ a) (hb : 0 ≤ b) (hχ : 0 ≤ χ) (hW : 0 ≤ W)
    (hp : ∀ᵐ w ∂cubeVolume d, a ≤ p w ∧ p w ≤ b)
    (hq : ∀ᵐ w ∂cubeVolume d, a ≤ q w ∧ q w ≤ b)
    (hUQ : ‖(anchoredFinSimilarityUnit (ℓ := ℓ) u).val‖ * ‖(anchoredFinSimilarityUnit (ℓ := ℓ) u)⁻¹.val‖ ≤ χ)
    (hVQ : ‖(anchoredFinSimilarityUnit (ℓ := ℓ) v).val‖ * ‖(anchoredFinSimilarityUnit (ℓ := ℓ) v)⁻¹.val‖ ≤ χ)
    (U V : Bool → Fin (anchoredDimension d ℓ) → ℝ)
    (hU : ∀ t, ‖U t‖ ≤ W) (hV : ∀ t, ‖V t‖ ≤ W) :
    InverseDerivativeCenter (anchoredDimension d ℓ) a b χ (max (χ * b) W) where
  moments := incrementValuation _ _ U V
  normBound := (by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro z
    cases z with
    | inl z =>
      cases z with
      | inl ij => exact ((matrix_real_entry_norm_le (anchoredFinNormalizedGram u p) ij.1 ij.2).trans (anchoredFinNormalizedGram_norm_le u p hpmeas a b χ ha hb hχ hp hUQ)).trans (by simp)
      | inr z => exact ((matrix_real_entry_norm_le (anchoredFinNormalizedGram v q) z.2.1 z.2.2).trans (anchoredFinNormalizedGram_norm_le v q hqmeas a b χ ha hb hχ hq hVQ)).trans (by simp)
    | inr z =>
      rcases z with ⟨parent, response, i⟩
      cases parent with
      | false => exact ((norm_le_pi_norm _ i).trans (hU response)).trans (by simp)
      | true => exact ((norm_le_pi_norm _ i).trans (hV response)).trans (by simp))
  currentChart := anchoredFinSimilarityUnit u
  parentChart := anchoredFinSimilarityUnit v
  currentCondition := hUQ
  parentCondition := hVQ
  currentHermitian := anchoredFin_similarity_isHermitian u p
  parentHermitian := anchoredFin_similarity_isHermitian v q
  currentSpectrum := anchoredFin_similarity_spectrum u p hpmeas a b ha hp
  parentSpectrum := anchoredFin_similarity_spectrum v q hqmeas a b ha hq

def anchoredFinTransport (d ℓ) :=
  anchoredFinReindex d ℓ (anchoredTransport d ℓ)

/-- The actual anchored population matrices obey the common derivative bound.
No chart, spectrum, or condition bound is supplied by the caller. -/
theorem anchored_population_inverse_derivatives [Nonempty (AnchoredIndex d ℓ)]
    (a b W Y) (ha : 0 < a) (hab : a < b) (hW : 0 ≤ W) (hY : 0 ≤ Y) :
    ∃ C A, 0 < C ∧ 0 < A ∧
      ∀ (u v), u ∈ unitCube d → v ∈ unitCube d →
      ∀ (p q), Measurable p → Measurable q →
      (∀ᵐ w ∂cubeVolume d, a ≤ p w ∧ p w ≤ b) →
      (∀ᵐ w ∂cubeVolume d, a ≤ q w ∧ q w ≤ b) →
      ∀ (U V),
      (∀ t, ‖U t‖ ≤ W) → (∀ t, ‖V t‖ ≤ W) →
      ∀ y, |y| ≤ Y → ∀ m k,
      ∀ directions,
        ‖iteratedFDeriv ℝ k (incrementFinVector _ a b (anchoredFinTransport d ℓ) y m)
          (fun j => incrementValuation (anchoredFinNormalizedGram u p) (anchoredFinNormalizedGram v q) U V
            ((Fintype.equivFin _).symm j)) directions‖ ≤
            C * k.factorial * A ^ k * ∏ j, ‖directions j‖ := by
  obtain ⟨χ, hχ, hQ⟩ := anchoredFinSimilarityUnit_uniform_condition (d := d) (ℓ := ℓ)
  let η := (1 + RoughRegime.Upper.intervalRho a b) / 2
  have hρ1 := RoughRegime.Upper.intervalRho_lt_one a b ha hab
  have hρη : RoughRegime.Upper.intervalRho a b < η := by grind
  have hη1 : η < 1 := by grind
  have hη := (RoughRegime.Upper.intervalRho_pos a b ha hab).trans hρη
  let L := max (χ * b) W
  have hL : 0 ≤ L := by positivity
  let M := similarIncrementEnvelope _ a b
    (RoughRegime.Upper.intervalRho a b / η) χ L Y (anchoredFinTransport d ℓ)
  use max 1 M, inverseDerivativeRate (anchoredDimension d ℓ) a b η χ,
    by simp,
    inverseDerivativeRate_pos _ a b η χ hη hη1 hχ
  intro u v hu hv p q hpmeas hqmeas hp hq U V hU hV y hy m k directions
  let c :=
    populationInverseDerivativeCenter u v p q hpmeas hqmeas a b χ W ha.le (ha.trans hab).le hχ.le hW
    hp hq (by grind) (by grind) U V hU hV
  have hRate := inverseDerivativeRate_pos (anchoredDimension d ℓ) a b η χ hη hη1 hχ
  apply (paper_inverse_vector_derivative_bound _ a b ha hab η hρη hη1 χ hχ
    L Y hL hY (anchoredFinTransport d ℓ) y hy c m k directions).trans
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (by simp))
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right (le_max_right 1 M) (Nat.cast_nonneg _)
end

section
open Matrix
open scoped Matrix.Norms.L2Operator
/-- The two population vector families are the density-feature moment and the
response-feature moment, with the known Lebesgue Gram preconditioner. -/
def anchoredFinMomentFamilies (u : Covariate d)
    (p f : Covariate d → ℝ) : Bool → Fin (anchoredDimension d ℓ) → ℝ :=
  fun t i => anchoredPreconditionedMoment u p (if t then fun _ => 1 else f)
    ((Fintype.equivFin _).symm i)

theorem anchoredFinMomentFamilies_uniform_bound
    (b F) (hb : 0 ≤ b) (hF : 0 ≤ F) :
    ∃ W, 0 < W ∧ ∀ u ∈ unitCube d, ∀ p f,
      (∀ᵐ w ∂cubeVolume d, 0 ≤ p w ∧ p w ≤ b) →
      (∀ w ∈ unitCube d, |f w| ≤ F) →
      ∀ t, ‖anchoredFinMomentFamilies (ℓ := ℓ) u p f t‖ ≤ W := by
  obtain ⟨W, hW, hm⟩ := anchoredPreconditionedMoment_uniform_bound
      b (max 1 F) hb (by simp)
  use W, hW
  intro u hu p f hp hf t
  have hg : ∀ w ∈ unitCube d, |(if t then fun _ => 1 else f) w| ≤ max 1 F := by
    cases t
    all_goals grind
  apply (pi_norm_le_iff_of_nonneg hW.le).mpr
  intro i
  exact (norm_le_pi_norm _ ((Fintype.equivFin _).symm i)).trans (hm u hu p _ hp hg)

end

section
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
def dyadicNormalizedAnchor (j) (x : Covariate d) :=
  gridNormalizedAnchor (2 ^ j) (by positivity) x

def dyadicCellAffine (j) (x w : Covariate d) :=
  gridAffine (2 ^ j) (regularGridCell _ (by positivity) x) w

def dyadicNormalizedDensity (θ : RegressionParameter d) (j x) := θ.density ∘ dyadicCellAffine j x

def dyadicKnownGram (j : ℕ) (x : Covariate d) :
    Matrix (AnchoredIndex d ℓ) (AnchoredIndex d ℓ) ℝ := fun γ δ =>
  dyadicPilotScale d j * ∫ z in dyadicPilotCell j x,
    dyadicAnchoredFeature j x z γ * dyadicAnchoredFeature j x z δ ∂cubeVolume d

def dyadicPopulationGram (θ : RegressionParameter d) (j : ℕ) (x : Covariate d) :
    Matrix (AnchoredIndex d ℓ) (AnchoredIndex d ℓ) ℝ := fun γ δ =>
  dyadicPilotScale d j * ∫ z in dyadicPilotCell j x,
    dyadicAnchoredFeature j x z γ * dyadicAnchoredFeature j x z δ ∂designLaw θ

def dyadicPreconditionedGram (θ : RegressionParameter d) (j : ℕ)
    (x : Covariate d) : Matrix (AnchoredIndex d ℓ) (AnchoredIndex d ℓ) ℝ :=
  (dyadicKnownGram j x)⁻¹ * dyadicPopulationGram θ j x

theorem admissible_designLaw_setIntegral (C θ) (hθ : Admissible C θ)
    (s) (hs : MeasurableSet s) (f : Covariate d → ℝ) :
    ∫ z in s, f z ∂designLaw θ = ∫ z in s, θ.density z * f z ∂cubeVolume d := by
  unfold designLaw
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    hθ.1.ennreal_ofReal.aemeasurable (by simp) f hs]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hθ.2.2.1] with z hz
  rw [ENNReal.toReal_ofReal (C.densityLower_pos.le.trans hz.1)]
  rfl

theorem dyadicKnownGram_eq_normalized (j) (x : Covariate d) :
    dyadicKnownGram (ℓ := ℓ) j x = anchoredGram (dyadicNormalizedAnchor j x) := by
  ext γ δ
  simpa [dyadicKnownGram, dyadicPilotScale, dyadicPilotCell, Set.preimage, dyadicAnchoredFeature_affine, anchoredGram, dyadicNormalizedAnchor] using regular_grid_cell_integral (2 ^ j) (by positivity)
    (regularGridCell _ (by positivity) x)
    fun z => dyadicAnchoredFeature j x z γ * dyadicAnchoredFeature j x z δ

theorem dyadicPopulationGram_eq_normalized (C θ) (hθ : Admissible C θ) (j) (x : Covariate d) :
    dyadicPopulationGram (ℓ := ℓ) θ j x =
      anchoredDensityGram (dyadicNormalizedAnchor j x) (dyadicNormalizedDensity θ j x) := by
  ext γ δ
  change dyadicPilotScale d j * ∫ z in dyadicPilotCell j x,
    dyadicAnchoredFeature j x z γ * dyadicAnchoredFeature j x z δ ∂designLaw θ = _
  rw [admissible_designLaw_setIntegral C θ hθ _ (dyadicPilotCell_measurable j x)]
  simpa [dyadicPilotScale, dyadicPilotCell, Set.preimage, dyadicAnchoredFeature_affine, anchoredDensityGram, dyadicNormalizedAnchor, dyadicNormalizedDensity, dyadicCellAffine] using regular_grid_cell_integral (2 ^ j) (by positivity)
    (regularGridCell _ (by positivity) x)
    fun z => θ.density z * (dyadicAnchoredFeature j x z γ * dyadicAnchoredFeature j x z δ)

theorem dyadicNormalizedDensity_measurable (C θ) (hθ : Admissible C θ) (j) (x : Covariate d) :
    Measurable (dyadicNormalizedDensity θ j x) :=
  hθ.1.comp (gridAffineEquiv _ (by positivity) _).measurable

theorem dyadicNormalizedDensity_bounds (C θ) (hθ : Admissible C θ) (j x) :
    ∀ᵐ w ∂cubeVolume d, C.densityLower ≤ dyadicNormalizedDensity θ j x w ∧
      dyadicNormalizedDensity θ j x w ≤ C.densityUpper :=
  gridAffine_ae_pullback _ (by positivity) _ hθ.2.2.1

end

section
open MvPolynomial
def pilotPolynomialLinear (c : Fin q) (P : MvPolynomial (Fin d) ℝ)
    (response : Bool) : (Fin (Fintype.card (PilotBasisIndex q d ℓ)) → ℝ) →L[ℝ] ℝ :=
  ∑ β : PolynomialBox d ℓ, P.coeff (polynomialBoxExponent β) •
    ContinuousLinearMap.proj (Fintype.equivFin (PilotBasisIndex q d ℓ) ((c, β), response))

/-- A polynomial with a design-cell indicator and an optional response factor
is exactly a continuous linear function of the finite global coordinates. -/
theorem pilotPolynomialLinear_raw_apply (cell)
    (c : Fin q) (P) (hP : P.totalDegree ≤ ℓ)
    (response) (z : Observation d) :
    pilotPolynomialLinear (ℓ := ℓ) c P response (pilotRawVector cell z) =
      if cell z.1 = c then eval z.1 P * if response then z.2 else 1 else 0 := by
  classical
  simp only [pilotPolynomialLinear, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, pilotRawVector, Equiv.symm_apply_apply, smul_eq_mul,
    pilotBasisFeature]
  by_cases h : cell z.1 = c
  · simp [← mul_assoc, ← Finset.sum_mul]
    rw [polynomial_box_evaluation P hP]
    rfl
  simp_all

abbrev DyadicPilotLabelIndex (d j) := Fin d → Fin (2 ^ j)

def dyadicPilotLabel (j) (x : Covariate d) :=
  Fintype.equivFin (DyadicPilotLabelIndex d j)
    (regularGridCell _ (by positivity) x)

theorem dyadicPilotLabel_measurable (j) :
    Measurable (dyadicPilotLabel (d := d) j) :=
  (measurable_of_countable _).comp (regular_grid_cell_measurable _ _)

theorem dyadicPilotLabel_eq_iff (j) (x z : Covariate d) :
    dyadicPilotLabel j z = dyadicPilotLabel j x ↔ z ∈ dyadicPilotCell j x :=
  (Fintype.equivFin (DyadicPilotLabelIndex d j)).injective.eq_iff

def dyadicPilotPolynomial (j x)
    (a : LocalPilotIndex d ℓ) :=
  match a with
  | Sum.inl (γ, δ) => dyadicFeaturePolynomial j x γ * dyadicFeaturePolynomial j x δ
  | Sum.inr (Sum.inl γ) => dyadicFeaturePolynomial j x γ
  | Sum.inr (Sum.inr γ) => dyadicFeaturePolynomial j x γ

def dyadicPilotResponse (a : LocalPilotIndex d ℓ) :=
  match a with
  | Sum.inl _ => false
  | Sum.inr (Sum.inl _) => true
  | Sum.inr (Sum.inr _) => false

def dyadicPilotCoordinate (j) (x : Covariate d)
    (a : LocalPilotIndex d ℓ) :
    (Fin (Fintype.card (PilotBasisIndex (Fintype.card (DyadicPilotLabelIndex d j)) d (2 * ℓ))) → ℝ) →L[ℝ] ℝ :=
  dyadicPilotScale d j • pilotPolynomialLinear (dyadicPilotLabel j x)
    (dyadicPilotPolynomial j x a) (dyadicPilotResponse a)

/-- The exact raw current-cell feature is represented for every anchor and
observation by the same global feature vector. No moment equality is assumed. -/
theorem dyadicPilotCoordinate_raw_apply (j x)
    (a : LocalPilotIndex d ℓ) (z) :
    dyadicPilotCoordinate j x a (pilotRawVector (dyadicPilotLabel j) z) =
      dyadicPilotFeature j x a z := by
  rw [dyadicPilotCoordinate, ContinuousLinearMap.smul_apply,
    pilotPolynomialLinear_raw_apply _ _ _ ((by
      have dyadicFeaturePolynomial_degree (γ : AnchoredIndex d ℓ) : (dyadicFeaturePolynomial j x γ).totalDegree ≤ ℓ := by
        apply (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans
        apply (Finset.sum_le_sum _).trans γ.property.2
        intro i hi
        have hlinear : (C (2 ^ j) * (X i - C (x i))).totalDegree ≤ 1 := by
          apply (MvPolynomial.totalDegree_mul _ _).trans
          simp only [MvPolynomial.totalDegree_C, zero_add]
          exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
        exact (MvPolynomial.totalDegree_pow _ _).trans (by nlinarith)
      cases a with
      | inl a =>
        exact (MvPolynomial.totalDegree_mul _ _).trans
          ((Nat.add_le_add (dyadicFeaturePolynomial_degree a.1)
            (dyadicFeaturePolynomial_degree a.2)).trans_eq (by omega))
      | inr a =>
        cases a <;> exact (dyadicFeaturePolynomial_degree _).trans (by omega)))]
  simp only [(by
    have dyadicFeaturePolynomial_eval (z : Covariate d) (γ : AnchoredIndex d ℓ) : eval z (dyadicFeaturePolynomial j x γ) = dyadicAnchoredFeature j x z γ := by simp [dyadicFeaturePolynomial, dyadicAnchoredFeature, anchoredMonomial]
    cases a with
    | inl a => simp [dyadicPilotPolynomial, dyadicPilotResponse, dyadicPilotScalar,
        dyadicFeaturePolynomial_eval]
    | inr a =>
      cases a <;> simp [dyadicPilotPolynomial, dyadicPilotResponse, dyadicPilotScalar,
        dyadicFeaturePolynomial_eval, mul_comm] : eval z.1 (dyadicPilotPolynomial j x a) * (if dyadicPilotResponse a then z.2 else 1) =
    dyadicPilotScalar j x a z), dyadicPilotFeature]
  by_cases h : z.1 ∈ dyadicPilotCell j x
  · have he := (dyadicPilotLabel_eq_iff j x z.1).mpr h
    simp_all
  · have he : dyadicPilotLabel j z.1 ≠ dyadicPilotLabel j x :=
      by grind [dyadicPilotLabel_eq_iff]
    simp_all
end

section
open Matrix
open scoped Matrix.Norms.L2Operator
def dyadicResponseMoment (θ : RegressionParameter d) (j : ℕ)
    (x : Covariate d) : AnchoredIndex d ℓ → ℝ :=
  fun γ => dyadicPilotScale d j * ∫ z in dyadicPilotCell j x,
    dyadicAnchoredFeature j x z γ * θ.regression z ∂designLaw θ

def dyadicConstantMoment (θ : RegressionParameter d) (j : ℕ)
    (x : Covariate d) : AnchoredIndex d ℓ → ℝ :=
  fun γ => dyadicPilotScale d j * ∫ z in dyadicPilotCell j x,
    dyadicAnchoredFeature j x z γ ∂designLaw θ

/-- A measurable function of the observed design integrates under the exact
design marginal. This follows from the actual observation measure's map. -/
theorem observationLaw_integral_design (C θ) (hθ : Admissible C θ) (g : Covariate d → ℝ)
    (hg : Measurable g) : ∫ z, g z.1 ∂observationLaw θ = ∫ x, g x ∂designLaw θ := by
  have hp := observationLaw_fst_measurePreserving C θ hθ
  rw [← hp.map_eq]
  exact (integral_map hp.aemeasurable hg.aestronglyMeasurable).symm

theorem dyadicPilotPopulation_gram (C θ) (hθ : Admissible C θ) (j x)
    (γ δ : AnchoredIndex d ℓ) :
    dyadicPilotPopulation θ j x (Sum.inl (γ, δ)) = dyadicPopulationGram θ j x γ δ := by
  unfold dyadicPilotPopulation dyadicPilotFeature
  rw [integral_const_mul]
  change dyadicPilotScale d j * ∫ z, (dyadicPilotCell j x).indicator
      (fun z => dyadicAnchoredFeature j x z γ * dyadicAnchoredFeature j x z δ) z.1
        ∂observationLaw θ = dyadicPilotScale d j * ∫ z in dyadicPilotCell j x,
          dyadicAnchoredFeature j x z γ * dyadicAnchoredFeature j x z δ ∂designLaw θ
  have hg : Measurable fun z => dyadicAnchoredFeature j x z γ * dyadicAnchoredFeature j x z δ :=
    (dyadicAnchoredFeature_measurable j x γ).mul (dyadicAnchoredFeature_measurable j x δ)
  rw [observationLaw_integral_design C θ hθ _
    (hg.indicator (dyadicPilotCell_measurable j x)), integral_indicator (dyadicPilotCell_measurable j x)]

theorem dyadicPilotPopulation_constant (C θ) (hθ : Admissible C θ) (j x)
    (γ : AnchoredIndex d ℓ) :
    dyadicPilotPopulation θ j x (Sum.inr (Sum.inr γ)) = dyadicConstantMoment θ j x γ := by
  unfold dyadicPilotPopulation dyadicPilotFeature
  rw [integral_const_mul]
  change dyadicPilotScale d j * ∫ z, (dyadicPilotCell j x).indicator
      (fun z => dyadicAnchoredFeature j x z γ) z.1 ∂observationLaw θ = _
  rw [observationLaw_integral_design C θ hθ _
    ((dyadicAnchoredFeature_measurable j x γ).indicator (dyadicPilotCell_measurable j x)),
    integral_indicator (dyadicPilotCell_measurable j x)]
  rfl

/-- The response vector's genuine mean uses the conditional zero mean of the
original errors, even when their conditional laws depend on the design. -/
theorem dyadicPilotPopulation_response (C θ) (hθ : Admissible C θ) (j x)
    (hx : x ∈ unitCube d) (γ : AnchoredIndex d ℓ) :
    dyadicPilotPopulation θ j x (Sum.inr (Sum.inl γ)) = dyadicResponseMoment θ j x γ := by
  let := observationLaw_isProbability C θ hθ
  unfold dyadicPilotPopulation
  rw [observationLaw_integral_conditioning C θ hθ _
    ((dyadicPilotFeature_memLp_two C θ hθ j x hx _).integrable (by norm_num))]
  have heq : (fun z => ∫ u, dyadicPilotFeature j x (Sum.inr (Sum.inl γ))
      (z, θ.regression z + u) ∂θ.errors z) =ᵐ[designLaw θ]
      fun z => dyadicPilotScale d j * (dyadicPilotCell j x).indicator
        (fun z => dyadicAnchoredFeature j x z γ * θ.regression z) z := by
    filter_upwards [hθ.2.2.2.2.2.2.2] with z hz
    by_cases hcell : z ∈ dyadicPilotCell j x
    · have hi : (fun u => dyadicPilotFeature j x (Sum.inr (Sum.inl γ)) (z, θ.regression z + u)) =
          fun u => dyadicPilotScale d j * ((θ.regression z + u) * dyadicAnchoredFeature j x z γ) := by
        simp [dyadicPilotFeature, dyadicPilotScalar, hcell]
      rw [hi, integral_const_mul, integral_mul_const]
      simp only [indicator_of_mem hcell]
      rw [integral_add (integrable_const _) hz.1, integral_const, hz.2.2.2.1]
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one]
      ring
    · simp [dyadicPilotFeature, hcell]
  rw [integral_congr_ae heq, integral_const_mul, integral_indicator (dyadicPilotCell_measurable j x)]
  rfl

theorem dyadicResponseMoment_eq_normalized (C θ) (hθ : Admissible C θ) (j) (x : Covariate d) :
    dyadicResponseMoment (ℓ := ℓ) θ j x =
      anchoredVectorMoment (dyadicNormalizedAnchor j x) (dyadicNormalizedDensity θ j x)
        (θ.regression ∘ dyadicCellAffine j x) := by
  funext γ
  unfold dyadicResponseMoment
  rw [admissible_designLaw_setIntegral C θ hθ _ (dyadicPilotCell_measurable j x)]
  have h := regular_grid_cell_integral (2 ^ j) (by positivity)
    (regularGridCell _ (by positivity) x)
    fun z => θ.density z * (dyadicAnchoredFeature j x z γ * θ.regression z)
  change (2 ^ j : ℕ) ^ d * ∫ z in dyadicPilotCell j x,
    θ.density z * (dyadicAnchoredFeature j x z γ * θ.regression z) ∂cubeVolume d = _ at h
  rw [show dyadicPilotScale d j = (2 ^ j : ℕ) ^ d by simp [dyadicPilotScale], h]
  unfold anchoredVectorMoment dyadicNormalizedDensity dyadicCellAffine dyadicNormalizedAnchor
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun w => by
    dsimp
    rw [dyadicAnchoredFeature_affine]
    ring

theorem dyadicConstantMoment_eq_normalized (C θ) (hθ : Admissible C θ) (j) (x : Covariate d) :
    dyadicConstantMoment (ℓ := ℓ) θ j x =
      anchoredVectorMoment (dyadicNormalizedAnchor j x) (dyadicNormalizedDensity θ j x) fun _ => 1 := by
  funext γ
  unfold dyadicConstantMoment
  rw [admissible_designLaw_setIntegral C θ hθ _ (dyadicPilotCell_measurable j x)]
  have h := regular_grid_cell_integral (2 ^ j) (by positivity)
    (regularGridCell _ (by positivity) x) fun z => θ.density z * dyadicAnchoredFeature j x z γ
  change (2 ^ j : ℕ) ^ d * ∫ z in dyadicPilotCell j x,
    θ.density z * dyadicAnchoredFeature j x z γ ∂cubeVolume d = _ at h
  rw [show dyadicPilotScale d j = (2 ^ j : ℕ) ^ d by simp [dyadicPilotScale], h]
  unfold anchoredVectorMoment dyadicNormalizedDensity dyadicCellAffine dyadicNormalizedAnchor
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun w => by
    dsimp
    rw [dyadicAnchoredFeature_affine]
    simp
end

section
open Matrix
open scoped Matrix.Norms.L2Operator
def localPilotRow (a : LocalPilotIndex d ℓ) :=
  match a with
  | Sum.inl (γ, _) => γ
  | Sum.inr (Sum.inl γ) => γ
  | Sum.inr (Sum.inr γ) => γ

def localPilotReplaceRow (a : LocalPilotIndex d ℓ)
    (β : AnchoredIndex d ℓ) : LocalPilotIndex d ℓ :=
  match a with
  | Sum.inl (_, δ) => Sum.inl (β, δ)
  | Sum.inr (Sum.inl _) => Sum.inr (Sum.inl β)
  | Sum.inr (Sum.inr _) => Sum.inr (Sum.inr β)

/-- Precisely `K 1_I (B⁻¹ψψᵀ, B⁻¹ψY, B⁻¹ψ)` from the manuscript. -/
def preconditionedPilotFeature (j x)
    (a : LocalPilotIndex d ℓ) (z) :=
  ∑ β : AnchoredIndex d ℓ, (dyadicKnownGram j x)⁻¹ (localPilotRow a) β *
    dyadicPilotFeature j x (localPilotReplaceRow a β) z

def preconditionedPilotPopulation (θ j x) (a : LocalPilotIndex d ℓ) :=
  ∫ z, preconditionedPilotFeature j x a z ∂observationLaw θ

theorem preconditionedPilotFeature_memLp_two (C θ) (hθ : Admissible C θ) (j x)
    (hx : x ∈ unitCube d) (a : LocalPilotIndex d ℓ) :
    MemLp (preconditionedPilotFeature j x a) 2 (observationLaw θ) :=
  memLp_finsetSum Finset.univ fun β _ =>
    (dyadicPilotFeature_memLp_two C θ hθ j x hx _).const_mul _

/-- The exact preconditioned means are the known linear transform of the
original-law raw means; no population equivalence is assumed. -/
theorem preconditionedPilotPopulation_eq_sum (C θ) (hθ : Admissible C θ) (j x)
    (hx : x ∈ unitCube d) (a) :
    preconditionedPilotPopulation θ j x a =
      ∑ β : AnchoredIndex d ℓ, (dyadicKnownGram j x)⁻¹ (localPilotRow a) β *
        dyadicPilotPopulation θ j x (localPilotReplaceRow a β) := by
  let := observationLaw_isProbability C θ hθ
  unfold preconditionedPilotPopulation preconditionedPilotFeature
  rw [integral_finsetSum _ fun β _ =>
    ((dyadicPilotFeature_memLp_two C θ hθ j x hx _).integrable (by norm_num)).const_mul _]
  simp [integral_const_mul, dyadicPilotPopulation]

theorem dyadicKnownGram_inverse_uniform_bound :
    ∃ L, 0 < L ∧ ∀ j, ∀ x ∈ unitCube d, ‖(dyadicKnownGram (ℓ := ℓ) j x)⁻¹‖ ≤ L := by
  obtain ⟨L, hL, hbound⟩ := anchoredGram_inverse_uniform_bound
  use L, hL
  intro j x hx
  rw [dyadicKnownGram_eq_normalized]
  exact hbound _ (gridNormalizedAnchor_mem_cube _ _ x hx)

/-- One fixed inverse-Gram bound is selected once for the feature geometry. -/
def pilotInverseBound (d ℓ) :=
  Classical.choose (dyadicKnownGram_inverse_uniform_bound (d := d) (ℓ := ℓ))

theorem pilotInverseBound_pos (d ℓ) : 0 < pilotInverseBound d ℓ :=
  (Classical.choose_spec (dyadicKnownGram_inverse_uniform_bound (d := d) (ℓ := ℓ))).1

def preconditionedPilotMomentConstant (C : ModelConstants d) (ℓ) :=
  max 1 (Fintype.card (AnchoredIndex d ℓ) ^ 2 * pilotInverseBound d ℓ ^ 2 *
    dyadicPilotMomentConstant C)

theorem preconditionedPilotMomentConstant_pos (C : ModelConstants d) (ℓ) :
    0 < preconditionedPilotMomentConstant C ℓ := zero_lt_one.trans_le (le_max_left _ _)

end

end NearlyMinimax

namespace NearlyMinimax.KernelMomentBounds
section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem pi_norm_sq_le_sum_sq (v : Fin p → ℝ) : ‖v‖ ^ 2 ≤ ∑ a, v a ^ 2 := (pow_le_pow_left₀ (norm_nonneg _) (by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro a
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt (Finset.single_le_sum (fun a _ => sq_nonneg (v a)) (Finset.mem_univ a))) 2).trans_eq (Real.sq_sqrt (by positivity))

/-- Coordinatewise L² gives genuine vector L² and a sharp dimension-free
comparison with the sum of coordinate energies. -/
theorem vector_memLp_two (X : Ω → Fin p → ℝ) (hm : Measurable X)
    (hL2 : ∀ a, MemLp (fun ω => X ω a) 2 μ) : MemLp X 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  apply (integrable_finsetSum Finset.univ fun a _ => (hL2 a).integrable_sq).mono' (by fun_prop)
  simp [pi_norm_sq_le_sum_sq]

theorem vector_second_le_sum_coordinates (X : Ω → Fin p → ℝ) (hm : Measurable X)
    (hL2 : ∀ a, MemLp (fun ω => X ω a) 2 μ) :
    ∫ ω, ‖X ω‖ ^ 2 ∂μ ≤ ∑ a, ∫ ω, X ω a ^ 2 ∂μ := by
  have h := integral_mono (vector_memLp_two X hm hL2).norm.integrable_sq (integrable_finsetSum Finset.univ fun a _ => (hL2 a).integrable_sq) fun ω => ((pow_le_pow_left₀ (norm_nonneg _) (by
      apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
      intro a
      simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt (Finset.single_le_sum (fun a _ => sq_nonneg ((X ω) a)) (Finset.mem_univ a))) 2).trans_eq (Real.sq_sqrt (by positivity)))
  rwa [integral_finsetSum _ fun a _ => (hL2 a).integrable_sq] at h

/-- A factorial derivative cap produces the precise factorial power series
used in the pilot budget, proved from actual independent feature moments. -/
theorem factorial_kernel_budget
    (H : ContinuousMultilinearMap ℝ _ ℝ)
    (X : Fin k → Ω → Fin p → ℝ) (hind : iIndepFun X μ)
    (hm : ∀ i, Measurable (X i)) (hL2 : ∀ i a, MemLp (fun ω => X i ω a) 2 μ)
    (E a c Λ) (hE : 0 ≤ E) (ha : 0 ≤ a) (hc : 0 ≤ c) (hΛ : 0 < Λ)
    (henergy : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂μ ≤ E)
    (hderiv : ‖H‖ ≤ a * k.factorial * c ^ k) :
    ((k.factorial : ℝ) * Λ ^ k)⁻¹ * ∫ ω, H (fun i => X i ω) ^ 2 ∂μ ≤
      a ^ 2 * k.factorial * (c ^ 2 * E / Λ) ^ k := by
  have he : ∫ ω, H (fun i => X i ω) ^ 2 ∂μ ≤ ‖H‖ ^ 2 * E ^ k := by
    classical
    have hnorm i := (vector_memLp_two _ (hm i) (hL2 i)).norm
    have hind' : iIndepFun (fun i ω => ‖X i ω‖ ^ 2) μ :=
      hind.comp (fun _ => fun v => ‖v‖ ^ 2)
        (by fun_prop)
    have hmeas' i : Measurable fun ω => ‖X i ω‖ ^ 2 := by fun_prop
    have hd := LiftL2.independent_finset_product_integrable hind' hmeas'
      (fun i => (hnorm i).integrable_sq) Finset.univ
    have hcomp : ∫ ω, H (fun i => X i ω) ^ 2 ∂μ ≤
        ‖H‖ ^ 2 * ∫ ω, ∏ i : Fin k, ‖X i ω‖ ^ 2 ∂μ := by
      rw [← integral_const_mul]
      apply integral_mono (LiftL2.multilinear_kernel_memLp_two H.toMultilinearMap
      (Function.Embedding.refl _) X hind hm hL2).integrable_sq (by fun_prop)
      intro ω
      simpa [mul_pow, Finset.prod_pow] using
        pow_le_pow_left₀ (norm_nonneg _) (H.le_opNorm _) 2
    rw [hind'.integral_fun_prod_eq_prod_integral (by fun_prop)] at hcomp
    apply hcomp.trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    calc
      _ ≤ ∏ _i : Fin k, E := Finset.prod_le_prod₀
        fun i _ => by positivity (by simp_all)
      _ = _ := by simp
  have hd := pow_le_pow_left₀ (norm_nonneg _) hderiv 2
  apply (mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_right hd (by positivity)))
    (show 0 ≤ (k.factorial * Λ ^ k)⁻¹ by positivity)).trans_eq
  simp [div_pow]
  field_simp <;> ring
end

end NearlyMinimax.KernelMomentBounds

namespace NearlyMinimax
theorem regular_grid_same_cell_congr (h : k = l) (hk hl)
    (x z : Covariate d) : regularGridCell k hk z = regularGridCell k hk x ↔
      regularGridCell l hl z = regularGridCell l hl x := by
  grind

theorem regular_grid_index_parent (k hk x) :
    (regularGridIndex (2 * k) (by omega) x).val / 2 = (regularGridIndex k hk x).val := by
  have hre : (2 * k : ℕ) * x = k * x * (2 : ℕ) := by grind
  have hf : ⌊(2 * k : ℕ) * x⌋₊ / 2 = ⌊k * x⌋₊ := by
    rw [hre, Nat.mul_cast_floor_div_cancel (by simp)]
  simp only [regularGridIndex]
  omega

theorem dyadicPilotCell_subset_parent (j) (x : Covariate d) :
    dyadicPilotCell j x ⊆ dyadicPilotCell (j - 1) x := by
  cases j with
  | zero => simp
  | succ j =>
    intro z hz
    have regular_grid_cell_parent_eq (k hk) (h : regularGridCell _ (by omega) z = regularGridCell (2 * k) (by omega) x) : regularGridCell k hk z = regularGridCell k hk x := by
      funext i
      apply Fin.ext
      have hi := congrArg (fun c => (c i).val / 2) h
      change (regularGridIndex (2 * k) (by omega) (z i)).val / 2 =
        (regularGridIndex (2 * k) (by omega) (x i)).val / 2 at hi
      rwa [regular_grid_index_parent k hk, regular_grid_index_parent k hk] at hi
    apply regular_grid_cell_parent_eq (2 ^ j) (by positivity)
    change regularGridCell _ (by positivity) z =
      regularGridCell _ (by positivity) x at hz
    grind

section
open Matrix
open scoped Matrix.Norms.L2Operator
def anchoredFinIndex (i : Fin (anchoredDimension d ℓ)) :=
  (Fintype.equivFin _).symm i

def dyadicIncrementFeature (j x)
    (v : incrementVariables (anchoredDimension d ℓ)) (z : Observation d) :=
  match v with
  | Sum.inl m => match m with
    | Sum.inl it =>
      preconditionedPilotFeature j x (Sum.inl (anchoredFinIndex it.1, anchoredFinIndex it.2)) z
    | Sum.inr it =>
      if j = 0 then if it.2.1 = it.2.2 then 1 else 0 else
        preconditionedPilotFeature (j - 1) x (Sum.inl (anchoredFinIndex it.2.1, anchoredFinIndex it.2.2)) z
  | Sum.inr pri =>
    if pri.1 && j == 0 then 0 else
      preconditionedPilotFeature (if pri.1 then j - 1 else j) x
        (if pri.2.1 then Sum.inr (Sum.inr (anchoredFinIndex pri.2.2))
          else Sum.inr (Sum.inl (anchoredFinIndex pri.2.2))) z

def dyadicIncrementRawVector (j : ℕ) (x : Covariate d) (z : Observation d) :
    Fin (Fintype.card (incrementVariables (anchoredDimension d ℓ))) → ℝ :=
  fun a => dyadicIncrementFeature j x
    ((Fintype.equivFin _).symm a) z

def dyadicIncrementRawMean (θ : RegressionParameter d) (j : ℕ) (x : Covariate d) :
    Fin (Fintype.card (incrementVariables (anchoredDimension d ℓ))) → ℝ :=
  fun a => ∫ z, dyadicIncrementRawVector j x z a ∂observationLaw θ

theorem dyadicIncrementFeature_measurable (j x)
    (v : incrementVariables (anchoredDimension d ℓ)) : Measurable (dyadicIncrementFeature j x v) := by
  have preconditionedPilotFeature_measurable (j) (a : LocalPilotIndex d ℓ) : Measurable (preconditionedPilotFeature j x a) := Finset.measurable_sum Finset.univ fun β _ =>
      measurable_const.mul (dyadicPilotFeature_measurable j x _)
  cases v with
  | inl v =>
    cases v with
    | inl v =>
      exact preconditionedPilotFeature_measurable j _
    | inr v =>
      change Measurable fun z => if j = 0 then
        if v.2.1 = v.2.2 then 1 else 0 else
        preconditionedPilotFeature _ x
          _ z
      split_ifs <;> first | exact measurable_const | exact preconditionedPilotFeature_measurable _ _
  | inr v =>
    rcases v with ⟨parent, response, i⟩
    change Measurable fun z => if parent && j == 0 then 0 else
      preconditionedPilotFeature _ x
        _ z
    split_ifs <;> first | exact measurable_const | exact preconditionedPilotFeature_measurable _ _

theorem dyadicIncrementRawVector_measurable (j) (x : Covariate d) :
    Measurable (dyadicIncrementRawVector (ℓ := ℓ) j x) :=
  measurable_pi_iff.mpr fun _ => dyadicIncrementFeature_measurable j x _

theorem dyadicIncrementFeature_memLp_two (C θ) (hθ : Admissible C θ) (j x)
    (hx : x ∈ unitCube d) (v : incrementVariables (anchoredDimension d ℓ)) :
    MemLp (dyadicIncrementFeature j x v) 2 (observationLaw θ) := by
  let := observationLaw_isProbability C θ hθ
  cases v with
  | inl v =>
    cases v with
    | inl v =>
      exact preconditionedPilotFeature_memLp_two C θ hθ j x hx _
    | inr v =>
      change MemLp (fun z => if j = 0 then
        if v.2.1 = v.2.2 then 1 else 0 else
        preconditionedPilotFeature _ x
          _ z) 2 _
      split_ifs <;> first | exact memLp_const _ | exact preconditionedPilotFeature_memLp_two C θ hθ _ x hx _
  | inr v =>
    rcases v with ⟨parent, response, i⟩
    change MemLp (fun z => if parent && j == 0 then 0 else
      preconditionedPilotFeature (if parent then j - 1 else j) x
        (if response then Sum.inr (Sum.inr (anchoredFinIndex i))
          else Sum.inr (Sum.inl (anchoredFinIndex i))) z) 2 _
    split_ifs <;> first | exact memLp_const _ | exact preconditionedPilotFeature_memLp_two C θ hθ _ x hx _

/-- The finite-coordinate current Gram and the two true vector moment families. -/
def dyadicFinPilotGram (θ : RegressionParameter d) (j : ℕ) (x : Covariate d) :
    Matrix (Fin (anchoredDimension d ℓ)) (Fin (anchoredDimension d ℓ)) ℝ :=
  anchoredFinReindex d ℓ (dyadicPreconditionedGram θ j x)

def dyadicFinPilotMoments (θ : RegressionParameter d) (j : ℕ) (x : Covariate d) :
    Bool → Fin (anchoredDimension d ℓ) → ℝ :=
  fun response i => preconditionedPilotPopulation θ j x
    (if response then Sum.inr (Sum.inr (anchoredFinIndex i))
      else Sum.inr (Sum.inl (anchoredFinIndex i)))

def dyadicIncrementPopulation (θ : RegressionParameter d) (j : ℕ) (x : Covariate d) :
    incrementVariables (anchoredDimension d ℓ) → ℝ :=
  incrementValuation (dyadicFinPilotGram θ j x)
    (if j = 0 then 1 else dyadicFinPilotGram θ (j - 1) x)
    (dyadicFinPilotMoments θ j x)
    (if j = 0 then 0 else dyadicFinPilotMoments θ (j - 1) x)

theorem dyadicIncrementRawMean_eq_population (C θ) (hθ : Admissible C θ) (j x)
    (hx : x ∈ unitCube d) :
    dyadicIncrementRawMean θ j x = fun a =>
      dyadicIncrementPopulation θ j x
        ((Fintype.equivFin (incrementVariables (anchoredDimension d ℓ))).symm a) := by
  funext a
  have dyadicIncrementFeature_integral (v : incrementVariables (anchoredDimension d ℓ)) : ∫ z, dyadicIncrementFeature j x v z ∂observationLaw θ =
    dyadicIncrementPopulation θ j x v := by
    let := observationLaw_isProbability C θ hθ
    cases v with
    | inl v =>
      have preconditionedPilotPopulation_gram (j) (γ δ : AnchoredIndex d ℓ) : preconditionedPilotPopulation θ j x (Sum.inl (γ, δ)) =
        dyadicPreconditionedGram θ j x γ δ := by
        rw [preconditionedPilotPopulation_eq_sum C θ hθ j x hx]
        simp [localPilotRow, localPilotReplaceRow, dyadicPilotPopulation_gram C θ hθ,
          dyadicPreconditionedGram, Matrix.mul_apply]
      cases v with
      | inl v =>
        exact preconditionedPilotPopulation_gram j _ _
      | inr v =>
        by_cases hj : j = 0
        · simp [dyadicIncrementFeature, dyadicIncrementPopulation, incrementValuation,
            RoughRegime.CombinedPolynomial.entryValuation, hj, Matrix.one_apply]
        · simpa [dyadicIncrementFeature, dyadicIncrementPopulation, incrementValuation, RoughRegime.CombinedPolynomial.entryValuation, dyadicFinPilotGram, anchoredFinReindex, anchoredFinIndex, hj, preconditionedPilotPopulation] using
            preconditionedPilotPopulation_gram _
              _ _
    | inr v =>
      rcases v with ⟨parent, response, i⟩
      cases parent <;> cases response <;> by_cases hj : j = 0
      all_goals simp [dyadicIncrementFeature, dyadicIncrementPopulation, incrementValuation,
        dyadicFinPilotMoments, hj, preconditionedPilotPopulation]
  exact dyadicIncrementFeature_integral _

theorem dyadicFinPilotGram_eq_normalized (C θ) (hθ : Admissible C θ) (j) (x : Covariate d) :
    dyadicFinPilotGram (ℓ := ℓ) θ j x =
      anchoredFinNormalizedGram (dyadicNormalizedAnchor j x) (dyadicNormalizedDensity θ j x) := by
  unfold dyadicFinPilotGram dyadicPreconditionedGram anchoredFinNormalizedGram
  rw [dyadicKnownGram_eq_normalized, dyadicPopulationGram_eq_normalized C θ hθ]

theorem dyadicFinPilotMoments_eq_normalized (C θ) (hθ : Admissible C θ) (j x)
    (hx : x ∈ unitCube d) (t) (i : Fin (anchoredDimension d ℓ)) :
    dyadicFinPilotMoments θ j x t i =
      anchoredPreconditionedMoment (dyadicNormalizedAnchor j x) (dyadicNormalizedDensity θ j x)
        (if t then fun _ => 1 else θ.regression ∘ dyadicCellAffine j x) (anchoredFinIndex i) := by
  cases t
  · have preconditionedPilotPopulation_response : preconditionedPilotPopulation θ j x (Sum.inr (Sum.inl (anchoredFinIndex i))) =
      anchoredPreconditionedMoment (dyadicNormalizedAnchor j x) (dyadicNormalizedDensity θ j x)
        (θ.regression ∘ dyadicCellAffine j x) (anchoredFinIndex i) := by
      rw [preconditionedPilotPopulation_eq_sum C θ hθ j x hx]
      simp [localPilotRow, localPilotReplaceRow, dyadicPilotPopulation_response C θ hθ j x hx,
        dyadicKnownGram_eq_normalized, anchoredPreconditionedMoment, Matrix.mulVec, dotProduct,
        dyadicResponseMoment_eq_normalized C θ hθ]
    exact preconditionedPilotPopulation_response
  · have preconditionedPilotPopulation_constant : preconditionedPilotPopulation θ j x (Sum.inr (Sum.inr (anchoredFinIndex i))) =
      anchoredPreconditionedMoment (dyadicNormalizedAnchor j x) (dyadicNormalizedDensity θ j x)
        (fun _ => 1) (anchoredFinIndex i) := by
      rw [preconditionedPilotPopulation_eq_sum C θ hθ j x hx]
      simp [localPilotRow, localPilotReplaceRow, dyadicPilotPopulation_constant C θ hθ,
        dyadicKnownGram_eq_normalized, anchoredPreconditionedMoment, Matrix.mulVec, dotProduct,
        dyadicConstantMoment_eq_normalized C θ hθ]
    exact preconditionedPilotPopulation_constant

theorem dyadicIncrementRawVector_sample_facts (C θ) (hθ : Admissible C θ) (j x)
    (hx : x ∈ unitCube d) :
    iIndepFun (fun i z => dyadicIncrementRawVector (ℓ := ℓ) j x (z i)) (sampleLaw θ n) ∧
    (∀ i, Measurable fun z : Fin n → Observation d => dyadicIncrementRawVector (ℓ := ℓ) j x (z i)) ∧
    (∀ i t, IdentDistrib
      (fun z => dyadicIncrementRawVector j x (z i))
      (fun z => dyadicIncrementRawVector (ℓ := ℓ) j x (z t)) (sampleLaw θ n) (sampleLaw θ n)) ∧
    (∀ (i) a, MemLp (fun z => dyadicIncrementRawVector (ℓ := ℓ) j x (z i) a)
      2 (sampleLaw θ n)) ∧
    ∀ (i) a, ∫ z : Fin n → Observation d, dyadicIncrementRawVector (ℓ := ℓ) j x (z i) a ∂sampleLaw θ n =
      dyadicIncrementRawMean θ j x a := by
  let := observationLaw_isProbability C θ hθ
  have hm := dyadicIncrementRawVector_measurable (ℓ := ℓ) j x
  have hp i : MeasurePreserving _
      (sampleLaw θ n) _ := measurePreserving_eval _ i
  refine ⟨iIndepFun_pi (by fun_prop),
    by fun_prop, ?_, ?_, ?_⟩
  · intro i t
    have ht : IdentDistrib _
        _ _ _ :=
      ⟨(hp i).aemeasurable, (hp t).aemeasurable, (hp i).map_eq.trans (hp t).map_eq.symm⟩
    exact ht.comp hm
  · intro i a
    exact (dyadicIncrementFeature_memLp_two C θ hθ j x hx _).comp_measurePreserving (hp i)
  · intro i a
    exact integral_comp_eval
      (dyadicIncrementFeature_measurable j x
        _).aestronglyMeasurable

theorem dyadicIncrementRawVector_sample_second_le (C θ) (hθ : Admissible C θ) (j x)
    (hx : x ∈ unitCube d) (i) :
    ∫ z : Fin n → Observation d, ‖dyadicIncrementRawVector (ℓ := ℓ) j x (z i)‖ ^ 2 ∂sampleLaw θ n ≤
      Fintype.card (incrementVariables (anchoredDimension d ℓ)) *
        preconditionedPilotMomentConstant C ℓ * dyadicPilotScale d j := by
  let := observationLaw_isProbability C θ hθ
  unfold sampleLaw
  rw [integral_comp_eval (μ := fun _ => observationLaw θ)
    ((dyadicIncrementRawVector_measurable j x).norm.pow_const 2).aestronglyMeasurable]
  let := observationLaw_isProbability C θ hθ
  apply (KernelMomentBounds.vector_second_le_sum_coordinates _
    (dyadicIncrementRawVector_measurable j x) fun _ => dyadicIncrementFeature_memLp_two C θ hθ j x hx _).trans
  have dyadicIncrementFeature_second_le (v : incrementVariables (anchoredDimension d ℓ)) : ∫ z, dyadicIncrementFeature j x v z ^ 2 ∂observationLaw θ ≤
    preconditionedPilotMomentConstant C ℓ * dyadicPilotScale d j := by
    let := observationLaw_isProbability C θ hθ
    have hC := preconditionedPilotMomentConstant_pos C ℓ
    have hroot : 1 ≤ preconditionedPilotMomentConstant C ℓ := le_max_left _ _
    have hK : 1 ≤ dyadicPilotScale d j := by
      exact one_le_pow₀ (one_le_pow₀ (by norm_num))
    have hnon : 0 ≤ preconditionedPilotMomentConstant C ℓ * dyadicPilotScale d j :=
      by positivity
    have preconditionedPilotFeature_uniform_second_le (j) (a : LocalPilotIndex d ℓ) : ∫ z, preconditionedPilotFeature j x a z ^ 2 ∂observationLaw θ ≤
      preconditionedPilotMomentConstant C ℓ * dyadicPilotScale d j := by
      apply ((by
        letI : Nonempty _ := ⟨localPilotRow a⟩
        let B := (dyadicKnownGram (ℓ := ℓ) j x)⁻¹
        let f β z := B (localPilotRow a) β *
          dyadicPilotFeature j x (localPilotReplaceRow a β) z
        have hlp β : MemLp (f β) 2 _ :=
          (dyadicPilotFeature_memLp_two C θ hθ j x hx _).const_mul _
        have hfirst := by
          have h := integral_mono (preconditionedPilotFeature_memLp_two C θ hθ j x hx a).integrable_sq ((integrable_finsetSum Finset.univ fun β _ => (hlp β).integrable_sq).const_mul _)
            fun z => sq_sum_le_card_mul_sum_sq
          rwa [integral_const_mul, integral_finsetSum _ fun β _ => (hlp β).integrable_sq] at h
        have hb β : |B (localPilotRow a) β| ≤ (pilotInverseBound d ℓ) := by
          calc
            _ = _ := by rfl
            _ ≤ _ := matrix_real_entry_norm_le B _ β
            _ ≤ (pilotInverseBound d ℓ) := (((Classical.choose_spec (dyadicKnownGram_inverse_uniform_bound (d := d) (ℓ := ℓ))).2 j x hx))
        have hcoord β : ∫ z, f β z ^ 2 ∂observationLaw θ ≤
            (pilotInverseBound d ℓ) ^ 2 * dyadicPilotMomentConstant C * dyadicPilotScale d j := by
          simp [f, mul_pow, integral_const_mul]
          exact (mul_le_mul_of_nonneg_left (dyadicPilotFeature_second_le C θ hθ j x hx _)
            (sq_nonneg _)).trans
            (by nlinarith [mul_le_mul_of_nonneg_right (by
            simpa using pow_le_pow_left₀ (abs_nonneg _) (hb β) 2) (mul_nonneg ((by
              have hden := C.one_lt_densityUpper
              have hresp := responseSecondBound_pos C
              unfold dyadicPilotMomentConstant
              positivity : 0 < dyadicPilotMomentConstant C)).le (dyadicPilotScale_pos d j).le)])
        apply hfirst.trans
        apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ => hcoord β)
          (Nat.cast_nonneg _)).trans_eq
        simp [pow_two, mul_assoc] : ∫ z, preconditionedPilotFeature j x a z ^ 2 ∂observationLaw θ ≤
        Fintype.card (AnchoredIndex d ℓ) ^ 2 * (pilotInverseBound d ℓ) ^ 2 *
          dyadicPilotMomentConstant C * dyadicPilotScale d j)).trans
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (dyadicPilotScale_pos d j).le
    have dyadicPilotScale_parent_le : dyadicPilotScale d (j - 1) ≤ dyadicPilotScale d j := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by simp)) d
    have hparent a :=
      (preconditionedPilotFeature_uniform_second_le _ a).trans
        (mul_le_mul_of_nonneg_left (dyadicPilotScale_parent_le) hC.le)
    cases v with
    | inl v =>
      cases v with
      | inl v =>
        exact preconditionedPilotFeature_uniform_second_le j _
      | inr v =>
        dsimp [dyadicIncrementFeature]
        split_ifs <;> first
          | simpa using (mul_le_mul hroot hK (by norm_num : (0 : ℝ) ≤ 1) hC.le)
          | simpa using hnon
          | exact hparent _
    | inr v =>
      rcases v with ⟨parent, response, i⟩
      cases parent with
      | false =>
        all_goals first
          | simpa [dyadicIncrementFeature] using preconditionedPilotFeature_uniform_second_le j
              (Sum.inr (Sum.inl (anchoredFinIndex i)))
          | exact preconditionedPilotFeature_uniform_second_le j
              _
      | true =>
        cases response <;> by_cases hj : j = 0
        all_goals first
          | simpa [dyadicIncrementFeature, hj] using hnon
          | simpa [dyadicIncrementFeature, hj] using hparent
              (Sum.inr (Sum.inl (anchoredFinIndex i)))
          | simpa [dyadicIncrementFeature, hj] using hparent
              _
  exact (Finset.sum_le_sum fun a _ => dyadicIncrementFeature_second_le _).trans_eq
    (by simp [mul_assoc])
end

section
open Matrix
open scoped Matrix.Norms.L2Operator
def rowFunctional (row : Fin r → ℝ) : (Fin r → ℝ) →L[ℝ] ℝ :=
  ∑ i, row i • (ContinuousLinearMap.proj i : (Fin r → ℝ) →L[ℝ] ℝ)

@[simp] theorem rowFunctional_apply (row z : Fin r → ℝ) :
    rowFunctional row z = row ⬝ᵥ z := by
  simp [rowFunctional, dotProduct]

def incrementFinScalar (r) (lo hi : ℝ) (T : Matrix (Fin r) (Fin r) ℝ)
    (y : ℝ) (m : ℕ) (row : Fin r → ℝ) :
    (Fin (Fintype.card (incrementVariables r)) → ℝ) → ℝ :=
  fun x => row ⬝ᵥ incrementFinVector r lo hi T y m x

theorem incrementFinScalar_iteratedFDeriv (r) [NeZero r] (lo hi T y m k row x v) :
    iteratedFDeriv ℝ k (incrementFinScalar r lo hi T y m row) x v =
      rowFunctional row (iteratedFDeriv ℝ k (incrementFinVector r lo hi T y m) x v) := by
  have h := (rowFunctional row).iteratedFDeriv_comp_left (x := x)
    (incrementFinVector_contDiff r lo hi T y m).contDiffAt (show (k : WithTop ℕ∞) ≤ ⊤ from le_top)
  have hFun : rowFunctional row ∘ incrementFinVector r lo hi T y m =
      incrementFinScalar r lo hi T y m row := by
    funext z
    exact rowFunctional_apply row _
  simp_all

end

section
open MvPolynomial Matrix
/-- A bounded-degree polynomial with zero constant coefficient uses precisely
our concrete nonconstant monomial coordinates. -/
theorem polynomial_as_anchored_sum (P)
    (hP : P.totalDegree ≤ ℓ) (hzero : P.coeff 0 = 0) :
    P = anchoredPolynomial fun γ : AnchoredIndex d ℓ => P.coeff (anchoredExponent γ) := by
  classical
  let pred : PolynomialBox d ℓ → Prop := fun γ =>
    0 < ∑ i, (γ i).val ∧ ∑ i, (γ i).val ≤ ℓ
  let f : PolynomialBox d ℓ → MvPolynomial _ ℝ := fun γ =>
    monomial (polynomialBoxExponent γ) (P.coeff (polynomialBoxExponent γ))
  have hz : ∀ γ, ¬ pred γ → f γ = 0 := by
    intro γ hγ
    have hn : P.coeff (polynomialBoxExponent γ) = 0 := by
      by_contra hc
      have hs := (le_totalDegree (mem_support_iff.mpr hc)).trans hP
      rw [Finsupp.sum_fintype _ _ (by simp)] at hs
      have hpos : 0 < ∑ i, (γ i).val := by
        by_contra hnot
        have he : polynomialBoxExponent γ = 0 := by
          ext i
          simp_all
        grind
      tauto
    grind
  have hsum := Fintype.sum_subtype_add_sum_subtype pred f
  have hc : (∑ γ : {γ : PolynomialBox d ℓ // ¬ pred γ}, f γ.val) = 0 := by
    apply Finset.sum_eq_zero
    grind
  rw [hc, add_zero] at hsum
  exact (polynomial_as_box_sum P hP).trans hsum.symm

/-- A finite explicit polynomial pullback under `v ↦ a+h v`. -/
def affinePullbackPolynomial (ℓ) (a : Covariate d) (h)
    (P : MvPolynomial _ ℝ) :=
  ∑ γ : PolynomialBox d ℓ, C (P.coeff (polynomialBoxExponent γ)) *
    ∏ i, (C (a i) + C h * X i) ^ (γ i).val

theorem affinePullbackPolynomial_degree (a h)
    (P : MvPolynomial (Fin d) ℝ) (hP : P.totalDegree ≤ ℓ) :
    (affinePullbackPolynomial ℓ a h P).totalDegree ≤ ℓ := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro γ hγ
  by_cases hc : P.coeff (polynomialBoxExponent γ) = 0
  · simp_all
  have hs := (le_totalDegree (mem_support_iff.mpr hc)).trans hP
  rw [Finsupp.sum_fintype _ _ (by simp)] at hs
  simp at hs
  apply (MvPolynomial.totalDegree_mul _ _).trans
  simp
  apply (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans
  apply (Finset.sum_le_sum _).trans hs
  intro i hi
  have hl : (C (a i) + C h * X i).totalDegree ≤ 1 := by
    apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le (by simp)
    apply (MvPolynomial.totalDegree_mul _ _).trans
    simp
  exact (MvPolynomial.totalDegree_pow _ _).trans (by nlinarith)

/-- Every polynomial of the correct degree vanishing at its anchor has an
exact centered monomial representation on all of the ambient space. -/
theorem polynomial_centered_representation (u : Covariate d)
    (P) (hP : P.totalDegree ≤ ℓ) (hu : eval u P = 0) :
    ∃ c : AnchoredIndex d ℓ → ℝ, ∀ z : Covariate d,
      eval z P = ∑ γ, c γ * anchoredFeature u z γ := by
  let Q := affinePullbackPolynomial ℓ u 1 P
  use fun γ => Q.coeff (anchoredExponent γ)
  intro z
  have affinePullbackPolynomial_eval (h) (v : Covariate d) : eval v (affinePullbackPolynomial ℓ u h P) = eval (fun i => u i + h * v i) P := by
    rw [polynomial_box_evaluation P hP]
    simp [affinePullbackPolynomial]
  have he := affinePullbackPolynomial_eval 1 (z - u)
  have hz : (fun i => u i + 1 * (z - u) i) = z := by
    simp
  rw [hz] at he
  calc
    _ = _ := he.symm
    _ = _ :=
      congrArg _ (polynomial_as_anchored_sum Q (affinePullbackPolynomial_degree u 1 P hP) (by
    rw [← constantCoeff_eq, ← eval_zero]
    simpa [hu] using affinePullbackPolynomial_eval 1 0))
    _ = _ := anchoredPolynomial_eval _ _
end

section
open Matrix
open scoped Matrix.Norms.L2Operator
def anchoredPopulationFit (u : Covariate d) (p g : Covariate d → ℝ) :
    AnchoredIndex d ℓ → ℝ := (anchoredDensityGram u p)⁻¹ *ᵥ anchoredVectorMoment u p g

def anchoredFitPolynomial (u : Covariate d) (c : AnchoredIndex d ℓ → ℝ) :
    Covariate d → ℝ := fun w => ∑ γ, c γ * anchoredFeature u w γ

theorem anchoredPopulationFit_normal_equation (u p g) (hpmeas : Measurable p) (a b) (ha : 0 < a)
    (hp : ∀ᵐ w ∂cubeVolume d, a ≤ p w ∧ p w ≤ b) :
    anchoredDensityGram (ℓ := ℓ) u p *ᵥ anchoredPopulationFit u p g =
      anchoredVectorMoment u p g := by
  rw [anchoredPopulationFit, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    ((by
      apply Matrix.PosDef.of_dotProduct_mulVec_pos (anchoredDensityGram_isHermitian u p)
      intro c hc
      exact (mul_pos ha ((anchoredGram_posDef u).dotProduct_mulVec_pos hc)).trans_le
        (anchoredDensityGram_quadratic_bounds u p hpmeas a b ha.le hp c).1 : (anchoredDensityGram (ℓ := ℓ) u p).PosDef)).isUnit), Matrix.one_mulVec]

theorem dyadicAnchoredFeature_transport_dot (j x z c) :
    dyadicAnchoredFeature (j + 1) x z ⬝ᵥ anchoredTransport d ℓ *ᵥ c =
      dyadicAnchoredFeature j x z ⬝ᵥ c := by
  rw [Matrix.dotProduct_mulVec]
  have hT : (anchoredTransport d ℓ)ᵀ = anchoredTransport d ℓ := Matrix.diagonal_transpose _
  rw [← hT, Matrix.vecMul_transpose, dyadicAnchoredFeature_transport]

def anchoredIncrement (a : ℕ → AnchoredIndex d ℓ → ℝ) :
    ℕ → AnchoredIndex d ℓ → ℝ
  | 0 => a 0
  | j + 1 => a (j + 1) - anchoredTransport d ℓ *ᵥ a j

/-- Exact feature transport makes the actual increment field telescope. -/
theorem anchored_increment_telescope (a : ℕ → AnchoredIndex d ℓ → ℝ)
    (x z J) :
    ∑ j ∈ Finset.range (J + 1), dyadicAnchoredFeature j x z ⬝ᵥ anchoredIncrement a j =
      dyadicAnchoredFeature J x z ⬝ᵥ a J := by
  induction J with
  | zero => simp [anchoredIncrement]
  | succ J ih =>
    rw [Finset.sum_range_succ, ih]
    change dyadicAnchoredFeature J x z ⬝ᵥ a J +
      dyadicAnchoredFeature _ x z ⬝ᵥ
        (a _ - anchoredTransport d ℓ *ᵥ a J) = _
    rw [dotProduct_sub, dyadicAnchoredFeature_transport_dot]
    ring
end

end NearlyMinimax
