module

public import NearlyMinimax.PaperInverse
public import NearlyMinimax.AnchoredFeatures

@[expose] public section

noncomputable section
open MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace NearlyMinimax

section
/-! Uniform derivative bounds for the actual inverse polynomials in similarity charts. -/

open Polynomial

open RoughRegime.Upper RoughRegime.MatrixDeterminant

section Similarity
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

def complexMatrixSimilarity (Q : (Matrix n n ℂ)ˣ) : Matrix n n ℂ →ₐ[ℝ] Matrix n n ℂ where
  toFun A := (Q : Matrix n n ℂ) * A * (↑Q⁻¹ : Matrix n n ℂ)
  map_one' := by simp
  map_mul' A B := by simp [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
  commutes' c := by rw [Algebra.algebraMap_eq_smul_one]; simp

variable {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (Q : (Matrix n n ℂ)ˣ)
  {A : Matrix n n ℂ}

theorem complexMatrixSimilarity_norm_le :
    ‖complexMatrixSimilarity Q A‖ ≤ ‖(Q : Matrix n n ℂ)‖ * ‖(↑Q⁻¹ : Matrix n n ℂ)‖ * ‖A‖ := by
  apply le_trans (norm_mul_le _ _)
  apply LE.le.trans_eq (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  ring

@[simp] theorem complexMatrixSimilarity_inverse :
    complexMatrixSimilarity Q (complexMatrixSimilarity Q⁻¹ A) = A := by
  simp [complexMatrixSimilarity, Matrix.mul_assoc]

theorem normalizeMatrix_similarity :
    normalizeMatrix lo hi (complexMatrixSimilarity Q A) =
      complexMatrixSimilarity Q (normalizeMatrix lo hi A) := by
  simp [normalizeMatrix, map_sub, map_smul]

include hlo hlt

theorem similar_complex_kernel_coefficient_bound {B : Matrix n n ℂ} {Q : (Matrix n n ℂ)ˣ} {χ : ℝ} (hχ : 0 ≤ χ)
    (hQ : ‖(Q : Matrix n n ℂ)‖ * ‖(↑Q⁻¹ : Matrix n n ℂ)‖ ≤ χ)
    (hA : (complexMatrixSimilarity Q⁻¹ A).IsHermitian)
    (hSpec : spectrum ℝ (complexMatrixSimilarity Q⁻¹ A) ⊆ Set.Icc lo hi)
    {η δ : ℝ} (hη : 0 < η) (hη1 : η < 1) (hδ : 0 ≤ δ)
    (hsmall : 4 * δ * perturbationConstant η ≤ 1)
    (hd : χ * ‖normalizeMatrix lo hi B - normalizeMatrix lo hi A‖ ≤ δ) {k : ℕ} :
    ‖aeval B (kernelCoefficientPolynomial lo hi k)‖ ≤
      (4 * χ) * (intervalRho lo hi / η) ^ k := by
  let A' := complexMatrixSimilarity Q⁻¹ A
  let B' := complexMatrixSimilarity Q⁻¹ B
  have hc :
      ‖aeval B' (kernelCoefficientPolynomial lo hi k)‖ ≤
        4 * (intervalRho lo hi / η) ^ k := by
    have hb := matrixChebyshevT_neighborhood_bound (y := normalizeMatrix lo hi B')
      (normalizedChebyshev_complex_center_bound lo hi hlo hlt A' hA hSpec) hη hη1 hδ hsmall (by
        rw [normalizeMatrix_similarity, normalizeMatrix_similarity, ← map_sub]
        apply (complexMatrixSimilarity_norm_le Q⁻¹).trans
        apply (mul_le_mul_of_nonneg_right _ (norm_nonneg _)).trans hd
        simpa only [inv_inv, mul_comm] using hQ) k
    unfold kernelCoefficientPolynomial
    rw [map_mul, aeval_C, ← Algebra.smul_def, norm_smul, normalizedChebyshev_aeval_complex]
    have hr := intervalRho_pos hlo hlt
    split_ifs with hk
    · subst k
      simp [matrixChebyshevT]
    · rw [Real.norm_eq_abs, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
        abs_pow, abs_neg, abs_of_pos hr, div_pow, ← mul_div_assoc]
      apply (le_div_iff₀ (pow_pos hη k)).mpr
      calc
        _ = 2 * intervalRho lo hi ^ k * (η ^ k * ‖matrixChebyshevT (normalizeMatrix lo hi B') k‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
        _ = _ := by ring
  have he : aeval B (kernelCoefficientPolynomial lo hi k) =
      complexMatrixSimilarity Q (aeval (complexMatrixSimilarity Q⁻¹ B) (kernelCoefficientPolynomial lo hi k)) := by
    rw [← Polynomial.aeval_algHom_apply, complexMatrixSimilarity_inverse]
  rw [he]
  apply le_trans (complexMatrixSimilarity_norm_le _)
  apply LE.le.trans_eq (mul_le_mul hQ hc (norm_nonneg _) hχ)
  ring

end Similarity

section RealCharts
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

variable (Q : (Matrix n n ℝ)ˣ) (A : Matrix n n ℝ)

/-- Real-to-complex matrix extension preserves the genuine operator norm. -/
theorem complexify_matrix_norm : ‖A.map Complex.ofReal‖ = ‖A‖ := by
  let φ := ofRealMatrixStarAlgHom (n := n)
  change ‖φ A‖ = ‖A‖
  have hs : IsSelfAdjoint (star A * A) := .star_mul_self A
  have hspec : spectrum ℝ (φ (star A * A)) = spectrum ℝ (star A * A) :=
    complexify_matrix_spectrum (Matrix.isHermitian_iff_isSelfAdjoint.mpr hs)
  have hgC := IsometricContinuousFunctionalCalculus.isGreatest_norm_spectrum (𝕜 := ℝ) (φ (star A * A)) (hs.map φ)
  rw [hspec] at hgC
  have he := hgC.unique
    (IsometricContinuousFunctionalCalculus.isGreatest_norm_spectrum (𝕜 := ℝ) (star A * A) hs)
  rw [map_mul, map_star, CStarRing.norm_star_mul_self, CStarRing.norm_star_mul_self] at he
  exact (mul_self_inj_of_nonneg (norm_nonneg _) (norm_nonneg _)).mp he

def complexifyMatrixUnit : (Matrix n n ℂ)ˣ :=
  Units.map Complex.ofRealHom.mapMatrix.toMonoidHom Q

@[simp] theorem complexifyMatrixUnit_coe :
    (complexifyMatrixUnit Q : Matrix n n ℂ) = (Q : Matrix n n ℝ).map Complex.ofReal := rfl

@[simp] theorem complexifyMatrixUnit_inv :
    complexifyMatrixUnit Q⁻¹ = (complexifyMatrixUnit Q)⁻¹ := rfl

theorem complexifyMatrixUnit_condition :
    ‖(complexifyMatrixUnit Q : Matrix n n ℂ)‖ * ‖(↑(complexifyMatrixUnit Q)⁻¹ : Matrix n n ℂ)‖ =
      ‖(Q : Matrix n n ℝ)‖ * ‖(↑Q⁻¹ : Matrix n n ℝ)‖ := by
  rw [← complexifyMatrixUnit_inv, complexifyMatrixUnit_coe, complexifyMatrixUnit_coe,
    complexify_matrix_norm, complexify_matrix_norm]

theorem complexify_matrix_similarity :
    complexMatrixSimilarity (complexifyMatrixUnit Q) (A.map Complex.ofReal) =
      (matrixSimilarity Q A).map Complex.ofReal := by
  change _ * _ * _ = ((Q : Matrix n n ℝ) * A * (↑Q⁻¹ : Matrix n n ℝ)).map Complex.ofReal
  rw [← complexifyMatrixUnit_inv, complexifyMatrixUnit_coe, complexifyMatrixUnit_coe]
  change Complex.ofRealHom.mapMatrix (Q : Matrix n n ℝ) * Complex.ofRealHom.mapMatrix A *
    Complex.ofRealHom.mapMatrix (↑Q⁻¹ : Matrix n n ℝ) =
    Complex.ofRealHom.mapMatrix ((Q : Matrix n n ℝ) * A * (↑Q⁻¹ : Matrix n n ℝ))
  simp

end RealCharts

section Neighborhood
variable (r : ℕ) [NeZero r]

section
variable (lo hi q η χ : ℝ) (hη : 0 < η) (hη1 : η < 1) (hχ : 0 < χ)

def similarInverseCoordinateRadius : ℝ :=
  min 1 ((4 * perturbationConstant η)⁻¹ /
    (χ * max 1 (|(intervalHalfWidth lo hi)⁻¹| *
      (‖currentCoordinateCLM r‖ + ‖parentCoordinateCLM r‖))))

include hη hη1 hχ

theorem similarInverseCoordinateRadius_pos :
    0 < similarInverseCoordinateRadius r lo hi η χ := by
  have hK := perturbationConstant_pos η hη hη1
  unfold similarInverseCoordinateRadius
  positivity

omit hη hη1

theorem coordinate_similar_perturbation
    {z z₀ : incrementVariables r → ℂ}
    (hz : ‖z - z₀‖ < similarInverseCoordinateRadius r lo hi η χ)
    {F : (incrementVariables r → ℂ) →L[ℂ] Matrix (Fin r) (Fin r) ℂ}
    (hF : ‖F‖ ≤ ‖currentCoordinateCLM r‖ + ‖parentCoordinateCLM r‖) :
    χ * ‖normalizeMatrix lo hi (F z) - normalizeMatrix lo hi (F z₀)‖ ≤
      (4 * perturbationConstant η)⁻¹ := by
  let D := max 1 (|(intervalHalfWidth lo hi)⁻¹| *
    (‖currentCoordinateCLM r‖ + ‖parentCoordinateCLM r‖))
  have hD : 0 < D := (zero_lt_one : (0 : ℝ) < 1).trans_le (le_max_left _ _)
  have hz' :=
    hz.le.trans (min_le_right _ _)
  rw [normalizeMatrix_sub, norm_smul, Real.norm_eq_abs, ← map_sub]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (F.le_opNorm _) (abs_nonneg _)) hχ.le)
  calc
    _ ≤ (χ * D) * ‖z - z₀‖ := by
      have hc : |(intervalHalfWidth lo hi)⁻¹| * ‖F‖ ≤ D :=
        (mul_le_mul_of_nonneg_left hF (abs_nonneg _)).trans (le_max_right _ _)
      have hh := mul_le_mul_of_nonneg_right hc (mul_nonneg hχ.le (norm_nonneg (z - z₀)))
      linarith
    _ ≤ _ := by simpa only [mul_comm] using (le_div_iff₀ (mul_pos hχ hD)).mp hz'

def similarInverseEnvelope : ℝ :=
  |(intervalGeometricMean lo hi ^ (r + 1))⁻¹| *
    ((Fintype.card (Equiv.Perm (Fin r)) : ℝ) * (4 * χ) ^ (r + 1)) *
    ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (r + 1) * q ^ k

end

variable (lo hi : ℝ) (hlo : 0 < lo) (hlt : lo < hi) {η : ℝ} (hρη : intervalRho lo hi < η)
  (hη1 : η < 1) (q χ L Y : ℝ) (hL : 0 ≤ L) (hY : 0 ≤ Y) (T : Matrix (Fin r) (Fin r) ℝ)

def boundedNumeratorEnvelope : ℝ :=
  ∑ j : Fin r, (
    polynomialCoordinateBound (rawNumeratorPolynomial T false j) (L + 1) +
      Y * polynomialCoordinateBound (rawNumeratorPolynomial T true j) (L + 1))

def similarIncrementEnvelope : ℝ :=
  similarInverseEnvelope r lo hi q χ * boundedNumeratorEnvelope r L Y T

theorem similarInverseEnvelope_nonneg (hq : 0 ≤ q) (hχ : 0 ≤ χ) :
    0 ≤ similarInverseEnvelope r lo hi q χ := by
  unfold similarInverseEnvelope
  positivity

include hL hY

omit hL hY
include hlo hlt hρη hη1

theorem actual_similar_increment_complex_neighborhood
    (hχ : 0 < χ) {L Y : ℝ} (hL : 0 ≤ L) (hY : 0 ≤ Y)
    (T : Matrix (Fin r) (Fin r) ℝ) {y : ℝ} (hy : |y| ≤ Y)
    {z₀ z : incrementVariables r → ℂ} (hz₀ : ‖z₀‖ ≤ L)
    {Q S : (Matrix (Fin r) (Fin r) ℂ)ˣ}
    (hQ : ‖(Q : Matrix (Fin r) (Fin r) ℂ)‖ * ‖(↑Q⁻¹ : Matrix (Fin r) (Fin r) ℂ)‖ ≤ χ)
    (hS : ‖(S : Matrix (Fin r) (Fin r) ℂ)‖ * ‖(↑S⁻¹ : Matrix (Fin r) (Fin r) ℂ)‖ ≤ χ)
    (hA : (complexMatrixSimilarity Q⁻¹ (currentCoordinateCLM r z₀)).IsHermitian)
    (hC : (complexMatrixSimilarity S⁻¹ (parentCoordinateCLM r z₀)).IsHermitian)
    (hASpec : spectrum ℝ (complexMatrixSimilarity Q⁻¹ (currentCoordinateCLM r z₀)) ⊆ Set.Icc lo hi)
    (hCSpec : spectrum ℝ (complexMatrixSimilarity S⁻¹ (parentCoordinateCLM r z₀)) ⊆ Set.Icc lo hi)
    (hz : ‖z - z₀‖ < similarInverseCoordinateRadius r lo hi η χ) (m : ℕ) (i : Fin r) :
    ‖MvPolynomial.eval₂ Complex.ofRealHom z (incrementEntryPolynomial lo hi T y m i)‖ ≤
      similarIncrementEnvelope r lo hi (intervalRho lo hi / η) χ L Y T := by
  have hρ := intervalRho_pos hlo hlt
  have hη := hρ.trans hρη
  have hq := div_pos hρ hη
  have hδ : 0 ≤ (4 * perturbationConstant η)⁻¹ :=
    (inv_pos.mpr (mul_pos (by norm_num) (perturbationConstant_pos η hη hη1))).le
  have hsmall : 4 * (4 * perturbationConstant η)⁻¹ * perturbationConstant η ≤ 1 := by
    have hK := ne_of_gt (perturbationConstant_pos η hη hη1)
    field_simp
    norm_num
  have hK (a b : Fin r) (k : ℕ) :
      ‖PowerSeries.coeff k (complexKernelSeries lo hi (currentCoordinateCLM r z) a b)‖ ≤
        (4 * χ) * (intervalRho lo hi / η) ^ k := by
    simp only [complexKernelSeries, PowerSeries.coeff_mk]
    exact (matrix_entry_norm_le_l2 _ a b).trans
      (similar_complex_kernel_coefficient_bound hlo hlt hχ.le hQ hA hASpec hη hη1 hδ hsmall
          (coordinate_similar_perturbation r lo hi η χ hχ hz (le_add_of_nonneg_right (norm_nonneg _))))
  have hD (a b : Fin r) (k : ℕ) :
      ‖PowerSeries.coeff k (complexKernelSeries lo hi (parentCoordinateCLM r z) a b)‖ ≤
        (4 * χ) * (intervalRho lo hi / η) ^ k := by
    simp only [complexKernelSeries, PowerSeries.coeff_mk]
    exact (matrix_entry_norm_le_l2 _ a b).trans
      (similar_complex_kernel_coefficient_bound hlo hlt hχ.le hS hC hCSpec hη hη1 hδ hsmall
          (coordinate_similar_perturbation r lo hi η χ hχ hz (le_add_of_nonneg_left (norm_nonneg _))))
  have hzR : ∀ j, ‖z j‖ ≤ L + 1 := by
    intro j
    apply (norm_le_pi_norm z j).trans
    apply le_trans (norm_le_norm_sub_add _ _)
    apply LE.le.trans_eq (add_le_add (hz.le.trans (min_le_left _ _)) hz₀)
    ring
  have hI (j : Fin r) :
      ‖MvPolynomial.eval₂ Complex.ofRealHom z
        (MvPolynomial.rename Sum.inl (parentInverseEntryPolynomial lo hi m i j))‖ ≤
        similarInverseEnvelope r lo hi (intervalRho lo hi / η) χ := by
    have coordinate_parent_valuation :
        z ∘ Sum.inl = complexParentValuation (currentCoordinateCLM r z) (parentCoordinateCLM r z) := by
      funext v
      cases v with
      | inl ij => rfl
      | inr t =>
        rcases t with ⟨t, ij⟩
        have ht : t = 0 := Subsingleton.elim _ _
        subst t
        rfl
    rw [MvPolynomial.eval₂_rename, coordinate_parent_valuation,
      parentInverseEntryPolynomial_eval_complex, norm_mul, Complex.norm_real]
    exact (mul_le_mul_of_nonneg_left
      (combined_truncation_uniform_bound hq ((div_lt_one hη).mpr hρη) (by positivity) hK hD)
      (abs_nonneg _)).trans_eq (by simp [similarInverseEnvelope, mul_assoc])
  simp only [incrementEntryPolynomial, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ j : Fin r, similarInverseEnvelope r lo hi (intervalRho lo hi / η) χ *
        (polynomialCoordinateBound (rawNumeratorPolynomial T false j) (L + 1) +
          Y * polynomialCoordinateBound (rawNumeratorPolynomial T true j) (L + 1)) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul]
      refine mul_le_mul (hI j) ?_
        (norm_nonneg _) (similarInverseEnvelope_nonneg r lo hi _ χ hq.le hχ.le)
      simp only [numeratorPolynomial, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
      calc
        _ ≤ ‖MvPolynomial.eval₂ Complex.ofRealHom z (rawNumeratorPolynomial T false j)‖ +
            ‖Complex.ofRealHom y * MvPolynomial.eval₂ Complex.ofRealHom z (rawNumeratorPolynomial T true j)‖ :=
          norm_sub_le _ _
        _ ≤ _ := by
          apply add_le_add (polynomial_complex_coordinate_bound _ _ (by positivity) hzR)
          rw [norm_mul]
          change ‖(y : ℂ)‖ * _ ≤ _
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul hy (polynomial_complex_coordinate_bound _ _ (by positivity) hzR)
            (norm_nonneg _) hY
    _ = _ := by rw [← Finset.mul_sum]; rfl

end Neighborhood

section Derivatives
open RoughRegime.ComplexDerivativeBridge
variable {r : ℕ} [NeZero r]

private theorem norm_reindex_le {V W : Type*} [Fintype V] [Fintype W]
    {z : V → ℂ} {f : W → V} : ‖z ∘ f‖ ≤ ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr
  intro j
  exact norm_le_pi_norm z (f j)

variable {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {η : ℝ} (hρη : intervalRho lo hi < η)
  (hη1 : η < 1) {χ : ℝ} (hχ : 0 < χ) {L Y : ℝ} (hL : 0 ≤ L) (hY : 0 ≤ Y)
  {T : Matrix (Fin r) (Fin r) ℝ} {y : ℝ} (hy : |y| ≤ Y) {u : incrementVariables r → ℝ}
  (hu : ‖u‖ ≤ L) {Q S : (Matrix (Fin r) (Fin r) ℂ)ˣ}
  (hQ : ‖(Q : Matrix (Fin r) (Fin r) ℂ)‖ * ‖(↑Q⁻¹ : Matrix (Fin r) (Fin r) ℂ)‖ ≤ χ)
  (hS : ‖(S : Matrix (Fin r) (Fin r) ℂ)‖ * ‖(↑S⁻¹ : Matrix (Fin r) (Fin r) ℂ)‖ ≤ χ)
  (hA : (complexMatrixSimilarity Q⁻¹ (currentCoordinateCLM r (fun j => (u j : ℂ)))).IsHermitian)
  (hC : (complexMatrixSimilarity S⁻¹ (parentCoordinateCLM r (fun j => (u j : ℂ)))).IsHermitian)
  (hASpec : spectrum ℝ (complexMatrixSimilarity Q⁻¹ (currentCoordinateCLM r (fun j => (u j : ℂ)))) ⊆ Set.Icc lo hi)
  (hCSpec : spectrum ℝ (complexMatrixSimilarity S⁻¹ (parentCoordinateCLM r (fun j => (u j : ℂ)))) ⊆ Set.Icc lo hi)
  {m k : ℕ} (hk : 0 < k) {i : Fin r}
include hlo hlt hρη hη1 hχ hL hY hy hu hQ hS hA hC hASpec hCSpec hk

/-- All positive-order real derivatives of the actual free-moment increment obey a
single factorial bound, uniformly in truncation degree, bounded response, and center. -/
theorem actual_similar_increment_derivative_bound
    {v : Fin k → Fin (Fintype.card (incrementVariables r)) → ℝ} :
    ‖iteratedFDeriv ℝ k (fun x => MvPolynomial.eval x (incrementFinPolynomial lo hi T y m i))
      (fun j => u ((Fintype.equivFin (incrementVariables r)).symm j)) v‖ ≤
      similarIncrementEnvelope r lo hi (intervalRho lo hi / η) χ L Y T * (k.factorial : ℝ) *
        (Real.exp 1 / similarInverseCoordinateRadius r lo hi η χ) ^ k * ∏ j, ‖v j‖ := by
  let uFin := fun j => u ((Fintype.equivFin (incrementVariables r)).symm j)
  let z₀ := fun j => (u j : ℂ)
  apply real_polynomial_derivative_bound
    (similarInverseCoordinateRadius_pos r lo hi η χ ((intervalRho_pos hlo hlt).trans hρη) hη1 hχ) _ hk v
  intro z hz
  rw [complexify, MvPolynomial.eval_map, incrementFinPolynomial, MvPolynomial.eval₂_rename]
  apply actual_similar_increment_complex_neighborhood r lo hi hlo hlt hρη hη1 χ hχ hL hY T hy (by
        apply (pi_norm_le_iff_of_nonneg hL).mpr
        intro j
        have hj : ‖z₀ j‖ ≤ ‖u‖ := by simpa [z₀] using norm_le_pi_norm u j
        order) hQ hS hA hC hASpec hCSpec _ m i
  have he : z ∘ Fintype.equivFin (incrementVariables r) - z₀ =
      (z - (fun j => (uFin j : ℂ))) ∘ Fintype.equivFin (incrementVariables r) := by
    funext j
    simp [z₀, uFin]
  rw [he]
  exact (norm_reindex_le).trans_lt hz

omit hk

/-- The zeroth-order endpoint uses the same envelope as every derivative order. -/
theorem actual_similar_increment_order_zero_bound :
    ‖MvPolynomial.eval u (incrementEntryPolynomial lo hi T y m i)‖ ≤
      similarIncrementEnvelope r lo hi (intervalRho lo hi / η) χ L Y T := by
  have hη := (intervalRho_pos hlo hlt).trans hρη
  have hc := actual_similar_increment_complex_neighborhood r lo hi hlo hlt hρη hη1 χ hχ hL hY T hy (z := fun j => (u j : ℂ)) (by
        apply (pi_norm_le_iff_of_nonneg hL).mpr
        intro j
        have hj : ‖(u j : ℂ)‖ ≤ ‖u‖ := by simpa using norm_le_pi_norm u j
        exact hj.trans hu) hQ hS hA hC hASpec hCSpec
    (by simpa using similarInverseCoordinateRadius_pos r lo hi η χ hη hη1 hχ) m i
  have he : MvPolynomial.eval₂ Complex.ofRealHom (fun j => (u j : ℂ))
      (incrementEntryPolynomial lo hi T y m i) =
      (MvPolynomial.eval u (incrementEntryPolynomial lo hi T y m i) : ℂ) :=
    (MvPolynomial.eval₂_comp Complex.ofRealHom u _).symm
  rw [he, Complex.norm_real] at hc
  order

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
  currentHermitian : (matrixSimilarity currentChart⁻¹ (currentRealCoordinateMatrix moments)).IsHermitian
  parentHermitian : (matrixSimilarity parentChart⁻¹ (parentRealCoordinateMatrix moments)).IsHermitian
  currentSpectrum : spectrum ℝ (matrixSimilarity currentChart⁻¹ (currentRealCoordinateMatrix moments)) ⊆ Set.Icc lo hi
  parentSpectrum : spectrum ℝ (matrixSimilarity parentChart⁻¹ (parentRealCoordinateMatrix moments)) ⊆ Set.Icc lo hi

section
variable (lo hi q η χ : ℝ)

def inverseDerivativeRate : ℝ :=
  Real.exp 1 / similarInverseCoordinateRadius r lo hi η χ

theorem inverseDerivativeRate_pos (hη : 0 < η) (hη1 : η < 1) (hχ : 0 < χ) :
    0 < inverseDerivativeRate r lo hi η χ :=
  div_pos (Real.exp_pos _) (similarInverseCoordinateRadius_pos r lo hi η χ hη hη1 hχ)

end

variable (lo hi : ℝ) (hlo : 0 < lo) (hlt : lo < hi) {η : ℝ} (hρη : intervalRho lo hi < η)
  (hη1 : η < 1) {χ : ℝ} (hχ : 0 < χ) {L Y : ℝ} (hL : 0 ≤ L) (hY : 0 ≤ Y)
  (T : Matrix (Fin r) (Fin r) ℝ) (y : ℝ) (hy : |y| ≤ Y)
  (c : InverseDerivativeCenter r lo hi χ L) (m k : ℕ) (i : Fin r)
  (v : Fin k → Fin (Fintype.card (incrementVariables r)) → ℝ)

def incrementFinVector :
    (Fin (Fintype.card (incrementVariables r)) → ℝ) → Fin r → ℝ :=
  fun x i => MvPolynomial.eval x (incrementFinPolynomial lo hi T y m i)

theorem incrementFinVector_contDiff :
    ContDiff ℝ ⊤ (incrementFinVector r lo hi T y m) :=
  contDiff_pi.mpr (fun i => RoughRegime.PolynomialDerivatives.polynomial_contDiff)

include hlo hlt hρη hη1 hχ hL hY hy

/-- Vector-valued derivative endpoint in the fixed finite-coordinate norm. -/
theorem paper_inverse_vector_derivative_bound :
    ‖iteratedFDeriv ℝ k (incrementFinVector r lo hi T y m)
      (fun j => c.moments ((Fintype.equivFin (incrementVariables r)).symm j)) v‖ ≤
      similarIncrementEnvelope r lo hi (intervalRho lo hi / η) χ L Y T * (k.factorial : ℝ) *
        inverseDerivativeRate r lo hi η χ ^ k * ∏ j, ‖v j‖ := by
  have hη := (intervalRho_pos hlo hlt).trans hρη
  let q := (RoughRegime.Upper.intervalRho lo hi) / η
  have hM : 0 ≤ similarIncrementEnvelope r lo hi q χ L Y T := by
    unfold similarIncrementEnvelope boundedNumeratorEnvelope
    apply mul_nonneg (similarInverseEnvelope_nonneg r lo hi q χ (div_pos (intervalRho_pos hlo hlt) hη).le
      hχ.le)
    exact Finset.sum_nonneg (fun j hj => add_nonneg
      (polynomialCoordinateBound_nonneg _ _ (by positivity))
      (mul_nonneg hY (polynomialCoordinateBound_nonneg _ _ (by positivity))))
  have hRate := inverseDerivativeRate_pos r lo hi η χ hη hη1 hχ
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have he := congrArg (fun D => D v)
    ((ContinuousLinearMap.proj i : (Fin r → ℝ) →L[ℝ] ℝ).iteratedFDeriv_comp_left
      (x := fun j => c.moments ((Fintype.equivFin (incrementVariables r)).symm j))
      (incrementFinVector_contDiff r lo hi T y m).contDiffAt (show (k : WithTop ℕ∞) ≤ ⊤ from le_top))
  change iteratedFDeriv ℝ k (fun x => MvPolynomial.eval x (incrementFinPolynomial lo hi T y m i))
      (fun j => c.moments ((Fintype.equivFin (incrementVariables r)).symm j)) v =
    (iteratedFDeriv ℝ k (incrementFinVector r lo hi T y m)
      (fun j => c.moments ((Fintype.equivFin (incrementVariables r)).symm j)) v) i at he
  rw [← he]
  let Q := complexifyMatrixUnit c.currentChart
  let S := complexifyMatrixUnit c.parentChart
  have hQ : ‖(Q : Matrix (Fin r) (Fin r) ℂ)‖ * ‖(↑Q⁻¹ : Matrix (Fin r) (Fin r) ℂ)‖ ≤ χ := by
    rw [complexifyMatrixUnit_condition]
    exact c.currentCondition
  have hS : ‖(S : Matrix (Fin r) (Fin r) ℂ)‖ * ‖(↑S⁻¹ : Matrix (Fin r) (Fin r) ℂ)‖ ≤ χ := by
    rw [complexifyMatrixUnit_condition]
    exact c.parentCondition
  have hAeq : complexMatrixSimilarity Q⁻¹ (currentCoordinateCLM r (fun j => (c.moments j : ℂ))) =
      (matrixSimilarity c.currentChart⁻¹ (currentRealCoordinateMatrix c.moments)).map Complex.ofReal := by
    change complexMatrixSimilarity (complexifyMatrixUnit c.currentChart)⁻¹
      ((currentRealCoordinateMatrix c.moments).map Complex.ofReal) = _
    rw [← complexifyMatrixUnit_inv, complexify_matrix_similarity]
  have hCeq : complexMatrixSimilarity S⁻¹ (parentCoordinateCLM r (fun j => (c.moments j : ℂ))) =
      (matrixSimilarity c.parentChart⁻¹ (parentRealCoordinateMatrix c.moments)).map Complex.ofReal := by
    change complexMatrixSimilarity (complexifyMatrixUnit c.parentChart)⁻¹
      ((parentRealCoordinateMatrix c.moments).map Complex.ofReal) = _
    rw [← complexifyMatrixUnit_inv, complexify_matrix_similarity]
  have hA : (complexMatrixSimilarity Q⁻¹ (currentCoordinateCLM r (fun j => (c.moments j : ℂ)))).IsHermitian := by
    rw [hAeq]
    exact c.currentHermitian.map _ (fun x => by simp)
  have hC : (complexMatrixSimilarity S⁻¹ (parentCoordinateCLM r (fun j => (c.moments j : ℂ)))).IsHermitian := by
    rw [hCeq]
    exact c.parentHermitian.map _ (fun x => by simp)
  have hASpec : spectrum ℝ (complexMatrixSimilarity Q⁻¹ (currentCoordinateCLM r (fun j =>
    (c.moments j : ℂ)))) ⊆ Set.Icc lo hi := by
    rw [hAeq, complexify_matrix_spectrum c.currentHermitian]
    exact c.currentSpectrum
  have hCSpec : spectrum ℝ (complexMatrixSimilarity S⁻¹ (parentCoordinateCLM r (fun j =>
    (c.moments j : ℂ)))) ⊆ Set.Icc lo hi := by
    rw [hCeq, complexify_matrix_spectrum c.parentHermitian]
    exact c.parentSpectrum
  cases k with
  | zero =>
    simp only [iteratedFDeriv_zero_apply, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one,
      Fin.prod_univ_zero, incrementFinPolynomial, MvPolynomial.eval_rename]
    have he : (fun j => c.moments ((Fintype.equivFin (incrementVariables r)).symm j)) ∘
      Fintype.equivFin (incrementVariables r) = c.moments := by funext j; simp
    rw [he]
    exact actual_similar_increment_order_zero_bound hlo hlt hρη hη1 hχ hL hY hy c.normBound hQ hS hA hC hASpec hCSpec
  | succ k =>
    exact actual_similar_increment_derivative_bound hlo hlt hρη hη1 hχ hL hY hy c.normBound hQ hS hA hC hASpec hCSpec (by omega)

end PaperEndpoint
end

section
/-! Concrete population matrix charts feeding the degree-independent inverse bounds. -/

open Matrix

section Reindex
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    [Nonempty n] [Nonempty m]

/-- Canonical matrix reindexing preserves the operator norm. -/
theorem reindex_matrix_norm (e : n ≃ m) (A : Matrix n n ℝ) : ‖A.reindex e e‖ = ‖A‖ := by
  let φ := Matrix.reindexAlgEquiv ℝ ℝ e
  change ‖φ A‖ = ‖A‖
  have hs : IsSelfAdjoint (star A * A) := .star_mul_self A
  have hgS := IsometricContinuousFunctionalCalculus.isGreatest_norm_spectrum (𝕜 := ℝ) (φ (star A * A))
    (Matrix.isHermitian_iff_isSelfAdjoint.mp
      ((Matrix.isHermitian_iff_isSelfAdjoint.mpr hs).reindex e))
  rw [AlgEquiv.spectrum_eq φ _] at hgS
  have he := hgS.unique
    (IsometricContinuousFunctionalCalculus.isGreatest_norm_spectrum (𝕜 := ℝ) (star A * A) hs)
  have hm : φ (star A * A) = star (φ A) * φ A := by
    rw [map_mul]
    rfl
  rw [hm, CStarRing.norm_star_mul_self, CStarRing.norm_star_mul_self] at he
  exact (mul_self_inj_of_nonneg (norm_nonneg _) (norm_nonneg _)).mp he

end Reindex

abbrev anchoredDimension (d ℓ : ℕ) := Fintype.card (AnchoredIndex d ℓ)

instance anchoredDimension_neZero {d ℓ : ℕ} [Nonempty (AnchoredIndex d ℓ)] :
    NeZero (anchoredDimension d ℓ) := ⟨Fintype.card_ne_zero⟩

def anchoredFinReindex (d ℓ : ℕ) : Matrix (AnchoredIndex d ℓ) (AnchoredIndex d ℓ) ℝ ≃ₐ[ℝ]
    Matrix (Fin (anchoredDimension d ℓ)) (Fin (anchoredDimension d ℓ)) ℝ :=
  Matrix.reindexAlgEquiv ℝ ℝ (Fintype.equivFin (AnchoredIndex d ℓ))

section
variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian)
  {d ℓ : ℕ} (u : Covariate d) (p : Covariate d → ℝ) (hpmeas : Measurable p) {a b : ℝ}
  (ha : 0 ≤ a)

def anchoredFinNormalizedGram :
    Matrix (Fin (anchoredDimension d ℓ)) (Fin (anchoredDimension d ℓ)) ℝ :=
  anchoredFinReindex d ℓ ((anchoredGram u)⁻¹ * anchoredDensityGram u p)

def anchoredFinSimilarityUnit :
    (Matrix (Fin (anchoredDimension d ℓ)) (Fin (anchoredDimension d ℓ)) ℝ)ˣ :=
  Units.map (anchoredFinReindex d ℓ).toMonoidHom (anchoredSimilarityUnit u)

@[simp] theorem anchoredFinSimilarityUnit_val :
    (anchoredFinSimilarityUnit (ℓ := ℓ) u).val = anchoredFinReindex d ℓ (anchoredSimilarityUnit u).val := rfl

@[simp] theorem anchoredFinSimilarityUnit_inv_val :
    ((anchoredFinSimilarityUnit (ℓ := ℓ) u)⁻¹).val =
      anchoredFinReindex d ℓ ((anchoredSimilarityUnit u)⁻¹).val := rfl

theorem anchoredFin_similarity :
    matrixSimilarity (anchoredFinSimilarityUnit (ℓ := ℓ) u)⁻¹ (anchoredFinNormalizedGram u p) =
      anchoredFinReindex d ℓ (anchoredWhitenedGram u p) := by
  change anchoredFinReindex d ℓ _ * anchoredFinReindex d ℓ _ * anchoredFinReindex d ℓ _ = _
  rw [← map_mul, ← map_mul]
  exact congrArg (anchoredFinReindex d ℓ) (anchored_preconditioned_similarity u p)

variable {u}

theorem anchoredFin_similarity_isHermitian :
    (matrixSimilarity (anchoredFinSimilarityUnit (ℓ := ℓ) u)⁻¹ (anchoredFinNormalizedGram u p)).IsHermitian := by
  rw [anchoredFin_similarity]
  exact (anchoredWhitenedGram_isHermitian u p).reindex (Fintype.equivFin (AnchoredIndex d ℓ))

include hpmeas ha in
theorem anchoredFin_similarity_spectrum
    (hp : ∀ᵐ w ∂cubeVolume d, a ≤ p w ∧ p w ≤ b) :
    spectrum ℝ (matrixSimilarity (anchoredFinSimilarityUnit (ℓ := ℓ) u)⁻¹ (anchoredFinNormalizedGram u p)) ⊆ Set.Icc a b := by
  rw [anchoredFin_similarity, AlgEquiv.spectrum_eq]
  exact anchoredWhitenedGram_spectrum u p hpmeas ha hp

theorem anchoredFinSimilarityUnit_uniform_condition [Nonempty (AnchoredIndex d ℓ)] :
    ∃ χ : ℝ, 0 < χ ∧ ∀ u ∈ unitCube d,
      ‖(anchoredFinSimilarityUnit (ℓ := ℓ) u).val‖ *
        ‖((anchoredFinSimilarityUnit (ℓ := ℓ) u)⁻¹).val‖ ≤ χ := by
  obtain ⟨χ, hχ, hQ⟩ :
      ∃ χ : ℝ, 0 < χ ∧ ∀ u ∈ unitCube d,
        ‖(anchoredSimilarityUnit (ℓ := ℓ) u).val‖ *
          ‖((anchoredSimilarityUnit (ℓ := ℓ) u)⁻¹).val‖ ≤ χ := by
    obtain ⟨M, hM⟩ := (unitCube_isCompact d).bddAbove_image
      ((anchoredWhitening_continuous (d := d) (ℓ := ℓ)).norm.mul
        (anchoredGram_sqrt_continuous (d := d) (ℓ := ℓ)).norm).continuousOn
    refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    intro u hu
    rw [anchoredSimilarityUnit_val, anchoredSimilarityUnit_inv_val]
    exact (hM (Set.mem_image_of_mem _ hu)).trans (le_max_right _ _)
  refine ⟨χ, hχ, ?_⟩
  intro u hu
  rw [anchoredFinSimilarityUnit_val, anchoredFinSimilarityUnit_inv_val]
  change ‖((anchoredSimilarityUnit u).val).reindex _ _‖ *
    ‖(((anchoredSimilarityUnit u)⁻¹).val).reindex _ _‖ ≤ χ
  rw [reindex_matrix_norm, reindex_matrix_norm]
  exact hQ u hu

include hA ha in
theorem positive_spectral_matrix_norm_le
    (hb : 0 ≤ b) (hSpec : spectrum ℝ A ⊆ Set.Icc a b) : ‖A‖ ≤ b := by
  rw [← cfc_id ℝ A (Matrix.isHermitian_iff_isSelfAdjoint.mp hA)]
  apply norm_cfc_le hb
  intro t ht
  rw [id_eq, Real.norm_eq_abs, abs_of_nonneg (ha.trans (hSpec ht).1)]
  grind

theorem anchoredFinNormalizedGram_norm_le [Nonempty (AnchoredIndex d ℓ)]
    {u : Covariate d} {p : Covariate d → ℝ} (hpmeas : Measurable p)
    {a b χ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hχ : 0 ≤ χ)
    (hp : ∀ᵐ w ∂cubeVolume d, a ≤ p w ∧ p w ≤ b)
    (hQ : ‖(anchoredFinSimilarityUnit (ℓ := ℓ) u).val‖ *
      ‖((anchoredFinSimilarityUnit (ℓ := ℓ) u)⁻¹).val‖ ≤ χ) :
    ‖anchoredFinNormalizedGram (ℓ := ℓ) u p‖ ≤ χ * b := by
  let Q := anchoredFinSimilarityUnit (ℓ := ℓ) u
  let A := anchoredFinNormalizedGram (ℓ := ℓ) u p
  have he : matrixSimilarity Q (matrixSimilarity Q⁻¹ A) = A := by
    simp [matrixSimilarity, Matrix.mul_assoc]
  change ‖A‖ ≤ χ * b
  rw [← he]
  apply (matrixSimilarity_norm_le Q).trans
  exact mul_le_mul hQ
    (positive_spectral_matrix_norm_le (anchoredFin_similarity_isHermitian p) ha hb
      (anchoredFin_similarity_spectrum p hpmeas ha hp)) (norm_nonneg _) hχ

theorem matrix_real_entry_norm_le [Nonempty n]
    (A : Matrix n n ℝ) (i j : n) : ‖A i j‖ ≤ ‖A‖ := by
  rw [← complexify_matrix_norm, ← Complex.norm_real]
  exact matrix_entry_norm_le_l2 (A.map Complex.ofReal) i j

end

theorem incrementValuation_norm_le {r : ℕ} [NeZero r]
    {A C : Matrix (Fin r) (Fin r) ℝ} {U V : Bool → Fin r → ℝ}
    {M W : ℝ} (hM : 0 ≤ M) (hW : 0 ≤ W)
    (hA : ‖A‖ ≤ M) (hC : ‖C‖ ≤ M) (hU : ∀ t, ‖U t‖ ≤ W) (hV : ∀ t, ‖V t‖ ≤ W) :
    ‖incrementValuation A C U V‖ ≤ max M W := by
  apply (pi_norm_le_iff_of_nonneg (hM.trans (le_max_left _ _))).mpr
  intro z
  cases z with
  | inl z =>
    cases z with
    | inl ij => exact ((matrix_real_entry_norm_le A ij.1 ij.2).trans hA).trans (le_max_left _ _)
    | inr z => exact ((matrix_real_entry_norm_le C z.2.1 z.2.2).trans hC).trans (le_max_left _ _)
  | inr z =>
    rcases z with ⟨parent, response, i⟩
    cases parent with
    | false => exact ((norm_le_pi_norm (U response) i).trans (hU response)).trans (le_max_right _ _)
    | true => exact ((norm_le_pi_norm (V response) i).trans (hV response)).trans (le_max_right _ _)

/-- The population center is constructed from actual normalized density Grams.
Only the four vector-moment bounds remain as explicit input to this constructor. -/
def populationInverseDerivativeCenter {d ℓ : ℕ} [Nonempty (AnchoredIndex d ℓ)]
    {u v : Covariate d} {p q : Covariate d → ℝ} (hpmeas : Measurable p) (hqmeas : Measurable q)
    {a b χ W : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hχ : 0 ≤ χ) (hW : 0 ≤ W)
    (hp : ∀ᵐ w ∂cubeVolume d, a ≤ p w ∧ p w ≤ b)
    (hq : ∀ᵐ w ∂cubeVolume d, a ≤ q w ∧ q w ≤ b)
    (hUQ : ‖(anchoredFinSimilarityUnit (ℓ := ℓ) u).val‖ * ‖((anchoredFinSimilarityUnit (ℓ := ℓ) u)⁻¹).val‖ ≤ χ)
    (hVQ : ‖(anchoredFinSimilarityUnit (ℓ := ℓ) v).val‖ * ‖((anchoredFinSimilarityUnit (ℓ := ℓ) v)⁻¹).val‖ ≤ χ)
    {U V : Bool → Fin (anchoredDimension d ℓ) → ℝ}
    (hU : ∀ t, ‖U t‖ ≤ W) (hV : ∀ t, ‖V t‖ ≤ W) :
    InverseDerivativeCenter (anchoredDimension d ℓ) a b χ (max (χ * b) W) where
  moments := incrementValuation (anchoredFinNormalizedGram u p) (anchoredFinNormalizedGram v q) U V
  normBound := incrementValuation_norm_le (mul_nonneg hχ hb) hW
    (anchoredFinNormalizedGram_norm_le hpmeas ha hb hχ hp hUQ)
    (anchoredFinNormalizedGram_norm_le hqmeas ha hb hχ hq hVQ) hU hV
  currentChart := anchoredFinSimilarityUnit u
  parentChart := anchoredFinSimilarityUnit v
  currentCondition := hUQ
  parentCondition := hVQ
  currentHermitian := anchoredFin_similarity_isHermitian p
  parentHermitian := anchoredFin_similarity_isHermitian q
  currentSpectrum := anchoredFin_similarity_spectrum p hpmeas ha hp
  parentSpectrum := anchoredFin_similarity_spectrum q hqmeas ha hq

def anchoredFinTransport (d ℓ : ℕ) :
    Matrix (Fin (anchoredDimension d ℓ)) (Fin (anchoredDimension d ℓ)) ℝ :=
  anchoredFinReindex d ℓ (anchoredTransport d ℓ)

/-- The actual anchored population matrices obey the common derivative bound.
No chart, spectrum, or condition bound is supplied by the caller. -/
theorem anchored_population_inverse_derivatives {d ℓ : ℕ} [Nonempty (AnchoredIndex d ℓ)]
    {a b W Y : ℝ} (ha : 0 < a) (hab : a < b) (hW : 0 ≤ W) (hY : 0 ≤ Y) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
      ∀ (u v : Covariate d), u ∈ unitCube d → v ∈ unitCube d →
      ∀ (p q : Covariate d → ℝ), Measurable p → Measurable q →
      (∀ᵐ w ∂cubeVolume d, a ≤ p w ∧ p w ≤ b) →
      (∀ᵐ w ∂cubeVolume d, a ≤ q w ∧ q w ≤ b) →
      ∀ (U V : Bool → Fin (anchoredDimension d ℓ) → ℝ),
      (∀ t, ‖U t‖ ≤ W) → (∀ t, ‖V t‖ ≤ W) →
      ∀ y : ℝ, |y| ≤ Y → ∀ m k : ℕ,
      ∀ directions : Fin k → Fin (Fintype.card (incrementVariables (anchoredDimension d ℓ))) → ℝ,
        ‖iteratedFDeriv ℝ k (incrementFinVector (anchoredDimension d ℓ) a b (anchoredFinTransport d ℓ) y m)
          (fun j => incrementValuation (anchoredFinNormalizedGram u p) (anchoredFinNormalizedGram v q) U V
            ((Fintype.equivFin (incrementVariables (anchoredDimension d ℓ))).symm j)) directions‖ ≤
            C * (k.factorial : ℝ) * A ^ k * ∏ j, ‖directions j‖ := by
  obtain ⟨χ, hχ, hQ⟩ := anchoredFinSimilarityUnit_uniform_condition (d := d) (ℓ := ℓ)
  let η := (1 + RoughRegime.Upper.intervalRho a b) / 2
  have hρ1 := RoughRegime.Upper.intervalRho_lt_one ha hab
  have hρη : RoughRegime.Upper.intervalRho a b < η := by dsimp [η]; linarith
  have hη1 : η < 1 := by dsimp [η]; linarith
  have hη := (RoughRegime.Upper.intervalRho_pos ha hab).trans hρη
  let L := max (χ * b) W
  have hb := ha.trans hab
  refine ⟨max 1
    (similarIncrementEnvelope (anchoredDimension d ℓ) a b
      (RoughRegime.Upper.intervalRho a b / η) χ L Y (anchoredFinTransport d ℓ)), inverseDerivativeRate (anchoredDimension d ℓ) a b η χ,
    (zero_lt_one : (0 : ℝ) < 1).trans_le (le_max_left _ _),
    inverseDerivativeRate_pos _ a b η χ hη hη1 hχ, ?_⟩
  intro u v hu hv p q hpmeas hqmeas hp hq U V hU hV y hy m k directions
  have h := paper_inverse_vector_derivative_bound (anchoredDimension d ℓ) a b ha hab hρη hη1 hχ ((mul_nonneg hχ.le hb.le).trans (le_max_left _ _)) hY (anchoredFinTransport d ℓ) y hy
      (populationInverseDerivativeCenter (ℓ := ℓ) hpmeas hqmeas ha.le hb.le hχ.le hW
      hp hq (hQ u hu) (hQ v hv) hU hV) m k directions
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun j _ => norm_nonneg (directions j)))
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg
    (inverseDerivativeRate_pos (anchoredDimension d ℓ) a b η χ hη hη1 hχ).le k)
  bound
end

section
/-! The inverse derivative chart evaluated at genuine bounded population moments. -/

open Matrix

variable {d ℓ : ℕ}

/-- The two population vector families are the density-feature moment and the
response-feature moment, with the known Lebesgue Gram preconditioner. -/
def anchoredFinMomentFamilies (u : Covariate d)
    (p f : Covariate d → ℝ) : Bool → Fin (anchoredDimension d ℓ) → ℝ :=
  fun t i => anchoredPreconditionedMoment u p (if t then fun _ => 1 else f)
    ((Fintype.equivFin (AnchoredIndex d ℓ)).symm i)

theorem anchoredFinMomentFamilies_uniform_bound
    {b F : ℝ} (hb : 0 ≤ b) (hF : 0 ≤ F) :
    ∃ W : ℝ, 0 < W ∧ ∀ u ∈ unitCube d, ∀ p f : Covariate d → ℝ,
      (∀ᵐ w ∂cubeVolume d, 0 ≤ p w ∧ p w ≤ b) →
      (∀ w ∈ unitCube d, |f w| ≤ F) →
      ∀ t, ‖anchoredFinMomentFamilies (ℓ := ℓ) u p f t‖ ≤ W := by
  let F' := max 1 F
  obtain ⟨W, hW, hm⟩ :
      ∃ W : ℝ, 0 < W ∧ ∀ u ∈ unitCube d, ∀ p g : Covariate d → ℝ,
        (∀ᵐ w ∂cubeVolume d, 0 ≤ p w ∧ p w ≤ b) →
        (∀ w ∈ unitCube d, |g w| ≤ F') →
        ‖anchoredPreconditionedMoment (ℓ := ℓ) u p g‖ ≤ W := by
    obtain ⟨N, hN, hNu⟩ := anchoredGram_inverse_uniform_bound (d := d) (ℓ := ℓ)
    let W := max 1 (N * (Real.sqrt (Fintype.card (AnchoredIndex d ℓ) : ℝ) * (b * F')))
    refine ⟨W, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    intro u hu p g hp hg
    have hpre : ‖(EuclideanSpace.equiv (AnchoredIndex d ℓ) ℝ).symm
        (anchoredPreconditionedMoment u p g)‖ ≤ W := by
      apply
        (Matrix.l2_opNorm_mulVec ((anchoredGram (ℓ := ℓ) u)⁻¹)
          ((EuclideanSpace.equiv (AnchoredIndex d ℓ) ℝ).symm (anchoredVectorMoment u p g))).trans
      apply (mul_le_mul (hNu u hu)
        (anchoredVectorMoment_norm_bound (ℓ := ℓ) u hu p hb (le_trans zero_le_one
          (le_max_left _ _)) hp hg) (norm_nonneg _) hN.le).trans
      order
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro γ
    exact (PiLp.norm_apply_le _ γ).trans hpre
  refine ⟨W, hW, ?_⟩
  intro u hu p f hp hf t
  have hg : ∀ w ∈ unitCube d, |(if t then fun _ => 1 else f) w| ≤ max 1 F := by
    intro w hw
    bound
  apply (pi_norm_le_iff_of_nonneg hW.le).mpr
  intro i
  exact (norm_le_pi_norm _ ((Fintype.equivFin (AnchoredIndex d ℓ)).symm i)).trans (hm u hu p _ hp hg)

end

section
/-! Scalar feature-row derivative bounds for the actual population inverse pilots. -/

open Matrix

section
variable {r : ℕ} (row : Fin r → ℝ)

def rowFunctional : (Fin r → ℝ) →L[ℝ] ℝ :=
  ∑ i, row i • (ContinuousLinearMap.proj i : (Fin r → ℝ) →L[ℝ] ℝ)

@[simp] theorem rowFunctional_apply {z : Fin r → ℝ} :
    rowFunctional row z = row ⬝ᵥ z := by
  simp [rowFunctional, dotProduct, ContinuousLinearMap.sum_apply, smul_eq_mul]

theorem rowFunctional_norm_le :
    ‖rowFunctional row‖ ≤ ∑ i, |row i| := by
  apply ContinuousLinearMap.opNorm_le_bound
  · positivity
  intro z
  rw [rowFunctional_apply, dotProduct]
  trans ∑ i, ‖row i * z i‖
  · exact norm_sum_le _ _
  trans ∑ i, |row i| * ‖z‖
  · apply Finset.sum_le_sum
    intro i _
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z i) (abs_nonneg _)
  rw [Finset.sum_mul]

end

variable {r : ℕ}

def incrementFinScalar (lo hi : ℝ) (T : Matrix (Fin r) (Fin r) ℝ)
    (y : ℝ) (m : ℕ) (row : Fin r → ℝ) :
    (Fin (Fintype.card (incrementVariables r)) → ℝ) → ℝ :=
  fun x => row ⬝ᵥ incrementFinVector r lo hi T y m x

theorem incrementFinScalar_iteratedFDeriv [NeZero r] {lo hi : ℝ}
    {T : Matrix (Fin r) (Fin r) ℝ} {y : ℝ} {m k : ℕ} {row : Fin r → ℝ}
    {x : Fin (Fintype.card (incrementVariables r)) → ℝ}
    {v : Fin k → Fin (Fintype.card (incrementVariables r)) → ℝ} :
    iteratedFDeriv ℝ k (incrementFinScalar lo hi T y m row) x v =
      rowFunctional row (iteratedFDeriv ℝ k (incrementFinVector r lo hi T y m) x v) := by
  have h := (rowFunctional row).iteratedFDeriv_comp_left (x := x)
    (incrementFinVector_contDiff r lo hi T y m).contDiffAt (show (k : WithTop ℕ∞) ≤ ⊤ from le_top)
  have hFun : (rowFunctional row) ∘ incrementFinVector r lo hi T y m =
      incrementFinScalar lo hi T y m row := by
    funext z
    exact rowFunctional_apply row
  rw [hFun] at h
  simp [*]

/-- Passing to a scalar row and to the genuine derivative operator norm costs
only a fixed finite row factor. Constants still do not depend on polynomial
degree, derivative order, anchor, density, response, or the moment center. -/
theorem anchored_actual_population_row_derivative_operator_bound {d ℓ : ℕ}
    [Nonempty (AnchoredIndex d ℓ)] {a b F Y : ℝ}
    (ha : 0 < a) (hab : a < b) (hF : 0 ≤ F) (hY : 0 ≤ Y) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
      ∀ u v : Covariate d, u ∈ unitCube d → v ∈ unitCube d →
      ∀ p q f g : Covariate d → ℝ, Measurable p → Measurable q →
      (∀ᵐ w ∂cubeVolume d, a ≤ p w ∧ p w ≤ b) →
      (∀ᵐ w ∂cubeVolume d, a ≤ q w ∧ q w ≤ b) →
      (∀ w ∈ unitCube d, |f w| ≤ F) → (∀ w ∈ unitCube d, |g w| ≤ F) →
      ∀ y : ℝ, |y| ≤ Y → ∀ m k : ℕ,
      ∀ row : Fin (anchoredDimension d ℓ) → ℝ,
        ‖iteratedFDeriv ℝ k
          (incrementFinScalar a b (anchoredFinTransport d ℓ) y m row)
          (fun j => incrementValuation (anchoredFinNormalizedGram u p) (anchoredFinNormalizedGram v q)
            (anchoredFinMomentFamilies u p f) (anchoredFinMomentFamilies v q g)
            ((Fintype.equivFin (incrementVariables (anchoredDimension d ℓ))).symm j))‖ ≤
          (∑ i, |row i|) * C * (k.factorial : ℝ) * A ^ k := by
  obtain ⟨C, A, hC, hA, hDer⟩ :
      ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
        ∀ u v : Covariate d, u ∈ unitCube d → v ∈ unitCube d →
        ∀ p q f g : Covariate d → ℝ, Measurable p → Measurable q →
        (∀ᵐ w ∂cubeVolume d, a ≤ p w ∧ p w ≤ b) →
        (∀ᵐ w ∂cubeVolume d, a ≤ q w ∧ q w ≤ b) →
        (∀ w ∈ unitCube d, |f w| ≤ F) →
        (∀ w ∈ unitCube d, |g w| ≤ F) →
        ∀ y : ℝ, |y| ≤ Y → ∀ m k : ℕ,
        ∀ directions : Fin k → Fin (Fintype.card (incrementVariables (anchoredDimension d ℓ))) → ℝ,
          ‖iteratedFDeriv ℝ k
            (incrementFinVector (anchoredDimension d ℓ) a b (anchoredFinTransport d ℓ) y m)
            (fun j => incrementValuation (anchoredFinNormalizedGram u p) (anchoredFinNormalizedGram v q)
              (anchoredFinMomentFamilies u p f) (anchoredFinMomentFamilies v q g)
              ((Fintype.equivFin (incrementVariables (anchoredDimension d ℓ))).symm j)) directions‖ ≤
            C * (k.factorial : ℝ) * A ^ k * ∏ j, ‖directions j‖ := by
    obtain ⟨W, hW, hmom⟩ := anchoredFinMomentFamilies_uniform_bound (d := d) (ℓ := ℓ)
      (ha.trans hab).le hF
    obtain ⟨C, A, hC, hA, hder⟩ := anchored_population_inverse_derivatives
      (d := d) (ℓ := ℓ) ha hab hW.le hY
    refine ⟨C, A, hC, hA, ?_⟩
    intro u v hu hv p q f g hpmeas hqmeas hp hq hf hg y hy m k directions
    exact hder u v hu hv p q hpmeas hqmeas hp hq
      (anchoredFinMomentFamilies u p f) (anchoredFinMomentFamilies v q g)
      (hmom u hu p f (hp.mono (fun w hw => ⟨ha.le.trans hw.1, hw.2⟩)) hf)
      (hmom v hv q g (hq.mono (fun w hw => ⟨ha.le.trans hw.1, hw.2⟩)) hg)
      y hy m k directions
  refine ⟨C, A, hC, hA, ?_⟩
  intro u v hu hv p q f g hpmeas hqmeas hp hq hf hg y hy m k row
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro directions
  rw [incrementFinScalar_iteratedFDeriv]
  calc
    _ ≤ _ :=
      (rowFunctional row).le_opNorm _
    _ ≤ (∑ i, |row i|) * (C * (k.factorial : ℝ) * A ^ k * ∏ j, ‖directions j‖) := by
      apply mul_le_mul (rowFunctional_norm_le row)
        (hDer u v hu hv p q f g hpmeas hqmeas hp hq hf hg y hy m k directions)
        (norm_nonneg _) (Finset.sum_nonneg (fun i _ => abs_nonneg _))
    _ = _ := by ring
end

section
/-! The three actual polynomial families in U5(4), including the formal-response
derivative, share a degree-independent population derivative bound. -/

open Matrix

set_option backward.isDefEq.respectTransparency false

variable {r : ℕ} (a b : ℝ) (T : Matrix (Fin r) (Fin r) ℝ) {y : ℝ} (response : Bool)
  (m : ℕ)

def incrementFinRawVector :
    (Fin (Fintype.card (incrementVariables r)) → ℝ) → Fin r → ℝ :=
  fun x i => MvPolynomial.eval x
    (MvPolynomial.rename (Fintype.equivFin (incrementVariables r))
      (rawIncrementEntryPolynomial a b T response m i))

theorem incrementFinVector_affine :
    incrementFinVector r a b T y m = incrementFinRawVector a b T false m -
      y • incrementFinRawVector a b T true m := by
  funext x i
  simp only [incrementFinVector, incrementFinPolynomial, incrementFinRawVector,
    MvPolynomial.eval_rename, incrementEntryPolynomial_affine,
    map_sub, map_mul, MvPolynomial.eval_C, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
end

end NearlyMinimax
