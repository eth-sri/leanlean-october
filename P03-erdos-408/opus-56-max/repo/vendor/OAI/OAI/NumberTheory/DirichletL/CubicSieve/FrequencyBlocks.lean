module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.PrimePools

@[expose] public noncomputable section

namespace OAI.SecondPassArithmetic

open MulChar Filter Finset Complex ActualEisensteinCubic EisensteinEmbedding ConcreteTraceCRT Ideal NumberField Set

open scoped Classical

section

open ConcreteTraceCRT (eisEmbedding)

variable (P : O → ℂ)

section
variable (Y : ℝ)

def nonzeroRowMajorantSum  :=
  ∑' z : O, if z = 0 then 0 else
    rowMajorant (‖eisEmbedding z‖ ^ 2 / Y) * ↑(‖P z‖ ^ 2)

theorem nonzeroRowMajorantSum_eq_sub (hY : 0 < Y) :
    nonzeroRowMajorantSum P Y =
      ∑' z : O, rowMajorant (‖eisEmbedding z‖ ^ 2 / Y) * ↑(‖P z‖ ^ 2) -
        ↑(‖P 0‖ ^ 2) := by
  have h := (rowMajorant_summable P Y hY).tsum_eq_add_tsum_ite 0
  simp only [map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div, show rowMajorant 0 = 1 from rowMajorant_one 0 (by norm_num), one_mul] at h
  change _ = _ + nonzeroRowMajorantSum P Y at h
  grind

end

theorem finite_nonzero_row_energy_le_majorant (T)
    (Y : ℝ) (hY : 0 < Y)
    (hT : ∀ z ∈ T, (Ideal.absNorm (Ideal.span {z}) : ℝ) ≤ Y)
    (hT0 : ∀ z ∈ T, z ≠ 0) :
    ∑ z ∈ T, ‖P z‖ ^ 2 ≤ (nonzeroRowMajorantSum P Y).re := by
  have hs := show Summable (fun z : O => if z = 0 then 0 else rowMajorant (‖eisEmbedding z‖ ^ 2 / Y) * (↑(‖P z‖ ^ 2) : ℂ)) by
      apply (hasSum_sum_of_ne_finset_zero (s := rowMajorantBall Y) ?_).summable
      intro z hz
      rw [rowMajorant_zero_outside Y hY z hz]
      simp
  unfold nonzeroRowMajorantSum
  rw [Complex.re_tsum hs]
  calc
    _ = ∑ z ∈ T, (if z = 0 then 0 else
        rowMajorant (‖eisEmbedding z‖ ^ 2 / Y) * ↑(‖P z‖ ^ 2)).re := by
      apply Finset.sum_congr rfl
      intro z hz
      have hratio : |‖eisEmbedding z‖ ^ 2 / Y| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hY.le)]
        apply (div_le_one hY).2
        rw [eisEmbedding_norm_sq_eq_absNorm_span]
        grind
      rw [ite_eq_right (hT0 z hz), rowMajorant_one _ hratio, one_mul, Complex.ofReal_re]
    _ ≤ _ := by
      apply (Complex.hasSum_re hs.hasSum).summable.sum_le_tsum
      intro z hz
      split_ifs
      · norm_num
      · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        exact mul_nonneg (rowMajorant_nonneg _) (sq_nonneg _)

end

section

open FirstPassCubeLabels (primeProduct cubeRadical aLabel jLabel b0Label bit retained parity b0Exponent)

lemma span_dvd_of_element_dvd {a b : O} (h : a ∣ b) :
    Ideal.span {a} ∣ Ideal.span {b} := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨Ideal.span {c}, (Ideal.span_singleton_mul_span_singleton a c).symm⟩

variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) [∀ i, (Ideal.span {p i}).IsMaximal]

variable (B : Finset ι)

omit [DecidableEq ι] [∀ i, (span {p i}).IsMaximal] in
lemma primeProduct_add (u v) :
    primeProduct p B (fun i => u i + v i) = primeProduct p B u * primeProduct p B v := by
  simp only [primeProduct, pow_add, Finset.prod_mul_distrib]

variable (v : ι → ℕ)

omit [DecidableEq ι] [∀ i, (span {p i}).IsMaximal] in
lemma aLabel_dvd_primeProduct (ε)
    (hv : ∀ i ∈ B, 0 < v i) : aLabel p B ε ∣ primeProduct p B v := by
  unfold aLabel primeProduct
  apply Finset.prod_dvd_prod_of_dvd
  intro i hi
  apply pow_dvd_pow
  cases h : ε i <;> simp only [bit, h, Bool.false_eq_true, ite_false, ite_true]
  · exact Nat.zero_le _
  grind

omit [DecidableEq ι] [∀ i, (span {p i}).IsMaximal] in
theorem cubeRadical_dvd_jLabel_b0 (ε₁ ε₂)
    (hv : ∀ i ∈ B, 0 < v i) : cubeRadical p B ∣ jLabel p B v ε₁ ε₂ * b0Label p B v ε₁ ε₂ := by
  have hle (i : ι) (hi : i ∈ B) :
      1 ≤ bit (retained (parity (v i)) (ε₁ i) (ε₂ i)) + b0Exponent (v i) (ε₁ i) (ε₂ i) := by
    cases h : retained (parity (v i)) (ε₁ i) (ε₂ i)
    · have hp := FirstPassCubeLabels.b0Exponent_pos_of_not_retained (v i) (ε₁ i) (ε₂ i) (hv i hi) h
      omega
    · simp only [bit,  ite_true]
      omega
  have hd := Finset.prod_dvd_prod_of_dvd (s := B) (fun i => p i ^ 1)
    (fun i => p i ^ (bit (retained (parity (v i)) (ε₁ i) (ε₂ i)) + b0Exponent (v i) (ε₁ i) (ε₂ i)))
    (fun i hi => pow_dvd_pow (p i) (hle i hi))
  simpa only [cubeRadical, jLabel, b0Label, primeProduct, pow_one, pow_add,
    Finset.prod_mul_distrib] using hd
