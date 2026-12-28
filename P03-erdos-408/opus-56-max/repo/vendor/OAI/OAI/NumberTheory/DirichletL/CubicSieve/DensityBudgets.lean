module

public import OAI.NumberTheory.DirichletL.Eisenstein.CoordinateLaplacian

@[expose] public noncomputable section

namespace OAI

open MeasureTheory Finset Complex ActualEisensteinCubic EisensteinEmbedding ConcreteTraceCRT NumberField

open scoped Classical

namespace CanonicalRowCompletion

section

open CompletedGauss hiding O

open ConcretePrimeRowBridge hiding O

open CanonicalQuadraticSieve hiding O

open SecondPassArithmetic hiding O

open ConcreteTraceCRT (eisEmbedding)

variable (labels : Finset (Ideal ActualEisensteinCubic.O))

section
variable (P : Ideal ActualEisensteinCubic.O → ActualEisensteinCubic.O → ℂ) (K : ℝ)

def rowFamilyEnergy  :=
  (∑ I ∈ labels, nonzeroRowMajorantSum (P I) K).re

theorem rowFamilyEnergy_eq_sum (hK : 0 < K) :
    rowFamilyEnergy labels P K =
      ∑ I ∈ labels, ∑ z ∈ (firstFrequencyDisk (2*K)).erase 0,
        (rowMajorant (‖eisEmbedding z‖^2/K)).re * ‖P I z‖^2 := by
  unfold rowFamilyEnergy
  simp only [nonzeroRowMajorantSum_exact_disk _ K hK, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

end

theorem rowFamilyEnergy_integral_polynomial (K) (hK : 0 < K)
    (b : ℝ → ℂ) (φ : Ideal ActualEisensteinCubic.O → ActualEisensteinCubic.O → ℝ → ℂ) (d) (E) (hE : 0 ≤ E)
    (hb : Integrable (fun t => ‖b t‖*(1+|t|)^d))
    (hφ : ∀ I z, Integrable (fun t => b t*φ I z t))
    (hbound : ∀ t, rowFamilyEnergy labels (fun I z => φ I z t) K ≤ E*(1+|t|)^(2*d)) :
    rowFamilyEnergy labels (fun I z => ∫ t : ℝ, b t*φ I z t) K ≤
      E*(∫ t : ℝ, ‖b t‖*(1+|t|)^d)^2 := by
  let R := (firstFrequencyDisk (2*K)).erase 0
  let w : ActualEisensteinCubic.O → ℝ := fun z => Real.sqrt ((rowMajorant (‖eisEmbedding z‖^2/K)).re)
  have hw (z : ActualEisensteinCubic.O) : 0 ≤ w z := Real.sqrt_nonneg _
  have hw2 (z : ActualEisensteinCubic.O) : w z ^2 = (rowMajorant (‖eisEmbedding z‖^2/K)).re :=
    Real.sq_sqrt (rowMajorant_nonneg _)
  have hsum (P : Ideal ActualEisensteinCubic.O → ActualEisensteinCubic.O → ℂ) :
      ∑ x : labels × R, ‖ w x.2.val *P x.1.val x.2.val‖^2 = rowFamilyEnergy labels P K := by
    rw [rowFamilyEnergy_eq_sum labels P K hK]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_coe_sort (s := labels)
      (f := fun I => ∑ z : R, ‖ w z.val *P I z.val‖^2)]
    apply Finset.sum_congr rfl
    intro I hI
    rw [Finset.sum_coe_sort (s := R) (f := fun z => ‖ w z *P I z‖^2)]
    apply Finset.sum_congr rfl
    intro z hz
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw z),mul_pow,hw2]
  let ψ : labels × R → ℝ → ℂ := fun x t => w x.2.val *φ x.1.val x.2.val t
  have hψ (x : labels × R) : Integrable (fun t => b t*ψ x t) := by
    convert (hφ x.1.val x.2.val).const_mul (w x.2.val) using 1
    funext t
    ring
  have hψbound (t : ℝ) : ∑ x : labels × R, ‖ψ x t‖^2 ≤ E*(1+|t|)^(2*d) := by
    grind
  have hi (x : labels × R) :
      ∫ t : ℝ, b t*ψ x t = w x.2.val * ∫ t : ℝ, b t*φ x.1.val x.2.val t := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    ring
  have hm := show ∑ k, ‖∫ t : ℝ, b t*ψ k t‖^2 ≤ E*(∫ t : ℝ, ‖b t‖*(1+|t|)^d)^2 by
      let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : (↥labels × ↥R) => ℂ)
      let F : ℝ → EuclideanSpace ℂ (↥labels × ↥R) := fun t => e.symm (fun k => b t*ψ k t)
      have hF (t : ℝ) : ‖F t‖ ≤ ‖b t‖*(1+|t|)^d *Real.sqrt E := by
        apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
        rw [EuclideanSpace.norm_sq_eq]
        change ∑ k, ‖b t*ψ k t‖^2 ≤ _
        simp only [norm_mul,mul_pow,← Finset.mul_sum,Real.sq_sqrt hE]
        have hp : (1+|t|)^(2*d) = ((1+|t|)^d)^2 := by
          ring
        calc
          _ ≤ _ :=
            mul_le_mul_of_nonneg_left (hψbound t) (sq_nonneg _)
          _ = _ := by ring
      have hh := pow_le_pow_left₀ (norm_nonneg _) (show ‖e.symm (fun k => ∫ t : ℝ, b t*ψ k t)‖ ≤ (∫ t : ℝ, ‖b t‖*(1+|t|)^d)*Real.sqrt E by
          rw [← show ∫ t : ℝ, F t = e.symm (fun k => ∫ t : ℝ, b t*ψ k t) by
              rw [show F = fun t => e.symm (fun k => b t*ψ k t) from rfl,
                e.symm.integral_comp_comm]
              congr 1
              funext k
              exact eval_integral hψ k,← integral_mul_const]
          exact norm_integral_le_of_norm_le (hb.mul_const _)
            (Filter.Eventually.of_forall hF)) 2
      rw [EuclideanSpace.norm_sq_eq,mul_pow,Real.sq_sqrt hE] at hh
      change ∑ k, ‖∫ t : ℝ, b t*ψ k t‖^2 ≤
        (∫ t : ℝ, ‖b t‖*(1+|t|)^d)^2 * E at hh
      linarith
  simp_rw [hi] at hm
  grind

theorem rowFamilyEnergy_const_mul (P)
    (K) (hK : 0 < K) (c) :
    rowFamilyEnergy labels (fun I z => c*P I z) K = ‖c‖^2*rowFamilyEnergy labels P K := by
  simp only [rowFamilyEnergy_eq_sum _ _ K hK, norm_mul, mul_pow, Finset.mul_sum]
  grind

end

open CompletedGauss hiding O

open ConcretePrimeRowBridge hiding O

open CanonicalQuadraticSieve hiding O

open SecondPassArithmetic hiding O

open FirstPassCubeLabels hiding O
