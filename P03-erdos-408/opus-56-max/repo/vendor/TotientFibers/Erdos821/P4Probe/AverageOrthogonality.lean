module

public import Erdos821.P4Probe.ProductAverages
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe

noncomputable section

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]

variable (w : ∀ i, α i → ℝ)

section
variable (f : ProductSample α → ℂ)

def productPair (g : ProductSample α → ℂ)  :=
  ∑ x, productWeight w x * star (f x) * g x

def productSqNorm  :=
  ∑ x, productWeight w x * ‖f x‖ ^ 2

lemma productPair_self_re :
    (productPair w f f).re = productSqNorm w f := by
  unfold productPair productSqNorm
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_assoc, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  simpa only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    neg_mul, sub_neg_eq_add, Complex.normSq_apply] using Complex.normSq_eq_norm_sq (f x)

lemma productPair_sub_sub (g) :
    productPair w (fun x => f x - g x) (fun x => f x - g x) =
      productPair w f f - productPair w f g - productPair w g f + productPair w g g := by
  unfold productPair
  simp only [star_sub, mul_sub, sub_mul, Finset.sum_sub_distrib]
  ring

end

section
variable (hsum : ∀ i, ∑ a, w i a = 1) (S : Finset ι) (f : ProductSample α → ℂ)
include hsum

lemma productAverage_idempotent :
    productAverage w S (productAverage w S f) = productAverage w S f := by
  funext x
  simpa  using productAverage_union w hsum S S f x

lemma productAverage_energy_split :
    productSqNorm w (fun x => f x - productAverage w S f x) +
        productSqNorm w (productAverage w S f) = productSqNorm w f := by
  have hfg := show productPair w f (productAverage w S f) = productPair w (productAverage w S f) (productAverage w S f) by
      have h := productAverage_duality w S f (productAverage w S f)
      rwa [productAverage_idempotent w hsum S f] at h
  have h := productPair_sub_sub w f (productAverage w S f)
  rw [hfg, show productPair w (productAverage w S f) f = productPair w (productAverage w S f) (productAverage w S f) by exact (productAverage_duality w S f f).symm.trans hfg] at h
  have hre := congrArg Complex.re h
  simp only [productPair_self_re, Complex.sub_re, Complex.add_re] at hre
  linarith

end

variable (hw : ∀ i a, 0 ≤ w i a)
include hw

lemma productSqNorm_nonneg
    (f) : 0 ≤ productSqNorm w f := by
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg _ (sq_nonneg _)
  exact Finset.prod_nonneg (fun i _ => hw i _)

lemma productAverage_sqNorm_le
    (hsum : ∀ i, ∑ a, w i a = 1) (S) (f) :
    productSqNorm w (productAverage w S f) ≤ productSqNorm w f := by
  grind [productAverage_energy_split, productSqNorm_nonneg]
