module

public import Erdos821.P4Probe.AlternatingProjections

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe

noncomputable section

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]

variable (w : ∀ i, α i → ℝ)

section
variable (S : Finset ι)

lemma productAverage_sub
    (f g) :
    productAverage w S (fun x => f x - g x) =
      fun x => productAverage w S f x - productAverage w S g x := by
  funext x
  simp only [productAverage, mul_sub, Finset.sum_sub_distrib]

lemma productAverage_zero :
    productAverage w S (fun _ => 0) = fun _ => 0 := by
  funext x
  simp [productAverage]

end

section
variable (hsum : ∀ i, ∑ a, w i a = 1) (I : Finset ι)
include hsum

lemma productFull_mean_zero (i) (hi : i ∈ I) (f) :
    productAverage w {i} (productFull w I f) = fun _ => 0 := by
  rw [← Finset.insert_erase hi, productFull_insert w hsum (I.erase i) i (by simp), productAverage_sub, productAverage_idempotent w hsum {i}]
  funext x
  simp

lemma productFull_average_subset_zero (U) (hU : U ⊆ I)
    (hn : U.Nonempty) (f) :
    productAverage w U (productFull w I f) = fun _ => 0 := by
  obtain ⟨i, hi⟩ := hn
  have h : productAverage w U (productAverage w {i} (productFull w I f)) =
      productAverage w U (productFull w I f) := by
    funext x
    rw [productAverage_union w hsum U {i}, show U ∪ {i} = U by grind]
  grind [productFull_mean_zero, productAverage_zero]

lemma productFull_idempotent (f) :
    productFull w I (productFull w I f) = productFull w I f := by
  funext x
  change ∑ U ∈ I.powerset, (-1) ^ U.card *
    productAverage w U (productFull w I f) x = _
  rw [Finset.sum_eq_single ∅]
  · simp only [Finset.card_empty, pow_zero, one_mul, productAverage_empty w hsum]
  · grind [productFull_average_subset_zero]
  · simp

end

lemma productFull_duality (I)
    (f g) :
    productPair w f (productFull w I g) = productPair w (productFull w I f) g := by
  unfold productPair productFull
  simp only [star_sum, star_mul, star_pow, star_neg, star_one]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := I.powerset),
    Finset.sum_comm (s := Finset.univ) (t := I.powerset)]
  apply Finset.sum_congr rfl
  intro U _
  have h := productAverage_duality w U f g
  have hleft : ∑ x : ProductSample α,
      productWeight w x * star (f x) *
        ((-1) ^ U.card * productAverage w U g x) =
      (-1) ^ U.card *
        ∑ x, productWeight w x * star (f x) * productAverage w U g x := by
    rw [Finset.mul_sum]
    ring
  have hright : ∑ x : ProductSample α,
      productWeight w x *
        (star (productAverage w U f x) * (-1) ^ U.card) * g x =
      (-1) ^ U.card *
        ∑ x, productWeight w x * star (productAverage w U f x) * g x := by
    rw [Finset.mul_sum]
    ring
  grind

lemma productFull_complement_sqNorm_le (hw : ∀ i a, 0 ≤ w i a)
    (hsum : ∀ i, ∑ a, w i a = 1) (I) (f) :
    productSqNorm w (fun x => f x - productFull w I f x) ≤ productSqNorm w f := by
  linarith [show productSqNorm w (fun x => f x - productFull w I f x) + productSqNorm w (productFull w I f) = productSqNorm w f by
      have hfg := show productPair w f (productFull w I f) = productPair w (productFull w I f) (productFull w I f) by grind [productFull_duality, productFull_idempotent]
      have h := productPair_sub_sub w f (productFull w I f)
      rw [hfg, (productFull_duality w I f f).symm.trans hfg] at h
      have hre := congrArg Complex.re h
      simp only [productPair_self_re, Complex.sub_re, Complex.add_re] at hre
      linarith, productSqNorm_nonneg w hw (productFull w I f)]
