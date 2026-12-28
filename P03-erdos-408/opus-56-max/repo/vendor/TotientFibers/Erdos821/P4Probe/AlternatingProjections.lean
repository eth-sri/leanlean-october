module

public import Erdos821.P4Probe.AverageOrthogonality
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe

noncomputable section

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]

lemma productAverage_empty (w : ∀ i, α i → ℝ) (hsum : ∀ i, ∑ a, w i a = 1)
    (f) : productAverage w ∅ f = f := by
  funext x
  have hm (y : ProductSample α) : mixCoords (∅) x y = x := by
    funext i
    simp [mixCoords]
  simp only [productAverage, hm]
  rw [← Finset.sum_mul, show ∑ y : ProductSample α, (productWeight w y : ℂ) = 1 by exact_mod_cast productWeight_total w hsum, one_mul]

lemma productAverage_sum {β } (w : ∀ i, α i → ℝ) (S)
    (V) (c : β → ℂ) (f : β → ProductSample α → ℂ) (x) :
    productAverage w S (fun y => ∑ v ∈ V, c v * f v y) x =
      ∑ v ∈ V, c v * productAverage w S (f v) x := by
  unfold productAverage
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  grind

variable (w : ∀ i, α i → ℝ)

def productFull (I : Finset ι)
    (f) (x)  :=
  ∑ U ∈ I.powerset, (-1) ^ U.card * productAverage w U f x

variable (hsum : ∀ i, ∑ a, w i a = 1)
include hsum

lemma productFull_empty
    (f) : productFull w ∅ f = f := by
  funext x
  simp only [productFull, Finset.powerset_empty, Finset.sum_singleton,
    Finset.card_empty, pow_zero, one_mul, productAverage_empty w hsum f]

lemma productFull_insert
    (I) (i) (hi : i ∉ I) (f) :
    productFull w (insert i I) f =
      fun x => productFull w I f x - productAverage w {i} (productFull w I f) x := by
  funext x
  unfold productFull
  rw [Finset.sum_powerset_insert hi, productAverage_sum]
  have ht : ∑ U ∈ I.powerset, (-1) ^ (insert i U).card *
      productAverage w (insert i U) f x =
      - ∑ U ∈ I.powerset, (-1) ^ U.card *
        productAverage w {i} (productAverage w U f) x := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro U hU
    rw [Finset.card_insert_of_notMem (by grind),
      productAverage_union w hsum {i} U, Finset.singleton_union, pow_succ]
    ring
  grind

lemma productFull_average_commute (I S) (f) :
    productFull w I (productAverage w S f) = productAverage w S (productFull w I f) := by
  funext x
  unfold productFull
  rw [productAverage_sum]
  apply Finset.sum_congr rfl
  intro U _
  rw [productAverage_union w hsum U S, productAverage_union w hsum S U,
    Finset.union_comm]
