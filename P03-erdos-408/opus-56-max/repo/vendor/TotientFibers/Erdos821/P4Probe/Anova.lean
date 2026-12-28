module

public import Erdos821.P4Probe.FullProjection

@[expose] public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe

noncomputable section

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]

variable (w : ∀ i, α i → ℝ)

def productAnova (I S)
    (f)  :=
  productFull w S (productAverage w (I \ S) f)

variable (hsum : ∀ i, ∑ a, w i a = 1)
include hsum

lemma productAnova_empty
    (f) : productAnova w ∅ ∅ f = f := by
  rw [productAnova, Finset.sdiff_empty, productAverage_empty w hsum,
    productFull_empty w hsum]

variable (I : Finset ι)

section
variable (S : Finset ι) (i : ι) (hi : i ∉ I) (hS : S ⊆ I) (f : ProductSample α → ℂ)
include hi hS

lemma productAnova_insert_unselected :
    productAnova w (insert i I) S f = productAverage w {i} (productAnova w I S f) := by
  have hiS : i ∉ S := by grind
  unfold productAnova
  rw [show productAverage w (insert i I \ S) f = productAverage w {i} (productAverage w (I \ S) f) by
      funext x
      rw [productAverage_union w hsum {i} (I \ S), show insert i I \ S = {i} ∪ I \ S by grind], productFull_average_commute w hsum S {i}]

lemma productAnova_insert_selected :
    productAnova w (insert i I) (insert i S) f =
      fun x => productAnova w I S f x - productAverage w {i} (productAnova w I S f) x := by
  unfold productAnova
  rw [show insert i I \ insert i S = I \ S by grind, productFull_insert w hsum S i (by grind)]

end

lemma productAnova_energy (f) :
    ∑ S ∈ I.powerset, productSqNorm w (productAnova w I S f) = productSqNorm w f := by
  induction I using Finset.induction_on with
  | empty =>
      simp only [Finset.powerset_empty, Finset.sum_singleton, productAnova_empty w hsum]
  | @insert i I hi hI =>
      rw [Finset.sum_powerset_insert hi, ← Finset.sum_add_distrib]
      trans ∑ S ∈ I.powerset, productSqNorm w (productAnova w I S f)
      · apply Finset.sum_congr rfl
        intro S hS
        rw [productAnova_insert_unselected w hsum I S i hi (Finset.mem_powerset.mp hS),
          productAnova_insert_selected w hsum I S i hi (Finset.mem_powerset.mp hS)]
        linarith [productAverage_energy_split w hsum {i} (productAnova w I S f)]
      · exact hI

variable (S : Finset ι) (i : ι)

lemma productAnova_mean_zero
    (hi : i ∈ S) (f) :
    productAverage w {i} (productAnova w I S f) = fun _ => 0 :=
  productFull_mean_zero w hsum S i hi _

lemma productAnova_independent
    (hi : i ∈ I) (hiS : i ∉ S) (f) :
    productAverage w {i} (productAnova w I S f) = productAnova w I S f := by
  have hin : i ∈ I \ S := by grind
  unfold productAnova
  rw [← productFull_average_commute w hsum S {i}]
  congr 1
  funext x
  rw [productAverage_union w hsum {i} (I \ S), show {i} ∪ I \ S = I \ S by grind]
