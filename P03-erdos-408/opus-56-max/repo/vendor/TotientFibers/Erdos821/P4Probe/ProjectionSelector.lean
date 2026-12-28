module

public import Erdos821.P4Probe.Anova
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe

noncomputable section

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]

section
variable (w : ∀ i, α i → ℝ)

lemma productFull_zero (I) :
    productFull w I (fun _ => 0) = fun _ => 0 := by
  funext x
  simp [productFull, productAverage]

section
variable (hsum : ∀ i, ∑ a, w i a = 1)
include hsum

section
variable (I S : Finset ι)

lemma productFull_anova_eq (hIS : I ⊆ S) (f) :
    productFull w I (productAnova w Finset.univ S f) = productAnova w Finset.univ S f := by
  induction I using Finset.induction_on with
  | empty => exact productFull_empty w hsum _
  | @insert i I hi hI =>
      rw [productFull_insert w hsum I i hi, hI (by grind),
        productAnova_mean_zero w hsum Finset.univ S i (by grind)]
      funext x
      simp

lemma productFull_anova_zero (hIS : ¬I ⊆ S) (f) :
    productFull w I (productAnova w Finset.univ S f) = fun _ => 0 := by
  obtain ⟨i, hiI, hiS⟩ := Finset.not_subset.mp hIS
  calc
    _ = _ := by
      rw [productAnova_independent w hsum Finset.univ S i (Finset.mem_univ _) hiS]
    _ = _ :=
      productFull_average_commute w hsum I {i} _
    _ = _ := productFull_mean_zero w hsum I i hiI _

end

section
variable (A S : Finset ι)

lemma productAverage_anova_eq (hAS : Disjoint A S) (f) :
    productAverage w A (productAnova w Finset.univ S f) = productAnova w Finset.univ S f := by
  induction A using Finset.induction_on with
  | empty => exact productAverage_empty w hsum _
  | @insert i A hi hA =>
      rw [show productAverage w (insert i A) (productAnova w Finset.univ S f) = productAverage w {i} (productAverage w A (productAnova w Finset.univ S f)) by
          funext x
          rw [productAverage_union w hsum {i} A, Finset.singleton_union], hA (by grind)]
      exact productAnova_independent w hsum Finset.univ S i (Finset.mem_univ _) (by grind) f

lemma productAverage_anova_zero (hAS : ¬Disjoint A S) (f) :
    productAverage w A (productAnova w Finset.univ S f) = fun _ => 0 := by
  obtain ⟨i, hiA, hiS⟩ := Finset.not_disjoint_iff.mp hAS
  have havg : productAverage w A (productAverage w {i} (productAnova w Finset.univ S f)) =
      productAverage w A (productAnova w Finset.univ S f) := by
    funext x
    rw [productAverage_union w hsum A {i}, show A ∪ {i} = A by grind]
  rw [productAnova_mean_zero w hsum Finset.univ S i hiS, productAverage_zero] at havg
  exact havg.symm

end

end

end

lemma productFull_sum {β } (w : ∀ i, α i → ℝ) (I)
    (V) (c : β → ℂ) (f : β → ProductSample α → ℂ) (x) :
    productFull w I (fun y => ∑ v ∈ V, c v * f v y) x =
      ∑ v ∈ V, c v * productFull w I (f v) x := by
  unfold productFull
  simp_rw [productAverage_sum, Finset.mul_sum]
  rw [Finset.sum_comm (s := I.powerset) (t := V)]
  ring

variable (w : ∀ i, α i → ℝ)

section
variable (hsum : ∀ i, ∑ a, w i a = 1) (I S : Finset ι) (f : ProductSample α → ℂ)
include hsum

lemma productFull_full_commute :
    productFull w I (productFull w S f) = productFull w S (productFull w I f) := by
  funext x
  change productFull w I
    (fun y => ∑ U ∈ S.powerset, (-1) ^ U.card * productAverage w U f y) x = _
  rw [productFull_sum]
  apply Finset.sum_congr rfl
  intro U _
  rw [productFull_average_commute w hsum I U]

lemma productAverage_commute :
    productAverage w I (productAverage w S f) = productAverage w S (productAverage w I f) := by
  funext x
  rw [productAverage_union w hsum I S, productAverage_union w hsum S I,
    Finset.union_comm]

end

def productProbeProjection (tail I)
    (f)  :=
  productFull w I (productAverage w tail f)

variable (hsum : ∀ i, ∑ a, w i a = 1) (tail I : Finset ι)
include hsum

section
variable (S : Finset ι) (f : ProductSample α → ℂ)

lemma productAnova_probe_commute :
    productAnova w Finset.univ S (productProbeProjection w tail I f) =
      productProbeProjection w tail I (productAnova w Finset.univ S f) := by
  unfold productAnova productProbeProjection
  rw [← productFull_average_commute w hsum I (Finset.univ \ S),
    productFull_full_commute w hsum S I,
    productAverage_commute w hsum _ tail,
    productFull_average_commute w hsum S tail]

lemma productAnova_probe_selector :
    productAnova w Finset.univ S (productProbeProjection w tail I f) =
      if I ⊆ S ∧ Disjoint tail S then productAnova w Finset.univ S f else fun _ => 0 := by
  rw [productAnova_probe_commute w hsum tail I S]
  unfold productProbeProjection
  grind [productAverage_anova_eq, productFull_anova_eq, productFull_anova_zero, productAverage_anova_zero, productFull_zero]

end

lemma productProbeProjection_energy (f) :
    productSqNorm w (productProbeProjection w tail I f) =
      ∑ S ∈ (Finset.univ : Finset ι).powerset,
        if I ⊆ S ∧ Disjoint tail S then productSqNorm w (productAnova w Finset.univ S f) else 0 := by
  rw [← productAnova_energy w hsum Finset.univ (productProbeProjection w tail I f)]
  apply Finset.sum_congr rfl
  intro S _
  rw [productAnova_probe_selector w hsum tail I S]
  split_ifs
  · rfl
  · simp [productSqNorm]
