module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public noncomputable section

namespace Erdos821.P4Probe
attribute [local instance] Classical.propDecidable
variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype <| α i]

abbrev ProductSample (α : ι → Type*) := ∀ i, α i
def productWeight (w : ∀ i, α i → ℝ) (x : ProductSample α) : ℝ := ∏ i, w i (x i)

def mixCoords (S : Finset ι) (x y : ProductSample α) : ProductSample α :=
  fun i => if i ∈ S then y i else x i

def productAverage (w : ∀ i, α i → ℝ) (S : Finset ι)
    (f : ProductSample α → ℂ) (x : ProductSample α) : ℂ :=
  ∑ y, (productWeight w y : ℂ) * f (mixCoords S x y)

omit [Fintype ι] [(i : ι) → Fintype (α i)] in
lemma mixCoords_involution (S : Finset ι) (x y : ProductSample α) :
    mixCoords S (mixCoords S x y) (mixCoords S y x) = x := by
  funext i
  by_cases hi : i ∈ S <;> simp [mixCoords, hi]

def swapCoords (S : Finset ι) :
    ProductSample α × ProductSample α ≃ ProductSample α × ProductSample α where
  toFun z := (mixCoords S z.1 z.2, mixCoords S z.2 z.1)
  invFun z := (mixCoords S z.1 z.2, mixCoords S z.2 z.1)
  left_inv z := by ext <;> simp only [mixCoords_involution]
  right_inv z := by ext <;> simp only [mixCoords_involution]

section
variable (w : ∀ i, α i → ℝ)

omit [(i : ι) → Fintype (α i)] in
lemma productWeight_swap (S : Finset ι)
    (x y : ProductSample α) :
    productWeight w (mixCoords S x y) * productWeight w (mixCoords S y x) =
      productWeight w x * productWeight w y := by
  unfold productWeight
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [mixCoords, hi, mul_comm]

lemma productWeight_total (hsum : ∀ i, ∑ a, w i a = 1) :
    ∑ x : ProductSample α, productWeight w x = 1 := by
  trans ∏ i, ∑ a : α i, w i a
  · exact Fintype.prod_sum w |>.symm
  · simp only [hsum, Finset.prod_const_one]

end

omit [Fintype ι] [(i : ι) → Fintype (α i)] in
lemma mixCoords_union (A B : Finset ι) (x y z : ProductSample α) :
    mixCoords B (mixCoords A x y) z = mixCoords (A ∪ B) x (mixCoords B y z) := by
  funext i
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [mixCoords, ha, hb]

section
variable (w : ∀ i, α i → ℝ)

lemma productAverage_union (hsum : ∀ i, ∑ a, w i a = 1)
    (A B : Finset ι) (f : ProductSample α → ℂ) (x : ProductSample α) :
    productAverage w A (productAverage w B f) x = productAverage w (A ∪ B) f x := by
  have htotal : ∑ y : ProductSample α, (productWeight w y : ℂ) = 1 := by
    exact_mod_cast productWeight_total w hsum
  let H : ProductSample α × ProductSample α → ℂ := fun z =>
    (productWeight w z.1 : ℂ) * (productWeight w z.2 : ℂ) * f (mixCoords (A ∪ B) x z.1)
  have heq : (∑ y : ProductSample α, ∑ z : ProductSample α,
      (productWeight w y : ℂ) * (productWeight w z : ℂ) *
        f (mixCoords B (mixCoords A x y) z)) = ∑ z, H z := by
    rw [← Fintype.sum_prod_type fun z : ProductSample α × ProductSample α =>
      (productWeight w z.1 : ℂ) * (productWeight w z.2 : ℂ) *
        f (mixCoords B (mixCoords A x z.1) z.2)]
    apply Fintype.sum_equiv <| swapCoords B
    intro z
    dsimp [H, swapCoords]
    rw [mixCoords_union]
    have hw : (productWeight w <| mixCoords B z.1 z.2 : ℂ) *
        (productWeight w <| mixCoords B z.2 z.1 : ℂ) =
        (productWeight w z.1 : ℂ) * (productWeight w z.2 : ℂ) := by
      exact_mod_cast productWeight_swap w B z.1 z.2
    rw [hw]
  unfold productAverage
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [heq, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  calc
    _ =
      (productWeight w y : ℂ) * f (mixCoords (A ∪ B) x y) *
        ∑ z : ProductSample α, (productWeight w z : ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = _ := by rw [htotal, mul_one]

lemma productAverage_duality (S : Finset ι)
    (f g : ProductSample α → ℂ) :
    (∑ x, (productWeight w x : ℂ) * star (f x) * productAverage w S g x) =
      ∑ x, (productWeight w x : ℂ) * star (productAverage w S f x) * g x := by
  let R : ProductSample α × ProductSample α → ℂ := fun z =>
    (productWeight w z.1 : ℂ) * (productWeight w z.2 : ℂ) *
      star (f <| mixCoords S z.1 z.2) * g z.1
  have heq : (∑ x : ProductSample α, ∑ y : ProductSample α,
      (productWeight w x : ℂ) * (productWeight w y : ℂ) *
        star (f x) * g (mixCoords S x y)) = ∑ z, R z := by
    rw [← Fintype.sum_prod_type fun z : ProductSample α × ProductSample α =>
      (productWeight w z.1 : ℂ) * (productWeight w z.2 : ℂ) *
        star (f z.1) * g (mixCoords S z.1 z.2)]
    apply Fintype.sum_equiv <| swapCoords S
    intro z
    dsimp [R, swapCoords]
    rw [mixCoords_involution]
    have hw : (productWeight w <| mixCoords S z.1 z.2 : ℂ) *
        (productWeight w <| mixCoords S z.2 z.1 : ℂ) =
        (productWeight w z.1 : ℂ) * (productWeight w z.2 : ℂ) := by
      exact_mod_cast productWeight_swap w S z.1 z.2
    rw [hw]
  unfold productAverage
  simp_rw [Finset.mul_sum]
  have hleft : (∑ x : ProductSample α, ∑ y : ProductSample α,
      (productWeight w x : ℂ) * star (f x) *
        ((productWeight w y : ℂ) * g (mixCoords S x y))) =
      ∑ x : ProductSample α, ∑ y : ProductSample α,
        (productWeight w x : ℂ) * (productWeight w y : ℂ) *
          star (f x) * g (mixCoords S x y) := by
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [hleft, heq, Fintype.sum_prod_type]
  simp only [R, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

def productPair (f g : ProductSample α → ℂ) : ℂ :=
  ∑ x, (productWeight w x : ℂ) * star (f x) * g x

section
variable (f : ProductSample α → ℂ)

def productSqNorm : ℝ :=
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
    neg_mul, sub_neg_eq_add, Complex.normSq_apply] using Complex.normSq_eq_norm_sq <| f x

end

lemma productPair_sub_sub (f g : ProductSample α → ℂ) :
    productPair w (fun x => f x - g x) (fun x => f x - g x) =
      productPair w f f - productPair w f g - productPair w g f + productPair w g g := by
  unfold productPair
  simp only [star_sub, mul_sub, sub_mul, Finset.sum_sub_distrib]
  ring

section
variable (hsum : ∀ i, ∑ a, w i a = 1) (S : Finset ι) (f : ProductSample α → ℂ)
include hsum

lemma productAverage_idempotent :
    productAverage w S (productAverage w S f) = productAverage w S f := by
  funext x
  simpa using productAverage_union w hsum S S f x

lemma productAverage_pair_self :
    productPair w f (productAverage w S f) =
      productPair w (productAverage w S f) (productAverage w S f) := by
  have h := productAverage_duality w S f <| productAverage w S f
  rw [productAverage_idempotent w hsum S f] at h
  exact h

lemma productAverage_energy_split :
    productSqNorm w (fun x => f x - productAverage w S f x) +
        productSqNorm w (productAverage w S f) = productSqNorm w f := by
  have hfg := productAverage_pair_self w hsum S f
  have hgf : productPair w (productAverage w S f) f =
      productPair w (productAverage w S f) (productAverage w S f) := productAverage_duality w S f f |>.symm.trans hfg
  have h := productPair_sub_sub w f <| productAverage w S f
  rw [hfg, hgf] at h
  have hre := congrArg Complex.re h
  simp only [productPair_self_re, Complex.sub_re, Complex.add_re] at hre
  linarith

end

variable (hw : ∀ i a, 0 ≤ w i a)
include hw

lemma productSqNorm_nonneg
    (f : ProductSample α → ℂ) : 0 ≤ productSqNorm w f := by
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg _ <| sq_nonneg _
  exact Finset.prod_nonneg fun i _ => hw i <| x i

lemma productAverage_sqNorm_le
    (hsum : ∀ i, ∑ a, w i a = 1) (S : Finset ι) (f : ProductSample α → ℂ) :
    productSqNorm w (productAverage w S f) ≤ productSqNorm w f := by
  have he := productAverage_energy_split w hsum S f
  have hn := productSqNorm_nonneg w hw fun x => f x - productAverage w S f x
  linarith

end

abbrev PartialSample (S : Finset ι) (α : ι → Type*) := ∀ i : {i // i ∈ S}, α i.val

section
variable (w : ∀ i, α i → ℝ)

def partialProductWeight (S : Finset ι)
    (a : PartialSample S α) : ℝ := ∏ i, w i.val (a i)

omit [(i : ι) → Fintype (α i)] in
lemma productWeight_split (S : Finset ι) (y : ProductSample α) :
    productWeight w y = partialProductWeight w S (fun i => y i.val) *
      productWeight (fun i : {i // i ∉ S} => w i.val) (fun i => y i.val) := by
  convert (Fintype.prod_subtype_mul_prod_subtype (· ∈ S)
    fun i => w i <| y i).symm using 1 <;> congr! 2
  unfold partialProductWeight
  congr!

lemma productAverage_empty (hsum : ∀ i, ∑ a, w i a = 1)
    (f : ProductSample α → ℂ) : productAverage w ∅ f = f := by
  funext x
  have ht : ∑ y : ProductSample α, (productWeight w y : ℂ) = 1 := by
    exact_mod_cast productWeight_total w hsum
  have hm (y : ProductSample α) : mixCoords (∅ : Finset ι) x y = x := by
    funext i
    simp [mixCoords]
  simp only [productAverage, hm]
  rw [← Finset.sum_mul, ht, one_mul]

end

lemma productAverage_sum {β : Type*} (w : ∀ i, α i → ℝ) (S : Finset ι)
    (V : Finset β) (c : β → ℂ) (f : β → ProductSample α → ℂ) (x : ProductSample α) :
    productAverage w S (∑ v ∈ V, c v * f v ·) x =
      ∑ v ∈ V, c v * productAverage w S (f v) x := by
  unfold productAverage
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro y _
  ring

section
variable (w : ∀ i, α i → ℝ)

def productFull (I : Finset ι)
    (f : ProductSample α → ℂ) (x : ProductSample α) : ℂ :=
  ∑ U ∈ I.powerset, (-1 : ℂ) ^ U.card * productAverage w U f x

section
variable (hsum : ∀ i, ∑ a, w i a = 1)
include hsum

lemma productFull_empty (f : ProductSample α → ℂ) : productFull w ∅ f = f := by
  funext x
  simp only [productFull, Finset.powerset_empty, Finset.sum_singleton,
    Finset.card_empty, pow_zero, one_mul, productAverage_empty w hsum f]

lemma productFull_insert
    (I : Finset ι) (i : ι) (hi : i ∉ I) (f : ProductSample α → ℂ) :
    productFull w (insert i I) f =
      fun x => productFull w I f x - productAverage w {i} (productFull w I f) x := by
  funext x
  unfold productFull
  rw [Finset.sum_powerset_insert hi, productAverage_sum]
  have ht : (∑ U ∈ I.powerset, (-1 : ℂ) ^ (insert i U).card *
      productAverage w (insert i U) f x) =
      -(∑ U ∈ I.powerset, (-1 : ℂ) ^ U.card *
        productAverage w {i} (productAverage w U f) x) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro U hU
    rw [Finset.card_insert_of_notMem fun h => hi <| Finset.mem_powerset.mp hU h,
      productAverage_union w hsum {i} U, Finset.singleton_union, pow_succ]
    ring
  rw [ht]
  ring

lemma productFull_average_commute (I S : Finset ι) (f : ProductSample α → ℂ) :
    productFull w I (productAverage w S f) = productAverage w S (productFull w I f) := by
  funext x
  unfold productFull
  rw [productAverage_sum]
  apply Finset.sum_congr rfl
  intro U _
  rw [productAverage_union w hsum U S, productAverage_union w hsum S U,
    Finset.union_comm]

end

lemma productAverage_sub (S : Finset ι)
    (f g : ProductSample α → ℂ) :
    productAverage w S (fun x => f x - g x) =
      fun x => productAverage w S f x - productAverage w S g x := by
  funext x
  simp only [productAverage, mul_sub, Finset.sum_sub_distrib]

lemma productAverage_zero (S : Finset ι) :
    productAverage w S (fun _ : ProductSample α => 0) = (fun _ => 0) := by
  funext x
  simp [productAverage]

section
variable (hsum : ∀ i, ∑ a, w i a = 1)
include hsum

lemma productFull_mean_zero
    (I : Finset ι) (i : ι) (hi : i ∈ I) (f : ProductSample α → ℂ) :
    productAverage w {i} (productFull w I f) = (fun _ => 0) := by
  rw [← Finset.insert_erase hi, productFull_insert w hsum (I.erase i) i <| by simp,
    productAverage_sub, productAverage_idempotent w hsum {i}]
  funext x
  simp

lemma productFull_average_subset_zero (I U : Finset ι) (hU : U ⊆ I)
    (hn : U.Nonempty) (f : ProductSample α → ℂ) :
    productAverage w U (productFull w I f) = (fun _ => 0) := by
  obtain ⟨i, hi⟩ := hn
  have h : productAverage w U (productAverage w {i} <| productFull w I f) =
      productAverage w U (productFull w I f) := by
    funext x
    rw [productAverage_union w hsum U {i}, show U ∪ {i} = U by
      apply Finset.union_eq_left.mpr
      simpa only [Finset.singleton_subset_iff] using hi]
  rw [productFull_mean_zero w hsum I i <| hU hi, productAverage_zero] at h
  exact h.symm

lemma productFull_idempotent (I : Finset ι) (f : ProductSample α → ℂ) :
    productFull w I (productFull w I f) = productFull w I f := by
  funext x
  change (∑ U ∈ I.powerset, (-1 : ℂ) ^ U.card *
    productAverage w U (productFull w I f) x) = _
  rw [Finset.sum_eq_single ∅]
  · simp only [Finset.card_empty, pow_zero, one_mul, productAverage_empty w hsum]
  · intro U hU hne
    rw [productFull_average_subset_zero w hsum I U (Finset.mem_powerset.mp hU)
      <| Finset.nonempty_iff_ne_empty.mpr hne, mul_zero]
  · simp

end

lemma productFull_duality (I : Finset ι)
    (f g : ProductSample α → ℂ) :
    productPair w f (productFull w I g) = productPair w (productFull w I f) g := by
  unfold productPair productFull
  simp only [star_sum, star_mul, star_pow, star_neg, star_one]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := I.powerset),
    Finset.sum_comm (s := Finset.univ) (t := I.powerset)]
  apply Finset.sum_congr rfl
  intro U _
  have h := productAverage_duality w U f g
  have hleft : (∑ x : ProductSample α,
      (productWeight w x : ℂ) * star (f x) *
        ((-1 : ℂ) ^ U.card * productAverage w U g x)) =
      (-1 : ℂ) ^ U.card *
        ∑ x, (productWeight w x : ℂ) * star (f x) * productAverage w U g x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hright : (∑ x : ProductSample α,
      (productWeight w x : ℂ) *
        (star (productAverage w U f x) * (-1 : ℂ) ^ U.card) * g x) =
      (-1 : ℂ) ^ U.card *
        ∑ x, (productWeight w x : ℂ) * star (productAverage w U f x) * g x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hleft, hright, h]

section
variable (hsum : ∀ i, ∑ a, w i a = 1) (I : Finset ι) (f : ProductSample α → ℂ)
include hsum

lemma productFull_pair_self :
    productPair w f (productFull w I f) =
      productPair w (productFull w I f) (productFull w I f) := by
  have h := productFull_duality w I f <| productFull w I f
  rw [productFull_idempotent w hsum I f] at h
  exact h

lemma productFull_energy_split :
    productSqNorm w (fun x => f x - productFull w I f x) +
        productSqNorm w (productFull w I f) = productSqNorm w f := by
  have hfg := productFull_pair_self w hsum I f
  have h := productPair_sub_sub w f <| productFull w I f
  rw [hfg, productFull_duality w I f f |>.symm.trans hfg] at h
  have hre := congrArg Complex.re h
  simp only [productPair_self_re, Complex.sub_re, Complex.add_re] at hre
  linarith

end

lemma productFull_complement_sqNorm_le (hw : ∀ i a, 0 ≤ w i a)
    (hsum : ∀ i, ∑ a, w i a = 1) (I : Finset ι) (f : ProductSample α → ℂ) :
    productSqNorm w (fun x => f x - productFull w I f x) ≤ productSqNorm w f := by
  have he := productFull_energy_split w hsum I f
  have hn := productSqNorm_nonneg w hw <| productFull w I f
  linarith

def productAnova (I S : Finset ι)
    (f : ProductSample α → ℂ) : ProductSample α → ℂ :=
  productFull w S <| productAverage w (I \ S) f

section
variable (hsum : ∀ i, ∑ a, w i a = 1)
include hsum

lemma productAnova_empty
    (f : ProductSample α → ℂ) : productAnova w ∅ ∅ f = f := by
  rw [productAnova, Finset.sdiff_empty, productAverage_empty w hsum,
    productFull_empty w hsum]

section
variable (I S : Finset ι) (i : ι) (hi : i ∉ I) (hS : S ⊆ I) (f : ProductSample α → ℂ)
include hi hS

lemma productAnova_insert_unselected :
    productAnova w (insert i I) S f = productAverage w {i} (productAnova w I S f) := by
  have hiS := fun h => hi <| hS h
  have hdiff : insert i I \ S = {i} ∪ (I \ S) := by
    ext j
    by_cases hj : j = i
    · grind
    · simp [hj]
  have havg : productAverage w (insert i I \ S) f =
      productAverage w {i} (productAverage w (I \ S) f) := by
    funext x
    rw [productAverage_union w hsum {i} (I \ S), hdiff]
  unfold productAnova
  rw [havg, productFull_average_commute w hsum S {i}]

lemma productAnova_insert_selected :
    productAnova w (insert i I) (insert i S) f =
      fun x => productAnova w I S f x - productAverage w {i} (productAnova w I S f) x := by
  have hiS := fun h => hi <| hS h
  have hdiff : insert i I \ insert i S = I \ S := by
    ext j
    by_cases hj : j = i
    · grind
    · simp [hj]
  unfold productAnova
  rw [hdiff, productFull_insert w hsum S i hiS]

end

lemma productAnova_energy (I : Finset ι) (f : ProductSample α → ℂ) :
    (∑ S ∈ I.powerset, productSqNorm w (productAnova w I S f)) = productSqNorm w f := by
  induction I using Finset.induction_on with
  | empty =>
      simp only [Finset.powerset_empty, Finset.sum_singleton, productAnova_empty w hsum]
  | @insert i I hi hI =>
      rw [Finset.sum_powerset_insert hi, ← Finset.sum_add_distrib]
      trans ∑ S ∈ I.powerset, productSqNorm w (productAnova w I S f)
      · apply Finset.sum_congr rfl
        intro S hS
        rw [productAnova_insert_unselected w hsum I S i hi <| Finset.mem_powerset.mp hS,
          productAnova_insert_selected w hsum I S i hi <| Finset.mem_powerset.mp hS]
        have he := productAverage_energy_split w hsum {i} <| productAnova w I S f
        linarith
      · exact hI

variable (I S : Finset ι) (i : ι)

lemma productAnova_mean_zero (hi : i ∈ S) (f : ProductSample α → ℂ) :
    productAverage w {i} (productAnova w I S f) = (fun _ => 0) :=
  productFull_mean_zero w hsum S i hi _

lemma productAnova_independent
    (hi : i ∈ I) (hiS : i ∉ S) (f : ProductSample α → ℂ) :
    productAverage w {i} (productAnova w I S f) = productAnova w I S f := by
  have hu : {i} ∪ (I \ S) = I \ S := by
    apply Finset.union_eq_right.mpr
    simpa only [Finset.singleton_subset_iff] using (Finset.mem_sdiff.mpr ⟨hi, hiS⟩)
  unfold productAnova
  rw [← productFull_average_commute w hsum S {i}]
  congr 1
  funext x
  rw [productAverage_union w hsum {i} (I \ S), hu]

end

lemma productFull_zero (I : Finset ι) :
    productFull w I (fun _ : ProductSample α => 0) = (fun _ => 0) := by
  funext x
  simp [productFull, productAverage]

variable (hsum : ∀ i, ∑ a, w i a = 1)
include hsum

section
variable (I S : Finset ι)

lemma productFull_anova_eq (hIS : I ⊆ S) (f : ProductSample α → ℂ) :
    productFull w I (productAnova w Finset.univ S f) = productAnova w Finset.univ S f := by
  induction I using Finset.induction_on with
  | empty => exact productFull_empty w hsum _
  | @insert i I hi hI =>
      have hiS := hIS <| Finset.mem_insert_self _ _
      rw [productFull_insert w hsum I i hi, hI fun j hj => hIS <| Finset.mem_insert_of_mem hj,
        productAnova_mean_zero w hsum Finset.univ S i hiS]
      funext x
      simp

lemma productFull_anova_zero (hIS : ¬I ⊆ S) (f : ProductSample α → ℂ) :
    productFull w I (productAnova w Finset.univ S f) = (fun _ => 0) := by
  obtain ⟨i, hiI, hiS⟩ := Finset.not_subset.mp hIS
  calc
    _ = _ := by
      rw [productAnova_independent w hsum Finset.univ S i (Finset.mem_univ _) hiS]
    _ = _ := Eq.trans (productFull_average_commute w hsum I {i} _) <| productFull_mean_zero w hsum I i hiI _

end

variable (A S : Finset ι)

lemma productAverage_anova_eq (hAS : Disjoint A S) (f : ProductSample α → ℂ) :
    productAverage w A (productAnova w Finset.univ S f) = productAnova w Finset.univ S f := by
  induction A using Finset.induction_on with
  | empty => exact productAverage_empty w hsum _
  | @insert i A hi hA =>
      have hiS := Finset.disjoint_left.mp hAS
        <| Finset.mem_insert_self _ _
      have hAS' := hAS.mono_left <| Finset.subset_insert _ _
      rw [show productAverage w (insert i A) (productAnova w Finset.univ S f) =
          productAverage w {i} (productAverage w A <| productAnova w Finset.univ S f) by
        funext x
        rw [productAverage_union w hsum {i} A, Finset.singleton_union], hA hAS']
      exact productAnova_independent w hsum Finset.univ S i (Finset.mem_univ _) hiS f

lemma productAverage_anova_zero (hAS : ¬Disjoint A S) (f : ProductSample α → ℂ) :
    productAverage w A (productAnova w Finset.univ S f) = (fun _ => 0) := by
  obtain ⟨i, hiA, hiS⟩ := Finset.not_disjoint_iff.mp hAS
  have havg : productAverage w A (productAverage w {i} <| productAnova w Finset.univ S f) =
      productAverage w A (productAnova w Finset.univ S f) := by
    funext x
    rw [productAverage_union w hsum A {i}, show A ∪ {i} = A by
      apply Finset.union_eq_left.mpr
      simpa only [Finset.singleton_subset_iff] using hiA]
  rw [productAnova_mean_zero w hsum Finset.univ S i hiS, productAverage_zero] at havg
  exact havg.symm

end

lemma productFull_sum {β : Type*} (w : ∀ i, α i → ℝ) (I : Finset ι)
    (V : Finset β) (c : β → ℂ) (f : β → ProductSample α → ℂ) (x : ProductSample α) :
    productFull w I (∑ v ∈ V, c v * f v ·) x =
      ∑ v ∈ V, c v * productFull w I (f v) x := by
  unfold productFull
  simp_rw [productAverage_sum, Finset.mul_sum]
  rw [Finset.sum_comm (s := I.powerset) (t := V)]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro U _
  ring

variable (w : ∀ i, α i → ℝ)

section
variable (hsum : ∀ i, ∑ a, w i a = 1) (I S : Finset ι) (f : ProductSample α → ℂ)
include hsum

lemma productFull_full_commute :
    productFull w I (productFull w S f) = productFull w S (productFull w I f) := by
  funext x
  change productFull w I
    (∑ U ∈ S.powerset, (-1 : ℂ) ^ U.card * productAverage w U f ·) x = _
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

def productProbeProjection (tail I : Finset ι)
    (f : ProductSample α → ℂ) : ProductSample α → ℂ :=
  productFull w I <| productAverage w tail f

variable (hsum : ∀ i, ∑ a, w i a = 1)
include hsum

section
variable (tail I S : Finset ι) (f : ProductSample α → ℂ)

lemma productAnova_probe_commute :
    productAnova w Finset.univ S (productProbeProjection w tail I f) =
      productProbeProjection w tail I (productAnova w Finset.univ S f) := by
  unfold productAnova productProbeProjection
  rw [← productFull_average_commute w hsum I (Finset.univ \ S),
    productFull_full_commute w hsum S I,
    productAverage_commute w hsum (Finset.univ \ S) tail,
    productFull_average_commute w hsum S tail]

lemma productAnova_probe_selector :
    productAnova w Finset.univ S (productProbeProjection w tail I f) =
      if I ⊆ S ∧ Disjoint tail S then productAnova w Finset.univ S f else (fun _ => 0) := by
  rw [productAnova_probe_commute w hsum tail I S]
  unfold productProbeProjection
  by_cases ht : Disjoint tail S
  · rw [productAverage_anova_eq w hsum tail S ht]
    by_cases hI : I ⊆ S
    · rw [productFull_anova_eq w hsum I S hI]
      simp [hI, ht]
    · rw [productFull_anova_zero w hsum I S hI]
      simp [hI]
  · rw [productAverage_anova_zero w hsum tail S ht, productFull_zero]
    simp [ht]

end

lemma productProbeProjection_energy (tail I : Finset ι) (f : ProductSample α → ℂ) :
    productSqNorm w (productProbeProjection w tail I f) =
      ∑ S ∈ (Finset.univ : Finset ι).powerset,
        if I ⊆ S ∧ Disjoint tail S then productSqNorm w <| productAnova w Finset.univ S f else 0 := by
  rw [← productAnova_energy w hsum Finset.univ <| productProbeProjection w tail I f]
  apply Finset.sum_congr rfl
  intro S _
  rw [productAnova_probe_selector w hsum tail I S]
  split_ifs
  · rfl
  · simp [productSqNorm]

end Erdos821.P4Probe
