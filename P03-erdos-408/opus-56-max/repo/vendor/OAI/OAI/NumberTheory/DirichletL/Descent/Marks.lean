module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

variable {σ ι : Type*} [DecidableEq σ] [DecidableEq ι]

def primeSlot (L) (a : ι → ℂ) (A : Finset ι)  :=
  ∑ p ∈ L, if p ∈ A then a p else 0

def primeMark (I) (L : σ → Finset ι) (a : σ → ι → ℂ)
    (A)  := ∏ i ∈ I, primeSlot (L i) (a i) A

omit [DecidableEq σ] in
@[simp] theorem primeMark_empty (L : σ → Finset ι) (a : σ → ι → ℂ)
    (A : Finset ι) : primeMark ∅ L a A = 1 := by
  simp [primeMark]

theorem primeMark_eq_tuple_sum (I : Finset σ) (L : σ → Finset ι)
    (a) (A) :
    primeMark I L a A = ∑ p ∈ I.pi L,
      ∏ i ∈ I.attach, if p i.1 i.2 ∈ A then a i.1 (p i.1 i.2) else 0 := Finset.prod_sum I L (fun i p => if p ∈ A then a i p else 0)

theorem primeSlot_priority (L A B : Finset ι) (a) :
    primeSlot L a (A ∪ B) = primeSlot L a A + primeSlot L a (B \ A) := by
  unfold primeSlot
  rw [← Finset.sum_add_distrib]
  grind

variable (I : Finset σ) (L : σ → Finset ι) (a : σ → ι → ℂ) (A : Finset ι)

section
variable (B : Finset ι)

theorem primeMark_priority :
    primeMark I L a (A ∪ B) =
      ∑ J ∈ I.powerset, primeMark J L a A * primeMark (I \ J) L a (B \ A) := by
  unfold primeMark
  simp_rw [primeSlot_priority]
  exact Finset.prod_add _ _ I

omit [DecidableEq σ] in
theorem primeMark_residual_lists :
    primeMark I L a (B \ A) = primeMark I (fun i => L i \ A) a B := by
  unfold primeMark
  apply Finset.prod_congr rfl
  intro i hi
  simp only [primeSlot, Finset.sum_ite_mem]
  congr 1
  grind

end

omit [DecidableEq σ] in
theorem primeMark_norm_le_divisor_count
    (hL : (I : Set σ).PairwiseDisjoint L)
    (ha : ∀ i ∈ I, ∀ p ∈ L i, ‖a i p‖ ≤ 1) :
    ‖primeMark I L a A‖ ≤ 2 ^ A.card := by
  calc
    _ = _ := by
      exact norm_prod _ _
    _ ≤ ∏ i ∈ I, ((L i ∩ A).card : ℝ) := by
      exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
        (fun i hi => by
            simp only [primeSlot, Finset.sum_ite_mem]
            apply (norm_sum_le _ _).trans
            calc
              _ ≤ _ :=
                Finset.sum_le_sum fun p hp => (ha i hi) p (Finset.mem_inter.mp hp).1
              _ = _ := by simp)
    _ ≤ _ := by
      apply Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _)
      intro i hi
      exact_mod_cast Nat.le_of_lt (L i ∩ A).card.lt_two_pow_self
    _ = _ :=
      Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by
        rw [← Finset.card_biUnion (by
            intro i hi j hj hij
            exact (hL hi hj hij).mono Finset.inter_subset_left Finset.inter_subset_left)]
        apply Finset.card_le_card
        simp)
