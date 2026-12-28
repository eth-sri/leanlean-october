module

public import Erdos821.S34.Probability
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Nat.Factorization.Defs

@[expose] public noncomputable section

namespace Erdos821.S34Core

theorem count_nat_ofFn (j) (f : Fin j → ℕ) (p) :
    List.count p (List.ofFn f) = ∑ i, if f i = p then 1 else 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ, List.count_cons, ih]
    grind

variable (G : S34.Core.PrimeGroups) (k : Fin G.size → ℕ)

section
variable (z : S34.Core.Tuple G k)

theorem tuple_factorization :
    (S34.Core.product G k z).factorization =
      ∑ g, ∑ i, Finsupp.single (z g i).val 1 := by
  have hrow (g : Fin G.size) : ∏ i, (z g i).val ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (G.prime g _ (z g i).property).ne_zero
  unfold S34.Core.product
  rw [Nat.factorization_prod (fun g _ => hrow g)]
  apply Finset.sum_congr rfl
  intro g _
  rw [Nat.factorization_prod (fun i _ => (G.prime g _ (z g i).property).ne_zero)]
  apply Finset.sum_congr rfl
  intro i _
  exact (G.prime g _ (z g i).property).factorization

theorem group_count_factorization (g) (p) (hp : p ∈ G.primes g) :
    (S34.Core.product G k z).factorization p =
      List.count p (List.ofFn (fun i => (z g i).val)) := by
  rw [tuple_factorization, count_nat_ofFn]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  apply Finset.sum_eq_single g
  · intro h _ hne
    apply Finset.sum_eq_zero
    intro i _
    have hneq : (z h i).val ≠ p := by
      intro heq
      exact Finset.disjoint_left.mp (G.disjoint h g hne) (by grind) hp
    grind
  simp

theorem group_row_perm (w) (g)
    (hprod : S34.Core.product G k z = S34.Core.product G k w) :
    (List.ofFn (fun i => (z g i).val)).Perm (List.ofFn (fun i => (w g i).val)) := by
  apply List.perm_iff_count.mpr
  intro p
  by_cases hp : p ∈ G.primes g
  · rw [← group_count_factorization G k z g p hp,
      ← group_count_factorization G k w g p hp, hprod]
  · have hmem (v : S34.Core.Tuple G k) : p ∉ List.ofFn (fun i => (v g i).val) := by
      grind
    rw [List.count_eq_zero.mpr (hmem z), List.count_eq_zero.mpr (hmem w)]

end

def tupleFiber (n)  := Finset.univ.filter fun z => S34.Core.product G k z = n
