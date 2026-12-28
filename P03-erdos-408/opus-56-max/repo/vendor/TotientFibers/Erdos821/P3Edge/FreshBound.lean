module

public import Erdos821.S2.MemoryEdge

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

lemma fresh_sum_eq {α } [Fintype α] [DecidableEq α] (mu : α → ℝ) (k) :
    ∑ p : Fin k → α, ∏ i, mu (p i) = (∑ a, mu a) ^ k := by
  classical
  have h1 := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset α))
    (fun _ : Fin k => mu)
  have lhs : ∏ _i : Fin k, ∑ _j : α, mu _j = (∑ a, mu a) ^ k := by
    simp
  have rhs : ∑ x ∈ Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset α)), ∏ i, mu (x i)
      = ∑ p : Fin k → α, ∏ i, mu (p i) := by
    rw [Fintype.piFinset_univ]
  -- h1 : ∏ i, ∑ j∈univ, mu j = ∑ x∈piFinset, ...
  -- lhs/rhs convert to match h1 (up to ∑ j∈univ vs ∑ j, which are defeq as both sum over univ)
  grind
