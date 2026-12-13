module

public import ThreeSumApsp.Sec3.Theorem17.Instances
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

namespace ThreeSumApsp

theorem TriangleInstance.card_le_F_of_distinct_scans {n p : ℕ} (T : TriangleInstance ℤ n)
    {σ : Type*} (s : Finset σ) (contains : σ → Fin n × Fin n × Fin n → Prop)
    (hfalse : ∀ x ∈ s, ∃ t, contains x t ∧ T.IsFalsePositive p t)
    (hdistinct : ∀ t, ∀ x ∈ s, ∀ y ∈ s, contains x t → contains y t → x = y) :
    s.card ≤ T.F p := by
  classical
  refine Finset.card_le_card_of_forall_subsingleton contains
    (fun x hx => let ⟨t, ht, hf⟩ := hfalse x hx; ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, ht⟩)
    fun t _ x hx y hy => hdistinct t x hx.1 y hy.1 hx.2 hy.2

end ThreeSumApsp
