module

public import Erdos821.S2.CycleSigns
public import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-! A rank-r permutation is encoded by r pairs of transposed addresses. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2

section
variable {α : Type*}

lemma adjacent_swaps_product [DecidableEq α] (l : List α) :
    ((l.zip l.tail).map (fun p => Equiv.swap p.1 p.2)).prod = l.formPerm := by
  have hz (l₁ l₂ : List α) :
      (l₁.zip l₂).map (fun p => Equiv.swap p.1 p.2) = List.zipWith Equiv.swap l₁ l₂ := by
    induction l₁ generalizing l₂ with
    | nil => simp
    | cons x xs ih =>
      cases l₂ with
      | nil => simp
      | cons y ys => simp [ih]
  exact congrArg List.prod (hz l l.tail)

lemma adjacent_pairs_length (l : List α) :
    (l.zip l.tail).length = l.length - 1 := by
  simp

end

section
variable {a : ℕ} (σ : Equiv.Perm (Fin a))

lemma cycleRank_sum :
    birthRank (cycleBirthBlocks σ) =
      ∑ c ∈ σ.cycleFactorsFinset, (c.support.card - 1) := by
  unfold birthRank cycleBirthBlocks
  rw [Finset.sum_image (cycleFactors_support_injective σ)]

/-- A cycle contributes one swap pair for every address except its anchor. -/
theorem exists_rank_swap_pairs :
    ∃ l : List (Fin a × Fin a),
      l.length = birthRank (cycleBirthBlocks σ) ∧
      (l.map (fun p => Equiv.swap p.1 p.2)).prod = σ := by
  induction σ using Equiv.Perm.cycle_induction_on with
  | base_one =>
    refine ⟨[], ?_, rfl⟩
    simp [birthRank, cycleBirthBlocks]
  | base_cycles σ hσ =>
    have hcy := hσ
    obtain ⟨x, hx, _⟩ := hσ
    refine ⟨(σ.toList x).zip (σ.toList x).tail, ?_, ?_⟩
    · rw [adjacent_pairs_length, Equiv.Perm.length_toList, hcy.cycleOf_eq hx]
      simp [birthRank, cycleBirthBlocks, hcy.cycleFactorsFinset_eq_singleton]
    · rw [adjacent_swaps_product, Equiv.Perm.formPerm_toList, hcy.cycleOf_eq hx]
  | induction_disjoint σ τ hd _ ihσ ihτ =>
    obtain ⟨l, hl, hp⟩ := ihσ
    obtain ⟨l', hl', hp'⟩ := ihτ
    refine ⟨l ++ l', ?_, ?_⟩
    · simp only [List.length_append, hl, hl', show birthRank (cycleBirthBlocks (σ * τ)) = birthRank (cycleBirthBlocks σ) + birthRank (cycleBirthBlocks τ) by
        rw [cycleRank_sum, hd.cycleFactorsFinset_mul_eq_union,
          Finset.sum_union hd.disjoint_cycleFactorsFinset, ← cycleRank_sum, ← cycleRank_sum]]
    grind

end

def rankPermutations (a r : ℕ) : Finset (Equiv.Perm (Fin a)) :=
  Finset.univ.filter (fun σ => birthRank (cycleBirthBlocks σ) = r)

variable {a r : ℕ} (σ : rankPermutations a r)

def rankSwapList  :=
  Classical.choose (exists_rank_swap_pairs σ.val)

lemma rankSwapList_properties :
    (rankSwapList σ).length = r ∧
      ((rankSwapList σ).map (fun p => Equiv.swap p.1 p.2)).prod = σ.val := by
  have hp := Classical.choose_spec (exists_rank_swap_pairs σ.val)
  exact ⟨hp.1.trans (Finset.mem_filter.mp σ.property).2, hp.2⟩

def swapPairCode : Fin r → Fin a × Fin a :=
  fun i => (rankSwapList σ).get ⟨i.val, by rw [(rankSwapList_properties σ).1]; exact i.isLt⟩
