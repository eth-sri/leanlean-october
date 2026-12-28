module

public import Erdos821.S2.CycleCounts
public import Erdos821.S2.CycleSigns

/-! The factorial fibers of the cycle-support map. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2

abbrev CycleChoices {a } (π : Finset (Finset (Fin a))) :=
  (B : π) → {c : Equiv.Perm (Fin a) // c ∈ cyclesOn B.val}

variable {a : ℕ}

section
variable {π : Finset (Finset (Fin a))}

section
variable (τ : CycleChoices π)

lemma cycleChoice_spec (B) : (τ B).val.IsCycle ∧ (τ B).val.support = B.val :=
  (Finset.mem_filter.mp (τ B).property).2

def cycleSelection  := Finset.univ.image (fun B => (τ B).val)

end

lemma cycleSelection_disjoint
    (hπ : BirthCollection π) (τ : CycleChoices π) :
    (cycleSelection τ : Set (Equiv.Perm (Fin a))).Pairwise Equiv.Perm.Disjoint := by
  intro c hc d hd hcd
  obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hd
  apply Equiv.Perm.disjoint_iff_disjoint_support.mpr
  rw [(cycleChoice_spec τ B).2, (cycleChoice_spec τ C).2]
  exact hπ.2 B.property C.property (by grind)

section
variable (hπ : BirthCollection π)

section
variable (τ : CycleChoices π)

def cycleProduct  :=
  (cycleSelection τ).noncommProd id ((cycleSelection_disjoint hπ τ).mono' fun _ _ h => h.commute)

lemma cycleProduct_factors :
    (cycleProduct hπ τ).cycleFactorsFinset = cycleSelection τ := by
  apply Equiv.Perm.cycleFactorsFinset_eq_finset.mpr
  constructor
  · intro c hc
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hc
    exact (cycleChoice_spec τ B).1
  · exact ⟨cycleSelection_disjoint hπ τ, rfl⟩

end

lemma exists_cycleChoices (σ)
    (hσ : cycleBirthBlocks σ = π) : ∃ τ, cycleProduct hπ τ = σ := by
  choose c hc hs using show ∀ B : π, ∃ c : Equiv.Perm (Fin a), c ∈ σ.cycleFactorsFinset ∧ c.support = B.val by
      intro B
      exact Finset.mem_image.mp (show B.val ∈ cycleBirthBlocks σ by grind)
  let τ : CycleChoices π := fun B => ⟨c B, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Equiv.Perm.mem_cycleFactorsFinset_iff.mp (hc B)).1, hs B⟩⟩
  refine ⟨τ, ?_⟩
  apply Equiv.Perm.cycleFactorsFinset_injective
  exact (cycleProduct_factors hπ τ).trans (by
      ext d
      constructor
      · intro hd
        obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hd
        exact hc B
      · intro hd
        let B : π := ⟨d.support, by rw [← hσ]; exact Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩
        exact Finset.mem_image.mpr ⟨B, Finset.mem_univ _, cycleFactors_support_injective σ (hc B) hd (hs B)⟩)

end

end

variable (π : Finset (Finset (Fin a)))

def permutationsWithBlocks  := Finset.univ.filter (fun σ => cycleBirthBlocks σ = π)

/-- The fiber over a block collection has exactly the product of cycle factorials. -/
theorem permutationsWithBlocks_card
    (hπ : BirthCollection π) :
    (permutationsWithBlocks π).card = ∏ B ∈ π, (B.card - 1).factorial := by
  rw [← show Finset.univ.image (cycleProduct hπ) = permutationsWithBlocks π by
      ext σ
      constructor
      · intro h
        obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            unfold cycleBirthBlocks
            rw [cycleProduct_factors]
            ext B
            constructor
            · intro hB
              obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
              obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hc
              simpa only [(cycleChoice_spec τ C).2] using C.property
            · intro hB
              let C : π := ⟨B, hB⟩
              exact Finset.mem_image.mpr ⟨(τ C).val,
                Finset.mem_image.mpr ⟨C, Finset.mem_univ _, rfl⟩, (cycleChoice_spec τ C).2⟩⟩
      · intro h
        obtain ⟨_, hσ⟩ := Finset.mem_filter.mp h
        grind [exists_cycleChoices], Finset.card_image_of_injOn (show Function.Injective (cycleProduct hπ) by
            intro τ τ' h
            funext B
            apply Subtype.ext
            obtain ⟨C, _, hC⟩ := Finset.mem_image.mp (show (τ B).val ∈ cycleSelection τ' by
                rw [← show cycleSelection τ = cycleSelection τ' by grind [cycleProduct_factors]]
                exact Finset.mem_image.mpr ⟨B, Finset.mem_univ _, rfl⟩)
            have hCB : C = B := by
              apply Subtype.ext
              have hs := congrArg Equiv.Perm.support hC
              simpa only [(cycleChoice_spec τ' C).2, (cycleChoice_spec τ B).2] using hs
            grind).injOn, Finset.card_univ]
  calc
    _ = ∏ B : π, (cyclesOn B.val).card := by
      simp only [CycleChoices, Fintype.card_pi, Fintype.card_coe]
    _ = ∏ B : π, (B.val.card - 1).factorial := by
      apply Finset.prod_congr rfl
      intro B _
      exact cyclesOn_card B.val (hπ.1 B.val B.property)
    _ = _ := by
      exact Finset.prod_coe_sort π (fun B => (B.card - 1).factorial)
