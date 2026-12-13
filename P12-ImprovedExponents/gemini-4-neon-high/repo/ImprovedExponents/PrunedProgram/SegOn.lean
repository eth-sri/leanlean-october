module

public import ThreeSumApsp.Programs.Sec2.Theorem5.Contracts

@[expose] public section

namespace Light

open ThreeSumApsp ThreeSumApsp.Spec Finset

variable {L m : ℕ} {μ μ' : ℕ → ℤ} {a : ℕ} {enc : Leaf L → ℤ}

def SegOn (m : ℕ) (μ : ℕ → ℤ) (a : ℕ) (enc : Leaf L → ℤ) : Prop :=
  ∀ τ : Leaf L, (P0Levels τ).card ≤ m → μ (a + codeT τ) = enc τ

theorem SegOn.get (h : SegOn m μ a enc) {τ : Leaf L} (hτ : (P0Levels τ).card ≤ m) :
    μ (a + codeT τ) = enc τ := h τ hτ

theorem SegOn.congr (h : SegOn m μ a enc) (he : ∀ i < 10 ^ L, μ' (a + i) = μ (a + i)) :
    SegOn m μ' a enc := fun τ hτ => by rw [he _ (codeT_lt τ), h τ hτ]

theorem SegOn.keep (h : SegOn m μ a enc) (hs : SameOn (Inside a (10 ^ L)) μ μ' := by light_keep) :
    SegOn m μ' a enc :=
  h.congr fun i hi => hs _ ⟨by omega, by omega⟩

theorem card_P0Levels_le_of_contributes {η : OutStr L} {τ : Leaf L} (h : τ.Contributes η) :
    (P0Levels τ).card ≤ (innerSetO η).card := by
  refine card_le_card fun ℓ hℓ => ?_
  rw [P0Levels, mem_filter] at hℓ; rw [innerSetO, mem_filter]
  refine ⟨mem_univ _, ((Term.contributes_iff _ _).1 (h ℓ)).elim id fun hpriv => ?_⟩
  rw [hℓ.2] at hpriv; cases hz : η ℓ with
  | z i j => rw [hz] at hpriv; exact absurd hpriv (by simp [OutVar.privateTerm])
  | z0 => trivial

end Light
