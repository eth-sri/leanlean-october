module

public import VaughtConjecture.Knight.PairedSlotIncoming

@[expose] public section

namespace VaughtConjecture.Knight.PairedSlotProfiles
open Transform Value ExtOrd PairedSlotEncoding SharpWitnessComposition
noncomputable section

variable {X : Type*} [Fintype X]

theorem normalize_short (j : ℕ) (p : X → ExtOrd) (d : X) :
    Short j (PairedSlotEncoding.normalize j p d) := by
  rcases ExtOrd.cases (p d) with hb | ht | ⟨a, ha⟩
  · exact Or.inl (by simp only [PairedSlotEncoding.normalize, hb])
  · exact Or.inr (Or.inl (by simp only [PairedSlotEncoding.normalize, ht]))
  · rw [normalize_ofOrd ha]
    exact Or.inr (Or.inr ⟨_, rfl, by rw [finitePart_mul_add]; exact offset_le j (values p) a⟩)

def sourceCeiling (j : ℕ) (X : Type*) [Fintype X] : ExtOrd :=
  ofOrd (Ordinal.omega0 * (2 * Fintype.card X : ℕ) + j)

theorem normalize_le_ceiling {j : ℕ} {p : X → ExtOrd} (hp : ∀ d, p d ≠ ⊤) (d : X) :
    PairedSlotEncoding.normalize j p d ≤ sourceCeiling j X := by
  rcases ExtOrd.cases (p d) with hb | ht | ⟨a, ha⟩
  · simp only [PairedSlotEncoding.normalize, hb, bot_le]
  · exact (hp d ht).elim
  · have hr := (rank_lt_card (j := j) (mem_values.mpr ⟨d, ha⟩)).trans_le (values_card_le p)
    rw [normalize_ofOrd ha]
    exact ofOrd_le_ofOrd.mpr (add_le_add (by gcongr; unfold block; split_ifs <;> omega)
      (Nat.cast_le.mpr (offset_le j (values p) a)))

end
end VaughtConjecture.Knight.PairedSlotProfiles
