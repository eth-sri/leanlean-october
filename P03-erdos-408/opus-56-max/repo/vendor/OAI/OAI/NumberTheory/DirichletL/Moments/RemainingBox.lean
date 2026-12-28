module

public import OAI.NumberTheory.DirichletL.Moments.CommonProfile

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentRemainingBox

open CenteredMomentCommonProfile CenteredMomentAddedZeroUniform

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [Fintype ι]

variable (B : Tuple ι)

section
variable (v : Tuple (liveIndices B))

def restoreTuple : Tuple ι :=
  Sum.elim (fun i => if h : i∈liveIndices B then v (Sum.inl ⟨i,h⟩) else 1)
    (fun j => v (Sum.inr j))

@[simp] theorem remaining_restore :
    remainingTuple B (restoreTuple B v)=v := by
  funext i
  rcases i with i|j
  · simp [remainingTuple,restoreTuple]
  · rfl

end

theorem restore_remaining (u)
    (hf : ∀ i,B (Sum.inl i)≠1 → u (Sum.inl i)=1) :
    restoreTuple B (remainingTuple B u)=u := by
  funext i
  rcases i with i|j
  · simp only [restoreTuple,Sum.elim_inl]
    split_ifs with hi
    · rfl
    · exact (hf i (by simpa [liveIndices] using hi)).symm
  · rfl

variable (S : (ι ⊕ Fin 2) → Finset (Ideal O))

def remainingSets :
    liveIndices B ⊕ Fin 2 → Finset (Ideal O) :=
  Sum.elim (fun i => S (Sum.inl i.val)) (fun j => S (Sum.inr j))

theorem restore_mem
    (hg : ∀ i,B (Sum.inl i)≠1 → 1 ∈S (Sum.inl i))
    (v : Tuple (liveIndices B)) (hv : v∈Fintype.piFinset (remainingSets B S)) :
    restoreTuple B v∈Fintype.piFinset S := by
  apply Fintype.mem_piFinset.mpr
  intro i
  rcases i with i|j
  · simp only [restoreTuple,Sum.elim_inl]
    split_ifs with hi
    · exact Fintype.mem_piFinset.mp hv (Sum.inl ⟨i,hi⟩)
    · exact hg i (by simpa [liveIndices] using hi)
  · exact Fintype.mem_piFinset.mp hv (Sum.inr j)

theorem remaining_box_sum_gate
    (hf : ∀ i,B (Sum.inl i)≠1 → ∀ I∈S (Sum.inl i),I=1)
    (F : Tuple ι → ℂ) :
    ∑ u∈Fintype.piFinset S,F u =
      if ∀ i,B (Sum.inl i)≠1 → (1 : Ideal O)∈S (Sum.inl i) then
        ∑ v∈Fintype.piFinset (remainingSets B S),F (restoreTuple B v) else 0 := by
  split_ifs with hg
  · apply Finset.sum_bij (fun u _ => remainingTuple B u)
    · exact fun u hu => by
        apply Fintype.mem_piFinset.mpr
        intro i
        rcases i with i|j
        · exact Fintype.mem_piFinset.mp hu (Sum.inl i.val)
        · exact Fintype.mem_piFinset.mp hu (Sum.inr j)
    · grind [restore_remaining]
    · intro v hv
      exact ⟨restoreTuple B v,restore_mem B S hg v hv,remaining_restore B v⟩
    grind [restore_remaining]
  · have he : Fintype.piFinset S=∅ := by
      grind
    grind
