module

public import OAI.NumberTheory.DirichletL.Moments.CommonProfile

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentRemainingBox
open scoped Classical
open CenteredMomentCommonProfile CenteredMomentAddedZeroUniform
variable {ι : Type*} [Fintype ι]

section
variable (B : Tuple ι) (v : Tuple <| liveIndices B)

def restoreTuple : Tuple ι :=
  Sum.elim (fun i => if h : i∈liveIndices B then v (Sum.inl ⟨i,h⟩) else 1)
    fun j => v <| Sum.inr j

@[simp] theorem remaining_restore :
    remainingTuple B (restoreTuple B v)=v := by
  funext i
  rcases i with i|j
  · simp [remainingTuple,restoreTuple]
  · rfl

end

theorem restore_remaining (B u : Tuple ι)
    (hf : ∀ i,B (Sum.inl i)≠1 → u (Sum.inl i)=1) :
    restoreTuple B (remainingTuple B u)=u := by
  funext i
  rcases i with i|j
  · simp only [restoreTuple,Sum.elim_inl]
    split_ifs with hi
    · rfl
    · exact hf i (by simpa [liveIndices] using hi) |>.symm
  · rfl

variable (B : Tuple ι) (S : (ι ⊕ Fin 2) → EisIdeals)

def remainingSets :
    (liveIndices B ⊕ Fin 2) → EisIdeals :=
  Sum.elim (fun i => S <| Sum.inl i.val) fun j => S <| Sum.inr j

theorem remaining_mem (u : Tuple ι) (hu : u∈Fintype.piFinset S) :
    remainingTuple B u∈Fintype.piFinset (remainingSets B S) := by
  apply Fintype.mem_piFinset.mpr
  intro i
  rcases i with i|j
  · exact Fintype.mem_piFinset.mp hu <| Sum.inl i.val
  · exact Fintype.mem_piFinset.mp hu <| Sum.inr j

theorem restore_mem (hg : ∀ i,B (Sum.inl i)≠1 → (1 : EisIdeal)∈S (Sum.inl i))
    (v : Tuple <| liveIndices B) (hv : v∈Fintype.piFinset (remainingSets B S)) :
    restoreTuple B v∈Fintype.piFinset S := by
  apply Fintype.mem_piFinset.mpr
  intro i
  rcases i with i|j
  · simp only [restoreTuple,Sum.elim_inl]
    split_ifs with hi
    · exact Fintype.mem_piFinset.mp hv <| Sum.inl ⟨i,hi⟩
    · exact hg i <| by simpa [liveIndices] using hi
  · exact Fintype.mem_piFinset.mp hv <| Sum.inr j

variable (hf : ∀ i,B (Sum.inl i)≠1 → ∀ I∈S <| Sum.inl i,I=1)
include hf

theorem remaining_box_sum
    (hg : ∀ i,B (Sum.inl i)≠1 → (1 : EisIdeal)∈S (Sum.inl i))
    (F : Tuple ι → ℂ) :
    (∑ u∈Fintype.piFinset S,F u)=
      ∑ v∈Fintype.piFinset <| remainingSets B S,F (restoreTuple B v) := by
  apply Finset.sum_bij fun u _ => remainingTuple B u
  · exact remaining_mem B S
  · intro u hu v hv he
    have hu' := restore_remaining B u fun i hi => hf i hi _ <| Fintype.mem_piFinset.mp hu _
    rw [← hu',← restore_remaining B v fun i hi => hf i hi _ <| Fintype.mem_piFinset.mp hv _,he]
  · intro v hv
    exact ⟨restoreTuple B v,restore_mem B S hg v hv,remaining_restore B v⟩
  · intro u hu
    rw [restore_remaining B u fun i hi => hf i hi _ <| Fintype.mem_piFinset.mp hu _]

theorem remaining_box_sum_gate (F : Tuple ι → ℂ) :
    (∑ u∈Fintype.piFinset S,F u)=
      if (∀ i,B (Sum.inl i)≠1 → (1 : EisIdeal)∈S (Sum.inl i)) then
        ∑ v∈Fintype.piFinset <| remainingSets B S,F (restoreTuple B v) else 0 := by
  split_ifs with hg
  · exact remaining_box_sum B S hf hg F
  · rw [show Fintype.piFinset S=∅ by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro u hu
        apply hg
        intro i hi
        have hui := Fintype.mem_piFinset.mp hu <| Sum.inl i
        rwa [hf i hi _ hui] at hui,Finset.sum_empty]

end OAI.SevenEighths.CenteredMomentRemainingBox
