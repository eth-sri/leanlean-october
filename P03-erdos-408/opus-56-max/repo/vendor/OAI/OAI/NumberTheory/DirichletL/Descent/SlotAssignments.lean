module

public import OAI.NumberTheory.DirichletL.Descent.Marks
public import Mathlib.Data.Fintype.EquivFin

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

variable {σ ι : Type*} [DecidableEq σ] [DecidableEq ι]

variable (I : Finset σ)

def slotAssignmentWeight (a : σ → ι → ℂ)
    (q : ∀ i ∈ I, ι)  := ∏ i ∈ I.attach, a i.val (q i.val i.property)

section
variable (L : σ → Finset ι) (a : σ → ι → ℂ) (A : Finset ι)

theorem primeMark_supported_assignments :
    primeMark I L a A = ∑ q ∈ I.pi (fun i => L i ∩ A), slotAssignmentWeight I a q := by
  simp only [primeMark,primeSlot,Finset.sum_ite_mem,slotAssignmentWeight]
  exact Finset.prod_sum I (fun i => L i ∩ A) a

theorem slotAssignmentWeight_norm_le_one (q : ∀ i ∈ I, ι)
    (hq : q ∈ I.pi (fun i => L i ∩ A))
    (ha : ∀ i ∈ I, ∀ p ∈ L i, ‖a i p‖ ≤ 1) : ‖slotAssignmentWeight I a q‖ ≤ 1 := by
  rw [slotAssignmentWeight,norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  grind

end

def indexedSlotAssignment (q : ∀ i ∈ I, ι)  :=
  fun j => q ((I.equivFin).symm j).val ((I.equivFin).symm j).property

omit [DecidableEq σ] [DecidableEq ι] in
theorem indexedSlotAssignment_injective :
    Function.Injective (indexedSlotAssignment (ι:=ι) I) := by
  intro q r h
  funext i hi
  simpa [indexedSlotAssignment] using congrFun h (I.equivFin ⟨i,hi⟩)

theorem indexedSlotAssignment_support (L : σ → Finset ι)
    (A) (q : ∀ i ∈ I, ι) (hq : q ∈ I.pi (fun i => L i ∩ A))
    (j) :
    indexedSlotAssignment I q j ∈ L ((I.equivFin).symm j).val ∩ A :=
  Finset.mem_pi.mp hq _ _
