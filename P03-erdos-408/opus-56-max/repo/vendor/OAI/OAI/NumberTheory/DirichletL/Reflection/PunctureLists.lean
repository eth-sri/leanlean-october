module

public import OAI.NumberTheory.DirichletL.Reflection.PuncturedMarks
public import OAI.NumberTheory.DirichletL.Reflection.SlotCoefficients
public import OAI.NumberTheory.DirichletL.Reflection.MarkedTuples

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open scoped Classical

noncomputable section

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

variable (lists : σ→Finset (Ideal Eis)) (S : Finset (Ideal Eis))

def punctureLists  :=
  fun i => (lists i).filter (fun P => P∉S)

def punctureListLift
    (p : ∀ i,punctureLists lists S i) : ∀ i,lists i :=
  fun i => ⟨(p i).val,(Finset.mem_filter.mp (p i).property).1⟩

def punctureListEquiv :
    (∀ i,punctureLists lists S i) ≃ {p : ∀ i,lists i // ∀ i,(p i).val∉S} where
  toFun p := ⟨punctureListLift lists S p,fun i => (Finset.mem_filter.mp (p i).property).2⟩
  invFun p i := ⟨(p.val i).val,Finset.mem_filter.mpr ⟨(p.val i).property,p.property i⟩⟩
  left_inv _p := rfl
  right_inv _p := rfl

lemma sum_puncture_lists
    (f : (∀ i,lists i)→ℂ) (hz : ∀ p,(∃ i,(p i).val∈S) → f p=0) :
    ∑ p : ∀ i,lists i,f p =∑ p : ∀ i,punctureLists lists S i,f (punctureListLift lists S p) := by
  calc
    _ = _ := by
      grind
    _ = _ := (sum_subtype_dite_decidable (fun p => ∀ i,(p i).val∉S) (fun p _ => f p)).symm
    _ = _ := ((punctureListEquiv lists S).sum_comp (fun p => f p.val)).symm
