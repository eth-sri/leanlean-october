module

public import OAI.NumberTheory.DirichletL.Detector.LowSelectedSum

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

local notation "O" => ActualEisensteinCubic.O

abbrev LowUnselectedTuple {K } (slots : Fin K→Finset O) (J : Finset (Fin K)) :=
  ∀i : J,↥(slots i.val)

abbrev LowSelectedTuple {K } (slots : Fin K→Finset O) (J) :=
  ∀i : SelectedSlot J,↥(slots i.val)

variable {K : ℕ} (slots : Fin K→Finset O) (J : Finset (Fin K))

def lowSlotTupleEquiv :
    (∀i,↥(slots i)) ≃ LowUnselectedTuple slots J×LowSelectedTuple slots J where
  toFun p := (fun i=>p i.val,fun i=>p i.val)
  invFun p i := if hi : i∈J then p.1 ⟨i,hi⟩ else p.2 ⟨i,by grind⟩
  left_inv p := by
    simp
  right_inv p := by
    apply Prod.ext
    · simp
    grind

section
variable (a : LowUnselectedTuple slots J) (b : LowSelectedTuple slots J)

def lowSlotJoin  :=
  fun i=>((lowSlotTupleEquiv slots J).symm (a,b) i).val

lemma lowSlotJoin_unselected (i) :
    lowSlotJoin slots J a b i.val=(a i).val := by
  simp only [lowSlotJoin,lowSlotTupleEquiv,Equiv.coe_fn_symm_mk,dite_eq_left i.property]

lemma lowSlotJoin_selected (i) :
    lowSlotJoin slots J a b i.val=(b i).val := by
  simp only [lowSlotJoin,lowSlotTupleEquiv,Equiv.coe_fn_symm_mk,dite_eq_right (show i.val∉J by grind)]

lemma lowSlotJoin_unselectedProduct :
    slotProduct (lowSlotJoin slots J a b) J=∏i : J,(a i).val := by
  unfold slotProduct
  rw [←Finset.prod_coe_sort J]
  simp only [lowSlotJoin_unselected]

lemma lowSlotJoin_selectedProduct :
    slotProduct (lowSlotJoin slots J a b) (Finset.univ\J)=∏i : SelectedSlot J,(b i).val := by
  unfold slotProduct
  rw [←Finset.prod_coe_sort (Finset.univ\J)]
  simp only [lowSlotJoin_selected]

lemma lowSlotJoin_selectedFactor
    (W) (P) (t) :
    selectedSlotFactor W P (lowSlotJoin slots J a b) J t=
      ∏i : SelectedSlot J,W i.val (elementNorm (b i).val/P i.val)*
        FourierBridge.logPhase (-t) (Real.log (elementNorm (b i).val/P i.val)) := by
  unfold selectedSlotFactor
  simp only [lowSlotJoin_selected]

end

theorem sum_lowSlotJoin
    (F : (Fin K→O)→ℂ) :
    ∑p : ∀i,↥(slots i),F (fun i=>(p i).val) =
      ∑a : LowUnselectedTuple slots J,∑b : LowSelectedTuple slots J,F (lowSlotJoin slots J a b) := by
  calc
    _ = _ :=
      (Equiv.sum_comp (lowSlotTupleEquiv slots J).symm (fun p=>F _)).symm
    _ = _ := Fintype.sum_prod_type _
