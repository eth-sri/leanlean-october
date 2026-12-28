module

public import OAI.NumberTheory.DirichletL.Detector.LowSlotSplit

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

variable {K : ℕ}

def lowUnselectedWeight (slots) (J)
    (W : Fin K→ℝ→ℂ) (P : Fin K→ℝ) (a : LowUnselectedTuple slots J)  :=
  (-1)^J.card* (elementNorm (∏i : J,(a i).val)^(-(3/2:ℝ)):ℝ) *
    ∏i : J,W i.val (elementNorm (a i).val/P i.val)

def lowSelectedWeight (η) (slots)
    (J) (W : Fin K→ℝ→ℂ) (P : Fin K→ℝ) (t)
    (b : LowSelectedTuple slots J)  :=
  star (HeckeFamily.elementCoeff η (∏i : SelectedSlot J,(b i).val))*
    ∏i : SelectedSlot J,W i.val (elementNorm (b i).val/P i.val)*
      FourierBridge.logPhase (-t) (Real.log (elementNorm (b i).val/P i.val))

def lowSelectedIdeal (slots) (J : Finset (Fin K))
    (b : LowSelectedTuple slots J)  := Ideal.span {∏i : SelectedSlot J,(b i).val}

lemma lowSlotJoin_weight (η : HeckeFamily.Character) (slots : Fin K→Finset O)
    (J : Finset (Fin K)) (W : Fin K→ℝ→ℂ) (P : Fin K→ℝ) (t)
    (a : LowUnselectedTuple slots J) (b : LowSelectedTuple slots J) :
    compensationSubsetWeight η W P (lowSlotJoin slots J a b) J*
      selectedSlotFactor W P (lowSlotJoin slots J a b) J t=
        lowUnselectedWeight slots J W P a*lowSelectedWeight η slots J W P t b := by
  unfold compensationSubsetWeight compensationSubsetCoefficient
  rw [lowSlotJoin_unselectedProduct,lowSlotJoin_selectedProduct,lowSlotJoin_selectedFactor, ←Finset.prod_coe_sort J (fun i=>W i _)]
  simp only [lowSlotJoin_unselected]
  unfold lowUnselectedWeight lowSelectedWeight
  ring

lemma lowUnselectedProduct_norm_pos (slots : Fin K→Finset O)
    (hslots : ∀i x,x∈slots i→x≠0) (J : Finset (Fin K)) (a : LowUnselectedTuple slots J) :
    0<elementNorm (∏i : J,(a i).val) := by
  apply OAI.SevenEighths.ProbePhysical.elementNorm_pos
  exact Finset.prod_ne_zero_iff.mpr (fun i _=>hslots i.val _ (a i).property)
