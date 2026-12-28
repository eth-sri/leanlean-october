module

public import OAI.NumberTheory.DirichletL.Detector.LowSlotPolynomial

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

open ProbeRow FourierBridge

local notation "O" => ActualEisensteinCubic.O

def lowSingleSlotWeight (η) (W : ℝ→ℂ) (P t) (a : O)  :=
  star (HeckeFamily.elementCoeff η a)*W (elementNorm a/P)*logPhase (-t) (Real.log (elementNorm a/P))

lemma lowSelectedWeight_eq_product {K : ℕ} (η : HeckeFamily.Character) (slots : Fin K→Finset O)
    (J : Finset (Fin K)) (W : Fin K→ℝ→ℂ) (P) (t : ℝ)
    (b : LowSelectedTuple slots J) :
    lowSelectedWeight η slots J W P t b=
      ∏i : SelectedSlot J,lowSingleSlotWeight η (W i.val) (P i.val) t (b i).val := by
  unfold lowSelectedWeight lowSingleSlotWeight
  rw [show HeckeFamily.elementCoeff η (∏i : SelectedSlot J,(b i).val)= ∏i : SelectedSlot J,HeckeFamily.elementCoeff η (b i).val from map_prod (targetMonoid η) _ _,star_prod]
  simp only [Finset.prod_mul_distrib,mul_assoc]

lemma lowSingleSlotWeight_norm (η) (W) (P t) (a) :
    ‖lowSingleSlotWeight η W P t a‖≤‖W (elementNorm a/P)‖ := by
  rw [lowSingleSlotWeight,norm_mul,norm_mul,norm_star,logPhase_norm,mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) (targetMonoid_norm_le_one η a)
