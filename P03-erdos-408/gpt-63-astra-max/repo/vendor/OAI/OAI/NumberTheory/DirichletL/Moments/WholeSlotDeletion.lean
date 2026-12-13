module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorSlotSelection
public import OAI.NumberTheory.DirichletL.Moments.DivisorRetained

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSlotRemoval
open scoped Classical

theorem whole_slot_removal {α : Type*} (s : Finset α) (length : α → ℝ)
    (η κ F : ℝ) (hη : 0 ≤ η) (hκ : 0 < κ) (hF : 0 ≤ F)
    (hL : ∀ i ∈ s, 0 ≤ length i) (hmesh : ∀ i ∈ s, length i ≤ η) :
    ∃ R : Finset α, R ⊆ s ∧
      (∑ i ∈ R, length i) ≤ min (∑ i ∈ s, length i) (F/(6*κ)+η) ∧
      (R=s ∨ F ≤ 6*κ*(∑ i ∈ R, length i)) := by
  have hthreshold : 0 ≤ F/(6*κ) := div_nonneg hF <| by positivity
  by_cases htotal : (∑ i ∈ s, length i) ≤ F/(6*κ)
  · grind
  · obtain ⟨T,hTs,hTupper,hTlower⟩ := HeckeDetectorSlotSelection.whole_slots
      s length (fun _ => 1) 1 η (by norm_num) hη hL hmesh
      (by intros; norm_num) (by intros; norm_num) 1
      ((∑ i ∈ s, length i)-F/(6*κ)) (by norm_num) (by norm_num)
      (by linarith) (by linarith) <| by simp
    simp only [one_mul,mul_one] at hTlower
    have hsum : (∑ i ∈ s, length i)=(∑ i ∈ s\T, length i)+(∑ i ∈ T, length i) :=
      Finset.sum_sdiff hTs |>.symm
    have hTnonneg := Finset.sum_nonneg fun i hi => hL i <| hTs hi
    refine ⟨s\T,Finset.sdiff_subset,le_min (by linarith) <| by linarith,Or.inr ?_⟩
    exact (div_le_iff₀ (by positivity : 0 < 6*κ)).mp (by linarith) |>.trans_eq (mul_comm _ _)

end OAI.SevenEighths.CenteredMomentSlotRemoval

namespace OAI.SevenEighths.CenteredMomentWholeSlotDeletion
open scoped Classical
open HeckeFamily CenteredMomentHeckeSlots CenteredMomentHeckeHeight

theorem whole_removal {α:Type*} (S:Finset α) (w:α→ℝ) (F κ mesh:ℝ)
    (hF:0≤F) (hκ:0<κ) (hm:0≤mesh)
    (hw:∀i∈S,0≤w i) (hwm:∀i∈S,w i≤mesh) :
    ∃R:Finset α,R⊆S ∧
      (∑i∈R,w i)≤min (∑i∈S,w i) (F/(6*κ)+mesh) ∧
      (R=S ∨ F≤6*κ*(∑i∈R,w i)) ∧
      κ*(∑i∈R,w i)≤F/6+κ*mesh := by
  obtain ⟨R,hR,hbound,hpay⟩:=CenteredMomentSlotRemoval.whole_slot_removal S w mesh κ F hm hκ hF hw hwm
  refine ⟨R,hR,hbound,hpay,?_⟩
  have hh:=mul_le_mul_of_nonneg_left (hbound.trans <| min_le_right _ _) hκ.le
  rwa [show κ*(F/(6*κ)+mesh)=F/6+κ*mesh by field_simp] at hh

def normalizedSlot (η:Character) (m A z:Eis) (S:EisIdeals) (β:EisIdeal→ℂ)
    (t P:ℝ) : ℂ := (Real.sqrt P:ℂ)⁻¹*rowSlot η m A z S β t

variable {α:Type*}

def selectedProduct (J:Finset α) (η:Character) (m A z:Eis)
    (W₁ W₂:ℝ→ℂ) (S:α→EisIdeals) (β:α→EisIdeal→ℂ) (P:α→ℝ)
    (t X₁ X₂:ℝ) : ℂ :=
  (Real.sqrt <| X₁*X₂:ℂ)⁻¹*
    (rowTwistedSum η m A z W₁ t X₁*rowTwistedSum η m A z W₂ t X₂)*
    ∏i∈J,normalizedSlot η m A z (S i) (β i) t (P i)

variable (J R:Finset α) (hR:R⊆J) (η:Character) (m A z:Eis) (W₁ W₂:ℝ→ℂ) (S:α→EisIdeals)
  (β:α→EisIdeal→ℂ) (P:α→ℝ)
include hR

theorem selectedProduct_remove (t X₁ X₂:ℝ) :
    selectedProduct J η m A z W₁ W₂ S β P t X₁ X₂=
      (∏i∈R,normalizedSlot η m A z (S i) (β i) t (P i))*
        selectedProduct (J\R) η m A z W₁ W₂ S β P t X₁ X₂ := by
  unfold selectedProduct
  rw [←Finset.prod_sdiff hR]
  ring

theorem selectedProduct_energy_remove (t X₁ X₂ Z κ:ℝ)
    (hZ:0<Z) (w B:α→ℝ) (_hB:∀i∈R,0≤B i)
    (hslot:∀i∈R,‖normalizedSlot η m A z (S i) (β i) t <| P i‖^2≤B i*Z^(κ*w i)) :
    ‖selectedProduct J η m A z W₁ W₂ S β P t X₁ X₂‖^2≤
      (∏i∈R,B i)*Z^(κ*∑i∈R,w i)*
        ‖selectedProduct (J\R) η m A z W₁ W₂ S β P t X₁ X₂‖^2 := by
  rw [selectedProduct_remove J R hR,norm_mul,mul_pow,norm_prod,←Finset.prod_pow]
  apply mul_le_mul_of_nonneg_right _ <| sq_nonneg _
  exact le_of_le_of_eq (Finset.prod_le_prod₀ (fun i _=>sq_nonneg _) hslot) <| by rw [Finset.prod_mul_distrib,←Real.rpow_sum_of_pos hZ,Finset.mul_sum]

end OAI.SevenEighths.CenteredMomentWholeSlotDeletion
