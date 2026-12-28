module

public import OAI.NumberTheory.DirichletL.Moments.SlotRemoval
public import OAI.NumberTheory.DirichletL.Moments.RetainedEnergy

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentWholeSlotDeletion

open HeckeFamily CenteredMomentHeckeSlots CenteredMomentHeckeHeight

local notation "O" => ActualEisensteinCubic.O

theorem whole_removal {α } (S) (w:α→ℝ) (F κ mesh)
    (hF:0≤F) (hκ:0<κ) (hm:0≤mesh)
    (hw:∀i∈S,0≤w i) (hwm:∀i∈S,w i≤mesh) :
    ∃R:Finset α,R⊆S ∧
      ∑i∈R,w i ≤min (∑i∈S,w i) (F/(6*κ)+mesh) ∧
      (R=S ∨ F≤6*κ* ∑i∈R,w i) ∧
      κ* ∑i∈R,w i ≤F/6+κ*mesh := by
  obtain ⟨R,hR,hbound,hpay⟩:=show ∃ R : Finset α, R ⊆ S ∧ ∑ i ∈ R, w i ≤ min (∑ i ∈ S, w i) (F/(6*κ)+mesh) ∧ (R=S ∨ F ≤ 6*κ* ∑ i ∈ R, w i) by
      have hthreshold : 0 ≤ F/(6*κ) := by positivity
      by_cases htotal : ∑ i ∈ S, w i ≤ F/(6*κ)
      · grind
      · obtain ⟨T,hTs,hTupper,hTlower⟩ := HeckeDetectorSlotSelection.whole_slots
          S w (fun _ => 1) 1 mesh (by norm_num) hm hw hwm
          (by intros; norm_num) (by intros; norm_num) 1
          (∑ i ∈ S, w i -F/(6*κ)) (by norm_num) (by norm_num)
          (by linarith) (by linarith) (by simp)
        simp only [one_mul,mul_one] at hTlower
        have hsum : ∑ i ∈ S, w i = ∑ i ∈ S\T, w i + ∑ i ∈ T, w i :=
          (Finset.sum_sdiff hTs).symm
        have hTnonneg : 0 ≤ ∑ i ∈ T, w i := Finset.sum_nonneg (fun i hi => hw i (hTs hi))
        refine ⟨S\T,Finset.sdiff_subset,le_min (by linarith) (by linarith),Or.inr ?_⟩
        exact (div_le_iff₀ (by positivity)).mp (by linarith) |>.trans_eq (mul_comm _ _)
  refine ⟨R,hR,hbound,hpay,?_⟩
  have he:κ*(F/(6*κ)+mesh)=F/6+κ*mesh:=by field_simp
  linarith [mul_le_mul_of_nonneg_left (hbound.trans (min_le_right _ _)) hκ.le]

def normalizedSlot (η) (m A z) (S) (β)
    (t P)  := (Real.sqrt P:ℂ)⁻¹*rowSlot η m A z S β t

variable {α : Type*} (J : Finset α)

def selectedProduct (η) (m A z)
    (W₁ W₂) (S:α→Finset (Ideal O)) (β:α→Ideal O→ℂ) (P:α→ℝ)
    (t X₁ X₂)  :=
  (Real.sqrt (X₁*X₂):ℂ)⁻¹*
    (rowTwistedSum η m A z W₁ t X₁*rowTwistedSum η m A z W₂ t X₂) *
    ∏i∈J,normalizedSlot η m A z (S i) (β i) t (P i)

variable (R : Finset α) (hR : R⊆J) (η : Character) (m A z : O) (W₁ W₂ : ℝ→ℂ) (S : α→Finset (Ideal O)) (β : α→Ideal O→ℂ) (P : α→ℝ) (t X₁ X₂ : ℝ)
include hR

theorem selectedProduct_remove :
    selectedProduct J η m A z W₁ W₂ S β P t X₁ X₂=
      (∏i∈R,normalizedSlot η m A z (S i) (β i) t (P i))*
        selectedProduct (J\R) η m A z W₁ W₂ S β P t X₁ X₂ := by
  unfold selectedProduct
  rw [←Finset.prod_sdiff hR]
  ring

theorem selectedProduct_energy_remove (Z κ)
    (hZ:0<Z) (w B:α→ℝ) (_hB:∀i∈R,0≤B i)
    (hslot:∀i∈R,‖normalizedSlot η m A z (S i) (β i) t (P i)‖^2≤B i*Z^(κ*w i)) :
    ‖selectedProduct J η m A z W₁ W₂ S β P t X₁ X₂‖^2≤
      (∏i∈R,B i)*Z^(κ*∑i∈R,w i) *
        ‖selectedProduct (J\R) η m A z W₁ W₂ S β P t X₁ X₂‖^2 := by
  rw [selectedProduct_remove J R hR,norm_mul,mul_pow,norm_prod,←Finset.prod_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  calc
    _≤_:=Finset.prod_le_prod₀ (fun i _=>sq_nonneg _) hslot
    _=_:=by rw [Finset.prod_mul_distrib,←Real.rpow_sum_of_pos hZ,Finset.mul_sum]
