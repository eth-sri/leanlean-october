module

public import OAI.NumberTheory.DirichletL.Detector.GaussianCompensation

@[expose] public noncomputable section

namespace OAI

open MeasureTheory FourierBridge CompletedGauss

namespace SevenEighths.ProbePhysical

open ProbeCompleted

local notation "O" => ActualEisensteinCubic.O

abbrev SelectedSlot {K } (J : Finset (Fin K)) := ↥(Finset.univ\J)

variable {K : ℕ}

def compensationSubsetWeight (η)
    (W : Fin K→ℝ→ℂ) (P : Fin K→ℝ) (p) (J)  :=
  compensationSubsetCoefficient η p J* ∏i∈J,W i (elementNorm (p i)/P i)

def selectedSlotFactor (W : Fin K→ℝ→ℂ) (P : Fin K→ℝ)
    (p : Fin K→O) (J) (t)  :=
  ∏i : SelectedSlot J,W i.val (elementNorm (p i.val)/P i.val)*
    logPhase (-t) (Real.log (elementNorm (p i.val)/P i.val))

def compensationRowTest (η) (C)
    (W0 W1) (p) (J : Finset (Fin K)) (X Y T t)  :=
  ∑'r : PhysicalRowIndex,
    physicalRowWeight C W0 W1 (X/elementNorm (slotProduct p J)) (Y/elementNorm (slotProduct p J)) r*
      correctedCompletedT C.excluded (Ideal.span {slotProduct p (Finset.univ\J)})
        (physicalRowMonoid η C r) (CompletedHeight.normTwistedSource gaussianFixedWindow t) T

lemma gaussian_slot_window_split (W : Fin K→ℝ→ℂ) (q : Fin K→ℝ) (J) :
    ∏i,W i (q i) =(∏i∈J,W i (q i))* ∏i : SelectedSlot J,W i.val (q i.val) := by
  rw [Finset.prod_coe_sort (Finset.univ\J) (fun i=>W i (q i))]
  have hh := Finset.prod_sdiff (Finset.subset_univ J) (f:=fun i=>W i (q i))
  grind

theorem compensation_subset_common {α }
    (J) (W)
    (V : SchwartzMap ℝ ℂ) (hV : HasCompactSupport V)
    (hsep : ∀R : ℝ,0<R→∀x : ℝ,0<x→∀q : SelectedSlot J→ℝ,(∀i,0<q i)→
      gaussianAnnulus x*(∏i,W i.val (q i))*gaussianMellinProfile (R*x/ ∏i,q i)=
        ∫t : ℝ,Vstar (CompletedHeight.normTwistedSource gaussianFixedWindow t) x*
          (∏i,W i.val (q i)*logPhase (-t) (Real.log (q i)))*gaussianJointDensity V hV R t)
    (η) (C) (W0 W1)
    (hW0 : HasCompactSupport W0) (hW1 : HasCompactSupport W1)
    (F) (p : α→Fin K→O) (hp : ∀k∈F,∀i,p k i≠0)
    (P) (hP : ∀i,0<P i) (X Y Z) (hX : 0<X) (hY : 0<Y) (hZ : 0<Z) :
    ∑k∈F,(∏i,W i (elementNorm (p k i)/P i))*compensationSubsetProbe η C W0 W1 (p k) J X Y Z =
      ∑'j : ℕ,∫t : ℝ,(∑k∈F,compensationSubsetWeight η W P (p k) J*
        compensationRowTest η C W0 W1 (p k) J X Y ((2:ℝ)^j) t*
          selectedSlotFactor W P (p k) J t)*
            gaussianJointDensity V hV (2 ^j/(Z*∏i∈Finset.univ\J,P i)) t := by
  calc
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [show (Z*∏i∈Finset.univ\J,P i)* ∏i : SelectedSlot J,elementNorm ((p k) i.val)/P i.val = Z*elementNorm (slotProduct (p k) (Finset.univ\J)) by
          rw [←Finset.prod_coe_sort (Finset.univ\J) P, gaussian_selected_scale Z (fun i : SelectedSlot J=>P i.val)
            (fun i=>elementNorm ((p k) i.val)) (fun i=>hP i.val), Finset.prod_coe_sort (Finset.univ\J) (fun i=>elementNorm ((p k) i)),elementNorm_slotProduct],gaussian_slot_window_split W _ J]
      unfold compensationSubsetProbe compensationSubsetWeight
      ring
    _ = _ := physical_selected_gaussian_reassembly
          (fun i : SelectedSlot J=>W i.val) V hV hsep η C W0 W1 hW0 hW1 F
          (fun k=>compensationSubsetWeight η W P (p k) J)
          (fun k=>Ideal.span {slotProduct (p k) (Finset.univ\J)})
          (fun k=>X/elementNorm (slotProduct (p k) J)) (fun k=>Y/elementNorm (slotProduct (p k) J))
          (fun k hk=>div_pos hX (slotProduct_norm_pos (p k) (hp k hk) J))
          (fun k hk=>div_pos hY (slotProduct_norm_pos (p k) (hp k hk) J))
          (Z*∏i∈Finset.univ\J,P i) (mul_pos hZ (Finset.prod_pos (fun i _=>hP i)))
          (fun k i=>elementNorm (p k i.val)/P i.val)
          (fun k hk i=>div_pos (OAI.SevenEighths.ProbePhysical.elementNorm_pos _ (hp k hk i.val)) (hP i.val))
