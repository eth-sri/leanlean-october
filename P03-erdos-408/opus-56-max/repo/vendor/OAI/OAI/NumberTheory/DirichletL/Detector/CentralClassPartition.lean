module

public import OAI.NumberTheory.DirichletL.Detector.CentralClassArithmetic
public import OAI.NumberTheory.DirichletL.Hecke.DetectorAmplitudeFirst
public import OAI.NumberTheory.DirichletL.Hecke.DetectorClassBudget

public section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeMellinBoundary HeckeDetectorAmplitudeFirst HeckeDetectorFiberPartition

lemma sum_amplitudeRows {Slot } (rows) (slots : Finset Slot)
    (U cap mesh) (hm : 0<mesh) (widths) (Q)
    (f : FreeRow→ℂ) :
    ∑u∈rows,f u =∑bin : BinLabel slots cap mesh,
      ∑u∈amplitudeRows rows slots U cap mesh hm widths Q bin,f u := (Finset.sum_fiberwise_of_maps_to (by simp) f).symm

theorem cubeArithmeticSum_class_uniform {N : ℕ} {Slot : Type*}
    (S : Finset (Ideal O)) (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal)
    (η) (rows) (T : Fin N→Finset ProbePhysical.PrimeIdeal)
    (hT : ∀j P,P∈T j→P.val∉S) (W) (Yp)
    (a e) (t) (slots : Finset Slot) (U cap mesh)
    (hm : 0<mesh) (hcap : cap≤1/2) (widths : Slot→ℝ) (Q)
    (A) (hA : 0≤A)
    (hclass : ∀bin : BinLabel slots cap mesh,
      (amplitudeRows rows slots U cap mesh hm widths Q bin).Nonempty →
      ‖cubeArithmeticSum S hS hmax η (amplitudeRows rows slots U cap mesh hm widths Q bin)
        T hT W Yp a e t‖≤A) :
    ‖cubeArithmeticSum S hS hmax η rows T hT W Yp a e t‖≤
      (HeckeDetectorClassBudget.alphabetBound mesh:ℝ)^slots.card*A := by
  rw [show cubeArithmeticSum S hS hmax η rows T hT W Yp a e t= ∑bin : BinLabel slots cap mesh,cubeArithmeticSum S hS hmax η (amplitudeRows rows slots U cap mesh hm widths Q bin) T hT W Yp a e t by
      unfold cubeArithmeticSum
      exact sum_amplitudeRows rows slots U cap mesh hm widths Q _]
  calc
    _ ≤ ∑bin : BinLabel slots cap mesh,A := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro bin _
      by_cases hn : (amplitudeRows rows slots U cap mesh hm widths Q bin).Nonempty
      · grind
      · simpa only [Finset.not_nonempty_iff_eq_empty.mp hn,cubeArithmeticSum,Finset.sum_empty,norm_zero] using hA
    _ = Fintype.card (BinLabel slots cap mesh) *A := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hA
      exact_mod_cast HeckeDetectorClassBudget.bin_card_le slots cap mesh hcap hm
