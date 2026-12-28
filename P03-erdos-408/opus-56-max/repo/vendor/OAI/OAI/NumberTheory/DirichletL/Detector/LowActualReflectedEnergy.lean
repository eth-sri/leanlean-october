module

public import OAI.NumberTheory.DirichletL.Detector.LowActualIdealLists
public import OAI.NumberTheory.DirichletL.Detector.LowElementRows

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

open CompletedGauss CanonicalQuadraticSieve CanonicalRowCompletion RayFourExpansion

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

local instance : Fintype Oˣ := @Fintype.ofFinite _ PrimaryIdealUnitReindex.finite_units

def lowActualIdealPolynomial {ι } [Fintype ι]
    (L : ι→Finset Id) (w : ι→Id→ℂ) (Ψ) (W) (X)  :=
  ∑p : ∀i,L i,(∏i,w i (p i).val)*InverseMoment.markedCompletedT Ψ W X
    (fun A=>∏i,if (p i).val∣A then 1 else 0)

theorem lowSelectedInverseRow_actual_ideal {K } (η)
    (S : Finset Id) (hS : ∀P∈S,P.IsMaximal) (hbad : fixedBadPrimes⊆S)
    (T : Fin K→Finset PrimeIdeal) (hT : ∀i P,P∈T i→Supported P.val)
    (hout : ∀i P,P∈T i→P.val∉S)
    (hdis : Pairwise (fun i j=>Disjoint (T i) (T j)))
    (J) (W) (Y)
    (X t) (σ) (z) :
    lowSelectedInverseRow Finset.univ
      (lowSelectedWeight η (fun i=>canonicalSlotSupport (T i)) J W Y t)
      η S hS (lowSelectedIdeal (fun i=>canonicalSlotSupport (T i)) J) X t σ z=
      ∑χ : RayCharacter,ProbeCompleted.correctionCoeff χ*
        lowActualIdealPolynomial
          (fun i : SelectedSlot J=>lowPrimeIdealList (lowPeriodPrimeList η S hS (T i.val)))
          (fun i I=>lowSingleSlotWeight η (W i.val) (Y i.val) t (primaryGenerator I))
          (rowTwist (physicalRayPeriodicBase η S hS σ χ) (lowReflectionMask η S hS) 1 z)
          (CompletedHeight.normTwistedSource gaussianFixedWindow t) X := by
  rw [lowSelectedInverseRow_correction]
  apply Finset.sum_congr rfl
  intro χ hχ
  congr 1
  simp_rw [lowSelectedWeight_eq_product]
  have hm (b : LowSelectedTuple (fun i=>canonicalSlotSupport (T i)) J) :
      (fun A=>if lowSelectedIdeal (fun i=>canonicalSlotSupport (T i)) J b∣A then 1 else 0)=
        fun A=>∏i : SelectedSlot J,if Ideal.span {(b i).val}∣A then (1:ℂ) else 0 := by
    funext A
    rw [lowSelectedIdeal_dvd_iff (fun i => OAI.SevenEighths.ProbePhysical.canonicalSlotSupport (T i)) J b (by
        intro i j hij
        rw [lowCanonicalSelectedPrime_span T hT J b i,lowCanonicalSelectedPrime_span T hT J b j]
        exact primeIdeal_coprime _ _ (fun h=>hij (lowCanonicalSelectedPrime_injective T hT hdis J b h)))]
    by_cases h : ∀i : SelectedSlot J,Ideal.span {(b i).val}∣A
    · simp [h]
    · obtain ⟨i,hi⟩ := not_forall.mp h
      rw [ite_eq_right (fun hall=>hi (hall i))]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm
  simp_rw [hm,←physical_markedCompletedT_absorb_true_period η S hS hbad σ χ]
  convert low_actual_ideal_polynomial η S hS hbad (fun i=>T i.val)
    (fun i=>hT i.val) (fun i=>hout i.val) (fun i=>W i.val) (fun i=>Y i.val) t
    (fun p=>InverseMoment.markedCompletedT
      (rowTwist (physicalRayPeriodicBase η S hS σ χ) (lowReflectionMask η S hS) 1 z)
      (CompletedHeight.normTwistedSource gaussianFixedWindow t) X
      (fun A=>∏i : SelectedSlot J,if p i∣A then 1 else 0)) using 1
  · congr 1
    ext p
    simp
  · rfl
