module

public import OAI.NumberTheory.DirichletL.Detector.CanonicalSlots
public import OAI.NumberTheory.DirichletL.PrimeRows.PhysicalDyad

public section

namespace OAI.SevenEighths.ProbePhysical

open CompletedGauss CanonicalQuadraticSieve HeckeInverseAmplification

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

variable {K : ℕ} (η : HeckeFamily.Character)

theorem compensatedPhysicalProbe_canonical_slots
    (C) (W0 W1) (T : Fin K→Finset PrimeIdeal)
    (hT : ∀i P,P∈T i→Supported P.val) (W) (Yp)
    (X Y Z) :
    compensatedPhysicalProbe η C W0 W1 (fun i=>canonicalSlotSupport (T i)) W Yp X Y Z=
      ∑P : ∀i,↥(T i),(∏i,W i ((Ideal.absNorm (P i).val.val:ℝ)/Yp i))*
        compensatedTuple η C W0 W1 (fun i=>primaryGenerator (P i).val.val) X Y Z :=
  show ∑p : ∀i,↥(canonicalSlotSupport (T i)), (∏i,W i (elementNorm (p i).val/Yp i))*(fun p=>compensatedTuple η C W0 W1 p X Y Z) (fun i=>(p i).val) = ∑P : ∀i,↥(T i),(∏i,W i ((Ideal.absNorm (P i).val.val:ℝ)/Yp i))* (fun p=>compensatedTuple η C W0 W1 p X Y Z) (fun i=>primaryGenerator (P i).val.val) by
      rw [sum_canonical_element_tuples T hT (fun p=>(∏i,W i (elementNorm (p i)/Yp i))*(fun p=>compensatedTuple η C W0 W1 p X Y Z) p)]
      apply Finset.sum_congr rfl
      intro P hP
      simp only [primaryTuple_norm (P _).val (hT _ _ (P _).property)]

theorem compensatedPhysicalProbe_eq_canonical_rows
    (S : Finset Id) (hS : ∀P∈S,P.IsMaximal) (hpS : ∀P∈S,Prime P)
    (hbad : fixedBadPrimes⊆S) (hSne : S.Nonempty)
    (T : Fin K→Finset PrimeIdeal) (hT : ∀i P,P∈T i→Supported P.val)
    (W) (Yp)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (X Y Z) (hX : 0<X) (hY : 0<Y) (hZ : 0<Z) :
    compensatedPhysicalProbe η (calibrationForSet S hS) W0 W1
      (fun i=>canonicalSlotSupport (T i)) W Yp X Y Z=
      ∑'u : FreeRow,∑P : ∀i,↥(T i),(∏i,W i ((Ideal.absNorm (P i).val.val:ℝ)/Yp i))*
        rowIntegral η S (calibrationForSet S hS) (fun i=>primaryGenerator (P i).val.val) W0 W1 X Y Z u := by
  have hn (P : ∀i,↥(T i)) (i : Fin K) : primaryGenerator (P i).val.val≠0 :=
    supported_primaryGenerator_ne_zero _ (hT i _ (P i).property)
  have hs (P : ∀i,↥(T i)) : Summable (fun u : FreeRow=>
      (∏i,W i (Ideal.absNorm (P i).val.val /Yp i))*
        rowIntegral η S (calibrationForSet S hS) (fun i=>primaryGenerator (P i).val.val) W0 W1 X Y Z u) :=
    (rowIntegral_summable η S _ _ (hn P) W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y Z hX hY hZ).mul_left _
  rw [compensatedPhysicalProbe_canonical_slots η _ W0 W1 T hT W Yp]
  calc
    _ = _ := by
        apply Finset.sum_congr rfl
        intro P hP
        rw [compensatedTuple_eq_row_triple η S hS hpS hbad hSne W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
          _ (hn P) X Y Z hX hY hZ,
          compensatedRowTripleIntegral_eq_tsum η S _ _ (hn P) W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y Z hX hY hZ]
        exact tsum_mul_left.symm
    _ = _ := (Summable.tsum_finsetSum (fun P _=>hs P)).symm
