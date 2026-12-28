module

public import OAI.NumberTheory.DirichletL.Detector.TuplePrime

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

open CompletedGauss CanonicalQuadraticSieve

local notation "O" => ActualEisensteinCubic.O

section
variable (T : Finset PrimeIdeal)

def canonicalSlotSupport : Finset O :=
  T.image (fun P=>primaryGenerator P.val)

lemma canonicalSlotSupport_nonzero (hT : ∀P∈T,Supported P.val)
    (a) (ha : a∈canonicalSlotSupport T) : a≠0 := by
  obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp ha
  exact supported_primaryGenerator_ne_zero P.val (hT P hP)

end

def canonicalSlotEquiv (T : Finset PrimeIdeal) (hT : ∀P∈T,Supported P.val) :
    ↥T ≃ ↥(canonicalSlotSupport T) :=
  Equiv.ofBijective
    (fun P=>⟨primaryGenerator P.val.val,Finset.mem_image.mpr ⟨P.val,P.property,rfl⟩⟩)
    ⟨by
      intro P Q h
      apply Subtype.ext
      apply Subtype.ext
      simpa only [span_primaryGenerator_of_supported _ (hT P.val P.property),span_primaryGenerator_of_supported _ (hT Q.val Q.property)] using (congrArg (fun a=>Ideal.span {a}) (congrArg Subtype.val h)),by
      intro a
      obtain ⟨P,hP,he⟩ := Finset.mem_image.mp a.property
      exact ⟨⟨P,hP⟩,Subtype.ext he⟩⟩

section
variable (T : Finset PrimeIdeal) (hT : ∀P∈T,Supported P.val) (P : T)

@[simp] lemma canonicalSlotEquiv_val : (canonicalSlotEquiv T hT P).val=primaryGenerator P.val.val := rfl

lemma canonicalSlotEquiv_span : Ideal.span {(canonicalSlotEquiv T hT P).val}=P.val.val :=
  span_primaryGenerator_of_supported _ (hT P.val P.property)

lemma canonicalSlotEquiv_norm : elementNorm (canonicalSlotEquiv T hT P).val= Ideal.absNorm P.val.val :=
  primaryTuple_norm P.val (hT P.val P.property)

end

def canonicalTupleEquiv {K } (T : Fin K→Finset PrimeIdeal)
    (hT : ∀i P,P∈T i→Supported P.val)  :=
  Equiv.piCongrRight (fun i=>canonicalSlotEquiv (T i) (hT i))

theorem sum_canonical_element_tuples {K } (T : Fin K→Finset PrimeIdeal)
    (hT : ∀i P,P∈T i→Supported P.val)
    (F : (Fin K→O)→ℂ) :
    ∑p : ∀i,↥(canonicalSlotSupport (T i)),F (fun i=>(p i).val) =
      ∑P : ∀i,↥(T i),F (fun i=>primaryGenerator (P i).val.val) := ((canonicalTupleEquiv T hT).sum_comp (fun p=>F _)).symm
