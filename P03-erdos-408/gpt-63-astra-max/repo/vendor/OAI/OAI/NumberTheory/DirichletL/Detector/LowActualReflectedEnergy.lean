module

public import OAI.NumberTheory.DirichletL.Detector.LowElementRows
public import OAI.NumberTheory.DirichletL.Reflection.PuncturedMarks

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical
open CanonicalRowCompletion CanonicalQuadraticSieve RayFourExpansion SecondPassArithmetic

section
variable (η : HeckeFamily.Character) (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal)

lemma physicalRayPeriodicBase_support (hbad : fixedBadPrimes⊆S) (σ : RayRing) (χ : RayCharacter)
    (n : Eis) (hn : physicalRayPeriodicBase η S hS σ χ n≠0) :
    IsCoprime ⟮n⟯ <| lowPeriodIdeal η S hS := by
  let C := calibrationForSet S hS
  let D := calibrationLowData S hS
  change rayMonoid χ n*HeckeFamily.elementCoeff η n*
    star (C.residueMonoid n*CanonicalRowCompletion.actualPeriodicRow 1 C.generator
      D.numeratorUnit D.numeratorLambda D.numeratorTwo D.numeratorGood D.numeratorSupported n)*
      _≠0 at hn
  have ha := left_ne_zero_of_mul hn
  have heta := right_ne_zero_of_mul <| left_ne_zero_of_mul ha
  have hc : IsCoprime C.generator n := by
    apply Ideal.isCoprime_span_singleton_iff _ _ |>.mp
    exact IdealCharacter.isUnit_mk_iff_isCoprime _ _ |>.mp
      (C.residue.apply_ne_zero_iff.mp <| left_ne_zero_of_mul <| star_ne_zero.mp <| right_ne_zero_of_mul ha) |>.symm
  exact lowBaseModulus_coprime η C D (calibration_generator_bad S hS hbad).1
    (calibration_generator_bad S hS hbad).2 n hc heta

def lowTruePeriodGenerator : Eis := ConcretePrimeRowBridge.idealGenerator <| lowPeriodIdeal η S hS

lemma lowPeriodIdeal_ne_zero : lowPeriodIdeal η S hS≠0 := by
  unfold lowPeriodIdeal
  apply mul_ne_zero
  · exact lowBaseModulus_ne_zero η _ _ (calibrationForSet S hS).generator_ne_zero _
  · apply Ideal.span_singleton_eq_bot.not.mpr
    norm_num

lemma lowTruePeriodGenerator_ne_zero : lowTruePeriodGenerator η S hS≠0 :=
  ConcretePrimeRowBridge.idealGenerator_ne_zero _ <| lowPeriodIdeal_ne_zero η S hS

lemma lowTruePeriodGenerator_span : ⟮lowTruePeriodGenerator η S hS⟯=lowPeriodIdeal η S hS :=
  ConcretePrimeRowBridge.span_idealGenerator _

section
variable (hbad : fixedBadPrimes⊆S) (σ : RayRing) (χ : RayCharacter)
include hbad

lemma physicalRayPeriodicBase_zero_true_puncture
    (n : Eis) (hn : ¬IsCoprime (lowTruePeriodGenerator η S hS) n) :
    physicalRayPeriodicBase η S hS σ χ n=0 := by
  by_contra hh
  apply hn
  apply Ideal.isCoprime_span_singleton_iff _ _ |>.mp
  rw [lowTruePeriodGenerator_span]
  exact physicalRayPeriodicBase_support η S hS hbad σ χ n hh |>.symm

theorem physical_row_absorb_true_period (f z : Eis) :
    rowTwist (physicalRayPeriodicBase η S hS σ χ)
      ((calibrationForSet S hS).generator*lowTruePeriodGenerator η S hS) f z=
    rowTwist (physicalRayPeriodicBase η S hS σ χ) (calibrationForSet S hS).generator f z := InverseReflectedPhase.rowTwist_absorb_puncture _ _ _ f z
    (calibration_generator_bad S hS hbad).1 (calibration_generator_bad S hS hbad).2
    <| physicalRayPeriodicBase_zero_true_puncture η S hS hbad σ χ

end

def lowReflectionPeriod : EisIdeal :=
  lowBaseModulus η (calibrationForSet S hS) (calibrationForSet S hS).generator <| calibrationLowData S hS

lemma lowReflectionPeriod_ne_zero : lowReflectionPeriod η S hS≠0 :=
  lowBaseModulus_ne_zero η _ _ (calibrationForSet S hS).generator_ne_zero _

lemma lowReflectionPeriod_actual (σ : RayRing) (χ : RayCharacter) :
    CanonicalCoefficientClass.FactorsModulo (lowReflectionPeriod η S hS) (physicalRayPeriodicBase η S hS σ χ) ∧
      ∀n : Eis,‖physicalRayPeriodicBase η S hS σ χ n‖≤1 := ⟨lowPeriodicBase_periodic η _ _ _ _ _ χ,lowPeriodicBase_norm η _ _ _ _ _ χ⟩

def lowReflectionMask : Eis :=
  (calibrationForSet S hS).generator*lowTruePeriodGenerator η S hS

lemma lowReflectionMask_ne_zero : lowReflectionMask η S hS≠0 :=
  mul_ne_zero (calibrationForSet S hS).generator_ne_zero <| lowTruePeriodGenerator_ne_zero η S hS

lemma lowReflectionMask_bad (hbad : fixedBadPrimes⊆S) :
    ConcretePrimeRowBridge.goodLambda∣lowReflectionMask η S hS ∧ (2:Eis)∣lowReflectionMask η S hS := ⟨dvd_mul_of_dvd_left (calibration_generator_bad S hS hbad).1 _,
    dvd_mul_of_dvd_left (calibration_generator_bad S hS hbad).2 _⟩

lemma lowReflectionMask_period : lowPeriodIdeal η S hS∣⟮lowReflectionMask η S hS⟯ := by
  rw [lowReflectionMask,←Ideal.span_singleton_mul_span_singleton,lowTruePeriodGenerator_span]
  exact dvd_mul_left _ _

lemma physical_markedCompletedT_absorb_true_period (hbad : fixedBadPrimes⊆S) (σ : RayRing) (χ : RayCharacter)
    (f z : Eis) (W : ℝ→ℂ) (X : ℝ) (mark : EisIdeal→ℂ) :
    InverseMoment.markedCompletedT
      (rowTwist (physicalRayPeriodicBase η S hS σ χ) (lowReflectionMask η S hS) f z) W X mark=
    InverseMoment.markedCompletedT
      (rowTwist (physicalRayPeriodicBase η S hS σ χ) (calibrationForSet S hS).generator f z) W X mark := by
  rw [lowReflectionMask,physical_row_absorb_true_period η S hS hbad σ χ]

end
open CompletedGauss

section
variable (T : Finset PrimeIdeal)

def lowPrimeIdealList : EisIdeals := T.image Subtype.val

def lowPrimeListEquiv : T≃lowPrimeIdealList T :=
  Equiv.ofBijective (fun p=>⟨p.val.val,Finset.mem_image.mpr ⟨p.val,p.property,rfl⟩⟩) (by
    constructor
    · intro p q h
      exact Subtype.ext <| Subtype.ext <| congrArg (fun x : lowPrimeIdealList T=>x.val) h
    · intro I
      obtain ⟨P,hP,h⟩ := Finset.mem_image.mp I.property
      exact ⟨⟨P,hP⟩,Subtype.ext h⟩)

lemma lowPrimeIdealList_prime (I : EisIdeal) (hI : I∈lowPrimeIdealList T) : Prime I := by
  obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hI
  exact P.property

lemma lowPrimeIdealList_supported (hT : ∀P∈T,Supported P.val)
    (I : EisIdeal) (hI : I∈lowPrimeIdealList T) : Supported I := by
  obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hI
  exact hT P hP

lemma lowPrimeIdealList_maximal (I : EisIdeal) (hI : I∈lowPrimeIdealList T) : I.IsMaximal :=
  Ideal.isPrime_of_prime (lowPrimeIdealList_prime T I hI) |>.isMaximal (lowPrimeIdealList_prime T I hI).ne_zero

lemma lowPrimeIdealList_good_odd (hT : ∀P∈T,Supported P.val)
    (I : EisIdeal) (hI : I∈lowPrimeIdealList T) :
    ConcretePrimeRowBridge.goodLambda∉I ∧ ringChar (Eis⧸I)≠2 := by
  have hs := lowPrimeIdealList_supported T hT I hI
  exact hs.2 I <| Ideal.mem_normalizedFactors_iff hs.1 |>.mpr
    ⟨Ideal.isPrime_of_prime <| lowPrimeIdealList_prime T I hI,le_rfl⟩

end

lemma lowPrimeIdealList_disjoint {ι : Type*} (T : ι→Finset PrimeIdeal)
    (hT : Pairwise fun i j=>Disjoint (T i) <| T j) :
    Pairwise fun i j=>Disjoint (lowPrimeIdealList <| T i) <| lowPrimeIdealList <| T j := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro I hI hJ
  obtain ⟨P,hP,hPI⟩ := Finset.mem_image.mp hI
  obtain ⟨Q,hQ,hQI⟩ := Finset.mem_image.mp hJ
  exact Finset.disjoint_left.mp (hT hij) hP <| (Subtype.ext <| hPI.trans hQI.symm).symm ▸ hQ

lemma lowPrimeIdealList_norm (T : Finset PrimeIdeal) (H : ℝ)
    (hT : ∀P∈T,𝒩 P.val≤H) (I : EisIdeal) (hI : I∈lowPrimeIdealList T) :
    𝒩 I≤H := by
  obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hI
  exact hT P hP

theorem low_actual_ideal_polynomial {ι : Type*} [Fintype ι]
    (η : HeckeFamily.Character) (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal)
    (hbad : fixedBadPrimes⊆S) (T : ι→Finset PrimeIdeal)
    (hT : ∀i P,P∈T i→Supported P.val) (hout : ∀i P,P∈T i→P.val∉S)
    (W : ι→ℝ→ℂ) (Y : ι→ℝ) (t : ℝ) (F : (ι→EisIdeal)→ℂ) :
    (∑p : ∀i,canonicalSlotSupport <| T i,
      (∏i,lowSingleSlotWeight η (W i) (Y i) t (p i).val)*F (fun i=>⟮(p i).val⟯))=
    ∑p : ∀i,lowPrimeIdealList <| lowPeriodPrimeList η S hS <| T i,
      (∏i,lowSingleSlotWeight η (W i) (Y i) t (primaryGenerator (p i).val))*F (fun i=>p i |>.val) := by
  let E := Equiv.piCongrRight fun i=>canonicalSlotEquiv (T i) <| hT i
  rw [←Equiv.sum_comp E]
  simp only [E,Equiv.piCongrRight_apply,Pi.map_apply,canonicalSlotEquiv_val]
  have hspan (p : ∀i,T i) (i : ι) :=
    span_primaryGenerator_of_supported _ <| hT i _ (p i).property
  simp_rw [hspan]
  rw [low_canonical_polynomial_period_filter η S hS hbad T hT hout W Y t fun p=>F fun i=>p i |>.val]
  exact Equiv.sum_comp (Equiv.piCongrRight fun i=>lowPrimeListEquiv <| lowPeriodPrimeList η S hS <| T i)
    fun p=>(∏i,lowSingleSlotWeight η (W i) (Y i) t (primaryGenerator (p i).val))*F (fun i=>p i |>.val)

lemma low_actual_ideal_weight_bound (η : HeckeFamily.Character) (W : ℝ→ℂ)
    (hW : ∀x,‖W x‖≤1) (Y t : ℝ) (I : EisIdeal) :
    ‖lowSingleSlotWeight η W Y t <| primaryGenerator I‖≤1 :=
  lowSingleSlotWeight_norm η W Y t _ |>.trans <| hW _

local instance : Fintype Eisˣ := @Fintype.ofFinite _ PrimaryIdealUnitReindex.finite_units

def lowActualIdealPolynomial {ι : Type*} [Fintype ι]
    (L : ι→EisIdeals) (w : ι→EisIdeal→ℂ) (Ψ : Eis→*ℂ) (W : ℝ→ℂ) (X : ℝ) : ℂ :=
  ∑p : ∀i,L i,(∏i,w i (p i).val)*InverseMoment.markedCompletedT Ψ W X
    (fun A=>∏i,if (p i).val∣A then (1:ℂ) else 0)

variable {K : ℕ} (η : HeckeFamily.Character) (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal)
  (hbad : fixedBadPrimes⊆S) (T : Fin K→Finset PrimeIdeal) (hT : ∀i P,P∈T i→Supported P.val)
  (hout : ∀i P,P∈T i→P.val∉S) (hdis : Pairwise fun i j=>Disjoint (T i) <| T j)
  (J : Finset <| Fin K) (W : Fin K→ℝ→ℂ) (Y : Fin K→ℝ) (X t : ℝ) (σ : RayRing)
include hbad hT hout hdis

theorem lowSelectedInverseRow_actual_ideal (z : Eis) :
    lowSelectedInverseRow Finset.univ
      (lowSelectedWeight η (fun i=>canonicalSlotSupport <| T i) J W Y t)
      η S hS (lowSelectedIdeal (fun i=>canonicalSlotSupport <| T i) J) X t σ z=
      ∑χ : RayCharacter,ProbeCompleted.correctionCoeff χ*
        lowActualIdealPolynomial
          (fun i : SelectedSlot J=>lowPrimeIdealList <| lowPeriodPrimeList η S hS <| T i.val)
          (fun i I=>lowSingleSlotWeight η (W i.val) (Y i.val) t <| primaryGenerator I)
          (rowTwist (physicalRayPeriodicBase η S hS σ χ) (lowReflectionMask η S hS) 1 z)
          (CompletedHeight.normTwistedSource gaussianFixedWindow t) X := by
  rw [lowSelectedInverseRow_correction]
  apply Finset.sum_congr rfl
  intro χ hχ
  congr 1
  simp_rw [lowSelectedWeight_eq_product]
  have hm (b : LowSelectedTuple (fun i=>canonicalSlotSupport <| T i) J) :
      (fun A : EisIdeal=>if lowSelectedIdeal (fun i=>canonicalSlotSupport <| T i) J b∣A then (1:ℂ) else 0)=
        (fun A=>∏i : SelectedSlot J,if ⟮(b i).val⟯∣A then (1:ℂ) else 0) := by
    funext A
    exact lowSelectedIdeal_mark _ J b (lowCanonicalSelected_coprime T hT hdis J b) A
  simp_rw [hm,←physical_markedCompletedT_absorb_true_period η S hS hbad σ χ]
  convert low_actual_ideal_polynomial η S hS hbad (fun i =>T i.val)
    (fun i=>hT i.val) (fun i=>hout i.val) (fun i=>W i.val) (fun i=>Y i.val) t
    (fun p=>InverseMoment.markedCompletedT
      (rowTwist (physicalRayPeriodicBase η S hS σ χ) (lowReflectionMask η S hS) 1 z)
      (CompletedHeight.normTwistedSource gaussianFixedWindow t) X
      (∏i : SelectedSlot J,if p i∣· then (1:ℂ) else 0)) using 1
  · congr 1
    ext p
    simp
  · rfl

theorem lowSelectedInverseRow_actual_reflected_energy (R : Finset Eis) (hR : ∀z∈R,z≠0) :
    (∑z∈R,‖lowSelectedInverseRow Finset.univ
      (lowSelectedWeight η (fun i=>canonicalSlotSupport <| T i) J W Y t)
      η S hS (lowSelectedIdeal (fun i=>canonicalSlotSupport <| T i) J) X t σ z‖^2)≤
    lowCorrectionEnergy*∑χ : RayCharacter,∑u : Eisˣ,∑I∈lowIdealRows R,
      ‖lowActualIdealPolynomial
        (fun i : SelectedSlot J=>lowPrimeIdealList <| lowPeriodPrimeList η S hS <| T i.val)
        (fun i I=>lowSingleSlotWeight η (W i.val) (Y i.val) t <| primaryGenerator I)
        (rowTwist (physicalRayPeriodicBase η S hS σ χ) (lowReflectionMask η S hS)
          (ConcretePrimeRowBridge.idealGenerator (1:EisIdeal)) <| u.val*ConcretePrimeRowBridge.idealGenerator I)
        (CompletedHeight.normTwistedSource gaussianFixedWindow t) X‖^2 := by
  simp_rw [lowSelectedInverseRow_actual_ideal η S hS hbad T hT hout hdis J W Y X t σ]
  apply fixed_correction_energy R ProbeCompleted.correctionCoeff _ |>.trans
  apply mul_le_mul_of_nonneg_left _ lowCorrectionEnergy_nonneg
  apply Finset.sum_le_sum
  intro χ hχ
  exact low_element_rowTwist_energy R hR (physicalRayPeriodicBase η S hS σ χ)
    (lowReflectionMask η S hS) fun Ψ=>lowActualIdealPolynomial
      (fun i : SelectedSlot J=>lowPrimeIdealList <| lowPeriodPrimeList η S hS <| T i.val)
      (fun i I=>lowSingleSlotWeight η (W i.val) (Y i.val) t <| primaryGenerator I) Ψ
      (CompletedHeight.normTwistedSource gaussianFixedWindow t) X

end OAI.SevenEighths.ProbePhysical
