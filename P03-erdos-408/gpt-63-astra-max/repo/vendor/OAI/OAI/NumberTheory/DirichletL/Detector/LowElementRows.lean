module

public import OAI.NumberTheory.DirichletL.Detector.LowSlotWeights
public import OAI.NumberTheory.DirichletL.Reflection.Canonical
public import OAI.NumberTheory.DirichletL.Detector.LowGramFixedCoefficient
public import OAI.NumberTheory.DirichletL.Detector.PrincipalSplit
public import OAI.NumberTheory.DirichletL.Detector.FiniteProductX

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

section
open scoped Classical
open CompletedGauss CanonicalQuadraticSieve

def canonicalSlotSupport (T : Finset PrimeIdeal) : Finset Eis :=
  T.image fun P=>primaryGenerator P.val

lemma primaryPrime_injective {P Q : PrimeIdeal} (hP : Supported P.val) (hQ : Supported Q.val)
    (h : primaryGenerator P.val=primaryGenerator Q.val) : P=Q := by
  apply Subtype.ext
  have hh := congrArg (⟮·⟯) h
  simpa only [span_primaryGenerator_of_supported _ hP,span_primaryGenerator_of_supported _ hQ] using hh

section
variable (T : Finset PrimeIdeal) (hT : ∀P∈T,Supported P.val)
include hT

lemma canonicalSlotSupport_nonzero
    (a : Eis) (ha : a∈canonicalSlotSupport T) : a≠0 := by
  obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp ha
  exact supported_primaryGenerator_ne_zero P.val <| hT P hP

def canonicalSlotEquiv :
    ↥T ≃ ↥(canonicalSlotSupport T) :=
  Equiv.ofBijective
    (fun P=>⟨primaryGenerator P.val.val,Finset.mem_image.mpr ⟨P.val,P.property,rfl⟩⟩)
    ⟨by
      intro P Q h
      apply Subtype.ext
      exact primaryPrime_injective (hT P.val P.property) (hT Q.val Q.property) <| congrArg Subtype.val h,by
      intro a
      obtain ⟨P,hP,he⟩ := Finset.mem_image.mp a.property
      exact ⟨⟨P,hP⟩,Subtype.ext he⟩⟩

variable (P : T)

@[simp] lemma canonicalSlotEquiv_val : (canonicalSlotEquiv T hT P).val=primaryGenerator P.val.val := rfl

lemma canonicalSlotEquiv_span : ⟮(canonicalSlotEquiv T hT P).val⟯=P.val.val :=
  span_primaryGenerator_of_supported _ <| hT P.val P.property

lemma canonicalSlotEquiv_norm : elementNorm (canonicalSlotEquiv T hT P).val=𝒩 P.val.val :=
  primaryTuple_norm P.val <| hT P.val P.property

end

section
variable {K : ℕ}

section
variable (T : Fin K→Finset PrimeIdeal) (hT : ∀i P,P∈T i→Supported P.val)
include hT

def canonicalTupleEquiv :
    (∀i,↥(T i)) ≃ (∀i,↥(canonicalSlotSupport <| T i)) :=
  Equiv.piCongrRight fun i=>canonicalSlotEquiv (T i) <| hT i

variable (W : Fin K→ℝ→ℂ) (Y : Fin K→ℝ) (F : (Fin K→Eis)→ℂ)

theorem sum_canonical_element_tuples :
    (∑p : (∀i,↥(canonicalSlotSupport <| T i)),F (fun i=>p i |>.val))=
      ∑P : (∀i,↥(T i)),F (fun i=>primaryGenerator (P i).val.val) := canonicalTupleEquiv T hT |>.sum_comp (fun p=>F fun i=>p i |>.val) |>.symm

theorem sum_canonical_weighted_tuples :
    (∑p : (∀i,↥(canonicalSlotSupport <| T i)),
      (∏i,W i (elementNorm (p i).val/Y i))*F (fun i=>p i |>.val))=
      ∑P : (∀i,↥(T i)),(∏i,W i (𝒩 (P i).val.val/Y i))*
        F (fun i=>primaryGenerator (P i).val.val) := by
  rw [sum_canonical_element_tuples T hT fun p=>(∏i,W i (elementNorm (p i)/Y i))*F p]
  apply Finset.sum_congr rfl
  intro P hP
  simp only [primaryTuple_norm (P _).val <| hT _ _ (P _).property]

end

section
variable (slots : Fin K→Finset Eis) (J : Finset <| Fin K) (b : LowSelectedTuple slots J)

lemma lowSelectedIdeal_eq_product :
    lowSelectedIdeal slots J b=∏i : SelectedSlot J,⟮(b i).val⟯ := by
  exact map_prod CanonicalRowCompletion.principalIdealHom _ _

variable (hcop : Pairwise fun i j : SelectedSlot J=>IsCoprime ⟮(b i).val⟯ ⟮(b j).val⟯)
  (A : EisIdeal)
include hcop

lemma lowSelectedIdeal_dvd_iff : lowSelectedIdeal slots J b∣A ↔ ∀i : SelectedSlot J,⟮(b i).val⟯∣A := by
  rw [lowSelectedIdeal_eq_product]
  constructor
  · intro h i
    exact Finset.dvd_prod_of_mem (fun i =>⟮(b i).val⟯) (Finset.mem_univ i) |>.trans h
  · exact Fintype.prod_dvd_of_coprime hcop

lemma lowSelectedIdeal_mark :
    (if lowSelectedIdeal slots J b∣A then (1:ℂ) else 0)=
      ∏i : SelectedSlot J,if ⟮(b i).val⟯∣A then (1:ℂ) else 0 := by
  rw [lowSelectedIdeal_dvd_iff slots J b hcop]
  by_cases h : ∀i : SelectedSlot J,⟮(b i).val⟯∣A
  · simp [h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [ite_eq_right fun hall=>hi <| hall i]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi) |>.symm

end

variable (T : Fin K→Finset PrimeIdeal) (hT : ∀i P,P∈T i→Supported P.val)
include hT

section
variable (J : Finset <| Fin K) (b : LowSelectedTuple (fun i=>canonicalSlotSupport <| T i) J)
  (i : SelectedSlot J)

def lowCanonicalSelectedPrime : PrimeIdeal :=
  canonicalSlotEquiv (T i.val) (hT i.val) |>.symm (b i) |>.val

lemma lowCanonicalSelectedPrime_mem :
    lowCanonicalSelectedPrime T hT J b i∈T i.val :=
  canonicalSlotEquiv (T i.val) (hT i.val) |>.symm (b i) |>.property

lemma lowCanonicalSelectedPrime_span :
    ⟮(b i).val⟯=(lowCanonicalSelectedPrime T hT J b i).val := by
  simpa only [Equiv.apply_symm_apply,lowCanonicalSelectedPrime] using (canonicalSlotEquiv_span (T i.val) (hT i.val)
    <| canonicalSlotEquiv (T i.val) (hT i.val) |>.symm <| b i)

end

variable (hdis : Pairwise fun i j=>Disjoint (T i) <| T j) (J : Finset <| Fin K)
  (b : LowSelectedTuple (fun i=>canonicalSlotSupport <| T i) J)
include hdis

lemma lowCanonicalSelectedPrime_injective :
    Function.Injective <| lowCanonicalSelectedPrime T hT J b := by
  intro i j hij
  apply Subtype.ext
  by_contra hne
  exact Finset.disjoint_left.mp (hdis hne) (lowCanonicalSelectedPrime_mem T hT J b i)
    <| hij.symm ▸ lowCanonicalSelectedPrime_mem T hT J b j

lemma lowCanonicalSelected_coprime :
    Pairwise fun i j : SelectedSlot J=>IsCoprime ⟮(b i).val⟯ ⟮(b j).val⟯ := by
  intro i j hij
  rw [lowCanonicalSelectedPrime_span T hT J b i,lowCanonicalSelectedPrime_span T hT J b j]
  exact primeIdeal_coprime _ _ fun h=>hij <| lowCanonicalSelectedPrime_injective T hT hdis J b h

end
open RayFourExpansion

def lowCorrectionEnergy : ℝ := ∑χ : RayCharacter,‖ProbeCompleted.correctionCoeff χ‖^2

lemma lowCorrectionEnergy_nonneg : 0≤lowCorrectionEnergy :=
  Finset.sum_nonneg fun _ _=>sq_nonneg _

lemma fixed_correction_energy {ι κ : Type*} [Fintype ι] (R : Finset κ) (c : ι→ℂ) (F : ι→κ→ℂ) :
    (∑m∈R,‖∑χ : ι,c χ*F χ m‖^2)≤
      (∑χ : ι,‖c χ‖^2)*∑χ : ι,∑m∈R,‖F χ m‖^2 := by
  calc
    _≤∑m∈R,(∑χ : ι,‖c χ‖^2)*(∑χ : ι,‖F χ m‖^2) := by
      apply Finset.sum_le_sum
      intro m hm
      exact le_trans (by
          apply sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _=>by positivity) |>.mpr
          simpa using norm_sum_le Finset.univ fun χ=>c χ*F χ m)
        <| Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _=_ := by rw [←Finset.mul_sum,Finset.sum_comm]

end

section
open scoped Classical
open CanonicalRowCompletion CanonicalQuadraticSieve

section
variable (η : HeckeFamily.Character) (C : CalibrationData)
  (D : GoodMaskRowData C.generator 1 C.generator)

lemma lowCalibrationGood_dvd : D.numeratorGood∣C.generator := by
  refine ⟨D.numeratorUnit.val*λ₀^D.numeratorLambda*(2:Eis)^D.numeratorTwo,?_⟩
  have hh := D.numeratorFactor
  simp only [one_pow,one_mul] at hh
  change C.generator=D.numeratorUnit.val*λ₀^D.numeratorLambda*(2:Eis)^D.numeratorTwo*D.numeratorGood at hh
  exact hh.trans <| by ring

theorem lowBaseModulus_coprime (hLam : λ₀∣C.generator) (h2 : (2:Eis)∣C.generator)
    (n : Eis) (hcn : IsCoprime C.generator n) (hη : HeckeFamily.elementCoeff η n≠0) :
    IsCoprime ⟮n⟯ <| lowBaseModulus η C C.generator D*⟮(72:Eis)⟯ := by
  have heta :=
    IdealCharacter.isUnit_mk_iff_isCoprime _ _ |>.mp <| MulChar.apply_ne_zero_iff.mp hη
  have hcal :=
    Ideal.isCoprime_span_singleton_iff _ _ |>.mpr hcn.symm
  have hgood :=
    Ideal.isCoprime_span_singleton_iff _ _ |>.mpr
      (hcn.of_isCoprime_of_dvd_left <| lowCalibrationGood_dvd C D).symm
  have htwo := hcn.of_isCoprime_of_dvd_left h2 |>.symm
  have hs := supported_of_coprime_bad C.generator n hLam h2 hcn
  have hseventy : IsCoprime n (72:Eis) := by
    convert (htwo.pow_right : IsCoprime n ((2:Eis)^3)).mul_right (ShortDraftCRT.nine_coprime_of_not_lambda_dvd n (supported_span_iff n |>.mp hs).1).symm using 1 ;norm_num
  have h72 :=
    Ideal.isCoprime_span_singleton_iff _ _ |>.mpr hseventy
  have h4 : IsCoprime ⟮n⟯ ⟮(4:Eis)⟯ := by
    apply Ideal.isCoprime_span_singleton_iff _ _ |>.mpr
    convert htwo.pow_right (n:=2) using 1 ;norm_num
  unfold lowBaseModulus calibrationRowModulus
  exact (heta.mul_right <| hcal.mul_right
    (((isCoprime_one_right).mul_right hcal).mul_right h72 |>.mul_right hgood)).mul_right h4 |>.mul_right h72

end

theorem lowSingleSlotWeight_zero_of_period (η : HeckeFamily.Character)
    (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal) (hbad : fixedBadPrimes⊆S)
    (W : ℝ→ℂ) (P t : ℝ) (n : Eis) (hcn : IsCoprime (calibrationForSet S hS).generator n)
    (hperiod : ¬IsCoprime ⟮n⟯
      (lowBaseModulus η (calibrationForSet S hS) (calibrationForSet S hS).generator
        (calibrationLowData S hS)*⟮(72:Eis)⟯)) :
    lowSingleSlotWeight η W P t n=0 := by
  simp [lowSingleSlotWeight,show HeckeFamily.elementCoeff η n=0 by
    by_contra hh
    exact hperiod <| lowBaseModulus_coprime η _ _ (calibration_generator_bad S hS hbad).1
      (calibration_generator_bad S hS hbad).2 n hcn hh]

end
open scoped Classical
open ConcretePrimeRowBridge

local instance : Fintype Eisˣ := @Fintype.ofFinite _ PrimaryIdealUnitReindex.finite_units

def lowElementRowPoint (m : Eis) : Eisˣ×EisIdeal :=
  (InitialMeanSquare.sourceLabelUnit m,⟮m⟯)

def lowIdealRowElement (p : Eisˣ×EisIdeal) : Eis := p.1.val*idealGenerator p.2

lemma lowIdealRowElement_point (m : Eis) : lowIdealRowElement (lowElementRowPoint m)=m :=
  InitialMeanSquare.sourceLabelUnit_spec m |>.symm

lemma lowElementRowPoint_injective : Function.Injective lowElementRowPoint :=
  Function.LeftInverse.injective lowIdealRowElement_point

section
variable (R : Finset Eis)

def lowIdealRows : EisIdeals := R.image fun m=>⟮m⟯

lemma lowIdealRows_nonzero (hR : ∀m∈R,m≠0) (I : EisIdeal) (hI : I∈lowIdealRows R) : I≠0 := by
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hI
  exact Ideal.span_singleton_eq_bot.not.mpr <| hR m hm

lemma lowIdealRows_norm_bound (Q : ℝ) (hR : ∀m∈R,elementNorm m≤Q)
    (I : EisIdeal) (hI : I∈lowIdealRows R) : 𝒩 I≤Q := by
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hI
  exact hR m hm

theorem low_element_energy_le_units (_hR : ∀m∈R,m≠0) (F : Eis→ℂ) :
    (∑m∈R,‖F m‖^2)≤∑u : Eisˣ,∑I∈lowIdealRows R,‖F <| u.val*idealGenerator I‖^2 := by
  let P : Finset (Eisˣ×EisIdeal) := Finset.univ×ˢlowIdealRows R
  have hsub : R.image lowElementRowPoint⊆P := by
    intro p hp
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_image.mpr ⟨m,hm,rfl⟩⟩
  rw [show (∑m∈R,‖F m‖^2)=∑p∈R.image lowElementRowPoint,‖F <| lowIdealRowElement p‖^2 by
    rw [Finset.sum_image fun m _ n _ h=>lowElementRowPoint_injective h]
    simp only [lowIdealRowElement_point]]
  simpa only [P,Finset.sum_product,lowIdealRowElement] using (Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun p _ _=>sq_nonneg ‖F <| lowIdealRowElement p‖)

end

section
variable (F : (Eis→*ℂ)→ℝ) (Ψ : Eis→*ℂ) (m : Eis)

lemma low_rowTwist_label_one (u : Eisˣ) (I : EisIdeal) :
    CanonicalRowCompletion.rowTwist Ψ m 1 (u.val*idealGenerator I)=
      CanonicalRowCompletion.rowTwist Ψ m (idealGenerator (1:EisIdeal))
        ((InitialMeanSquare.sourceLabelUnit 1^4*u).val*idealGenerator I) := by
  have harg : m^6*idealGenerator (1:EisIdeal)^4*
      ((InitialMeanSquare.sourceLabelUnit 1^4*u).val*idealGenerator I)=m^6*1^4*(u.val*idealGenerator I) := by
    simp only [Units.val_mul,Units.val_pow_eq_pow_val,one_pow]
    trans m^6*((InitialMeanSquare.sourceLabelUnit (1:Eis)).val*idealGenerator (1:EisIdeal))^4*(u.val*idealGenerator I)
    · ring
    · rw [show (InitialMeanSquare.sourceLabelUnit (1:Eis)).val*idealGenerator (1:EisIdeal)=1 by
        simpa only [Ideal.span_singleton_one,Ideal.one_eq_top] using InitialMeanSquare.sourceLabelUnit_spec (1:Eis) |>.symm];ring
  unfold CanonicalRowCompletion.rowTwist
  rw [harg]

lemma low_units_label_one_sum (I : EisIdeal) :
    (∑u : Eisˣ,F (CanonicalRowCompletion.rowTwist Ψ m 1 <| u.val*idealGenerator I))=
      ∑u : Eisˣ,F (CanonicalRowCompletion.rowTwist Ψ m (idealGenerator (1:EisIdeal)) <| u.val*idealGenerator I) := by
  simp_rw [low_rowTwist_label_one]
  exact Equiv.sum_comp (Equiv.mulLeft <| InitialMeanSquare.sourceLabelUnit (1:Eis)^4)
    fun u =>F <| CanonicalRowCompletion.rowTwist Ψ m (idealGenerator (1:EisIdeal)) <| u.val*idealGenerator I

end

lemma low_element_rowTwist_energy (R : Finset Eis) (hR : ∀z∈R,z≠0)
    (Ψ : Eis→*ℂ) (m : Eis) (F : (Eis→*ℂ)→ℂ) :
    (∑z∈R,‖F <| CanonicalRowCompletion.rowTwist Ψ m 1 z‖^2)≤
      ∑u : Eisˣ,∑I∈lowIdealRows R,
        ‖F <| CanonicalRowCompletion.rowTwist Ψ m (idealGenerator (1:EisIdeal)) <| u.val*idealGenerator I‖^2 := by
  apply low_element_energy_le_units R hR (fun z=>F <| CanonicalRowCompletion.rowTwist Ψ m 1 z) |>.trans_eq
  rw [Finset.sum_comm,Finset.sum_comm (f:=fun (u : Eisˣ) (I : EisIdeal)=>
    ‖F <| CanonicalRowCompletion.rowTwist Ψ m (idealGenerator (1:EisIdeal)) <| u.val*idealGenerator I‖^2)]
  apply Finset.sum_congr rfl
  intro I hI
  exact low_units_label_one_sum (‖F ·‖^2) Ψ m I

section
variable (a b : ℝ) (ha : 0<a) (hb : 0<b) (Q : ℝ) (hQ : 0<Q) (z : Eis)
  (hz : z∈lowNumeratorRows a b ha hb Q hQ)
include hz

lemma lowNumeratorRows_nonzero : z≠0 := by
  intro he
  have hh := lowNumeratorRows_mem a b ha hb Q hQ z |>.mp hz
  rw [he,elementNorm,Ideal.span_singleton_zero,Ideal.absNorm_bot,Nat.cast_zero,zero_div] at hh
  exact hh <| lowOuterCutoff_small a b ha 0 <| by positivity

lemma lowNumeratorRows_norm_bound : elementNorm z≤2*b*Q := by
  exact div_le_iff₀ hQ |>.mp (lowOuterCutoff_support a b ha hb <| lowNumeratorRows_mem a b ha hb Q hQ z |>.mp hz).2

end

lemma low_unit_card : Fintype.card Eisˣ=6 := by
  simpa using PrimaryIdealUnitReindex.card_units_eq_six

lemma sum_tuple_filter_zero {ι α : Type*} [Fintype ι] [DecidableEq α]
    (T : ι→Finset α) (good : ι→α→Prop) [∀i,DecidablePred <| good i]
    (c : ι→α→ℂ) (hc : ∀i a,a∈T i→¬good i a→c i a=0) (F : (ι→α)→ℂ) :
    (∑p : ∀i,T i,(∏i,c i (p i).val)*F (fun i=>p i |>.val))=
      ∑p : ∀i,T i |>.filter <| good i,(∏i,c i (p i).val)*F (fun i=>p i |>.val) := by
  let forget : (∀i,T i |>.filter <| good i)→(∀i,T i) := fun p i=>⟨p i |>.val,Finset.mem_filter.mp (p i).property |>.1⟩
  have hinj : Function.Injective forget := by
    intro p q h
    funext i
    exact Subtype.ext <| congrArg (fun a=> a i |>.val) h
  let H : (∀i,T i)→ℂ := fun p=>(∏i,c i (p i).val)*F (fun i=>p i |>.val)
  have hz (p : ∀i,T i) (hp : p∉Finset.univ.image forget) : H p=0 := by
    by_contra hh
    have hn : ∀i,good i (p i).val := by
      intro i
      by_contra hbad
      have hprod : (∏j,c j (p j).val)=0 := Finset.prod_eq_zero (Finset.mem_univ i) <| hc i (p i).val (p i).property hbad
      exact hh <| by grind
    let q : ∀i,T i |>.filter <| good i := fun i=>⟨p i |>.val,Finset.mem_filter.mpr ⟨p i |>.property,hn i⟩⟩
    exact hp <| Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩
  have he := Finset.sum_subset (Finset.subset_univ <| Finset.univ.image forget)
    fun p hp hnot=>hz p hnot
  rw [←he,Finset.sum_image fun p _ q _ h=>hinj h]

section
variable (η : HeckeFamily.Character) (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal)

def lowPeriodIdeal : EisIdeal :=
  lowBaseModulus η (calibrationForSet S hS) (calibrationForSet S hS).generator
    (calibrationLowData S hS)*⟮(72:Eis)⟯

lemma canonical_prime_calibration_coprime
    (P : PrimeIdeal) (hP : CanonicalQuadraticSieve.Supported P.val) (hout : P.val∉S) :
    IsCoprime (calibrationForSet S hS).generator <| CompletedGauss.primaryGenerator P.val := by
  apply calibrationForSet_coprime_of_excluded S hS
  intro Q hQ hdiv
  rw [span_primaryGenerator_of_supported P.val hP] at hdiv
  have hpmax := Ideal.isPrime_of_prime P.property |>.isMaximal P.property.ne_zero
  exact hout <| (Ideal.IsMaximal.eq_of_le hpmax (hS Q hQ).ne_top <| Ideal.dvd_iff_le.mp hdiv).symm ▸ hQ

end

section
variable (η : HeckeFamily.Character) (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal)
  (T : Finset PrimeIdeal)

def lowPeriodPrimeList : Finset PrimeIdeal :=
  T.filter fun P=>IsCoprime P.val <| lowPeriodIdeal η S hS

lemma lowPeriodPrimeList_subset :
    lowPeriodPrimeList η S hS T⊆T := Finset.filter_subset _ _

end

lemma lowPeriodPrimeList_disjoint {ι : Type*} (η : HeckeFamily.Character) (S : EisIdeals)
    (hS : ∀P∈S,P.IsMaximal) (T : ι→Finset PrimeIdeal)
    (hT : Pairwise fun i j=>Disjoint (T i) <| T j) :
    Pairwise fun i j=>Disjoint (lowPeriodPrimeList η S hS <| T i) <| lowPeriodPrimeList η S hS <| T j := fun i j hij => hT hij |>.mono (lowPeriodPrimeList_subset η S hS _) <| lowPeriodPrimeList_subset η S hS _

theorem low_canonical_polynomial_period_filter {ι : Type*} [Fintype ι]
    (η : HeckeFamily.Character) (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal)
    (hbad : CanonicalQuadraticSieve.fixedBadPrimes⊆S) (T : ι→Finset PrimeIdeal)
    (hT : ∀i P,P∈T i→CanonicalQuadraticSieve.Supported P.val)
    (hout : ∀i P,P∈T i→P.val∉S)
    (W : ι→ℝ→ℂ) (Y : ι→ℝ) (t : ℝ) (F : (ι→PrimeIdeal)→ℂ) :
    (∑p : ∀i,T i,(∏i,lowSingleSlotWeight η (W i) (Y i) t (CompletedGauss.primaryGenerator (p i).val.val))*F (fun i=>p i |>.val))=
      ∑p : ∀i,lowPeriodPrimeList η S hS <| T i,
        (∏i,lowSingleSlotWeight η (W i) (Y i) t (CompletedGauss.primaryGenerator (p i).val.val))*F (fun i=>p i |>.val) := by
  apply sum_tuple_filter_zero T (fun i P=>IsCoprime P.val <| lowPeriodIdeal η S hS)
    (fun i P=>lowSingleSlotWeight η (W i) (Y i) t <| CompletedGauss.primaryGenerator P.val) _ F
  intro i P hP hnot
  apply lowSingleSlotWeight_zero_of_period η S hS hbad (W i) (Y i) t _
    <| canonical_prime_calibration_coprime S hS P (hT i P hP) <| hout i P hP
  change ¬IsCoprime ⟮CompletedGauss.primaryGenerator P.val⟯ (lowPeriodIdeal η S hS)
  rwa [span_primaryGenerator_of_supported P.val <| hT i P hP]

open MeasureTheory CompletedGauss ProbeMellinBoundary PrincipalMellinResidues
open ProbeFiniteProductBounds

variable {K : ℕ} (η : HeckeFamily.Character) (S : EisIdeals) (hS : SourceExclusions S)
  (P : Fin K→PrimeIdeal) (hP : Function.Injective P) (hPS : ∀i,(P i).val∉S)
  (W0 W1 : 𝒮ℂ) (X Y Z : ℝ)
include hP hPS

lemma principalTuple_source_integrand (x w z : ℂ)
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    sourceMellinWeight W0 W1 X Y Z x w z*
      (∏i,(elementNorm <| primaryGenerator (P i).val:ℂ)^(z-1))*
      indexedCompensatedHigh η S (fun i=>primaryGenerator (P i).val) 1 x w z=
    sourceMultiplier W0 W1 X Y Z (η.excludePrimes S hS.prime) x
      (globalClosedCorrection η S x) (slotMultiplier η Finset.univ ({P ·}) (fun _ _=>1) x) w z*
      HeckeFamily.LFunction (fixedSourcePrincipal S hS.prime) (6*z)*
      HeckeFamily.LFunction (fixedSourcePrincipal S hS.prime) w := by
  have hnorm (i : Fin K) : (elementNorm <| primaryGenerator (P i).val:ℂ)=(Ideal.absNorm (P i).val:ℂ) := by
    rw [primaryTuple_norm (P i) <| outside_prime_supported S hS.bad (P i) <| hPS i]
    norm_cast
  rw [indexedCompensatedHigh_principal_continued η S hS P hP hPS x w z hx hw hz]
  unfold sourceMultiplier sourceMellinWeight
  simp only [hnorm,slotMultiplier,Finset.sum_singleton,one_mul,localMultiplier,
    Complex.ofReal_natCast,Finset.prod_mul_distrib]
  ring

theorem principalRowIntegral_eq_sourceMultiplier :
    principalRowIntegral η S (fun i=>primaryGenerator (P i).val) W0 W1 X Y Z=
      ((1/(2*Real.pi):ℝ):ℂ)^3*∫t : HeightSpace,
        sourceMultiplier W0 W1 X Y Z (η.excludePrimes S hS.prime) ((3:ℂ)+t.1.1*Complex.I)
          (globalClosedCorrection η S <| (3:ℂ)+t.1.1*Complex.I)
          (slotMultiplier η Finset.univ ({P ·}) (fun _ _=>1) <| (3:ℂ)+t.1.1*Complex.I)
          ((3:ℂ)+t.2*Complex.I) ((2:ℂ)+t.1.2*Complex.I)*
        HeckeFamily.LFunction (fixedSourcePrincipal S hS.prime) (6*((2:ℂ)+t.1.2*Complex.I))*
        HeckeFamily.LFunction (fixedSourcePrincipal S hS.prime) ((3:ℂ)+t.2*Complex.I) ∂heightMeasure := by
  unfold principalRowIntegral
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  exact principalTuple_source_integrand η S hS P hP hPS W0 W1 X Y Z
    ((3:ℂ)+t.1.1*Complex.I) ((3:ℂ)+t.2*Complex.I) ((2:ℂ)+t.1.2*Complex.I)
    (by simp)
    (by norm_num [Complex.add_re,Complex.mul_re])
    <| by norm_num [Complex.add_re,Complex.mul_re]

end OAI.SevenEighths.ProbePhysical
