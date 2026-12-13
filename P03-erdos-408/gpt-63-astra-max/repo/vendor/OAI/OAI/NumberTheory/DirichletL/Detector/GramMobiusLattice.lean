module

public import OAI.NumberTheory.DirichletL.Detector.GramIdealDilation

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeGramCommon

section
open scoped Classical
open ProbePhysical CanonicalQuadraticSieve CompletedGauss RayFourExpansion
open CenteredMomentSupportedCorrelation

abbrev PrimaryElement := {n : Eis // Supported ⟮n⟯ ∧ λ₀^2∣n-1}

def primaryIdealEquiv : SupportedIdeal≃PrimaryElement where
  toFun I := ⟨primaryGenerator I.val,supported_span_primaryGenerator_iff _ |>.mpr I.property,
    primaryGenerator_spec _ (supported_primaryGenerator_ne_zero _ I.property) |>.2⟩
  invFun n := ⟨⟮n.val⟯,n.property.1⟩
  left_inv I := Subtype.ext (primaryGenerator_spec _ <| supported_primaryGenerator_ne_zero _ I.property).1
  right_inv n := Subtype.ext <| primaryGenerator_span n.val (supported_element_ne_zero _ n.property.1) n.property.2

lemma primaryCoefficient_nonzero_supported (S : EisIdeals) (hS : ∀p∈S,p.IsMaximal)
    (hbad : fixedBadPrimes⊆S) (σ : RayRing) (n : Eis) (hn : primaryCoefficient S hS σ n≠0) :
    Supported ⟮n⟯ ∧ λ₀^2∣n-1 := by
  have hp : λ₀^2∣n-1 := by
    by_contra h
    exact hn <| by simp [primaryCoefficient,h]
  have hc : IsCoprime (calibrationForSet S hS).generator n := by
    by_contra h
    exact hn <| by rw [primaryCoefficient,ite_eq_left hp,gramCoefficientExtension_zero S hS σ n h]
  have hb := calibration_generator_bad S hS hbad
  exact ⟨supported_of_coprime_bad _ n hb.1 hb.2 hc,hp⟩

section
variable (S : EisIdeals) (hS : ∀p∈S,p.IsMaximal) (hbad : fixedBadPrimes⊆S) (σ : RayRing)
  (A n : Eis) (hA : λ₀^2∣A-1)
include hA

lemma primary_factor_right (hAn : λ₀^2∣A*n-1) : λ₀^2∣n-1 := by
  convert (dvd_sub hAn <| hA.mul_right n) using 1 ; ring

include hbad in
lemma primaryCoefficient_residual (hn : primaryCoefficient S hS σ (A*n)≠0) :
    Supported ⟮n⟯ ∧ λ₀^2∣n-1 := by
  have hs := primaryCoefficient_nonzero_supported S hS hbad σ (A*n) hn
  exact ⟨supported_mul_iff _ _ |>.mp (by
    rw [Ideal.span_singleton_mul_span_singleton]
    exact hs.1) |>.2,primary_factor_right A n hA hs.2⟩

end

theorem primary_ideal_tsum (f : Eis→ℂ)
    (hz : ∀n,¬(Supported ⟮n⟯ ∧ λ₀^2∣n-1)→f n=0) :
    (∑'I : SupportedIdeal,f (primaryGenerator I.val))=∑'n : Eis,f n := by
  have he := primaryIdealEquiv.tsum_eq fun n =>f n.val
  change (∑'I : SupportedIdeal,f (primaryGenerator I.val))=∑'n : PrimaryElement,f n.val at he
  rw [he]
  exact tsum_subtype_eq_of_support_subset <| by intro n hn;by_contra h;exact hn <| hz n h

theorem primary_ideal_pair_tsum (f : Eis→Eis→ℂ)
    (hl : ∀n m,¬(Supported ⟮n⟯ ∧ λ₀^2∣n-1)→f n m=0)
    (hr : ∀n m,¬(Supported ⟮m⟯ ∧ λ₀^2∣m-1)→f n m=0) :
    (∑'I : SupportedIdeal,∑'J : SupportedIdeal,f (primaryGenerator I.val) (primaryGenerator J.val))=
      ∑'n : Eis,∑'m : Eis,f n m := by
  have hinner (n : Eis) :=
    primary_ideal_tsum (f n) <| hr n
  simp_rw [hinner]
  apply primary_ideal_tsum (∑'m : Eis,f · m)
  intro n hn
  simp [*]

end
open scoped Classical
open CanonicalQuadraticSieve CompletedGauss RayFourExpansion
variable {ι : Type*} [Fintype ι]

section
variable (S : EisIdeals) (hS : ∀p∈S,p.IsMaximal) (hbad : fixedBadPrimes⊆S) (σ : RayRing)
  (C k d : Eis) (hCd : λ₀^2∣C*d-1) (u : Eisˣ) (a b : ℕ) (r : Eis) (hr : Supported ⟮r⟯)
  (P : ι→EisIdeal) [∀i,P i |>.IsMaximal] (hg : ∀i,λ₀∉P i) (c : ι→ℕ)
include hbad hCd

lemma jointExtension_zero_off_primary_left
    (n m : Eis) (hn : ¬(Supported ⟮n⟯ ∧ λ₀^2∣n-1)) :
    jointExtension S hS σ C k u a b r hr P hg c (d*n) (d*m)=0 := by
  simp only [jointExtension,jointFixed,show primaryCoefficient S hS σ (C*(d*n))=0 by
    by_contra h
    apply hn
    apply primaryCoefficient_residual S hS hbad σ (C*d) n hCd
    simpa only [mul_assoc] using h,zero_mul]

lemma jointExtension_zero_off_primary_right
    (n m : Eis) (hm : ¬(Supported ⟮m⟯ ∧ λ₀^2∣m-1)) :
    jointExtension S hS σ C k u a b r hr P hg c (d*n) (d*m)=0 := by
  simp only [jointExtension,jointFixed,show primaryCoefficient S hS σ (C*(d*m))=0 by
    by_contra h
    apply hm
    apply primaryCoefficient_residual S hS hbad σ (C*d) m hCd
    simpa only [mul_assoc] using h,star_zero,mul_zero,zero_mul]

theorem jointExtension_ideal_lattice (W : Eis→Eis→ℂ) :
    (∑'I : SupportedIdeal,∑'J : SupportedIdeal,
      jointExtension S hS σ C k u a b r hr P hg c (d*primaryGenerator I.val) (d*primaryGenerator J.val)*
        W (primaryGenerator I.val) (primaryGenerator J.val))=
      ∑'n : Eis,∑'m : Eis,jointExtension S hS σ C k u a b r hr P hg c (d*n) (d*m)*W n m := by
  apply primary_ideal_pair_tsum fun n m=>jointExtension S hS σ C k u a b r hr P hg c (d*n) (d*m)*W n m
  · intro n m hn
    rw [jointExtension_zero_off_primary_left S hS hbad σ C k d hCd u a b r hr P hg c n m hn,zero_mul]
  · intro n m hm
    rw [jointExtension_zero_off_primary_right S hS hbad σ C k d hCd u a b r hr P hg c n m hm,zero_mul]

end

lemma primary_product (C d : Eis) (hC : λ₀^2∣C-1) (hd : λ₀^2∣d-1) : λ₀^2∣C*d-1 := by
  convert (dvd_add (hC.mul_right d) hd) using 1 ; ring

end OAI.SevenEighths.ProbeGramCommon
