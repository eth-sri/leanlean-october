module

public import OAI.NumberTheory.DirichletL.Detector.GramGcdSource
public import OAI.NumberTheory.DirichletL.Detector.LowPuncture

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbeGramCommon

open ProbePhysical CanonicalQuadraticSieve CompletedGauss RayFourExpansion CenteredMomentSupportedCorrelation

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

abbrev PrimaryElement := {n : O // Supported (Ideal.span {n}) ∧ λ₀^2∣n-1}

def primaryIdealEquiv : SupportedIdeal≃PrimaryElement where
  toFun I := ⟨primaryGenerator I.val,(supported_span_primaryGenerator_iff _).mpr I.property,
    (primaryGenerator_spec _ (supported_primaryGenerator_ne_zero _ I.property)).2⟩
  invFun n := ⟨Ideal.span {n.val},n.property.1⟩
  left_inv I := Subtype.ext (primaryGenerator_spec _ (supported_primaryGenerator_ne_zero _ I.property)).1
  right_inv n := Subtype.ext (primaryGenerator_span n.val (supported_element_ne_zero _ n.property.1) n.property.2)

lemma primaryCoefficient_residual (S : Finset Id) (hS : ∀p∈S,p.IsMaximal)
    (hbad : fixedBadPrimes⊆S) (σ) (A n : O) (hA : λ₀^2∣A-1)
    (hn : primaryCoefficient S hS σ (A*n)≠0) :
    Supported (Ideal.span {n}) ∧ λ₀^2∣n-1 := by
  have hs := show Supported (Ideal.span { A * n }) ∧ λ₀^2∣ A * n -1 by
      have hp : λ₀^2∣ A * n -1 := by
        by_contra h
        exact hn (by simp [primaryCoefficient,h])
      have hc : IsCoprime (calibrationForSet S hS).generator (A * n) := by
        by_contra h
        exact hn (by rw [primaryCoefficient,ite_eq_left hp, show gramCoefficientExtension S hS σ (A * n)=0 by
            unfold gramCoefficientExtension
            split_ifs
            · rw [gramPeriodicMonoid_zero _ _ _ _ h,mul_zero]
            · rfl])
      have hb := calibration_generator_bad S hS hbad
      exact ⟨supported_of_coprime_bad _ (A * n) hb.1 hb.2 hc,hp⟩
  exact ⟨((supported_mul_iff _ _).mp (by
      rw [Ideal.span_singleton_mul_span_singleton]
      exact hs.1)).2,by
          convert dvd_sub hs.2 (hA.mul_right n) using 1
          ring⟩

theorem primary_ideal_tsum (f : O→ℂ)
    (hz : ∀n,¬(Supported (Ideal.span {n}) ∧ λ₀^2∣n-1)→f n=0) :
    ∑'I : SupportedIdeal,f (primaryGenerator I.val) =∑'n : O,f n := by
  have he := primaryIdealEquiv.tsum_eq (fun n=>f n.val)
  change ∑'I : SupportedIdeal,f (primaryGenerator I.val) =∑'n : PrimaryElement,f n.val at he
  rw [he]
  exact tsum_subtype_eq_of_support_subset (by intro n hn;by_contra h;exact hn (hz n h))

theorem primary_ideal_pair_tsum (f : O→O→ℂ)
    (hl : ∀n m,¬(Supported (Ideal.span {n}) ∧ λ₀^2∣n-1)→f n m=0)
    (hr : ∀n m,¬(Supported (Ideal.span {m}) ∧ λ₀^2∣m-1)→f n m=0) :
    ∑'I : SupportedIdeal,∑'J : SupportedIdeal,f (primaryGenerator I.val) (primaryGenerator J.val) =
      ∑'n : O,∑'m : O,f n m := by
  have hinner (n : O) : ∑'J : SupportedIdeal,f n (primaryGenerator J.val) =∑'m : O,f n m :=
    by grind [primary_ideal_tsum]
  simp_rw [hinner]
  apply primary_ideal_tsum (fun n=>∑'m : O,f n m)
  intro n hn
  simp only [hl n _ hn,tsum_zero]
