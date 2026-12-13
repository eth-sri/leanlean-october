/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.ClassGroup.TwoTorsion
import CCDN.ClassGroup.DiscriminantPrimeIdealCover
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.ClassGroup.ExtendedHom
import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-! # Exceptional square generators

If `I² = (β)` with β in the subfield F, write its principal ideal downstairs
as `A² R` with R squarefree. Every prime of R ramifies, since its multiplicity
becomes even upstairs. For fixed R the possible classes of A form a coset of
the two-torsion downstairs, and determine the class of I. -/

@[expose] public section
namespace CCDN
noncomputable section
open NumberField UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K] (F : Type*) [Field F] [NumberField F]
  [Algebra F K]

private theorem prime_under_cover (J : Ideal (𝓞 K)) (A R : Ideal (𝓞 F))
    (hA : A ≠ 0) (hR : R ≠ 0) (hs : Squarefree R)
    (he : J ^ 2 = A.map (algebraMap (𝓞 F) (𝓞 K)) ^ 2 * R.map (algebraMap (𝓞 F) (𝓞 K)))
    {P : Ideal (𝓞 F)} (hP : P ∈ normalizedFactors R) :
    ∃ Q ∈ discriminantPrimeIdealCover K, Q.under (𝓞 F) = P := by
  classical
  let φ := algebraMap (𝓞 F) (𝓞 K)
  have hp := prime_of_normalized_factor P hP
  have := Ideal.isPrime_of_prime hp
  obtain ⟨Q, _, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P
    (⊥ : Ideal (𝓞 K)) (by rw [Ideal.under_bot]; exact bot_le)
  have : Q.LiesOver P := ⟨hQP.symm⟩
  have hQ0 : Q ≠ ⊥ := by
    rintro rfl
    rw [Ideal.under_bot] at hQP
    exact hp.ne_zero hQP.symm
  refine ⟨Q, mem_cover_of_ramified K F Q hQ0 ?_, hQP⟩
  obtain ⟨T, rfl⟩ := dvd_of_mem_normalizedFactors hP
  have ht : T.map φ ≠ 0 := Ideal.map_ne_bot_of_ne_bot (right_ne_zero_of_mul hR)
  have hq : Q ∉ normalizedFactors (T.map φ) := by
    intro hm
    have htP : P ∣ T := Ideal.dvd_iff_le.mpr (hQP ▸
      Ideal.map_le_iff_le_comap.mp (Ideal.le_of_dvd (dvd_of_mem_normalizedFactors hm)))
    exact hp.not_isUnit (hs P (mul_dvd_mul_left _ htP))
  have hp0 : P.map φ ≠ 0 := Ideal.map_ne_bot_of_ne_bot hp.ne_zero
  have hh := congrArg (fun I : Ideal (𝓞 K) => (normalizedFactors I).count Q) he
  rw [Ideal.map_mul, normalizedFactors_mul (pow_ne_zero 2 (Ideal.map_ne_bot_of_ne_bot hA))
    (mul_ne_zero hp0 ht), normalizedFactors_mul hp0 ht, normalizedFactors_pow,
    normalizedFactors_pow, Multiset.count_add, Multiset.count_add, Multiset.count_nsmul,
    Multiset.count_nsmul, Multiset.count_eq_zero.mpr hq] at hh
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count P Q hp0]
  intro h
  rw [h] at hh
  omega

omit [NumberField K] in
private lemma downstairs (J : (Ideal (𝓞 K))⁰) (x : 𝓞 F)
    (hJ : (J : Ideal (𝓞 K))^2 = Ideal.span {algebraMap (𝓞 F) (𝓞 K) x}) :
    ∃ A R : (Ideal (𝓞 F))⁰, Squarefree (R : Ideal (𝓞 F)) ∧
      ClassGroup.mk0 A ^ 2 * ClassGroup.mk0 R = 1 ∧
      (J : Ideal (𝓞 K))^2 = (A : Ideal (𝓞 F)).map (algebraMap (𝓞 F) (𝓞 K)) ^ 2 *
        (R : Ideal (𝓞 F)).map (algebraMap (𝓞 F) (𝓞 K)) := by
  obtain ⟨A,R,h,hs⟩ := exists_sq_mul_squarefree (Ideal.span {x})
  have hx : A ^ 2 * R ≠ 0 := by
    rw [h]
    intro hz
    have : x = 0 := Ideal.span_singleton_eq_bot.mp hz
    subst x
    rw [map_zero, Ideal.span_singleton_eq_bot.mpr rfl] at hJ
    exact pow_ne_zero 2 (mem_nonZeroDivisors_iff_ne_zero.mp J.property) hJ
  refine ⟨⟨A, mem_nonZeroDivisors_iff_ne_zero.mpr
    (by rintro rfl; simp at hx)⟩, ⟨R, mem_nonZeroDivisors_iff_ne_zero.mpr
      (right_ne_zero_of_mul hx)⟩, hs, ?_, ?_⟩
  · rw [← map_pow, ← map_mul]
    apply (ClassGroup.mk0_eq_one_iff _).mpr
    exact ⟨x,h⟩
  · change _ = A.map _ ^ 2 * R.map _
    rw [← Ideal.map_pow, ← Ideal.map_mul, h, Ideal.map_span, Set.image_singleton, hJ]

private theorem square_class_fiber {A I : Type*} [CommGroup A] [Finite A] [Fintype I]
    (a : I → A) (h : ∀ i j, (a i)^2 = (a j)^2) (hi : Function.Injective a) :
    Fintype.card I ≤ Nat.card (powMonoidHom 2 : A →* A).ker := by
  cases isEmpty_or_nonempty I with
  | inl => simp
  | inr hi' =>
    obtain ⟨i⟩ := hi'
    let b (j : I) : (powMonoidHom 2 : A →* A).ker :=
      ⟨a j / a i, show (a j / a i)^2 = 1 by rw [div_pow, h j i, div_self']⟩
    rw [← Nat.card_eq_fintype_card]
    apply Nat.card_le_card_of_injective b
    intro j k e
    exact hi (div_left_inj.mp (congrArg Subtype.val e))

/-- Distinct ideal classes whose square generators come from `F`. -/
theorem subfield_square_classes_card {I : Type*} [Fintype I]
    (J : I → (Ideal (𝓞 K))⁰) (hi : Function.Injective fun i => ClassGroup.mk0 (J i))
    (h : ∀ i, ∃ x : 𝓞 F, (J i : Ideal (𝓞 K))^2 = Ideal.span {algebraMap (𝓞 F) (𝓞 K) x}) :
    Fintype.card I ≤ classGroupTwoTorsionCard F *
      2 ^ (Module.finrank ℚ K * (discr K).natAbs.primeFactors.card) := by
  classical
  choose x hx using h
  choose A R hs hc hm using fun i => downstairs K F (J i) (x i) (hx i)
  let S := (discriminantPrimeIdealCover K).image (Ideal.under (𝓞 F))
  let t i := (normalizedFactors (R i : Ideal (𝓞 F))).toFinset
  have hr i : (R i : Ideal (𝓞 F)) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (R i).property
  have hsize : (Finset.univ.image t).card ≤ 2 ^ (Module.finrank ℚ K *
      (discr K).natAbs.primeFactors.card) := by
    apply le_trans (b := S.powerset.card)
    · apply Finset.card_le_card
      intro u hu
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      apply Finset.mem_powerset.mpr
      intro P hP
      exact Finset.mem_image.mpr (prime_under_cover K F _ _ _
        (mem_nonZeroDivisors_iff_ne_zero.mp (A i).property) (hr i) (hs i) (hm i)
        (Multiset.mem_toFinset.mp hP))
    rw [Finset.card_powerset]
    exact Nat.pow_le_pow_right (by decide) (Finset.card_image_le.trans
      (discriminantPrimeIdealCover_card_le K))
  have ht (i j : I) (e : t i = t j) : R i = R j := by
    have he (k : I) : (t k).val.prod = (R k : Ideal (𝓞 F)) := by
      unfold t
      rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr
        ((squarefree_iff_nodup_normalizedFactors (hr k)).mp (hs k)),
        Ideal.prod_normalizedFactors_eq_self (hr k)]
    exact Subtype.ext (by rw [← he, ← he, e])
  rw [Fintype.card]
  apply le_trans _ (Nat.mul_le_mul_left _ hsize)
  apply Finset.card_le_mul_card_image
  intro u _
  let U := Finset.univ.filter fun i => t i = u
  have he (i j : U) : R i = R j := ht i j
    ((Finset.mem_filter.mp i.property).2.trans (Finset.mem_filter.mp j.property).2.symm)
  rw [← Fintype.card_coe]
  apply square_class_fiber (A := ClassGroup (𝓞 F)) (fun i : U => ClassGroup.mk0 (A i))
  · intro i j
    apply mul_right_cancel (b := ClassGroup.mk0 (R i))
    rw [hc, he i j, hc]
  intro i j hA
  change ClassGroup.mk0 (A i) = ClassGroup.mk0 (A j) at hA
  let M := ClassGroup.extendedIdeal (𝓞 F) (𝓞 K)
  have hM : ClassGroup.mk0 (M (A i)) = ClassGroup.mk0 (M (A j)) := by
    rw [← ClassGroup.extendedHom_mk0, ← ClassGroup.extendedHom_mk0, hA]
  have hIJ : J i * M (A j) = J j * M (A i) := by
    apply Subtype.ext
    apply integralIdeal_pow_injective (m := 2) (by decide)
    change ((J i : Ideal (𝓞 K)) * (A j : Ideal (𝓞 F)).map _)^2 =
      ((J j : Ideal (𝓞 K)) * (A i : Ideal (𝓞 F)).map _)^2
    rw [mul_pow, mul_pow, hm, hm, he i j]
    ring
  apply Subtype.ext
  apply hi
  have h' := congrArg ClassGroup.mk0 hIJ
  rw [map_mul, map_mul, hM] at h'
  exact mul_right_cancel h'

end
end CCDN
