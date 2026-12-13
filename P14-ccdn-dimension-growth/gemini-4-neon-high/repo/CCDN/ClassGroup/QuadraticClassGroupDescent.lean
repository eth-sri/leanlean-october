/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.ClassGroup.TwoTorsion
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import CCDN.Analysis.SmallDegreeSurfaceNumerics
import CCDN.ForMathlib.FieldTheory
import Mathlib.GroupTheory.Index
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.ClassGroup.ExtendedHom
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.QuasiFinite.Basic

@[expose] public section
namespace CCDN
noncomputable section
open NumberField Ideal
open scoped NumberField Pointwise nonZeroDivisors

private def fracAction {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (σ : R ≃+* R) : (FractionalIdeal R⁰ K)ˣ →* (FractionalIdeal R⁰ K)ˣ :=
  Units.map (FractionalIdeal.ringEquivOfRingEquiv K K σ).toMonoidHom

private lemma fracAction_principal {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (σ : R ≃+* R) (b : Kˣ) :
    fracAction (K := K) σ (toPrincipalIdeal R K b) =
      toPrincipalIdeal R K (Units.map (IsFractionRing.ringEquivOfRingEquiv σ : K ≃+* K).toMonoidHom b) :=
  Units.ext <| by
    simp only [fracAction, Units.coe_map, coe_toPrincipalIdeal]
    exact FractionalIdeal.ringEquivOfRingEquiv_spanSingleton K K σ b

private lemma classGroup_mk_principal {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (b : Kˣ) : ClassGroup.mk K (toPrincipalIdeal R K b) = 1 :=
  ClassGroup.mk_eq_one_iff.mpr <| by
    rw [coe_toPrincipalIdeal, FractionalIdeal.coe_spanSingleton]; exact ⟨⟨(b : K), rfl⟩⟩

private lemma frac_conjugate_coeIdeal {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (σ : R ≃+* R) (I : Ideal R) :
    FractionalIdeal.ringEquivOfRingEquiv K K σ (I : FractionalIdeal R⁰ K) =
      (I.map σ.toRingHom : FractionalIdeal R⁰ K) := by
  let : RingHomInvPair (σ : R →+* R) σ.symm := RingHomInvPair.of_ringEquiv σ
  let : RingHomInvPair (σ.symm : R →+* R) σ := RingHomInvPair.of_ringEquiv σ.symm
  ext x
  change x ∈ Submodule.map (IsFractionRing.semilinearEquivOfRingEquiv K K σ).toLinearMap (I : FractionalIdeal R⁰ K).val ↔ _
  rw [Submodule.mem_map]; constructor
  · rintro ⟨_, hy, rfl⟩
    obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hy
    exact (FractionalIdeal.mem_coeIdeal R⁰).mpr
      ⟨σ r, Ideal.mem_map_of_mem _ hr, (IsFractionRing.ringEquivOfRingEquiv_algebraMap σ r).symm⟩
  · intro hx
    obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hx
    obtain ⟨s, hs, rfl⟩ := (Ideal.mem_map_iff_of_surjective σ.toRingHom σ.surjective).mp hr
    exact ⟨algebraMap R K s, (FractionalIdeal.mem_coeIdeal R⁰).mpr ⟨s, hs, rfl⟩,
      IsFractionRing.ringEquivOfRingEquiv_algebraMap σ s⟩

private lemma quad_aut_eq_one_or {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] (hd : Module.finrank F K = 2)
    (σ : K ≃ₐ[F] K) (hσ : σ ≠ 1) (τ : K ≃ₐ[F] K) : τ = 1 ∨ τ = σ := by
  classical
  let : Algebra.IsQuadraticExtension F K := ⟨hd⟩
  have hc : Fintype.card (K ≃ₐ[F] K) = 2 := by rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hd]
  by_cases hτ : τ = 1
  · exact Or.inl hτ
  · exact Or.inr <| Finset.card_le_one.mp
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ (1 : K ≃ₐ[F] K)), Finset.card_univ, hc]) _ (by simp [hτ]) _ (by simp [hσ])

private lemma quad_aut_involutive {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] (hd : Module.finrank F K = 2)
    (σ : K ≃ₐ[F] K) : Function.Involutive σ := fun x => by
  let : Algebra.IsQuadraticExtension F K := ⟨hd⟩
  have hs : σ ^ 2 = 1 := by simpa only [IsGalois.card_aut_eq_finrank, hd] using (pow_card_eq_one' (x := σ))
  simpa only [pow_two, AlgEquiv.mul_apply, AlgEquiv.one_apply] using congrArg (fun τ : K ≃ₐ[F] K => τ x) hs

private def stronglyAmbiguous (F K : Type*) [Field F] [Field K] [NumberField F] [NumberField K]
    [Algebra F K] (σ : K ≃ₐ[F] K) : Subgroup (ClassGroup (𝓞 K)) :=
  ((ClassGroup.mk K).comp
    ((fracAction (K := K) (RingOfIntegers.mapAlgEquiv σ).toRingEquiv).eqLocus
      (MonoidHom.id _)).subtype).range

private def kerMap2 {X Y : Type*} [CommGroup X] [CommGroup Y] (f : X →* Y) :
    (powMonoidHom 2 : X →* X).ker →* (powMonoidHom 2 : Y →* Y).ker where
  toFun x := ⟨f x, by change (f x.1) ^ 2 = 1; rw [← map_pow, show x.1 ^ 2 = 1 from x.2, map_one]⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' _ _ := Subtype.ext (map_mul f _ _)

private lemma card_twoTorsion_le_of_coset_cover
    {A G ι : Type*} [CommGroup A] [CommGroup G] [Finite A] [Finite G] [Fintype ι]
    (φ : A →* G) (S : Subgroup G) (c : ι → G)
    (hcover : ∀ x : S, ∃ a : A, ∃ i : ι, x.1 = φ a * c i) :
    Nat.card (powMonoidHom 2 : S →* S).ker ≤ Nat.card (powMonoidHom 2 : A →* A).ker * Fintype.card ι := by
  let π := QuotientGroup.mk' φ.range
  let ψ : S →* G ⧸ φ.range := π.comp S.subtype
  let δ := ψ.rangeRestrict
  have hex (r : ψ.range) : ∃ i : ι, r.1 = π (c i) := by
    obtain ⟨x, hx⟩ := r.2; obtain ⟨a, i, he⟩ := hcover x
    refine ⟨i, ?_⟩; rw [← hx]; change π x.1 = _
    rw [he, map_mul, show π (φ a) = 1 from (QuotientGroup.eq_one_iff (N := φ.range) (φ a)).mpr ⟨a, rfl⟩, one_mul]
  choose i hi using hex
  have hrange : Nat.card ψ.range ≤ Fintype.card ι := by
    simpa only [Nat.card_eq_fintype_card] using
      Nat.card_le_card_of_injective i fun _ _ h => Subtype.ext (by rw [hi _, hi _, h])
  let j : δ.ker →* φ.range :=
    { toFun := fun x => ⟨x.1.1, (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val x.2)⟩
      map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
  have hj : Function.Injective j := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : φ.range => z.1) h))
  have hsurj : Nat.card (powMonoidHom 2 : φ.range →* φ.range).ker ≤ Nat.card (powMonoidHom 2 : A →* A).ker := by
    have hq := QuotientGroup.map_surjective_of_surjective
      (powMonoidHom 2 : A →* A).range (powMonoidHom 2 : φ.range →* φ.range).range φ.rangeRestrict
      (QuotientGroup.mk_surjective.comp φ.rangeRestrict_surjective)
      (by rintro _ ⟨y, rfl⟩; exact ⟨φ.rangeRestrict y, (map_pow φ.rangeRestrict y 2).symm⟩)
    simpa only [← Subgroup.index_eq_card, Subgroup.index_range] using Nat.card_le_card_of_surjective _ hq
  have hker : Nat.card (powMonoidHom 2 : δ.ker →* δ.ker).ker ≤ Nat.card (powMonoidHom 2 : A →* A).ker :=
    (Nat.card_le_card_of_injective (kerMap2 j) fun _ _ h => Subtype.ext (hj (congrArg Subtype.val h))).trans hsurj
  let χ := kerMap2 δ
  let k : χ.ker → (powMonoidHom 2 : δ.ker →* δ.ker).ker := fun x => ⟨⟨x.1.1, congrArg Subtype.val x.2⟩, Subtype.ext x.1.2⟩
  rw [← Subgroup.card_ker_mul_card_range χ]
  exact Nat.mul_le_mul ((Nat.card_le_card_of_injective k fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : (powMonoidHom 2 : δ.ker →* δ.ker).ker => z.1.1) h))).trans hker)
    ((Subgroup.card_le_card_group χ.range).trans ((Subgroup.card_le_card_group _).trans hrange))

private lemma invariant_ideal_ramified_factorization
    (F K : Type*) [Field F] [Field K] [NumberField F] [NumberField K]
    [Algebra F K] [FiniteDimensional F K]
    (hd : Module.finrank F K = 2) (σ : K ≃ₐ[F] K) (hσ : σ ≠ 1)
    (I : Ideal (𝓞 K)) (hI : I ≠ 0) (hinv : σ • I = I) :
    ∃ (J : Ideal (𝓞 F)) (t : Finset (Ideal (𝓞 K))),
      J ≠ 0 ∧ (∀ Q ∈ t, Q.IsPrime ∧ Q ≠ ⊥ ∧ Q.ramificationIdx (𝓞 F) = 2) ∧
        I = J.map (algebraMap (𝓞 F) (𝓞 K)) * ∏ Q ∈ t, Q := by
  let : Algebra.IsQuadraticExtension F K := ⟨hd⟩
  let : IsGaloisGroup (K ≃ₐ[F] K) (𝓞 F) (𝓞 K) := IsGaloisGroup.of_isFractionRing _ _ _ F K
  have horbit (Q : Ideal (𝓞 K)) [Q.IsPrime] : (Q.under (𝓞 F)).primesOver (𝓞 K) = {Q, σ • Q} := by
    ext P; constructor
    · intro ⟨hP1, hP2⟩
      obtain ⟨τ, rfl⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Q.under (𝓞 F)) Q P (K ≃ₐ[F] K)
      rcases quad_aut_eq_one_or hd σ hσ τ with rfl | rfl <;> simp
    · intro hP; rcases Set.mem_insert_iff.mp hP with rfl | hP
      · exact ⟨inferInstance, inferInstance⟩
      · rw [Set.mem_singleton_iff.mp hP]; exact ⟨inferInstance, inferInstance⟩
  have hramId (Q : Ideal (𝓞 K)) [Q.IsPrime] :
      ((Q.under (𝓞 F)).primesOver (𝓞 K)).ncard * (Q.ramificationIdx (𝓞 F) * Q.inertiaDeg (𝓞 F)) = 2 := by
    simpa only [Ideal.ramificationIdxIn_eq_ramificationIdx (Q.under (𝓞 F)) Q (K ≃ₐ[F] K),
      Ideal.inertiaDegIn_eq_inertiaDeg (Q.under (𝓞 F)) Q (K ≃ₐ[F] K), IsGalois.card_aut_eq_finrank, hd] using
      Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (Q.under (𝓞 F)) (𝓞 K) (K ≃ₐ[F] K)
  have hmove_unram (Q : Ideal (𝓞 K)) [Q.IsPrime] (hmove : σ • Q ≠ Q) : Q.ramificationIdx (𝓞 F) = 1 := by
    have hh := hramId Q
    rw [horbit Q, show ({Q, σ • Q} : Set (Ideal (𝓞 K))).ncard = 2 by simp [hmove.symm]] at hh
    have := Q.ramificationIdx_pos (𝓞 F); have := Q.inertiaDeg_pos (𝓞 F); nlinarith
  have hfix_ext (Q : Ideal (𝓞 K)) [Q.IsPrime] (hQ : Q ≠ ⊥) (hfix : σ • Q = Q) :
      (Q.under (𝓞 F)).map (algebraMap (𝓞 F) (𝓞 K)) = Q ^ Q.ramificationIdx (𝓞 F) := by
    have hp : Q.under (𝓞 F) ≠ ⊥ := Ideal.under_ne_bot (𝓞 F) hQ
    have : (Q.under (𝓞 F)).IsMaximal := (inferInstance : (Q.under (𝓞 F)).IsPrime).isMaximal hp
    rw [Ideal.map_algebraMap_eq_finsetProd_pow hp,
      show ((Q.under (𝓞 F)).primesOver (𝓞 K)).toFinset = {Q} by ext P; simp [horbit Q, hfix]]; simp
  have hrem {I A R : Ideal (𝓞 K)} (hI : σ • I = I) (hA : σ • A = A) (hA0 : A ≠ 0) (he : I = A * R) : σ • R = R :=
    mul_left_cancel₀ hA0 (by rw [← hA, ← smul_mul', ← he, hI, he, hA])
  have hmult : ∀ I : Ideal (𝓞 K), I ≠ 0 → σ • I = I →
      ∃ (J : Ideal (𝓞 F)) (s : Multiset (Ideal (𝓞 K))),
        J ≠ 0 ∧ (∀ Q ∈ s, Q.IsPrime ∧ Q ≠ ⊥ ∧ Q.ramificationIdx (𝓞 F) = 2) ∧
          I = J.map (algebraMap (𝓞 F) (𝓞 K)) * s.prod := fun I => by
    induction I using (wellFounded_dvdNotUnit (α := Ideal (𝓞 K))).induction with
    | h I ih =>
      intro hI hinv
      by_cases hu : IsUnit I
      · refine ⟨1, 0, one_ne_zero, by simp, ?_⟩
        rw [show I = 1 by simpa only [Ideal.one_eq_top] using Ideal.isUnit_iff.mp hu, Multiset.prod_zero, mul_one]
        simpa only [Ideal.one_eq_top] using (Ideal.map_top (algebraMap (𝓞 F) (𝓞 K))).symm
      obtain ⟨Q, hQir, R, hR⟩ := WfDvdMonoid.exists_irreducible_factor hu hI
      have hQprime : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQir
      have : Q.IsPrime := Ideal.isPrime_of_prime hQprime
      have hQ0 : Q ≠ 0 := hQprime.ne_zero
      have hp0 : Q.under (𝓞 F) ≠ 0 := Ideal.under_ne_bot (𝓞 F) hQ0
      by_cases hfix : σ • Q = Q
      · have hR0 : R ≠ 0 := fun hz => hI (by simp [hz] at hR; exact hR)
        obtain ⟨J, s, hJ, hs, hJs⟩ := ih R ⟨hR0, Q, hQir.not_isUnit, by simpa [mul_comm] using hR⟩
          hR0 (hrem hinv hfix hQ0 hR)
        have hram12 : Q.ramificationIdx (𝓞 F) = 1 ∨ Q.ramificationIdx (𝓞 F) = 2 :=
          (Nat.dvd_prime Nat.prime_two).mp ⟨((Q.under (𝓞 F)).primesOver (𝓞 K)).ncard * Q.inertiaDeg (𝓞 F), by
            have := hramId Q; nlinarith⟩
        rcases hram12 with he | he
        · have hmap := hfix_ext Q hQ0 hfix; rw [he, pow_one] at hmap
          exact ⟨Q.under (𝓞 F) * J, s, mul_ne_zero hp0 hJ, hs, by rw [Ideal.map_mul, hmap, hR, hJs]; ac_rfl⟩
        · exact ⟨J, Q ::ₘ s, hJ, fun P hP => (Multiset.mem_cons.mp hP).elim (fun h => h ▸ ⟨inferInstance, hQ0, he⟩) (hs P),
            by rw [Multiset.prod_cons, hR, hJs]; ac_rfl⟩
      · have hσQprime : Prime (σ • Q) := Ideal.prime_of_isPrime (fun hz => hQ0 <| by
          simpa only [inv_smul_smul, show (⊥ : Ideal (𝓞 K)) = 0 from rfl, smul_zero] using
            congrArg (fun A : Ideal (𝓞 K) ↦ σ⁻¹ • A) hz) inferInstance
        have hσQdiv : σ • Q ∣ I := ⟨σ • R, by rw [← smul_mul', ← hR, hinv]⟩
        obtain ⟨T, hT⟩ := (hσQprime.dvd_mul.mp (hR ▸ hσQdiv)).resolve_left fun hh =>
          hfix (associated_iff_eq.mp ((Prime.dvd_prime_iff_associated hσQprime hQprime).mp hh))
        have hIeq : I = (Q * (σ • Q)) * T := by rw [hR, hT]; ac_rfl
        have hT0 : T ≠ 0 := fun hz => hI (by simp [hz] at hIeq; exact hIeq)
        have hAinv : σ • (Q * (σ • Q)) = Q * (σ • Q) := by
          rw [smul_mul', ← mul_smul, show σ * σ = 1 from AlgEquiv.ext (quad_aut_involutive hd σ), one_smul, mul_comm]
        obtain ⟨J, s, hJ, hs, hJs⟩ := ih T
          ⟨hT0, Q * (σ • Q), fun hu => hQir.not_isUnit (isUnit_of_mul_isUnit_left hu), by simpa [mul_comm] using hIeq⟩
          hT0 (hrem hinv hAinv (mul_ne_zero hQ0 hσQprime.ne_zero) hIeq)
        have hmove_ext : (Q.under (𝓞 F)).map (algebraMap (𝓞 F) (𝓞 K)) = Q * (σ • Q) := by
          have : (Q.under (𝓞 F)).IsMaximal := (inferInstance : (Q.under (𝓞 F)).IsPrime).isMaximal hp0
          rw [Ideal.map_algebraMap_eq_finsetProd_pow hp0,
            show ((Q.under (𝓞 F)).primesOver (𝓞 K)).toFinset = {Q, σ • Q} by ext P; simp [horbit Q]]
          simp [Ne.symm hfix, hmove_unram Q hfix, Ideal.ramificationIdx_smul]
        exact ⟨Q.under (𝓞 F) * J, s, mul_ne_zero hp0 hJ, hs, by rw [Ideal.map_mul, hmove_ext, hIeq, hJs]; ac_rfl⟩
  obtain ⟨J, s, hJ, hs, hIeq⟩ := hmult I hI hinv
  have hpar : ∀ s : Multiset (Ideal (𝓞 K)), (∀ Q ∈ s, Q.IsPrime ∧ Q ≠ ⊥ ∧ Q.ramificationIdx (𝓞 F) = 2) →
      ∃ (J' : Ideal (𝓞 F)) (t : Finset (Ideal (𝓞 K))),
        J' ≠ 0 ∧ (∀ Q ∈ t, Q.IsPrime ∧ Q ≠ ⊥ ∧ Q.ramificationIdx (𝓞 F) = 2) ∧
          s.prod = J'.map (algebraMap (𝓞 F) (𝓞 K)) * ∏ Q ∈ t, Q := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro _; refine ⟨1, ∅, one_ne_zero, by simp, ?_⟩
      simp only [Multiset.prod_zero, Finset.prod_empty, mul_one]
      simpa only [Ideal.one_eq_top] using (Ideal.map_top (algebraMap (𝓞 F) (𝓞 K))).symm
    | cons Q s ih =>
      intro hs
      have hQ := hs Q (Multiset.mem_cons_self Q s)
      obtain ⟨J', t, hJ', ht, he⟩ := ih fun P hP => hs P (Multiset.mem_cons_of_mem hP)
      by_cases hQt : Q ∈ t
      · have : Q.IsPrime := hQ.1
        have hsq : Q ^ 2 = (Q.under (𝓞 F)).map (algebraMap (𝓞 F) (𝓞 K)) := by
          have hfix : σ • Q = Q := by
            by_contra hm; have := hmove_unram Q hm; have := hQ.2.2; omega
          have := hfix_ext Q hQ.2.1 hfix; rw [hQ.2.2] at this; exact this.symm
        refine ⟨Q.under (𝓞 F) * J', t.erase Q, mul_ne_zero (Ideal.under_ne_bot (𝓞 F) hQ.2.1) hJ',
          fun P hP => ht P (Finset.mem_of_mem_erase hP), ?_⟩
        rw [Multiset.prod_cons, he, Ideal.map_mul, ← hsq, ← Finset.mul_prod_erase t (fun P => P) hQt, pow_two]; ac_rfl
      · exact ⟨J', insert Q t, hJ', fun P hP => (Finset.mem_insert.mp hP).elim (· ▸ hQ) (ht P),
          by rw [Multiset.prod_cons, he, Finset.prod_insert hQt]; ac_rfl⟩
  obtain ⟨J', t, hJ', ht, hsprod⟩ := hpar s hs
  exact ⟨J * J', t, mul_ne_zero hJ hJ', ht, by rw [hIeq, hsprod, Ideal.map_mul]; ac_rfl⟩

private def iclass {R : Type*} [CommRing R] [IsDedekindDomain R] (I : Ideal R) : ClassGroup R :=
  if h : I = 0 then 1 else ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr h⟩

private lemma iclass_mul {R : Type*} [CommRing R] [IsDedekindDomain R] {I J : Ideal R}
    (hI : I ≠ 0) (hJ : J ≠ 0) : iclass (I * J) = iclass I * iclass J := by
  simp only [iclass, dite_eq_right (mul_ne_zero hI hJ), dite_eq_right hI, dite_eq_right hJ]
  let I₀ : (Ideal R)⁰ := ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩
  let J₀ : (Ideal R)⁰ := ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ⟩
  change ClassGroup.mk0 (I₀ * J₀) = ClassGroup.mk0 I₀ * ClassGroup.mk0 J₀
  exact map_mul ClassGroup.mk0 I₀ J₀

private lemma stronglyAmbiguousTwoTorsion_card_le
    (F K : Type*) [Field F] [Field K] [NumberField F] [NumberField K]
    [Algebra F K] [FiniteDimensional F K]
    (hd : Module.finrank F K = 2) (σ : K ≃ₐ[F] K) (hσ : σ ≠ 1) :
    Nat.card (powMonoidHom 2 : stronglyAmbiguous F K σ →* stronglyAmbiguous F K σ).ker ≤
      classGroupTwoTorsionCard F * 2 ^ (Module.finrank ℚ K * (discr K).natAbs.primeFactors.card) := by
  let fib (p : ℕ) : Finset (Ideal (𝓞 K)) :=
    (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 K) (Ideal.span {(p : ℤ)})).toFinset
  let S : Finset (Ideal (𝓞 K)) := (discr K).natAbs.primeFactors.biUnion fib
  have hScard : S.card ≤ Module.finrank ℚ K * (discr K).natAbs.primeFactors.card := by
    refine Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum (g := fun _ => Module.finrank ℚ K) fun p hp => ?_).trans_eq (by simp [Nat.mul_comm])
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Nat.prime_of_mem_primeFactors hp)
    let P : Ideal ℤ := Ideal.span {(p : ℤ)}
    have : P.IsPrime := (Ideal.span_singleton_prime hpz.ne_zero).mpr hpz
    let : Fintype (P.primesOver (𝓞 K)) := (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 K) P).fintype
    have hsum := Ideal.sum_ramification_inertia_eq_finrank P (𝓞 K)
    rw [RingOfIntegers.rank] at hsum
    rw [show (fib p).card = Fintype.card (P.primesOver (𝓞 K)) from Set.Finite.card_toFinset _, ← hsum]
    calc _ = ∑ _Q : P.primesOver (𝓞 K), 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun Q _ => by
          have : Q.1.IsPrime := Q.2.1
          exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos (Q.1.ramificationIdx_pos ℤ) (Q.1.inertiaDeg_pos ℤ)).ne'
  have hcover (c : stronglyAmbiguous F K σ) :
      ∃ a : ClassGroup (𝓞 F), ∃ t : S.powerset,
        c.1 = ClassGroup.extendedHom (𝓞 F) (𝓞 K) a * ∏ Q ∈ t.1, iclass Q := by
    obtain ⟨⟨J, hJ⟩, hJc⟩ := c.2
    let eσ := (RingOfIntegers.mapAlgEquiv σ).toRingEquiv
    have heσ : Function.Involutive eσ := fun x => RingOfIntegers.ext (quad_aut_involutive hd σ (x : K))
    let a : 𝓞 K := (J : FractionalIdeal (𝓞 K)⁰ K).den
    have ha : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (J : FractionalIdeal (𝓞 K)⁰ K).den.2
    have hσa : eσ a ≠ 0 := by simpa only [map_zero] using eσ.injective.ne ha
    let u : Kˣ := Units.mk0 (algebraMap (𝓞 K) K (eσ a * a))
      (by simpa only [map_zero] using (IsFractionRing.injective (𝓞 K) K).ne (mul_ne_zero hσa ha))
    let I : Ideal (𝓞 K) := Ideal.span {eσ a} * (J : FractionalIdeal (𝓞 K)⁰ K).num
    have hIeq : (I : FractionalIdeal (𝓞 K)⁰ K) = (toPrincipalIdeal (𝓞 K) K u * J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) := by
      simp only [I, FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton,
        Units.val_mul, coe_toPrincipalIdeal]
      rw [← (J : FractionalIdeal (𝓞 K)⁰ K).den_mul_self_eq_num']
      change FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K (eσ a)) *
          (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K a) * (J : FractionalIdeal (𝓞 K)⁰ K)) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K (eσ a * a)) * (J : FractionalIdeal (𝓞 K)⁰ K)
      rw [map_mul, map_mul, mul_assoc]
    have hI0 : I ≠ 0 := fun hh =>
      (toPrincipalIdeal (𝓞 K) K u * J).ne_zero (hIeq.symm.trans (by rw [hh]; exact FractionalIdeal.coeIdeal_bot))
    let I₀ : (Ideal (𝓞 K))⁰ := ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI0⟩
    have hIu : FractionalIdeal.mk0 K I₀ = toPrincipalIdeal (𝓞 K) K u * J := Units.ext hIeq
    have hσu : Units.map (IsFractionRing.ringEquivOfRingEquiv eσ : K ≃+* K).toMonoidHom u = u := Units.ext <| by
      change (IsFractionRing.ringEquivOfRingEquiv eσ : K ≃+* K) (algebraMap (𝓞 K) K (eσ a * a)) = algebraMap (𝓞 K) K (eσ a * a)
      rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap, map_mul, heσ, mul_comm]
    have hIinv : σ • I = I := by
      change I.map eσ.toRingHom = I
      refine (FractionalIdeal.coeIdeal_inj (K := K)).mp ?_
      have hJ' : fracAction (K := K) eσ J = J := hJ
      have hIfixed : fracAction (K := K) eσ (FractionalIdeal.mk0 K I₀) = FractionalIdeal.mk0 K I₀ := by
        rw [hIu, map_mul, fracAction_principal, hσu, hJ']
      have h := congrArg (fun U : (FractionalIdeal (𝓞 K)⁰ K)ˣ => (U : FractionalIdeal (𝓞 K)⁰ K)) hIfixed
      change FractionalIdeal.ringEquivOfRingEquiv K K eσ (I : FractionalIdeal (𝓞 K)⁰ K) = (I : FractionalIdeal (𝓞 K)⁰ K) at h
      simpa only [frac_conjugate_coeIdeal] using h
    have hIc : ClassGroup.mk0 I₀ = c.1 := by
      change ClassGroup.mk K J = c.1 at hJc
      rw [← hJc, ← ClassGroup.mk_mk0 K I₀, hIu, map_mul, classGroup_mk_principal, one_mul]
    obtain ⟨A, t, hA, ht, hfact⟩ := invariant_ideal_ramified_factorization F K hd σ hσ I hI0 hIinv
    have ht0 : ∀ Q ∈ t, Q ≠ 0 := fun Q hQ => (ht Q hQ).2.1
    have hprod : ∀ s : Finset (Ideal (𝓞 K)), (∀ Q ∈ s, Q ≠ 0) → iclass (∏ Q ∈ s, Q) = ∏ Q ∈ s, iclass Q := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; rw [Finset.prod_empty, Finset.prod_empty, iclass, dite_eq_right one_ne_zero]; exact map_one ClassGroup.mk0
      | @insert Q s hQs ih =>
        intro hs0
        have hs' : ∀ P ∈ s, P ≠ 0 := fun P hP => hs0 P (Finset.mem_insert_of_mem hP)
        rw [Finset.prod_insert hQs, iclass_mul (hs0 Q (Finset.mem_insert_self Q s)) (Finset.prod_ne_zero_iff.mpr hs'),
          ih hs', Finset.prod_insert hQs]
    refine ⟨iclass A, ⟨t, Finset.mem_powerset.mpr fun Q hQ => ?_⟩, ?_⟩
    · have : Q.IsPrime := (ht Q hQ).1
      have : Q.IsMaximal := (inferInstance : Q.IsPrime).isMaximal (ht Q hQ).2.1
      obtain ⟨p, _, _, hpQ, hp, _⟩ := Ideal.exists_prime_and_absNorm_eq_pow Q
      have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hdiv : (p : ℤ) ∣ discr K := by
        by_contra h
        have : Algebra.IsUnramifiedAt ℤ Q :=
          (NumberField.not_dvd_discr_iff_forall_mem K (𝓞 K) hpz).mp h Q inferInstance (by simpa using hpQ)
        have hdvd := Ideal.ramificationIdx_above_dvd (R := ℤ) (Q.under (𝓞 F)) Q
        rw [(ht Q hQ).2.2, Q.ramificationIdx_eq_one ℤ] at hdvd; norm_num at hdvd
      exact Finset.mem_biUnion.mpr ⟨p, hp.mem_primeFactors
        (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdiv)
        (Int.natAbs_ne_zero.mpr (discr_ne_zero K)),
        (Set.Finite.mem_toFinset _).mpr ⟨inferInstance,
          (Ideal.liesOver_span_iff (inferInstance : Q.IsPrime).ne_top hpz).mpr (by simpa using hpQ)⟩⟩
    · have hAmap0 : A.map (algebraMap (𝓞 F) (𝓞 K)) ≠ 0 := Ideal.map_ne_bot_of_ne_bot hA
      rw [← hIc, ← show iclass I = ClassGroup.mk0 I₀ by simp only [iclass, dite_eq_right hI0]; rfl,
        hfact, iclass_mul hAmap0 (Finset.prod_ne_zero_iff.mpr ht0), hprod t ht0]
      congr 1
      let A₀ : (Ideal (𝓞 F))⁰ := ⟨A, mem_nonZeroDivisors_iff_ne_zero.mpr hA⟩
      rw [show iclass A = ClassGroup.mk0 A₀ by simp only [iclass, dite_eq_right hA]; rfl,
        ClassGroup.extendedHom_mk0]
      simp only [iclass, dite_eq_right hAmap0]; rfl
  have hh : Nat.card (powMonoidHom 2 : stronglyAmbiguous F K σ →* stronglyAmbiguous F K σ).ker ≤
      classGroupTwoTorsionCard F * 2 ^ S.card := by
    simpa only [Fintype.card_coe, Finset.card_powerset, classGroupTwoTorsionCard, classGroupTwoTorsion] using
      card_twoTorsion_le_of_coset_cover (ClassGroup.extendedHom (𝓞 F) (𝓞 K)) (stronglyAmbiguous F K σ)
        (fun t : S.powerset => ∏ Q ∈ t.1, iclass Q) hcover
  exact hh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hScard))

private lemma classGroupTwoTorsionCard_le_stronglyAmbiguous
    (F K : Type*) [Field F] [Field K] [NumberField F] [NumberField K] [Algebra F K]
    (hd : Module.finrank F K = 2) (σ : K ≃ₐ[F] K) (hσ : σ ≠ 1) :
    classGroupTwoTorsionCard K ≤
      (Nat.card (powMonoidHom 2 : stronglyAmbiguous F K σ →* stronglyAmbiguous F K σ).ker *
        2 ^ Module.finrank ℚ F) ^ 2 := by
  classical
  let φ : classGroupTwoTorsion K →* classGroupTwoTorsion K :=
    { toFun := fun c => ⟨ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ.toRingEquiv) c, by
        change (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ.toRingEquiv) c.1) ^ 2 = 1
        rw [← map_pow, show c.1 ^ 2 = 1 from c.2, map_one]⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _) }
  let Fix := φ.eqLocus (MonoidHom.id _)
  have hfix_sq : classGroupTwoTorsionCard K ≤ Nat.card Fix ^ 2 := by
    let τ : classGroupTwoTorsion K →* classGroupTwoTorsion K := MonoidHom.id _ * φ
    have hφ : Function.Involutive φ := fun c => Subtype.ext <| by
      let e := RingOfIntegers.mapRingEquiv σ.toRingEquiv
      have he : Function.Injective e.toRingHom := e.injective
      change ClassGroup.map e.toRingHom he (ClassGroup.map e.toRingHom he c.1) = c.1
      simp only [ClassGroup.map_map, show e.toRingHom.comp e.toRingHom = RingHom.id _ from
        RingHom.ext fun x => RingOfIntegers.ext (quad_aut_involutive hd σ x), ClassGroup.map_id]
    have hker : τ.ker ≤ Fix := fun x hx =>
      show φ x = x from mul_left_cancel (a := x) (hx.trans (by simpa only [pow_two] using (Subtype.ext x.2 : x ^ 2 = 1).symm))
    have hrange : τ.range ≤ Fix := by
      rintro _ ⟨y, rfl⟩; change φ (y * φ y) = y * φ y; rw [map_mul, hφ, mul_comm]
    calc classGroupTwoTorsionCard K = Nat.card τ.ker * Nat.card τ.range := (Subgroup.card_ker_mul_card_range τ).symm
      _ ≤ Nat.card Fix * Nat.card Fix :=
        Nat.mul_le_mul (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hker))
          (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hrange))
      _ = _ := (pow_two _).symm
  let relNorm : (𝓞 K)ˣ →* (𝓞 F)ˣ := Units.map (RingOfIntegers.norm F)
  let Q := (𝓞 F)ˣ ⧸ relNorm.range
  have hQ : Finite Q ∧ Nat.card Q ≤ 2 ^ Module.finrank ℚ F := by
    have hsq (x : Q) : x ^ 2 = 1 := QuotientGroup.induction_on x fun u => by
      rw [← QuotientGroup.mk_pow]
      exact (QuotientGroup.eq_one_iff _).mpr ⟨Units.map (algebraMap (𝓞 F) (𝓞 K)).toMonoidHom u,
        Units.ext (by change RingOfIntegers.norm F (algebraMap (𝓞 F) (𝓞 K) u) = u ^ 2
                      rw [RingOfIntegers.norm_algebraMap (L := K) F u, hd])⟩
    obtain ⟨ζ, hζ⟩ := exists_zpow_surjective (NumberField.Units.torsion F)
    let par (e : ℤ) : Fin 2 := ⟨(e % 2).toNat, by omega⟩
    have hpar (x : Q) (e : ℤ) : x ^ e = x ^ (par e).val := by
      rw [zpow_eq_zpow_emod' e (hsq x), ← zpow_natCast]
      congr 1; exact (Int.toNat_of_nonneg (Int.emod_nonneg e (by norm_num))).symm
    let π := QuotientGroup.mk' relNorm.range
    let code : Fin 2 × (Fin (NumberField.Units.rank F) → Fin 2) → Q :=
      fun e => π (ζ : (𝓞 F)ˣ) ^ e.1.val * ∏ i, π (NumberField.Units.fundSystem F i) ^ (e.2 i).val
    have hcode : Function.Surjective code := fun y => by
      obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ y
      obtain ⟨⟨η, e⟩, hu, _⟩ := NumberField.Units.exist_unique_eq_mul_prod F u
      obtain ⟨k, hk⟩ := hζ η
      refine ⟨(par k, fun i => par (e i)), ?_⟩
      dsimp only [code]; rw [hu, map_mul, map_prod]; congr 1
      · rw [← hk, Subgroup.coe_zpow, map_zpow, hpar]
      · exact Finset.prod_congr rfl fun i _ => by rw [map_zpow, hpar]
    have hrank : NumberField.Units.rank F + 1 ≤ Module.finrank ℚ F := by
      have := Fintype.card_pos (α := InfinitePlace F)
      have := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (K := F)
      have := InfinitePlace.card_add_two_mul_card_eq_rank (K := F)
      unfold NumberField.Units.rank; omega
    have hQcard : Nat.card Q ≤ 2 ^ (NumberField.Units.rank F + 1) := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        pow_succ, mul_comm] using Nat.card_le_card_of_surjective code hcode
    exact ⟨Finite.of_surjective code hcode, hQcard.trans (Nat.pow_le_pow_right (by norm_num) hrank)⟩
  let : Finite Q := hQ.1
  let eσ := (RingOfIntegers.mapAlgEquiv σ).toRingEquiv
  have hwit (c : Fix) :
      ∃ (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (s : Kˣ) (u : (𝓞 F)ˣ),
        ClassGroup.mk K I = c.1.1 ∧ fracAction (K := K) eσ I = toPrincipalIdeal (𝓞 K) K s * I ∧
        Algebra.norm F (s : K) = ((u : 𝓞 F) : F) := by
    obtain ⟨I, hIc⟩ := ClassGroup.mk0_surjective c.1.1
    have hI : ClassGroup.mulEquiv eσ (ClassGroup.mk0 I) = ClassGroup.mk0 I := hIc ▸ Subtype.ext_iff.mp c.2
    rw [ClassGroup.mulEquiv_mk0] at hI
    obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp hI
    change Ideal.span {x} * (I : Ideal (𝓞 K)).map eσ.toRingHom = Ideal.span {y} * (I : Ideal (𝓞 K)) at hxy
    have hn := congrArg (Ideal.relNorm (𝓞 F)) hxy
    rw [map_mul, map_mul, Ideal.relNorm_singleton, Ideal.relNorm_singleton,
      show (I : Ideal (𝓞 K)).map eσ.toRingHom = (I : Ideal (𝓞 K)).map (RingOfIntegers.mapAlgEquiv σ) from rfl,
      Ideal.relNorm_map_algEquiv] at hn
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp <|
      mul_right_cancel₀ (fun h => (mem_nonZeroDivisors_iff_ne_zero.mp I.2) (Ideal.relNorm_eq_bot_iff.mp h)) hn
    let a : Kˣ := Units.mk0 (x : K) (RingOfIntegers.coe_ne_zero_iff.mpr hx)
    let b : Kˣ := Units.mk0 (y : K) (RingOfIntegers.coe_ne_zero_iff.mpr hy)
    have hfrac : fracAction (K := K) eσ (FractionalIdeal.mk0 K I) = toPrincipalIdeal (𝓞 K) K (b / a) * FractionalIdeal.mk0 K I := by
      have h : toPrincipalIdeal (𝓞 K) K a * fracAction (K := K) eσ (FractionalIdeal.mk0 K I) =
          toPrincipalIdeal (𝓞 K) K b * FractionalIdeal.mk0 K I := Units.ext <| by
        have hh := congrArg (fun J : Ideal (𝓞 K) => (J : FractionalIdeal (𝓞 K)⁰ K)) hxy
        simp only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton] at hh
        simp only [Units.val_mul, coe_toPrincipalIdeal, fracAction, Units.coe_map, FractionalIdeal.coe_mk0]
        change FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K x) *
          FractionalIdeal.ringEquivOfRingEquiv K K eσ (I : FractionalIdeal (𝓞 K)⁰ K) =
          FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K y) * (I : FractionalIdeal (𝓞 K)⁰ K)
        rw [frac_conjugate_coeIdeal]; exact hh
      rw [map_div]
      refine mul_left_cancel (a := toPrincipalIdeal (𝓞 K) K a) (h.trans ?_)
      rw [div_eq_mul_inv, show toPrincipalIdeal (𝓞 K) K a * (toPrincipalIdeal (𝓞 K) K b * (toPrincipalIdeal (𝓞 K) K a)⁻¹ * FractionalIdeal.mk0 K I) =
        (toPrincipalIdeal (𝓞 K) K a * (toPrincipalIdeal (𝓞 K) K a)⁻¹) * (toPrincipalIdeal (𝓞 K) K b * FractionalIdeal.mk0 K I) by ac_rfl,
        mul_inv_cancel, one_mul]
    have hnorm : Algebra.norm F ((b / a : Kˣ) : K) = ((u : 𝓞 F) : F) := by
      have hn' := congrArg (algebraMap (𝓞 F) F) hu
      rw [map_mul, Algebra.algebraMap_intNorm (K := F) (L := K), Algebra.algebraMap_intNorm (K := F) (L := K)] at hn'
      change Algebra.norm F ((y : K) * (x : K)⁻¹) = _
      rw [map_mul, Algebra.norm_inv, ← div_eq_mul_inv]
      exact (div_eq_iff (Algebra.norm_ne_zero_iff.mpr (by exact_mod_cast hx))).mpr (hn'.symm.trans (mul_comm _ _))
    exact ⟨FractionalIdeal.mk0 K I, b / a, u, (ClassGroup.mk_mk0 K I).trans hIc, hfrac, hnorm⟩
  choose J s u hclass hscalar hnorm using hwit
  let emb : Fix →* ClassGroup (𝓞 K) := (classGroupTwoTorsion K).subtype.comp Fix.subtype
  let S := (stronglyAmbiguous F K σ).comap emb
  let o : Fix → Q := fun c => QuotientGroup.mk (u c)
  let r : (Fix ⧸ S) → Fix := fun x => Classical.choose (QuotientGroup.mk_surjective x)
  have hr : ∀ x, QuotientGroup.mk (r x) = x := fun x => Classical.choose_spec (QuotientGroup.mk_surjective x)
  have hinj : Function.Injective (fun x => o (r x)) := fun x y h => by
    rw [← hr x, ← hr y]; refine div_eq_one.mp (by
      rw [← QuotientGroup.mk_div]; refine (QuotientGroup.eq_one_iff _).mpr ?_
      change (r x).1.1 / (r y).1.1 ∈ stronglyAmbiguous F K σ
      rw [← hclass (r x), ← hclass (r y)]
      change QuotientGroup.mk (s := relNorm.range) (u (r x)) = QuotientGroup.mk (u (r y)) at h
      obtain ⟨w, hw⟩ := (QuotientGroup.eq_one_iff (N := relNorm.range) (u (r x) / u (r y))).mp
        (by rw [QuotientGroup.mk_div, h, div_self'])
      let e : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom w
      have he1 : toPrincipalIdeal (𝓞 K) K e = 1 := Units.ext <| by
        simp only [e, coe_toPrincipalIdeal, Units.coe_map, Units.val_one]
        change FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K (w : 𝓞 K)) = 1
        rw [← FractionalIdeal.coeIdeal_span_singleton (S := (𝓞 K)⁰) (P := K),
          Ideal.span_singleton_eq_top.mpr w.isUnit, FractionalIdeal.coeIdeal_top]
      have hn1 : Algebra.norm F (((s (r x) / s (r y)) / e : Kˣ) : K) = 1 := by
        have hh : Algebra.norm F ((w : 𝓞 K) : K) * ((u (r y) : 𝓞 F) : F) = ((u (r x) : 𝓞 F) : F) := by
          have h1 := congrArg (fun z : (𝓞 F)ˣ => ((z : 𝓞 F) : F)) (eq_mul_of_div_eq hw.symm).symm
          simpa only [relNorm, Units.coe_map, Units.val_mul, map_mul, RingOfIntegers.coe_norm] using h1
        have hv0 : ((u (r y) : 𝓞 F) : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (u (r y)).ne_zero
        have hw0 : Algebra.norm F ((w : 𝓞 K) : K) ≠ 0 :=
          Algebra.norm_ne_zero_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr w.ne_zero)
        simp only [e, div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, Algebra.norm_inv]
        change (Algebra.norm F (s (r x) : K) * (Algebra.norm F (s (r y) : K))⁻¹) * (Algebra.norm F ((w : 𝓞 K) : K))⁻¹ = 1
        rw [hnorm (r x), hnorm (r y), ← hh]; field_simp
      have hfrac : (IsFractionRing.ringEquivOfRingEquiv eσ : K ≃+* K) = σ.toRingEquiv := by
        ext z; exact RingHom.congr_fun (IsFractionRing.ringHom_ext (A := 𝓞 K) (K := K)
          (f1 := (IsFractionRing.ringEquivOfRingEquiv eσ : K ≃+* K).toRingHom) (f2 := σ.toRingHom)
          fun t => IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := K) (L := K) _ t) z
      have hqnorm (z : K) : algebraMap F K (Algebra.norm F z) = z * σ z := by
        let : Algebra.IsQuadraticExtension F K := ⟨hd⟩
        rw [Algebra.norm_eq_prod_automorphisms]
        simpa only [AlgEquiv.one_apply] using Fintype.prod_eq_mul (f := fun τ : K ≃ₐ[F] K => τ z)
          1 σ hσ.symm fun τ hτ => ((quad_aut_eq_one_or hd σ hσ τ).elim hτ.1 hτ.2).elim
      obtain ⟨c, hc⟩ := RingEquiv.exists_invariant_of_involutive σ.toRingEquiv
        (quad_aut_involutive hd σ) (fun h1 => hσ (AlgEquiv.ext (RingEquiv.congr_fun h1)))
        (fracAction (K := K) eσ) (toPrincipalIdeal (𝓞 K) K) (fun d => by rw [fracAction_principal, hfrac])
        (J (r x) / J (r y)) ((s (r x) / s (r y)) / e)
        (by rw [map_div, map_div, map_div, he1, div_one, hscalar (r x), hscalar (r y)]; exact mul_div_mul_comm _ _ _ _)
        (by change (((s (r x) / s (r y)) / e : Kˣ) : K) * σ (((s (r x) / s (r y)) / e : Kˣ) : K) = 1
            rw [← hqnorm, hn1, map_one])
      rw [← map_div]
      exact ⟨⟨toPrincipalIdeal (𝓞 K) K c * (J (r x) / J (r y)), hc⟩, by
        change ClassGroup.mk K (toPrincipalIdeal (𝓞 K) K c * (J (r x) / J (r y))) = _
        rw [map_mul, classGroup_mk_principal, one_mul]⟩)
  have hS : Nat.card S ≤ Nat.card (powMonoidHom 2 : stronglyAmbiguous F K σ →* stronglyAmbiguous F K σ).ker :=
    Nat.card_le_card_of_injective
      (fun c : S => (⟨⟨c.1.1.1, c.2⟩, Subtype.ext c.1.1.2⟩ : (powMonoidHom 2 : stronglyAmbiguous F K σ →* stronglyAmbiguous F K σ).ker))
      fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : (powMonoidHom 2 : stronglyAmbiguous F K σ →* stronglyAmbiguous F K σ).ker => z.1.1) h)))
  have hfix : Nat.card Fix ≤ Nat.card (powMonoidHom 2 : stronglyAmbiguous F K σ →* stronglyAmbiguous F K σ).ker * 2 ^ Module.finrank ℚ F :=
    S.card_mul_index.symm.trans_le <| Nat.mul_le_mul hS ((Nat.card_le_card_of_injective _ hinj).trans hQ.2)
  exact hfix_sq.trans (Nat.pow_le_pow_left hfix 2)

private lemma quadratic_classGroupTwoTorsion_descent
    (F K : Type*) [Field F] [Field K] [NumberField F] [NumberField K]
    [Algebra F K] (hd : Module.finrank F K = 2) :
    classGroupTwoTorsionCard K ≤
      (classGroupTwoTorsionCard F *
        2 ^ (Module.finrank ℚ K * (discr K).natAbs.primeFactors.card + Module.finrank ℚ F)) ^ 2 := by
  let : Algebra.IsQuadraticExtension F K := ⟨hd⟩
  have : Nontrivial (K ≃ₐ[F] K) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [IsGalois.card_aut_eq_finrank, hd]; omega)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : K ≃ₐ[F] K)
  refine (classGroupTwoTorsionCard_le_stronglyAmbiguous F K hd σ hσ).trans ?_
  rw [pow_add, ← mul_assoc]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (stronglyAmbiguousTwoTorsion_card_le F K hd σ hσ)) 2

private lemma two_pow_primeFactors_subpower (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, 1 ≤ D → (2 : ℝ) ^ (a * D.primeFactors.card) ≤ C * (D : ℝ) ^ ε := by
  let R : ℝ := 2 ^ a
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp (Real.log R / ε))
  have hM0 : (0 : ℝ) < M := (Real.exp_pos _).trans hM
  have hcut : Real.log R ≤ ε * Real.log (M : ℝ) := by
    have hh := Real.log_le_log (Real.exp_pos _) hM.le
    rw [Real.log_exp] at hh; simpa only [mul_comm] using (div_le_iff₀ hε).mp hh
  refine ⟨Real.exp ((M : ℝ) * Real.log R), Real.exp_pos _, fun D hD => ?_⟩
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hsmall : (D.primeFactors.filter (· < M)).card ≤ M :=
    (Finset.card_le_card fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2).trans_eq (Finset.card_range M)
  have hlogprod : ∑ p ∈ D.primeFactors, Real.log (p : ℝ) ≤ Real.log (D : ℝ) := by
    have hpos : ∀ p ∈ D.primeFactors, (0 : ℝ) < p := fun p hp => Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
    rw [← Real.log_prod fun p hp => (hpos p hp).ne']
    refine Real.log_le_log (Finset.prod_pos hpos) ?_
    rw [← Nat.cast_prod]; exact Nat.cast_le.mpr (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd D))
  have hsum : (D.primeFactors.card : ℝ) * Real.log R ≤ (M : ℝ) * Real.log R + ε * Real.log (D : ℝ) := by
    calc (D.primeFactors.card : ℝ) * Real.log R = ∑ _p ∈ D.primeFactors, Real.log R := by simp
      _ ≤ ∑ p ∈ D.primeFactors, ((if p < M then Real.log R else 0) + ε * Real.log (p : ℝ)) :=
          Finset.sum_le_sum fun p hp => by
            have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
            by_cases hpm : p < M
            · rw [ite_eq_left hpm]; exact le_add_of_nonneg_right (mul_nonneg hε.le (Real.log_nonneg hp1))
            · rw [ite_eq_right hpm, zero_add]
              exact hcut.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hM0 (by exact_mod_cast Nat.le_of_not_gt hpm)) hε.le)
      _ = (D.primeFactors.filter (· < M)).card * Real.log R + ε * ∑ p ∈ D.primeFactors, Real.log (p : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum]; simp
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hsmall) (Real.log_nonneg hR))
          (mul_le_mul_of_nonneg_left hlogprod hε.le)
  have hexp := Real.exp_le_exp.mpr hsum
  rw [← Real.log_pow, Real.exp_log (pow_pos hR0 _)] at hexp
  rw [pow_mul]
  exact hexp.trans_eq (by rw [Real.rpow_def_of_pos hD0, ← Real.exp_add]; congr 1; ring)

universe u

theorem quadratic_field_classGroup_base_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type u) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
      (classGroupTwoTorsionCard K : ℝ) ≤ C * ((discr K).natAbs : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := two_pow_primeFactors_subpower 4 (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨4 * C, by positivity, fun K _ _ hd => ?_⟩
  have hQ : classGroupTwoTorsionCard ℚ = 1 := by
    have : IsPrincipalIdealRing (𝓞 ℚ) :=
      IsPrincipalIdealRing.of_surjective Rat.ringOfIntegersEquiv.symm Rat.ringOfIntegersEquiv.symm.surjective
    exact Nat.le_antisymm
      ((classGroupTwoTorsionCard_le_classNumber ℚ).trans (NumberField.classNumber_eq_one_iff.mpr inferInstance).le)
      (Nat.one_le_iff_ne_zero.mpr (Nat.card_pos (α := classGroupTwoTorsion ℚ)).ne')
  have hh := quadratic_classGroupTwoTorsion_descent ℚ K hd
  rw [hQ, hd, Module.finrank_self, one_mul, ← pow_mul] at hh
  have hh' : (classGroupTwoTorsionCard K : ℝ) ≤ (2 : ℝ) ^ (4 * (discr K).natAbs.primeFactors.card + 2) := by
    exact_mod_cast hh.trans_eq (by congr 1; ring)
  rw [pow_add] at hh'; norm_num at hh'
  nlinarith [hbound (discr K).natAbs (Int.natAbs_pos.mpr (discr_ne_zero K))]

theorem quadratic_classGroup_descent_step (m : ℕ) (hm : 2 ≤ m) (C : ℝ) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (L K : Type u) [Field L] [Field K] [NumberField L] [NumberField K] [Algebra L K],
      Module.finrank ℚ L = m → Module.finrank L K = 2 →
      (classGroupTwoTorsionCard L : ℝ) ≤
        C * ((discr L).natAbs : ℝ) ^ (1 / 2 - 1 / (2 * (m : ℝ))) * (Real.log ((discr L).natAbs : ℝ) + 1) →
      (classGroupTwoTorsionCard K : ℝ) ≤
        A * ((discr K).natAbs : ℝ) ^ (1 / 2 - 1 / (2 * ((2 * m : ℕ) : ℝ))) := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  let ε : ℝ := 1 / (4 * (m : ℝ))
  have hhalf : 0 < ε / 2 := by dsimp [ε]; positivity
  obtain ⟨B, hB, hprime⟩ := two_pow_primeFactors_subpower (4 * m) hhalf
  let Lc : ℝ := ((2 : ℕ).factorial : ℝ) / (ε / 2) ^ 2 * Real.exp (ε / 2)
  refine ⟨C ^ 2 * (2 : ℝ) ^ (2 * m) * (B * Lc), by positivity, fun L K _ _ _ _ _ hLdeg hLK hbound => ?_⟩
  let D := (discr K).natAbs
  have hD : 1 ≤ D := Int.natAbs_pos.mpr (discr_ne_zero K)
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hx : (1 : ℝ) ≤ (discr L).natAbs := by exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero L)
  have hx0 : (0 : ℝ) < (discr L).natAbs := by linarith
  have hxD : ((discr L).natAbs : ℝ) ^ 2 ≤ (D : ℝ) := by
    have hsq : (discr L).natAbs ^ 2 ≤ D := by
      rw [← hLK]
      refine Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero K))
        ⟨Ideal.absNorm (differentIdeal (𝓞 L) (𝓞 K)), ?_⟩
      dsimp only [D]
      rw [NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow L (𝓞 L) K (𝓞 K), Nat.mul_comm]
    exact_mod_cast hsq
  have hKdeg : Module.finrank ℚ K = 2 * m := by
    have := Module.finrank_mul_finrank ℚ L K; rw [hLdeg, hLK] at this; omega
  have hgenus : (classGroupTwoTorsionCard K : ℝ) ≤
      ((classGroupTwoTorsionCard L : ℝ) * (2 : ℝ) ^ ((2 * m) * D.primeFactors.card + m)) ^ 2 := by
    have hh := quadratic_classGroupTwoTorsion_descent L K hLK
    rw [hKdeg, hLdeg] at hh; exact_mod_cast hh
  have hlogD : Real.log ((discr L).natAbs : ℝ) ≤ Real.log (D : ℝ) := Real.log_le_log hx0 (by nlinarith)
  let α : ℝ := 1 / 2 - 1 / (2 * (m : ℝ))
  have hα : 0 ≤ α := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ 2 * m)
    dsimp [α]; linarith
  have hgeom : (((discr L).natAbs : ℝ) ^ α) ^ 2 ≤ (D : ℝ) ^ α := by
    rw [Real.rpow_pow_comm hx0.le]; exact Real.rpow_le_rpow (sq_nonneg _) hxD hα
  have hlogs : (Real.log ((discr L).natAbs : ℝ) + 1) ^ 2 ≤ (Real.log (D : ℝ) + 1) ^ 2 :=
    pow_le_pow_left₀ (by linarith [Real.log_nonneg hx]) (by linarith) 2
  have hweight : (2 : ℝ) ^ ((4 * m) * D.primeFactors.card) * (Real.log (D : ℝ) + 1) ^ 2 ≤ (B * Lc) * (D : ℝ) ^ ε := by
    refine (mul_le_mul (hprime D hD) (logarithm_add_one_pow_le_rpow 2 hhalf hDR) (by positivity) (by positivity)).trans_eq ?_
    rw [show (D : ℝ) ^ ε = (D : ℝ) ^ (ε / 2) * (D : ℝ) ^ (ε / 2) by rw [← Real.rpow_add hD0]; congr 1; ring]; ring
  have hP : ((2 : ℝ) ^ ((2 * m) * D.primeFactors.card + m)) ^ 2 =
      (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ ((4 * m) * D.primeFactors.card) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  have hexp : α + ε = 1 / 2 - 1 / (2 * ((2 * m : ℕ) : ℝ)) := by dsimp [α, ε]; push_cast; field_simp; ring
  calc (classGroupTwoTorsionCard K : ℝ)
      ≤ ((C * ((discr L).natAbs : ℝ) ^ α * (Real.log ((discr L).natAbs : ℝ) + 1)) *
          (2 : ℝ) ^ ((2 * m) * D.primeFactors.card + m)) ^ 2 :=
        hgenus.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hbound (by positivity)) 2)
    _ = (C ^ 2 * (((discr L).natAbs : ℝ) ^ α) ^ 2 * (Real.log ((discr L).natAbs : ℝ) + 1) ^ 2) *
          ((2 : ℝ) ^ ((2 * m) * D.primeFactors.card + m)) ^ 2 := by ring
    _ ≤ (C ^ 2 * (D : ℝ) ^ α * (Real.log (D : ℝ) + 1) ^ 2) *
          ((2 : ℝ) ^ ((2 * m) * D.primeFactors.card + m)) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hgeom (sq_nonneg C)) hlogs (sq_nonneg _) (by positivity)) (sq_nonneg _)
    _ = (C ^ 2 * (2 : ℝ) ^ (2 * m)) * (D : ℝ) ^ α * ((2 : ℝ) ^ ((4 * m) * D.primeFactors.card) * (Real.log (D : ℝ) + 1) ^ 2) := by
        rw [hP]; ring
    _ ≤ (C ^ 2 * (2 : ℝ) ^ (2 * m)) * (D : ℝ) ^ α * ((B * Lc) * (D : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left hweight (by positivity)
    _ = _ := by rw [← hexp, Real.rpow_add hD0]; ring

end
end CCDN
