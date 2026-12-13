module

public import Mathlib.NumberTheory.GaussSum
public import Mathlib.Algebra.Ring.NonZeroDivisors
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.ByContra
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.NumberTheory.MulChar.Duality
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Order.Preorder.Finite
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

@[expose] public noncomputable section

namespace OAI.SevenEighths.FiniteFourier
variable {R : Type*} [CommRing R] [Fintype R]

def IsPrimitiveOnIdeals (χ : MulChar R ℂ) : Prop :=
  ∀ I : Ideal R, I ≠ ⊥ → ∃ u : Rˣ, (u : R) - 1 ∈ I ∧ χ (u : R) ≠ 1

theorem IsPrimitiveOnIdeals.inv {χ : MulChar R ℂ} (hχ : IsPrimitiveOnIdeals χ) :
    IsPrimitiveOnIdeals χ⁻¹ := by
  intro I hI
  obtain ⟨u, hu, hχu⟩ := hχ I hI
  refine ⟨u, hu, ?_⟩
  intro hinv
  apply hχu
  simpa only [← MulChar.star_apply', star_star, star_one] using congrArg star hinv

section
variable (ψ : AddChar R ℂ)

def transform (f : R → ℂ) (a : R) : ℂ :=
  ∑ x : R, f x * ψ (a * x)

theorem transform_inversion (hψ : ψ.IsPrimitive)
    (f : R → ℂ) (x : R) :
    (∑ a : R, transform ψ f a * ψ (-(a * x))) =
      (Fintype.card R : ℂ) * f x := by
  classical
  simp only [transform, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ =
        ∑ y : R, f y * ∑ a : R, ψ (a * (y - x)) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [mul_assoc, ← AddChar.map_add_eq_mul]
      congr 2
      ring
    _ = _ := by
      simp only [AddChar.sum_mulShift _ hψ, sub_eq_zero]
      simp [mul_ite, mul_comm]

end

theorem exists_nonzero_annihilator {a : R} (ha : ¬ IsUnit a) :
    ∃ b : R, b ≠ 0 ∧ a * b = 0 := by
  by_contra! h
  apply ha
  apply IsLeftRegular.isUnit_of_finite
  apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
  intro b hb
  by_contra hb0
  exact h b hb0 hb

variable (χ : MulChar R ℂ) (hχ : IsPrimitiveOnIdeals χ)
include hχ

theorem exists_unit_stabilizer {a : R} (ha : ¬ IsUnit a) :
    ∃ u : Rˣ, a * (u : R) = a ∧ χ (u : R) ≠ 1 := by
  obtain ⟨b, hb, hab⟩ := exists_nonzero_annihilator ha
  have hI : Ideal.span ({b} : Set R) ≠ ⊥ := by
    intro hI
    have hbI := Ideal.mem_span_singleton_self b
    rw [hI] at hbI
    exact hb hbI
  obtain ⟨u, hu, hχu⟩ := hχ _ hI
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hu
  refine ⟨u, ?_, hχu⟩
  grind

variable (ψ : AddChar R ℂ)

theorem gaussSum_mulShift_nonunit_eq_zero {a : R} (ha : ¬ IsUnit a) :
    gaussSum χ (ψ.mulShift a) = 0 := by
  obtain ⟨u, hu, hχu⟩ := exists_unit_stabilizer χ hχ ha
  have hshift : (ψ.mulShift a).mulShift (u : R) = ψ.mulShift a := by
    ext x
    simp only [AddChar.mulShift_apply, ← mul_assoc, hu]
  have heq := gaussSum_mulShift χ (ψ.mulShift a) u
  rw [hshift] at heq
  exact eq_zero_of_mul_eq_self_left hχu heq

theorem primitive_gaussSum_mulShift (a : R) :
    gaussSum χ (ψ.mulShift a) = χ⁻¹ a * gaussSum χ ψ := by
  by_cases ha : IsUnit a
  · exact gaussSum_mulShift_eq χ ψ ha.unit
  · rw [gaussSum_mulShift_nonunit_eq_zero χ hχ ψ ha,
      MulChar.map_nonunit _ ha, zero_mul]

theorem transform_primitive_character (a : R) :
    transform ψ χ a = χ⁻¹ a * gaussSum χ ψ := primitive_gaussSum_mulShift χ hχ ψ a

theorem primitive_gaussSum_mul_conjugate (hψ : ψ.IsPrimitive) :
    gaussSum χ ψ * star (gaussSum χ ψ) = (Fintype.card R : ℂ) := by
  have hinv := transform_inversion ψ hψ χ 1
  simp only [transform_primitive_character χ hχ, mul_one, map_one, mul_one] at hinv
  rw [star_gaussSum_eq]
  exact Eq.trans (by
      change gaussSum χ ψ * (∑ a : R, χ⁻¹ a * ψ⁻¹ a) = _
      rw [Finset.mul_sum]
      simp only [AddChar.inv_apply]
      apply Finset.sum_congr rfl
      intro a _
      ring)
    hinv

theorem primitive_gaussSum_norm_sq (hψ : ψ.IsPrimitive) :
    ‖gaussSum χ ψ‖ ^ 2 = (Fintype.card R : ℝ) := by
  apply Complex.ofReal_inj.mp
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  simpa only [starRingEnd_apply, mul_comm, Complex.ofReal_natCast] using
    primitive_gaussSum_mul_conjugate χ hχ ψ hψ

end OAI.SevenEighths.FiniteFourier

namespace OAI.SevenEighths.FiniteConductor
open SevenEighths.FiniteFourier
open scoped Classical

theorem exists_character_factor_iff {G H : Type*} [Group G] [CommGroup H]
    [Finite H] (q : G →* H) (χ : G →* ℂˣ) :
    (∃ φ : H →* ℂˣ, φ.comp q = χ) ↔ q.ker ≤ χ.ker := by
  constructor
  · rintro ⟨φ, rfl⟩ g hg
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply,
      MonoidHom.mem_ker.mp hg, map_one]
  · intro hker
    let θ :=
      MonoidHom.liftOfSurjective q.rangeRestrict q.rangeRestrict_surjective ⟨χ, by
        simpa only [MonoidHom.ker_rangeRestrict] using hker⟩
    have hθ : θ.comp q.rangeRestrict = χ := MonoidHom.liftOfRightInverse_comp ..
    obtain ⟨φ, hφ⟩ := MonoidHom.domRestrict_surjective ℂ q.range θ
    refine ⟨φ, ?_⟩
    exact Eq.trans rfl <| Eq.trans (by rw [← hφ]; rfl) hθ

variable {R : Type*} [CommRing R] [Finite R]

def quotientUnits (I : Ideal R) : Rˣ →* (R ⧸ I)ˣ :=
  Units.map (Ideal.Quotient.mk I).toMonoidHom

def FactorsThroughIdeal (χ : MulChar R ℂ) (I : Ideal R) : Prop :=
  ∃ φ : MulChar (R ⧸ I) ℂ,
    φ.toUnitHom.comp (quotientUnits I) = χ.toUnitHom

omit [Finite R] in
theorem quotientUnits_eq_one_iff (I : Ideal R) (u : Rˣ) :
    quotientUnits I u = 1 ↔ (u : R) - 1 ∈ I := by
  rw [← Units.val_inj]
  exact Ideal.Quotient.mk_eq_one_iff_sub_mem _

variable (χ : MulChar R ℂ)

theorem factorsThroughIdeal_iff (I : Ideal R) :
    FactorsThroughIdeal χ I ↔
      ∀ u : Rˣ, (u : R) - 1 ∈ I → χ (u : R) = 1 := by
  let := Finite.of_surjective _ <| Ideal.Quotient.mk_surjective (I := I)
  have hfactor : FactorsThroughIdeal χ I ↔
      ∃ φ : (R ⧸ I)ˣ →* ℂˣ, φ.comp (quotientUnits I) = χ.toUnitHom := by
    constructor
    · rintro ⟨φ, hφ⟩
      exact ⟨φ.toUnitHom, hφ⟩
    · rintro ⟨φ, hφ⟩
      refine ⟨MulChar.ofUnitHom φ, ?_⟩
      simpa using hφ
  rw [hfactor, exists_character_factor_iff]
  constructor
  · intro h u hu
    exact congrArg Units.val <| h <| quotientUnits_eq_one_iff I u |>.mpr hu
  · intro h u hu
    apply Units.ext
    exact h u <| quotientUnits_eq_one_iff I u |>.mp hu

theorem primitiveOnIdeals_iff_no_descent :
    IsPrimitiveOnIdeals χ ↔ ∀ I : Ideal R, I ≠ ⊥ → ¬ FactorsThroughIdeal χ I := by
  simp only [IsPrimitiveOnIdeals, factorsThroughIdeal_iff]
  push Not
  rfl

omit [Finite R] in

theorem factorization_with_source_mask (I : Ideal R)
    (φ : MulChar (R ⧸ I) ℂ)
    (hφ : φ.toUnitHom.comp (quotientUnits I) = χ.toUnitHom) (a : R) :
    χ a = if IsUnit a then φ <| Ideal.Quotient.mk I a else 0 := by
  classical
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    simp only [u.isUnit, ite_true]
    exact congrArg (fun f : Rˣ →* ℂˣ => ((f u : ℂˣ) : ℂ)) hφ |>.symm
  · simp only [ha, ite_false, MulChar.map_nonunit _ ha]

end OAI.SevenEighths.FiniteConductor

namespace OAI.SevenEighths.CharacterTransport
open SevenEighths.FiniteFourier
variable {R S : Type*} [CommRing R] [CommRing S]

variable (e : R ≃+* S) (χ : MulChar S ℂ)

def pullback : MulChar R ℂ where
  toFun := fun x => χ <| e x
  map_one' := by simp
  map_mul' := by intro x y; simp
  map_nonunit' := by
    intro x hx
    apply χ.map_nonunit
    intro h
    apply hx
    simpa using h.map e.symm.toMonoidHom

@[simp] theorem pullback_apply (x : R) :
    pullback e χ x = χ (e x) := rfl

@[simp] theorem pullback_symm :
    pullback e.symm (pullback e χ) = χ := by
  apply MulChar.ext'
  intro x
  simp

theorem primitive_pullback
    (hχ : IsPrimitiveOnIdeals χ) : IsPrimitiveOnIdeals <| pullback e χ := by
  intro I hI
  let J := I.comap e.symm.toRingHom
  have hJ : J ≠ ⊥ := by
    intro hJ
    apply hI
    apply le_antisymm _ bot_le
    intro x hx
    have he : e x ∈ J := by
      change e.symm (e x) ∈ I
      simpa using hx
    rw [hJ] at he
    exact e.injective <| by simpa using he
  obtain ⟨u, hu, hχu⟩ := hχ J hJ
  let v := Units.map e.symm.toMonoidHom u
  refine ⟨v, ?_, ?_⟩
  · change e.symm (u : S) - 1 ∈ I
    change e.symm ((u : S) - 1) ∈ I at hu
    simpa using hu
  · simpa [v, pullback] using hχu

end OAI.SevenEighths.CharacterTransport

namespace OAI.SevenEighths.FiniteConductor
open SevenEighths.FiniteFourier
open scoped Classical

section QuotientBounds
variable {R : Type*} [CommRing R]

theorem quotient_card_le_of_le {I J : Ideal R} [Finite <| R ⧸ J] (hJI : J ≤ I) :
    Nat.card (R ⧸ I) ≤ Nat.card (R ⧸ J) :=
  Nat.card_le_card_of_surjective _ <| Ideal.Quotient.factor_surjective hJI

theorem quotient_inf_card_le_mul (I J : Ideal R) [Finite <| R ⧸ I] [Finite <| R ⧸ J] :
    Nat.card (R ⧸ I ⊓ J) ≤ Nat.card (R ⧸ I) * Nat.card (R ⧸ J) := by
  let f : R ⧸ I ⊓ J →+* (R ⧸ I) × (R ⧸ J) :=
    (Ideal.Quotient.factor inf_le_left).prod <| Ideal.Quotient.factor inf_le_right
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact ⟨Ideal.Quotient.eq_zero_iff_mem.mp <| congrArg Prod.fst hx,
      Ideal.Quotient.eq_zero_iff_mem.mp <| congrArg Prod.snd hx⟩
  simpa only [Nat.card_prod] using Nat.card_le_card_of_injective f hf

variable (M : Ideal R) (I : Ideal <| R ⧸ M)

noncomputable def quotientComapEquiv :
    R ⧸ I.comap (Ideal.Quotient.mk M) ≃+* (R ⧸ M) ⧸ I :=
  RingEquiv.ofBijective (Ideal.quotientMap I (Ideal.Quotient.mk M) le_rfl)
    ⟨Ideal.quotientMap_injective,
      Ideal.quotientMap_surjective Ideal.Quotient.mk_surjective⟩

theorem quotient_comap_card :
    Nat.card (R ⧸ I.comap (Ideal.Quotient.mk M)) = Nat.card ((R ⧸ M) ⧸ I) :=
  Nat.card_congr (quotientComapEquiv M I).toEquiv

end QuotientBounds

section FiniteRing
variable {R : Type*} [CommRing R] [Finite R]

variable (χ : MulChar R ℂ)

theorem primitive_of_maximal_descent (I : Ideal R)
    (φ : MulChar (R ⧸ I) ℂ)
    (hφ : φ.toUnitHom.comp (quotientUnits I) = χ.toUnitHom)
    (hI : Maximal (FactorsThroughIdeal χ) I) : IsPrimitiveOnIdeals φ := by
  let := Finite.of_surjective _ <| Ideal.Quotient.mk_surjective (I := I)
  apply primitiveOnIdeals_iff_no_descent φ |>.mpr
  intro J hJ hdesc
  let K := J.comap <| Ideal.Quotient.mk I
  have hK : FactorsThroughIdeal χ K := by
    apply factorsThroughIdeal_iff χ K |>.mpr
    intro u hu
    have huJ : ((quotientUnits I u : (R ⧸ I)ˣ) : R ⧸ I) - 1 ∈ J := by
      change Ideal.Quotient.mk I ((u : R) - 1) ∈ J at hu
      change Ideal.Quotient.mk I (u : R) - 1 ∈ J
      simpa only [map_sub, map_one] using hu
    exact congrArg (fun f : Rˣ →* ℂˣ => ((f u : ℂˣ) : ℂ)) hφ |>.symm.trans <| factorsThroughIdeal_iff φ J |>.mp hdesc _ huJ
  have hKI := hI.2 hK <| by
    intro x hx
    change Ideal.Quotient.mk I x ∈ J
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact J.zero_mem
  apply hJ
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr <| hKI hx

variable (J : Ideal R) (hJ : FactorsThroughIdeal χ J)
include hJ

theorem exists_primitive_quotient_above :
    ∃ (I : Ideal R) (φ : MulChar (R ⧸ I) ℂ),
      J ≤ I ∧ φ.toUnitHom.comp (quotientUnits I) = χ.toUnitHom ∧
      IsPrimitiveOnIdeals φ ∧ Maximal (FactorsThroughIdeal χ) I := by
  let := Finite.of_injective
    (fun I : Ideal R => (I : Set R)) SetLike.coe_injective
  obtain ⟨I, hJI, hI⟩ := Finite.exists_le_maximal hJ
  obtain ⟨φ, hφ⟩ := hI.1
  exact ⟨I, φ, hJI, hφ, primitive_of_maximal_descent χ I φ hφ hI, hI⟩

theorem exists_primitive_quotient_above_with_bound_and_mask :
    ∃ (I : Ideal R) (φ : MulChar (R ⧸ I) ℂ),
      J ≤ I ∧ φ.toUnitHom.comp (quotientUnits I) = χ.toUnitHom ∧
      IsPrimitiveOnIdeals φ ∧ Maximal (FactorsThroughIdeal χ) I ∧
      Nat.card (R ⧸ I) ≤ Nat.card (R ⧸ J) ∧
      ∀ a : R, χ a = if IsUnit a then φ <| Ideal.Quotient.mk I a else 0 := by
  let := Finite.of_surjective _ <| Ideal.Quotient.mk_surjective (I := J)
  obtain ⟨I, φ, hJI, hφ, hprimitive, hmaximal⟩ := exists_primitive_quotient_above χ J hJ
  exact ⟨I, φ, hJI, hφ, hprimitive, hmaximal, quotient_card_le_of_le hJI,
    factorization_with_source_mask χ I φ hφ⟩

end FiniteRing
variable {A : Type*} [CommRing A] [IsDedekindDomain A] [Infinite A]

theorem absNorm_le_of_le {I J : Ideal A} [Finite <| A ⧸ J] (hJI : J ≤ I) :
    I.absNorm ≤ J.absNorm := quotient_card_le_of_le hJI

theorem absNorm_inf_le_mul (I J : Ideal A) [Finite <| A ⧸ I] [Finite <| A ⧸ J] :
    (I ⊓ J).absNorm ≤ I.absNorm * J.absNorm := quotient_inf_card_le_mul I J

theorem absNorm_comap_eq_quotient_card (M : Ideal A) (I : Ideal <| A ⧸ M) :
    (I.comap <| Ideal.Quotient.mk M).absNorm = Nat.card ((A ⧸ M) ⧸ I) := quotient_comap_card M I

theorem exists_primitive_residue_quotient_above_with_norm_and_mask
    (M : Ideal A) [Finite <| A ⧸ M] (χ : MulChar (A ⧸ M) ℂ)
    (J : Ideal <| A ⧸ M) (hJ : FactorsThroughIdeal χ J) :
    ∃ (I : Ideal (A ⧸ M)) (φ : MulChar ((A ⧸ M) ⧸ I) ℂ),
      J ≤ I ∧ φ.toUnitHom.comp (quotientUnits I) = χ.toUnitHom ∧
      IsPrimitiveOnIdeals φ ∧ Maximal (FactorsThroughIdeal χ) I ∧
      (I.comap <| Ideal.Quotient.mk M).absNorm ≤
        (J.comap <| Ideal.Quotient.mk M).absNorm ∧
      ∀ a : A ⧸ M, χ a = if IsUnit a then φ <| Ideal.Quotient.mk I a else 0 := by
  obtain ⟨I, φ, hJI, hφ, hprimitive, hmaximal, hcard, hmask⟩ :=
    exists_primitive_quotient_above_with_bound_and_mask χ J hJ
  refine ⟨I, φ, hJI, hφ, hprimitive, hmaximal, ?_, hmask⟩
  simpa only [absNorm_comap_eq_quotient_card] using hcard

end OAI.SevenEighths.FiniteConductor

namespace OAI.SevenEighths

namespace FiniteConductor
variable {R : Type*} [CommRing R] [Finite R]

theorem FactorsThroughIdeal.bot (χ : MulChar R ℂ) : FactorsThroughIdeal χ ⊥ := by
  rw [factorsThroughIdeal_iff]
  intro u hu
  rw [sub_eq_zero.mp hu, map_one]

end FiniteConductor

namespace ConductorPresentation
open SevenEighths.FiniteFourier SevenEighths.FiniteConductor
open scoped Classical

noncomputable section

section Transport
variable {A : Type*} [CommRing A]

variable (M : Ideal A) (I : Ideal <| A ⧸ M)

section
variable (φ : MulChar ((A ⧸ M) ⧸ I) ℂ)

def quotientCharacter : MulChar (A ⧸ I.comap (Ideal.Quotient.mk M)) ℂ :=
  CharacterTransport.pullback (quotientComapEquiv M I) φ

@[simp] theorem quotientCharacter_mk (a : A) :
    quotientCharacter M I φ (Ideal.Quotient.mk _ a) =
      φ (Ideal.Quotient.mk I <| Ideal.Quotient.mk M a) := rfl

theorem primitive_quotientCharacter (hφ : IsPrimitiveOnIdeals φ) :
    IsPrimitiveOnIdeals <| quotientCharacter M I φ :=
  CharacterTransport.primitive_pullback _ _ hφ

end

theorem source_le_comap :
    M ≤ I.comap (Ideal.Quotient.mk M) := by
  intro a ha
  change Ideal.Quotient.mk M a ∈ I
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  exact I.zero_mem

end Transport
variable {A : Type*} [CommRing A] [IsDedekindDomain A] [Infinite A]

variable (M : Ideal A) [Finite <| A ⧸ M]

theorem comap_ne_bot (I : Ideal <| A ⧸ M) :
    I.comap (Ideal.Quotient.mk M) ≠ ⊥ := by
  let :=
    Finite.of_surjective _ <| Ideal.Quotient.mk_surjective (I := I)
  have hpos : 0 < (I.comap <| Ideal.Quotient.mk M).absNorm := by
    rw [absNorm_comap_eq_quotient_card]
    exact Nat.card_pos
  intro hzero
  rw [hzero, Ideal.absNorm_bot] at hpos
  exact lt_irrefl 0 hpos

variable (χ : MulChar (A ⧸ M) ℂ)

theorem exists_primitive_presentation_above_quotient
    (J : Ideal <| A ⧸ M) (hJ : FactorsThroughIdeal χ J) :
    ∃ (K : Ideal A) (φ : MulChar (A ⧸ K) ℂ),
      M ≤ K ∧ J.comap (Ideal.Quotient.mk M) ≤ K ∧ K ≠ ⊥ ∧
      IsPrimitiveOnIdeals φ ∧ K.absNorm ≤ (J.comap <| Ideal.Quotient.mk M).absNorm ∧
      ∀ a : A, χ (Ideal.Quotient.mk M a) =
        if IsUnit <| Ideal.Quotient.mk M a then φ <| Ideal.Quotient.mk K a else 0 := by
  obtain ⟨I, ψ, hJI, hψ, hprimitive, hmaximal, hnorm, hmask⟩ :=
    exists_primitive_residue_quotient_above_with_norm_and_mask M χ J hJ
  refine ⟨I.comap <| Ideal.Quotient.mk M, quotientCharacter M I ψ,
    source_le_comap M I, Ideal.comap_mono hJI, comap_ne_bot M I,
    primitive_quotientCharacter M I ψ hprimitive, hnorm, ?_⟩
  intro a
  exact hmask <| Ideal.Quotient.mk M a

theorem exists_primitive_presentation :
    ∃ (K : Ideal A) (φ : MulChar (A ⧸ K) ℂ),
      M ≤ K ∧ K ≠ ⊥ ∧ IsPrimitiveOnIdeals φ ∧ K.absNorm ≤ M.absNorm ∧
      ∀ a : A, χ (Ideal.Quotient.mk M a) =
        if IsUnit <| Ideal.Quotient.mk M a then φ <| Ideal.Quotient.mk K a else 0 := by
  obtain ⟨K, φ, hMK, hbotK, hK, hprimitive, hnorm, hmask⟩ :=
    exists_primitive_presentation_above_quotient M χ ⊥ <| FactorsThroughIdeal.bot χ
  refine ⟨K, φ, hMK, hK, hprimitive, ?_, hmask⟩
  simpa only [← RingHom.ker_eq_comap_bot, Ideal.mk_ker] using hnorm

end

end ConductorPresentation

end OAI.SevenEighths

namespace OAI.SevenEighths.ResidueCharacter
open scoped Classical
variable {A : Type*} [CommRing A]

section
variable {M L : Ideal A} (hML : M ≤ L) (χ : MulChar (A ⧸ L) ℂ)

def inflate :
    MulChar (A ⧸ M) ℂ :=
  MulChar.ofUnitHom <| χ.toUnitHom.comp
    <| Units.map (Ideal.Quotient.factor hML).toMonoidHom

theorem inflate_apply_unit (u : (A ⧸ M)ˣ) :
    inflate hML χ u = χ (Ideal.Quotient.factor hML (u : A ⧸ M)) :=
  MulChar.ofUnitHom_coe _ u

theorem inflate_apply (x : A ⧸ M) :
    inflate hML χ x = if IsUnit x then χ <| Ideal.Quotient.factor hML x else 0 := rfl

theorem inflate_mk (a : A) :
    inflate hML χ (Ideal.Quotient.mk M a) =
      if IsUnit <| Ideal.Quotient.mk M a then χ <| Ideal.Quotient.mk L a else 0 := inflate_apply hML χ <| Ideal.Quotient.mk M a

theorem inflate_global_units (hχ : ∀ u : Aˣ, χ (Ideal.Quotient.mk L u) = 1) :
    ∀ u : Aˣ, inflate hML χ (Ideal.Quotient.mk M u) = 1 := by
  intro u
  rw [inflate_mk]
  simp only [u.isUnit.map <| Ideal.Quotient.mk M, ite_true, hχ]

end

variable (I J : Ideal A)

theorem isUnit_mk_inf_iff (a : A) :
    IsUnit (Ideal.Quotient.mk (I ⊓ J) a) ↔
      IsUnit (Ideal.Quotient.mk I a) ∧ IsUnit (Ideal.Quotient.mk J a) := by
  constructor
  · intro h
    constructor
    · exact (h.map <| Ideal.Quotient.factor <| show I ⊓ J ≤ I from inf_le_left)
    · exact (h.map <| Ideal.Quotient.factor <| show I ⊓ J ≤ J from inf_le_right)
  · rintro ⟨hI, hJ⟩
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hI
    obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp hJ
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    have hbI : a * b - 1 ∈ I :=
      Ideal.Quotient.mk_eq_one_iff_sub_mem _ |>.mp hb
    have hcJ : a * c - 1 ∈ J :=
      Ideal.Quotient.mk_eq_one_iff_sub_mem _ |>.mp hc
    apply isUnit_iff_exists_inv.mpr
    refine ⟨Ideal.Quotient.mk (I ⊓ J) <| b + c - a * b * c, ?_⟩
    rw [← map_mul]
    apply Ideal.Quotient.mk_eq_one_iff_sub_mem _ |>.mpr
    rw [show a * (b + c - a * b * c) - 1 = -((a * b - 1) * (a * c - 1)) by ring]
    exact ⟨I.neg_mem <| I.mul_mem_right _ hbI, J.neg_mem <| J.mul_mem_left _ hcJ⟩

theorem finite_quotient_inf [Finite <| A ⧸ I] [Finite <| A ⧸ J] :
    Finite <| A ⧸ I ⊓ J := by
  let f : A ⧸ I ⊓ J →+* (A ⧸ I) × (A ⧸ J) :=
    (Ideal.Quotient.factor inf_le_left).prod <| Ideal.Quotient.factor inf_le_right
  apply Finite.of_injective f
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact ⟨Ideal.Quotient.eq_zero_iff_mem.mp <| congrArg Prod.fst hx,
    Ideal.Quotient.eq_zero_iff_mem.mp <| congrArg Prod.snd hx⟩

variable (χ : MulChar (A ⧸ I) ℂ) (ψ : MulChar (A ⧸ J) ℂ)

def product :
    MulChar (A ⧸ I ⊓ J) ℂ :=
  inflate inf_le_left χ * inflate inf_le_right ψ

theorem product_mk (a : A) :
    product I J χ ψ (Ideal.Quotient.mk (I ⊓ J) a) =
      χ (Ideal.Quotient.mk I a) * ψ (Ideal.Quotient.mk J a) := by
  rw [product, MulChar.mul_apply, inflate_mk, inflate_mk]
  by_cases ha : IsUnit (Ideal.Quotient.mk (I ⊓ J) a)
  · simp only [ha, ite_true]
  · simp only [ha, ite_false, zero_mul]
    by_cases hI : IsUnit (Ideal.Quotient.mk I a)
    · rw [MulChar.map_nonunit _ fun hJ =>
          ha <| isUnit_mk_inf_iff I J a |>.mpr ⟨hI, hJ⟩, mul_zero]
    · rw [MulChar.map_nonunit _ hI, zero_mul]

theorem product_global_units (hχ : ∀ u : Aˣ, χ (Ideal.Quotient.mk I u) = 1)
    (hψ : ∀ u : Aˣ, ψ (Ideal.Quotient.mk J u) = 1) :
    ∀ u : Aˣ, product I J χ ψ (Ideal.Quotient.mk (I ⊓ J) u) = 1 := by
  intro u
  rw [product_mk, hχ, hψ, one_mul]

end OAI.SevenEighths.ResidueCharacter
