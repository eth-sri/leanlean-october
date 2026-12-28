module

public import OAI.NumberTheory.DirichletL.FiniteConductor
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

@[expose] public section

namespace OAI.SevenEighths.FiniteConductor

open SevenEighths.FiniteFourier

open scoped Classical

noncomputable section

section

variable {R : Type*} [CommRing R]

theorem quotient_card_le_of_le {I J : Ideal R} [Finite (R ⧸ J)] (hJI : J ≤ I) :
    Nat.card (R ⧸ I) ≤ Nat.card (R ⧸ J) :=
  Nat.card_le_card_of_surjective _ (Ideal.Quotient.factor_surjective hJI)

noncomputable def quotientComapEquiv (M : Ideal R) (I : Ideal (R ⧸ M)) :
    R ⧸ I.comap (Ideal.Quotient.mk M) ≃+* (R ⧸ M) ⧸ I :=
  RingEquiv.ofBijective (Ideal.quotientMap I (Ideal.Quotient.mk M) le_rfl)
    ⟨Ideal.quotientMap_injective,
      Ideal.quotientMap_surjective Ideal.Quotient.mk_surjective⟩

end

section

variable {R : Type*} [CommRing R] [Finite R]

variable (χ : MulChar R ℂ)

theorem primitive_of_maximal_descent (I : Ideal R)
    (φ : MulChar (R ⧸ I) ℂ)
    (hφ : φ.toUnitHom.comp (quotientUnits I) = χ.toUnitHom)
    (hI : Maximal (FactorsThroughIdeal χ) I) : IsPrimitiveOnIdeals φ := by
  let : Finite (R ⧸ I) := Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := I))
  apply (show IsPrimitiveOnIdeals φ ↔ ∀ I : Ideal (R ⧸ I), I ≠ ⊥ → ¬ FactorsThroughIdeal φ I by
      simp only [IsPrimitiveOnIdeals, factorsThroughIdeal_iff]
      push Not
      rfl).mpr
  intro J hJ hdesc
  let K : Ideal R := J.comap (Ideal.Quotient.mk I)
  apply hJ
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hI.2 (by
      apply (factorsThroughIdeal_iff χ K).mpr
      intro u hu
      exact (congrArg (fun f => (f u : ℂ)) hφ).symm.trans ((factorsThroughIdeal_iff φ J).mp hdesc _ (by
          change Ideal.Quotient.mk I (u - 1) ∈ J at hu
          change Ideal.Quotient.mk I u - 1 ∈ J
          simpa  using hu))) (by
          intro x hx
          change Ideal.Quotient.mk I x ∈ J
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
          exact J.zero_mem)) hx)

theorem exists_primitive_quotient_above_with_bound_and_mask (J) (hJ : FactorsThroughIdeal χ J) :
    ∃ (I : Ideal R) (φ : MulChar (R ⧸ I) ℂ),
      J ≤ I ∧ φ.toUnitHom.comp (quotientUnits I) = χ.toUnitHom ∧
      IsPrimitiveOnIdeals φ ∧ Maximal (FactorsThroughIdeal χ) I ∧
      Nat.card (R ⧸ I) ≤ Nat.card (R ⧸ J) ∧
      ∀ a : R, χ a = if IsUnit a then φ (Ideal.Quotient.mk I a) else 0 := by
  let : Finite (R ⧸ J) := Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := J))
  obtain ⟨I, φ, hJI, hφ, hprimitive, hmaximal⟩ := show ∃ (I : Ideal R) (φ : MulChar (R ⧸ I) ℂ), J ≤ I ∧ φ.toUnitHom.comp (quotientUnits I) = χ.toUnitHom ∧ IsPrimitiveOnIdeals φ ∧ Maximal (FactorsThroughIdeal χ) I by
      let : Finite (Ideal R) := Finite.of_injective
        (fun I => (I : Set R)) SetLike.coe_injective
      obtain ⟨I, hJI, hI⟩ := Finite.exists_le_maximal hJ
      obtain ⟨φ, hφ⟩ := hI.1
      grind [primitive_of_maximal_descent]
  exact ⟨I, φ, hJI, hφ, hprimitive, hmaximal, quotient_card_le_of_le hJI,
    by
        intro a
        classical
        by_cases ha : IsUnit a
        · obtain ⟨u, rfl⟩ := ha
          simp only [u.isUnit, ite_true]
          exact (congrArg (fun f : Rˣ →* ℂˣ => (f u : ℂ)) hφ).symm
        · simp only [ha, ite_false, MulChar.map_nonunit _ ha]⟩

end

variable {A : Type*} [CommRing A] [IsDedekindDomain A] [Infinite A]

theorem absNorm_le_of_le {I J : Ideal A} [Finite (A ⧸ J)] (hJI : J ≤ I) :
    I.absNorm ≤ J.absNorm := by
  simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using
    quotient_card_le_of_le hJI

theorem absNorm_inf_le_mul (I J : Ideal A) [Finite (A ⧸ I)] [Finite (A ⧸ J)] :
    (I ⊓ J).absNorm ≤ I.absNorm * J.absNorm := by
  simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using
    by
        let f : A ⧸ I ⊓ J →+* (A ⧸ I) × A ⧸ J :=
          (Ideal.Quotient.factor inf_le_left).prod (Ideal.Quotient.factor inf_le_right)
        simpa  using Nat.card_le_card_of_injective f (by
            apply (injective_iff_map_eq_zero f).mpr
            intro x hx
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            apply Ideal.Quotient.eq_zero_iff_mem.mpr
            exact ⟨Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.fst hx),
              Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.snd hx)⟩)

variable (M : Ideal A)

theorem absNorm_comap_eq_quotient_card (I : Ideal (A ⧸ M)) :
    (I.comap (Ideal.Quotient.mk M)).absNorm = Nat.card ((A ⧸ M) ⧸ I) := by
  simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using Nat.card_congr (quotientComapEquiv M I).toEquiv

theorem exists_primitive_residue_quotient_above_with_norm_and_mask [Finite (A ⧸ M)] (χ : MulChar (A ⧸ M) ℂ)
    (J : Ideal (A ⧸ M)) (hJ : FactorsThroughIdeal χ J) :
    ∃ (I : Ideal (A ⧸ M)) (φ : MulChar ((A ⧸ M) ⧸ I) ℂ),
      J ≤ I ∧ φ.toUnitHom.comp (quotientUnits I) = χ.toUnitHom ∧
      IsPrimitiveOnIdeals φ ∧ Maximal (FactorsThroughIdeal χ) I ∧
      (I.comap (Ideal.Quotient.mk M)).absNorm ≤
        (J.comap (Ideal.Quotient.mk M)).absNorm ∧
      ∀ a : A ⧸ M, χ a = if IsUnit a then φ (Ideal.Quotient.mk I a) else 0 := by
  obtain ⟨I, φ, hJI, hφ, hprimitive, hmaximal, hcard, hmask⟩ :=
    exists_primitive_quotient_above_with_bound_and_mask χ J hJ
  refine ⟨I, φ, hJI, hφ, hprimitive, hmaximal, ?_, hmask⟩
  simpa only [absNorm_comap_eq_quotient_card] using hcard
