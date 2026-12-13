module

public import OAI.NumberTheory.DirichletL.IdealCharacter

@[expose] public noncomputable section

namespace OAI.SevenEighths.RayOrthogonality
open scoped Classical

section FiniteMonoid
variable {R : Type*} [CommMonoid R] [Finite R]

def characters (H : Subgroup Rˣ) : Subgroup <| MulChar R ℂ :=
  MulChar.subgroupOrderIsoSubgroupMulChar R ℂ H |>.ofDual

instance (H : Subgroup Rˣ) : Fintype <| characters H := Fintype.ofFinite _

variable (H : Subgroup Rˣ)

theorem mem_characters_iff (χ : MulChar R ℂ) :
    χ ∈ characters H ↔ ∀ u ∈ H, χ u = 1 :=
  MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff

theorem card_characters :
    Fintype.card (characters H) = Nat.card (Rˣ ⧸ H) := by
  rw [← Nat.card_eq_fintype_card]
  exact MulChar.card_subgroupOrderIsoSubgroupMulChar

theorem exists_character_ne_one {u : Rˣ} (hu : u ∉ H) :
    ∃ χ : characters H, (χ : MulChar R ℂ) u ≠ 1 := by
  by_contra hn
  apply hu
  have hh := (MulChar.mem_subgroupOrderIsoSubgroupMulChar_symm_iff).mpr <| by
    intro χ hχ
    by_contra h
    exact hn ⟨⟨χ, hχ⟩, h⟩
  simpa only [characters, OrderDual.toDual_ofDual, OrderIso.symm_apply_apply] using hh

theorem sum_characters_unit (u : Rˣ) :
    ∑ χ : characters H, (χ : MulChar R ℂ) u =
      if u ∈ H then (Nat.card <| Rˣ ⧸ H : ℂ) else 0 := by
  by_cases hu : u ∈ H
  · simp only [hu, ite_true]
    calc
      _ = ∑ _χ : characters H, (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro χ _
        exact mem_characters_iff H χ |>.mp χ.property u hu
      _ = _ := by simp [card_characters]
  · simp only [hu, ite_false]
    obtain ⟨χ, hχ⟩ := exists_character_ne_one H hu
    refine eq_zero_of_mul_eq_self_left hχ ?_
    simp only [Finset.mul_sum, ← MulChar.mul_apply]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ fun χ' ↦ rfl

def inUnitSubgroup (r : R) : Prop :=
  ∃ u : Rˣ, (u : R) = r ∧ u ∈ H

theorem sum_characters (r : R) :
    ∑ χ : characters H, (χ : MulChar R ℂ) r =
      if inUnitSubgroup H r then (Nat.card <| Rˣ ⧸ H : ℂ) else 0 := by
  by_cases hr : IsUnit r
  · obtain ⟨u, rfl⟩ := hr
    rw [sum_characters_unit, show inUnitSubgroup H (u : R) ↔ u ∈ H by
      constructor
      · rintro ⟨v, hv, h⟩
        exact (Units.ext hv) ▸ h
      · exact fun h ↦ ⟨u, rfl, h⟩]
  · simp only [show ¬ inUnitSubgroup H r by
        rintro ⟨u, rfl, _⟩
        exact hr u.isUnit, ite_false]
    exact Finset.sum_eq_zero fun χ _ ↦ MulChar.map_nonunit χ.val hr

theorem ray_card_pos : 0 < Nat.card (Rˣ ⧸ H) :=
  Nat.card_pos

end FiniteMonoid

section Residues
variable {A : Type*} [CommRing A] (M : Ideal A) [Finite <| A ⧸ M]

def globalUnits : Subgroup (A ⧸ M)ˣ :=
  Units.map (Ideal.Quotient.mk M).toMonoidHom |>.range

abbrev rayCharacters := characters <| globalUnits M

theorem mem_rayCharacters_iff (χ : MulChar (A ⧸ M) ℂ) :
    χ ∈ rayCharacters M ↔ IdealCharacter.UnitInvariant M χ := by
  rw [mem_characters_iff]
  constructor
  · intro h u
    exact h _ ⟨u, rfl⟩
  · intro h u hu
    obtain ⟨v, rfl⟩ := hu
    exact h v

section PrincipalIdeals
variable [IsDomain A] [IsPrincipalIdealRing A]

def idealCharacter (χ : rayCharacters M) : Ideal A →*₀ ℂ :=
  IdealCharacter.ofResidue M χ <| mem_rayCharacters_iff M χ |>.mp χ.property

theorem norm_idealCharacter_le_one (χ : rayCharacters M) (I : Ideal A) :
    ‖idealCharacter M χ I‖ ≤ 1 := IdealCharacter.norm_ofResidue_le_one M χ _ I

theorem idealCharacter_one (I : Ideal A) :
    idealCharacter M 1 I =
      if I = ⊥ then 0 else if IsCoprime I M then 1 else 0 :=
  IdealCharacter.ofResidue_one M I

end PrincipalIdeals

end Residues

end OAI.SevenEighths.RayOrthogonality

namespace OAI.SevenEighths.RayQuotient
open SevenEighths.RayOrthogonality
open scoped Classical
variable {A : Type*} [CommRing A] (M : Ideal A) [Finite <| A ⧸ M]
    (H : Subgroup (A ⧸ M)ˣ) (hH : globalUnits M ≤ H)

abbrev Characters := characters H
abbrev classNumber := Nat.card <| (A ⧸ M)ˣ ⧸ H
theorem classNumber_pos : 0 < classNumber M H := ray_card_pos H

include hH

theorem character_unitInvariant (χ : Characters M H) :
    IdealCharacter.UnitInvariant M χ := fun u => mem_characters_iff H χ |>.mp χ.property _ <| hH ⟨u, rfl⟩

def toFullRay : Characters M H →* rayCharacters M where
  toFun χ := ⟨χ, mem_rayCharacters_iff M χ |>.mpr <| character_unitInvariant M H hH χ⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

theorem toFullRay_injective : Function.Injective <| toFullRay M H hH := by
  intro χ ψ heq
  exact Subtype.ext <| congrArg (fun ρ : rayCharacters M => (ρ : MulChar (A ⧸ M) ℂ)) heq

@[simp] theorem toFullRay_eq_one (χ : Characters M H) :
    toFullRay M H hH χ = 1 ↔ χ = 1 := by
  rw [← map_one <| toFullRay M H hH]
  exact toFullRay_injective M H hH |>.eq_iff

variable [IsDomain A] [IsPrincipalIdealRing A]

section
variable (χ : Characters M H)

def idealCharacter : Ideal A →*₀ ℂ :=
  IdealCharacter.ofResidue M χ <| character_unitInvariant M H hH χ

theorem idealCharacter_eq_fullRay :
    idealCharacter M H hH χ = RayOrthogonality.idealCharacter M (toFullRay M H hH χ) := rfl

end

def identityClass : Set <| Ideal A :=
  {I | I ≠ ⊥ ∧ ∃ a : A, Ideal.span ({a} : Set A) = I ∧
    inUnitSubgroup H (Ideal.Quotient.mk M a)}

omit [Finite <| A ⧸ M] in
theorem identityClass_iff_generator {I : Ideal A} (hI : I ≠ ⊥) :
    I ∈ identityClass M H ↔
      inUnitSubgroup H (Ideal.Quotient.mk M <| Submodule.IsPrincipal.generator I) := by
  constructor
  · rintro ⟨_, a, ha, u, hua, huH⟩
    have hga : Associated (Submodule.IsPrincipal.generator I) a := by
      rw [← ha]
      exact Submodule.IsPrincipal.associated_generator_span_self a
    obtain ⟨v, hv⟩ := hga
    let w := Units.map (Ideal.Quotient.mk M).toMonoidHom v
    refine ⟨u * w⁻¹, ?_, H.mul_mem huH <| H.inv_mem <| hH ⟨v, rfl⟩⟩
    have hq := congrArg (Ideal.Quotient.mk M) hv
    simp only [map_mul] at hq
    change (u : A ⧸ M) * ((Units.map (Ideal.Quotient.mk M).toMonoidHom v)⁻¹ :
      (A ⧸ M)ˣ) = _
    rw [hua, ← hq]
    change (Ideal.Quotient.mk M <| Submodule.IsPrincipal.generator I) *
      (w : A ⧸ M) * (w⁻¹ : (A ⧸ M)ˣ) = _
    simp
  · intro h
    exact ⟨hI, _, Ideal.span_singleton_generator I, h⟩

theorem norm_idealCharacter_le_one (χ : Characters M H) (I : Ideal A) :
    ‖idealCharacter M H hH χ I‖ ≤ 1 :=
  IdealCharacter.norm_ofResidue_le_one M χ _ I

theorem sum_idealCharacters (I : Ideal A) :
    ∑ χ : Characters M H, idealCharacter M H hH χ I =
      if I ∈ identityClass M H then (classNumber M H : ℂ) else 0 := by
  by_cases hI : I = ⊥
  · subst I
    simp [idealCharacter, identityClass]
  · have heq (χ : Characters M H) : idealCharacter M H hH χ I =
        (χ : MulChar (A ⧸ M) ℂ) (Ideal.Quotient.mk M <| Submodule.IsPrincipal.generator I) := IdealCharacter.ofResidue_of_generator M χ _ hI <| Ideal.span_singleton_generator I
    simp only [heq, sum_characters, identityClass_iff_generator M H hH hI, classNumber]

theorem average_idealCharacters (I : Ideal A) :
    (∑ χ : Characters M H, idealCharacter M H hH χ I) / (classNumber M H : ℂ) =
      if I ∈ identityClass M H then 1 else 0 := by
  rw [sum_idealCharacters]
  split_ifs <;> simp [show (classNumber M H : ℂ) ≠ 0 by exact_mod_cast classNumber_pos M H |>.ne']

end OAI.SevenEighths.RayQuotient
