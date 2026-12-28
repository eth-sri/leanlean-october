module

public import Erdos821.P3Clean.Structure

/-! Splitting the fixed small labels from the variable big labels. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph

variable {P : PrimeGroups}

abbrev SmallLabels (P : PrimeGroups) (M) :=
  (g : P.SmallGroup) → Fin M → P.Prime g.val

section
variable {M : ℕ}

def restrictSmall (a : P.Labels M) : SmallLabels P M := fun g => a g.val

section
variable (a : SmallLabels P M) (b : P.BigLabels M)

def joinLabels : P.Labels M :=
  fun g => if hg : P.big g = true then b ⟨g, hg⟩ else a ⟨g, by
    grind⟩

theorem joinLabels_small
    (g) : joinLabels a b g.val = a g := by
  simp [joinLabels, g.property]

theorem joinLabels_big
    (g) : joinLabels a b g.val = b g := by
  simp [joinLabels, g.property]

end

end

def splitLabels (P : PrimeGroups) (M : ℕ) : P.Labels M ≃ SmallLabels P M × P.BigLabels M where
  toFun a := (restrictSmall a, P.restrictBig a)
  invFun a := joinLabels a.1 a.2
  left_inv := by
    intro a
    funext g
    simp only [joinLabels, restrictSmall, PrimeGroups.restrictBig]
    simp
  right_inv := by
    intro a
    apply Prod.ext
    · funext g
      exact joinLabels_small a.1 a.2 g
    · funext g
      exact joinLabels_big a.1 a.2 g

theorem prod_group_split {R } [CommMonoid R] (f : P.Group → R) :
    ∏ g : P.Group, f g =
      (∏ g : P.SmallGroup, f g.val) * ∏ g : P.BigGroup, f g.val := by
  classical
  have h (g : P.Group) : ¬ P.big g = false ↔ P.big g = true := by
    simp
  let e : {g : P.Group // ¬ P.big g = false} ≃ P.BigGroup :=
    Equiv.subtypeEquivRight h
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun g => P.big g = false) f, show ∏ g : {g : P.Group // ¬ P.big g = false}, f g.val = ∏ g : P.BigGroup, f g.val from Fintype.prod_equiv e _ _ (fun _ => rfl)]

def smallPrefixProduct {M } (J) (hJM : J ≤ M) (a : SmallLabels P M)  :=
  ∏ g : P.SmallGroup, ∏ j : Fin J, (a g ⟨j.val, lt_of_lt_of_le j.isLt hJM⟩).val

variable {J ell m : ℕ} (ν : Pattern P J ell m) (a : P.Labels (J + ell))

theorem D_split (u) :
    ν.D a u = smallPrefixProduct J (Nat.le_add_right J ell) (restrictSmall a) *
      ν.DBig (P.restrictBig a) (fun g => u g.val) := by
  unfold Pattern.D Pattern.DBig smallPrefixProduct
  rw [prod_group_split]
  congr 1
  apply Finset.prod_congr rfl
  intro g _
  simp [ν.small g.val g.property, Pattern.slot, restrictSmall]

variable (b : P.Labels (J + ell))

theorem compatible_split :
    ν.compatible a b ↔
      (∀ g : P.SmallGroup, ∀ j : Fin J, a g.val (ν.slot j) = b g.val (ν.slot j)) ∧
        ν.matchesBig (P.restrictBig a) (P.restrictBig b) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro g j
      apply h g.val _
      exact ⟨j, rfl, by simp [ν.small g.val g.property]⟩
    · intro g i hi
      exact h g.val i hi
  · rintro ⟨hs, hb⟩ g i hi
    by_cases hg : P.big g = true
    · exact hb ⟨g, hg⟩ i hi
    · obtain ⟨j, rfl, _⟩ := hi
      exact hs ⟨g, by grind⟩ j

theorem ban_split (u) :
    ν.ban a b u ↔ ∀ g : P.BigGroup, ∀ i ∈ ν.changed g.val,
      ∀ j, u g.val i ≠ a g.val j ∧ u g.val i ≠ b g.val j := by
  constructor
  · intro h g i hi j
    exact h g.val i hi j
  · intro h g i hi j
    by_cases hg : P.big g = true
    · exact h ⟨g, hg⟩ i hi j
    · rw [ν.small g (by grind)] at hi
      grind
