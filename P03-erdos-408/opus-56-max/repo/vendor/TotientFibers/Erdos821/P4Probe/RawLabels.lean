module

public import Erdos821.P4Probe.Probability

@[expose] public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe

open Blueprint.Graph

noncomputable section

section
variable (P : PrimeGroups) (J ell : ℕ)

def splitBigLabels :
    P.BigLabels (J + ell) ≃ P.BigLabels J × P.BigLabels ell where
  toFun a := (fun g i => a g (Fin.castAdd ell i), fun g i => a g (Fin.natAdd J i))
  invFun a := fun g => Fin.addCases (a.1 g) (a.2 g)
  left_inv a := by
    funext g i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  right_inv a := by
    simp

lemma idealMass_split (a) :
    P.idealMass a = P.idealMass ((splitBigLabels P J ell a).1) *
      P.idealMass ((splitBigLabels P J ell a).2) := by
  unfold PrimeGroups.idealMass
  simp only [Fin.prod_univ_add]
  rw [Finset.prod_mul_distrib]
  rfl

end

variable {P : PrimeGroups} {J : ℕ}

section
variable {ell m : ℕ}

lemma raw_shared_iff (g) (i) :
    (rawPattern P J ell m).shared g i ↔ i.val < J := by
  constructor
  · rintro ⟨j, hj, _⟩
    exact congrArg Fin.val hj ▸ j.isLt
  · intro hi
    refine ⟨⟨i.val, hi⟩, ?_, ?_⟩
    · apply Fin.ext
      rfl
    · simp [rawPattern]

lemma raw_matches_prefix
    (a b) :
    (rawPattern P J ell m).matchesBig a b ↔
      (splitBigLabels P J ell a).1 = (splitBigLabels P J ell b).1 := by
  constructor
  · intro h
    funext g j
    exact h g _ ((raw_shared_iff g.val _).mpr j.isLt)
  · intro h g i hi
    let j : Fin J := ⟨i.val, (raw_shared_iff g.val i).mp hi⟩
    have he : Fin.castAdd ell j = i := by grind
    have hv := congrFun (congrFun h g) j
    change a g _ = b g _ at hv
    grind

lemma raw_freshMass_tail (b) :
    (rawPattern P J ell m).freshMass b = P.idealMass ((splitBigLabels P J ell b).2) := by
  unfold Pattern.freshMass PrimeGroups.idealMass
  apply Finset.prod_congr rfl
  intro g _
  rw [Fin.prod_univ_add, show (∏ i : Fin J, if (rawPattern P J ell m).shared g.val (Fin.castAdd ell i) then 1 else P.mu g.val (b g _)) = 1 by
      apply Finset.prod_eq_one
      grind [raw_shared_iff], one_mul]
  apply Finset.prod_congr rfl
  intro i _
  rw [ite_eq_right (by
      rw [raw_shared_iff]
      simp)]
  rfl

end

def prefixProduct (a : P.BigLabels J)  :=
  ∏ g, ∏ i, (a g i).val

lemma raw_DBig_prefix {ell m }
    (a) (u) :
    (rawPattern P J ell m).DBig a u = prefixProduct ((splitBigLabels P J ell a).1) := by
  unfold Pattern.DBig prefixProduct
  apply Finset.prod_congr rfl
  intro g _
  apply Finset.prod_congr rfl
  intro i _
  rfl
