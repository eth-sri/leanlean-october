module

public import Erdos821.P3Clean.GroupGain
public import Erdos821.P3Clean.SplitGroups

/-! The aggregate conditioning map over all small groups. -/

@[expose] public noncomputable section

attribute [local instance 10000] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph

local instance (priority := 11000) boolEqDecidable (b c : Bool) : Decidable (b = c) :=
  instDecidableEqBool b c

theorem conditioning_pi_normSq_bound {I : Type*} [Fintype I] [DecidableEq I]
    {α β : I → Type*} [∀ i, Fintype (β i)]
    (s : ∀ i, Finset (α i)) (projection : ∀ i, α i → β i) (u : I → ℂ)
    (C) (hC : ∀ i d, ‖u i‖ ^ 2 * ((s i |>.filter
      fun a => projection i a = d).card : ℝ) ≤ C) (f : (∀ i, α i) → ℂ) :
    ∑ d : ∀ i, β i,
      ‖(∏ i, u i) * ∑ a ∈ (Fintype.piFinset s).filter
        (fun a => (fun i => projection i (a i)) = d), f a‖ ^ 2 ≤
      C ^ Fintype.card I * ∑ a ∈ Fintype.piFinset s, ‖f a‖ ^ 2 := by
  have hfilter (d : ∀ i, β i)
      (dec : DecidablePred (fun (a : ∀ i, α i) => (fun i => projection i (a i)) = d)) :
      @Finset.filter _ (fun a => (fun i => projection i (a i)) = d) dec (Fintype.piFinset s) =
        Fintype.piFinset (fun i => (s i).filter (fun a => projection i a = d i)) := by
    grind
  apply conditioning_normSq_bound (Fintype.piFinset s)
    (fun a i => projection i _) (fun _ => ∏ i, u i)
  intro d
  rw [hfilter d]
  simp only [norm_prod, ← Finset.prod_pow, Fintype.card_piFinset, Nat.cast_prod]
  rw [← Finset.prod_mul_distrib]
  calc
    _ ≤ _ := by
      apply Finset.prod_le_prod₀
      · intro i _
        positivity
      · intro i _
        exact hC i _
    _ = _ := by simp

def smallArrayStates (P) (M) (y : P.SmallResidues) :
    Finset (SmallLabels P M) :=
  Fintype.piFinset (fun g => Finset.univ.filter
    (fun a => Function.Injective a ∧ ∀ i, y g (a i) = 0))

def smallArrayPrefix {P } (J ell) (a : SmallLabels P (J + ell)) :
    SmallLabels P J := fun g j => a g (Fin.castAdd ell j)

def smallArrayCoefficient (F) (P : PrimeGroups) (J) (y : P.SmallResidues)  :=
  ∏ g : P.SmallGroup, (normalizedSmallCoefficient F J (P.V g.val)
    ((Finset.univ.filter (fun p => y g p = 0)).card) : ℂ)
