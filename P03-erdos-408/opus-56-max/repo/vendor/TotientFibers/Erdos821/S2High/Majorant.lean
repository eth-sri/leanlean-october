module

public import Erdos821.S2High.Baseline

@[expose] public noncomputable section

namespace Erdos821.S2High

open Erdos821.Blueprint.Graph

variable {P : PrimeGroups} {J ell m : ℕ}

section
variable (ν : Pattern P J ell m)

def coefficientSup  :=
  sSup (Set.range (fun z : P.BigLabels (J + ell) × P.BigLabels (J + ell) × P.BigAux J =>
    ‖ν.coefficient z.1 z.2.1 z.2.2‖))

theorem coefficientSup_nonneg : 0 ≤ coefficientSup ν := by
  classical
  let α := P.BigLabels (J + ell) × P.BigLabels (J + ell) × P.BigAux J
  by_cases hα : Nonempty α
  · obtain ⟨z⟩ := hα
    exact (norm_nonneg _).trans (le_csSup (by simp) (show ‖ν.coefficient z.1 z.2.1 z.2.2‖ ∈ Set.range (fun z : α => ‖ν.coefficient z.1 z.2.1 z.2.2‖) by grind))
  · unfold coefficientSup
    rw [show Set.range (fun z : α => ‖ν.coefficient z.1 z.2.1 z.2.2‖) = ∅ by
        apply Set.eq_empty_of_forall_notMem
        intro y hy
        rcases hy with ⟨z, _⟩
        exact hα ⟨z⟩]
    simp

def majorantPattern : Pattern P J ell m :=
  { ν with
    coefficient := fun _ _ _ => (coefficientSup ν : ℂ)
    coefficient_aux_ext := by
      grind }

end

variable {F : FixedData} (A : Model F P J m)

def majorantModel  :=
  { A with pattern := fun i => majorantPattern (A.pattern i) }

theorem majorantModel_patternMass :
    (majorantModel A).patternMass = A.patternMass := by
  classical
  apply Finset.sum_congr rfl
  intro i hi
  classical
  let α := P.BigLabels (J + F.ell) × P.BigLabels (J + F.ell) × P.BigAux J
  have hnorm : ‖(coefficientSup (A.pattern i) : ℂ)‖ = coefficientSup (A.pattern i) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (coefficientSup_nonneg (A.pattern i))]
  by_cases hα : Nonempty α
  · let : Nonempty α := hα
    change sSup (Set.range (fun z : α => ‖(coefficientSup (A.pattern i) : ℂ)‖)) = coefficientSup (A.pattern i)
    rw [show Set.range (fun _ : α => ‖(coefficientSup (A.pattern i) : ℂ)‖) = {coefficientSup (A.pattern i)} by grind]
    simp
  · have hRange : Set.range (fun z : α => ‖(A.pattern i).coefficient z.1 z.2.1 z.2.2‖) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro y hy
      rcases hy with ⟨z, _⟩
      exact hα ⟨z⟩
    have hMajRange : Set.range (fun z : α => ‖(coefficientSup (A.pattern i) : ℂ)‖) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro y hy
      rcases hy with ⟨z, _⟩
      exact hα ⟨z⟩
    change sSup (Set.range (fun z : α => ‖(coefficientSup (A.pattern i) : ℂ)‖)) =
      sSup (Set.range (fun z : α => ‖(A.pattern i).coefficient z.1 z.2.1 z.2.2‖))
    grind
