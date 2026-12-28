module

public import Erdos821.P3Clean.TiltedIdealKernel

/-! The finite coefficient supremum used by the literal pattern-mass hypothesis. -/

@[expose] public noncomputable section

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

variable (A : Model F P J m)

section
variable (v : Fin A.patternCount)

def patternAmplitude  :=
  sSup (Set.range (fun z : P.BigLabels (J + F.ell) × P.BigLabels (J + F.ell) × P.BigAux J =>
    ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖))

theorem coefficient_norm_le_amplitude
    (a b) (u) :
    ‖(A.pattern v).coefficient a b u‖ ≤ patternAmplitude A v := le_csSup (Set.finite_range _).bddAbove ⟨(a, b, u), rfl⟩

theorem patternAmplitude_nonneg :
    0 ≤ patternAmplitude A v := by
  classical
  let T := P.BigLabels (J + F.ell) × P.BigLabels (J + F.ell) × P.BigAux J
  cases isEmpty_or_nonempty T with
  | inl h =>
    let : IsEmpty T := h
    change 0 ≤ sSup (Set.range (fun z : T => ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖))
    rw [show Set.range (fun z : T => ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖) = ∅ by
        ext x
        simp]
    simp
  | inr h =>
    obtain ⟨a, b, u⟩ := h.some
    exact (norm_nonneg _).trans (coefficient_norm_le_amplitude A v a b u)

end

theorem sum_patternAmplitude :
    ∑ v : Fin A.patternCount, patternAmplitude A v = A.patternMass := rfl
