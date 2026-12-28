module

public import Erdos821.P3Edge.RowFinite
public import Mathlib.Algebra.Ring.IsFormallyReal

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

variable (A : Model F P J m)

lemma absKernel_eq (n) (rho theta) (i)
    (s t) :
    absoluteMemoryEdgeKernel A n rho theta i .all s t =
      edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s,
        if edgeChoiceValid A .all i s t c then ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0 := rfl

lemma row_kernel_set_finite {n } (rho theta) (i)
    (s) :
    Set.Finite {t | absoluteMemoryEdgeKernel A n rho theta i .all s t ≠ 0} := (show Set.Finite {t : P.MemoryState (J + F.ell) | ∃ c : EdgeChoice A s, edgeChoiceValid A .all i s t c} by
        classical
        exact (Set.finite_univ.image _).subset (by
            intro t ht
            obtain ⟨c, hc⟩ := ht
            exact ⟨(c, t.2.1), Set.mem_univ _, (show t = mkTarget A i s (c, t.2.1) by
                have h1 : t.1 = targetSmall A i s c := valid_target_small A i s t c hc
                have h3 : t.2.2 = targetMem A i s c := by
                  funext g
                  exact valid_target_mem A i s t c hc g
                simp only [mkTarget]
                grind).symm⟩)).subset (by
        intro t ht
        simp only [Set.mem_ofPred_eq] at ht ⊢
        rw [absKernel_eq] at ht
        by_contra hnone
        push Not at hnone
        exact (show (∑ c : EdgeChoice A s, if edgeChoiceValid A .all i s t c then ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0) ≠ 0 by grind) (by simp [show ∀ c : EdgeChoice A s, (if edgeChoiceValid A .all i s t c then ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0) = 0 by grind]))
