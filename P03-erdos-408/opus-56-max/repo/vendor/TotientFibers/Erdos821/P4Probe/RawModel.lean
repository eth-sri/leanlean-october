module

public import Erdos821.P4Probe.RawKernel

@[expose] public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe

open Blueprint.Graph

noncomputable section

variable (F : FixedData) (P : PrimeGroups) (J m : ℕ)

def rawFamily : Family F P J m where
  count := 1
  pattern := fun _ => rawPattern P J F.ell m

variable (hV : ∀ g, 0 < P.V g) (θ ζ : ℝ)
include hV

lemma rawModel_idealRaw_eq (a b : P.BigLabels (J + F.ell)) :
    ((rawFamily F P J m).model 1 ζ).idealRaw θ a b = rawPrefixKernel P J F.ell θ ζ a b := by
  have hcoef (u : P.BigAux J) : (rawPattern P J F.ell m).coefficient a b u = 1 := rfl
  dsimp only [rawFamily, Family.model, Model.idealRaw]
  simp only [Fin.sum_univ_one, raw_matches_prefix, raw_freshMass_tail, raw_DBig_prefix, hcoef, mul_one]
  unfold rawPrefixKernel rawTransition
  by_cases hp : (splitBigLabels P J F.ell a).1 = (splitBigLabels P J F.ell b).1
  · simp only [hp, ite_true, Complex.ofReal_mul]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, show ∑ u : P.BigAux J, ((rawPattern P J F.ell m).bigAuxMass u : ℂ) = 1 by exact_mod_cast idealMass_sum P J hV, one_mul]
  · simp [hp]

lemma rawModel_normBound :
    NormBound (P.idealMass (M := J + F.ell))
      (((rawFamily F P J m).model 1 ζ).idealRaw θ) 1 := by
  rw [show ((rawFamily F P J m).model 1 ζ).idealRaw θ = rawPrefixKernel P J F.ell θ ζ by grind [rawModel_idealRaw_eq]]
  apply finite_schur _ _ 1 (fun a => (idealMass_pos P (J + F.ell) hV a).le) (by norm_num)
  · intro a
    simp only [rawPrefixKernel_norm P J F.ell hV θ ζ]
    exact (show ∑ b, rawTransition P J F.ell a b = 1 by
        trans ∑ z : P.BigLabels J × P.BigLabels F.ell,
          if (splitBigLabels P J F.ell a).1 = z.1 then P.idealMass z.2 else 0
        · apply Fintype.sum_equiv (splitBigLabels P J F.ell)
          intro b
          rfl
        · rw [Fintype.sum_prod_type, Finset.sum_comm]
          simp
          exact idealMass_sum P F.ell hV).le
  grind [rawPrefixKernel_norm, rawTransition_column]
