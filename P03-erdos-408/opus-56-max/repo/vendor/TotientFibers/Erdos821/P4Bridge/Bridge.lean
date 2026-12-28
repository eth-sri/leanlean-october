module

public import Erdos821.P4Bridge.SignedPairing

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Bridge

open Blueprint.Graph P4Probe

noncomputable section

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

section
variable (hj : m ≤ J) (block : P.BigGroup → Bool) (Q : ℕ) (h ξ θ ζ : ℝ) (c : ProbeChoice P m block)

lemma signedRaw_eq
    (a b : P.BigLabels (J + F.ell)) :
    (((onePatternFamily F P J m (signedPattern hj block Q h ξ c)).model 1 ζ).idealRaw θ) a b =
      - (-1) ^ (∑ j, ((choiceBase hj c.val : Pattern P J F.ell m).changed j).card) *
      unsignedKernel (choiceBase hj c.val) block Q h ξ θ ζ a b := by
  dsimp only [onePatternFamily, Family.model, Model.idealRaw]
  simp only [Fin.sum_univ_one]
  unfold unsignedKernel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  let ν : Pattern P J F.ell m := choiceBase hj c.val
  change (if ν.matchesBig a b then
    (ν.bigAuxMass u * ν.freshMass b : ℝ) *
      (- (-1) ^ (∑ j, (ν.changed j).card) *
        selectedKernel ν block false Q h ξ (selectedProduct ν block false u)
          (selectedEndpoint ν block false b) *
        selectedKernel ν block true Q h ξ (selectedProduct ν block true u)
          (selectedEndpoint ν block true a)) * imaginaryPower (ν.DBig a u) ζ *
        phase (θ * ν.DBig a u) else 0) = _
  grind

lemma signedFullPair_eq
    (f g) :
    idealFullPair (((onePatternFamily F P J m (signedPattern hj block Q h ξ c)).model 1 ζ).idealRaw θ) f g =
      - (-1) ^ (∑ j, ((choiceBase hj c.val : Pattern P J F.ell m).changed j).card) *
        idealFullPair (unsignedKernel (choiceBase hj c.val)
          block Q h ξ θ ζ) f g := by
  unfold idealFullPair
  simp_rw [signedRaw_eq]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  ring

end

lemma analytic_mellin_norm (n ζ) : ‖Blueprint.Analytic.mellin n ζ‖ = 1 := by
  simp [Blueprint.Analytic.mellin, Complex.norm_exp]
