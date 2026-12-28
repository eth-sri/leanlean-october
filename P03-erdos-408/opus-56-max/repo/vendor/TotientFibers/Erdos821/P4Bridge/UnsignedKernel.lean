module

public import Erdos821.P4Bridge.RawPairing
public import Erdos821.P4Probe.AuxTupleLaw

@[expose] public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Bridge

open Blueprint.Graph P4Probe

noncomputable section

variable {P : PrimeGroups} {J ell m : ℕ}

variable (ν : Pattern P J ell m) (block : P.BigGroup → Bool)

def tupleMultiplier
    (C : ℕ) (θ ζ) (a : SideTuple ν block false) (b : SideTuple ν block true)  :=
  Blueprint.Analytic.mellin
    (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a *
      Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b) ζ *
    Blueprint.Analytic.e (θ * C *
      Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a *
      Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b)

section
variable (Q : ℕ) (h ξ θ ζ : ℝ)

section
variable (C : ℕ)

def auxCorrection
    (a : SideTuple ν block false) (b : SideTuple ν block true)  :=
  Blueprint.Analytic.expect (analyticGroups P) (sideCounts ν block false) fun dA =>
    Blueprint.Analytic.expect (analyticGroups P) (sideCounts ν block true) fun dB =>
      Blueprint.Analytic.cellKernel (analyticGroups P) (sideCounts ν block false) Q h ξ
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) dA)
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a) *
      Blueprint.Analytic.cellKernel (analyticGroups P) (sideCounts ν block true) Q h ξ
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) dB)
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b) *
      tupleMultiplier ν block C θ ζ dA dB

def correctionConditional
    (f : SideTuple ν block true → ℂ) (g : SideTuple ν block false → ℂ)  :=
  Blueprint.Analytic.expect (analyticGroups P) (sideCounts ν block true) fun b =>
    Blueprint.Analytic.expect (analyticGroups P) (sideCounts ν block false) fun a =>
      star (f b) * g a * auxCorrection ν block Q h ξ θ ζ C a b

end

def unsignedKernel (a b)  :=
  ∑ u : P.BigAux J, if ν.matchesBig a b then
    (ν.bigAuxMass u * ν.freshMass b : ℝ) *
    (selectedKernel ν block false Q h ξ
      (selectedProduct ν block false u) (selectedEndpoint ν block false b) *
    selectedKernel ν block true Q h ξ
      (selectedProduct ν block true u) (selectedEndpoint ν block true a)) *
    imaginaryPower (ν.DBig a u) ζ * phase (θ * ν.DBig a u)
  else 0

end

lemma unsignedKernel_join
    (hV : ∀ g, 0 < P.V g) (Q) (h ξ θ ζ : ℝ)
    (s s') (a a') (b b')
    (t t') :
    unsignedKernel ν block Q h ξ θ ζ (labelJoin ν block s a b t) (labelJoin ν block s' a' b' t') =
      if s = s' then
        (Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) a' *
          Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) b' *
          P.idealMass t' : ℝ) *
        Blueprint.Analytic.mellin (rowProduct (sharedRows ν) s) ζ *
        auxCorrection ν block Q h ξ θ ζ (rowProduct (sharedRows ν) s) a' b
      else 0 := by
  unfold unsignedKernel
  by_cases hs : s = s'
  · subst s'
    simp only [matchesBig_join, ite_true]
    let C := rowProduct (sharedRows ν) s
    let H : SideTuple ν block false → SideTuple ν block true → ℂ := fun dA dB =>
      Blueprint.Analytic.cellKernel (analyticGroups P) (sideCounts ν block false) Q h ξ
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) dA)
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a') *
      Blueprint.Analytic.cellKernel (analyticGroups P) (sideCounts ν block true) Q h ξ
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) dB)
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b) *
      tupleMultiplier ν block C θ ζ dA dB
    have ht (u : P.BigAux J) :
        (ν.bigAuxMass u * ν.freshMass (labelJoin ν block s a' b' t') : ℝ) *
        (selectedKernel ν block false Q h ξ (selectedProduct ν block false u)
          (selectedEndpoint ν block false (labelJoin ν block s a' b' t')) *
        selectedKernel ν block true Q h ξ (selectedProduct ν block true u)
          (selectedEndpoint ν block true (labelJoin ν block s a b t))) *
        imaginaryPower (ν.DBig (labelJoin ν block s a b t) u) ζ *
        phase (θ * ν.DBig (labelJoin ν block s a b t) u) =
        ν.freshMass (labelJoin ν block s a' b' t') * Blueprint.Analytic.mellin C ζ *
          (ν.bigAuxMass u *
            H (selectedAuxTuple ν block false u) (selectedAuxTuple ν block true u)) := by
      rw [DBig_split ν block, sharedPrefixProduct_join_rows,
        selectedEndpoint_join_false, selectedEndpoint_join_true,
        selectedKernel_eq ν block false hV, selectedKernel_eq ν block true hV]
      have hm := multiplier_factor C (selectedProduct ν block false u)
        (selectedProduct ν block true u) (rowProduct_pos _ s)
        (selectedProduct_pos ν block false u) (selectedProduct_pos ν block true u) θ ζ
      dsimp only [H, tupleMultiplier, C, sideCounts]
      simp only [selectedAuxTuple_product, Complex.ofReal_mul, Nat.cast_mul, mul_assoc]
      grind
    simp_rw [ht]
    rw [← Finset.mul_sum, bigAux_selected_pair_expect ν block hV H,
      freshMass_join ν block hV]
    unfold auxCorrection Blueprint.Analytic.expect
    dsimp only [H]
    simp only [Finset.mul_sum, Complex.ofReal_mul, mul_assoc]
    rfl
  · simp [matchesBig_join, hs]

lemma analyticError_eq
    (Q) (h ξ θ ζ : ℝ) (C : ℕ)
    (f : SideTuple ν block true → ℂ) (g : SideTuple ν block false → ℂ) :
    Blueprint.Analytic.comparisonError (analyticGroups P)
      (sideCounts ν block false) (sideCounts ν block true) Q h ξ (θ * C) ζ f g =
      rawConditional ν block C θ ζ f g - correctionConditional ν block Q h ξ θ ζ C f g := by
  unfold Blueprint.Analytic.comparisonError rawConditional correctionConditional
    auxCorrection tupleMultiplier Blueprint.Analytic.expect
  simp only [mul_sub, Finset.sum_sub_distrib, mul_assoc]
