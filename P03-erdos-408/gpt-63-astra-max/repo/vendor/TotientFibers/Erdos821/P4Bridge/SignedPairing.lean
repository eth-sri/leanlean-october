module

public import Erdos821.P4Bridge.AveragedTests
public import Erdos821.P4Probe.AuxTupleLaw

@[expose] public noncomputable section

namespace Erdos821.P4Bridge
open Blueprint.Graph P4Probe
attribute [local instance] Classical.propDecidable
variable {P : PrimeGroups} {J ell m : ℕ}

variable (ν : Pattern P J ell m) (block : P.BigGroup → Bool)

lemma rawPrefixKernel_join
    (s s' : SharedRows ν) (a a' : SideTuple ν block false) (b b' : SideTuple ν block true)
    (t t' : P.BigLabels ell) (θ ζ : ℝ) :
    rawPrefixKernel P J ell θ ζ (labelJoin ν block s a b t) (labelJoin ν block s' a' b' t') =
      if (s, a, b) = (s', a', b') then
        (P.idealMass t' : ℂ) * imaginaryPower
          (rowProduct (sharedRows ν) s *
            Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a *
            Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b) ζ *
          phase (θ * (rowProduct (sharedRows ν) s *
            Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a *
            Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b))
      else 0 := by
  unfold rawPrefixKernel rawTransition
  rw [splitBigLabels_labelJoin, splitBigLabels_labelJoin]
  simp only [prefixSplit ν block |>.symm.injective.eq_iff]
  have hprod := prefixProduct_labelJoin ν block s a b t
  rw [splitBigLabels_labelJoin] at hprod
  simp only at hprod
  rw [hprod]
  split_ifs <;> simp

lemma rawFullPair_states (θ ζ : ℝ) (f g : P.BigLabels (J + ell) → ℂ) :
    idealFullPair (rawPrefixKernel P J ell θ ζ) f g =
      ∑ s : SharedRows ν, ∑ a : SideTuple ν block false, ∑ b : SideTuple ν block true,
        ∑ t : P.BigLabels ell, ∑ t' : P.BigLabels ell,
          ((rowWeight (sharedRows ν) s *
            Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) a *
            Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) b *
            P.idealMass t * P.idealMass t' : ℝ) : ℂ) *
          star (f <| labelJoin ν block s a b t) * g (labelJoin ν block s a b t') *
          (imaginaryPower (rowProduct (sharedRows ν) s *
            Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a *
            Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b) ζ *
          phase (θ * (rowProduct (sharedRows ν) s *
            Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a *
            Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b))) := by
  unfold idealFullPair
  rw [sum_labels ν block]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro t _
  rw [sum_labels ν block]
  simp only [rawPrefixKernel_join, idealMass_labelJoin, Prod.mk.injEq, ite_and,
    mul_ite, ite_mul, mul_zero, zero_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  apply Finset.sum_congr rfl
  intro t' _
  simp only [Complex.ofReal_mul]
  ring

section
variable (hV : ∀ g, 0 < P.V g)
include hV

lemma conditionalF_eq_tail (f : P.BigLabels (J + ell) → ℂ)
    (hf : ∀ s a a' b t, f (labelJoin ν block s a b t) = f (labelJoin ν block s a' b t))
    (s : SharedRows ν) (a : SideTuple ν block false) (b : SideTuple ν block true) :
    conditionalF ν block f s b = ∑ t : P.BigLabels ell,
      (P.idealMass t : ℂ) * f (labelJoin ν block s a b t) := by
  have hs : (∑ x : SideTuple ν block false,
      (Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) x : ℂ)) = 1 := by
    exact_mod_cast sideWeight_sum hV <| patternAuxCoordinates ν block false
  unfold conditionalF
  simp_rw [hf s _ a b, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
  rw [← Finset.sum_mul, hs, one_mul]

lemma conditionalG_eq_tail (g : P.BigLabels (J + ell) → ℂ)
    (hg : ∀ s a b b' t, g (labelJoin ν block s a b t) = g (labelJoin ν block s a b' t))
    (s : SharedRows ν) (a : SideTuple ν block false) (b : SideTuple ν block true) :
    conditionalG ν block g s a = ∑ t : P.BigLabels ell,
      (P.idealMass t : ℂ) * g (labelJoin ν block s a b t) := by
  have hs : (∑ y : SideTuple ν block true,
      (Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) y : ℂ)) = 1 := by
    exact_mod_cast sideWeight_sum hV <| patternAuxCoordinates ν block true
  unfold conditionalG
  simp_rw [hg s a _ b, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
  rw [← Finset.sum_mul, hs, one_mul]

end

def rawConditional (C : ℕ) (θ ζ : ℝ)
    (f : SideTuple ν block true → ℂ) (g : SideTuple ν block false → ℂ) : ℂ :=
  Blueprint.Analytic.expect (analyticGroups P) (sideCounts ν block true) fun b =>
    Blueprint.Analytic.expect (analyticGroups P) (sideCounts ν block false) fun a =>
      star (f b) * g a *
      (Blueprint.Analytic.mellin
        ((Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a : ℝ) *
          Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b) ζ *
      Blueprint.Analytic.e (θ * C *
        Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a *
        Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b))

lemma rawFullPair_conditional
    (hV : ∀ g, 0 < P.V g) (θ ζ : ℝ) (f g : P.BigLabels (J + ell) → ℂ)
    (hf : ∀ s a a' b t, f (labelJoin ν block s a b t) = f (labelJoin ν block s a' b t))
    (hg : ∀ s a b b' t, g (labelJoin ν block s a b t) = g (labelJoin ν block s a b' t)) :
    idealFullPair (rawPrefixKernel P J ell θ ζ) f g =
      ∑ s : SharedRows ν, (rowWeight (sharedRows ν) s : ℂ) *
        Blueprint.Analytic.mellin (rowProduct (sharedRows ν) s) ζ *
        rawConditional ν block (rowProduct (sharedRows ν) s) θ ζ
          (conditionalF ν block f s) (conditionalG ν block g s) := by
  rw [rawFullPair_states]
  apply Finset.sum_congr rfl
  intro s _
  unfold rawConditional Blueprint.Analytic.expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  rw [conditionalF_eq_tail ν block hV f hf s a b, conditionalG_eq_tail ν block hV g hg s a b]
  dsimp only [sideCounts]
  rw [multiplier_factor _ _ _ (rowProduct_pos _ s)
    (sideProduct_pos _ a) (sideProduct_pos _ b) θ ζ]
  simp only [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal,
    Finset.mul_sum, Finset.sum_mul, Complex.ofReal_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t' _
  apply Finset.sum_congr rfl
  intro t _
  ring

def tupleMultiplier
    (C : ℕ) (θ ζ : ℝ) (a : SideTuple ν block false) (b : SideTuple ν block true) : ℂ :=
  Blueprint.Analytic.mellin
    ((Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a : ℝ) *
      Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b) ζ *
    Blueprint.Analytic.e (θ * C *
      Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a *
      Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b)

section
variable (Q : ℕ) (h ξ θ ζ : ℝ)

def auxCorrection (C : ℕ)
    (a : SideTuple ν block false) (b : SideTuple ν block true) : ℂ :=
  Blueprint.Analytic.expect (analyticGroups P) (sideCounts ν block false) fun dA =>
    Blueprint.Analytic.expect (analyticGroups P) (sideCounts ν block true) fun dB =>
      Blueprint.Analytic.cellKernel (analyticGroups P) (sideCounts ν block false) Q h ξ
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) dA)
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a) *
      Blueprint.Analytic.cellKernel (analyticGroups P) (sideCounts ν block true) Q h ξ
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) dB)
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b) *
      tupleMultiplier ν block C θ ζ dA dB

def correctionConditional (C : ℕ)
    (f : SideTuple ν block true → ℂ) (g : SideTuple ν block false → ℂ) : ℂ :=
  Blueprint.Analytic.expect (analyticGroups P) (sideCounts ν block true) fun b =>
    Blueprint.Analytic.expect (analyticGroups P) (sideCounts ν block false) fun a =>
      star (f b) * g a * auxCorrection ν block Q h ξ θ ζ C a b

def unsignedKernel (a b : P.BigLabels <| J + ell) : ℂ :=
  ∑ u : P.BigAux J, if ν.matchesBig a b then
    ((ν.bigAuxMass u * ν.freshMass b : ℝ) : ℂ) *
    (selectedKernel ν block false Q h ξ
      (selectedProduct ν block false u) (selectedEndpoint ν block false b) *
    selectedKernel ν block true Q h ξ
      (selectedProduct ν block true u) (selectedEndpoint ν block true a)) *
    imaginaryPower (ν.DBig a u) ζ * phase (θ * ν.DBig a u)
  else 0

end

lemma unsignedKernel_join (hV : ∀ g, 0 < P.V g) (Q : ℕ) (h ξ θ ζ : ℝ)
    (s s' : SharedRows ν) (a a' : SideTuple ν block false) (b b' : SideTuple ν block true)
    (t t' : P.BigLabels ell) :
    unsignedKernel ν block Q h ξ θ ζ (labelJoin ν block s a b t) (labelJoin ν block s' a' b' t') =
      if s = s' then
        ((Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) a' *
          Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) b' *
          P.idealMass t' : ℝ) : ℂ) *
        Blueprint.Analytic.mellin (rowProduct (sharedRows ν) s) ζ *
        auxCorrection ν block Q h ξ θ ζ (rowProduct (sharedRows ν) s) a' b
      else 0 := by
  unfold unsignedKernel
  by_cases hs : s = s'
  · subst s'
    simp only [matchesBig_join, ite_true]
    let C := rowProduct (sharedRows ν) s
    let H := fun dA dB =>
      Blueprint.Analytic.cellKernel (analyticGroups P) (sideCounts ν block false) Q h ξ
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) dA)
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a') *
      Blueprint.Analytic.cellKernel (analyticGroups P) (sideCounts ν block true) Q h ξ
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) dB)
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b) *
      tupleMultiplier ν block C θ ζ dA dB
    have ht (u : P.BigAux J) :
        ((ν.bigAuxMass u * ν.freshMass (labelJoin ν block s a' b' t') : ℝ) : ℂ) *
        (selectedKernel ν block false Q h ξ (selectedProduct ν block false u)
          (selectedEndpoint ν block false <| labelJoin ν block s a' b' t') *
        selectedKernel ν block true Q h ξ (selectedProduct ν block true u)
          (selectedEndpoint ν block true <| labelJoin ν block s a b t)) *
        imaginaryPower (ν.DBig (labelJoin ν block s a b t) u) ζ *
        phase (θ * ν.DBig (labelJoin ν block s a b t) u) =
        (ν.freshMass <| labelJoin ν block s a' b' t' : ℂ) * Blueprint.Analytic.mellin C ζ *
          ((ν.bigAuxMass u : ℂ) *
            H (selectedAuxTuple ν block false u) (selectedAuxTuple ν block true u)) := by
      rw [DBig_split ν block, sharedPrefixProduct_join_rows,
        selectedEndpoint_join_false, selectedEndpoint_join_true,
        selectedKernel_eq ν block false hV, selectedKernel_eq ν block true hV]
      have hm := multiplier_factor C (selectedProduct ν block false u)
        (selectedProduct ν block true u) (rowProduct_pos _ s)
        (selectedProduct_pos ν block false u) (selectedProduct_pos ν block true u) θ ζ
      dsimp only [C] at hm
      dsimp only [H, tupleMultiplier, C, sideCounts]
      simp only [selectedAuxTuple_product, Complex.ofReal_mul, Nat.cast_mul, mul_assoc]
      simp only [mul_assoc] at hm
      linear_combination (ν.bigAuxMass u : ℂ) *
        (ν.freshMass <| labelJoin ν block s a' b' t' : ℂ) *
        (Blueprint.Analytic.cellKernel (analyticGroups P)
          (selectedCounts <| patternAuxCoordinates ν block false) Q h ξ
          (selectedProduct ν block false u)
          (Blueprint.Analytic.product (analyticGroups P)
            (selectedCounts <| patternAuxCoordinates ν block false) a') *
        Blueprint.Analytic.cellKernel (analyticGroups P)
          (selectedCounts <| patternAuxCoordinates ν block true) Q h ξ
          (selectedProduct ν block true u)
          (Blueprint.Analytic.product (analyticGroups P)
            (selectedCounts <| patternAuxCoordinates ν block true) b)) * hm
    simp_rw [ht]
    rw [← Finset.mul_sum, bigAux_selected_pair_expect ν block hV H,
      freshMass_join ν block hV]
    unfold auxCorrection Blueprint.Analytic.expect
    dsimp only [H]
    simp only [Finset.mul_sum, Complex.ofReal_mul, mul_assoc]
    rfl
  · simp [matchesBig_join, hs]

lemma analyticError_eq (Q : ℕ) (h ξ θ ζ : ℝ) (C : ℕ)
    (f : SideTuple ν block true → ℂ) (g : SideTuple ν block false → ℂ) :
    Blueprint.Analytic.comparisonError (analyticGroups P)
      (sideCounts ν block false) (sideCounts ν block true) Q h ξ (θ * C) ζ f g =
      rawConditional ν block C θ ζ f g - correctionConditional ν block Q h ξ θ ζ C f g := by
  unfold Blueprint.Analytic.comparisonError rawConditional correctionConditional
    auxCorrection tupleMultiplier Blueprint.Analytic.expect
  simp only [mul_sub, Finset.sum_sub_distrib, mul_assoc]

variable (hV : ∀ g, 0 < P.V g) (Q : ℕ) (h ξ θ ζ : ℝ) (f g : P.BigLabels (J + ell) → ℂ)
include hV

lemma unsignedFullPair_states :
    idealFullPair (unsignedKernel ν block Q h ξ θ ζ) f g =
      ∑ s : SharedRows ν, ∑ a : SideTuple ν block false, ∑ b : SideTuple ν block true,
        ∑ t : P.BigLabels ell, ∑ a' : SideTuple ν block false,
        ∑ b' : SideTuple ν block true, ∑ t' : P.BigLabels ell,
          ((rowWeight (sharedRows ν) s *
            Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) a *
            Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) b *
            P.idealMass t *
            Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) a' *
            Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) b' *
            P.idealMass t' : ℝ) : ℂ) *
          star (f <| labelJoin ν block s a b t) * g (labelJoin ν block s a' b' t') *
          Blueprint.Analytic.mellin (rowProduct (sharedRows ν) s) ζ *
          auxCorrection ν block Q h ξ θ ζ (rowProduct (sharedRows ν) s) a' b := by
  unfold idealFullPair
  rw [sum_labels ν block]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro t _
  rw [sum_labels ν block]
  simp only [unsignedKernel_join ν block hV, idealMass_labelJoin,
    mul_ite, ite_mul, mul_zero, zero_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  apply Finset.sum_congr rfl
  intro a' _
  apply Finset.sum_congr rfl
  intro b' _
  apply Finset.sum_congr rfl
  intro t' _
  simp only [Complex.ofReal_mul]
  ring

lemma unsignedFullPair_conditional :
    idealFullPair (unsignedKernel ν block Q h ξ θ ζ) f g =
      ∑ s : SharedRows ν, (rowWeight (sharedRows ν) s : ℂ) *
        Blueprint.Analytic.mellin (rowProduct (sharedRows ν) s) ζ *
        correctionConditional ν block Q h ξ θ ζ (rowProduct (sharedRows ν) s)
          (conditionalF ν block f s) (conditionalG ν block g s) := by
  rw [unsignedFullPair_states ν block hV]
  apply Finset.sum_congr rfl
  intro s _
  rw [sum_six_permute]
  unfold correctionConditional Blueprint.Analytic.expect
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a' _
  let wx := Blueprint.Analytic.tupleWeight (analyticGroups P) <| sideCounts ν block false
  let wy := Blueprint.Analytic.tupleWeight (analyticGroups P) <| sideCounts ν block true
  let K := ((rowWeight (sharedRows ν) s * wy b * wx a' : ℝ) : ℂ) *
    Blueprint.Analytic.mellin (rowProduct (sharedRows ν) s) ζ *
    auxCorrection ν block Q h ξ θ ζ (rowProduct (sharedRows ν) s) a' b
  calc
    _ = star (conditionalF ν block f s b) * conditionalG ν block g s a' * K :=
      Eq.trans (by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro b' _
      apply Finset.sum_congr rfl
      intro t' _
      dsimp only [K, wx, wy]
      simp only [Complex.ofReal_mul]
      ring) <| sum_four_factor wx (P.idealMass (M := ell)) wy (P.idealMass (M := ell))
        (fun a t => f <| labelJoin ν block s a b t)
        (fun b' t' => g <| labelJoin ν block s a' b' t') K
    _ = _ := by
      dsimp only [K, wx, wy]
      simp only [Complex.ofReal_mul]
      ring

end Erdos821.P4Bridge
