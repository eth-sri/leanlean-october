module

public import Erdos821.P4Bridge.AveragedTests
public import Erdos821.P4Probe.RawModel

@[expose] public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Bridge

open Blueprint.Graph P4Probe

noncomputable section

variable {P : PrimeGroups} {J ell m : ℕ}

variable (ν : Pattern P J ell m) (block : P.BigGroup → Bool)

lemma rawPrefixKernel_join
    (s s') (a a') (b b')
    (t t') (θ ζ) :
    rawPrefixKernel P J ell θ ζ (labelJoin ν block s a b t) (labelJoin ν block s' a' b' t') =
      if (s, a, b) = (s', a', b') then
        P.idealMass t' * imaginaryPower
          (rowProduct (sharedRows ν) s *
            Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a *
            Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b) ζ *
          phase (θ * (rowProduct (sharedRows ν) s *
            Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a *
            Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b))
      else 0 := by
  unfold rawPrefixKernel rawTransition
  rw [splitBigLabels_labelJoin, splitBigLabels_labelJoin]
  simp only [show (prefixSplit ν block).symm (s, a, b) = (prefixSplit ν block).symm (s', a', b') ↔ (s, a, b) = (s', a', b') by simp]
  have hprod := show prefixProduct ((splitBigLabels P J ell (labelJoin ν block s a b t)).1) = rowProduct (sharedRows ν) s * Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a * Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b by
      rw [prefixProduct_split ν block, sharedPrefixProduct_join_rows,
        selectedEndpoint_join_false, selectedEndpoint_join_true]
  rw [splitBigLabels_labelJoin] at hprod
  rw [hprod]
  split_ifs <;> simp

lemma rawFullPair_states
    (θ ζ) (f g) :
    idealFullPair (rawPrefixKernel P J ell θ ζ) f g =
      ∑ s : SharedRows ν, ∑ a : SideTuple ν block false, ∑ b : SideTuple ν block true,
        ∑ t : P.BigLabels ell, ∑ t' : P.BigLabels ell,
          (rowWeight (sharedRows ν) s *
            Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) a *
            Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) b *
            P.idealMass t * P.idealMass t' : ℝ) *
          star (f (labelJoin ν block s a b t)) * g (labelJoin ν block s a b t') *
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

def rawConditional (C : ℕ) (θ ζ)
    (f : SideTuple ν block true → ℂ) (g : SideTuple ν block false → ℂ)  :=
  Blueprint.Analytic.expect (analyticGroups P) (sideCounts ν block true) fun b =>
    Blueprint.Analytic.expect (analyticGroups P) (sideCounts ν block false) fun a =>
      star (f b) * g a *
      (Blueprint.Analytic.mellin
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a *
          Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b) ζ *
      Blueprint.Analytic.e (θ * C *
        Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a *
        Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b))

lemma rawFullPair_conditional
    (hV : ∀ g, 0 < P.V g) (θ ζ) (f g)
    (hf : ∀ s a a' b t, f (labelJoin ν block s a b t) = f (labelJoin ν block s a' b t))
    (hg : ∀ s a b b' t, g (labelJoin ν block s a b t) = g (labelJoin ν block s a b' t)) :
    idealFullPair (rawPrefixKernel P J ell θ ζ) f g =
      ∑ s : SharedRows ν, rowWeight (sharedRows ν) s *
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
  rw [show conditionalF ν block f s b = ∑ t : P.BigLabels ell, (P.idealMass t : ℂ) * f (labelJoin ν block s a b t) by
      unfold conditionalF
      simp_rw [hf s _ a b, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
      rw [← Finset.sum_mul, show ∑ x : SideTuple ν block false, (Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) x : ℂ) = 1 by exact_mod_cast sideWeight_sum hV (patternAuxCoordinates ν block false), one_mul], show conditionalG ν block g s a = ∑ t : P.BigLabels ell, (P.idealMass t : ℂ) * g (labelJoin ν block s a b t) by
      unfold conditionalG
      simp_rw [hg s a _ b, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
      rw [← Finset.sum_mul, show ∑ y : SideTuple ν block true, (Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) y : ℂ) = 1 by exact_mod_cast sideWeight_sum hV (patternAuxCoordinates ν block true), one_mul]]
  dsimp only [sideCounts]
  rw [multiplier_factor _ _ _ (rowProduct_pos _ s)
    (sideProduct_pos _ a) (sideProduct_pos _ b) θ ζ]
  simp only [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal,
    Finset.mul_sum, Finset.sum_mul, Complex.ofReal_mul]
  rw [Finset.sum_comm]
  grind
