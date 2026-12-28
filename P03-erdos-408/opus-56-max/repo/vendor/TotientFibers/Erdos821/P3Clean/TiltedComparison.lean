module

public import Erdos821.P3Clean.DensityBounds
public import Erdos821.P3Clean.AuxiliaryBan
public import Erdos821.P3Clean.AveragedMultiplier
public import Erdos821.P3Clean.BigNormAverage
public import Erdos821.P3Clean.TiltedIdealKernel

/-! Density normalization and the quantitative signed ideal comparison. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

def cleanBigMultiplier (F : FixedData) (n : ℕ) (ν : Pattern P J F.ell m)
    (a b : P.BigLabels (J + F.ell)) (u : P.BigAux J) : ℂ :=
  (Real.sqrt (freshDensity F n ν a) * Real.sqrt (freshDensity F n ν b) : ℝ) *
    if bigBan ν a b u then 1 else 0

theorem normalizedTiltedBannedRaw_forward (A : Model F P J m) (n : ℕ) (theta : ℝ)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val) :
    densityNormalizedKernel (activeDensity F n) (tiltedBannedRaw A n theta true) =
      idealMultiplierRaw A theta (fun v => cleanBigMultiplier F n (A.pattern v)) := by
  funext a b
  simp only [densityNormalizedKernel, tiltedBannedRaw, idealMultiplierRaw, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  by_cases hm : (A.pattern v).matchesBig a b
  · by_cases hban : bigBan (A.pattern v) a b u
    · simp only [ite_eq_left hm, ite_eq_left (show (A.pattern v).matchesBig a b ∧ bigBan (A.pattern v) a b u by grind), cleanBigMultiplier, ite_eq_left hban,
        mul_one, bigSignedCoefficient, ite_true]
      have h := show Real.sqrt (activeDensity F n a) / Real.sqrt (activeDensity F n b) * tiltedFreshMass F n (A.pattern v) b = (A.pattern v).freshMass b * (Real.sqrt (freshDensity F n (A.pattern v) a) * Real.sqrt (freshDensity F n (A.pattern v) b)) by
          rw [tiltedFreshMass_density]
          have he := show Real.sqrt (activeDensity F n a) / Real.sqrt (activeDensity F n b) * freshDensity F n (A.pattern v) b = Real.sqrt (freshDensity F n (A.pattern v) a) * Real.sqrt (freshDensity F n (A.pattern v) b) by
              have hA := (activeDensity_pos F n hb a)
              have hB := (activeDensity_pos F n hb b)
              have hP := (freshDensity_pos F n (A.pattern v) hb a)
              have hQ := (freshDensity_pos F n (A.pattern v) hb b)
              have hm := (show activeDensity F n a * freshDensity F n (A.pattern v) b = activeDensity F n b * freshDensity F n (A.pattern v) a from bigFreshMass_reversal (A.pattern v) (fun _ p => (baselinePrime F n p.val)⁻¹) a b hm)
              apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
              grind
          grind
      have hc : (Real.sqrt (activeDensity F n a) / Real.sqrt (activeDensity F n b) *
          tiltedFreshMass F n (A.pattern v) b : ℝ) =
          ((A.pattern v).freshMass b : ℂ) *
            (Real.sqrt (freshDensity F n (A.pattern v) a) *
              Real.sqrt (freshDensity F n (A.pattern v) b) : ℝ) := by
        exact_mod_cast h
      simp only [Complex.ofReal_mul, Complex.ofReal_div] at hc ⊢
      grind
    · simp only [ite_eq_left hm, ite_eq_right (show ¬ ((A.pattern v).matchesBig a b ∧ bigBan (A.pattern v) a b u) by grind), cleanBigMultiplier, ite_eq_right hban, mul_zero]
  grind

theorem densityNormalizedKernel_averageBig (n : ℕ)
    (K : P.BigLabels (J + F.ell) → P.BigLabels (J + F.ell) → ℂ) :
    densityNormalizedKernel (activeDensity F n) (averageBigKernel K) =
      averageBigKernel (densityNormalizedKernel (activeDensity F n) K) := by
  funext a b
  simp only [densityNormalizedKernel, averageBigKernel, activeDensity_actBig,
    Finset.mul_sum]
  ring

theorem averageBigKernel_sub (K H : P.BigLabels (J + F.ell) → P.BigLabels (J + F.ell) → ℂ) :
    averageBigKernel (fun a b => K a b - H a b) =
      fun a b => averageBigKernel K a b - averageBigKernel H a b := by
  funext a b
  simp only [averageBigKernel, Finset.sum_sub_distrib, mul_sub]

theorem normBound_tiltedBannedKernel_forward (A : Model F P J m) (n : ℕ) (theta C D atom)
    (hD : 1 ≤ D) (hat : 0 ≤ atom)
    (hV : ∀ g : P.BigGroup, P.V g.val ≠ 0)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (hatom : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, P.mu g.val p ≤ atom)
    (hsqrt : ∀ v : Fin A.patternCount, ∀ a b,
      1 ≤ Real.sqrt (freshDensity F n (A.pattern v) a) * Real.sqrt (freshDensity F n (A.pattern v) b) ∧
        Real.sqrt (freshDensity F n (A.pattern v) a) * Real.sqrt (freshDensity F n (A.pattern v) b) ≤ D)
    (hideal : NormBound P.idealMass (A.idealKernel theta) C) :
    NormBound (tiltedIdealMass F n) (tiltedBannedKernel A n theta true)
      (C + (D - 1 + D * ((Fintype.card P.BigGroup : ℝ) * J * (J + F.ell) * (2 * atom))) *
        A.patternMass) := by
  let delta := D - 1 + D * ((Fintype.card P.BigGroup : ℝ) * J * (J + F.ell) * (2 * atom))
  have hd : 0 ≤ delta := by positivity
  have havg := normBound_averageBigKernel P.idealMass _ _
    (fun p a => bigProductMass_actBig (fun g q => P.mu g.val q) p a) (by
        let R (v : Fin A.patternCount) (a b : P.BigLabels (J + F.ell)) : ℝ :=
          if (A.pattern v).matchesBig a b then (A.pattern v).freshMass b else 0
        have hm (a : P.BigLabels (J + F.ell)) : 0 ≤ P.idealMass a := by
          apply Finset.prod_nonneg
          intro g _
          exact Finset.prod_nonneg (fun i _ => (mu_pos g.val _).le)
        have hR (v : Fin A.patternCount) (a b : P.BigLabels (J + F.ell)) : 0 ≤ R v a b := by
          unfold R
          split_ifs
          · exact freshMass_nonneg (A.pattern v) b
          positivity
        have hrow (v : Fin A.patternCount) (a : P.BigLabels (J + F.ell)) : ∑ b, R v a b = 1 := by
          exact bigFreshMass_row_sum (A.pattern v) (fun g p => P.mu g.val p)
            (fun g => mu_sum g.val (hV g)) a
        have hrev (v : Fin A.patternCount) (a b : P.BigLabels (J + F.ell)) :
            P.idealMass a * R v a b = P.idealMass b * R v b a := by
          have hs : (A.pattern v).matchesBig a b ↔ (A.pattern v).matchesBig b a := by
            unfold Pattern.matchesBig
            grind
          by_cases h : (A.pattern v).matchesBig a b
          · simp only [R, ite_eq_left h, ite_eq_left (hs.mp h)]
            exact bigFreshMass_reversal (A.pattern v) (fun g p => P.mu g.val p) a b h
          grind
        have h := normBound_probability_mixture P.idealMass R (fun v => delta * patternAmplitude A v)
          (idealMultiplierRaw A theta (fun v a b u => cleanBigMultiplier F n (A.pattern v) a b u - 1)) hm hR
          (fun v => mul_nonneg hd (patternAmplitude_nonneg A v)) hrow hrev
          (idealMultiplierRaw_norm_le_average A theta delta (fun v a b u => cleanBigMultiplier F n (A.pattern v) a b u - 1) (fun v a b => by
              have hs := (hsqrt v) a b
              have hp (u : P.BigAux J) : ‖cleanBigMultiplier F n (A.pattern v) a b u - 1‖ ≤
                  D - 1 + D * if bigBan (A.pattern v) a b u then 0 else 1 := by
                by_cases h : bigBan (A.pattern v) a b u
                · simp only [cleanBigMultiplier, ite_eq_left h, mul_one, mul_zero, add_zero]
                  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
                  grind
                · simp only [cleanBigMultiplier, ite_eq_right h, mul_zero, zero_sub, norm_neg, norm_one, mul_one]
                  linarith
              calc
                _ ≤ _ :=
                  Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hp u) (bigAuxMass_nonneg (A.pattern v) u))
                _ = _ := by
                  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, show ∑ u : P.BigAux J, (A.pattern v).bigAuxMass u = 1 by
                      classical
                      unfold Pattern.bigAuxMass
                      rw [← Fintype.prod_sum (fun (g : P.BigGroup) (a : Fin J → P.Prime g.val) =>
                        ∏ i, P.mu g.val (a i))]
                      simp only [← Fintype.prod_sum]
                      simp only [mu_sum _ (hV _), Finset.prod_const_one],
                    one_mul, mul_left_comm, ← Finset.mul_sum]
                _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left
                  (show ∑ u : P.BigAux J, (A.pattern v).bigAuxMass u * (if bigBan (A.pattern v) a b u then 0 else 1) ≤ (Fintype.card P.BigGroup : ℝ) * J * (J + F.ell) * (2 * atom) by
                      have hn (u : P.BigAux J) : 0 ≤ (A.pattern v).bigAuxMass u := Finset.prod_nonneg (fun g _ => Finset.prod_nonneg (fun i _ => (mu_pos g.val (u g i)).le))
                      calc
                        _ ≤ _ :=
                          Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (show (if bigBan (A.pattern v) a b u then (0 : ℝ) else 1) ≤ ∑ g : P.BigGroup, ∑ i : Fin J, ∑ j : Fin (J + F.ell), ((if u g i = a g j then (1 : ℝ) else 0) + if u g i = b g j then 1 else 0) by
                              have hn (g : P.BigGroup) (i : Fin J) (j : Fin (J + F.ell)) :
                                  0 ≤ (if u g i = a g j then (1 : ℝ) else 0) + if u g i = b g j then 1 else 0 := by
                                positivity
                              by_cases h : bigBan (A.pattern v) a b u
                              · simp only [ite_eq_left h]
                                positivity
                              · simp only [ite_eq_right h]
                                unfold bigBan at h
                                push Not at h
                                obtain ⟨g, i, _, j, hbad⟩ := h
                                have hs : 1 ≤ (if u g i = a g j then (1 : ℝ) else 0) +
                                    if u g i = b g j then 1 else 0 := by
                                  grind
                                exact hs.trans ((Finset.single_le_sum (fun z _ => hn g i z) (Finset.mem_univ j)).trans
                                  ((Finset.single_le_sum (fun z _ => Finset.sum_nonneg (fun t _ => hn g z t))
                                    (Finset.mem_univ i)).trans
                                    (Finset.single_le_sum (fun z _ => Finset.sum_nonneg (fun t _ =>
                                      Finset.sum_nonneg (fun s _ => hn z t s))) (Finset.mem_univ g)))))
                            (hn u))
                        _ = ∑ g : P.BigGroup, ∑ i : Fin J, ∑ j : Fin (J + F.ell),
                            (P.mu g.val (a g j) + P.mu g.val (b g j)) := by
                          simp only [Finset.mul_sum]
                          rw [Finset.sum_comm]
                          apply Finset.sum_congr rfl
                          intro g _
                          rw [Finset.sum_comm]
                          apply Finset.sum_congr rfl
                          intro i _
                          rw [Finset.sum_comm]
                          apply Finset.sum_congr rfl
                          intro j _
                          simp only [mul_add, Finset.sum_add_distrib]
                          rw [bigAuxMass_marginal (A.pattern v) hV, bigAuxMass_marginal (A.pattern v) hV]
                        _ ≤ ∑ _ : P.BigGroup, ∑ _ : Fin J, ∑ _ : Fin (J + F.ell), 2 * atom := by
                          apply Finset.sum_le_sum
                          intro g _
                          apply Finset.sum_le_sum
                          intro i _
                          apply Finset.sum_le_sum
                          grind
                        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add]; ring) (zero_le_one.trans hD)) _))
        simpa only [← Finset.mul_sum, sum_patternAmplitude] using h)
  rw [show averageBigKernel (idealMultiplierRaw A theta (fun v a b u => cleanBigMultiplier F n (A.pattern v) a b u - 1)) = fun a b => densityNormalizedKernel (activeDensity F n) (tiltedBannedKernel A n theta true) a b - A.idealKernel theta a b by
      rw [show idealMultiplierRaw A theta (fun v a b u => cleanBigMultiplier F n (A.pattern v) a b u - 1) = fun a b => idealMultiplierRaw A theta (fun v => cleanBigMultiplier F n (A.pattern v)) a b - A.idealRaw theta a b by
          funext a b
          exact (show idealMultiplierRaw A theta (fun v => cleanBigMultiplier F n (A.pattern v)) a b - A.idealRaw theta a b = idealMultiplierRaw A theta (fun v a b u => (fun v => cleanBigMultiplier F n (A.pattern v)) v a b u - 1) a b by
              simp only [idealMultiplierRaw, Model.idealRaw, ← Finset.sum_sub_distrib]
              grind).symm, averageBigKernel_sub, ← normalizedTiltedBannedRaw_forward A n theta hb, ← densityNormalizedKernel_averageBig]
      rfl] at havg
  have hadd := Erdos821.S2Core.normBound_add P.idealMass (A.idealKernel theta) _ C
    (delta * A.patternMass) hideal havg
  simpa only [← tiltedIdealMass_density] using normBound_density_identification P.idealMass (activeDensity F n)
        (tiltedBannedKernel A n theta true) _ (activeDensity_pos F n hb) (by
            have hk : (fun a b => A.idealKernel theta a b +
                (densityNormalizedKernel (activeDensity F n) (tiltedBannedKernel A n theta true) a b -
                  A.idealKernel theta a b)) =
                densityNormalizedKernel (activeDensity F n) (tiltedBannedKernel A n theta true) := by
              simp
            grind)
