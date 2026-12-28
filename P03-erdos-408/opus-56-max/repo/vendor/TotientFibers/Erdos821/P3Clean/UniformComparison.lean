module

public import Erdos821.P3Clean.TiltedAdjoint

/-! The same quantitative comparison holds in both signed directions. -/

public section

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem normBound_tiltedBannedKernel (A : Model F P J m) (n : ℕ) (C D atom)
    (hD : 1 ≤ D) (hat : 0 ≤ atom)
    (hV : ∀ g : P.BigGroup, P.V g.val ≠ 0)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (hatom : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, P.mu g.val p ≤ atom)
    (hsqrt : ∀ v : Fin A.patternCount, ∀ a b,
      1 ≤ Real.sqrt (freshDensity F n (A.pattern v) a) * Real.sqrt (freshDensity F n (A.pattern v) b) ∧
        Real.sqrt (freshDensity F n (A.pattern v) a) * Real.sqrt (freshDensity F n (A.pattern v) b) ≤ D)
    (hideal : ∀ theta : ℝ, NormBound P.idealMass (A.idealKernel theta) C)
    (theta) (forward) :
    NormBound (tiltedIdealMass F n) (tiltedBannedKernel A n theta forward)
      (C + (D - 1 + D * ((Fintype.card P.BigGroup : ℝ) * J * (J + F.ell) * (2 * atom))) *
        A.patternMass) := by
  cases forward with
  | false =>
    rw [show tiltedBannedKernel A n theta false = weightedAdjoint (tiltedIdealMass F n) (tiltedBannedKernel A n (-theta) true) by
        change averageBigKernel (tiltedBannedRaw A n theta false) =
          weightedAdjoint (tiltedIdealMass F n) (averageBigKernel (tiltedBannedRaw A n (-theta) true))
        rw [show tiltedBannedRaw A n theta false = weightedAdjoint (tiltedIdealMass F n) (tiltedBannedRaw A n (-theta) true) by
            funext a b
            simp only [tiltedBannedRaw, weightedAdjoint, star_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro v _
            apply Finset.sum_congr rfl
            intro u _
            have hg : (A.pattern v).matchesBig a b ∧ bigBan (A.pattern v) a b u ↔
                (A.pattern v).matchesBig b a ∧ bigBan (A.pattern v) b a u :=
              and_congr (by
                  unfold Pattern.matchesBig
                  grind) (by
                      unfold bigBan
                      grind)
            by_cases h : (A.pattern v).matchesBig a b ∧ bigBan (A.pattern v) a b u
            · have hs (t : ℝ) : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
              rw [ite_eq_left h, ite_eq_left (hg.mp h)]
              simp only [bigSignedCoefficient, Bool.false_eq_true, ite_false, ite_true]
              simp only [star_mul, phase_star, hs]
              rw [← show (A.pattern v).DBig a u = (A.pattern v).DBig b u by
                  unfold Pattern.DBig
                  apply Finset.prod_congr rfl
                  intro g _
                  apply Finset.prod_congr rfl
                  intro i _
                  by_cases hi : i ∈ (A.pattern v).changed g.val
                  · grind
                  · simp only [ite_eq_right hi, h.1 g ((A.pattern v).slot i) ⟨i, rfl, hi⟩]]
              have hr : tiltedIdealMass F n b / tiltedIdealMass F n a * tiltedFreshMass F n (A.pattern v) a =
                  tiltedFreshMass F n (A.pattern v) b := by
                have hm := (tiltedIdealMass_pos F n hb a).ne'
                grind [tiltedFreshMass_reversal]
              have hc := congrArg Complex.ofReal hr
              simp only [Complex.ofReal_mul, Complex.ofReal_div] at hc
              simp only [neg_mul, neg_neg, Complex.ofReal_mul, Complex.ofReal_div]
              grind
            grind,
          show weightedAdjoint (Erdos821.P3Clean.tiltedIdealMass F n) (averageBigKernel (Erdos821.P3Clean.tiltedBannedRaw A n (-theta) Bool.true)) = averageBigKernel (weightedAdjoint (Erdos821.P3Clean.tiltedIdealMass F n) (Erdos821.P3Clean.tiltedBannedRaw A n (-theta) Bool.true)) by
              funext a b
              simp only [weightedAdjoint, averageBigKernel, star_mul, star_sum, Finset.mul_sum, tiltedIdealMass_actBig F n]
              rw [show star (bigSymmetryFactor P (J + F.ell)) = bigSymmetryFactor P (J + F.ell) by simp only [bigSymmetryFactor, map_inv₀, map_pow, Complex.star_def, Complex.conj_natCast], Finset.sum_comm]
              grind]]
    intro s t f g
    rw [show ∑ a ∈ s, ∑ b ∈ t, (Erdos821.P3Clean.tiltedIdealMass F n) a * star (f a) * weightedAdjoint (Erdos821.P3Clean.tiltedIdealMass F n) (Erdos821.P3Clean.tiltedBannedKernel A n (-theta) Bool.true) a b * g b = star (∑ b ∈ t, ∑ a ∈ s, (Erdos821.P3Clean.tiltedIdealMass F n) b * star (g b) * (Erdos821.P3Clean.tiltedBannedKernel A n (-theta) Bool.true) b a * f a) by
        simp only [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal,
          Complex.conj_conj]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro a _
        unfold weightedAdjoint
        have hma : ((Erdos821.P3Clean.tiltedIdealMass F n) a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ((fun a => (tiltedIdealMass_pos F n hb a).ne') a)
        simp only [Complex.ofReal_div, Complex.star_def]
        grind, norm_star]
    linarith [(normBound_tiltedBannedKernel_forward A n (-theta) C D atom hD hat hV hb hatom hsqrt (hideal _)) t s g f]
  | true =>
    exact normBound_tiltedBannedKernel_forward A n theta C D atom hD hat hV hb hatom hsqrt (hideal theta)
