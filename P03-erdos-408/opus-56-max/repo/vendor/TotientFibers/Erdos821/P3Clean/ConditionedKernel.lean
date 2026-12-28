module

public import Erdos821.P3Clean.CleanCoefficients

/-! The exact conditioned signed kernel, retaining every big auxiliary draw. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

def smallCleanGate (J ell) (a c) (s t : PendingState P)  :=
  a ∈ smallArrayStates P (J + ell) s.1 ∧ c ∈ smallArrayStates P (J + ell) t.1 ∧
    smallArrayPrefix J ell a = smallArrayPrefix J ell c

section
variable (A : Model F P J m)

def bigCleanGate (ν) (forward)
    (d0) (a b) (u)
    (s t : PendingState P)  :=
  ν.matchesBig a b ∧ bigBan ν a b u ∧ t = translatePending (bigStep A ν forward d0 a u) s

section
variable (n : ℕ) (theta : ℝ) (forward : Bool)

section
variable (ν : Pattern P J F.ell m) (d0 : SmallLabels P J) (a b : P.BigLabels (J + F.ell))

def bigCleanCoefficient (u)  :=
  (ν.bigAuxMass u * tiltedFreshMass F n ν b : ℝ) *
    smallSignedCoefficient A forward d0 * bigSignedCoefficient A ν forward a b u *
    phase (theta * bigStep A ν forward d0 a u)

def conditionedPatternEntry (s t)  :=
  ∑ u : P.BigAux J, if bigCleanGate A ν forward d0 a b u s t then
    bigCleanCoefficient A n theta forward ν d0 a b u else 0

end

def conditionedKernel
    (d0)
    (a b : P.BigLabels (J + F.ell) × PendingState P)  :=
  ∑ v : Fin A.patternCount, conditionedPatternEntry A n theta forward (A.pattern v) d0
    a.1 b.1 a.2 b.2

theorem rawClean_summand_split
    (ν) (a c)
    (b d) (v) (u : P.BigAux J)
    (s t) (hV : ∀ g : P.SmallGroup, 0 ≤ P.V g.val) :
    smallMarkMass P (J + F.ell) *
      (if rawEdgeValid A ν forward (joinLabels v u)
          (s.1, joinLabels a b, s.2) (t.1, joinLabels c d, t.2)
          (emptyTransfer (s.1, joinLabels a b, s.2)) then
        rawCleanCoefficient A n theta forward ν (joinLabels v u)
          (s.1, joinLabels a b, s.2) (t.1, joinLabels c d, t.2) else 0) =
      if smallCleanGate J F.ell a c s t then
        smallAuxMass v *
          (star (physicalSmallCoefficient F P J s.1) * physicalSmallCoefficient F P J t.1) *
          if bigCleanGate A ν forward (smallArrayPrefix J F.ell a) b d u s t then
            bigCleanCoefficient A n theta forward ν (smallArrayPrefix J F.ell a) b d u else 0
      else 0 := by
  have hr := show rawEdgeValid A ν forward (joinLabels v u) (s.1, joinLabels a b, s.2) (t.1, joinLabels c d, t.2) (emptyTransfer (s.1, joinLabels a b, s.2)) ↔ smallCleanGate J F.ell a c s t ∧ bigCleanGate A ν forward (smallArrayPrefix J F.ell a) b d u s t by
      rw [rawEdgeValid_empty_join]
      unfold smallCleanGate bigCleanGate
      tauto
  by_cases hs : smallCleanGate J F.ell a c s t
  · by_cases hb : bigCleanGate A ν forward (smallArrayPrefix J F.ell a) b d u s t
    · rw [ite_eq_left hs, ite_eq_left hb, ite_eq_left (hr.mpr ⟨hs, hb⟩), show (smallMarkMass P (J + F.ell) : ℂ) * rawCleanCoefficient A n theta forward ν (joinLabels v u) (s.1, joinLabels a b, s.2) (t.1, joinLabels c d, t.2) = (smallAuxMass v : ℂ) * (star (physicalSmallCoefficient F P J s.1) * physicalSmallCoefficient F P J t.1) * (ν.bigAuxMass u * tiltedFreshMass F n ν d : ℝ) * smallSignedCoefficient A forward (smallArrayPrefix J F.ell a) * bigSignedCoefficient A ν forward b d u * phase (theta * (bigStep A ν forward (smallArrayPrefix J F.ell a) b u : ℝ)) by
        simp only [rawCleanCoefficient, rawEdgeWeight_empty_join, restrictBig_join, by
            funext g
            exact joinLabels_big v u g,
          D_join, edgeDelta_join]
        rw [imaginaryPower_mul _ _ (by
            apply Finset.prod_pos
            intro g _
            apply Finset.prod_pos
            intro j _
            exact (P.prime g.val ((smallArrayPrefix J F.ell a) g j).val ((smallArrayPrefix J F.ell a) g j).property).pos)
          (by
              unfold Pattern.DBig
              apply Finset.prod_pos
              intro g _
              apply Finset.prod_pos
              intro i _
              split_ifs
              · exact (P.prime g.val (u g i).val (u g i).property).pos
              · exact (P.prime g.val (b g _).val (b g _).property).pos) A.zeta, show star (physicalSmallCoefficient F P J s.1) * physicalSmallCoefficient F P J t.1 = (smallMarkMass P (J + F.ell) * smallTargetFactor (P := P) F * smallDamping F J s.1 * smallDamping F J t.1 : ℝ) by
              have hm : 0 ≤ smallMarkMass P (J + F.ell) :=
                Finset.prod_nonneg (fun g _ => zpow_nonneg (hV g) _)
              have ht : 0 ≤ smallTargetFactor (P := P) F :=
                Finset.prod_nonneg (fun g _ => zpow_nonneg (hV g) _)
              simp only [physicalSmallCoefficient, smallArrayCoefficient_factor F P J _ hV,
                Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
              grind]
        simp only [smallSignedCoefficient, bigSignedCoefficient]
        split_ifs <;> simp only [star_mul, Complex.ofReal_mul] <;> ring]
      unfold bigCleanCoefficient
      ring
    grind
  grind

end

end

theorem sum_aux_split (f : P.Aux J → ℂ) :
    ∑ u : P.Aux J, f u = ∑ v : SmallLabels P J, ∑ u : P.BigAux J, f (joinLabels v u) := by
  have h := Equiv.sum_comp (splitLabels P J).symm f
  rw [Fintype.sum_prod_type] at h
  exact h.symm

theorem rawCleanPattern_sum_split (A : Model F P J m) (n) (theta) (forward)
    (ν : Pattern P J F.ell m) (a c)
    (b d) (s t)
    (hV : ∀ g : P.SmallGroup, 0 < P.V g.val) :
    (smallMarkMass P (J + F.ell) : ℂ) *
      (∑ u : P.Aux J, if rawEdgeValid A ν forward u
          (s.1, joinLabels a b, s.2) (t.1, joinLabels c d, t.2)
          (emptyTransfer (s.1, joinLabels a b, s.2)) then
        rawCleanCoefficient A n theta forward ν u
          (s.1, joinLabels a b, s.2) (t.1, joinLabels c d, t.2) else 0) =
      if smallCleanGate J F.ell a c s t then
        star (physicalSmallCoefficient F P J s.1) * physicalSmallCoefficient F P J t.1 *
          conditionedPatternEntry A n theta forward ν (smallArrayPrefix J F.ell a) b d s t
      else 0 := by
  rw [Finset.mul_sum, sum_aux_split]
  simp_rw [rawClean_summand_split A n theta forward ν a c b d _ _ s t (fun g => (hV g).le)]
  by_cases hs : smallCleanGate J F.ell a c s t
  · simp only [ite_eq_left hs]
    rw [Finset.sum_comm]
    unfold conditionedPatternEntry
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    have hsmall : ∑ v : SmallLabels P J, (smallAuxMass v : ℂ) = 1 := by
      exact_mod_cast by
          classical
          unfold smallAuxMass
          rw [← Fintype.prod_sum (fun (g : P.SmallGroup) (a : Fin J → P.Prime g.val) =>
            ∏ i, P.mu g.val (a i))]
          simp only [← Fintype.prod_sum]
          simp only [mu_sum _ ((fun g => (hV g).ne') _), Finset.prod_const_one]
    calc
      _ = (∑ v : SmallLabels P J, (smallAuxMass v : ℂ)) *
          (star (physicalSmallCoefficient F P J s.1) * physicalSmallCoefficient F P J t.1 *
            if bigCleanGate A ν forward (smallArrayPrefix J F.ell a) b d u s t then
              bigCleanCoefficient A n theta forward ν (smallArrayPrefix J F.ell a) b d u else 0) := by
        rw [Finset.sum_mul]
        grind
      _ = _ := by grind
  · simp only [ite_eq_right hs, Finset.sum_const_zero]
