module

public import Erdos821.P3Clean.ConditionedKernel
public import Erdos821.P3Clean.FibreSandwich
public import Erdos821.P3Clean.PhysicalConditioning

/-! Assemble the literal raw clean norm from its conditioned family. -/

@[expose] public noncomputable section

attribute [local instance 10000] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph

local instance (priority := 11000) assemblyBoolEqDecidable (b c : Bool) : Decidable (b = c) :=
  instDecidableEqBool b c

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

local instance assemblyLabelsDecidableEq (P : PrimeGroups) (M : ℕ) :
    DecidableEq (SmallLabels P M) := Classical.decEq _

abbrev BetweenState (P) (M B) := P.BigLabels M × CutPendingState P B

abbrev CoordinateState (P) (M B) := SmallLabels P M × BetweenState P M B

section
variable (F : FixedData)

def betweenMass (n) {M B } (a : BetweenState P M B)  :=
  tiltedIdealMass F n a.1 * pendingMass F n a.2.val

def coordinateMass (J n B) (a : CoordinateState P (J + F.ell) B)  :=
  fibreMass (fun y => smallArrayStates P (J + F.ell) y.2.val.1)
    (smallMarkMass P (J + F.ell)) (betweenMass F n) a

end

section
variable (A : Model F P J m) (n : ℕ) (theta : ℝ) (forward : Bool) {B : ℕ}

def coordinateRawKernel
    (a b : CoordinateState P (J + F.ell) B)  :=
  rawCleanKernel A n theta forward
    (a.2.2.val.1, joinLabels a.1 a.2.1, a.2.2.val.2)
    (b.2.2.val.1, joinLabels b.1 b.2.1, b.2.2.val.2)

def cutoffConditionedKernel
    (d) (a b : BetweenState P (J + F.ell) B)  :=
  conditionedKernel A n theta forward d (a.1, a.2.val) (b.1, b.2.val)

end

variable (F : FixedData)

theorem coordinateMass_eq_memoryMass (J n B)
    (a) :
    coordinateMass F J n B a =
      P.memoryMass F J n ((cutoffStateCoordinates P (J + F.ell) B).symm a).val := by
  change coordinateMass F J n B a =
    P.memoryMass F J n (a.2.2.val.1, joinLabels a.1 a.2.1, a.2.2.val.2)
  rw [memoryMass_coordinates]
  unfold coordinateMass fibreMass betweenMass
  grind

theorem clean_norm_from_entry :
    ∃ Cs : ℝ, ∀ (x : ℝ) (P : PrimeGroups), P.Admissible F x → 0 < L x →
      ∀ (J n B : ℕ) [Fintype (CutPendingState P B)]
        (K : CoordinateState P (J + F.ell) B → CoordinateState P (J + F.ell) B → ℂ)
        (H : SmallLabels P J → BetweenState P (J + F.ell) B → BetweenState P (J + F.ell) B → ℂ)
        (C : ℝ), 0 ≤ C →
        (∀ a : BetweenState P (J + F.ell) B, 0 ≤ betweenMass F n a) →
        (∀ d : SmallLabels P J, NormBound (betweenMass F n (B := B)) (H d) C) →
        (∀ a b, smallMarkMass P (J + F.ell) * K a b =
          if a.1 ∈ smallArrayStates P (J + F.ell) a.2.2.val.1 ∧
            b.1 ∈ smallArrayStates P (J + F.ell) b.2.2.val.1 ∧
            smallArrayPrefix J F.ell a.1 = smallArrayPrefix J F.ell b.1 then
              star (physicalSmallCoefficient F P J a.2.2.val.1) *
                physicalSmallCoefficient F P J b.2.2.val.1 *
                H (smallArrayPrefix J F.ell a.1) a.2 b.2 else 0) →
        NormBound (coordinateMass F J n B) K (C * L x ^ Cs) := by
  obtain ⟨Cs, hmap⟩ := show ∃ Cs : ℝ, ∀ (x : ℝ) (P : PrimeGroups), P.Admissible F x → 0 < L x → ∀ (J : ℕ) (y : P.SmallResidues) (f : SmallLabels P (J + F.ell) → ℂ), ∑ d : SmallLabels P J, ‖physicalSmallCoefficient F P J y * ∑ a ∈ (smallArrayStates P (J + F.ell) y).filter (fun a => smallArrayPrefix J F.ell a = d), f a‖ ^ 2 ≤ L x ^ Cs * (smallMarkMass P (J + F.ell) * ∑ a ∈ smallArrayStates P (J + F.ell) y, ‖f a‖ ^ 2) by
      obtain ⟨Cs, hbound⟩ := show ∃ Cs : ℝ, ∀ (x : ℝ) (P : PrimeGroups), P.Admissible F x → 0 < L x → ∀ (J : ℕ) (y : P.SmallResidues) (f : SmallLabels P (J + F.ell) → ℂ), ∑ d : SmallLabels P J, ‖smallArrayCoefficient F P J y * ∑ a ∈ (smallArrayStates P (J + F.ell) y).filter (fun a => smallArrayPrefix J F.ell a = d), f a‖ ^ 2 ≤ L x ^ Cs * ∑ a ∈ smallArrayStates P (J + F.ell) y, ‖f a‖ ^ 2 by
          obtain ⟨C, hC, hbound⟩ := show ∃ C : ℝ, 0 < C ∧ ∀ (P : PrimeGroups) (J : ℕ) (y : P.SmallResidues), (∀ g : P.SmallGroup, F.vMin ≤ P.V g.val) → ∀ f : SmallLabels P (J + F.ell) → ℂ, ∑ d : SmallLabels P J, ‖smallArrayCoefficient F P J y * ∑ a ∈ (smallArrayStates P (J + F.ell) y).filter (fun a => smallArrayPrefix J F.ell a = d), f a‖ ^ 2 ≤ C ^ Fintype.card P.SmallGroup * ∑ a ∈ smallArrayStates P (J + F.ell) y, ‖f a‖ ^ 2 by
              obtain ⟨C, hC, hbound⟩ := small_prefix_multiplier_uniform F
              refine ⟨C, hC, ?_⟩
              intro P J y hV f
              unfold smallArrayCoefficient smallArrayStates smallArrayPrefix
              refine conditioning_pi_normSq_bound
                (I := P.SmallGroup)
                (α := fun g => Fin (J + F.ell) → P.Prime g.val)
                (β := fun g => Fin J → P.Prime g.val)
                (fun g : P.SmallGroup => Finset.univ.filter
                  (fun a : Fin (J + F.ell) → P.Prime g.val => Function.Injective a ∧ ∀ i, y g (a i) = 0))
                (fun _ a j => a (Fin.castAdd F.ell j))
                (fun g => (normalizedSmallCoefficient F J (P.V g.val)
                  ((Finset.univ.filter (fun p : P.Prime g.val => y g p = 0)).card) : ℂ)) C ?_ f
              intro g d
              have hfilter (dec : DecidablePred (fun a : Fin (J + F.ell) → P.Prime g.val =>
                  (fun j => a (Fin.castAdd F.ell j)) = d)) :
                  @Finset.filter _ (fun a => (fun j => a (Fin.castAdd F.ell j)) = d) dec
                    (Finset.univ.filter (fun a => Function.Injective a ∧ ∀ i, y g (a i) = 0)) =
                      smallPrefixFibre J F.ell (y g) d := by
                ext a
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, smallPrefixFibre, funext_iff]
                tauto
              rw [hfilter, show ‖(normalizedSmallCoefficient F J (P.V g.val) ((Finset.univ.filter (fun p : P.Prime g.val => y g p = 0)).card) : ℂ)‖ ^ 2 = P.V g.val ^ (-(F.ell : ℤ)) * F.q ^ (((Finset.univ.filter (fun p => y g p = 0)).card : ℝ) - (J + F.ell : ℕ)) by
                  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, normalizedSmallCoefficient]
                  apply Real.sq_sqrt
                  exact mul_nonneg (zpow_nonneg (F.vMin_pos.trans_le (hV g)).le _)
                    (Real.rpow_nonneg F.q_pos.le _)]
              have hb := hbound P g.val J (y g) d (hV g)
              simp only [mul_assoc, mul_left_comm, mul_comm] at hb ⊢
              convert hb using 1
              congr 6
              ext p
              simp
          refine ⟨F.C₀ * Real.log (max 1 C), ?_⟩
          intro x P hP hL J y f
          have hV (g : P.SmallGroup) : F.vMin ≤ P.V g.val := (hP.2.2.2.2.1 g.val).1
          exact (hbound P J y hV f).trans (mul_le_mul_of_nonneg_right
            ((pow_le_pow_left₀ hC.le (le_max_right _ _) _).trans (by exact small_group_gain F (max 1 C) (le_max_left _ _) x P hP hL))
            (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
      refine ⟨Cs, ?_⟩
      intro x P hP hL J y f
      have hV (g : P.SmallGroup) : 0 ≤ P.V g.val :=
        (F.vMin_pos.trans_le ((hP.2.2.2.2.1 g.val).1)).le
      simp only [physicalSmallCoefficient_norm_sq F P J y _ hV]
      rw [← Finset.mul_sum]
      linarith [mul_le_mul_of_nonneg_left (hbound x P hP hL J y f) (show 0 ≤ smallMarkMass P (J + F.ell) from Finset.prod_nonneg (fun g _ => zpow_nonneg (hV g) _))]
  refine ⟨Cs, ?_⟩
  intro x P hP hL J n B _ K H C hC hm hH hentry
  apply normBound_fibreSandwich
    (fun y => smallArrayStates P (J + F.ell) y.2.val.1)
    (smallArrayPrefix J F.ell)
    (fun y => physicalSmallCoefficient F P J y.2.val.1)
    (smallMarkMass P (J + F.ell)) (betweenMass F n (B := B)) K H
    C (L x ^ Cs) hm hC (Real.rpow_nonneg hL.le _) hH
  · intro y f
    exact hmap x P hP hL J y.2.val.1 f
  grind
