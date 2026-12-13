module

public import Erdos821.P3Clean.PermutationSplit

/-! Positivity and a uniform density ratio for the tilted active laws. -/

@[expose] public noncomputable section

namespace Erdos821.P3Clean

section
open Erdos821.Blueprint.Graph

variable (F : FixedData)

section
variable (n : ℕ)

section
variable (i : Fin <| n + 1)

theorem visitQ_pos : 0 < visitQ F.q n i := by
  unfold visitQ
  split_ifs
  · exact Real.sqrt_pos.mpr F.q_pos
  · exact F.q_pos

theorem visitQ_lt_one : visitQ F.q n i < 1 := by
  unfold visitQ
  split_ifs
  · simpa using Real.sqrt_lt_sqrt F.q_pos.le F.q_lt
  · exact F.q_lt

theorem eta_nonneg : 0 ≤ eta F n i :=
  sub_nonneg.mpr (visitQ_lt_one F n i).le

theorem eta_le_one : eta F n i ≤ 1 :=
  sub_le_self 1 (visitQ_pos F n i).le

end

theorem eta_sum_bounds :
    0 ≤ (∑ i : Fin (n + 1), eta F n i) ∧
      (∑ i : Fin (n + 1), eta F n i) ≤ (n + 1 : ℕ) := by
  refine ⟨Finset.sum_nonneg fun i _ => eta_nonneg F n i, ?_⟩
  exact le_of_le_of_eq (Finset.sum_le_sum fun i _ => eta_le_one F n i) <| by simp

end

theorem baselinePrime_bounds (n p : ℕ) (hp : 0 < p)
    (hn : 2 * (n + 1) ≤ p) :
    0 < baselinePrime F n p ∧ 1 ≤ (baselinePrime F n p)⁻¹ ∧
      (baselinePrime F n p)⁻¹ ≤ 1 + 2 * ((n + 1 : ℕ) : ℝ) / p := by
  obtain ⟨he0, he1⟩ := eta_sum_bounds F n
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have h := tilted_density_bound (p : ℝ) (∑ i : Fin (n + 1), eta F n i) hpR he0 <| by
    have hnR : 2 * ((n + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hn
    linarith
  rw [show baselinePrime F n p = 1 - (∑ i : Fin (n + 1), eta F n i) / (p : ℝ) by
    unfold baselinePrime
    simp only [div_eq_mul_inv, mul_comm]]
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  simpa using add_le_add_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he1 (by norm_num : (0 : ℝ) ≤ 2)) hpR.le) 1

theorem tiltedMu_eq_mu_mul (P : PrimeGroups) (n : ℕ)
    (g : P.Group) (p : P.Prime g) :
    tiltedMu F P n g p = P.mu g p * (baselinePrime F n p.val)⁻¹ := by
  unfold tiltedMu PrimeGroups.mu
  ring

end

/-! Product laws with deterministic shared coordinates and fresh unshared coordinates. -/

section
attribute [local instance] Classical.propDecidable

variable {I : Type*}

def productMass [Fintype I] {α : I → Type*} (mu : ∀ i, α i → ℝ)
    (a : ∀ i, α i) : ℝ := ∏ i, mu i (a i)

def refreshMatches {α : I → Type*} (shared : I → Prop) (a b : ∀ i, α i) : Prop :=
  ∀ i, shared i → a i = b i

variable [Fintype I]

section
variable {α : I → Type*} (shared : I → Prop) (mu : ∀ i, α i → ℝ)

def refreshMass (b : ∀ i, α i) : ℝ :=
  ∏ i, if shared i then 1 else mu i <| b i

variable (a b : ∀ i, α i)

def refreshKernel : ℝ :=
  if refreshMatches shared a b then refreshMass shared mu b else 0

theorem refreshKernel_eq_prod :
    refreshKernel shared mu a b =
      ∏ i, if shared i then (if a i = b i then 1 else 0) else mu i <| b i := by
  classical
  by_cases h : refreshMatches shared a b
  · simp only [refreshKernel, ite_eq_left h, refreshMass]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : shared i
    · simp only [ite_eq_left hi, ite_eq_left <| h i hi]
    · simp only [ite_eq_right hi]
  · rw [refreshKernel, ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    have hs : shared i := by by_contra hh; exact hi fun hp => False.elim <| hh hp
    symm
    apply Finset.prod_eq_zero <| Finset.mem_univ i
    simp only [ite_eq_left hs, ite_eq_right fun hh => hi fun _ => hh]

end

theorem refreshKernel_row_sum [DecidableEq I] {α : I → Type*} [∀ i, Fintype <| α i]
    (shared : I → Prop) (mu : ∀ i, α i → ℝ) (hmu : ∀ i, (∑ x, mu i x) = 1)
    (a : ∀ i, α i) : (∑ b, refreshKernel shared mu a b) = 1 := by
  classical
  simp only [refreshKernel_eq_prod]
  rw [← Fintype.prod_sum fun i x => if shared i then (if a i = x then 1 else 0) else mu i x]
  apply Finset.prod_eq_one
  intro i _
  by_cases hi : shared i
  · simp [hi]
  · simp only [ite_eq_right hi, hmu i]

theorem refreshMass_reversal {α : I → Type*}
    (shared : I → Prop) (mu : ∀ i, α i → ℝ) (a b : ∀ i, α i)
    (h : refreshMatches shared a b) :
    productMass mu a * refreshMass shared mu b = productMass mu b * refreshMass shared mu a := by
  simp only [productMass, refreshMass, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : shared i
  · simp only [ite_eq_left hi, h i hi]
  · simp only [ite_eq_right hi]
    ring

end

/-! The product refresh laws in the literal big-label coordinates. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {P : PrimeGroups} {J ell m : ℕ}

def flattenBigLabels (P : PrimeGroups) (M : ℕ) :
    P.BigLabels M ≃ ((z : P.BigGroup × Fin M) → P.Prime z.1.val) where
  toFun a z := a z.1 z.2
  invFun a g i := a (g, i)
  left_inv := by intro a; rfl
  right_inv := by intro a; funext z; cases z; rfl

section
variable {M : ℕ} (ν : Pattern P J ell m) (mu : (g : P.BigGroup) → P.Prime g.val → ℝ)

def bigProductMass
    (a : P.BigLabels M) : ℝ := ∏ g : P.BigGroup, ∏ i : Fin M, mu g (a g i)

def bigFreshMass (a : P.BigLabels <| J + ell) : ℝ :=
  ∏ g : P.BigGroup, ∏ i : Fin (J + ell), if ν.shared g.val i then 1 else mu g <| a g i

end

theorem flat_productMass {M : ℕ} (mu : (g : P.BigGroup) → P.Prime g.val → ℝ)
    (a : P.BigLabels M) :
    productMass (fun z : P.BigGroup × Fin M => mu z.1) (flattenBigLabels P M a) =
      bigProductMass mu a := by
  simp only [productMass, bigProductMass, Fintype.prod_prod_type, flattenBigLabels]
  rfl

variable (ν : Pattern P J ell m)

theorem flat_refreshMass
    (mu : (g : P.BigGroup) → P.Prime g.val → ℝ) (a : P.BigLabels <| J + ell) :
    refreshMass (fun z : P.BigGroup × Fin (J + ell) => ν.shared z.1.val z.2)
      (mu ·.1) (flattenBigLabels P (J + ell) a) = bigFreshMass ν mu a := by
  simp only [refreshMass, bigFreshMass, Fintype.prod_prod_type, flattenBigLabels]
  rfl

theorem flat_refreshMatches (a b : P.BigLabels <| J + ell) :
    refreshMatches (fun z : P.BigGroup × Fin (J + ell) => ν.shared z.1.val z.2)
      (flattenBigLabels P (J + ell) a) (flattenBigLabels P (J + ell) b) ↔ ν.matchesBig a b := by
  constructor
  · intro h g i hi
    exact h (g, i) hi
  · intro h z hz
    exact h z.1 z.2 hz

variable (mu : (g : P.BigGroup) → P.Prime g.val → ℝ)

theorem bigFreshMass_reversal (a b : P.BigLabels <| J + ell)
    (h : ν.matchesBig a b) :
    bigProductMass mu a * bigFreshMass ν mu b = bigProductMass mu b * bigFreshMass ν mu a := by
  have hh := refreshMass_reversal
    (fun z : P.BigGroup × Fin (J + ell) => ν.shared z.1.val z.2) (mu ·.1)
    (flattenBigLabels P (J + ell) a) (flattenBigLabels P (J + ell) b)
    <| flat_refreshMatches ν a b |>.mpr h
  simpa only [flat_productMass, flat_refreshMass] using hh

theorem bigFreshMass_row_sum
    (hmu : ∀ g, (∑ p : P.Prime g.val, mu g p) = 1) (a : P.BigLabels <| J + ell) :
    (∑ b : P.BigLabels (J + ell), if ν.matchesBig a b then bigFreshMass ν mu b else 0) = 1 := by
  have h := refreshKernel_row_sum
    (fun z : P.BigGroup × Fin (J + ell) => ν.shared z.1.val z.2)
    (mu ·.1) (hmu ·.1) <| flattenBigLabels P (J + ell) a
  have hs := Equiv.sum_comp (flattenBigLabels P <| J + ell)
    (refreshKernel
      (fun z : P.BigGroup × Fin (J + ell) => ν.shared z.1.val z.2)
      (mu ·.1) <| flattenBigLabels P (J + ell) a)
  simpa only [refreshKernel, flat_refreshMatches, flat_refreshMass] using (hs.trans h)

end

/-! Assemble the literal raw clean norm from its conditioned family. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance 10000] Classical.propDecidable

local instance (priority := 11000) assemblyBoolEqDecidable (b c : Bool) : Decidable (b = c) :=
  instDecidableEqBool b c

local instance assemblyLabelsDecidableEq (P : PrimeGroups) (M : ℕ) :
    DecidableEq <| SmallLabels P M := Classical.decEq _

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

abbrev BetweenState (P : PrimeGroups) (M B : ℕ) := P.BigLabels M × CutPendingState P B
abbrev CoordinateState (P : PrimeGroups) (M B : ℕ) := SmallLabels P M × BetweenState P M B

def betweenMass (F : FixedData) (n : ℕ) {M B : ℕ} (a : BetweenState P M B) : ℝ :=
  tiltedIdealMass F n a.1 * pendingMass F n a.2.val

def coordinateMass (F : FixedData) (J n B : ℕ) (a : CoordinateState P (J + F.ell) B) : ℝ :=
  fibreMass (fun y => smallArrayStates P (J + F.ell) y.2.val.1)
    (smallMarkMass P <| J + F.ell) (betweenMass F n) a

section
variable (A : Model F P J m) (n : ℕ) (theta : ℝ) (forward : Bool) {B : ℕ}

def coordinateRawKernel (a b : CoordinateState P (J + F.ell) B) : ℂ :=
  rawCleanKernel A n theta forward
    (a.2.2.val.1, joinLabels a.1 a.2.1, a.2.2.val.2)
    (b.2.2.val.1, joinLabels b.1 b.2.1, b.2.2.val.2)

def cutoffConditionedKernel
    (d : SmallLabels P J) (a b : BetweenState P (J + F.ell) B) : ℂ :=
  conditionedKernel A n theta forward d (a.1, a.2.val) (b.1, b.2.val)

end

theorem coordinateMass_eq_memoryMass (F : FixedData) (J n B : ℕ)
    (a : CoordinateState P (J + F.ell) B) :
    coordinateMass F J n B a =
      P.memoryMass F J n (cutoffStateCoordinates P (J + F.ell) B |>.symm a).val := by
  change coordinateMass F J n B a =
    P.memoryMass F J n (a.2.2.val.1, joinLabels a.1 a.2.1, a.2.2.val.2)
  rw [memoryMass_coordinates]
  unfold coordinateMass fibreMass betweenMass
  split_ifs <;> ring

theorem clean_norm_from_entry (F : FixedData) :
    ∃ Cs : ℝ, ∀ (x : ℝ) (P : PrimeGroups), P.Admissible F x → 0 < L x →
      ∀ (J n B : ℕ) [Fintype <| CutPendingState P B]
        (K : CoordinateState P (J + F.ell) B → CoordinateState P (J + F.ell) B → ℂ)
        (H : SmallLabels P J → BetweenState P (J + F.ell) B → BetweenState P (J + F.ell) B → ℂ)
        (C : ℝ), 0 ≤ C →
        (∀ a : BetweenState P (J + F.ell) B, 0 ≤ betweenMass F n a) →
        (∀ d : SmallLabels P J, NormBound (betweenMass F n (B := B)) (H d) C) →
        (∀ a b, (smallMarkMass P <| J + F.ell : ℂ) * K a b =
          if a.1 ∈ smallArrayStates P (J + F.ell) a.2.2.val.1 ∧
            b.1 ∈ smallArrayStates P (J + F.ell) b.2.2.val.1 ∧
            smallArrayPrefix J F.ell a.1 = smallArrayPrefix J F.ell b.1 then
              star (physicalSmallCoefficient F P J a.2.2.val.1) *
                physicalSmallCoefficient F P J b.2.2.val.1 *
                H (smallArrayPrefix J F.ell a.1) a.2 b.2 else 0) →
        NormBound (coordinateMass F J n B) K (C * L x ^ Cs) := by
  obtain ⟨Cs, hmap⟩ := physical_conditioning_log_gain F
  refine ⟨Cs, ?_⟩
  intro x P hP hL J n B _ K H C hC hm hH hentry
  apply normBound_fibreSandwich
    (smallArrayStates P (J + F.ell) ·.2.val.1)
    (smallArrayPrefix J F.ell)
    (physicalSmallCoefficient F P J ·.2.val.1)
    (smallMarkMass P <| J + F.ell) (betweenMass F n (B := B)) K H
    C (L x ^ Cs) hm hC (Real.rpow_nonneg hL.le _) hH
  · intro y f
    apply hmap <;> assumption
  grind

end

/-! Big endpoint permutation averages are contractions in an invariant measure. -/

section
open Erdos821.Blueprint.Graph
variable {P : PrimeGroups} {M : ℕ}

def bigPermutationEquiv (p : P.BigPermutations M) : P.BigLabels M ≃ P.BigLabels M where
  toFun := P.actBig p
  invFun := P.actBig fun g => p g |>.symm
  left_inv := by intro a; funext g i; simp [PrimeGroups.actBig]
  right_inv := by intro a; funext g i; simp [PrimeGroups.actBig]

def averageBigKernel (K : P.BigLabels M → P.BigLabels M → ℂ) (a b : P.BigLabels M) : ℂ :=
  bigSymmetryFactor P M * ∑ p : P.BigPermutations M, ∑ q : P.BigPermutations M,
    K (P.actBig p a) (P.actBig q b)

theorem normBound_averageBigKernel (mass : P.BigLabels M → ℝ)
    (K : P.BigLabels M → P.BigLabels M → ℂ) (C : ℝ)
    (hm : ∀ p : P.BigPermutations M, ∀ a, mass (P.actBig p a) = mass a)
    (hK : NormBound mass K C) : NormBound mass (averageBigKernel K) C := by
  let T := P.BigPermutations M × P.BigPermutations M
  let w : T → ℝ := fun _ => (Fintype.card T : ℝ)⁻¹
  have hn : 0 < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
  have hw1 : (∑ t : T, w t) = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn.ne'
  have hrel (t : T) :=
    normBound_relabel mass K C hK (bigPermutationEquiv t.1) (bigPermutationEquiv t.2)
      (hm t.1) <| hm t.2
  have h := normBound_convex_sum mass
    (fun t : T => fun a b => K (P.actBig t.1 a) <| P.actBig t.2 b) w C (fun _ => inv_nonneg.mpr hn.le) hw1 hrel
  have he : (fun a b => ∑ t : T, (w t : ℂ) * K (P.actBig t.1 a) (P.actBig t.2 b)) =
      averageBigKernel K := by
    funext a b
    simp only [w, T, Fintype.card_prod, Nat.cast_mul, Complex.ofReal_inv,
      Complex.ofReal_mul, Complex.ofReal_natCast, Fintype.sum_prod_type,
      averageBigKernel, bigSymmetryFactor, pow_two, Finset.mul_sum]
  rw [he] at h
  exact h

end

/-! Big symmetrization remains inside the exact conditioned family. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

section
variable {M B : ℕ} (p : P.BigPermutations M)

def permuteBetween (a : BetweenState P M B) :
    BetweenState P M B := (P.actBig p a.1, a.2)

def permuteCoordinateBig (a : CoordinateState P M B) :
    CoordinateState P M B := (a.1, permuteBetween p a.2)

end

section
variable (A : Model F P J m) (n : ℕ) (theta : ℝ) (forward : Bool) {B : ℕ}

def bigAveragedRawKernel (a b : CoordinateState P (J + F.ell) B) : ℂ :=
  bigSymmetryFactor P (J + F.ell) *
    ∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell),
      coordinateRawKernel A n theta forward (permuteCoordinateBig p a) (permuteCoordinateBig q b)

def bigAveragedConditionedKernel
    (d : SmallLabels P J) (a b : BetweenState P (J + F.ell) B) : ℂ :=
  bigSymmetryFactor P (J + F.ell) *
    ∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell),
      cutoffConditionedKernel A n theta forward d (permuteBetween p a) (permuteBetween q b)

theorem bigAveragedRawKernel_entry (a b : CoordinateState P (J + F.ell) B)
    (hV : ∀ g : P.SmallGroup, 0 < P.V g.val) :
    (smallMarkMass P <| J + F.ell : ℂ) * bigAveragedRawKernel A n theta forward a b =
      if smallCleanGate J F.ell a.1 b.1 a.2.2.val b.2.2.val then
        star (physicalSmallCoefficient F P J a.2.2.val.1) *
          physicalSmallCoefficient F P J b.2.2.val.1 *
          bigAveragedConditionedKernel A n theta forward (smallArrayPrefix J F.ell a.1) a.2 b.2
      else 0 := by
  have he (p q : P.BigPermutations <| J + F.ell) :
      (smallMarkMass P <| J + F.ell : ℂ) *
        coordinateRawKernel A n theta forward (permuteCoordinateBig p a) (permuteCoordinateBig q b) =
      if smallCleanGate J F.ell a.1 b.1 a.2.2.val b.2.2.val then
        star (physicalSmallCoefficient F P J a.2.2.val.1) *
          physicalSmallCoefficient F P J b.2.2.val.1 *
          cutoffConditionedKernel A n theta forward (smallArrayPrefix J F.ell a.1)
            (permuteBetween p a.2) (permuteBetween q b.2) else 0 := rawCleanKernel_coordinates A n theta forward a.1 b.1
      (P.actBig p a.2.1) (P.actBig q b.2.1) a.2.2.val b.2.2.val hV
  unfold bigAveragedRawKernel bigAveragedConditionedKernel
  rw [mul_left_comm, Finset.mul_sum]
  simp_rw [Finset.mul_sum, he]
  by_cases hs : smallCleanGate J F.ell a.1 b.1 a.2.2.val b.2.2.val
  · simp only [ite_eq_left hs]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring
  · simp [*]

end

theorem big_averaged_clean_norm (F : FixedData) :
    ∃ Cs : ℝ, ∀ (x : ℝ) (P : PrimeGroups), P.Admissible F x → 0 < L x →
      ∀ (J m n B : ℕ) [Fintype <| CutPendingState P B]
        (A : Model F P J m) (theta : ℝ) (forward : Bool) (C : ℝ), 0 ≤ C →
        (∀ a : BetweenState P (J + F.ell) B, 0 ≤ betweenMass F n a) →
        (∀ d : SmallLabels P J, NormBound (betweenMass F n (B := B))
          (bigAveragedConditionedKernel A n theta forward (B := B) d) C) →
        NormBound (coordinateMass F J n B)
          (bigAveragedRawKernel A n theta forward (B := B)) (C * (L x) ^ Cs) := by
  obtain ⟨Cs, hentryNorm⟩ := clean_norm_from_entry F
  refine ⟨Cs, ?_⟩
  intro x P hP hL J m n B _ A theta forward C hC hm hH
  apply hentryNorm x P hP hL J n B
    (bigAveragedRawKernel A n theta forward (B := B))
    (bigAveragedConditionedKernel A n theta forward (B := B)) C hC hm hH
  intro a b
  have hV (g : P.SmallGroup) := F.vMin_pos.trans_le ((hP.2.2.2.2.1 g.val).1)
  have h := bigAveragedRawKernel_entry A n theta forward a b hV
  by_cases hs : smallCleanGate J F.ell a.1 b.1 a.2.2.val b.2.2.val
  · rw [ite_eq_left hs] at h
    simp only [smallCleanGate] at hs
    simpa only [ite_eq_left hs] using h
  assumption

end

/-! Positivity of the between-map measure once all big baselines are positive. -/

open Erdos821.Blueprint.Graph

variable (F : FixedData) (P : PrimeGroups) (n : ℕ)

theorem tiltedMu_pos (g : P.Group) (p : P.Prime g)
    (hb : 0 < baselinePrime F n p.val) : 0 < tiltedMu F P n g p := by
  rw [tiltedMu_eq_mu_mul]
  exact mul_pos (mu_pos g p) <| inv_pos.mpr hb

theorem groupMemoryMass_nonneg
    (g : P.Group) (hb : ∀ p : P.Prime g, 0 < baselinePrime F n p.val) (z : P.Memory g) :
    0 ≤ P.groupMemoryMass F n g z := by
  classical
  unfold PrimeGroups.groupMemoryMass
  apply div_nonneg
  · apply Multiset.prod_nonneg
    intro r hr
    obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hr
    exact tiltedMu_pos F P n g p.1 (hb p.1) |>.le
  · positivity

theorem betweenMass_nonneg
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    {M B : ℕ} (a : BetweenState P M B) : 0 ≤ betweenMass F n a := by
  apply mul_nonneg
  · apply Finset.prod_nonneg
    intro g _
    apply Finset.prod_nonneg
    intro i _
    exact tiltedMu_pos F P n g.val (a.1 g i) (hb g _) |>.le
  · unfold pendingMass
    apply mul_nonneg
    · positivity
    · apply Finset.prod_nonneg
      intro g _
      exact groupMemoryMass_nonneg F P n g.val (hb g) <| a.2.val.2 g

end Erdos821.P3Clean
