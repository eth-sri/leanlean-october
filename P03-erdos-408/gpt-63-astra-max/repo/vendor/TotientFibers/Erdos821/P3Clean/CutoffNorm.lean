module

public import Erdos821.P3Clean.BigAverage

/-! The regular cyclic lift of the literal conditioned kernel. -/

@[expose] public noncomputable section

namespace Erdos821.P3Clean

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem ite_fintype_sum_zero {α : Type*} [Fintype α] (p : Prop) [Decidable p] (f : α → ℂ) :
    (if p then ∑ a, f a else 0) = ∑ a, if p then f a else 0 := by
  classical
  simp

instance pendingCycleFintype (P : PrimeGroups) (B : ℕ) [Fintype <| CutPendingState P B] :
    Fintype <| PendingCycle P B := Fintype.ofFinite _

variable (A : Model F P J m) (n B : ℕ) [Fintype <| CutPendingState P B] (theta : ℝ)
  (forward : Bool) (d : SmallLabels P J)

def regularCycleKernel
    (a b : P.BigLabels <| J + F.ell) (r : PendingCycle P B) : ℂ :=
  ∑ v : Fin A.patternCount, ∑ u : P.BigAux J,
    if (A.pattern v).matchesBig a b ∧ bigBan (A.pattern v) a b u ∧
        r = cycleDisplacement A B (A.pattern v) forward d a u then
      bigCleanCoefficient A n theta forward (A.pattern v) d a b u else 0

theorem regularCycleKernel_fibre
    (psi : AddChar (PendingCycle P B) ℂ) (a b : P.BigLabels <| J + F.ell) :
    fourierFibre (regularCycleKernel A n B theta forward d) psi a b =
      ∑ v : Fin A.patternCount, ∑ u : P.BigAux J,
        if (A.pattern v).matchesBig a b ∧ bigBan (A.pattern v) a b u then
          bigCleanCoefficient A n theta forward (A.pattern v) d a b u *
            psi (cycleDisplacement A B (A.pattern v) forward d a u) else 0 := by
  classical
  simp only [fourierFibre, regularCycleKernel, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : (A.pattern v).matchesBig a b ∧ bigBan (A.pattern v) a b u
  · simp [h, ite_mul]
  · have hf (r : PendingCycle P B) :
        ¬ ((A.pattern v).matchesBig a b ∧ bigBan (A.pattern v) a b u ∧
          r = cycleDisplacement A B (A.pattern v) forward d a u) := by tauto
    simp [*]

theorem cutoffConditionedKernel_cycle (a b : BetweenState P (J + F.ell) B) :
    cutoffConditionedKernel A n theta forward d a b =
      ∑ r : PendingCycle P B,
        if cycleAct (pendingTranslationEquiv (P := P) B 1) r a.2 = b.2 then
          regularCycleKernel A n B theta forward d a.1 b.1 r else 0 := by
  classical
  unfold cutoffConditionedKernel conditionedKernel conditionedPatternEntry
  simp only [regularCycleKernel]
  simp_rw [ite_fintype_sum_zero]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  have he : cycleAct (pendingTranslationEquiv (P := P) B 1)
      (cycleDisplacement A B (A.pattern v) forward d a.1 u) a.2 = b.2 ↔
      b.2.val = translatePending (bigStep A (A.pattern v) forward d a.1 u) a.2.val := by
    rw [cycleDisplacement_act]
    change pendingTranslationEquiv B (bigStep A (A.pattern v) forward d a.1 u) a.2 = b.2 ↔ _
    rw [Subtype.ext_iff]
    exact eq_comm
  by_cases h : (A.pattern v).matchesBig a.1 b.1 ∧ bigBan (A.pattern v) a.1 b.1 u
  · simp only [bigCleanGate, h.1, h.2, true_and]
    symm
    rw [Finset.sum_eq_single <| cycleDisplacement A B (A.pattern v) forward d a.1 u]
    · simp [*]
    · intro r _ hr
      by_cases ha : cycleAct (pendingTranslationEquiv (P := P) B 1) r a.2 = b.2
      · simp only [ite_eq_left ha, ite_eq_right hr]
      · simp only [ite_eq_right ha]
    · simp
  · have hf (r : PendingCycle P B) :
        ¬ ((A.pattern v).matchesBig a.1 b.1 ∧ bigBan (A.pattern v) a.1 b.1 u ∧
          r = cycleDisplacement A B (A.pattern v) forward d a.1 u) := by tauto
    have hg : ¬ bigCleanGate A (A.pattern v) forward d a.1 b.1 u a.2.val b.2.val := by
      unfold bigCleanGate
      tauto
    simp [*]

end

/-! Recover the full clean endpoint symmetrization after small conditioning. -/

section
open Erdos821.Blueprint.Graph Erdos821.S2Core
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

section
variable {M : ℕ} (p : SmallPermutations P M) (q : P.BigPermutations M) (a : SmallLabels P M)

def actSmall : SmallLabels P M :=
  fun g i => a g <| p g i

theorem act_joinPermutations (b : P.BigLabels M) :
    P.act (joinPermutations p q) (joinLabels a b) = joinLabels (actSmall p a) (P.actBig q b) := by
  funext g i
  unfold PrimeGroups.act joinPermutations joinLabels actSmall PrimeGroups.actBig
  split_ifs <;> rfl

end

def smallCoordinatePermEquiv {M B : ℕ} (p : SmallPermutations P M) :
    CoordinateState P M B ≃ CoordinateState P M B where
  toFun a := (actSmall p a.1, a.2)
  invFun a := (actSmall (fun g => p g |>.symm) a.1, a.2)
  left_inv := by
    intro a
    apply Prod.ext
    · funext g i; simp [actSmall]
    · rfl
  right_inv := by
    intro a
    apply Prod.ext
    · funext g i; simp [actSmall]
    · rfl

theorem coordinateMass_actSmall (F : FixedData) (J n B : ℕ)
    (p : SmallPermutations P <| J + F.ell) (a : CoordinateState P (J + F.ell) B) :
    coordinateMass F J n B (smallCoordinatePermEquiv p a) = coordinateMass F J n B a := by
  rw [coordinateMass_eq_memoryMass, coordinateMass_eq_memoryMass]
  change P.memoryMass F J n (a.2.2.val.1, joinLabels (actSmall p a.1) a.2.1, a.2.2.val.2) =
    P.memoryMass F J n (a.2.2.val.1, joinLabels a.1 a.2.1, a.2.2.val.2)
  have h := memoryMass_permuteActive F J n
    (joinPermutations p fun _ => Equiv.refl _)
    (a.2.2.val.1, joinLabels a.1 a.2.1, a.2.2.val.2)
  simp only [Erdos821.S2Core.permuteActive, act_joinPermutations] at h
  exact h

def averageSmallCoordinateKernel {M B : ℕ}
    (K : CoordinateState P M B → CoordinateState P M B → ℂ) (a b : CoordinateState P M B) : ℂ :=
  smallSymmetryFactor P M * ∑ p : SmallPermutations P M, ∑ q : SmallPermutations P M,
    K (smallCoordinatePermEquiv p a) (smallCoordinatePermEquiv q b)

theorem normBound_averageSmallCoordinateKernel (F : FixedData) (J n B : ℕ)
    (K : CoordinateState P (J + F.ell) B → CoordinateState P (J + F.ell) B → ℂ)
    (C : ℝ) (hK : NormBound (coordinateMass F J n B) K C) :
    NormBound (coordinateMass F J n B) (averageSmallCoordinateKernel K) C := by
  let T := SmallPermutations P (J + F.ell) × SmallPermutations P (J + F.ell)
  let w : T → ℝ := fun _ => (Fintype.card T : ℝ)⁻¹
  have hn : 0 < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
  have hw1 : (∑ t : T, w t) = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn.ne'
  have hrel (t : T) :=
    normBound_relabel _ K C hK (smallCoordinatePermEquiv t.1) (smallCoordinatePermEquiv t.2)
      (coordinateMass_actSmall F J n B t.1) <| coordinateMass_actSmall F J n B t.2
  have h := normBound_convex_sum (coordinateMass F J n B)
    (fun t : T => fun a b => K (smallCoordinatePermEquiv t.1 a) <| smallCoordinatePermEquiv t.2 b)
    w C (fun _ => inv_nonneg.mpr hn.le) hw1 hrel
  have he : (fun a b => ∑ t : T, (w t : ℂ) *
      K (smallCoordinatePermEquiv t.1 a) (smallCoordinatePermEquiv t.2 b)) =
      averageSmallCoordinateKernel K := by
    funext a b
    simp only [w, T, Fintype.card_prod, Nat.cast_mul, Complex.ofReal_inv,
      Complex.ofReal_mul, Complex.ofReal_natCast, Fintype.sum_prod_type,
      averageSmallCoordinateKernel, smallSymmetryFactor, pow_two, Finset.mul_sum]
  rw [he] at h
  exact h

theorem averageSmallCoordinateKernel_clean (A : Model F P J m) (n : ℕ) (theta : ℝ) (i : Fin n)
    {B : ℕ} (a b : CoordinateState P (J + F.ell) B) :
    averageSmallCoordinateKernel (bigAveragedRawKernel A n theta (edgeForward i) (B := B)) a b =
      cleanEdgeKernel A n 1 theta i (cutoffStateCoordinates P (J + F.ell) B |>.symm a).val
        (cutoffStateCoordinates P (J + F.ell) B |>.symm b).val := by
  change _ = cleanEdgeKernel A n 1 theta i
    (a.2.2.val.1, joinLabels a.1 a.2.1, a.2.2.val.2)
    (b.2.2.val.1, joinLabels b.1 b.2.1, b.2.2.val.2)
  rw [cleanEdgeKernel_one, edgeSymmetryFactor_split]
  simp_rw [sum_permutations_split]
  have he (p q : SmallPermutations P <| J + F.ell) (r s : P.BigPermutations <| J + F.ell) :
      rawCleanKernel A n theta (edgeForward i)
        (Erdos821.S2Core.permuteActive (joinPermutations p r) (a.2.2.val.1, joinLabels a.1 a.2.1, a.2.2.val.2))
        (Erdos821.S2Core.permuteActive (joinPermutations q s) (b.2.2.val.1, joinLabels b.1 b.2.1, b.2.2.val.2)) =
      coordinateRawKernel A n theta (edgeForward i)
        (permuteCoordinateBig r <| smallCoordinatePermEquiv p a)
        (permuteCoordinateBig s <| smallCoordinatePermEquiv q b) := by
    simp only [Erdos821.S2Core.permuteActive, act_joinPermutations]
    rfl
  simp only [he, averageSmallCoordinateKernel, bigAveragedRawKernel, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  ring

end

/-! The signed big kernel at the character frequency, with literal density and ban changes. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

section
variable (A : Model F P J m) (n : ℕ) (theta : ℝ) (forward : Bool) (a b : P.BigLabels <| J + F.ell)

def tiltedBannedRaw : ℂ :=
  ∑ v : Fin A.patternCount, ∑ u : P.BigAux J,
    if (A.pattern v).matchesBig a b ∧ bigBan (A.pattern v) a b u then
      ( (A.pattern v).bigAuxMass u * tiltedFreshMass F n (A.pattern v) b : ℝ) *
        bigSignedCoefficient A (A.pattern v) forward a b u *
        phase (theta * (A.pattern v |>.DBig a u : ℝ)) else 0

def tiltedBannedKernel : ℂ :=
  bigSymmetryFactor P (J + F.ell) *
    ∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell),
      tiltedBannedRaw A n theta forward (P.actBig p a) (P.actBig q b)

end

theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_combine (s t a : ℝ) : phase (s * a) * phase (t * a) = phase ((s + t) * a) := by
  rw [← phase_add]
  congr 1
  ring

theorem bigStep_real (A : Model F P J m) (ν : Pattern P J F.ell m) (forward : Bool)
    (d : SmallLabels P J) (a : P.BigLabels <| J + F.ell) (u : P.BigAux J) :
    (bigStep A ν forward d a u : ℝ) =
      (((if forward then A.k else -A.k) * (prefixPrimeProduct J d : ℤ) : ℤ) : ℝ) *
        (ν.DBig a u : ℝ) := by
  unfold bigStep
  push_cast
  ring

theorem DBig_eq_of_matches (ν : Pattern P J F.ell m) (a b : P.BigLabels <| J + F.ell)
    (u : P.BigAux J) (h : ν.matchesBig a b) : ν.DBig a u = ν.DBig b u := by
  unfold Pattern.DBig
  apply Finset.prod_congr rfl
  intro g _
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ ν.changed g.val
  · simp only [ite_eq_left hi]
  · simp only [ite_eq_right hi, h g (ν.slot i) ⟨i, rfl, hi⟩]

theorem regularCycleKernel_ideal_frequency (A : Model F P J m) (n B : ℕ)
    [Fintype <| CutPendingState P B] (theta : ℝ) (forward : Bool) (d : SmallLabels P J)
    (psi : AddChar (PendingCycle P B) ℂ) :
    ∃ theta' : ℝ, ∀ a b : P.BigLabels <| J + F.ell,
      fourierFibre (regularCycleKernel A n B theta forward d) psi a b =
        smallSignedCoefficient A forward d * tiltedBannedRaw A n theta' forward a b := by
  obtain ⟨t, ht⟩ := cycleDisplacement_character A B forward d psi
  let base := (((if forward then A.k else -A.k) * (prefixPrimeProduct J d : ℤ) : ℤ) : ℝ)
  refine ⟨theta * base + t, ?_⟩
  intro a b
  rw [regularCycleKernel_fibre]
  simp only [tiltedBannedRaw, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : (A.pattern v).matchesBig a b ∧ bigBan (A.pattern v) a b u
  · simp only [ite_eq_left h, bigCleanCoefficient, ht, bigStep_real]
    have hp : phase (theta * (base * (A.pattern v |>.DBig a u : ℝ))) *
        phase (t * (A.pattern v |>.DBig a u : ℝ)) =
        phase ((theta * base + t) * (A.pattern v |>.DBig a u : ℝ)) := by
      rw [← mul_assoc]
      exact phase_combine _ _ _
    grind
  · simp only [ite_eq_right h, mul_zero]

end

/-! Big endpoint averaging commutes with the finite cyclic Fourier reduction. -/

section
open Erdos821.Blueprint.Graph
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

variable (A : Model F P J m) (n B : ℕ) [Fintype <| CutPendingState P B] (theta : ℝ)
  (forward : Bool) (d : SmallLabels P J)

def symmetricCycleKernel
    (a b : P.BigLabels <| J + F.ell) (r : PendingCycle P B) : ℂ :=
  bigSymmetryFactor P (J + F.ell) *
    ∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell),
      regularCycleKernel A n B theta forward d (P.actBig p a) (P.actBig q b) r

variable (psi : AddChar (PendingCycle P B) ℂ)

theorem symmetricCycleKernel_fibre (a b : P.BigLabels <| J + F.ell) :
    fourierFibre (symmetricCycleKernel A n B theta forward d) psi a b =
      bigSymmetryFactor P (J + F.ell) *
        ∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell),
          fourierFibre (regularCycleKernel A n B theta forward d) psi (P.actBig p a) (P.actBig q b) := by
  unfold fourierFibre symmetricCycleKernel
  simp only [Finset.mul_sum, Finset.sum_mul]
  have h (r : PendingCycle P B) :
      (∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell),
        bigSymmetryFactor P (J + F.ell) *
          regularCycleKernel A n B theta forward d (P.actBig p a) (P.actBig q b) r * psi r) =
      ∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell),
        bigSymmetryFactor P (J + F.ell) *
          (regularCycleKernel A n B theta forward d (P.actBig p a) (P.actBig q b) r * psi r) := by
    simp only [mul_assoc]
  simp only [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]

theorem symmetricCycleKernel_ideal_frequency :
    ∃ theta' : ℝ, ∀ a b : P.BigLabels <| J + F.ell,
      fourierFibre (symmetricCycleKernel A n B theta forward d) psi a b =
        smallSignedCoefficient A forward d * tiltedBannedKernel A n theta' forward a b := by
  obtain ⟨theta', ht⟩ := regularCycleKernel_ideal_frequency A n B theta forward d psi
  refine ⟨theta', ?_⟩
  intro a b
  rw [symmetricCycleKernel_fibre]
  simp only [ht, tiltedBannedKernel, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

end

/-! Transfer the symmetrized big Fourier bounds to the literal conditioned family. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

variable (A : Model F P J m) (n B : ℕ) [Fintype <| CutPendingState P B] (theta : ℝ)
  (forward : Bool) (d : SmallLabels P J)

theorem bigAveragedConditionedKernel_controlled :
    bigAveragedConditionedKernel A n theta forward (B := B) d =
      controlledKernel (symmetricCycleKernel A n B theta forward d)
        (cycleAct <| pendingTranslationEquiv (P := P) B 1) := by
  funext a b
  simp only [bigAveragedConditionedKernel, cutoffConditionedKernel_cycle, permuteBetween]
  change (bigSymmetryFactor P (J + F.ell) *
    ∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell), ∑ r : PendingCycle P B,
      if cycleAct (pendingTranslationEquiv (P := P) B 1) r a.2 = b.2 then
        regularCycleKernel A n B theta forward d (P.actBig p a.1) (P.actBig q b.1) r else 0) = _
  have hs : (∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell), ∑ r : PendingCycle P B,
      if cycleAct (pendingTranslationEquiv (P := P) B 1) r a.2 = b.2 then
        regularCycleKernel A n B theta forward d (P.actBig p a.1) (P.actBig q b.1) r else 0) =
      ∑ r : PendingCycle P B, ∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell),
        if cycleAct (pendingTranslationEquiv (P := P) B 1) r a.2 = b.2 then
          regularCycleKernel A n B theta forward d (P.actBig p a.1) (P.actBig q b.1) r else 0 := by
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun q r => if cycleAct (pendingTranslationEquiv (P := P) B 1) r a.2 = b.2 then
        regularCycleKernel A n B theta forward d (P.actBig _ a.1) (P.actBig q b.1) r else 0)]
    rw [Finset.sum_comm]
  rw [hs, Finset.mul_sum]
  unfold controlledKernel
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : cycleAct (pendingTranslationEquiv (P := P) B 1) r a.2 = b.2
  · simp only [ite_eq_left h, symmetricCycleKernel]
  · simp [*]

theorem normBound_bigAveragedConditionedKernel (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (hbig : ∀ theta' : ℝ, NormBound (tiltedIdealMass F n) (tiltedBannedKernel A n theta' forward) C) :
    NormBound (betweenMass F n (B := B))
      (bigAveragedConditionedKernel A n theta forward (B := B) d) C := by
  have hm (a : P.BigLabels <| J + F.ell) : 0 ≤ tiltedIdealMass F n a := by
    exact Finset.prod_nonneg fun g _ => Finset.prod_nonneg fun i _ =>
      tiltedMu_pos F P n g.val (a g i) (hb g _) |>.le
  have hw (a : CutPendingState P B) : 0 ≤ pendingMass F n a.val := by
    unfold pendingMass
    exact mul_nonneg (by positivity) <| Finset.prod_nonneg fun g _ =>
      groupMemoryMass_nonneg F P n g.val (hb g) <| a.val.2 g
  have hf (psi : AddChar (PendingCycle P B) ℂ) :
      NormBound (tiltedIdealMass F n) (fourierFibre (symmetricCycleKernel A n B theta forward d) psi) C := by
    obtain ⟨theta', he⟩ := symmetricCycleKernel_ideal_frequency A n B theta forward d psi
    have h := normBound_mul_endpoints hm hC (hbig theta')
      (fun _ => smallSignedCoefficient A forward d) (fun _ => 1)
      (fun _ => smallSignedCoefficient_norm A forward d |>.le) fun _ => by simp
    have hk : fourierFibre (symmetricCycleKernel A n B theta forward d) psi =
        (fun a b => smallSignedCoefficient A forward d * tiltedBannedKernel A n theta' forward a b) :=
      funext fun a => funext <| he a
    rw [hk]
    simpa only [mul_one] using h
  rw [bigAveragedConditionedKernel_controlled A n B theta forward d]
  exact normBound_controlledKernel (tiltedIdealMass F n) (fun a : CutPendingState P B => pendingMass F n a.val)
    (cycleAct <| pendingTranslationEquiv (P := P) B 1)
    (cycleAct_preserves_weight (pendingTranslationEquiv (P := P) B 1)
      (fun a : CutPendingState P B => pendingMass F n a.val)
      fun a : CutPendingState P B => pendingMass_translate F n 1 a.val)
    (cycleAct_add _) (symmetricCycleKernel A n B theta forward d) C hm hw hC hf

end

/-! The finite conditioned estimate controls the original projected clean memory kernel. -/

open Erdos821.Blueprint.Graph Erdos821.S2Core
attribute [local instance] Classical.propDecidable

theorem clean_projected_norm (F : FixedData) (r : MemoryParameters F) :
    ∃ Cs : ℝ, ∀ (x : ℝ) (P : PrimeGroups), P.Admissible F x → 0 < L x →
      ∀ (J m n B : ℕ) (A : Model F P J m) (theta : ℝ) (i : Fin n) (C : ℝ), 0 ≤ C →
        (∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val) →
        (∀ theta' : ℝ, ∀ forward : Bool,
          NormBound (tiltedIdealMass F n) (tiltedBannedKernel A n theta' forward) C) →
        NormBound (P.memoryMass F J n)
          (projectKernel (P.memorySize · ≤ B)
            <| memoryEdgeKernel A n r.rho theta i .clean fun _ _ _ => 1)
          (C * L x ^ Cs) := by
  obtain ⟨Cs, hraw⟩ := big_averaged_clean_norm F
  refine ⟨Cs, ?_⟩
  intro x P hP hL J m n B A theta i C hC hb hbig
  let : Fintype <| CutPendingState P B := Fintype.ofFinite _
  have hV (g : P.Group) := F.vMin_pos.trans_le (hP.2.2.2.2.1 g).1
  have hm := memoryMass_nonneg (P := P) (F := F) J n hV hb
  have hCC : 0 ≤ C * L x ^ Cs := mul_nonneg hC <| Real.rpow_nonneg hL.le _
  have hcoordinate := hraw x P hP hL J m n B A theta (edgeForward i) C hC
    (betweenMass_nonneg F P n hb)
    (fun d => normBound_bigAveragedConditionedKernel A n B theta (edgeForward i) d C hC hb
      (hbig · <| edgeForward i))
  have hsmall := normBound_averageSmallCoordinateKernel F J n B _ _ hcoordinate
  let e := cutoffStateCoordinates P (J + F.ell) B
  have hcut := normBound_equiv (coordinateMass F J n B)
    (averageSmallCoordinateKernel <| bigAveragedRawKernel A n theta (edgeForward i) (B := B))
    (C * L x ^ Cs) e hsmall
  have hmass : (fun s : {s : P.MemoryState (J + F.ell) // P.memorySize s ≤ B} =>
      coordinateMass F J n B <| e s) = fun s => P.memoryMass F J n s.val := by
    funext s
    simpa only [e, Equiv.symm_apply_apply] using coordinateMass_eq_memoryMass F J n B <| e s
  have hkernel : (fun s t : {s : P.MemoryState (J + F.ell) // P.memorySize s ≤ B} =>
      averageSmallCoordinateKernel (bigAveragedRawKernel A n theta (edgeForward i) (B := B)) (e s) <| e t) =
      fun s t => cleanEdgeKernel A n 1 theta i s.val t.val := by
    funext s t
    simpa only [e, Equiv.symm_apply_apply] using averageSmallCoordinateKernel_clean A n theta i (e s) <| e t
  rw [hmass, hkernel] at hcut
  have hproject := normBound_subtype_project (P.memoryMass F J n) (cleanEdgeKernel A n 1 theta i)
    (P.memorySize · ≤ B) (C * L x ^ Cs) hm hCC hcut
  have h := normBound_mul_endpoints hm hCC hproject
    (fun s => (pendingDamping r.rho s : ℂ)) (fun s => (pendingDamping r.rho s : ℂ))
    (fun s => by simpa only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg <| pendingDamping_nonneg r s] using pendingDamping_le_one r s)
    fun s => by simpa only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg <| pendingDamping_nonneg r s] using pendingDamping_le_one r s
  have he : (fun s t => (pendingDamping r.rho s : ℂ) *
      projectKernel (P.memorySize · ≤ B) (cleanEdgeKernel A n 1 theta i) s t *
        (pendingDamping r.rho t : ℂ)) =
      projectKernel (P.memorySize · ≤ B)
        (memoryEdgeKernel A n r.rho theta i .clean fun _ _ _ => 1) := by
    funext s t
    unfold projectKernel
    rw [memoryEdgeKernel_rho, memoryEdgeKernel_clean]
    by_cases hs : P.memorySize s ≤ B <;> by_cases ht : P.memorySize t ≤ B <;>
      simp [hs, ht]
  rw [he] at h
  exact h

end Erdos821.P3Clean
