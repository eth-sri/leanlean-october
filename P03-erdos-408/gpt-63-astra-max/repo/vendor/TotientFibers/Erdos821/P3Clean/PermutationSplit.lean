module

public import Erdos821.P3Clean.Coordinates
public import Erdos821.P3Clean.Laws

/-! Literal clean patterns after separating small prefixes and big labels. -/

@[expose] public noncomputable section

namespace Erdos821.P3Clean

section
open Erdos821.Blueprint.Graph Erdos821.S2Core
attribute [local instance] Classical.propDecidable
variable {P : PrimeGroups} {F : FixedData} {J ell m : ℕ}

def prefixPrimeProduct (J : ℕ) (d : SmallLabels P J) : ℕ :=
  ∏ g : P.SmallGroup, ∏ j : Fin J, (d g j).val

theorem prefixPrimeProduct_pos (J : ℕ) (d : SmallLabels P J) : 0 < prefixPrimeProduct J d := by
  apply Finset.prod_pos
  intro g _
  apply Finset.prod_pos
  intro j _
  exact P.prime g.val (d g j).val (d g j).property |>.pos

theorem DBig_pos (ν : Pattern P J ell m) (a : P.BigLabels <| J + ell) (u : P.BigAux J) :
    0 < ν.DBig a u := by
  unfold Pattern.DBig
  apply Finset.prod_pos
  intro g _
  apply Finset.prod_pos
  intro i _
  split_ifs
  · exact P.prime g.val (u g i).val (u g i).property |>.pos
  · exact P.prime g.val (a g <| ν.slot i).val (a g <| ν.slot i).property |>.pos

theorem smallPrefixProduct_eq (J ell : ℕ) (a : SmallLabels P <| J + ell) :
    smallPrefixProduct J (Nat.le_add_right J ell) a =
      prefixPrimeProduct J (smallArrayPrefix J ell a) := rfl

section
variable (ν : Pattern P J ell m)

theorem compatible_join (a c : SmallLabels P <| J + ell)
    (b d : P.BigLabels <| J + ell) :
    ν.compatible (joinLabels a b) (joinLabels c d) ↔
      smallArrayPrefix J ell a = smallArrayPrefix J ell c ∧ ν.matchesBig b d := by
  rw [compatible_split]
  have hb : P.restrictBig (joinLabels a b) = b := by funext g; exact joinLabels_big a b g
  rw [hb, show P.restrictBig (joinLabels c d) = d by funext g; exact joinLabels_big c d g]
  simp only [joinLabels_small, smallArrayPrefix, funext_iff, Pattern.slot,
    Fin.castAdd, Fin.castLE]

def bigBan (a b : P.BigLabels <| J + ell) (u : P.BigAux J) : Prop :=
  ∀ g : P.BigGroup, ∀ i ∈ ν.changed g.val, ∀ j, u g i ≠ a g j ∧ u g i ≠ b g j

theorem ban_join (a c : SmallLabels P <| J + ell)
    (b d : P.BigLabels <| J + ell) (v : SmallLabels P J) (u : P.BigAux J) :
    ν.ban (joinLabels a b) (joinLabels c d) (joinLabels v u) ↔ bigBan ν b d u := by
  rw [ban_split]
  simp only [bigBan, joinLabels_big]

theorem D_join (a : SmallLabels P <| J + ell)
    (b : P.BigLabels <| J + ell) (v : SmallLabels P J) (u : P.BigAux J) :
    ν.D (joinLabels a b) (joinLabels v u) =
      prefixPrimeProduct J (smallArrayPrefix J ell a) * ν.DBig b u := by
  rw [D_split]
  have ha : restrictSmall (joinLabels a b) = a := by funext g; exact joinLabels_small a b g
  have hb : P.restrictBig (joinLabels a b) = b := by funext g; exact joinLabels_big a b g
  rw [ha, hb, show (fun g : P.BigGroup => joinLabels v u g.val) = u by
    funext g
    exact joinLabels_big v u g, smallPrefixProduct_eq]

end

def smallAuxMass {J : ℕ} (u : SmallLabels P J) : ℝ :=
  ∏ g : P.SmallGroup, ∏ i : Fin J, P.mu g.val (u g i)

theorem auxMass_join (ν : Pattern P J ell m) (v : SmallLabels P J) (u : P.BigAux J) :
    ν.auxMass (joinLabels v u) = smallAuxMass v * ν.bigAuxMass u := by
  unfold Pattern.auxMass Pattern.bigAuxMass smallAuxMass
  rw [prod_group_split]
  simp only [joinLabels_small, joinLabels_big]

theorem smallAuxMass_sum (J : ℕ) (hV : ∀ g : P.SmallGroup, P.V g.val ≠ 0) :
    (∑ v : SmallLabels P J, smallAuxMass v) = 1 := by
  classical
  unfold smallAuxMass
  rw [← Fintype.prod_sum fun (g : P.SmallGroup) (a : Fin J → P.Prime g.val) =>
    ∏ i, P.mu g.val (a i)]
  simp only [← Fintype.prod_sum]
  simp only [mu_sum _ <| hV _, Finset.prod_const_one]

def tiltedFreshMass (F : FixedData) (n : ℕ) (ν : Pattern P J ell m)
    (b : P.BigLabels <| J + ell) : ℝ :=
  ∏ g : P.BigGroup, ∏ i : Fin (J + ell), if ν.shared g.val i then 1 else tiltedMu F P n g.val <| b g i

theorem freshBigFactor_empty (F : FixedData) (n : ℕ) (ν : Pattern P J F.ell m)
    (a : SmallLabels P <| J + F.ell) (b : P.BigLabels <| J + F.ell) :
    freshBigFactor F n ν (fun _ => ∅) (joinLabels a b) = tiltedFreshMass F n ν b := by
  simp only [freshBigFactor, tiltedFreshMass, Finset.notMem_empty, or_false, joinLabels_big]

variable (A : Model F P J m)

section
variable (ν : Pattern P J F.ell m) (forward : Bool)

def bigStep
    (d : SmallLabels P J) (a : P.BigLabels <| J + F.ell) (u : P.BigAux J) : ℤ :=
  (if forward then A.k else -A.k) * (prefixPrimeProduct J d : ℤ) * (ν.DBig a u : ℤ)

theorem edgeDelta_join
    (a : SmallLabels P <| J + F.ell) (b : P.BigLabels <| J + F.ell)
    (v : SmallLabels P J) (u : P.BigAux J) :
    edgeDelta A ν forward (joinLabels a b) (joinLabels v u) =
      bigStep A ν forward (smallArrayPrefix J F.ell a) b u := by
  simp only [edgeDelta, D_join, Nat.cast_mul, bigStep]
  split_ifs <;> ring

theorem rawEdgeValid_empty_join (a c : SmallLabels P <| J + F.ell)
    (b d : P.BigLabels <| J + F.ell) (v : SmallLabels P J) (u : P.BigAux J)
    (s t : PendingState P) :
    rawEdgeValid A ν forward (joinLabels v u)
      (s.1, joinLabels a b, s.2) (t.1, joinLabels c d, t.2)
      (emptyTransfer (s.1, joinLabels a b, s.2)) ↔
      a ∈ smallArrayStates P (J + F.ell) s.1 ∧
      c ∈ smallArrayStates P (J + F.ell) t.1 ∧
      smallArrayPrefix J F.ell a = smallArrayPrefix J F.ell c ∧
      ν.matchesBig b d ∧ bigBan ν b d u ∧
      t = translatePending (bigStep A ν forward (smallArrayPrefix J F.ell a) b u) s := by
  rw [rawEdgeValid_empty]
  simp only [smallPhysical_join, compatible_join, ban_join, edgeDelta_join]
  have ht : t = translatePending (bigStep A ν forward (smallArrayPrefix J F.ell a) b u) s ↔
      t.1 = translateSmallResidues (bigStep A ν forward (smallArrayPrefix J F.ell a) b u) s.1 ∧
        ∀ g : P.BigGroup,
          t.2 g = translateMemory (bigStep A ν forward (smallArrayPrefix J F.ell a) b u) (s.2 g) := by
    simp only [translatePending, Prod.ext_iff, funext_iff]
  rw [ht]
  tauto

end

variable (n : ℕ) (theta : ℝ)

def rawCleanCoefficient (forward : Bool)
    (ν : Pattern P J F.ell m) (u : P.Aux J)
    (s t : P.MemoryState <| J + F.ell) : ℂ :=
  let D := ν.D s.2.1 u
  let z := ν.coefficient (P.restrictBig s.2.1) (P.restrictBig t.2.1) (fun g => u g.val) *
    imaginaryPower D A.zeta
  let zr := star <| ν.coefficient (P.restrictBig t.2.1) (P.restrictBig s.2.1) (fun g => u g.val) *
    imaginaryPower D A.zeta
  (rawEdgeWeight A n 1 ν u s t <| emptyTransfer s : ℂ) * (if forward then z else zr) *
    phase (theta * (edgeDelta A ν forward s.2.1 u : ℝ))

variable (forward : Bool) (i : Fin n) (s t : P.MemoryState <| J + F.ell)

def rawCleanKernel : ℂ :=
  ∑ v : Fin A.patternCount, ∑ u : P.Aux J,
    if rawEdgeValid A (A.pattern v) forward u s t <| emptyTransfer s then
      rawCleanCoefficient A n theta forward (A.pattern v) u s t else 0

theorem cleanEdgeKernel_one :
    cleanEdgeKernel A n 1 theta i s t =
      (edgeSymmetryFactor P <| J + F.ell : ℂ) *
        ∑ π : P.Permutations (J + F.ell), ∑ τ : P.Permutations (J + F.ell),
          rawCleanKernel A n theta (edgeForward i) (Erdos821.S2Core.permuteActive π s) (Erdos821.S2Core.permuteActive τ t) := rfl

end

/-! Signed clean coefficients after the exact small normalization. -/

section
open Erdos821.Blueprint.Graph Erdos821.S2Core
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem restrictBig_join {M : ℕ} (a : SmallLabels P M) (b : P.BigLabels M) :
    P.restrictBig (joinLabels a b) = b := by funext g; exact joinLabels_big a b g

section
variable (A : Model F P J m)

theorem rawEdgeWeight_empty_join (n : ℕ) (ν : Pattern P J F.ell m)
    (a c : SmallLabels P <| J + F.ell) (b d : P.BigLabels <| J + F.ell)
    (v : SmallLabels P J) (u : P.BigAux J) (s t : PendingState P) :
    rawEdgeWeight A n 1 ν (joinLabels v u)
      (s.1, joinLabels a b, s.2) (t.1, joinLabels c d, t.2)
      (emptyTransfer (s.1, joinLabels a b, s.2)) =
      smallAuxMass v * ν.bigAuxMass u * tiltedFreshMass F n ν d *
        smallTargetFactor (P := P) F * smallDamping F J s.1 * smallDamping F J t.1 := by
  simp only [rawEdgeWeight, emptyTransfer, auxMass_join, freshBigFactor_empty,
    Finset.card_empty, Nat.cast_zero, neg_zero, zpow_zero, Finset.prod_const_one,
    one_pow, mul_one]

def smallSignedCoefficient (forward : Bool) (d : SmallLabels P J) : ℂ :=
  if forward then imaginaryPower (prefixPrimeProduct J d) A.zeta
  else star <| imaginaryPower (prefixPrimeProduct J d) A.zeta

def bigSignedCoefficient (ν : Pattern P J F.ell m) (forward : Bool)
    (a b : P.BigLabels <| J + F.ell) (u : P.BigAux J) : ℂ :=
  if forward then ν.coefficient a b u * imaginaryPower (ν.DBig a u) A.zeta
  else star <| ν.coefficient b a u * imaginaryPower (ν.DBig a u) A.zeta

end

theorem imaginaryPower_norm (n : ℕ) (zeta : ℝ) : ‖imaginaryPower n zeta‖ = 1 := by
  simp only [imaginaryPower, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    zero_mul, mul_one, add_zero, sub_zero, Real.exp_zero]

variable (A : Model F P J m)

theorem smallSignedCoefficient_norm (forward : Bool) (d : SmallLabels P J) :
    ‖smallSignedCoefficient A forward d‖ = 1 := by
  unfold smallSignedCoefficient
  split_ifs <;> simp only [norm_star, imaginaryPower_norm]

theorem rawCleanCoefficient_join (n : ℕ) (theta : ℝ) (forward : Bool)
    (ν : Pattern P J F.ell m) (a c : SmallLabels P <| J + F.ell)
    (b d : P.BigLabels <| J + F.ell) (v : SmallLabels P J) (u : P.BigAux J)
    (s t : PendingState P) (hV : ∀ g : P.SmallGroup, 0 ≤ P.V g.val) :
    (smallMarkMass P <| J + F.ell : ℂ) *
      rawCleanCoefficient A n theta forward ν (joinLabels v u)
        (s.1, joinLabels a b, s.2) (t.1, joinLabels c d, t.2) =
      (smallAuxMass v : ℂ) *
        (star (physicalSmallCoefficient F P J s.1) * physicalSmallCoefficient F P J t.1) *
        (ν.bigAuxMass u * tiltedFreshMass F n ν d : ℝ) *
        smallSignedCoefficient A forward (smallArrayPrefix J F.ell a) *
        bigSignedCoefficient A ν forward b d u *
        phase (theta * (bigStep A ν forward (smallArrayPrefix J F.ell a) b u : ℝ)) := by
  simp only [rawCleanCoefficient, rawEdgeWeight_empty_join, restrictBig_join, show (fun g : P.BigGroup => joinLabels v u g.val) = u by
    funext g
    exact joinLabels_big v u g,
    D_join, edgeDelta_join]
  rw [imaginaryPower_mul _ _ (prefixPrimeProduct_pos J <| smallArrayPrefix J F.ell a)
    (DBig_pos ν b u) A.zeta, physicalSmallCoefficient_joint F P J s.1 t.1 hV]
  simp only [smallSignedCoefficient, bigSignedCoefficient]
  split_ifs <;> simp only [star_mul, Complex.ofReal_mul] <;> ring

end

/-! The exact conditioned signed kernel, retaining every big auxiliary draw. -/

section
open Erdos821.Blueprint.Graph Erdos821.S2Core
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

def smallCleanGate (J ell : ℕ) (a c : SmallLabels P <| J + ell) (s t : PendingState P) : Prop :=
  a ∈ smallArrayStates P (J + ell) s.1 ∧ c ∈ smallArrayStates P (J + ell) t.1 ∧
    smallArrayPrefix J ell a = smallArrayPrefix J ell c

section
variable (A : Model F P J m)

def bigCleanGate (ν : Pattern P J F.ell m) (forward : Bool)
    (d0 : SmallLabels P J) (a b : P.BigLabels <| J + F.ell) (u : P.BigAux J)
    (s t : PendingState P) : Prop :=
  ν.matchesBig a b ∧ bigBan ν a b u ∧ t = translatePending (bigStep A ν forward d0 a u) s

section
variable (n : ℕ) (theta : ℝ) (forward : Bool)

section
variable (ν : Pattern P J F.ell m) (d0 : SmallLabels P J) (a b : P.BigLabels <| J + F.ell)

def bigCleanCoefficient (u : P.BigAux J) : ℂ :=
  (ν.bigAuxMass u * tiltedFreshMass F n ν b : ℝ) *
    smallSignedCoefficient A forward d0 * bigSignedCoefficient A ν forward a b u *
    phase (theta * (bigStep A ν forward d0 a u : ℝ))

def conditionedPatternEntry (s t : PendingState P) : ℂ :=
  ∑ u : P.BigAux J, if bigCleanGate A ν forward d0 a b u s t then
    bigCleanCoefficient A n theta forward ν d0 a b u else 0

end

def conditionedKernel (d0 : SmallLabels P J)
    (a b : P.BigLabels (J + F.ell) × PendingState P) : ℂ :=
  ∑ v : Fin A.patternCount, conditionedPatternEntry A n theta forward (A.pattern v) d0
    a.1 b.1 a.2 b.2

end

theorem rawEdgeValid_split (ν : Pattern P J F.ell m) (forward : Bool)
    (a c : SmallLabels P <| J + F.ell) (b d : P.BigLabels <| J + F.ell)
    (v : SmallLabels P J) (u : P.BigAux J) (s t : PendingState P) :
    rawEdgeValid A ν forward (joinLabels v u)
      (s.1, joinLabels a b, s.2) (t.1, joinLabels c d, t.2)
      (emptyTransfer (s.1, joinLabels a b, s.2)) ↔
      smallCleanGate J F.ell a c s t ∧
        bigCleanGate A ν forward (smallArrayPrefix J F.ell a) b d u s t := by
  rw [rawEdgeValid_empty_join]
  unfold smallCleanGate bigCleanGate
  tauto

theorem rawClean_summand_split (n : ℕ) (theta : ℝ) (forward : Bool)
    (ν : Pattern P J F.ell m) (a c : SmallLabels P <| J + F.ell)
    (b d : P.BigLabels <| J + F.ell) (v : SmallLabels P J) (u : P.BigAux J)
    (s t : PendingState P) (hV : ∀ g : P.SmallGroup, 0 ≤ P.V g.val) :
    (smallMarkMass P <| J + F.ell : ℂ) *
      (if rawEdgeValid A ν forward (joinLabels v u)
          (s.1, joinLabels a b, s.2) (t.1, joinLabels c d, t.2)
          <| emptyTransfer (s.1, joinLabels a b, s.2) then
        rawCleanCoefficient A n theta forward ν (joinLabels v u)
          (s.1, joinLabels a b, s.2) (t.1, joinLabels c d, t.2) else 0) =
      if smallCleanGate J F.ell a c s t then
        (smallAuxMass v : ℂ) *
          (star (physicalSmallCoefficient F P J s.1) * physicalSmallCoefficient F P J t.1) *
          (if bigCleanGate A ν forward (smallArrayPrefix J F.ell a) b d u s t then
            bigCleanCoefficient A n theta forward ν (smallArrayPrefix J F.ell a) b d u else 0)
      else 0 := by
  have hr := rawEdgeValid_split A ν forward a c b d v u s t
  by_cases hs : smallCleanGate J F.ell a c s t
  · by_cases hb : bigCleanGate A ν forward (smallArrayPrefix J F.ell a) b d u s t
    · rw [ite_eq_left hs, ite_eq_left hb, ite_eq_left <| hr.mpr ⟨hs, hb⟩, rawCleanCoefficient_join A n theta forward ν a c b d v u s t hV]
      unfold bigCleanCoefficient
      ring
    grind
  grind

end

theorem sum_aux_split (f : P.Aux J → ℂ) :
    (∑ u : P.Aux J, f u) = ∑ v : SmallLabels P J, ∑ u : P.BigAux J, f (joinLabels v u) := by
  have h := Equiv.sum_comp (splitLabels P J).symm f
  rw [Fintype.sum_prod_type] at h
  exact h.symm

variable (A : Model F P J m) (n : ℕ) (theta : ℝ) (forward : Bool) (ν : Pattern P J F.ell m)
  (a c : SmallLabels P <| J + F.ell) (b d : P.BigLabels <| J + F.ell) (s t : PendingState P)
  (hV : ∀ g : P.SmallGroup, 0 < P.V g.val)
include hV

theorem rawCleanPattern_sum_split :
    (smallMarkMass P <| J + F.ell : ℂ) *
      (∑ u : P.Aux J, if rawEdgeValid A ν forward u
          (s.1, joinLabels a b, s.2) (t.1, joinLabels c d, t.2)
          <| emptyTransfer (s.1, joinLabels a b, s.2) then
        rawCleanCoefficient A n theta forward ν u
          (s.1, joinLabels a b, s.2) (t.1, joinLabels c d, t.2) else 0) =
      if smallCleanGate J F.ell a c s t then
        star (physicalSmallCoefficient F P J s.1) * physicalSmallCoefficient F P J t.1 *
          conditionedPatternEntry A n theta forward ν (smallArrayPrefix J F.ell a) b d s t
      else 0 := by
  rw [Finset.mul_sum, sum_aux_split]
  simp_rw [rawClean_summand_split A n theta forward ν a c b d _ _ s t fun g => hV g |>.le]
  by_cases hs : smallCleanGate J F.ell a c s t
  · simp only [ite_eq_left hs]
    rw [Finset.sum_comm]
    unfold conditionedPatternEntry
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    calc
      _ = (∑ v : SmallLabels P J, (smallAuxMass v : ℂ)) *
          (star (physicalSmallCoefficient F P J s.1) * physicalSmallCoefficient F P J t.1 *
            (if bigCleanGate A ν forward (smallArrayPrefix J F.ell a) b d u s t then
              bigCleanCoefficient A n theta forward ν (smallArrayPrefix J F.ell a) b d u else 0)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro v _
        ring
      _ = _ := by rw [show (∑ v : SmallLabels P J, (smallAuxMass v : ℂ)) = 1 by
        exact_mod_cast smallAuxMass_sum J fun g => hV g |>.ne', one_mul]
  · simp only [ite_eq_right hs, Finset.sum_const_zero]

theorem rawCleanKernel_coordinates :
    (smallMarkMass P <| J + F.ell : ℂ) *
      rawCleanKernel A n theta forward
        (s.1, joinLabels a b, s.2) (t.1, joinLabels c d, t.2) =
      if smallCleanGate J F.ell a c s t then
        star (physicalSmallCoefficient F P J s.1) * physicalSmallCoefficient F P J t.1 *
          conditionedKernel A n theta forward (smallArrayPrefix J F.ell a) (b, s) (d, t)
      else 0 := by
  unfold rawCleanKernel
  rw [Finset.mul_sum]
  simp_rw [rawCleanPattern_sum_split A n theta forward _ a c b d s t hV]
  by_cases hs : smallCleanGate J F.ell a c s t
  · simp only [ite_eq_left hs]
    rw [← Finset.mul_sum]
    rfl
  · simp only [ite_eq_right hs, Finset.sum_const_zero]

end

/-! The big dilation exponent gives a natural power of one fixed cyclic translation. -/

section
open Erdos821.Blueprint.Graph
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

abbrev PendingCycle (P : PrimeGroups) (B : ℕ) :=
  TranslationCycle <| pendingTranslationEquiv (P := P) B 1

variable (A : Model F P J m) (B : ℕ)

def dilationCycleStep (forward : Bool)
    (d : SmallLabels P J) : PendingCycle P B :=
  ((if forward then A.k else -A.k) * (prefixPrimeProduct J d : ℤ)) •
    cycleStep (pendingTranslationEquiv (P := P) B 1)

section
variable (ν : Pattern P J F.ell m) (forward : Bool) (d : SmallLabels P J)
  (a : P.BigLabels <| J + F.ell) (u : P.BigAux J)

def cycleDisplacement :
    PendingCycle P B :=
  ν.DBig a u • dilationCycleStep A B forward d

theorem cycleDisplacement_act :
    cycleAct (pendingTranslationEquiv (P := P) B 1)
      (cycleDisplacement A B ν forward d a u) = pendingTranslationEquiv B (bigStep A ν forward d a u) := by
  unfold cycleDisplacement dilationCycleStep
  rw [← natCast_zsmul, ← mul_zsmul, cycleAct_step_zsmul]
  rw [show (ν.DBig a u : ℤ) *
      ((if forward then A.k else -A.k) * (prefixPrimeProduct J d : ℤ)) =
      bigStep A ν forward d a u by unfold bigStep; ring]
  exact pendingTranslationEquiv_zpow B (bigStep A ν forward d a u) |>.symm

end

theorem cycleDisplacement_character
    [Fintype <| CutPendingState P B] (forward : Bool) (d : SmallLabels P J)
    (psi : AddChar (PendingCycle P B) ℂ) :
    ∃ theta : ℝ, ∀ (ν : Pattern P J F.ell m) (a : P.BigLabels <| J + F.ell) (u : P.BigAux J),
      psi (cycleDisplacement A B ν forward d a u) = phase (theta * (ν.DBig a u : ℝ)) := by
  obtain ⟨theta, ht⟩ := character_nsmul_phase psi <| dilationCycleStep A B forward d
  exact ⟨theta, fun ν a u => ht <| ν.DBig a u⟩

end

/-! Separate the two small and two big endpoint permutation averages. -/

open Erdos821.Blueprint.Graph Erdos821.S2Core
attribute [local instance] Classical.propDecidable

abbrev SmallPermutations (P : PrimeGroups) (M : ℕ) := P.SmallGroup → Equiv.Perm (Fin M)

section
variable {P : PrimeGroups} {M : ℕ} (s : SmallPermutations P M) (b : P.BigPermutations M)

def joinPermutations : P.Permutations M :=
  fun g => if hg : P.big g = true then b ⟨g, hg⟩ else s ⟨g, by cases h : P.big g <;> simp_all⟩

theorem joinPermutations_small (g : P.SmallGroup) : joinPermutations s b g.val = s g := by
  simp [joinPermutations, g.property]

theorem joinPermutations_big (g : P.BigGroup) : joinPermutations s b g.val = b g := by
  simp [joinPermutations, g.property]

end

section
variable (P : PrimeGroups) (M : ℕ)

def splitPermutations :
    P.Permutations M ≃ SmallPermutations P M × P.BigPermutations M where
  toFun p := (fun g => p g.val, fun g => p g.val)
  invFun p := joinPermutations p.1 p.2
  left_inv := by
    intro p
    funext g
    simp only [joinPermutations]
    split_ifs <;> rfl
  right_inv := by
    intro p
    apply Prod.ext
    · funext g
      exact joinPermutations_small p.1 p.2 g
    · funext g
      exact joinPermutations_big p.1 p.2 g

theorem permutations_card :
    Fintype.card (P.Permutations M) =
      Fintype.card (SmallPermutations P M) * Fintype.card (P.BigPermutations M) := by
  rw [Fintype.card_congr <| splitPermutations P M, Fintype.card_prod]

def smallSymmetryFactor : ℂ :=
  ((Fintype.card <| SmallPermutations P M : ℂ) ^ (2 : ℕ))⁻¹

def bigSymmetryFactor : ℂ :=
  ((Fintype.card <| P.BigPermutations M : ℂ) ^ (2 : ℕ))⁻¹

theorem edgeSymmetryFactor_split :
    (edgeSymmetryFactor P M : ℂ) = smallSymmetryFactor P M * bigSymmetryFactor P M := by
  unfold edgeSymmetryFactor smallSymmetryFactor bigSymmetryFactor
  rw [permutations_card]
  simp <;> ring

end

theorem sum_permutations_split {P : PrimeGroups} {M : ℕ} (f : P.Permutations M → ℂ) :
    (∑ p : P.Permutations M, f p) =
      ∑ s : SmallPermutations P M, ∑ b : P.BigPermutations M, f (joinPermutations s b) := by
  have h := Equiv.sum_comp (splitPermutations P M).symm f
  rw [Fintype.sum_prod_type] at h
  exact h.symm

end Erdos821.P3Clean
