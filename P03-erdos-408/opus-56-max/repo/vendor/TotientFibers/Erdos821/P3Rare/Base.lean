module

public import Erdos821.S2.EdgeTasks
public import Erdos821.S2.CountableSchur
public import Erdos821.S2.MemoryIndices
public import Erdos821.S2.PhysicalCompatibility
public import Erdos821.Leaves
public import Erdos821.P3Edge.RowBound
public import Erdos821.P3Edge.ColumnBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public noncomputable section

open Filter

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Rare

open Erdos821.Blueprint.Graph Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

section
variable (A : Model F P J m) (r : MemoryParameters F) (n : ℕ) (theta : ℝ) (i : Fin n) (v : Fin A.patternCount) (u : P.Aux J)

/-- Raw absolute row cost after fixing both endpoint permutations, a pattern,
and an auxiliary tuple, before the endpoint symmetry average. -/
def fixedContextRowCost
    (s) (π τ)
    (S)  :=
  ∑ tr : TransferChoice s, ∑ t ∈ S,
    if edgeChoiceValid A .all i s t (π, τ, v, u, tr) then
      ‖edgeChoiceCoefficient A n r.rho theta i s t (π, τ, v, u, tr)‖ *
        P.memoryWeight r.v t
    else 0

def fixedContextColumnCost
    (t) (π τ)
    (S)  :=
  ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
    ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
      ∑ s ∈ S, Erdos821.P3Edge.colSourceMapSum F r n theta i A t π τ v u B A_retr s

/-- The local row estimate from the absolute-edge proof remains valid for a
fixed pair of endpoint permutations, pattern, and auxiliary tuple. -/
theorem fixedContextRowCost_le (s)
    (π τ) (S)
    (hVlo : ∀ g, F.vMin ≤ P.V g)
    (hVpos : ∀ g, 0 < P.V g)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (htiltedSum : ∀ g : P.BigGroup, ∑ p : P.Prime g.val,
      tiltedMu F P n g.val p ≤ 2)
    (Cprom Csmall0)
    (hCprom : ∀ Z' a, a ≤ F.ell + m →
      Z' ^ a * r.rho ^ (Z' - a) ≤ Cprom)
    (hCsmall0 : ∀ Y, F.ell ≤ Y →
      Y ^ F.ell * F.q ^ (((Y - F.ell : ℕ) : ℝ) / 2) ≤ Csmall0) :
    fixedContextRowCost A r n theta i v u s π τ S ≤
      Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u * P.memoryWeight r.v s *
        (Erdos821.P3Edge.bigGroupConst F r m Cprom ^ Fintype.card P.BigGroup *
          max 1 (max 1 (F.vMin⁻¹ ^ (F.ell + m)) * Csmall0) ^
            Fintype.card P.SmallGroup) := by
  classical
  let ss := permuteActive π s
  let delta := edgeDelta A (A.pattern v) (edgeForward i) ss.2.1 u
  let labelCost (tr : TransferChoice ss) : ℝ :=
    ∑ b : P.Labels (J + F.ell),
      (∏ g : P.BigGroup,
        if Erdos821.P3Edge.bigGroupValid (A.pattern v) delta g
            (ss.2.1 g.val) (ss.2.2 g) (tr.1 g) (tr.2.1 g) (tr.2.2 g) (b g.val) then
          Erdos821.P3Edge.bigGroupWeight F r n (A.pattern v) delta g
            (ss.2.1 g.val) (ss.2.2 g) (tr.1 g) (tr.2.1 g) (tr.2.2 g) (b g.val)
        else 0) *
      ∏ g : P.SmallGroup,
        if b g.val ∈ Erdos821.P3Edge.smallPrefixFibre J F.ell
            (translateSmallResidues delta ss.1 g)
            (fun j => ss.2.1 g.val (Fin.castAdd F.ell j)) then
          Erdos821.P3Edge.smallGroupWeight F J g
            (translateSmallResidues delta ss.1 g)
        else 0
  let labelCostS (tr : TransferChoice s) : ℝ :=
    ∑ b : P.Labels (J + F.ell),
      (∏ g : P.BigGroup,
        if Erdos821.P3Edge.bigGroupValid (A.pattern v) delta g
            (ss.2.1 g.val) (s.2.2 g) (tr.1 g) (tr.2.1 g) (tr.2.2 g) (b g.val) then
          Erdos821.P3Edge.bigGroupWeight F r n (A.pattern v) delta g
            (ss.2.1 g.val) (s.2.2 g) (tr.1 g) (tr.2.1 g) (tr.2.2 g) (b g.val)
        else 0) *
      ∏ g : P.SmallGroup,
        if b g.val ∈ Erdos821.P3Edge.smallPrefixFibre J F.ell
            (translateSmallResidues delta s.1 g)
            (fun j => ss.2.1 g.val (Fin.castAdd F.ell j)) then
          Erdos821.P3Edge.smallGroupWeight F J g
            (translateSmallResidues delta s.1 g)
        else 0
  let pref : ℝ := Erdos821.P3Edge.patternSup A v *
    (A.pattern v).auxMass u * P.memoryWeight r.v s
  have hTransfer := Erdos821.P3Edge.sum_transfer_labels_le F r n Cprom Csmall0
    hCprom hCsmall0 hVlo htilted htiltedSum (A.pattern v) delta ss
  have hcostEq (tr : TransferChoice s) : labelCost tr = labelCostS tr := by
    simp [labelCost, labelCostS, ss, permuteActive]
  have hTarget (tr : TransferChoice ss) :
      (∑ t ∈ S,
        if edgeChoiceValid A .all i s t (π, τ, v, u, tr) then
          ‖edgeChoiceCoefficient A n r.rho theta i s t (π, τ, v, u, tr)‖ *
            P.memoryWeight r.v t else 0) ≤ pref * labelCost tr := by
    have h := Erdos821.P3Edge.sum_target_for_choice_le r n theta i A s
      (π, τ, v, u, tr) S hVpos htilted
    calc
      _ ≤ _ := by omega
      _ = _ := by rw [hcostEq tr]
  have haux : 0 ≤ (A.pattern v).auxMass u := by
    unfold Pattern.auxMass
    apply Finset.prod_nonneg
    intro g hg
    apply Finset.prod_nonneg
    intro j hj
    exact (Erdos821.P3Edge.mu_pos_of_V_pos g (hVpos g) (u g j)).le
  calc
    _ = ∑ tr : TransferChoice s, ∑ t ∈ S,
        if edgeChoiceValid A .all i s t (π, τ, v, u, tr) then
            ‖edgeChoiceCoefficient A n r.rho theta i s t (π, τ, v, u, tr)‖ *
            P.memoryWeight r.v t else 0 := rfl
    _ ≤ ∑ tr : TransferChoice ss, pref * labelCost tr :=
      Finset.sum_le_sum (fun tr _ => hTarget tr)
    _ = _ :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (show ∑ tr : TransferChoice ss, labelCost tr ≤ Erdos821.P3Edge.bigGroupConst F r m Cprom ^ Fintype.card P.BigGroup * max 1 (max 1 (F.vMin⁻¹ ^ (F.ell + m)) * Csmall0) ^ Fintype.card P.SmallGroup by omega) (by
        exact mul_nonneg (mul_nonneg
          (Erdos821.P3Edge.patternSup_nonneg A v) haux)
          (Erdos821.P3Edge.memoryWeight_pos r s).le)

/-- Fixed-permutation column bound from the reversed retrieval factorization. -/
theorem fixedContextColumnCost_le
    (t) (π τ)
    (S)
    (hVlo : ∀ g, F.vMin ≤ P.V g)
    (hVhi : ∀ g, P.V g ≤ F.vMax)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (htiltedSum : ∀ g : P.BigGroup, ∑ p : P.Prime g.val,
      tiltedMu F P n g.val p ≤ 2)
    (Cprom Csmall0)
    (hCprom : ∀ Z' a, a ≤ F.ell + m →
      Z' ^ a * r.rho ^ (Z' - a) ≤ Cprom)
    (hCsmall0 : ∀ Y, F.ell ≤ Y →
      Y ^ F.ell * F.q ^ (((Y - F.ell : ℕ) : ℝ) / 2) ≤ Csmall0) :
    fixedContextColumnCost A r n theta i v u t π τ S ≤
      Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u *
        P.memoryMass F J n t * P.memoryWeight r.v t *
        (Erdos821.P3Edge.colRevConst F m ^ Fintype.card P.BigGroup *
          Erdos821.P3Edge.bigGroupConst F r m Cprom ^ Fintype.card P.BigGroup *
          max 1 (max 1 (F.vMin⁻¹ ^ (F.ell + m)) * Csmall0) ^
            Fintype.card P.SmallGroup) := by
  classical
  let MW : ℝ := P.memoryMass F J n t * P.memoryWeight r.v t *
    Erdos821.P3Edge.colRevConst F m ^ Fintype.card P.BigGroup
  let smallC : ℝ :=
    max 1 (max 1 (F.vMin⁻¹ ^ (F.ell + m)) * Csmall0) ^ Fintype.card P.SmallGroup
  let bigC : ℝ := Erdos821.P3Edge.bigGroupConst F r m Cprom ^
    Fintype.card P.BigGroup
  let pref : ℝ := Erdos821.P3Edge.patternSup A v *
    (A.pattern v).auxMass u * MW
  have hVpos := fun g =>
    lt_of_lt_of_le F.vMin_pos (hVlo g)
  have hPref : 0 ≤ pref := mul_nonneg (mul_nonneg
      (Erdos821.P3Edge.patternSup_nonneg A v) (by
          unfold Pattern.auxMass
          apply Finset.prod_nonneg
          intro g hg
          apply Finset.prod_nonneg
          intro j hj
          exact (Erdos821.P3Edge.mu_pos_of_V_pos g (hVpos g) (u g j)).le)) (by
          exact mul_nonneg
            (mul_nonneg
              (Erdos821.P3Edge.memoryMass_nonneg F J n hVpos htilted t)
              (Erdos821.P3Edge.memoryWeight_pos r t).le)
            (pow_nonneg (Erdos821.P3Edge.colRevConst_pos F m).le _))
  have hLabels := Erdos821.P3Edge.sum_colLabelTerm_le F r n Cprom Csmall0
    hCprom hCsmall0 hVlo htilted htiltedSum (A.pattern v)
    (-edgeDelta A (A.pattern v) (edgeForward i) (permuteActive τ t).2.1 u)
    (permuteActive τ t)
  have hBA : fixedContextColumnCost A r n theta i v u t π τ S ≤ pref * (bigC * smallC) := by
    unfold fixedContextColumnCost
    calc
      _ ≤ ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
          ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
            Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u * MW *
              ∑ a : P.Labels (J + F.ell),
                Erdos821.P3Edge.colLabelTerm F r n (A.pattern v)
                  (-edgeDelta A (A.pattern v) (edgeForward i) (permuteActive τ t).2.1 u)
                  (permuteActive τ t) A_retr B a := by
            apply Finset.sum_le_sum
            intro B hB
            apply Finset.sum_le_sum
            intro A_retr hA
            have h := Erdos821.P3Edge.sum_source_colSourceMapSum_le F r n theta i A
              hVlo hVhi htilted π τ v u B A_retr t S
            linarith
      _ = pref *
          ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
            ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
              ∑ a : P.Labels (J + F.ell),
                Erdos821.P3Edge.colLabelTerm F r n (A.pattern v)
                  (-edgeDelta A (A.pattern v) (edgeForward i) (permuteActive τ t).2.1 u)
                  (permuteActive τ t) A_retr B a := by
            change ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                  pref * ∑ a : P.Labels (J + F.ell),
                    Erdos821.P3Edge.colLabelTerm F r n (A.pattern v)
                      (-edgeDelta A (A.pattern v) (edgeForward i) (permuteActive τ t).2.1 u)
                      (permuteActive τ t) A_retr B a = _
            calc
              _ = ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                    pref * ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                      ∑ a : P.Labels (J + F.ell),
                        Erdos821.P3Edge.colLabelTerm F r n (A.pattern v)
                          (-edgeDelta A (A.pattern v) (edgeForward i) (permuteActive τ t).2.1 u)
                          (permuteActive τ t) A_retr B a := by
                      apply Finset.sum_congr rfl
                      intro B hB
                      rw [← Finset.mul_sum]
              _ = pref *
                    ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                      ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                        ∑ a : P.Labels (J + F.ell),
                          Erdos821.P3Edge.colLabelTerm F r n (A.pattern v)
                            (-edgeDelta A (A.pattern v) (edgeForward i) (permuteActive τ t).2.1 u)
                            (permuteActive τ t) A_retr B a := by
                      rw [← Finset.mul_sum]
              _ = _ := rfl
      _ ≤ pref * (bigC * smallC) := by
          nlinarith
  linarith

end

section
variable {α : Type*} [DecidableEq α] (p : α → ℕ) (hp : ∀ a, Nat.Prime (p a)) (hinj : Function.Injective p)
include hp hinj

/-- A product of distinct primes records its selected index set. -/
theorem primeProduct_factorization_at
    (S : Finset α) (a) :
    (S.prod p).factorization (p a) = if a ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod (fun i hi => (hp i).ne_zero)]
  simp_rw [(hp _).factorization]
  simp [Finsupp.single_apply, hinj.eq_iff]

/-- Prime-product equality forces equality of the selected sets. -/
theorem primeProduct_injective
    {S T : Finset α} (h : S.prod p = T.prod p) : S = T := by
  grind [primeProduct_factorization_at]

end

abbrev SmallSlot (P : PrimeGroups) (M) := Σ _ : P.SmallGroup, Fin M

section
variable {P : PrimeGroups} {M : ℕ}

def smallSlotPrime (a : P.Labels M)
    (z : SmallSlot P M)  := (a z.1.val z.2).val

def omittedSlots
    (O : P.SmallGroup → Finset (Fin M)) : Finset (SmallSlot P M) :=
  Finset.sigma Finset.univ O

def omittedPrimeProduct (a)
    (O : P.SmallGroup → Finset (Fin M))  :=
  (omittedSlots O).prod (smallSlotPrime a)

/-- The product of omitted small labels uniquely determines every omitted slot. -/
theorem omittedPrimeProduct_injective
    (y : P.SmallResidues) (a : P.Labels M) (hphys : P.smallPhysical y a)
    {O O' : P.SmallGroup → Finset (Fin M)}
    (hprod : omittedPrimeProduct a O = omittedPrimeProduct a O') : O = O' := by
  classical
  funext g
  apply Finset.ext
  intro i
  simpa [omittedSlots, Finset.mem_sigma] using congrArg (fun S => ⟨g, i⟩ ∈ S) (primeProduct_injective (smallSlotPrime a)
            (fun z => P.prime z.1.val (a z.1.val z.2).val (a z.1.val z.2).property)
            (by
                classical
                intro z w h
                rcases z with ⟨g, i⟩
                rcases w with ⟨hgroup, j⟩
                have hval : (a g.val i).val = (a hgroup.val j).val := by
                  simpa [smallSlotPrime] using h
                have hgroups : g.val = hgroup.val := by
                  by_contra hne
                  have hd := Finset.disjoint_left.mp (P.disjoint g.val hgroup.val hne)
                  grind
                have hg : g = hgroup := Subtype.ext hgroups
                subst hgroup
                have hidx : i = j := (hphys g).1 (Subtype.ext hval)
                subst j
                rfl) hprod)

end

abbrev OmissionChoices (P : PrimeGroups) (M ell) :=
  ∀ _ : P.SmallGroup, {S : Finset (Fin M) // S.card = ell}

/-- The number of independent omitted ell-subsets in the small groups. -/
theorem omissionChoices_card (P) (M ell) :
    Fintype.card (OmissionChoices P M ell) =
      Nat.choose M ell ^ P.smallGroups.card := by
  classical
  simp [OmissionChoices, Fintype.card_pi, Fintype.card_finset_len, show Fintype.card P.SmallGroup = P.smallGroups.card by
      simpa [PrimeGroups.SmallGroup, PrimeGroups.smallGroups] using
        Fintype.card_subtype (fun g => P.big g = false)]

section
variable (J ell : ℕ)

def omissionTail : Finset (Fin (J + ell)) :=
  Finset.univ.image (Fin.natAdd J)

theorem omissionTail_card : (omissionTail J ell).card = ell := by
  classical
  rw [omissionTail, Finset.card_image_of_injective _ (by
      intro i j hij
      grind)]
  simp

end

section
variable {J ell : ℕ} (π : Equiv.Perm (Fin (J + ell)))

def omissionSlotsFromPerm  := (omissionTail J ell).image π

theorem omissionSlotsFromPerm_card : (omissionSlotsFromPerm π).card = ell := by
  classical
  rw [omissionSlotsFromPerm, Finset.card_image_of_injective _ π.injective,
    omissionTail_card]

end

section
variable {α : Type*} [Fintype α] [DecidableEq α] (S T : Finset α) (h : S.card = T.card)

/-- Extend an equivalence between equal-size finite subsets to a permutation. -/
noncomputable def permMapFinset  :=
  (S.equivOfCardEq h).extendSubtype

theorem permMapFinset_image : S.image (permMapFinset S T h) = T := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    exact Equiv.extendSubtype_mem (S.equivOfCardEq h) y hy
  · rw [Finset.card_image_of_injective _ (permMapFinset S T h).injective, h]

end

def omissionOfPerm (P) (J ell)
    (π : P.Permutations (J + ell)) : OmissionChoices P (J + ell) ell :=
  fun g => ⟨omissionSlotsFromPerm (π g.val), omissionSlotsFromPerm_card (π g.val)⟩

abbrev OmissionAssignmentFiber (P) (J ell)
    (O) :=
  {π : P.Permutations (J + ell) // omissionOfPerm P J ell π = O}

/-- Permutations on the small groups alone. -/
abbrev SmallPermutations (P : PrimeGroups) (M) :=
  P.SmallGroup → Equiv.Perm (Fin M)

def omissionOfSmallPerm (P) (J ell)
    (π : SmallPermutations P (J + ell)) : OmissionChoices P (J + ell) ell :=
  fun g => ⟨omissionSlotsFromPerm (π g), omissionSlotsFromPerm_card (π g)⟩

abbrev OmissionSmallFiber (P) (J ell)
    (O) :=
  {π : SmallPermutations P (J + ell) // omissionOfSmallPerm P J ell π = O}

section
variable (P : PrimeGroups)

section
variable (J ell : ℕ) (O O' : OmissionChoices P (J + ell) ell)

noncomputable def omissionAlignment : P.Permutations (J + ell) := by
  classical
  exact fun g => if hg : P.big g = false then
    permMapFinset (O ⟨g, hg⟩).val (O' ⟨g, hg⟩).val (by
      grind)
    else Equiv.refl _

section
variable (g : P.SmallGroup)

theorem omissionAlignment_map :
    (O g).val.image (omissionAlignment P J ell O O' g.val) = (O' g).val := by
  classical
  unfold omissionAlignment
  grind [permMapFinset_image]

theorem omissionAlignment_symm_map :
    (O' g).val.image (omissionAlignment P J ell O O' g.val).symm = (O g).val := by
  rw [← omissionAlignment_map P J ell O O' g, Finset.image_image]
  simp

end

/-- The small-group permutation fibers over omissions all have the same size. -/
noncomputable def omissionSmallFiberEquiv :
    OmissionSmallFiber P J ell O ≃ OmissionSmallFiber P J ell O' := by
  classical
  let σ : SmallPermutations P (J + ell) :=
    fun g => omissionAlignment P J ell O O' g.val
  let σi : SmallPermutations P (J + ell) := fun g => (σ g).symm
  refine
    { toFun := fun π => ⟨fun g => (π.1 g).trans (σ g), ?_⟩
      invFun := fun π => ⟨fun g => (π.1 g).trans (σi g), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · funext g
    apply Subtype.ext
    have hπ : (omissionTail J ell).image (π.1 g) = (O g).val := by
      simpa [omissionOfSmallPerm, omissionSlotsFromPerm] using
        congrArg (fun Q : OmissionChoices P (J + ell) ell => (Q g).val) π.2
    have himage :
        (omissionTail J ell).image ((π.1 g).trans (σ g)) =
          ((omissionTail J ell).image (π.1 g)).image (σ g) := by
      ext x
      simp
    calc
      _ = ((omissionTail J ell).image (π.1 g)).image (σ g) := himage
      _ = (O g).val.image (σ g) := by grind
      _ = (O' g).val := omissionAlignment_map P J ell O O' g
  · funext g
    apply Subtype.ext
    have hπ : (omissionTail J ell).image (π.1 g) = (O' g).val := by
      simpa [omissionOfSmallPerm, omissionSlotsFromPerm] using
        congrArg (fun Q : OmissionChoices P (J + ell) ell => (Q g).val) π.2
    have himage :
        (omissionTail J ell).image ((π.1 g).trans (σi g)) =
          ((omissionTail J ell).image (π.1 g)).image (σi g) := by
      ext x
      simp
    calc
      _ = ((omissionTail J ell).image (π.1 g)).image (σi g) := himage
      _ = (O' g).val.image (σi g) := by grind
      _ = (O g).val := omissionAlignment_symm_map P J ell O O' g
  · intro π
    apply Subtype.ext
    grind
  · intro π
    apply Subtype.ext
    grind

end

theorem smallFlag_of_not_big (g : P.Group)
    (h : ¬ P.big g = true) : P.big g = false := by
  grind

def combinePermutations {M }
    (πB : P.BigPermutations M) (πS : SmallPermutations P M) : P.Permutations M :=
  fun g => if hb : P.big g = true then πB ⟨g, hb⟩
    else πS ⟨g, smallFlag_of_not_big P g hb⟩

/-- A full omission fiber is the product of arbitrary big permutations and
the corresponding small-only fiber. -/
noncomputable def omissionAssignmentFiberSplitEquiv (J ell : ℕ)
    (O : OmissionChoices P (J + ell) ell) :
    OmissionAssignmentFiber P J ell O ≃
      P.BigPermutations (J + ell) × OmissionSmallFiber P J ell O where
  toFun π :=
    (fun g => π.1 g.val,
      ⟨fun g => π.1 g.val, by
        change omissionOfPerm P J ell π.1 = O
        exact π.2⟩)
  invFun z :=
    ⟨combinePermutations P z.1 z.2.1, by
      funext g
      apply Subtype.ext
      have hz := congrArg (fun Q : OmissionChoices P (J + ell) ell => (Q g).val) z.2.2
      simpa [omissionOfPerm, omissionOfSmallPerm, combinePermutations, g.property]
        using hz⟩
  left_inv := by
    intro π
    apply Subtype.ext
    funext g
    by_cases hb : P.big g = true
    · simp [combinePermutations, hb]
    · have hs := smallFlag_of_not_big P g hb
      simp [combinePermutations, hb]
  right_inv := by
    rintro ⟨πB, πS⟩
    apply Prod.ext
    · funext g
      simp [combinePermutations, g.property]
    · apply Subtype.ext
      funext g
      simp [combinePermutations, g.property]

end

def postcomposeFamily {P : PrimeGroups} {M }
    (σ π : P.Permutations M) : P.Permutations M := fun g => (π g).trans (σ g)

section
variable (P : PrimeGroups) (J ell : ℕ)

/-- All full group-permutation fibers above omission configurations are equipotent. -/
noncomputable def omissionAssignmentFiberEquiv
    (O O' : OmissionChoices P (J + ell) ell) :
    OmissionAssignmentFiber P J ell O ≃ OmissionAssignmentFiber P J ell O' := by
  classical
  let σ := omissionAlignment P J ell O O'
  let σi : P.Permutations (J + ell) := fun g => (σ g).symm
  refine
    { toFun := fun π => ⟨postcomposeFamily σ π.1, ?_⟩
      invFun := fun π => ⟨postcomposeFamily σi π.1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · funext g
    apply Subtype.ext
    have hπ : (omissionTail J ell).image (π.1 g.val) = (O g).val := by
      simpa [omissionOfPerm, omissionSlotsFromPerm] using
        congrArg (fun Q : OmissionChoices P (J + ell) ell => (Q g).val) π.2
    have himage :
        (omissionTail J ell).image ((π.1 g.val).trans (σ g.val)) =
          ((omissionTail J ell).image (π.1 g.val)).image (σ g.val) := by
      ext x
      simp
    calc
      _ = ((omissionTail J ell).image (π.1 g.val)).image (σ g.val) := himage
      _ = (O g).val.image (σ g.val) := by grind
      _ = (O' g).val := omissionAlignment_map P J ell O O' g
  · funext g
    apply Subtype.ext
    have hπ : (omissionTail J ell).image (π.1 g.val) = (O' g).val := by
      simpa [omissionOfPerm, omissionSlotsFromPerm] using
        congrArg (fun Q : OmissionChoices P (J + ell) ell => (Q g).val) π.2
    have himage :
        (omissionTail J ell).image ((π.1 g.val).trans (σi g.val)) =
          ((omissionTail J ell).image (π.1 g.val)).image (σi g.val) := by
      ext x
      simp
    calc
      _ = ((omissionTail J ell).image (π.1 g.val)).image (σi g.val) := himage
      _ = (O' g).val.image (σi g.val) := by grind
      _ = (O g).val := omissionAlignment_symm_map P J ell O O' g
  · intro π
    apply Subtype.ext
    funext g
    ext i
    simp [postcomposeFamily, σi]
  · intro π
    apply Subtype.ext
    funext g
    ext i
    simp [postcomposeFamily, σi]

noncomputable def omissionFiberSigmaEquiv :
    (Σ O : OmissionChoices P (J + ell) ell, OmissionAssignmentFiber P J ell O) ≃
      P.Permutations (J + ell) where
  toFun x := x.2.1
  invFun π := ⟨omissionOfPerm P J ell π, ⟨π, rfl⟩⟩
  left_inv := by
    rintro ⟨O, ⟨π, hπ⟩⟩
    grind
  right_inv := by
    intro π
    rfl

section
variable (O : OmissionChoices P (J + ell) ell) (πB : P.BigPermutations (J + ell)) (f : P.Permutations (J + ell) → P.Permutations (J + ell) → ℝ) (C : ℝ)

/-- A per-permutation-pair row cost bound survives conditioning on the small
omission fiber with one big source permutation fixed. -/
theorem omissionSmallFiberAverage_le
    (hterm : ∀ πS : OmissionSmallFiber P J ell O,
      ∀ τ : P.Permutations (J + ell),
        f (combinePermutations P πB πS.1) τ ≤ C) :
    Fintype.card (OmissionChoices P (J + ell) ell) *
        edgeSymmetryFactor P (J + ell) *
        ∑ πS : OmissionSmallFiber P J ell O,
          ∑ τ : P.Permutations (J + ell),
            f (combinePermutations P πB πS.1) τ ≤
      C / Fintype.card (P.BigPermutations (J + ell)) := by
  classical
  let K : ℝ := Fintype.card (P.Permutations (J + ell))
  let Fsmall : ℝ := Fintype.card (OmissionSmallFiber P J ell O)
  have hinner (πS : OmissionSmallFiber P J ell O) :
      ∑ τ : P.Permutations (J + ell),
          f (combinePermutations P πB πS.1) τ ≤ K * C := by
    calc
      _ ≤ _ :=
        Finset.sum_le_sum (fun τ _ => hterm πS τ)
      _ = _ := by
        simp [K, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcancel := show (Fintype.card (OmissionChoices P (J + ell) ell) : ℝ) * edgeSymmetryFactor P (J + ell) * (Fintype.card (P.Permutations (J + ell)) : ℝ) * (Fintype.card (OmissionSmallFiber P J ell O) : ℝ) = (Fintype.card (P.BigPermutations (J + ell)) : ℝ)⁻¹ by
      classical
      let O₀ := omissionOfPerm P J ell (fun _ => Equiv.refl _)
      have hfiber : Fintype.card (OmissionAssignmentFiber P J ell O) =
          Fintype.card (P.BigPermutations (J + ell)) *
            Fintype.card (OmissionSmallFiber P J ell O) := by
        have h := Fintype.card_congr (omissionAssignmentFiberSplitEquiv P J ell O)
        simpa [Fintype.card_prod] using h
      have hfiber_eq : Fintype.card (OmissionAssignmentFiber P J ell O) =
          Fintype.card (OmissionAssignmentFiber P J ell O₀) :=
        Fintype.card_congr (omissionAssignmentFiberEquiv P J ell O O₀)
      have htotal0 := by
          classical
          let O₀ := omissionOfPerm P J ell (fun _ => Equiv.refl _)
          have hfib (O : OmissionChoices P (J + ell) ell) :
              Fintype.card (OmissionAssignmentFiber P J ell O) =
                Fintype.card (OmissionAssignmentFiber P J ell O₀) :=
            Fintype.card_congr (omissionAssignmentFiberEquiv P J ell O O₀)
          have hcard := Fintype.card_congr (omissionFiberSigmaEquiv P J ell)
          rw [Fintype.card_sigma] at hcard
          calc
            Fintype.card (P.Permutations (J + ell)) =
                ∑ O : OmissionChoices P (J + ell) ell,
                  Fintype.card (OmissionAssignmentFiber P J ell O) := hcard.symm
            _ = Fintype.card (OmissionChoices P (J + ell) ell) *
                Fintype.card (OmissionAssignmentFiber P J ell O₀) := by
              rw [show ∑ O : OmissionChoices P (J + ell) ell,
                  Fintype.card (OmissionAssignmentFiber P J ell O) =
                ∑ O : OmissionChoices P (J + ell) ell,
                  Fintype.card (OmissionAssignmentFiber P J ell O₀) by
                    apply Finset.sum_congr rfl
                    intro O hO
                    exact hfib O]
              simp
            _ = _ := by rfl
      have htotal : Fintype.card (P.Permutations (J + ell)) =
          Fintype.card (OmissionChoices P (J + ell) ell) *
            Fintype.card (OmissionAssignmentFiber P J ell O) := by
        calc
          _ = Fintype.card (OmissionChoices P (J + ell) ell) *
              Fintype.card (OmissionAssignmentFiber P J ell O₀) := by
                omega
          _ = _ := by grind
      have hNat : Fintype.card (P.Permutations (J + ell)) =
          Fintype.card (OmissionChoices P (J + ell) ell) *
            (Fintype.card (P.BigPermutations (J + ell)) *
              Fintype.card (OmissionSmallFiber P J ell O)) := by
        grind
      have hreal : (Fintype.card (P.Permutations (J + ell)) : ℝ) =
          Fintype.card (OmissionChoices P (J + ell) ell) *
            (Fintype.card (P.BigPermutations (J + ell)) *
              Fintype.card (OmissionSmallFiber P J ell O)) := by
        exact_mod_cast hNat
      have hchoices_pos : 0 < Fintype.card (OmissionChoices P (J + ell) ell) := by
        have hne : Nonempty (OmissionChoices P (J + ell) ell) :=
          ⟨fun _ => ⟨omissionTail J ell, omissionTail_card J ell⟩⟩
        positivity
      unfold edgeSymmetryFactor
      rw [hreal]
      field_simp [ne_of_gt hchoices_pos, ne_of_gt (show 0 < Fintype.card (P.BigPermutations (J + ell)) by positivity),
        ne_of_gt (show 0 < Fintype.card (OmissionSmallFiber P J ell O) by
            let O₁ := omissionOfSmallPerm P J ell (fun _ => Equiv.refl _)
            have hne : Nonempty (OmissionSmallFiber P J ell O) :=
              ⟨omissionSmallFiberEquiv P J ell O₁ O (Classical.choice (⟨⟨fun _ => Equiv.refl _, rfl⟩⟩))⟩
            positivity), ne_of_gt (show 0 < Fintype.card (P.Permutations (J + ell)) by positivity)]
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (show ∑ πS : OmissionSmallFiber P J ell O, ∑ τ : P.Permutations (J + ell), f (combinePermutations P πB πS.1) τ ≤ Fsmall * (K * C) by
          calc
            _ ≤ _ :=
              Finset.sum_le_sum (fun πS _ => hinner πS)
            _ = _ := by
              simp [Fsmall, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]) (mul_nonneg (Nat.cast_nonneg _) (edgeSymmetryFactor_nonneg P _))
    _ = (Fintype.card (OmissionChoices P (J + ell) ell) : ℝ) *
          edgeSymmetryFactor P (J + ell) * K * Fsmall * C := by ring
    _ = (Fintype.card (P.BigPermutations (J + ell)) : ℝ)⁻¹ * C := by
      grind
    _ = C / (Fintype.card (P.BigPermutations (J + ell)) : ℝ) := by
      ring

/-- The same fiber normalization applies when the conditioned small omission
permutation is at the target endpoint. -/
theorem omissionSmallFiberTargetAverage_le
    (hterm : ∀ πS : OmissionSmallFiber P J ell O,
      ∀ π : P.Permutations (J + ell),
        f π (combinePermutations P πB πS.1) ≤ C) :
    Fintype.card (OmissionChoices P (J + ell) ell) *
        edgeSymmetryFactor P (J + ell) *
        ∑ π : P.Permutations (J + ell),
          ∑ τS : OmissionSmallFiber P J ell O,
            f π (combinePermutations P πB τS.1) ≤
      C / Fintype.card (P.BigPermutations (J + ell)) := by
  classical
  let g : P.Permutations (J + ell) → P.Permutations (J + ell) → ℝ :=
    fun τ π => f π τ
  have h := omissionSmallFiberAverage_le P J ell O πB g C (by
    intro πS τ
    grind)
  calc
    _ = _ := by
      rw [Finset.sum_comm]
    _ ≤ _ := by
      omega

end

end

theorem omissionChoices_card_eq_number (F) (P) (J) :
    Fintype.card (OmissionChoices P (J + F.ell) F.ell) = omissionNumber F P J := by
  rw [omissionChoices_card, omissionNumber]

section
variable {P : PrimeGroups} {M ell : ℕ} (a : P.Labels M) (O : OmissionChoices P M ell)

def omittedChoiceProduct  :=
  omittedPrimeProduct a (fun g => (O g).val)

def omittedChoiceProductReal : ℝ :=
  ∏ g : P.SmallGroup, ∏ i ∈ (O g).val, (a g.val i).val

theorem omittedChoiceProduct_unfold :
    omittedChoiceProduct a O =
      ∏ g : P.SmallGroup, ∏ i ∈ (O g).val, (a g.val i).val := by
  classical
  unfold omittedChoiceProduct omittedPrimeProduct omittedSlots
  rw [Finset.prod_sigma]
  rfl

theorem omittedChoiceProductReal_eq_cast :
    omittedChoiceProductReal a O = omittedChoiceProduct a O := by
  rw [omittedChoiceProduct_unfold]
  simp [omittedChoiceProductReal, Nat.cast_prod]

end

theorem real_exp_nat_pow (x) (n : ℕ) :
    Real.exp x ^ n = Real.exp (x * (n : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih, ← Real.exp_add, Nat.cast_succ]
      ring_nf

theorem const_log_mul_rpow_lt {C alpha beta : ℝ} (hC : 0 < C) (hαβ : alpha < beta) :
    ∀ᶠ y : ℝ in atTop, C * Real.log y * y ^ alpha < y ^ beta := by
  let delta : ℝ := (beta - alpha) / 2
  have hdelta : 0 < delta := by positivity
  have hlarge := (tendsto_rpow_atTop hdelta).eventually_gt_atTop (C / delta)
  filter_upwards [hlarge, eventually_gt_atTop 0] with y hlarge hy
  have hlog : delta * Real.log y ≤ y ^ delta := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy delta)
    rw [Real.log_rpow hy] at h
    linarith
  have hCdelta : 0 < C / delta := div_pos hC hdelta
  calc
    _ < _ :=
      mul_lt_mul_of_pos_right (show C * Real.log y < y ^ (beta - alpha) by
          calc
            _ ≤ _ := by
                calc
                  _ = C / delta * (delta * Real.log y) := by
                    grind
                  _ ≤ _ := mul_le_mul_of_nonneg_left hlog hCdelta.le
            _ < _ := mul_lt_mul_of_pos_right hlarge (Real.rpow_pos_of_pos hy delta)
            _ = _ := by
              calc
                _ = _ := (Real.rpow_add hy delta delta).symm
                _ = _ := by
                  grind) (Real.rpow_pos_of_pos hy alpha)
    _ = _ := by
      calc
        _ = _ := (Real.rpow_add hy (beta - alpha) alpha).symm
        _ = _ := by simp

theorem not_dvd_bigPrime_of_small_k {x } (C₂ : ℝ) {p : ℕ} (k : ℤ)
    (hk0 : k ≠ 0) (hK : (|k| : ℝ) ≤ L x ^ C₂)
    (hlarge : L x ^ C₂ < (p : ℝ)) : ¬ (p : ℤ) ∣ k := by
  have hAbsCast : k.natAbs = (|k| : ℝ) := by
    simp
  have hlt : k.natAbs < p := (by exact_mod_cast show k.natAbs < (p : ℝ) by linarith)
  intro hdiv
  have hle := Int.natAbs_le_of_dvd_ne_zero hdiv hk0
  grind

/-- The source k-size condition rules out a big prime dividing k. -/
theorem bigPrime_not_dvd_k_of_bound {x C₂ : ℝ}
    (P : PrimeGroups) (g : P.BigGroup)
    (p : P.Prime g.val) (k : ℤ) (hk : 0 < |k|)
    (hK : (|k| : ℝ) ≤ L x ^ C₂)
    (hlarge : L x ^ C₂ < (p.val : ℝ)) : ¬ (p.val : ℤ) ∣ k := by
  grind [not_dvd_bigPrime_of_small_k]

section
variable {P : PrimeGroups}

theorem omittedChoiceProduct_pos {M ell : ℕ}
    (a : P.Labels M) (O : OmissionChoices P M ell) : 0 < omittedChoiceProduct a O := by
  have hreal : 0 < omittedChoiceProductReal a O := by
    unfold omittedChoiceProductReal
    apply Finset.prod_pos
    intro g hg
    apply Finset.prod_pos
    intro i hi
    exact_mod_cast (P.prime g.val (a g.val i).val (a g.val i).property).pos
  rw [omittedChoiceProductReal_eq_cast] at hreal
  exact_mod_cast hreal

section
variable {M : ℕ} (a : P.Labels M)

def smallLabelProduct  :=
  ∏ g : P.SmallGroup, ∏ i : Fin M, (a g.val i).val

theorem smallLabelProduct_eq_slots :
    smallLabelProduct a = (Finset.univ : Finset (SmallSlot P M)).prod (smallSlotPrime a) := by
  classical
  unfold smallLabelProduct
  exact (Fintype.prod_sigma (fun z : SmallSlot P M => (a z.1.val z.2).val)).symm

theorem bigPrime_not_dvd_smallLabelProduct (g : P.BigGroup) (p : P.Prime g.val) :
    ¬ p.val ∣ smallLabelProduct a := by
  classical
  have hp := P.prime g.val p.val p.property
  intro hdiv
  rw [smallLabelProduct_eq_slots] at hdiv
  obtain ⟨z, hz, hzdvd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdiv
  let q := a z.1.val z.2
  exact (show p.val ≠ q.val by
      intro he
      exact (Finset.disjoint_left.mp (P.disjoint z.1.val g.val (by grind))) q.property (by grind)) ((Nat.prime_dvd_prime_iff_eq hp (P.prime z.1.val q.val q.property)).mp hzdvd)

end

section
variable {J : ℕ}

section
variable {ell : ℕ} (a : P.Labels (J + ell)) (π : P.Permutations (J + ell))

def sourceSmallHeadProduct  :=
  ∏ g : P.SmallGroup, ∏ j : Fin J,
    (a g.val (π g.val (Fin.castAdd ell j))).val

theorem omittedChoiceProduct_eq_tailProduct :
    omittedChoiceProduct a (omissionOfPerm P J ell π) =
      ∏ g : P.SmallGroup, ∏ k : Fin ell,
        (a g.val (π g.val (Fin.natAdd J k))).val := by
  classical
  rw [omittedChoiceProduct_unfold]
  apply Finset.prod_congr rfl
  intro g hg
  let f : Fin ell → Fin (J + ell) := fun k => π g.val (Fin.natAdd J k)
  have himage : omissionSlotsFromPerm (π g.val) = Finset.univ.image f := by
    unfold omissionSlotsFromPerm omissionTail
    grind
  change ∏ i ∈ omissionSlotsFromPerm (π g.val), (a g.val i).val = _
  rw [himage, Finset.prod_image (show Function.Injective f by
      intro k l h
      have htail : Fin.natAdd J k = Fin.natAdd J l := (π g.val).injective (by omega)
      grind).injOn]

/-- The full small-prime product splits into retained source labels and omissions. -/
theorem smallLabelProduct_source_split :
    smallLabelProduct a =
      sourceSmallHeadProduct a π * omittedChoiceProduct a (omissionOfPerm P J ell π) := by
  classical
  have hgroup (g : P.SmallGroup) :
      ∏ i : Fin (J + ell), (a g.val i).val =
        (∏ j : Fin J, (a g.val (π g.val (Fin.castAdd ell j))).val) *
          ∏ k : Fin ell, (a g.val (π g.val (Fin.natAdd J k))).val := by
    let f : Fin (J + ell) → ℕ := fun i => (a g.val (π g.val i)).val
    calc
      _ = _ := by
        symm
        exact Equiv.prod_comp (π g.val) (fun i => (a g.val i).val)
      _ = _ :=
        (Equiv.prod_comp finSumFinEquiv f).symm
      _ = _ := by
        rw [Fintype.prod_sum_type]
      _ = _ := by
        simp [f, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  calc
    _ = ∏ g : P.SmallGroup,
          (∏ j : Fin J, (a g.val _).val) *
            ∏ k : Fin ell, (a g.val _).val := by
      apply Finset.prod_congr rfl
      intro g hg
      exact hgroup g
    _ = _ := Finset.prod_mul_distrib
    _ = _ := by
      rw [omittedChoiceProduct_eq_tailProduct]
      rfl

end

section
variable {ell m : ℕ} (ν : Pattern P J ell m) (a : P.Labels (J + ell))

def patternSmallPart  :=
  ∏ g : P.Group, ∏ j : Fin J,
    if P.big g = false then (a g (ν.slot j)).val else 1

def patternBigPart (u : P.Aux J)  :=
  ∏ g : P.Group, ∏ j : Fin J,
    if P.big g = true then
      if j ∈ ν.changed g then (u g j).val else (a g (ν.slot j)).val
    else 1

end

theorem prod_smallGroup_if_false
    (f : P.Group → Fin J → ℕ) :
    (∏ g : P.Group, ∏ j : Fin J, if P.big g = false then f g j else 1) =
      ∏ g : P.SmallGroup, ∏ j : Fin J, f g.val j := by
  classical
  calc
    _ = ∏ g ∈ P.smallGroups, ∏ j : Fin J, f g j := by
      simp [PrimeGroups.smallGroups, Finset.prod_filter]
    _ = _ := by
      exact Finset.prod_subtype (p := fun g => P.big g = false)
        P.smallGroups (by intro g; simp [PrimeGroups.smallGroups])
        (fun g => ∏ j : Fin J, f g j)

section
variable {ell m : ℕ} (ν : Pattern P J ell m) (a : P.Labels (J + ell))

theorem pattern_D_split (u) :
    ν.D a u = patternSmallPart ν a * patternBigPart ν a u := by
  classical
  have hterm (g : P.Group) (j : Fin J) :
      (if j ∈ ν.changed g then (u g j).val else (a g (ν.slot j)).val) =
        (if P.big g = false then (a g (ν.slot j)).val else 1) *
          if P.big g = true then
            if j ∈ ν.changed g then (u g j).val else (a g (ν.slot j)).val
            else 1 := by
    cases hb : P.big g with
    | false =>
        have hchanged := ν.small g hb
        grind
    | true => simp
  calc
    _ = ∏ g : P.Group, ∏ j : Fin J,
          (if P.big g = false then (a g (ν.slot j)).val else 1) *
            if P.big g = true then
              if j ∈ ν.changed g then (u g j).val else (a g (ν.slot j)).val
              else 1 := by
        unfold Pattern.D
        grind
    _ = _ := by
        apply Finset.prod_congr rfl
        intro g hg
        rw [Finset.prod_mul_distrib]
    _ = _ := Finset.prod_mul_distrib
    _ = _ := rfl

theorem patternSmallPart_act_eq_sourceHead (π) :
    patternSmallPart ν (P.act π a) = sourceSmallHeadProduct a π := by
  classical
  unfold patternSmallPart sourceSmallHeadProduct
  rw [prod_smallGroup_if_false]
  apply Finset.prod_congr rfl
  intro g hg
  apply Finset.prod_congr rfl
  intro j hj
  apply congrArg (fun k => (a g.val _).val)
  apply Fin.ext
  rfl

section
variable (u : P.Aux J)

theorem pattern_D_mul_omitted_eq
    (π) :
    ν.D (P.act π a) u * omittedChoiceProduct a (omissionOfPerm P J ell π) =
      patternBigPart ν (P.act π a) u * smallLabelProduct a := by
  rw [pattern_D_split, patternSmallPart_act_eq_sourceHead, smallLabelProduct_source_split]
  ring

theorem patternBigPart_not_dvd_of_D_not_dvd
    (p) (hD : ¬ p ∣ ν.D a u) : ¬ p ∣ patternBigPart ν a u := by
  grind [pattern_D_split]

end

end

end

end

theorem promotionZModConstant_ne_zero {p } (hp : Nat.Prime p)
    (k : ℤ) (hk : ¬ (p : ℤ) ∣ k) (B S)
    (hB : ¬ p ∣ B) (hS : ¬ p ∣ S) (forward : Bool) :
    (if forward then (k : ZMod p) * B * S
      else -(k * B * S)) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases hf : forward <;> simp [hf, show (k : ZMod p) * B * (S : ZMod p) ≠ 0 from mul_ne_zero (mul_ne_zero (by
      intro h
      exact hk ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp h)) (by
      intro h
      exact hB ((CharP.cast_eq_zero_iff (ZMod p) p B).mp h))) (by
      intro h
      exact hS ((CharP.cast_eq_zero_iff (ZMod p) p S).mp h))]

section
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m) (ν : Pattern P J F.ell m)

theorem edgeDelta_mul_omitted_eq (u)
    (a) (π)
    (forward) (p B S : ℕ)
    (hDF : ν.D (P.act π a) u * omittedChoiceProduct a (omissionOfPerm P J F.ell π) = B * S) :
    edgeDelta A ν forward (P.act π a) u *
        omittedChoiceProduct a (omissionOfPerm P J F.ell π) =
      if forward then A.k * B * (S : ZMod p)
      else -(A.k * B * S) := by
  have hcast : ν.D (P.act π a) u *
      omittedChoiceProduct a (omissionOfPerm P J F.ell π) =
      B * (S : ZMod p) := by
    calc
      _ = ((ν.D (P.act π a) u * omittedChoiceProduct a (omissionOfPerm P J F.ell π) : ℕ) : ZMod p) := by
        simp
      _ = _ := congrArg (fun n : ℕ => (n : ZMod p)) hDF
      _ = _ := by simp
  cases forward with
  | false =>
      have hdelta :
          (edgeDelta A ν false (P.act π a) u : ZMod p) =
            -((A.k : ZMod p) * (ν.D (P.act π a) u : ZMod p)) := by
        simp [edgeDelta, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
      grind
  | true =>
      have hdelta :
          (edgeDelta A ν true (P.act π a) u : ZMod p) =
            (A.k : ZMod p) * (ν.D (P.act π a) u : ZMod p) := by
        simp [edgeDelta, Int.cast_mul, Int.cast_natCast]
      grind

/-- A valid old-particle promotion pins the translated residue and excludes D. -/
theorem rawEdgeValid_promotion_data (forward)
    (u) (s t) (tr)
    (hvalid : rawEdgeValid A ν forward u s t tr) (g)
    (j : {j : Fin (J + F.ell) // j ∈ tr.2.1 g}) :
    ∃ z, z = memoryEntry (s.2.2 g) (tr.2.2 g j) ∧
      z.1 = t.2.1 g.val j.val ∧
      z.2 + edgeDelta A ν forward s.2.1 u = 0 ∧
      ¬ z.1.val ∣ ν.D s.2.1 u := by
  rcases hvalid with ⟨_, _, _, _, _, hgroups⟩
  rcases hgroups g with ⟨_, _, _, hdata, _⟩
  have hj := hdata j
  exact ⟨memoryEntry (s.2.2 g) (tr.2.2 g j), rfl, hj.1, hj.2.1, hj.2.2⟩

end

section
variable {P : PrimeGroups} {g : P.Group} (delta : ℤ) (z : P.Memory g)

theorem translateMemory_add (w) :
    translateMemory delta (z + w) = translateMemory delta z + translateMemory delta w := by
  simp [translateMemory, Multiset.map_add]

theorem translateMemory_cancel :
    translateMemory (-delta) (translateMemory delta z) = z := by
  simp only [translateMemory, Multiset.map_map]
  calc
    _ = Multiset.map (fun x => translateParticle (-delta) (translateParticle delta x)) z := by rfl
    _ = Multiset.map id z := by
      apply Multiset.map_congr rfl
      intro x hx
      rcases x with ⟨p, r⟩
      change (⟨p, r + delta + (-delta : ℤ)⟩ :
        P.Particle g) = ⟨p, r⟩
      simp
    _ = z := Multiset.map_id z

end

/-- Index pending particles by their big group and their multiset position. -/
abbrev OldMemoryIndex {P : PrimeGroups} {M } (s : P.MemoryState M) :=
  Σ g, Fin (s.2.2 g).card

section
variable {P : PrimeGroups}

section
variable {g : P.Group}

/-- The old-memory indices carrying a given particle record its multiset count. -/
theorem memoryEntry_fiber_card
    (z : P.Memory g) (q : P.Particle g) :
    Fintype.card {i : Fin z.card // memoryEntry z i = q} = z.count q := by
  classical
  calc
    _ = _ := by
      rw [Fintype.card_subtype]
    _ = (Finset.univ.val.map (memoryEntry z)).count q := by
      rw [Multiset.count_map]
      change (Finset.univ.filter (fun i => memoryEntry z i = q)).card =
        (Finset.univ.filter (fun i => q = memoryEntry z i)).card
      congr 1
      grind
    _ = z.count q := by rw [memoryEntry_enumeration]

section
variable {α : Type*} [Fintype α] [DecidableEq α] (v : α → P.Particle g) (z : P.Memory g) (f : α ↪ Fin z.card) (hf : ∀ a, memoryEntry z (f a) = v a)
include hf

/-- The image indices selected by a value-preserving embedding enumerate the
source indexed multiset. -/
theorem finiteFiberEmbedding_map_eq :
    (Finset.univ.map f).val.map (memoryEntry z) = Finset.univ.val.map v := by
  calc
    _ = Finset.univ.val.map (fun a => memoryEntry z (f a)) := by
      simp
    _ = Finset.univ.val.map v := by
      apply Multiset.map_congr rfl
      grind

/-- Deleting the image of an indexed submultiset leaves exactly its complement. -/
theorem deleteMemoryIndices_add_fiberEmbedding :
    deleteMemoryIndices z (Finset.univ.map f) + Finset.univ.val.map v = z := by
  classical
  let S : Finset (Fin z.card) := Finset.univ.map f
  calc
    _ = (Finset.univ \ S).val.map (memoryEntry z) + S.val.map (memoryEntry z) := by
      rw [deleteMemoryIndices_eq_map, finiteFiberEmbedding_map_eq v z f hf]
    _ = ((Finset.univ \ S).val + S.val).map (memoryEntry z) := by
      simp
    _ = z := by rw [show (Finset.univ \ S).val + S.val = Finset.univ.val by
        have hval := congrArg Finset.val (show (Finset.univ \ S).disjUnion S Finset.sdiff_disjoint = Finset.univ by
            ext i
            simp)
        simpa [Finset.disjUnion] using hval, memoryEntry_enumeration]

end

/-- Deleting a finite set of occurrences and re-enumerating it recovers the
original memory multiset. -/
theorem deleteMemoryIndices_add_selected
    (z : P.Memory g) (R : Finset (Fin z.card)) :
    deleteMemoryIndices z R + R.val.map (memoryEntry z) = z := by
  classical
  let f : {i : Fin z.card // i ∈ R} ↪ Fin z.card :=
    ⟨Subtype.val, Subtype.val_injective⟩
  have h := deleteMemoryIndices_add_fiberEmbedding
    _ z f (show ∀ i, memoryEntry z (f i) = memoryEntry z i.1 by
        intro i
        rfl)
  rwa [show Finset.univ.map f = R by
      ext i
      simp [f], show Finset.univ.val.map (fun i : {i : Fin z.card // i ∈ R} => memoryEntry z i.1) = R.val.map (memoryEntry z) by
          calc
            _ = _ := by
              rw [show Finset.univ = R.attach by
                  ext i
                  simp, Finset.attach_val]
              rfl
            _ = _ := Multiset.attach_map_val' R.val (memoryEntry z)] at h

end

section
variable {M : ℕ} {g : P.Group} (a : Fin M → P.Prime g) (B : Finset (Fin M))

/-- Stored active labels are enumerated by their own active-slot indices. -/
theorem storedMemory_indexed_map :
    Finset.univ.val.map
      (fun i : {i : Fin M // i ∈ B} => (⟨a i.1, 0⟩ : P.Particle g)) =
      storedMemory a B := by
  classical
  calc
    _ = B.val.attach.map (fun i => ⟨a i.1, 0⟩) := by
      simp
    _ = _ := by
      exact Multiset.attach_map_val' B.val (fun j => (⟨a j, 0⟩ : P.Particle g))
    _ = _ := (show storedMemory a B = B.val.map (fun j => (⟨a j, 0⟩ : P.Particle g)) by
        unfold storedMemory
        rw [← Multiset.map_coe, Finset.coe_toList]).symm

section
variable (delta : ℤ)

/-- Translating the stored particles and then indexing by active slots gives the
same multiset as translating `storedMemory`. -/
theorem translatedStoredMemory_indexed_map :
    Finset.univ.val.map
      (fun i : {i : Fin M // i ∈ B} => translateParticle delta (⟨a i.1, 0⟩)) =
      translateMemory delta (storedMemory a B) := by
  unfold translateMemory
  change Finset.univ.val.map
      (translateParticle delta ∘ fun i : {i : Fin M // i ∈ B} =>
        (⟨a i.1, 0⟩ : P.Particle g)) =
    (storedMemory a B).map (translateParticle delta)
  rw [← Multiset.map_map]
  grind [storedMemory_indexed_map]

/-- A valid memory update contains an indexed copy of every translated store,
even when those particles coincide with survivors. -/
theorem reverseStoreEmbedding_of_memoryStep
    (sMem tMem) (R)
    (hmem : tMem = translateMemory delta (deleteMemoryIndices sMem R + storedMemory a B)) :
    ∃ f : {i : Fin M // i ∈ B} ↪ Fin tMem.card,
      ∀ i, memoryEntry tMem (f i) = translateParticle delta (⟨a i.1, 0⟩) := by
  classical
  let v : {i : Fin M // i ∈ B} → P.Particle g :=
    fun i => translateParticle delta ⟨a i.1, 0⟩
  have hsub : Finset.univ.val.map v ≤ tMem := by
    calc
      _ = _ := by
        exact translatedStoredMemory_indexed_map a B delta
      _ ≤ _ := Multiset.le_add_left _ _
      _ = tMem := (show tMem = translateMemory delta (deleteMemoryIndices sMem R) + translateMemory delta (storedMemory a B) by grind [translateMemory_add]).symm
  obtain ⟨f, hf⟩ := show ∃ f : ↥B ↪ Fin tMem.card, ∀ a, memoryEntry tMem (f a) = v a by
      classical
      let SourceFiber (q : P.Particle g) := {a : ↥B // v a = q}
      let TargetFiber (q : P.Particle g) := {i : Fin tMem.card // memoryEntry tMem i = q}
      have hsourceCard (q : P.Particle g) :
          Fintype.card (SourceFiber q) = (Finset.univ.val.map v).count q := by
        calc
          _ = _ := by
            rw [Fintype.card_subtype]
          _ = _ := by
            rw [Multiset.count_map]
            change (Finset.univ.filter (fun a : (↥B) => v a = q)).card =
              (Finset.univ.filter (fun a : (↥B) => q = v a)).card
            congr 1
            grind
      have hfiberCard (q : P.Particle g) :
          Fintype.card (SourceFiber q) ≤ Fintype.card (TargetFiber q) := by
        rw [hsourceCard, memoryEntry_fiber_card]
        gcongr
      let fiberEmbed (q : P.Particle g) : SourceFiber q ↪ TargetFiber q :=
        Classical.choice (Function.Embedding.nonempty_iff_card_le.mpr (hfiberCard q))
      let sourceEquiv : ↥B ≃ Σ q : P.Particle g, SourceFiber q :=
        { toFun := fun a => ⟨v a, ⟨a, rfl⟩⟩
          invFun := fun x => x.2.1
          left_inv := fun _ => rfl
          right_inv := by
            rintro ⟨q, ⟨a, ha⟩⟩
            cases ha
            rfl }
      let targetEquiv : Fin tMem.card ≃ Σ q : P.Particle g, TargetFiber q :=
        { toFun := fun i => ⟨memoryEntry tMem i, ⟨i, rfl⟩⟩
          invFun := fun x => x.2.1
          left_inv := fun _ => rfl
          right_inv := by
            rintro ⟨q, ⟨i, hi⟩⟩
            cases hi
            rfl }
      let sigmaEmbed : (Σ q : P.Particle g, SourceFiber q) ↪
          Σ q : P.Particle g, TargetFiber q :=
        { toFun := fun x => ⟨x.1, fiberEmbed x.1 x.2⟩
          inj' := by
            rintro ⟨q, x⟩ ⟨q', y⟩ h
            cases congrArg Sigma.fst h
            have hxy' : x = y := (fiberEmbed q).injective (by grind)
            subst y
            rfl }
      let f := sourceEquiv.toEmbedding.trans
        (sigmaEmbed.trans targetEquiv.symm.toEmbedding)
      refine ⟨f, ?_⟩
      intro a
      change memoryEntry tMem ((fiberEmbed _ ⟨a, rfl⟩).val) = v a
      grind
  exact ⟨f, hf⟩

end

end

end

/-- Reverse a valid raw edge, swapping stores and promotions while preserving
all occurrence multiplicities. -/
theorem rawEdgeValid_reverse {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (ν) (forward)
    (u) (s t : P.MemoryState (J + F.ell)) (tr)
    (hvalid : rawEdgeValid A ν forward u s t tr) :
    ∃ trRev : TransferChoice t,
      (∀ g, trRev.1 g = tr.2.1 g) ∧
      (∀ g, trRev.2.1 g = tr.1 g) ∧
      rawEdgeValid A ν (!forward) u t s trRev := by
  classical
  have hvalid0 := hvalid
  rcases hvalid with ⟨hsPhys, htPhys, hcompat, hban, hy, hgroups⟩
  have hD : ν.D s.2.1 u = ν.D t.2.1 u := compatible_D_eq ν s.2.1 t.2.1 u hcompat
  have hdelta := show edgeDelta A ν (!forward) t.2.1 u = -edgeDelta A ν forward s.2.1 u by cases forward <;> simp [edgeDelta, compatible_D_eq ν s.2.1 t.2.1 u hcompat]
  have hcompatRev : ν.compatible t.2.1 s.2.1 := by
    intro g i hi
    exact (hcompat g i hi).symm
  have hbanRev : ν.ban t.2.1 s.2.1 u := by
    intro g i hi j
    exact ⟨(hban g i hi j).2, (hban g i hi j).1⟩
  have hReverseGroup (g : P.BigGroup) :=
    show ∃ f : {i : Fin (J + F.ell) // i ∈ tr.1 g} ↪ Fin (t.2.2 g).card, (∀ i, memoryEntry (t.2.2 g) (f i) = translateParticle (edgeDelta A ν forward s.2.1 u) (⟨s.2.1 g.val i.1, 0⟩ : P.Particle g.val)) ∧ s.2.2 g = translateMemory (- edgeDelta A ν forward s.2.1 u) (deleteMemoryIndices (t.2.2 g) (Finset.univ.map f) + storedMemory (t.2.1 g.val) (tr.2.1 g)) by
        classical
        have hvalid0 := hvalid0
        obtain ⟨_, _, _, _, _, hgroups⟩ := hvalid0
        have hmem := (hgroups g).2.2.2.2
        let delta := edgeDelta A ν forward s.2.1 u
        obtain ⟨f, hf⟩ := reverseStoreEmbedding_of_memoryStep
          _ _ delta _ _
          _ hmem
        have hdelEmbedding := deleteMemoryIndices_add_fiberEmbedding
          _
          _ f hf
        rw [translatedStoredMemory_indexed_map _ _ delta] at hdelEmbedding
        have hsameSum := hdelEmbedding.trans (by
            calc
              _ = _ := hmem
              _ = _ := translateMemory_add delta _ _)
        have hstoreRev := by
            classical
            have hvalid0 := hvalid0
            rcases hvalid0 with ⟨_, _, _, _, _, hgroups⟩
            obtain ⟨_, _, hinj, _, _⟩ := hgroups g
            let e : {i : Fin (J + F.ell) // i ∈ tr.2.1 g} ↪ Fin (s.2.2 g).card :=
              ⟨tr.2.2 g, hinj⟩
            have hpoint (i : {i : Fin (J + F.ell) // i ∈ tr.2.1 g}) :
                translateParticle (- edgeDelta A ν forward s.2.1 u)
                    (⟨t.2.1 g.val i.1, 0⟩ : P.Particle g.val) =
                  memoryEntry (s.2.2 g) (tr.2.2 g i) := by
              obtain ⟨z, hzDef, hactive, hzero, _⟩ := rawEdgeValid_promotion_data A ν forward u
                s t tr hvalid0 g i
              have hres : z.2 = - edgeDelta A ν forward s.2.1 u :=
                eq_neg_of_add_eq_zero_left hzero
              exact (show translateParticle (- edgeDelta A ν forward s.2.1 u) (⟨t.2.1 g.val i.1, 0⟩ : P.Particle g.val) = z by
                  rw [← hactive]
                  simp only [translateParticle, Int.cast_neg, zero_add]
                  exact Sigma.ext rfl (heq_of_eq hres.symm)).trans hzDef
            have hmap :
                Finset.univ.val.map (fun i : {i : Fin (J + F.ell) // i ∈ tr.2.1 g} =>
                  translateParticle (- edgeDelta A ν forward s.2.1 u)
                    (⟨t.2.1 g.val i.1, 0⟩ : P.Particle g.val)) =
                Finset.univ.val.map (fun i : {i : Fin (J + F.ell) // i ∈ tr.2.1 g} =>
                  memoryEntry (s.2.2 g) (tr.2.2 g i)) := by
              apply Multiset.map_congr rfl
              intro i hi
              exact hpoint i
            calc
              _ = _ :=
                  (translatedStoredMemory_indexed_map _ _
                    _).symm
              _ = _ := hmap
              _ = _ := by
                rw [← finiteFiberEmbedding_map_eq (fun i => memoryEntry (s.2.2 g) (tr.2.2 g i))
                      (s.2.2 g) e (fun _ => rfl), show Finset.univ.map e = retrievedIndices tr g by
                    rw [Finset.map_eq_image]
                    rfl]
        refine ⟨f, hf, ?_⟩
        calc
          _ = _ := (deleteMemoryIndices_add_selected (s.2.2 g) (retrievedIndices tr g)).symm
          _ = translateMemory (-delta)
                (translateMemory delta (deleteMemoryIndices (s.2.2 g) (retrievedIndices tr g)) +
                  storedMemory (t.2.1 g.val) (tr.2.1 g)) := by
            rw [translateMemory_add, translateMemory_cancel, hstoreRev]
          _ = _ := by rw [← Multiset.add_left_inj.mp hsameSum]
  let fRev (g : P.BigGroup) :
      {i : Fin (J + F.ell) // i ∈ tr.1 g} ↪ Fin (t.2.2 g).card :=
    Classical.choose (hReverseGroup g)
  have hfRev (g : P.BigGroup) :
      (∀ i, memoryEntry (t.2.2 g) (fRev g i) =
        translateParticle (edgeDelta A ν forward s.2.1 u)
          (⟨s.2.1 g.val i.1, 0⟩ : P.Particle g.val)) ∧
      s.2.2 g = translateMemory (- edgeDelta A ν forward s.2.1 u)
        (deleteMemoryIndices (t.2.2 g) (Finset.univ.map (fRev g)) +
          storedMemory (t.2.1 g.val) (tr.2.1 g)) :=
    Classical.choose_spec (hReverseGroup g)
  let trRev : TransferChoice t :=
    Prod.mk (fun g => tr.2.1 g)
      (Sigma.mk (fun g => tr.1 g) (fun g i => fRev g i))
  have hretrievedRev (g : P.BigGroup) :
      retrievedIndices trRev g = Finset.univ.map (fRev g) := by
    unfold retrievedIndices
    exact (Finset.map_eq_image (fRev g) Finset.univ).symm
  refine ⟨trRev, ?_, ?_, ?_⟩
  · intro g
    rfl
  · intro g
    rfl
  · refine ⟨htPhys, hsPhys, hcompatRev, hbanRev, by
      rw [hdelta, hy]
      exact (show translateSmallResidues (- Erdos821.S2Core.edgeDelta A ν forward s.2.1 u) (translateSmallResidues (Erdos821.S2Core.edgeDelta A ν forward s.2.1 u) s.1) = s.1 by
          funext g p
          simp [translateSmallResidues, add_assoc]).symm, ?_⟩
    intro g
    obtain ⟨hstores, hpromNoShared, hretrievalInj, hpromData, hmem⟩ := hgroups g
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have hdata := rawEdgeValid_promotion_data A ν forward u s t tr hvalid0 g ⟨i, hi⟩
      obtain ⟨z, hzDef, hactive, _, hnotdiv⟩ := hdata
      have hnotdivTarget : ¬ (t.2.1 g.val i).val ∣ ν.D t.2.1 u := by
        rw [← hD]
        simpa [hactive] using hnotdiv
      exact ⟨hpromNoShared i hi, hnotdivTarget⟩
    · intro i hi
      exact (hstores i hi).1
    · exact (fRev g).injective
    · intro i
      let z : P.Particle g.val := translateParticle (edgeDelta A ν forward s.2.1 u)
        (⟨s.2.1 g.val i.1, 0⟩ : P.Particle g.val)
      have hentry : memoryEntry (t.2.2 g) (fRev g i) = z := by
        simpa [z] using (hfRev g).1 i
      have hprime : z.1 = s.2.1 g.val i.1 := by simp [z, translateParticle]
      have hnotdiv : ¬ z.1.val ∣ ν.D t.2.1 u := by
        rw [← hD]
        simpa [z, translateParticle] using (hstores i.1 i.2).2
      refine ⟨?_, ?_, ?_⟩
      · rwa [hentry]
      · rw [hentry]
        have hz : z.2 = (edgeDelta A ν forward s.2.1 u : ZMod z.1.val) := by
          simp [z, translateParticle]
          rfl
        rw [hdelta, Int.cast_neg, hz]
        exact add_neg_cancel _
      · rwa [hentry]
    · simpa [trRev, hdelta, hretrievedRev] using (hfRev g).2

section
variable {P : PrimeGroups} {M : ℕ}

/-- A transfer choice retrieves this particular old multiset position. -/
def transferRetrievesOldIndex {s : P.MemoryState M}
    (tr : TransferChoice s) (i : OldMemoryIndex s)  :=
  ∃ j, tr.2.2 i.1 j = i.2

theorem smallPhysical_act_iff
    (y : P.SmallResidues) (π : P.Permutations M) (a : P.Labels M) :
    P.smallPhysical y (P.act π a) ↔ P.smallPhysical y a := by
  classical
  constructor
  · intro h g
    obtain ⟨hinj, hzero⟩ := h g
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hsymm := hinj (by
          change a g ((π g) ((π g).symm i)) = a g ((π g) ((π g).symm j))
          simpa using hij)
      simpa using congrArg (π g) hsymm
    · intro i
      have hz := hzero ((π g).symm i)
      change y g (a g _) = 0 at hz
      grind
  · intro h g
    obtain ⟨hinj, hzero⟩ := h g
    refine ⟨hinj.comp (π g).injective, ?_⟩
    · intro i
      change y g (a g _) = 0
      grind

/-- One pending particle can certify at most one omission configuration. -/
theorem omission_config_eq_of_congruence {ell : ℕ}
    (y : P.SmallResidues) (a : P.Labels M) (hphys : P.smallPhysical y a)
    (p) (hp : Nat.Prime p) (r C) (hC : C ≠ 0)
    (O O' : OmissionChoices P M ell)
    (hO : 0 < omittedChoiceProduct a O) (hOp : omittedChoiceProduct a O < p)
    (hO' : 0 < omittedChoiceProduct a O') (hO'p : omittedChoiceProduct a O' < p)
    (h₁ : r * (omittedChoiceProduct a O : ZMod p) + C = 0)
    (h₂ : r * (omittedChoiceProduct a O' : ZMod p) + C = 0) : O = O' := by
  funext g
  apply Subtype.ext
  exact congrFun (omittedPrimeProduct_injective y a hphys (by simpa [omittedChoiceProduct] using (show omittedChoiceProduct a O = omittedChoiceProduct a O' by
      have : Fact p.Prime := ⟨hp⟩
      have : NeZero p := ⟨hp.ne_zero⟩
      have hr : r ≠ 0 := by
        grind
      have hv1 : (omittedChoiceProduct a O : ZMod p).val = omittedChoiceProduct a O := ZMod.val_natCast_of_lt hOp
      have hv2 : (omittedChoiceProduct a O' : ZMod p).val = omittedChoiceProduct a O' := ZMod.val_natCast_of_lt hO'p
      have hval : (omittedChoiceProduct a O : ZMod p).val = (omittedChoiceProduct a O' : ZMod p).val := congrArg ZMod.val (mul_left_cancel₀ hr (by rw [eq_neg_of_add_eq_zero_left h₁, eq_neg_of_add_eq_zero_left h₂]))
      omega))) g

end

/-- Once the big labels and one old pending particle are fixed, its promotion
congruence determines the omitted small-label product. -/
theorem promotion_omission_unique {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (ν : Pattern P J F.ell m) (forward : Bool)
    (u : P.Aux J) (s : P.MemoryState (J + F.ell))
    (π π' : P.Permutations (J + F.ell)) (t t' : P.MemoryState (J + F.ell))
    (tr tr' : TransferChoice s) (idx : OldMemoryIndex s)
    (hraw : rawEdgeValid A ν forward u (permuteActive π s) t tr)
    (hraw' : rawEdgeValid A ν forward u (permuteActive π' s) t' tr')
    (hbig : ∀ g : P.BigGroup, π g.val = π' g.val)
    (hret : transferRetrievesOldIndex tr idx)
    (hret' : transferRetrievesOldIndex tr' idx)
    (hk : ¬ ((memoryEntry (s.2.2 idx.1) idx.2).1.val : ℤ) ∣ A.k)
    (hO : omittedChoiceProduct s.2.1 (omissionOfPerm P J F.ell π) <
      (memoryEntry (s.2.2 idx.1) idx.2).1.val)
    (hO' : omittedChoiceProduct s.2.1 (omissionOfPerm P J F.ell π') <
      (memoryEntry (s.2.2 idx.1) idx.2).1.val) :
    omissionOfPerm P J F.ell π = omissionOfPerm P J F.ell π' := by
  classical
  obtain ⟨j, hj⟩ := hret
  obtain ⟨j', hj'⟩ := hret'
  obtain ⟨z, hzDef, _, hzero, hnotdiv⟩ := rawEdgeValid_promotion_data A ν forward u
    (permuteActive π s) t tr hraw idx.1 j
  obtain ⟨z', hzDef', _, hzero', hnotdiv'⟩ := rawEdgeValid_promotion_data A ν forward u
    (permuteActive π' s) t' tr' hraw' idx.1 j'
  have hentry : z = memoryEntry (s.2.2 idx.1) idx.2 := by
    calc
      _ = _ := hzDef
      _ = _ := congrArg (memoryEntry (s.2.2 idx.1)) hj
  have hzEq : z' = z := by
    calc
      _ = _ := hzDef'
      _ = _ := congrArg (memoryEntry (s.2.2 idx.1)) hj'
      _ = _ :=
        (congrArg (memoryEntry (s.2.2 idx.1)) hj).symm
      _ = _ := hzDef.symm
  have hzeroZ : z.2 + (edgeDelta A ν forward (P.act π s.2.1) u : ZMod z.1.val) = 0 := by
    simpa [permuteActive] using hzero
  have hzeroZ' : z.2 + (edgeDelta A ν forward (P.act π' s.2.1) u : ZMod z.1.val) = 0 := by
    rw [← hzEq]
    simpa [permuteActive] using hzero'
  let B : ℕ := patternBigPart ν (P.act π s.2.1) u
  let S : ℕ := smallLabelProduct s.2.1
  have hBpart : patternBigPart ν (P.act π' s.2.1) u = B := by
    exact (show patternBigPart ν (P.act π s.2.1) u = patternBigPart ν (P.act π' s.2.1) u by
        classical
        unfold patternBigPart
        apply Finset.prod_congr rfl
        intro g hg
        apply Finset.prod_congr rfl
        intro j hj
        cases hb : P.big g with
        | false => simp
        | true =>
            have heq := hbig ⟨g, hb⟩
            simp [heq, PrimeGroups.act]).symm
  have hBndiv : ¬ z.1.val ∣ B := by
    exact patternBigPart_not_dvd_of_D_not_dvd ν _ u z.1.val (by simpa [permuteActive] using hnotdiv)
  have hp := P.prime idx.1.val z.1.val z.1.property
  let C : ZMod z.1.val :=
    if forward then A.k * B * S
    else -(A.k * B * S)
  have hdelta := edgeDelta_mul_omitted_eq A ν u s.2.1 π forward z.1.val B S (by
      dsimp [B, S]
      exact pattern_D_mul_omitted_eq ν s.2.1 u π)
  have hdelta' := edgeDelta_mul_omitted_eq A ν u s.2.1 π' forward z.1.val B S (by
      rw [← hBpart]
      exact pattern_D_mul_omitted_eq ν s.2.1 u π')
  let O : ℕ := omittedChoiceProduct s.2.1 (omissionOfPerm P J F.ell π)
  let O' : ℕ := omittedChoiceProduct s.2.1 (omissionOfPerm P J F.ell π')
  exact omission_config_eq_of_congruence s.1 s.2.1 (by exact (smallPhysical_act_iff s.1 π s.2.1).mp hraw.1) z.1.val hp z.2 C (by
      exact promotionZModConstant_ne_zero hp A.k (by
          rw [hentry]
          exact hk) B S hBndiv (by
          dsimp [S]
          exact bigPrime_not_dvd_smallLabelProduct s.2.1 idx.1 z.1) forward)
    _ _
    (by
        exact omittedChoiceProduct_pos s.2.1 _) (by
            rw [hentry]
            exact hO) (show 0 < O' by
        exact omittedChoiceProduct_pos s.2.1 _) (by
            rwa [hentry]) (by
                calc
                  _ = z.2 * (O : ZMod z.1.val) +
                      (edgeDelta A ν forward (P.act π s.2.1) u : ZMod z.1.val) * (O : ZMod z.1.val) := by
                        rw [hdelta]
                  _ = (z.2 + (edgeDelta A ν forward (P.act π s.2.1) u : ZMod z.1.val)) *
                      (O : ZMod z.1.val) := by ring
                  _ = 0 := by rw [hzeroZ]; simp) (by
                calc
                  _ = z.2 * (O' : ZMod z.1.val) +
                      (edgeDelta A ν forward (P.act π' s.2.1) u : ZMod z.1.val) * (O' : ZMod z.1.val) := by
                        rw [hdelta']
                  _ = (z.2 + (edgeDelta A ν forward (P.act π' s.2.1) u : ZMod z.1.val)) *
                      (O' : ZMod z.1.val) := by ring
                  _ = 0 := by rw [hzeroZ']; simp)

/-- A finite family of particles with unique omission witnesses covers at most its own size. -/
theorem finite_bad_omission_card_le {Ω I } [Fintype Ω] [Fintype I]
    (promotes : I → Ω → Prop)
    (hunique : ∀ i o o', promotes i o → promotes i o' → o = o') :
    (Finset.univ.filter (fun o : Ω => ∃ i, promotes i o)).card ≤ Fintype.card I := by
  classical
  let S : Finset Ω := Finset.univ.filter (fun o => ∃ i, promotes i o)
  have hmem (o : {o : Ω // o ∈ S}) : ∃ i, promotes i o.val := by
    grind
  let witness : {o : Ω // o ∈ S} → I := fun o => Classical.choose (hmem o)
  rw [← show Fintype.card {o : Ω // o ∈ S} = S.card by simp]
  exact Fintype.card_le_of_injective witness (by
      intro o o' hoo
      grind)

/-- A context and one retrieved old index witness a promotion at an omission. -/
def PromotionWitness {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (ν : Pattern P J F.ell m) (forward : Bool)
    (u : P.Aux J) (s : P.MemoryState (J + F.ell))
    (πBig : P.BigPermutations (J + F.ell)) (idx : OldMemoryIndex s)
    (O : OmissionChoices P (J + F.ell) F.ell) : Prop :=
  ∃ (π : P.Permutations (J + F.ell)) (t : P.MemoryState (J + F.ell))
      (tr : TransferChoice s),
    (∀ g : P.BigGroup, π g.val = πBig g) ∧
    rawEdgeValid A ν forward u (permuteActive π s) t tr ∧
    ∃ j : {j : Fin (J + F.ell) // j ∈ tr.2.1 idx.1},
      tr.2.2 idx.1 j = idx.2 ∧ O = omissionOfPerm P J F.ell π

/-- At most one omission configuration per old pending particle can admit a
promotion in a fixed pattern, auxiliary-label, and big-permutation context. -/
theorem promotionWitness_bad_card_le {F : FixedData} {P }
    {J m : ℕ} (A : Model F P J m) (ν)
    (forward) (u) (s : P.MemoryState (J + F.ell))
    (πBig)
    (hk : ∀ idx : OldMemoryIndex s,
      ¬ ((memoryEntry (s.2.2 idx.1) idx.2).1.val : ℤ) ∣ A.k)
    (hprod : ∀ (idx : OldMemoryIndex s) (O : OmissionChoices P (J + F.ell) F.ell),
      omittedChoiceProduct s.2.1 O < (memoryEntry (s.2.2 idx.1) idx.2).1.val) :
    (Finset.univ.filter (fun O : OmissionChoices P (J + F.ell) F.ell =>
      ∃ idx : OldMemoryIndex s, PromotionWitness A ν forward u s πBig idx O)).card ≤
      P.memorySize s := by
  classical
  calc
    _ ≤ Fintype.card (OldMemoryIndex s) := finite_bad_omission_card_le
      (fun idx O => PromotionWitness A ν forward u s πBig idx O)
      (fun idx O O' h h' =>
        by
            rcases h with ⟨π, t, tr, hbig, hraw, j, hj, hO⟩
            rcases h' with ⟨π', t', tr', hbig', hraw', j', hj', hO'⟩
            have hunique := promotion_omission_unique A ν forward u s π π' t t' tr tr' idx
              hraw hraw' (fun g => (hbig g).trans (hbig' g).symm)
              ⟨j, hj⟩ ⟨j', hj'⟩ (hk idx) (hprod idx (omissionOfPerm P J F.ell π))
              (hprod idx (omissionOfPerm P J F.ell π'))
            grind)
    _ = _ := by
        classical
        simp [OldMemoryIndex, PrimeGroups.memorySize, Fintype.card_sigma]

/-- Uniformly for large `x`, admissibility and the task's `k`-bound give the
cutoff-sized bad-omission estimate in every fixed promotion context. -/
theorem promotionWitness_bad_card_le_eventually (F) (C₂ : ℝ)
    (J m) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ P : PrimeGroups, P.Admissible F x →
      ∀ A : Model F P J m, 0 < |A.k| → (|A.k| : ℝ) ≤ L x ^ C₂ →
      ∀ (ν : Pattern P J F.ell m) (forward : Bool) (u : P.Aux J)
        (s : P.MemoryState (J + F.ell)) (πBig : P.BigPermutations (J + F.ell)),
        P.memorySize s ≤ memoryCutoff x →
        (Finset.univ.filter (fun O : OmissionChoices P (J + F.ell) F.ell =>
          ∃ idx : OldMemoryIndex s, PromotionWitness A ν forward u s πBig idx O)).card ≤
          memoryCutoff x := by
  obtain ⟨xBig, hBig⟩ := show ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ P : PrimeGroups, P.Admissible F x → ∀ g : P.BigGroup, ∀ p : P.Prime g.val, L x ^ C₂ < (p.val : ℝ) by
      have hc : 0 < F.c := lt_trans F.a_pos (lt_trans F.ab F.bc)
      rcases Filter.eventually_atTop.1 (show ∀ᶠ x : ℝ in atTop, L x ^ C₂ < Real.exp (L x ^ F.c) from Real.tendsto_log_atTop.eventually (show ∀ᶠ y : ℝ in atTop, y ^ C₂ < Real.exp (y ^ F.c) by
          let C' : ℝ := max 1 C₂
          have hlog' : ∀ᶠ y : ℝ in atTop, C' * Real.log y < y ^ F.c := by
            filter_upwards [const_log_mul_rpow_lt (show 0 < C' by positivity) (by exact hc)] with y hy
            simpa using hy
          have hy := eventually_gt_atTop (1 : ℝ)
          filter_upwards [hlog', hy] with y hlogy hy
          exact (Real.rpow_le_rpow_of_exponent_le (le_of_lt hy) (le_max_right _ _)).trans_lt (by
              rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hy) C']
              apply Real.exp_lt_exp.mpr
              linarith))) with ⟨x₀, hx₀⟩
      refine ⟨x₀, ?_⟩
      intro x hx P hAdm g p
      have hbase := hx₀ x hx
      have hrange := hAdm.2.2.2.2.2 g.val p.val p.property
      grind
  obtain ⟨xSmall, hSmall⟩ := show ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ P : PrimeGroups, P.Admissible F x → ∀ J : ℕ, ∀ a : P.Labels (J + F.ell), ∀ O : OmissionChoices P (J + F.ell) F.ell, ∀ g : P.BigGroup, ∀ p : P.Prime g.val, omittedChoiceProduct a O < p.val by
      let C : ℝ := F.ell * F.C₀
      have hAll := (Real.tendsto_log_atTop.eventually (const_log_mul_rpow_lt (mul_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one F.ell_pos)) F.C₀_pos) F.bc)).and (Real.tendsto_log_atTop.eventually_gt_atTop 1)
      rcases Filter.eventually_atTop.1 hAll with ⟨x₀, hx₀⟩
      refine ⟨x₀, ?_⟩
      intro x hx P hAdm J a O g p
      obtain ⟨hlogx, hLx⟩ := hx₀ x hx
      have hsmallCard : P.smallGroups.card ≤ F.C₀ * T x := hAdm.2.1
      have hbigRange := hAdm.2.2.2.2.2 g.val p.val p.property
      exact_mod_cast show omittedChoiceProduct a O < (p.val : ℝ) by
          rw [← omittedChoiceProductReal_eq_cast a O]
          calc
            _ ≤ _ := show omittedChoiceProductReal a O ≤ Real.exp ((F.ell : ℝ) * (P.smallGroups.card : ℝ) * L x ^ F.b) by
                classical
                let B : ℝ := Real.exp (L x ^ F.b)
                have hprime (g : P.SmallGroup) (i : Fin (J + F.ell)) :
                    (a g.val i).val ≤ B := by
                  have hrange := hAdm.2.2.2.2.2 g.val (a g.val i).val (a g.val i).property
                  grind
                have hgroup (g : P.SmallGroup) :
                    ∏ i ∈ (O g).val, ((a g.val i).val : ℝ) ≤ B ^ F.ell := by
                  calc
                    _ ≤ ∏ i ∈ (O g).val, B := by
                      apply Finset.prod_le_prod₀
                      · simp
                      grind
                    _ = B ^ (O g).val.card := by simp
                    _ = B ^ F.ell := by grind
                calc
                  _ ≤ ∏ g : P.SmallGroup, B ^ F.ell := by
                    apply Finset.prod_le_prod₀
                    · intro g hg
                      positivity
                    grind
                  _ = B ^ (F.ell * P.smallGroups.card) := by
                    rw [Finset.prod_const, Finset.card_univ]
                    rw [pow_mul]
                    congr 1
                    simpa [PrimeGroups.SmallGroup, PrimeGroups.smallGroups] using
                      Fintype.card_subtype (fun g => P.big g = false)
                  _ = _ := by
                    dsimp [B]
                    rw [real_exp_nat_pow]
                    grind
            _ < _ := Real.exp_lt_exp.mpr (lt_of_le_of_lt (by
                have hmul := mul_le_mul_of_nonneg_left hsmallCard (Nat.cast_nonneg F.ell)
                have hLpos : 0 < L x := lt_trans zero_lt_one hLx
                have hyPow : 0 ≤ L x ^ F.b := Real.rpow_nonneg hLpos.le _
                calc
                  _ ≤ (F.ell : ℝ) * (F.C₀ * T x) * L x ^ F.b :=
                    mul_le_mul_of_nonneg_right hmul hyPow
                  _ = C * Real.log (L x) * L x ^ F.b := by
                    dsimp [C, T]
                    ring) hlogx)
            _ ≤ _ := show Real.exp (L x ^ F.c) ≤ p.val by grind
  refine ⟨max xBig xSmall, ?_⟩
  intro x hx P hAdm A hk hK ν forward u s πBig hs
  have hxBig : xBig ≤ x := by grind
  have hxSmall : xSmall ≤ x := by grind
  exact (show (Finset.univ.filter (fun O : OmissionChoices P (J + F.ell) F.ell => ∃ idx : OldMemoryIndex s, PromotionWitness A ν forward u s πBig idx O)).card ≤ P.memorySize s by
            apply promotionWitness_bad_card_le A ν forward u s πBig
            · grind [bigPrime_not_dvd_k_of_bound]
            · intro idx O
              exact (fun O g p => hSmall x hxSmall P hAdm J s.2.1 O g p) O idx.1 _).trans hs

section
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

section
variable {n : ℕ} (A : Model F P J m) (i : Fin n) (ν : Pattern P J F.ell m) (u : P.Aux J) (t : P.MemoryState (J + F.ell)) (πBig : P.BigPermutations (J + F.ell))

/-- A valid edge with a store at a fixed target permutation produces a
promotion witness in the reversed edge context. -/
def EdgeStoreOmissionWitness
    (O)  :=
  ∃ s c,
    A.pattern c.2.2.1 = ν ∧ c.2.2.2.1 = u ∧
    (∀ g, c.2.1 g.val = πBig g) ∧
    edgeChoiceValid A .dirty i s t c ∧
    (∃ g, c.2.2.2.2.1 g ≠ ∅) ∧
    O = omissionOfPerm P J F.ell c.2.1

theorem promotionWitness_of_edgeStoreOmissionWitness
    {O }
    (h : EdgeStoreOmissionWitness A i ν u t πBig O) :
    ∃ idx,
      PromotionWitness A ν (! edgeForward i) u t πBig idx O := by
  rcases h with ⟨s, c, hν, hu, hbig, hvalid, hstore, hO⟩
  obtain ⟨idx, hwitness⟩ := show ∃ idx : OldMemoryIndex t, PromotionWitness A (A.pattern c.2.2.1) (! edgeForward i) c.2.2.2.1 t (fun g => c.2.1 g.val) idx (omissionOfPerm P J F.ell c.2.1) by
      classical
      obtain ⟨g, hne⟩ := hstore
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      let tr : TransferChoice s := c.2.2.2.2
      have hraw : rawEdgeValid A (A.pattern c.2.2.1) (edgeForward i) c.2.2.2.1
          (permuteActive c.1 s) (permuteActive c.2.1 t) tr := by
        simpa [edgeChoiceValid] using hvalid.1
      obtain ⟨trRev, hstores, hprom, hrev⟩ :=
        rawEdgeValid_reverse A _ _ c.2.2.2.1
          (permuteActive c.1 s) (permuteActive c.2.1 t) tr hraw
      let j' : {j : Fin (J + F.ell) // j ∈ trRev.2.1 g} := ⟨j, by
          rwa [hprom g]⟩
      let idx : OldMemoryIndex t := ⟨g, trRev.2.2 g j'⟩
      refine ⟨idx, c.2.1, permuteActive c.1 s, trRev, ?_, ?_, ?_⟩
      · intro hgroup
        rfl
      · exact hrev
      grind
  exact ⟨idx, by simpa [hν, hu, hbig, hO] using hwitness⟩

end

/-- Absolute edge choices conditioned on a source or target omission configuration. -/
def omissionRestrictedAbsoluteKernel
    (A : Model F P J m) (n) (rho theta) (i) (mode)
    (source : Bool) (O)
    (extra : (s t : P.MemoryState (J + F.ell)) → EdgeChoice A s → Prop)
    (s t)  :=
  Fintype.card (OmissionChoices P (J + F.ell) F.ell) *
    edgeSymmetryFactor P (J + F.ell) *
      ∑ c : EdgeChoice A s,
        if edgeChoiceValid A mode i s t c ∧ extra s t c ∧
          omissionOfPerm P J F.ell (if source then c.1 else c.2.1) = O then
          ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0

section
variable {n : ℕ} (A : Model F P J m) (rho theta : ℝ) (i : Fin n) (mode : TransferMode) (source : Bool)

theorem omissionRestrictedAbsoluteKernel_nonneg
    (O)
    (extra)
    (s t) :
    0 ≤ omissionRestrictedAbsoluteKernel A n rho theta i mode source O extra s t := by
  classical
  unfold omissionRestrictedAbsoluteKernel
  rw [mul_assoc]
  exact mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (edgeSymmetryFactor_nonneg P (J + F.ell)) (by positivity))

/-- Averaging the omission-conditioned absolute kernels recovers the original absolute sum. -/
theorem omissionRestrictedAbsoluteKernel_average (extra)
    (s t) :
    (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ)⁻¹ *
        ∑ O : OmissionChoices P (J + F.ell) F.ell,
          omissionRestrictedAbsoluteKernel A n rho theta i mode source O extra s t =
      edgeSymmetryFactor P (J + F.ell) *
        ∑ c : EdgeChoice A s,
          if edgeChoiceValid A mode i s t c ∧ extra s t c then
            ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0 := by
  classical
  let D : ℝ := Fintype.card (OmissionChoices P (J + F.ell) F.ell)
  have hD : 0 < D := by
    have hnonempty : Nonempty (OmissionChoices P (J + F.ell) F.ell) :=
      ⟨fun _ => ⟨omissionTail J F.ell, omissionTail_card J F.ell⟩⟩
    positivity
  have hinner (c : EdgeChoice A s) :
      (∑ O : OmissionChoices P (J + F.ell) F.ell,
        if edgeChoiceValid A mode i s t c ∧ extra s t c ∧
          omissionOfPerm P J F.ell (if source then c.1 else c.2.1) = O then
          ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0) =
        if edgeChoiceValid A mode i s t c ∧ extra s t c then
          ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0 := by
    by_cases hv : edgeChoiceValid A mode i s t c
    · by_cases he : extra s t c
      · simp [hv, he]
      · simp [hv, he]
    · simp [hv]
  calc
    _ = D⁻¹ * ∑ O : OmissionChoices P (J + F.ell) F.ell,
        D * edgeSymmetryFactor P (J + F.ell) *
          ∑ c : EdgeChoice A s,
            if edgeChoiceValid A mode i s t c ∧ extra s t c ∧
              omissionOfPerm P J F.ell (if source then c.1 else c.2.1) = O then
              ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0 := by
        rfl
    _ = edgeSymmetryFactor P (J + F.ell) *
        ∑ O : OmissionChoices P (J + F.ell) F.ell,
          ∑ c : EdgeChoice A s,
            if edgeChoiceValid A mode i s t c ∧ extra s t c ∧
              omissionOfPerm P J F.ell (if source then c.1 else c.2.1) = O then
              ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0 := by
        calc
          _ = ∑ O : OmissionChoices P (J + F.ell) F.ell,
              D⁻¹ * (D * edgeSymmetryFactor P (J + F.ell) *
                ∑ c : EdgeChoice A s,
                  if edgeChoiceValid A mode i s t c ∧ extra s t c ∧
                    omissionOfPerm P J F.ell (if source then c.1 else c.2.1) = O then
                    ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0) := by
            rw [Finset.mul_sum]
          _ = ∑ O : OmissionChoices P (J + F.ell) F.ell,
              edgeSymmetryFactor P (J + F.ell) *
                ∑ c : EdgeChoice A s,
                  if edgeChoiceValid A mode i s t c ∧ extra s t c ∧
                    omissionOfPerm P J F.ell (if source then c.1 else c.2.1) = O then
                    ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0 := by
            grind
          _ = _ := (Finset.mul_sum _ _ _).symm
    _ = edgeSymmetryFactor P (J + F.ell) *
        ∑ c : EdgeChoice A s,
          ∑ O : OmissionChoices P (J + F.ell) F.ell,
            if edgeChoiceValid A mode i s t c ∧ extra s t c ∧
              omissionOfPerm P J F.ell (if source then c.1 else c.2.1) = O then
              ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0 := by
        congr 1
        exact Finset.sum_comm
    _ = _ := by
        grind

end

section
variable {A : Model F P J m} {s : P.MemoryState (J + F.ell)} (c : EdgeChoice A s)

def edgeHasPromotion  :=
  ∃ g, c.2.2.2.2.2.1 g ≠ ∅

def edgeHasStore  :=
  ∃ g, c.2.2.2.2.1 g ≠ ∅

def edgeHasStoreOnly  :=
  edgeHasStore c ∧ ¬ edgeHasPromotion c

end

end

abbrev EdgeTransferContext {F } {P } {J m }
    (A : Model F P J m) :=
  Fin A.patternCount × P.Aux J × P.BigPermutations (J + F.ell)

theorem omissionOfPerm_combinePermutations {P } {J ell }
    (πB) (πS) :
    omissionOfPerm P J ell (combinePermutations P πB πS) = omissionOfSmallPerm P J ell πS := by
  funext g
  apply Subtype.ext
  simp [omissionOfPerm, omissionOfSmallPerm, combinePermutations, g.property]

section
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

/-- For a fixed omission, a pattern/auxiliary/big-permutation context and a
small source fiber are exactly one full source-permutation fiber. -/
noncomputable def edgeContextOmissionEquiv (A : Model F P J m) (O : OmissionChoices P (J + F.ell) F.ell) :
    (Σ _ : EdgeTransferContext A, OmissionSmallFiber P J F.ell O) ≃
      Fin A.patternCount × P.Aux J × OmissionAssignmentFiber P J F.ell O where
  toFun x :=
    Prod.mk x.1.1 (Prod.mk x.1.2.1
      ⟨combinePermutations P x.1.2.2 x.2.1, by
        rw [omissionOfPerm_combinePermutations]
        exact x.2.2⟩)
  invFun y :=
    let z := omissionAssignmentFiberSplitEquiv P J F.ell O y.2.2
    Sigma.mk (Prod.mk y.1 (Prod.mk y.2.1 z.1)) z.2
  left_inv := by
    rintro ⟨⟨v, ⟨u, πB⟩⟩, ⟨πS, hπS⟩⟩
    have hB : (fun g : P.BigGroup => combinePermutations P πB πS g.val) = πB := by
      funext g
      simp [combinePermutations, g.property]
    have hS : (fun g : P.SmallGroup => combinePermutations P πB πS g.val) = πS := by
      funext g
      simp [combinePermutations, g.property]
    have hfiber :
        omissionAssignmentFiberSplitEquiv P J F.ell O
          ⟨combinePermutations P πB πS, by
            rw [omissionOfPerm_combinePermutations]
            exact hπS⟩ = (πB, ⟨πS, hπS⟩) := by
      apply Prod.ext
      · change (fun g : P.BigGroup => combinePermutations P πB πS g.val) = πB
        exact hB
      · apply Subtype.ext
        change (fun g : P.SmallGroup => combinePermutations P πB πS g.val) = πS
        exact hS
    dsimp
    rw [hfiber]
  right_inv := by
    rintro ⟨v, ⟨u, ⟨π, hπ⟩⟩⟩
    have hsplit := (omissionAssignmentFiberSplitEquiv P J F.ell O).left_inv ⟨π, hπ⟩
    have hperm := congrArg Subtype.val hsplit
    dsimp
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · apply Subtype.ext
        exact hperm

section
variable {n : ℕ} (A : Model F P J m) (r : MemoryParameters F) (theta : ℝ) (i : Fin n) (ctx : EdgeTransferContext A) (O : OmissionChoices P (J + F.ell) F.ell) [Fintype (OmissionSmallFiber P J F.ell O)] (s t : P.MemoryState (J + F.ell))

/-- Promotion summands with the pattern, auxiliary tuple and source big
permutation fixed. -/
def promotionContextKernel  :=
  Fintype.card (OmissionChoices P (J + F.ell) F.ell) *
    edgeSymmetryFactor P (J + F.ell) *
      ∑ πS : OmissionSmallFiber P J F.ell O,
        ∑ τ : P.Permutations (J + F.ell),
          ∑ tr : TransferChoice s,
            let c : EdgeChoice A s :=
              (combinePermutations P ctx.2.2 πS.1, τ, ctx.1, ctx.2.1, tr)
            if edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c then
              ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0

/-- Store-only summands with the pattern, auxiliary tuple and target big
permutation fixed. -/
def storeOnlyContextKernel  :=
  Fintype.card (OmissionChoices P (J + F.ell) F.ell) *
    edgeSymmetryFactor P (J + F.ell) *
      ∑ π : P.Permutations (J + F.ell),
        ∑ τS : OmissionSmallFiber P J F.ell O,
          ∑ tr : TransferChoice s,
            let c : EdgeChoice A s :=
              (π, combinePermutations P ctx.2.2 τS.1, ctx.1, ctx.2.1, tr)
            if edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c then
              ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0

end

end

abbrev EdgeContextChoice {F } {P } {J m }
    (A : Model F P J m) (s : P.MemoryState (J + F.ell))
    (O) :=
  Σ _ : EdgeTransferContext A,
    OmissionSmallFiber P J F.ell O ×
      P.Permutations (J + F.ell) × TransferChoice s

section
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

section
variable (A : Model F P J m) (s : P.MemoryState (J + F.ell)) (O : OmissionChoices P (J + F.ell) F.ell)

/-- Full edge choices in an omission fiber are the same data as a fixed
pattern/auxiliary/big-permutation context, a small omission fiber, and the
remaining target-permutation and transfer choices. -/
noncomputable def edgeChoiceContextEquiv :
    EdgeContextChoice A s O ≃
      {c : EdgeChoice A s // omissionOfPerm P J F.ell c.1 = O} where
  toFun x :=
    let c : EdgeChoice A s :=
      Prod.mk (combinePermutations P x.1.2.2 x.2.1.1)
        (Prod.mk x.2.2.1
          (Prod.mk x.1.1 (Prod.mk x.1.2.1 x.2.2.2)))
    ⟨c, by
      change omissionOfPerm P J F.ell (combinePermutations P x.1.2.2 x.2.1.1) = O
      rw [omissionOfPerm_combinePermutations]
      exact x.2.1.2⟩
  invFun y :=
    let c := y.1
    let z := (edgeContextOmissionEquiv A O).symm
      (Prod.mk c.2.2.1 (Prod.mk c.2.2.2.1 (Subtype.mk c.1 y.2)))
    Sigma.mk z.1 (Prod.mk z.2 (Prod.mk c.2.1 c.2.2.2.2))
  left_inv := by
    intro x
    have hctx := (edgeContextOmissionEquiv A O).left_inv (Sigma.mk x.1 x.2.1)
    exact congrArg
      (fun z : Σ c : EdgeTransferContext A, OmissionSmallFiber P J F.ell O =>
        (Sigma.mk z.1 (Prod.mk z.2 x.2.2) : EdgeContextChoice A s O)) hctx
  right_inv := by
    rintro ⟨c, hO⟩
    let q : Fin A.patternCount × P.Aux J × OmissionAssignmentFiber P J F.ell O :=
      Prod.mk c.2.2.1 (Prod.mk c.2.2.2.1 (Subtype.mk c.1 hO))
    have hctx := (edgeContextOmissionEquiv A O).right_inv q
    have hv := congrArg Prod.fst hctx
    have hrest := congrArg Prod.snd hctx
    have hu := congrArg Prod.fst hrest
    have hsource := congrArg Subtype.val (congrArg Prod.snd hrest)
    dsimp
    apply Subtype.ext
    apply Prod.ext
    · exact hsource
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · exact hv
        · apply Prod.ext
          · exact hu
          · rfl

/-- Swapping the endpoint permutations carries a source-omission fiber to a
target-omission fiber. -/
noncomputable def edgeChoiceSourceTargetSwapEquiv :
    {c : EdgeChoice A s // omissionOfPerm P J F.ell c.1 = O} ≃
      {c : EdgeChoice A s // omissionOfPerm P J F.ell c.2.1 = O} where
  toFun y :=
    ⟨(y.1.2.1, y.1.1, y.1.2.2), by
      grind⟩
  invFun y :=
    ⟨(y.1.2.1, y.1.1, y.1.2.2), by
      grind⟩
  left_inv := by
    grind
  right_inv := by
    grind

/-- Reindex edge choices by fixing the target-side big permutation and its
small omission fiber. -/
noncomputable def edgeChoiceTargetContextEquiv  :=
  (edgeChoiceContextEquiv A s O).trans (edgeChoiceSourceTargetSwapEquiv A s O)

end

section
variable {n : ℕ} (A : Model F P J m)

section
variable (r : MemoryParameters F) (theta : ℝ) (i : Fin n)

section
variable (O : OmissionChoices P (J + F.ell) F.ell) [Fintype (OmissionSmallFiber P J F.ell O)] (s t : P.MemoryState (J + F.ell))

/-- Summing the promotion contexts at a fixed source omission reconstructs
the corresponding omission-restricted edge kernel. -/
theorem promotionContextKernel_sum :
    ∑ ctx : EdgeTransferContext A,
      promotionContextKernel A r theta i ctx O s t =
      omissionRestrictedAbsoluteKernel A n r.rho theta i .dirty true O
        (fun _ _ c => edgeHasPromotion c) s t := by
  classical
  let pred : EdgeChoice A s → Prop :=
    fun c => omissionOfPerm P J F.ell c.1 = O
  let f : EdgeChoice A s → ℝ := fun c =>
    if edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c then
      ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0
  let : Fintype (EdgeContextChoice A s O) := by
    dsimp [EdgeContextChoice]
    infer_instance
  have hctx :
      ∑ ctx : EdgeTransferContext A,
        ∑ πS : OmissionSmallFiber P J F.ell O,
          ∑ τ : P.Permutations (J + F.ell),
            ∑ tr : TransferChoice s,
              f (edgeChoiceContextEquiv A s O
                ⟨ctx, (πS, (τ, tr))⟩).1 =
      ∑ ctx : EdgeTransferContext A,
        ∑ πS : OmissionSmallFiber P J F.ell O,
          ∑ τ : P.Permutations (J + F.ell),
            ∑ tr : TransferChoice s,
              let c : EdgeChoice A s :=
                (combinePermutations P ctx.2.2 πS.1, τ, ctx.1, ctx.2.1, tr)
              if edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c then
                ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0 := by
    apply Finset.sum_congr rfl
    intro ctx hctx
    apply Finset.sum_congr rfl
    intro πS hπS
    apply Finset.sum_congr rfl
    intro τ hτ
    apply Finset.sum_congr rfl
    intro tr htr
    dsimp [edgeChoiceContextEquiv, f]
  have hsumExplicit :
      (∑ ctx : EdgeTransferContext A,
        ∑ πS : OmissionSmallFiber P J F.ell O,
          ∑ τ : P.Permutations (J + F.ell),
            ∑ tr : TransferChoice s,
              let c : EdgeChoice A s :=
                (combinePermutations P ctx.2.2 πS.1, τ, ctx.1, ctx.2.1, tr)
              if edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c then
                ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0) =
      ∑ c : EdgeChoice A s,
        if edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c ∧ pred c then
          ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0 :=
    hctx.trans (by
        calc
          _ = _ := show ∑ ctx : EdgeTransferContext A, ∑ πS : OmissionSmallFiber P J F.ell O, ∑ τ : P.Permutations (J + F.ell), ∑ tr : TransferChoice s, f (edgeChoiceContextEquiv A s O ⟨ctx, ⟨πS, ⟨τ, tr⟩⟩⟩).1 = ∑ x : EdgeContextChoice A s O, f (edgeChoiceContextEquiv A s O x).1 by
                    calc
                      _ = ∑ ctx : EdgeTransferContext A,
                            ∑ q : OmissionSmallFiber P J F.ell O ×
                              P.Permutations (J + F.ell) × TransferChoice s,
                              f (edgeChoiceContextEquiv A s O ⟨ctx, q⟩).1 := by
                            apply Finset.sum_congr rfl
                            intro ctx hctx
                            calc
                              _ = ∑ πS : OmissionSmallFiber P J F.ell O,
                                    ∑ q : P.Permutations (J + F.ell) × TransferChoice s,
                                      f (edgeChoiceContextEquiv A s O
                                        ⟨ctx, (πS, q)⟩).1 := by
                                    apply Finset.sum_congr rfl
                                    intro πS hπS
                                    rw [Fintype.sum_prod_type]
                              _ = ∑ q : OmissionSmallFiber P J F.ell O ×
                                      P.Permutations (J + F.ell) × TransferChoice s,
                                    f (edgeChoiceContextEquiv A s O ⟨ctx, q⟩).1 := by
                                    rw [Fintype.sum_prod_type]
                      _ = _ := by rw [Fintype.sum_sigma]
          _ = ∑ y : {c : EdgeChoice A s // pred c}, f y.1 := by
                apply Fintype.sum_equiv (edgeChoiceContextEquiv A s O)
                intro x
                rfl
          _ = _ := show ∑ y : {c : EdgeChoice A s // pred c}, f y.1 = ∑ c : EdgeChoice A s, if pred c then f c else 0 by
              calc
                _ = _ := by simp
                _ = _ :=
                  Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := pred) f
                _ = _ := by
                  rw [Finset.sum_filter]
          _ = _ := by
                apply Finset.sum_congr rfl
                intro c hc
                by_cases hp : pred c <;> simp [hp, f])
  unfold promotionContextKernel omissionRestrictedAbsoluteKernel
  calc
    _ = _ := by
          rw [← Finset.mul_sum]
    _ = _ := by
          exact congrArg
            (fun x =>
              Fintype.card (OmissionChoices P (J + F.ell) F.ell) *
                edgeSymmetryFactor P (J + F.ell) * x)
            hsumExplicit
    _ = _ := rfl

theorem storeOnlyContextKernel_sum :
    ∑ ctx : EdgeTransferContext A,
      storeOnlyContextKernel A r theta i ctx O s t =
      omissionRestrictedAbsoluteKernel A n r.rho theta i .dirty false O
        (fun _ _ c => edgeHasStoreOnly c) s t := by
  classical
  let pred : EdgeChoice A s → Prop :=
    fun c => omissionOfPerm P J F.ell c.2.1 = O
  let f : EdgeChoice A s → ℝ := fun c =>
    if edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c then
      ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0
  let : Fintype (EdgeContextChoice A s O) := by
    infer_instance
  have hctx :
      ∑ ctx : EdgeTransferContext A,
        ∑ τS : OmissionSmallFiber P J F.ell O,
          ∑ π : P.Permutations (J + F.ell),
            ∑ tr : TransferChoice s,
              f (edgeChoiceTargetContextEquiv A s O
                ⟨ctx, (τS, (π, tr))⟩).1 =
      ∑ ctx : EdgeTransferContext A,
        ∑ τS : OmissionSmallFiber P J F.ell O,
          ∑ π : P.Permutations (J + F.ell),
            ∑ tr : TransferChoice s,
              let c : EdgeChoice A s :=
                (π, combinePermutations P ctx.2.2 τS.1, ctx.1, ctx.2.1, tr)
              if edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c then
                ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0 := by
    apply Finset.sum_congr rfl
    intro ctx hctx
    apply Finset.sum_congr rfl
    intro τS hτS
    apply Finset.sum_congr rfl
    intro π hπ
    apply Finset.sum_congr rfl
    intro tr htr
    dsimp [edgeChoiceTargetContextEquiv, edgeChoiceSourceTargetSwapEquiv,
      edgeChoiceContextEquiv, f]
  have hsumExplicit :
      (∑ ctx : EdgeTransferContext A,
        ∑ τS : OmissionSmallFiber P J F.ell O,
          ∑ π : P.Permutations (J + F.ell),
            ∑ tr : TransferChoice s,
              let c : EdgeChoice A s :=
                (π, combinePermutations P ctx.2.2 τS.1, ctx.1, ctx.2.1, tr)
              if edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c then
                ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0) =
      ∑ c : EdgeChoice A s,
        if edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c ∧ pred c then
          ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0 :=
    hctx.trans (by
        calc
          _ = _ := show ∑ ctx : EdgeTransferContext A, ∑ τS : OmissionSmallFiber P J F.ell O, ∑ π : P.Permutations (J + F.ell), ∑ tr : TransferChoice s, f (edgeChoiceTargetContextEquiv A s O ⟨ctx, ⟨τS, ⟨π, tr⟩⟩⟩).1 = ∑ x : EdgeContextChoice A s O, f (edgeChoiceTargetContextEquiv A s O x).1 by
              calc
                _ = ∑ ctx : EdgeTransferContext A,
                      ∑ q : OmissionSmallFiber P J F.ell O ×
                        P.Permutations (J + F.ell) × TransferChoice s,
                        f (edgeChoiceTargetContextEquiv A s O ⟨ctx, q⟩).1 := by
                      apply Finset.sum_congr rfl
                      intro ctx hctx
                      calc
                        _ = ∑ τS : OmissionSmallFiber P J F.ell O,
                              ∑ q : P.Permutations (J + F.ell) × TransferChoice s,
                                f (edgeChoiceTargetContextEquiv A s O
                                  ⟨ctx, (τS, q)⟩).1 := by
                              apply Finset.sum_congr rfl
                              intro τS hτS
                              rw [Fintype.sum_prod_type]
                        _ = ∑ q : OmissionSmallFiber P J F.ell O ×
                                P.Permutations (J + F.ell) × TransferChoice s,
                              f (edgeChoiceTargetContextEquiv A s O ⟨ctx, q⟩).1 := by
                              rw [Fintype.sum_prod_type]
                _ = _ := by rw [Fintype.sum_sigma]
          _ = _ := by
                apply Fintype.sum_equiv (edgeChoiceTargetContextEquiv A s O)
                intro x
                rfl
          _ = _ := show ∑ y : {c : EdgeChoice A s // pred c}, f y.1 = ∑ c : EdgeChoice A s, if pred c then f c else 0 by
              calc
                _ = _ := by simp
                _ = _ :=
                  Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := pred) f
                _ = _ := by rw [Finset.sum_filter]
          _ = _ := by
                apply Finset.sum_congr rfl
                intro c hc
                by_cases hp : pred c <;> simp [hp, f])
  unfold storeOnlyContextKernel omissionRestrictedAbsoluteKernel
  calc
    _ = Fintype.card (OmissionChoices P (J + F.ell) F.ell) *
        edgeSymmetryFactor P (J + F.ell) *
        ∑ ctx : EdgeTransferContext A,
          ∑ τS : OmissionSmallFiber P J F.ell O,
            ∑ π : P.Permutations (J + F.ell),
              ∑ tr : TransferChoice s,
                let c : EdgeChoice A s :=
                    (π, combinePermutations P ctx.2.2 τS.1, ctx.1, ctx.2.1, tr)
                 if edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c then
                   ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0 := by
          rw [← Finset.mul_sum]
          apply congrArg
            (fun x =>
              Fintype.card (OmissionChoices P (J + F.ell) F.ell) *
                edgeSymmetryFactor P (J + F.ell) * x)
          apply Finset.sum_congr rfl
          intro ctx hctx
          rw [Finset.sum_comm]
    _ = _ := by
          exact congrArg
            (fun x =>
              Fintype.card (OmissionChoices P (J + F.ell) F.ell) *
                edgeSymmetryFactor P (J + F.ell) * x)
            hsumExplicit
    _ = _ := rfl

end

theorem promotionContextKernel_rowCost_le (ctx)
    (O)
    (s)
    (S)
    (hVlo : ∀ g, F.vMin ≤ P.V g)
    (hVpos : ∀ g, 0 < P.V g)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (htiltedSum : ∀ g : P.BigGroup, ∑ p : P.Prime g.val,
      tiltedMu F P n g.val p ≤ 2)
    (Cprom Csmall0)
    (hCprom : ∀ Z' a, a ≤ F.ell + m →
      Z' ^ a * r.rho ^ (Z' - a) ≤ Cprom)
    (hCsmall0 : ∀ Y, F.ell ≤ Y →
      Y ^ F.ell * F.q ^ (((Y - F.ell : ℕ) : ℝ) / 2) ≤ Csmall0) :
    ∑ t ∈ S, promotionContextKernel A r theta i ctx O s t *
        P.memoryWeight r.v t ≤
      Erdos821.P3Edge.patternSup A ctx.1 * (A.pattern ctx.1).auxMass ctx.2.1 *
        P.memoryWeight r.v s *
        (Erdos821.P3Edge.bigGroupConst F r m Cprom ^ Fintype.card P.BigGroup *
          max 1 (max 1 (F.vMin⁻¹ ^ (F.ell + m)) * Csmall0) ^
            Fintype.card P.SmallGroup) /
        Fintype.card (P.BigPermutations (J + F.ell)) := by
  classical
  let v := ctx.1
  let u := ctx.2.1
  let πB := ctx.2.2
  let D : ℝ := Fintype.card (OmissionChoices P (J + F.ell) F.ell)
  let H : ℝ := edgeSymmetryFactor P (J + F.ell)
  have hpoint (πS : OmissionSmallFiber P J F.ell O)
      (τ : P.Permutations (J + F.ell)) :
      (∑ tr : TransferChoice s,
        ∑ t ∈ S,
          if edgeChoiceValid A .dirty i s t
              (combinePermutations P πB πS.1, τ, v, u, tr) ∧
              edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
            ‖edgeChoiceCoefficient A n r.rho theta i s t
              (combinePermutations P πB πS.1, τ, v, u, tr)‖ *
              P.memoryWeight r.v t else 0) ≤
        fixedContextRowCost A r n theta i v u s
          (combinePermutations P πB πS.1) τ S := by
    unfold fixedContextRowCost
    apply Finset.sum_le_sum
    intro tr htr
    apply Finset.sum_le_sum
    intro t ht
    let c : EdgeChoice A s :=
      (combinePermutations P πB πS.1, τ, v, u, tr)
    have hweight : 0 ≤ P.memoryWeight r.v t :=
      (Erdos821.P3Edge.memoryWeight_pos r t).le
    by_cases hdirty : edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c
    · have hall : edgeChoiceValid A .all i s t c := by
        rcases hdirty.1 with ⟨hraw, hmode⟩
        exact ⟨hraw, by simp [transferModeAccept]⟩
      grind
    · simp only [c, ite_eq_right hdirty]
      positivity
  calc
    _ = _ := by
        unfold promotionContextKernel
        have hMul (t : P.MemoryState (J + F.ell)) :
            (∑ πS : OmissionSmallFiber P J F.ell O,
              ∑ τ : P.Permutations (J + F.ell),
                ∑ tr : TransferChoice s,
                  if edgeChoiceValid A .dirty i s t
                      (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                      edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                    ‖edgeChoiceCoefficient A n r.rho theta i s t
                      (combinePermutations P πB πS.1, τ, v, u, tr)‖ else 0) *
              P.memoryWeight r.v t =
            ∑ πS : OmissionSmallFiber P J F.ell O,
              ∑ τ : P.Permutations (J + F.ell),
                ∑ tr : TransferChoice s,
                  if edgeChoiceValid A .dirty i s t
                      (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                      edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                    ‖edgeChoiceCoefficient A n r.rho theta i s t
                      (combinePermutations P πB πS.1, τ, v, u, tr)‖ *
                      P.memoryWeight r.v t else 0 := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro πS hπS
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro τ hτ
          rw [Finset.sum_mul]
          grind
        calc
          _ = D * H *
                ∑ t ∈ S,
                  ∑ πS : OmissionSmallFiber P J F.ell O,
                    ∑ τ : P.Permutations (J + F.ell),
                      ∑ tr : TransferChoice s,
                        if edgeChoiceValid A .dirty i s t
                            (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                            edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                          ‖edgeChoiceCoefficient A n r.rho theta i s t
                            (combinePermutations P πB πS.1, τ, v, u, tr)‖ *
                            P.memoryWeight r.v t else 0 := by
              calc
                _ = ∑ t ∈ S, D * H *
                      ∑ πS : OmissionSmallFiber P J F.ell O,
                        ∑ τ : P.Permutations (J + F.ell),
                          ∑ tr : TransferChoice s,
                            if edgeChoiceValid A .dirty i s t
                                (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                                edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                              ‖edgeChoiceCoefficient A n r.rho theta i s t
                                (combinePermutations P πB πS.1, τ, v, u, tr)‖ *
                                P.memoryWeight r.v t else 0 := by
                    apply Finset.sum_congr rfl
                    intro t ht
                    calc
                      _ = D * H *
                            ((∑ πS : OmissionSmallFiber P J F.ell O,
                              ∑ τ : P.Permutations (J + F.ell),
                                ∑ tr : TransferChoice s,
                                  if edgeChoiceValid A .dirty i s t
                                      (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                                      edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                                    ‖edgeChoiceCoefficient A n r.rho theta i s t
                                      (combinePermutations P πB πS.1, τ, v, u, tr)‖ else 0) *
                              P.memoryWeight r.v t) := by ring
                      _ = D * H *
                            ∑ πS : OmissionSmallFiber P J F.ell O,
                              ∑ τ : P.Permutations (J + F.ell),
                                ∑ tr : TransferChoice s,
                                  if edgeChoiceValid A .dirty i s t
                                      (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                                      edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                                    ‖edgeChoiceCoefficient A n r.rho theta i s t
                                      (combinePermutations P πB πS.1, τ, v, u, tr)‖ *
                                      P.memoryWeight r.v t else 0 := by
                          exact congrArg (fun z : ℝ => D * H * z) (hMul t)
                _ = D * H *
                      ∑ t ∈ S,
                        ∑ πS : OmissionSmallFiber P J F.ell O,
                          ∑ τ : P.Permutations (J + F.ell),
                            ∑ tr : TransferChoice s,
                              if edgeChoiceValid A .dirty i s t
                                  (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                                  edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                                ‖edgeChoiceCoefficient A n r.rho theta i s t
                                  (combinePermutations P πB πS.1, τ, v, u, tr)‖ *
                                  P.memoryWeight r.v t else 0 := by
                    rw [Finset.mul_sum]
          _ = D * H *
                ∑ πS : OmissionSmallFiber P J F.ell O,
                  ∑ τ : P.Permutations (J + F.ell),
                    ∑ tr : TransferChoice s,
                      ∑ t ∈ S,
                        if edgeChoiceValid A .dirty i s t
                            (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                            edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                          ‖edgeChoiceCoefficient A n r.rho theta i s t
                            (combinePermutations P πB πS.1, τ, v, u, tr)‖ *
                            P.memoryWeight r.v t else 0 := by
              congr 1
              calc
                _ = _ := Finset.sum_comm
                _ = _ := by
                    apply Finset.sum_congr rfl
                    intro πS hπS
                    exact Finset.sum_comm
                _ = _ := by
                    apply Finset.sum_congr rfl
                    intro πS hπS
                    apply Finset.sum_congr rfl
                    intro τ hτ
                    exact Finset.sum_comm
    _ ≤ _ := show D * H * ( ∑ πS : OmissionSmallFiber P J F.ell O, ∑ τ : P.Permutations (J + F.ell), ∑ tr : TransferChoice s, ∑ t ∈ S, if edgeChoiceValid A .dirty i s t (combinePermutations P πB πS.1, τ, v, u, tr) ∧ edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then ‖edgeChoiceCoefficient A n r.rho theta i s t (combinePermutations P πB πS.1, τ, v, u, tr)‖ * P.memoryWeight r.v t else 0) ≤ D * H * ∑ πS : OmissionSmallFiber P J F.ell O, ∑ τ : P.Permutations (J + F.ell), fixedContextRowCost A r n theta i v u s (combinePermutations P πB πS.1) τ S by
        apply mul_le_mul_of_nonneg_left _ (by
            dsimp [D, H]
            exact mul_nonneg (Nat.cast_nonneg _) (edgeSymmetryFactor_nonneg P _))
        apply Finset.sum_le_sum
        intro πS hπS
        apply Finset.sum_le_sum
        intro τ hτ
        exact hpoint πS τ
    _ ≤ _ := by
        simpa [D, H] using by
            let C : ℝ := Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u *
              P.memoryWeight r.v s *
                (Erdos821.P3Edge.bigGroupConst F r m Cprom ^ Fintype.card P.BigGroup *
                  max 1 (max 1 (F.vMin⁻¹ ^ (F.ell + m)) * Csmall0) ^
                    Fintype.card P.SmallGroup)
            have hterm (πS : OmissionSmallFiber P J F.ell O)
                (τ : P.Permutations (J + F.ell)) :
                fixedContextRowCost A r n theta i v u s
                  (combinePermutations P πB πS.1) τ S ≤ C := by
              simpa [C] using fixedContextRowCost_le A r n theta i v u s
                _ τ S hVlo hVpos htilted htiltedSum
                Cprom Csmall0 hCprom hCsmall0
            simpa [C] using omissionSmallFiberAverage_le P J F.ell O πB
              (fun π τ => fixedContextRowCost A r n theta i v u s π τ S) C hterm

end

section
variable (rho theta : ℝ) (i : Fin n) (s t : P.MemoryState (J + F.ell))

theorem absoluteDirty_choice_split (c) :
    (if edgeChoiceValid A .dirty i s t c then
        ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0) =
      (if edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c then
        ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0) +
      if edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c then
        ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0 := by
  classical
  by_cases hv : edgeChoiceValid A .dirty i s t c
  · by_cases hp : edgeHasPromotion c
    · simp [hv, hp, edgeHasStoreOnly]
    · simp [hv, hp, ((show edgeChoiceValid A .dirty i s t c ↔ rawEdgeValid A (A.pattern c.2.2.1) (edgeForward i) c.2.2.2.1 (permuteActive c.1 s) (permuteActive c.2.1 t) c.2.2.2.2 ∧ (edgeHasStore c ∨ edgeHasPromotion c) by simp [edgeChoiceValid, transferModeAccept, edgeHasStore, edgeHasPromotion, exists_or]).mp hv).2.resolve_right hp, edgeHasStoreOnly]
  grind

theorem absoluteMemoryEdgeKernel_dirty_split :
    absoluteMemoryEdgeKernel A n rho theta i .dirty s t =
      edgeSymmetryFactor P (J + F.ell) *
        ∑ c : EdgeChoice A s,
          (if edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c then
            ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0) +
        edgeSymmetryFactor P (J + F.ell) *
        ∑ c : EdgeChoice A s,
          if edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c then
            ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0 := by
  classical
  unfold absoluteMemoryEdgeKernel
  rw [show (∑ c : EdgeChoice A s, if edgeChoiceValid A .dirty i s t c then ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0) = ∑ c : EdgeChoice A s, ((if edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c then ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0) + if edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c then ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0) by grind [absoluteDirty_choice_split], Finset.sum_add_distrib, mul_add]

/-- The promotion part averaged over its source omission. -/
def promotionOmissionAverageKernel  :=
  (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ)⁻¹ *
    ∑ O : OmissionChoices P (J + F.ell) F.ell,
      omissionRestrictedAbsoluteKernel A n rho theta i .dirty true O
        (fun _ _ c => edgeHasPromotion c) s t

/-- The store-only part averaged over its target omission. -/
def storeOnlyOmissionAverageKernel  :=
  (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ)⁻¹ *
    ∑ O : OmissionChoices P (J + F.ell) F.ell,
      omissionRestrictedAbsoluteKernel A n rho theta i .dirty false O
        (fun _ _ c => edgeHasStoreOnly c) s t

end

end

end

section
variable {α : Type*}

/-- Finite-support weighted Schur bound, without a finiteness assumption on α. -/
theorem normBound_of_finiteSchur (mass w : α → ℝ)
    (K : α → α → ℝ) (R C)
    (hm : ∀ a, 0 ≤ mass a) (hw : ∀ a, 0 < w a)
    (hK : ∀ a b, 0 ≤ K a b) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hrow : ∀ a t, ∑ b ∈ t, K a b * w b ≤ R * w a)
    (hcol : ∀ b s, ∑ a ∈ s, mass a * K a b * w a ≤ C * mass b * w b) :
    NormBound mass (fun a b => (K a b : ℂ)) (Real.sqrt (R * C)) := by
  classical
  intro s t f g
  let U : ℝ := ∑ a ∈ s, mass a * ‖f a‖ ^ 2
  let V : ℝ := ∑ b ∈ t, mass b * ‖g b‖ ^ 2
  let S : Finset (α × α) := s.product t
  let rho (u : α × α) : ℝ := mass u.1 * K u.1 u.2 * ‖f u.1‖ * ‖g u.2‖
  let FF (u : α × α) : ℝ :=
    mass u.1 * K u.1 u.2 * w u.2 / w u.1 * ‖f u.1‖ ^ 2
  let GG (u : α × α) : ℝ :=
    mass u.1 * K u.1 u.2 * w u.1 / w u.2 * ‖g u.2‖ ^ 2
  have hU : 0 ≤ U := Finset.sum_nonneg (fun a _ => mul_nonneg (hm a) (sq_nonneg _))
  have hV : 0 ≤ V := Finset.sum_nonneg (fun b _ => mul_nonneg (hm b) (sq_nonneg _))
  have hFF (u : α × α) : 0 ≤ FF u :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (hm u.1) (hK u.1 u.2))
      (hw u.2).le) (hw u.1).le) (sq_nonneg _)
  have hGG (u : α × α) : 0 ≤ GG u :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (hm u.1) (hK u.1 u.2))
      (hw u.1).le) (hw u.2).le) (sq_nonneg _)
  have hsq (u : α × α) : rho u ^ 2 = FF u * GG u := by
    grind
  have hGs : ∑ u ∈ S, GG u ≤ C * V := by
    calc
      ∑ u ∈ S, GG u = ∑ a ∈ s, ∑ b ∈ t, GG (a, b) := Finset.sum_product s t GG
      _ = ∑ b ∈ t, ∑ a ∈ s, GG (a, b) := Finset.sum_comm
      _ ≤ ∑ b ∈ t, C * (mass b * ‖g b‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro b _
        have hb : 0 ≤ ‖g b‖ ^ 2 / w b := div_nonneg (sq_nonneg _) (hw b).le
        calc
          _ = ‖g b‖ ^ 2 / w b * ∑ a ∈ s, mass a * K a b * w a := by
            rw [Finset.mul_sum]
            grind
          _ ≤ ‖g b‖ ^ 2 / w b * (C * mass b * w b) :=
            mul_le_mul_of_nonneg_left (hcol b s) hb
          _ = C * (mass b * ‖g b‖ ^ 2) := by
            grind
      _ = C * V := (Finset.mul_sum t (fun b => mass b * ‖g b‖ ^ 2) C).symm
  have hcs : (∑ u ∈ S, rho u) ^ 2 ≤ (∑ u ∈ S, FF u) * ∑ u ∈ S, GG u :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (fun u _ => hFF u) (fun u _ => hGG u) (fun u _ => (hsq u).le)
  have hnormEntry (a b : α) :
      ‖(mass a : ℂ) * star (f a) * (K a b : ℂ) * g b‖ = rho (a, b) := by
    simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hm a), abs_of_nonneg (hK a b)]
    ring
  have hnorm :
      ‖∑ a ∈ s, ∑ b ∈ t, (mass a : ℂ) * star (f a) * (K a b : ℂ) * g b‖ ≤
        ∑ u ∈ S, rho u := by
    calc
      _ ≤ _ := norm_sum_le _ _
      _ ≤ _ :=
        Finset.sum_le_sum (fun a _ => norm_sum_le _ _)
      _ = _ := by
        grind
      _ = _ := (Finset.sum_product s t rho).symm
  have hpos : 0 ≤ ∑ u ∈ S, rho u := Finset.sum_nonneg (fun u _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (hm u.1) (hK u.1 u.2)) (norm_nonneg _))
      (norm_nonneg _))
  let B : ℝ := Real.sqrt (R * C) * Real.sqrt U * Real.sqrt V
  have hB : 0 ≤ B := by positivity
  have hfinal :
      ‖∑ a ∈ s, ∑ b ∈ t, (mass a : ℂ) * star (f a) * (K a b : ℂ) * g b‖ ^ 2 ≤ B ^ 2 := by
    calc
      _ ≤ (∑ u ∈ S, rho u) ^ 2 := (sq_le_sq₀ (norm_nonneg _) hpos).mpr hnorm
      _ ≤ (∑ u ∈ S, FF u) * ∑ u ∈ S, GG u := hcs
      _ ≤ R * U * (C * V) := mul_le_mul (by
          calc
            ∑ u ∈ S, FF u = ∑ a ∈ s, ∑ b ∈ t, FF (a, b) := Finset.sum_product s t FF
            _ ≤ ∑ a ∈ s, R * (mass a * ‖f a‖ ^ 2) := by
              apply Finset.sum_le_sum
              intro a _
              have ha : 0 ≤ mass a * ‖f a‖ ^ 2 / w a :=
                div_nonneg (mul_nonneg (hm a) (sq_nonneg _)) (hw a).le
              calc
                _ = mass a * ‖f a‖ ^ 2 / w a * ∑ b ∈ t, K a b * w b := by
                  rw [Finset.mul_sum]
                  grind
                _ ≤ mass a * ‖f a‖ ^ 2 / w a * (R * w a) :=
                  mul_le_mul_of_nonneg_left (hrow a t) ha
                _ = R * (mass a * ‖f a‖ ^ 2) := by
                  grind
            _ = R * U := (Finset.mul_sum s (fun a => mass a * ‖f a‖ ^ 2) R).symm) hGs
        (Finset.sum_nonneg (fun u _ => hGG u)) (mul_nonneg hR hU)
      _ = _ := (show B ^ 2 = R * U * (C * V) by
          dsimp only [B]
          simp only [mul_pow, Real.sq_sqrt (mul_nonneg hR hC), Real.sq_sqrt hU,
            Real.sq_sqrt hV]
          ring).symm
  nlinarith

/-- Finite sums of kernels add their finite-support operator bounds. -/
theorem normBound_fintype_sum {κ } [Fintype κ]
    (mass) (K : κ → α → α → ℂ) (C : κ → ℝ)
    (hK : ∀ j, NormBound mass (K j) (C j)) :
    NormBound mass (fun a b => ∑ j, K j a b) (∑ j, C j) := by
  classical
  intro s t f g
  have hentry (a b : α) :
      (mass a : ℂ) * star (f a) * (∑ j, K j a b) * g b =
        ∑ j, (mass a : ℂ) * star (f a) * K j a b * g b := by
    calc
      _ = (mass a : ℂ) * star (f a) * ((∑ j, K j a b) * g b) := by ring
      _ = (mass a : ℂ) * star (f a) * ∑ j, K j a b * g b := by rw [Finset.sum_mul]
      _ = ∑ j, (mass a : ℂ) * star (f a) * (K j a b * g b) := by
        rw [Finset.mul_sum]
      _ = ∑ j, (mass a : ℂ) * star (f a) * K j a b * g b := by
        grind
  have hsum :
      ∑ a ∈ s, ∑ b ∈ t,
        (mass a : ℂ) * star (f a) * (∑ j, K j a b) * g b =
        ∑ j, ∑ a ∈ s, ∑ b ∈ t,
          (mass a : ℂ) * star (f a) * K j a b * g b := by
    calc
      _ = ∑ a ∈ s, ∑ b ∈ t, ∑ j,
            (mass a : ℂ) * star (f a) * K j a b * g b := by
          grind
      _ = _ := by
          apply Finset.sum_congr rfl
          intro a ha
          exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  calc
    _ = ‖∑ j, ∑ a ∈ s, ∑ b ∈ t,
          (mass a : ℂ) * star (f a) * K j a b * g b‖ := by grind
    _ ≤ _ := norm_sum_le _ _
    _ ≤ _ :=
      Finset.sum_le_sum (fun j hj => hK j s t f g)
    _ = (∑ j, C j) * Real.sqrt (∑ a ∈ s, mass a * ‖f a‖ ^ 2) *
          Real.sqrt (∑ b ∈ t, mass b * ‖g b‖ ^ 2) := by
      calc
        _ = ∑ j, C j * (Real.sqrt (∑ a ∈ s, mass a * ‖f a‖ ^ 2) *
              Real.sqrt (∑ b ∈ t, mass b * ‖g b‖ ^ 2)) := by
          grind
        _ = (∑ j, C j) *
              (Real.sqrt (∑ a ∈ s, mass a * ‖f a‖ ^ 2) *
                Real.sqrt (∑ b ∈ t, mass b * ‖g b‖ ^ 2)) := by
          rw [← Finset.sum_mul]
        _ = _ := by ring

section
variable {Ω κ : Type*} [Fintype Ω] [Fintype κ] (mass w : α → ℝ) (K : κ → Ω → α → α → ℝ) (bad : κ → α → Ω → Prop) (R C : κ → ℝ) (B : ℕ) (hm : ∀ a, 0 ≤ mass a) (hw : ∀ a, 0 < w a) (hK : ∀ j ω a b, 0 ≤ K j ω a b) (hR : ∀ j, 0 ≤ R j) (hC : ∀ j, 0 ≤ C j) (hD : 0 < (Fintype.card Ω : ℝ)) (hrow : ∀ j a ω t, ∑ b ∈ t, K j ω a b * w b ≤ R j * w a) (hcol : ∀ j b ω s, ∑ a ∈ s, mass a * K j ω a b * w a ≤ C j * mass b * w b)
include w hm hw hK hR hC hD hrow hcol

/-- Contextwise sparse-row gains survive summation over a finite family of edge contexts. -/
theorem normBound_sum_contexts_sparseRows
    (hbad : ∀ j a, (Finset.univ.filter (bad j a)).card ≤ B)
    (hzero : ∀ j a ω, ¬ bad j a ω → ∀ b, K j ω a b = 0) :
    NormBound mass
      (fun a b => ∑ j,
        ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω, K j ω a b : ℝ))
      (∑ j, Real.sqrt (R j * (B / Fintype.card Ω) * C j)) := by
  classical
  apply normBound_fintype_sum mass
    _
    _
  intro j
  have hR := (hR j)
  classical
  let d : ℝ := (Fintype.card Ω : ℝ)
  let δ : ℝ := B / d
  let Kavg : α → α → ℝ := fun a b => d⁻¹ * ∑ ω, (K j) ω a b
  have hdinv := (inv_nonneg.mpr (show 0 < d by omega).le)
  have hKavg (a b : α) : 0 ≤ Kavg a b :=
    mul_nonneg hdinv (Finset.sum_nonneg fun ω _ => (hK j) ω a b)
  have hrowAvg (a : α) (t : Finset α) :
      ∑ b ∈ t, Kavg a b * w b ≤ R j * δ * w a := by
    let S : Finset Ω := Finset.univ.filter ((bad j) a)
    calc
      _ = _ := by
          calc
            _ = ∑ b ∈ t, d⁻¹ * ((∑ ω, (K j) ω a b) * w b) := by
              grind
            _ = _ := (Finset.mul_sum _ _ _).symm
            _ = d⁻¹ * ∑ b ∈ t, ∑ ω, (K j) ω a b * w b := by
              congr 1
              apply Finset.sum_congr rfl
              intro b hb
              rw [Finset.sum_mul]
            _ = d⁻¹ * ∑ ω, ∑ b ∈ t, (K j) ω a b * w b := by
              congr 1
              exact Finset.sum_comm
            _ = d⁻¹ * ∑ ω ∈ S, ∑ b ∈ t, (K j) ω a b * w b := by
              congr 1
              symm
              apply Finset.sum_subset (by simp)
              intro ω hω hωS
              have hnot : ¬ (bad j) a ω := by grind
              simp [show ∀ b, (K j) ω a b = 0 by grind]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
          calc
            _ ≤ ∑ ω ∈ S, R j * w a :=
              Finset.sum_le_sum (fun ω hω => (hrow j) a ω t)
            _ = (S.card : ℝ) * (R j * w a) := by simp
            _ ≤ (B : ℝ) * (R j * w a) := by
              apply mul_le_mul_of_nonneg_right _ (mul_nonneg hR (hw a).le)
              exact_mod_cast show S.card ≤ B by simpa [S] using (hbad j) a) hdinv
      _ = _ := by
        ring
  have hcolAvg (b : α) (s : Finset α) :
      ∑ a ∈ s, mass a * Kavg a b * w a ≤ C j * mass b * w b := by
    have hterm (a : α) :
        mass a * Kavg a b * w a = d⁻¹ * ∑ ω, mass a * (K j) ω a b * w a := by
      calc
        _ = d⁻¹ * (mass a * (∑ ω, (K j) ω a b) * w a) := by
          ring
        _ = d⁻¹ * ∑ ω, mass a * (K j) ω a b * w a := by
          congr 1
          rw [Finset.mul_sum, Finset.sum_mul]
    have hrewrite :
        ∑ a ∈ s, mass a * Kavg a b * w a =
          d⁻¹ * ∑ ω, ∑ a ∈ s, mass a * (K j) ω a b * w a := by
      calc
        _ = ∑ a ∈ s, d⁻¹ * ∑ ω, mass a * (K j) ω a b * w a := by
          grind
        _ = _ :=
          (Finset.mul_sum _ _ _).symm
        _ = _ := by
          congr 1
          exact Finset.sum_comm
    have hsum :
        ∑ ω, ∑ a ∈ s, mass a * (K j) ω a b * w a ≤
          (Fintype.card Ω : ℝ) * (C j * mass b * w b) := by
      calc
        _ ≤ _ :=
          Finset.sum_le_sum (fun ω _ => (hcol j) b ω s)
        _ = _ := by simp
    calc
      _ = _ := hrewrite
      _ ≤ d⁻¹ * ((Fintype.card Ω : ℝ) * (C j * mass b * w b)) := by
        gcongr
      _ = C j * mass b * w b := by
        grind
  have hRavg : 0 ≤ R j * δ := mul_nonneg hR (by positivity)
  simpa [Kavg, d, δ] using
    normBound_of_finiteSchur mass w Kavg (R j * δ) (C j) hm hw hKavg hRavg (hC j)
      hrowAvg hcolAvg

/-- Contextwise sparse-column gains survive summation over a finite family of edge contexts. -/
theorem normBound_sum_contexts_sparseCols
    (hbad : ∀ j b, (Finset.univ.filter (bad j b)).card ≤ B)
    (hzero : ∀ j b ω, ¬ bad j b ω → ∀ a, K j ω a b = 0) :
    NormBound mass
      (fun a b => ∑ j,
        ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω, K j ω a b : ℝ))
      (∑ j, Real.sqrt (R j * (C j * (B / Fintype.card Ω)))) := by
  classical
  apply normBound_fintype_sum mass
    _
    _
  intro j
  have hC := (hC j)
  classical
  let d : ℝ := (Fintype.card Ω : ℝ)
  let δ : ℝ := B / d
  let Kavg : α → α → ℝ := fun a b => d⁻¹ * ∑ ω, (K j) ω a b
  have hdinv := inv_nonneg.mpr (show 0 < d by omega).le
  have hKavg (a b : α) : 0 ≤ Kavg a b :=
    mul_nonneg hdinv (Finset.sum_nonneg fun ω _ => (hK j) ω a b)
  have hrowAvg (a : α) (t : Finset α) :
      ∑ b ∈ t, Kavg a b * w b ≤ R j * w a := by
    calc
      _ = _ := by
          calc
            _ = ∑ b ∈ t, d⁻¹ * ((∑ ω, (K j) ω a b) * w b) := by
              grind
            _ = _ := (Finset.mul_sum _ _ _).symm
            _ = d⁻¹ * ∑ b ∈ t, ∑ ω, (K j) ω a b * w b := by
              congr 1
              apply Finset.sum_congr rfl
              intro b hb
              rw [Finset.sum_mul]
            _ = d⁻¹ * ∑ ω, ∑ b ∈ t, (K j) ω a b * w b := by
              congr 1
              exact Finset.sum_comm
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left (by
            calc
              _ ≤ ∑ ω, R j * w a := Finset.sum_le_sum (fun ω _ => (hrow j) a ω t)
              _ = (Fintype.card Ω : ℝ) * (R j * w a) := by simp) hdinv
      _ = _ := by
        grind
  have hcolAvg (b : α) (s : Finset α) :
      ∑ a ∈ s, mass a * Kavg a b * w a ≤ C j * δ * mass b * w b := by
    let S : Finset Ω := Finset.univ.filter ((bad j) b)
    have hrewrite :
        ∑ a ∈ s, mass a * Kavg a b * w a =
          d⁻¹ * ∑ ω ∈ S, ∑ a ∈ s, mass a * (K j) ω a b * w a := by
      have hterm (a : α) :
          mass a * Kavg a b * w a = d⁻¹ * ∑ ω, mass a * (K j) ω a b * w a := by
        calc
          _ = d⁻¹ * (mass a * (∑ ω, (K j) ω a b) * w a) := by
            ring
          _ = d⁻¹ * ∑ ω, mass a * (K j) ω a b * w a := by
            congr 1
            rw [Finset.mul_sum, Finset.sum_mul]
      calc
        _ = ∑ a ∈ s, d⁻¹ * ∑ ω, mass a * (K j) ω a b * w a := by
          grind
        _ = _ :=
          (Finset.mul_sum _ _ _).symm
        _ = d⁻¹ * ∑ ω, ∑ a ∈ s, mass a * (K j) ω a b * w a := by
          congr 1
          exact Finset.sum_comm
        _ = _ := by
          congr 1
          symm
          apply Finset.sum_subset (by simp)
          intro ω hω hωS
          have hnot : ¬ (bad j) b ω := by grind
          simp [show ∀ a, (K j) ω a b = 0 by grind]
    calc
      _ = _ := hrewrite
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left (by
            calc
              _ ≤ _ :=
                Finset.sum_le_sum (fun ω hω => (hcol j) b ω s)
              _ = (S.card : ℝ) * (C j * mass b * w b) := by simp
              _ ≤ (B : ℝ) * (C j * mass b * w b) := by
                apply mul_le_mul_of_nonneg_right _
                  (mul_nonneg (mul_nonneg hC (hm b)) (hw b).le)
                exact_mod_cast show S.card ≤ B by simpa [S] using (hbad j) b) hdinv
      _ = _ := by
        ring
  have hCavg : 0 ≤ C j * δ := mul_nonneg hC (by positivity)
  simpa [Kavg, d, δ] using
    normBound_of_finiteSchur mass w Kavg (R j) (C j * δ) hm hw hKavg (hR j) hCavg
      hrowAvg hcolAvg

end

section
variable (mass : α → ℝ) (K : α → α → ℂ)

/-- Pointwise domination by a nonnegative kernel preserves its finite-support
operator norm bound. -/
theorem normBound_of_pointwise_domination (H : α → α → ℝ) (C)
    (hm : ∀ a, 0 ≤ mass a) (hH : ∀ a b, 0 ≤ H a b)
    (hdom : ∀ a b, ‖K a b‖ ≤ H a b)
    (hbound : NormBound mass (fun a b => (H a b : ℂ)) C) :
    NormBound mass K C := by
  classical
  intro s t f g
  let f' : α → ℂ := fun a => (‖f a‖)
  let g' : α → ℂ := fun b => (‖g b‖)
  have hterm (a b : α) :
      ‖(mass a : ℂ) * star (f a) * K a b * g b‖ ≤
        mass a * ‖f a‖ * H a b * ‖g b‖ := by
    simp only [norm_mul, norm_star, show ‖(mass a : ℂ)‖ = mass a by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hm a)]]
    calc
      _ = mass a * ‖f a‖ * ‖K a b‖ * ‖g b‖ := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left (hdom a b)
            (mul_nonneg (hm a) (norm_nonneg (f a)))
        positivity
  have htri :
      ‖∑ a ∈ s, ∑ b ∈ t,
          (mass a : ℂ) * star (f a) * K a b * g b‖ ≤
        ∑ a ∈ s, ∑ b ∈ t, mass a * ‖f a‖ * H a b * ‖g b‖ := by
    calc
      _ ≤ _ := norm_sum_le _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro a ha
        calc
          _ ≤ _ := norm_sum_le _ _
          _ ≤ _ := Finset.sum_le_sum (fun b hb => hterm a b)
  have hbase := hbound s t f' g'
  rw [show ∑ a ∈ s, ∑ b ∈ t, (mass a : ℂ) * star (f' a) * H a b * g' b = ((∑ a ∈ s, ∑ b ∈ t, mass a * ‖f a‖ * H a b * ‖g b‖ : ℝ) : ℂ) by simp [f', g'], show ‖((∑ a ∈ s, ∑ b ∈ t, mass a * ‖f a‖ * H a b * ‖g b‖ : ℝ) : ℂ)‖ = ∑ a ∈ s, ∑ b ∈ t, mass a * ‖f a‖ * H a b * ‖g b‖ by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
      apply Finset.sum_nonneg
      intro a ha
      apply Finset.sum_nonneg
      intro b hb
      exact mul_nonneg (mul_nonneg (mul_nonneg (hm a) (norm_nonneg (f a)))
        (hH a b)) (norm_nonneg (g b)))]] at hbase
  exact htri.trans (by simpa [f', g', Complex.norm_real, Real.norm_eq_abs] using hbase)

/-- Combine two positive omission-sector norm bounds before domination. -/
theorem normBound_of_two_positive_dominations (K₁ K₂ : α → α → ℝ)
    (C₁ C₂) (hm : ∀ a, 0 ≤ mass a)
    (hK₁ : ∀ a b, 0 ≤ K₁ a b) (hK₂ : ∀ a b, 0 ≤ K₂ a b)
    (hdom : ∀ a b, ‖K a b‖ ≤ K₁ a b + K₂ a b)
    (h₁ : NormBound mass (fun a b => (K₁ a b : ℂ)) C₁)
    (h₂ : NormBound mass (fun a b => (K₂ a b : ℂ)) C₂) :
    NormBound mass K (C₁ + C₂) := normBound_of_pointwise_domination mass K _
    _ hm (fun a b => add_nonneg (hK₁ a b) (hK₂ a b)) hdom (by
        have hadd := Erdos821.S2Core.normBound_add mass
          (fun a b => (K₁ a b : ℂ)) (fun a b => (K₂ a b : ℂ)) C₁ C₂ h₁ h₂
        simpa [Complex.ofReal_add] using hadd)

end

end

variable {F : FixedData} {P : PrimeGroups} {J m n : ℕ} (A : Model F P J m)

section
variable (r : MemoryParameters F) (theta : ℝ) (i : Fin n) (ctx : EdgeTransferContext A) (O : OmissionChoices P (J + F.ell) F.ell)

section
variable (t : P.MemoryState (J + F.ell)) (S : Finset (P.MemoryState (J + F.ell))) (hVlo : ∀ g : P.Group, F.vMin ≤ P.V g) (hVhi : ∀ g : P.Group, P.V g ≤ F.vMax) (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p) (htiltedSum : ∀ g : P.BigGroup, ∑ p : P.Prime g.val, tiltedMu F P n g.val p ≤ 2) (Cprom Csmall0 : ℝ) (hCprom : ∀ Z' a : ℕ, a ≤ F.ell + m → (Z' : ℝ) ^ a * r.rho ^ (Z' - a) ≤ Cprom) (hCsmall0 : ∀ Y : ℕ, F.ell ≤ Y → (Y : ℝ) ^ F.ell * F.q ^ ((((Y - F.ell : ℕ)) : ℝ) / 2) ≤ Csmall0)
include hVlo hVhi htilted htiltedSum hCprom hCsmall0

/-- The store-only context inherits the conditioned column bound by expanding
the transfer choice into its literal reversed retrieval data. -/
theorem storeOnlyContextKernel_columnCost_le :
    ∑ s ∈ S, P.memoryMass F J n s *
        storeOnlyContextKernel A r theta i ctx O s t * P.memoryWeight r.v s ≤
      Erdos821.P3Edge.patternSup A ctx.1 *
        (A.pattern ctx.1).auxMass ctx.2.1 * P.memoryMass F J n t *
        P.memoryWeight r.v t *
        (Erdos821.P3Edge.colRevConst F m ^ Fintype.card P.BigGroup *
          Erdos821.P3Edge.bigGroupConst F r m Cprom ^ Fintype.card P.BigGroup *
          max 1 (max 1 (F.vMin⁻¹ ^ (F.ell + m)) * Csmall0) ^
            Fintype.card P.SmallGroup) /
        Fintype.card (P.BigPermutations (J + F.ell)) := by
  classical
  let v := ctx.1
  let u := ctx.2.1
  let πB := ctx.2.2
  let D : ℝ := Fintype.card (OmissionChoices P (J + F.ell) F.ell)
  let H : ℝ := edgeSymmetryFactor P (J + F.ell)
  have hmass (s : P.MemoryState (J + F.ell)) :
      0 ≤ P.memoryMass F J n s :=
    Erdos821.P3Edge.memoryMass_nonneg F J n (fun g =>
          lt_of_lt_of_le F.vMin_pos (hVlo g)) htilted s
  have hweight (s : P.MemoryState (J + F.ell)) :
      0 ≤ P.memoryWeight r.v s :=
    (Erdos821.P3Edge.memoryWeight_nonneg r s)
  have hinner (s : P.MemoryState (J + F.ell))
      (π : P.Permutations (J + F.ell))
      (τ : P.Permutations (J + F.ell)) :
      P.memoryMass F J n s *
          (∑ tr : TransferChoice s,
            if edgeChoiceValid A .dirty i s t (π, τ, v, u, tr) ∧
                edgeHasStoreOnly (π, τ, v, u, tr) then
              ‖edgeChoiceCoefficient A n r.rho theta i s t (π, τ, v, u, tr)‖
            else 0) * P.memoryWeight r.v s ≤
        ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
          ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
            Erdos821.P3Edge.colSourceMapSum F r n theta i A t π τ v u
              B A_retr s := by
    rw [Finset.mul_sum, Finset.sum_mul]
    unfold TransferChoice Erdos821.P3Edge.colSourceMapSum
    rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro B hB
    rw [Fintype.sum_sigma]
    apply Finset.sum_le_sum
    intro A_retr hA
    apply Finset.sum_le_sum
    intro f hf
    let tr : TransferChoice s := (B, ⟨A_retr, f⟩)
    by_cases hc : edgeChoiceValid A .dirty i s t (π, τ, v, u, tr) ∧
        edgeHasStoreOnly (π, τ, v, u, tr)
    · simp [tr, hc, show edgeChoiceValid A .all i s t (π, τ, v, u, tr) by
          rcases hc.1 with ⟨hraw, _⟩
          exact ⟨hraw, by simp [transferModeAccept]⟩]
    · simp only [tr, ite_eq_right hc]
      by_cases hall : edgeChoiceValid A .all i s t (π, τ, v, u, tr)
      · have hall' : edgeChoiceValid A .all i s t
            (π, τ, v, u, B, ⟨A_retr, f⟩) := by grind
        simp only [ite_eq_left hall']
        simpa using mul_nonneg (mul_nonneg (hmass s)
          (norm_nonneg (edgeChoiceCoefficient A n r.rho theta i s t
            (π, τ, v, u, B, ⟨A_retr, f⟩)))) (hweight s)
      grind
  have hpoint (s : P.MemoryState (J + F.ell)) :
      P.memoryMass F J n s * storeOnlyContextKernel A r theta i ctx O s t *
          P.memoryWeight r.v s ≤
        D * H *
          ∑ π : P.Permutations (J + F.ell),
            ∑ τS : OmissionSmallFiber P J F.ell O,
              ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                  Erdos821.P3Edge.colSourceMapSum F r n theta i A t π
                    (combinePermutations P πB τS.1) v u B A_retr s := by
    unfold storeOnlyContextKernel
    calc
      _ = _ := by
          calc
            _ = D * H *
                (P.memoryMass F J n s *
                  (∑ π : P.Permutations (J + F.ell),
                    ∑ τS : OmissionSmallFiber P J F.ell O,
                      ∑ tr : TransferChoice s,
                        if edgeChoiceValid A .dirty i s t
                            (π, combinePermutations P πB τS.1, v, u, tr) ∧
                            edgeHasStoreOnly (π, combinePermutations P πB τS.1, v, u, tr) then
                          ‖edgeChoiceCoefficient A n r.rho theta i s t
                            (π, combinePermutations P πB τS.1, v, u, tr)‖ else 0) *
                  P.memoryWeight r.v s) := by ring
            _ = _ := by
                apply congrArg (fun z : ℝ => D * H * z)
                rw [Finset.mul_sum, Finset.sum_mul]
            _ = _ := by
                apply congrArg (fun z => D * H * z)
                apply Finset.sum_congr rfl
                intro π hπ
                rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (edgeSymmetryFactor_nonneg P _))
          apply Finset.sum_le_sum
          intro π hπ
          apply Finset.sum_le_sum
          intro τS hτS
          exact hinner s π _
  exact (show ∑ s ∈ S, P.memoryMass F J n s * storeOnlyContextKernel A r theta i ctx O s t * P.memoryWeight r.v s ≤ D * H * ∑ π : P.Permutations (J + F.ell), ∑ τS : OmissionSmallFiber P J F.ell O, fixedContextColumnCost A r n theta i v u t π (combinePermutations P πB τS.1) S by
      have hReorder :
          ∑ s ∈ S,
            ∑ π : P.Permutations (J + F.ell),
              ∑ τS : OmissionSmallFiber P J F.ell O,
                ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                  ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                    Erdos821.P3Edge.colSourceMapSum F r n theta i A t π
                      (combinePermutations P πB τS.1) v u B A_retr s =
          ∑ π : P.Permutations (J + F.ell),
            ∑ τS : OmissionSmallFiber P J F.ell O,
              ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                  ∑ s ∈ S,
                    Erdos821.P3Edge.colSourceMapSum F r n theta i A t π
                      (combinePermutations P πB τS.1) v u B A_retr s := by
        calc
          _ = _ :=
              Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl
              intro π hπ
              exact Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl
              intro π hπ
              apply Finset.sum_congr rfl
              intro τS hτS
              exact Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl
              intro π hπ
              apply Finset.sum_congr rfl
              intro τS hτS
              apply Finset.sum_congr rfl
              intro B hB
              exact Finset.sum_comm
      calc
        _ ≤ ∑ s ∈ S,
            D * H *
              ∑ π : P.Permutations (J + F.ell),
                ∑ τS : OmissionSmallFiber P J F.ell O,
                  ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                    ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                      Erdos821.P3Edge.colSourceMapSum F r n theta i A t π
                        (combinePermutations P πB τS.1) v u B A_retr s :=
              Finset.sum_le_sum (fun s hs => hpoint s)
        _ = _ := by
            rw [← Finset.mul_sum]
            exact congrArg (fun z => D * H * z) (by
              calc
                _ = _ := hReorder
                _ = _ := by simp [fixedContextColumnCost])).trans (show (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ) * edgeSymmetryFactor P (J + F.ell) * ∑ π : P.Permutations (J + F.ell), ∑ τS : OmissionSmallFiber P J F.ell O, fixedContextColumnCost A r n theta i v u t π (combinePermutations P πB τS.1) S ≤ Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u * P.memoryMass F J n t * P.memoryWeight r.v t * (Erdos821.P3Edge.colRevConst F m ^ Fintype.card P.BigGroup * Erdos821.P3Edge.bigGroupConst F r m Cprom ^ Fintype.card P.BigGroup * max 1 (max 1 (F.vMin⁻¹ ^ (F.ell + m)) * Csmall0) ^ Fintype.card P.SmallGroup) / (Fintype.card (P.BigPermutations (J + F.ell)) : ℝ) by
                    let C : ℝ := Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u *
                      P.memoryMass F J n t * P.memoryWeight r.v t *
                        (Erdos821.P3Edge.colRevConst F m ^ Fintype.card P.BigGroup *
                          Erdos821.P3Edge.bigGroupConst F r m Cprom ^ Fintype.card P.BigGroup *
                          max 1 (max 1 (F.vMin⁻¹ ^ (F.ell + m)) * Csmall0) ^
                            Fintype.card P.SmallGroup)
                    have hterm (τS : OmissionSmallFiber P J F.ell O)
                        (π : P.Permutations (J + F.ell)) :
                        fixedContextColumnCost A r n theta i v u t π
                          (combinePermutations P πB τS.1) S ≤ C := by
                      simpa [C] using fixedContextColumnCost_le A r n theta i v u t π
                        _ S hVlo hVhi htilted htiltedSum
                        Cprom Csmall0 hCprom hCsmall0
                    simpa [C] using omissionSmallFiberTargetAverage_le P J F.ell O πB
                      (fun π τ => fixedContextColumnCost A r n theta i v u t π τ S) C hterm)

/-- Promotion contexts have the complementary column bound: after fixing a
source omission, use the literal reversed retrieval estimate for each endpoint
permutation pair, then average the source small-omission fiber. -/
theorem promotionContextKernel_columnCost_le :
    ∑ s ∈ S, P.memoryMass F J n s * promotionContextKernel A r theta i ctx O s t *
        P.memoryWeight r.v s ≤
      Erdos821.P3Edge.patternSup A ctx.1 *
        (A.pattern ctx.1).auxMass ctx.2.1 * P.memoryMass F J n t *
        P.memoryWeight r.v t *
        (Erdos821.P3Edge.colRevConst F m ^ Fintype.card P.BigGroup *
          Erdos821.P3Edge.bigGroupConst F r m Cprom ^ Fintype.card P.BigGroup *
          max 1 (max 1 (F.vMin⁻¹ ^ (F.ell + m)) * Csmall0) ^
            Fintype.card P.SmallGroup) /
        Fintype.card (P.BigPermutations (J + F.ell)) := by
  classical
  let v := ctx.1
  let u := ctx.2.1
  let πB := ctx.2.2
  let D : ℝ := Fintype.card (OmissionChoices P (J + F.ell) F.ell)
  let H : ℝ := edgeSymmetryFactor P (J + F.ell)
  have hmass (s : P.MemoryState (J + F.ell)) : 0 ≤ P.memoryMass F J n s :=
    Erdos821.P3Edge.memoryMass_nonneg F J n (fun g =>
          lt_of_lt_of_le F.vMin_pos (hVlo g)) htilted s
  have hweight (s : P.MemoryState (J + F.ell)) : 0 ≤ P.memoryWeight r.v s :=
    Erdos821.P3Edge.memoryWeight_nonneg r s
  have hinner (s : P.MemoryState (J + F.ell))
      (πS : OmissionSmallFiber P J F.ell O)
      (τ : P.Permutations (J + F.ell)) :
      P.memoryMass F J n s *
          (∑ tr : TransferChoice s,
            if edgeChoiceValid A .dirty i s t
                (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
              ‖edgeChoiceCoefficient A n r.rho theta i s t
                (combinePermutations P πB πS.1, τ, v, u, tr)‖ else 0) *
          P.memoryWeight r.v s ≤
        ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
          ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
            Erdos821.P3Edge.colSourceMapSum F r n theta i A t
              (combinePermutations P πB πS.1) τ v u B A_retr s := by
    rw [Finset.mul_sum, Finset.sum_mul]
    unfold TransferChoice Erdos821.P3Edge.colSourceMapSum
    rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro B hB
    rw [Fintype.sum_sigma]
    apply Finset.sum_le_sum
    intro A_retr hA
    apply Finset.sum_le_sum
    intro f hf
    let tr : TransferChoice s := (B, ⟨A_retr, f⟩)
    by_cases hc : edgeChoiceValid A .dirty i s t
        (combinePermutations P πB πS.1, τ, v, u, tr) ∧
        edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr)
    · simp [tr, hc, show edgeChoiceValid A .all i s t (combinePermutations P πB πS.1, τ, v, u, tr) by
          rcases hc.1 with ⟨hraw, _⟩
          exact ⟨hraw, by simp [transferModeAccept]⟩]
    · simp only [tr, ite_eq_right hc]
      by_cases hall : edgeChoiceValid A .all i s t
          (combinePermutations P πB πS.1, τ, v, u, tr)
      · have hall' : edgeChoiceValid A .all i s t
            (combinePermutations P πB πS.1, τ, v, u, B, ⟨A_retr, f⟩) := by
          grind
        simp only [ite_eq_left hall']
        simpa using mul_nonneg (mul_nonneg (hmass s)
          (norm_nonneg (edgeChoiceCoefficient A n r.rho theta i s t
            (combinePermutations P πB πS.1, τ, v, u, B, ⟨A_retr, f⟩)))) (hweight s)
      grind
  have hpoint (s : P.MemoryState (J + F.ell)) :
      P.memoryMass F J n s * promotionContextKernel A r theta i ctx O s t *
          P.memoryWeight r.v s ≤
        D * H *
          ∑ πS : OmissionSmallFiber P J F.ell O,
            ∑ τ : P.Permutations (J + F.ell),
              ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                  Erdos821.P3Edge.colSourceMapSum F r n theta i A t
                    (combinePermutations P πB πS.1) τ v u B A_retr s := by
    unfold promotionContextKernel
    calc
      _ = _ := by
          calc
            _ = D * H * (P.memoryMass F J n s *
                (∑ πS : OmissionSmallFiber P J F.ell O,
                  ∑ τ : P.Permutations (J + F.ell),
                    ∑ tr : TransferChoice s,
                      if edgeChoiceValid A .dirty i s t
                          (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                          edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                        ‖edgeChoiceCoefficient A n r.rho theta i s t
                          (combinePermutations P πB πS.1, τ, v, u, tr)‖ else 0) *
                P.memoryWeight r.v s) := by ring
            _ = _ := congrArg (fun z => D * H * z) (show P.memoryMass F J n s * (∑ πS : OmissionSmallFiber P J F.ell O, ∑ τ : P.Permutations (J + F.ell), ∑ tr : TransferChoice s, if edgeChoiceValid A .dirty i s t (combinePermutations P πB πS.1, τ, v, u, tr) ∧ edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then ‖edgeChoiceCoefficient A n r.rho theta i s t (combinePermutations P πB πS.1, τ, v, u, tr)‖ else 0) * P.memoryWeight r.v s = ∑ πS : OmissionSmallFiber P J F.ell O, ∑ τ : P.Permutations (J + F.ell), P.memoryMass F J n s * (∑ tr : TransferChoice s, if edgeChoiceValid A .dirty i s t (combinePermutations P πB πS.1, τ, v, u, tr) ∧ edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then ‖edgeChoiceCoefficient A n r.rho theta i s t (combinePermutations P πB πS.1, τ, v, u, tr)‖ else 0) * P.memoryWeight r.v s by
                calc
                  _ = (∑ πS : OmissionSmallFiber P J F.ell O,
                        P.memoryMass F J n s *
                          ∑ τ : P.Permutations (J + F.ell),
                            ∑ tr : TransferChoice s,
                              if edgeChoiceValid A .dirty i s t
                                  (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                                  edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                                ‖edgeChoiceCoefficient A n r.rho theta i s t
                                  (combinePermutations P πB πS.1, τ, v, u, tr)‖ else 0) *
                        P.memoryWeight r.v s := by
                      rw [Finset.mul_sum]
                  _ = ∑ πS : OmissionSmallFiber P J F.ell O,
                        P.memoryMass F J n s *
                          (∑ τ : P.Permutations (J + F.ell),
                            ∑ tr : TransferChoice s,
                              if edgeChoiceValid A .dirty i s t
                                  (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                                  edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                                ‖edgeChoiceCoefficient A n r.rho theta i s t
                                  (combinePermutations P πB πS.1, τ, v, u, tr)‖ else 0) *
                          P.memoryWeight r.v s := by
                      rw [Finset.sum_mul]
                  _ = ∑ πS : OmissionSmallFiber P J F.ell O,
                        ∑ τ : P.Permutations (J + F.ell),
                          P.memoryMass F J n s *
                            (∑ tr : TransferChoice s,
                              if edgeChoiceValid A .dirty i s t
                                  (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                                  edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                                ‖edgeChoiceCoefficient A n r.rho theta i s t
                                  (combinePermutations P πB πS.1, τ, v, u, tr)‖ else 0) *
                            P.memoryWeight r.v s := by
                      apply Finset.sum_congr rfl
                      intro πS hπS
                      rw [Finset.mul_sum, Finset.sum_mul])
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (edgeSymmetryFactor_nonneg P _))
          apply Finset.sum_le_sum
          intro πS hπS
          apply Finset.sum_le_sum
          intro τ hτ
          exact hinner s πS τ
  have hsumBound :
      ∑ s ∈ S, P.memoryMass F J n s * promotionContextKernel A r theta i ctx O s t *
          P.memoryWeight r.v s ≤
        D * H *
          ∑ πS : OmissionSmallFiber P J F.ell O,
            ∑ τ : P.Permutations (J + F.ell),
              fixedContextColumnCost A r n theta i v u t
                (combinePermutations P πB πS.1) τ S := by
    have hReorder :
        ∑ s ∈ S,
          ∑ πS : OmissionSmallFiber P J F.ell O,
            ∑ τ : P.Permutations (J + F.ell),
              ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                  Erdos821.P3Edge.colSourceMapSum F r n theta i A t
                    (combinePermutations P πB πS.1) τ v u B A_retr s =
        ∑ πS : OmissionSmallFiber P J F.ell O,
          ∑ τ : P.Permutations (J + F.ell),
            ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
              ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                ∑ s ∈ S,
                  Erdos821.P3Edge.colSourceMapSum F r n theta i A t
                    (combinePermutations P πB πS.1) τ v u B A_retr s := by
      calc
        _ = _ :=
            Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl
            intro πS hπS
            exact Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl
            intro πS hπS
            apply Finset.sum_congr rfl
            intro τ hτ
            exact Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl
            intro πS hπS
            apply Finset.sum_congr rfl
            intro τ hτ
            apply Finset.sum_congr rfl
            intro B hB
            exact Finset.sum_comm
    calc
      _ ≤ ∑ s ∈ S,
          D * H *
            ∑ πS : OmissionSmallFiber P J F.ell O,
              ∑ τ : P.Permutations (J + F.ell),
                ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                  ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                    Erdos821.P3Edge.colSourceMapSum F r n theta i A t
                      (combinePermutations P πB πS.1) τ v u B A_retr s :=
            Finset.sum_le_sum (fun s hs => hpoint s)
      _ = _ := by
          rw [← Finset.mul_sum]
          exact congrArg (fun z => D * H * z) (by
            calc
              _ = _ := hReorder
              _ = _ := by simp [fixedContextColumnCost])
  linarith [omissionSmallFiberAverage_le P J F.ell O πB (fun π τ => fixedContextColumnCost A r n theta i v u t π τ S) (Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u * P.memoryMass F J n t * P.memoryWeight r.v t * (Erdos821.P3Edge.colRevConst F m ^ Fintype.card P.BigGroup * Erdos821.P3Edge.bigGroupConst F r m Cprom ^ Fintype.card P.BigGroup * max 1 (max 1 (F.vMin⁻¹ ^ (F.ell + m)) * Csmall0) ^ Fintype.card P.SmallGroup)) (fun πS τ => by simpa using fixedContextColumnCost_le A r n theta i v u t _ τ S hVlo hVhi htilted htiltedSum Cprom Csmall0 hCprom hCsmall0)]

end

set_option maxHeartbeats 1000000 in
/-- Store-only contexts have the complementary row bound by averaging the
target omission fiber after applying the literal fixed-pair row estimate. -/
theorem storeOnlyContextKernel_rowCost_le
    (s)
    (S)
    (hVlo : ∀ g, F.vMin ≤ P.V g)
    (hVpos : ∀ g, 0 < P.V g)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (htiltedSum : ∀ g : P.BigGroup, ∑ p : P.Prime g.val,
      tiltedMu F P n g.val p ≤ 2)
    (Cprom Csmall0)
    (hCprom : ∀ Z' a, a ≤ F.ell + m →
      Z' ^ a * r.rho ^ (Z' - a) ≤ Cprom)
    (hCsmall0 : ∀ Y, F.ell ≤ Y →
      Y ^ F.ell * F.q ^ (((Y - F.ell : ℕ) : ℝ) / 2) ≤ Csmall0) :
    ∑ t ∈ S, storeOnlyContextKernel A r theta i ctx O s t * P.memoryWeight r.v t ≤
      Erdos821.P3Edge.patternSup A ctx.1 * (A.pattern ctx.1).auxMass ctx.2.1 *
        P.memoryWeight r.v s *
        (Erdos821.P3Edge.bigGroupConst F r m Cprom ^ Fintype.card P.BigGroup *
          max 1 (max 1 (F.vMin⁻¹ ^ (F.ell + m)) * Csmall0) ^
            Fintype.card P.SmallGroup) /
        Fintype.card (P.BigPermutations (J + F.ell)) := by
  classical
  let v := ctx.1
  let u := ctx.2.1
  let πB := ctx.2.2
  let D : ℝ := Fintype.card (OmissionChoices P (J + F.ell) F.ell)
  let H : ℝ := edgeSymmetryFactor P (J + F.ell)
  have hfactor : 0 ≤ D * H := mul_nonneg (Nat.cast_nonneg _) (edgeSymmetryFactor_nonneg P _)
  have hMul (t : P.MemoryState (J + F.ell)) :
      (∑ π : P.Permutations (J + F.ell),
        ∑ τS : OmissionSmallFiber P J F.ell O,
          ∑ tr : TransferChoice s,
            if edgeChoiceValid A .dirty i s t
                (π, combinePermutations P πB τS.1, v, u, tr) ∧
                edgeHasStoreOnly (π, combinePermutations P πB τS.1, v, u, tr) then
              ‖edgeChoiceCoefficient A n r.rho theta i s t
                (π, combinePermutations P πB τS.1, v, u, tr)‖ else 0) *
          P.memoryWeight r.v t =
      ∑ π : P.Permutations (J + F.ell),
        ∑ τS : OmissionSmallFiber P J F.ell O,
          ∑ tr : TransferChoice s,
            if edgeChoiceValid A .dirty i s t
                (π, combinePermutations P πB τS.1, v, u, tr) ∧
                edgeHasStoreOnly (π, combinePermutations P πB τS.1, v, u, tr) then
              ‖edgeChoiceCoefficient A n r.rho theta i s t
                (π, combinePermutations P πB τS.1, v, u, tr)‖ * P.memoryWeight r.v t
            else 0 := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro π hπ
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro τS hτS
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro tr htr
    simp
  have hpoint (π : P.Permutations (J + F.ell))
      (τS : OmissionSmallFiber P J F.ell O) :
      (∑ tr : TransferChoice s,
        ∑ t ∈ S,
          if edgeChoiceValid A .dirty i s t
              (π, combinePermutations P πB τS.1, v, u, tr) ∧
              edgeHasStoreOnly (π, combinePermutations P πB τS.1, v, u, tr) then
            ‖edgeChoiceCoefficient A n r.rho theta i s t
              (π, combinePermutations P πB τS.1, v, u, tr)‖ *
              P.memoryWeight r.v t else 0) ≤
        fixedContextRowCost A r n theta i v u s π
          (combinePermutations P πB τS.1) S := by
    unfold fixedContextRowCost
    apply Finset.sum_le_sum
    intro tr htr
    apply Finset.sum_le_sum
    intro t ht
    let c : EdgeChoice A s :=
      (π, combinePermutations P πB τS.1, v, u, tr)
    have hweight' : 0 ≤ P.memoryWeight r.v t :=
      (Erdos821.P3Edge.memoryWeight_pos r t).le
    by_cases hsOnly : edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c
    · simp [c, hsOnly, show edgeChoiceValid A .all i s t c by
          rcases hsOnly.1 with ⟨hraw, _⟩
          exact ⟨hraw, by simp [transferModeAccept]⟩]
    · simp only [c, ite_eq_right hsOnly]
      positivity
  have hcompare :
      D * H *
          (∑ π : P.Permutations (J + F.ell),
            ∑ τS : OmissionSmallFiber P J F.ell O,
              ∑ tr : TransferChoice s,
                ∑ t ∈ S,
                  if edgeChoiceValid A .dirty i s t
                      (π, combinePermutations P πB τS.1, v, u, tr) ∧
                      edgeHasStoreOnly (π, combinePermutations P πB τS.1, v, u, tr) then
                    ‖edgeChoiceCoefficient A n r.rho theta i s t
                      (π, combinePermutations P πB τS.1, v, u, tr)‖ *
                      P.memoryWeight r.v t else 0) ≤
        D * H *
          ∑ π : P.Permutations (J + F.ell),
            ∑ τS : OmissionSmallFiber P J F.ell O,
              fixedContextRowCost A r n theta i v u s π
                (combinePermutations P πB τS.1) S := by
    apply mul_le_mul_of_nonneg_left _ hfactor
    apply Finset.sum_le_sum
    intro π hπ
    apply Finset.sum_le_sum
    intro τS hτS
    exact hpoint π τS
  calc
    _ = _ := by
        unfold storeOnlyContextKernel
        calc
          _ = ∑ t ∈ S,
              D * H *
                ((∑ π : P.Permutations (J + F.ell),
                  ∑ τS : OmissionSmallFiber P J F.ell O,
                    ∑ tr : TransferChoice s,
                      if edgeChoiceValid A .dirty i s t
                          (π, combinePermutations P πB τS.1, v, u, tr) ∧
                          edgeHasStoreOnly (π, combinePermutations P πB τS.1, v, u, tr) then
                        ‖edgeChoiceCoefficient A n r.rho theta i s t
                          (π, combinePermutations P πB τS.1, v, u, tr)‖ else 0) *
                  P.memoryWeight r.v t) := by
              apply Finset.sum_congr rfl
              intro t ht
              ring
          _ = D * H *
              ∑ t ∈ S,
                (∑ π : P.Permutations (J + F.ell),
                  ∑ τS : OmissionSmallFiber P J F.ell O,
                    ∑ tr : TransferChoice s,
                      if edgeChoiceValid A .dirty i s t
                          (π, combinePermutations P πB τS.1, v, u, tr) ∧
                          edgeHasStoreOnly (π, combinePermutations P πB τS.1, v, u, tr) then
                        ‖edgeChoiceCoefficient A n r.rho theta i s t
                          (π, combinePermutations P πB τS.1, v, u, tr)‖ else 0) *
                  P.memoryWeight r.v t := by
              rw [Finset.mul_sum]
          _ = D * H *
              ∑ t ∈ S,
                ∑ π : P.Permutations (J + F.ell),
                  ∑ τS : OmissionSmallFiber P J F.ell O,
                    ∑ tr : TransferChoice s,
                      if edgeChoiceValid A .dirty i s t
                          (π, combinePermutations P πB τS.1, v, u, tr) ∧
                          edgeHasStoreOnly (π, combinePermutations P πB τS.1, v, u, tr) then
                        ‖edgeChoiceCoefficient A n r.rho theta i s t
                          (π, combinePermutations P πB τS.1, v, u, tr)‖ *
                          P.memoryWeight r.v t else 0 := by
              congr 1
              apply Finset.sum_congr rfl
              intro t ht
              exact hMul t
          _ = _ := by
              congr 1
              calc
                _ = _ := Finset.sum_comm
                _ = _ := by
                    apply Finset.sum_congr rfl
                    intro π hπ
                    exact Finset.sum_comm
                _ = _ := by
                    apply Finset.sum_congr rfl
                    intro π hπ
                    apply Finset.sum_congr rfl
                    intro τS hτS
                    exact Finset.sum_comm
    _ ≤ _ := hcompare
    _ ≤ _ := by
        exact omissionSmallFiberTargetAverage_le P J F.ell O πB
              (fun π τ => fixedContextRowCost A r n theta i v u s π τ S)
              _
              (fun τS π => by
                simpa using fixedContextRowCost_le A r n theta i v u s π
                  _ S
                  hVlo hVpos htilted htiltedSum Cprom Csmall0 hCprom hCsmall0)

end

section
variable (i : Fin n) (ctx : EdgeTransferContext A)

def promotionContextBadOmission (s)
    (O)  :=
  ∃ idx,
    PromotionWitness A (A.pattern ctx.1) (edgeForward i) ctx.2.1 s ctx.2.2 idx O

def storeOnlyContextBadOmission (t)
    (O)  :=
  EdgeStoreOmissionWitness A i (A.pattern ctx.1) ctx.2.1 t ctx.2.2 O

end

variable (r : MemoryParameters F) (theta : ℝ) (i : Fin n) (s t : P.MemoryState (J + F.ell))

theorem promotionOmissionAverageKernel_context_sum :
    promotionOmissionAverageKernel A r.rho theta i s t =
      (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ)⁻¹ *
        ∑ ctx : EdgeTransferContext A,
          ∑ O : OmissionChoices P (J + F.ell) F.ell,
            promotionContextKernel A r theta i ctx O s t := by
  classical
  unfold promotionOmissionAverageKernel
  calc
    _ = (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ)⁻¹ *
        ∑ O : OmissionChoices P (J + F.ell) F.ell,
          ∑ ctx : EdgeTransferContext A,
            promotionContextKernel A r theta i ctx O s t := by
      grind [promotionContextKernel_sum]
    _ = _ := by
      congr 1
      exact Finset.sum_comm

theorem storeOnlyOmissionAverageKernel_context_sum :
    storeOnlyOmissionAverageKernel A r.rho theta i s t =
      (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ)⁻¹ *
        ∑ ctx : EdgeTransferContext A,
          ∑ O : OmissionChoices P (J + F.ell) F.ell,
            storeOnlyContextKernel A r theta i ctx O s t := by
  classical
  unfold storeOnlyOmissionAverageKernel
  calc
    _ = (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ)⁻¹ *
        ∑ O : OmissionChoices P (J + F.ell) F.ell,
          ∑ ctx : EdgeTransferContext A,
            storeOnlyContextKernel A r theta i ctx O s t := by
      grind [storeOnlyContextKernel_sum]
    _ = _ := by
      congr 1
      exact Finset.sum_comm
