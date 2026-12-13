module

public import Erdos821.S2.EdgeTasks
public import Erdos821.S2.CountableSchur
public import Erdos821.S2.MemoryIndices
public import Erdos821.S2.PhysicalCompatibility
public import Erdos821.Leaves
public import Erdos821.P3Edge.RowBound
public import Erdos821.P3Edge.ColumnBound
public import Erdos821.P3Edge.LargeX
public import Erdos821.P3Edge.Polylog
public import Erdos821.P3Edge.PromoBound
public import Erdos821.P3Edge.SmallFresh
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Rare

open Erdos821.Blueprint.Graph
open Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

private def fixedContextRowCost (A : Model F P J m) (r : MemoryParameters F) (n : ℕ)
    (theta : ℝ) (i : Fin n) (v : Fin A.patternCount) (u : P.Aux J)
    (s : P.MemoryState (J + F.ell)) (π τ : P.Permutations (J + F.ell))
    (S : Finset (P.MemoryState (J + F.ell))) : ℝ :=
  ∑ tr : TransferChoice s, ∑ t ∈ S,
    if edgeChoiceValid A .all i s t (π, τ, v, u, tr) then
      ‖edgeChoiceCoefficient A n r.rho theta i s t (π, τ, v, u, tr)‖ * P.memoryWeight r.v t
    else 0

private def fixedContextColumnCost (A : Model F P J m) (r : MemoryParameters F)
    (n : ℕ) (theta : ℝ) (i : Fin n) (v : Fin A.patternCount) (u : P.Aux J)
    (t : P.MemoryState (J + F.ell)) (π τ : P.Permutations (J + F.ell))
    (S : Finset (P.MemoryState (J + F.ell))) : ℝ :=
  ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
    ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
      ∑ s ∈ S, Erdos821.P3Edge.colSourceMapSum F r n theta i A t π τ v u B A_retr s

private lemma auxMass_nonneg {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (u : P.Aux J) (hVpos : ∀ g : P.Group, 0 < P.V g) : 0 ≤ ν.auxMass u :=
  Finset.prod_nonneg fun g _ => Finset.prod_nonneg fun j _ =>
    (Erdos821.P3Edge.mu_pos_of_V_pos g (hVpos g) (u g j)).le

private theorem fixedContextRowCost_le (A : Model F P J m) (r : MemoryParameters F)
    (n : ℕ) (theta : ℝ) (i : Fin n) (v : Fin A.patternCount)
    (u : P.Aux J) (s : P.MemoryState (J + F.ell))
    (π τ : P.Permutations (J + F.ell)) (S : Finset (P.MemoryState (J + F.ell)))
    (hVlo : ∀ g : P.Group, F.vMin ≤ P.V g) (hVpos : ∀ g : P.Group, 0 < P.V g)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (htiltedSum : ∀ g : P.BigGroup, ∑ p : P.Prime g.val, tiltedMu F P n g.val p ≤ 2)
    (Cprom Csmall0 : ℝ)
    (hCprom : ∀ Z' a : ℕ, a ≤ F.ell + m → (Z' : ℝ) ^ a * r.rho ^ (Z' - a) ≤ Cprom)
    (hCsmall0 : ∀ Y : ℕ, F.ell ≤ Y → (Y : ℝ) ^ F.ell * F.q ^ ((((Y - F.ell : ℕ)) : ℝ) / 2) ≤ Csmall0) :
    fixedContextRowCost A r n theta i v u s π τ S ≤
      Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u * P.memoryWeight r.v s *
        ((Erdos821.P3Edge.bigGroupConst F r m Cprom) ^ Fintype.card P.BigGroup *
          (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^ Fintype.card P.SmallGroup) := by
  classical
  let ss := permuteActive π s
  let delta := edgeDelta A (A.pattern v) (edgeForward i) ss.2.1 u
  let pref := Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u * P.memoryWeight r.v s
  have hpref : 0 ≤ pref := mul_nonneg (mul_nonneg (Erdos821.P3Edge.patternSup_nonneg A v)
    (auxMass_nonneg (A.pattern v) u hVpos)) (Erdos821.P3Edge.memoryWeight_pos r s).le
  have hT := Erdos821.P3Edge.sum_transfer_labels_le F r n Cprom Csmall0
    hCprom hCsmall0 hVlo htilted htiltedSum (A.pattern v) delta ss
  refine (Finset.sum_le_sum fun tr _ =>
    Erdos821.P3Edge.sum_target_for_choice_le r n theta i A s (π, τ, v, u, tr) S hVpos htilted).trans ?_
  dsimp only
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hT hpref

private theorem fixedContextColumnCost_le (A : Model F P J m) (r : MemoryParameters F)
    (n : ℕ) (theta : ℝ) (i : Fin n) (v : Fin A.patternCount) (u : P.Aux J)
    (t : P.MemoryState (J + F.ell)) (π τ : P.Permutations (J + F.ell))
    (S : Finset (P.MemoryState (J + F.ell)))
    (hVlo : ∀ g : P.Group, F.vMin ≤ P.V g) (hVhi : ∀ g : P.Group, P.V g ≤ F.vMax)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (htiltedSum : ∀ g : P.BigGroup, ∑ p : P.Prime g.val, tiltedMu F P n g.val p ≤ 2)
    (Cprom Csmall0 : ℝ)
    (hCprom : ∀ Z' a : ℕ, a ≤ F.ell + m → (Z' : ℝ) ^ a * r.rho ^ (Z' - a) ≤ Cprom)
    (hCsmall0 : ∀ Y : ℕ, F.ell ≤ Y → (Y : ℝ) ^ F.ell * F.q ^ ((((Y - F.ell : ℕ)) : ℝ) / 2) ≤ Csmall0) :
    fixedContextColumnCost A r n theta i v u t π τ S ≤
      Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u *
        P.memoryMass F J n t * P.memoryWeight r.v t *
        ((Erdos821.P3Edge.colRevConst F m) ^ Fintype.card P.BigGroup *
          (Erdos821.P3Edge.bigGroupConst F r m Cprom) ^ Fintype.card P.BigGroup *
          (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^ Fintype.card P.SmallGroup) := by
  classical
  have hVpos : ∀ g : P.Group, 0 < P.V g := fun g => lt_of_lt_of_le F.vMin_pos (hVlo g)
  let MW : ℝ := P.memoryMass F J n t * P.memoryWeight r.v t *
    Erdos821.P3Edge.colRevConst F m ^ Fintype.card P.BigGroup
  let pref : ℝ := Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u * MW
  have hPref : 0 ≤ pref := mul_nonneg (mul_nonneg (Erdos821.P3Edge.patternSup_nonneg A v)
    (auxMass_nonneg (A.pattern v) u hVpos))
    (mul_nonneg (mul_nonneg (Erdos821.P3Edge.memoryMass_nonneg F J n hVpos htilted t)
      (Erdos821.P3Edge.memoryWeight_pos r t).le) (pow_nonneg (Erdos821.P3Edge.colRevConst_pos F m).le _))
  have h1 : fixedContextColumnCost A r n theta i v u t π τ S ≤
      pref * ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
        ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
          ∑ a : P.Labels (J + F.ell),
            Erdos821.P3Edge.colLabelTerm F r n (A.pattern v)
              (-edgeDelta A (A.pattern v) (edgeForward i) (permuteActive τ t).2.1 u)
              (permuteActive τ t) A_retr B a := by
    unfold fixedContextColumnCost
    refine (Finset.sum_le_sum fun B _ => Finset.sum_le_sum fun A_retr _ => by
      simpa [pref, MW, mul_assoc, mul_left_comm, mul_comm] using
        Erdos821.P3Edge.sum_source_colSourceMapSum_le F r n theta i A
          hVlo hVhi htilted π τ v u B A_retr t S).trans_eq ?_
    simp_rw [← Finset.mul_sum]; dsimp only [pref, MW]; ring
  have hLabels := Erdos821.P3Edge.sum_colLabelTerm_le F r n Cprom Csmall0
    hCprom hCsmall0 hVlo htilted htiltedSum (A.pattern v)
    (-edgeDelta A (A.pattern v) (edgeForward i) (permuteActive τ t).2.1 u) (permuteActive τ t)
  exact (h1.trans (mul_le_mul_of_nonneg_left hLabels hPref)).trans_eq (by dsimp [pref, MW]; ring)

/-! ### Omission choices, small fibers, and symmetry normalization -/

private abbrev OmissionChoices (P : PrimeGroups) (M ell : ℕ) :=
  ∀ _ : P.SmallGroup, {S : Finset (Fin M) // S.card = ell}

private abbrev SmallPermutations (P : PrimeGroups) (M : ℕ) :=
  P.SmallGroup → Equiv.Perm (Fin M)

private def omissionTail (J ell : ℕ) : Finset (Fin (J + ell)) :=
  Finset.univ.image (Fin.natAdd J)

private lemma omissionTail_card (J ell : ℕ) : (omissionTail J ell).card = ell := by
  classical
  rw [omissionTail, Finset.card_image_of_injective _ (fun i j h => Fin.ext (by
    have := congrArg Fin.val h; simp only [Fin.natAdd] at this; omega))]
  simp

private def omissionSlotsFromPerm {J ell : ℕ} (π : Equiv.Perm (Fin (J + ell))) :
    Finset (Fin (J + ell)) := (omissionTail J ell).image π

private lemma omissionSlotsFromPerm_card {J ell : ℕ} (π : Equiv.Perm (Fin (J + ell))) :
    (omissionSlotsFromPerm π).card = ell := by
  classical
  rw [omissionSlotsFromPerm, Finset.card_image_of_injective _ π.injective, omissionTail_card]

private def omissionOfPerm (P : PrimeGroups) (J ell : ℕ)
    (π : P.Permutations (J + ell)) : OmissionChoices P (J + ell) ell :=
  fun g => ⟨omissionSlotsFromPerm (π g.val), omissionSlotsFromPerm_card (π g.val)⟩

private def omissionOfSmallPerm (P : PrimeGroups) (J ell : ℕ)
    (π : SmallPermutations P (J + ell)) : OmissionChoices P (J + ell) ell :=
  fun g => ⟨omissionSlotsFromPerm (π g), omissionSlotsFromPerm_card (π g)⟩

private abbrev OmissionSmallFiber (P : PrimeGroups) (J ell : ℕ)
    (O : OmissionChoices P (J + ell) ell) :=
  {π : SmallPermutations P (J + ell) // omissionOfSmallPerm P J ell π = O}

private lemma smallFlag_of_not_big (P : PrimeGroups) (g : P.Group)
    (h : ¬ P.big g = true) : P.big g = false := by
  cases hb : P.big g <;> simp_all

private def combinePermutations (P : PrimeGroups) {M : ℕ}
    (πB : P.BigPermutations M) (πS : SmallPermutations P M) : P.Permutations M :=
  fun g => if hb : P.big g = true then πB ⟨g, hb⟩ else πS ⟨g, smallFlag_of_not_big P g hb⟩

private lemma omissionOfPerm_combinePermutations (P : PrimeGroups) (J ell : ℕ)
    (πB : P.BigPermutations (J + ell)) (πS : SmallPermutations P (J + ell)) :
    omissionOfPerm P J ell (combinePermutations P πB πS) = omissionOfSmallPerm P J ell πS := by
  funext g; exact Subtype.ext (by simp [omissionOfPerm, omissionOfSmallPerm, combinePermutations, g.property])

private def permsSplitEquiv (P : PrimeGroups) (M : ℕ) :
    P.Permutations M ≃ P.BigPermutations M × SmallPermutations P M where
  toFun π := (fun g => π g.val, fun g => π g.val)
  invFun z := combinePermutations P z.1 z.2
  left_inv π := funext fun g => by by_cases hb : P.big g = true <;> simp [combinePermutations, hb]
  right_inv z := Prod.ext (funext fun g => by simp [combinePermutations, g.property])
    (funext fun g => by simp [combinePermutations, g.property])

private def smallPermSigmaEquiv (P : PrimeGroups) (J ell : ℕ) :
    (Σ O : OmissionChoices P (J + ell) ell, OmissionSmallFiber P J ell O) ≃
      SmallPermutations P (J + ell) where
  toFun x := x.2.1
  invFun π := ⟨omissionOfSmallPerm P J ell π, ⟨π, rfl⟩⟩
  left_inv := by rintro ⟨O, ⟨π, rfl⟩⟩; rfl
  right_inv _ := rfl

private lemma sum_perms_eq_sum_big_omission_fiber (P : PrimeGroups) (J ell : ℕ)
    (f : P.Permutations (J + ell) → ℝ) :
    (∑ π : P.Permutations (J + ell), f π) =
      ∑ πB : P.BigPermutations (J + ell),
        ∑ O : OmissionChoices P (J + ell) ell,
          ∑ πS : OmissionSmallFiber P J ell O, f (combinePermutations P πB πS.1) := by
  rw [← Fintype.sum_equiv (permsSplitEquiv P (J + ell)).symm
      (fun z => f (combinePermutations P z.1 z.2)) f (fun _ => rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun πB _ => ?_
  rw [← Fintype.sum_equiv (smallPermSigmaEquiv P J ell)
      (fun x => f (combinePermutations P πB x.2.1))
      (fun πS => f (combinePermutations P πB πS)) (fun _ => rfl),
    Fintype.sum_sigma]

private noncomputable def omissionSmallFiberEquiv (P : PrimeGroups) (J ell : ℕ)
    (O O' : OmissionChoices P (J + ell) ell) :
    OmissionSmallFiber P J ell O ≃ OmissionSmallFiber P J ell O' := by
  classical
  let σ : SmallPermutations P (J + ell) := fun g =>
    ((O g).val.equivOfCardEq ((O g).property.trans (O' g).property.symm)).extendSubtype
  have hmap : ∀ g, (O g).val.image (σ g) = (O' g).val := fun g =>
    Finset.eq_of_subset_of_card_le
      (fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        exact Equiv.extendSubtype_mem _ y hy)
      (by rw [Finset.card_image_of_injective _ (σ g).injective, (O g).property, (O' g).property])
  have hsymm : ∀ g, (O' g).val.image (σ g).symm = (O g).val := fun g => by
    rw [← hmap g, Finset.image_image]; simp
  refine
    { toFun := fun π => ⟨fun g => (π.1 g).trans (σ g), funext fun g => Subtype.ext ?_⟩
      invFun := fun π => ⟨fun g => (π.1 g).trans (σ g).symm, funext fun g => Subtype.ext ?_⟩
      left_inv := fun π => Subtype.ext (funext fun g => by ext i; simp)
      right_inv := fun π => Subtype.ext (funext fun g => by ext i; simp) }
  · have hπ : (omissionTail J ell).image (π.1 g) = (O g).val := by
      simpa [omissionOfSmallPerm, omissionSlotsFromPerm] using congrArg (fun Q => (Q g).val) π.2
    change (omissionTail J ell).image ((π.1 g).trans (σ g)) = (O' g).val
    rw [show (omissionTail J ell).image ((π.1 g).trans (σ g)) =
      ((omissionTail J ell).image (π.1 g)).image (σ g) by ext x; simp, hπ, hmap g]
  · have hπ : (omissionTail J ell).image (π.1 g) = (O' g).val := by
      simpa [omissionOfSmallPerm, omissionSlotsFromPerm] using congrArg (fun Q => (Q g).val) π.2
    change (omissionTail J ell).image ((π.1 g).trans (σ g).symm) = (O g).val
    rw [show (omissionTail J ell).image ((π.1 g).trans (σ g).symm) =
      ((omissionTail J ell).image (π.1 g)).image (σ g).symm by ext x; simp, hπ, hsymm g]

private lemma omissionChoices_card_eq_number (F : FixedData) (P : PrimeGroups) (J : ℕ) :
    Fintype.card (OmissionChoices P (J + F.ell) F.ell) = omissionNumber F P J := by
  classical
  have hsmall : Fintype.card P.SmallGroup = P.smallGroups.card := by
    simpa [PrimeGroups.SmallGroup, PrimeGroups.smallGroups] using
      Fintype.card_subtype (fun g : P.Group => P.big g = false)
  simp [OmissionChoices, omissionNumber, Fintype.card_pi, Fintype.card_finset_len, hsmall]

private lemma omissionSmallFiber_symmetry_normalization (P : PrimeGroups) (J ell : ℕ)
    (O : OmissionChoices P (J + ell) ell) :
    (Fintype.card (OmissionChoices P (J + ell) ell) : ℝ) *
      edgeSymmetryFactor P (J + ell) *
      (Fintype.card (P.Permutations (J + ell)) : ℝ) *
      (Fintype.card (OmissionSmallFiber P J ell O) : ℝ) =
      (Fintype.card (P.BigPermutations (J + ell)) : ℝ)⁻¹ := by
  classical
  have hsmall : Fintype.card (SmallPermutations P (J + ell)) =
      Fintype.card (OmissionChoices P (J + ell) ell) *
        Fintype.card (OmissionSmallFiber P J ell O) := by
    rw [← Fintype.card_congr (smallPermSigmaEquiv P J ell), Fintype.card_sigma]
    simp_rw [Fintype.card_congr (omissionSmallFiberEquiv P J ell _ O)]
    simp
  have hNat : Fintype.card (P.Permutations (J + ell)) =
      Fintype.card (P.BigPermutations (J + ell)) *
        (Fintype.card (OmissionChoices P (J + ell) ell) *
          Fintype.card (OmissionSmallFiber P J ell O)) := by
    rw [Fintype.card_congr (permsSplitEquiv P (J + ell)), Fintype.card_prod, hsmall]
  have hreal : (Fintype.card (P.Permutations (J + ell)) : ℝ) =
      (Fintype.card (P.BigPermutations (J + ell)) : ℝ) *
        ((Fintype.card (OmissionChoices P (J + ell) ell) : ℝ) *
          (Fintype.card (OmissionSmallFiber P J ell O) : ℝ)) := by exact_mod_cast hNat
  have h1 : Nonempty (OmissionChoices P (J + ell) ell) :=
    ⟨fun _ => ⟨omissionTail J ell, omissionTail_card J ell⟩⟩
  have h2 : Nonempty (P.BigPermutations (J + ell)) := ⟨fun _ => Equiv.refl _⟩
  have h3 : Nonempty (OmissionSmallFiber P J ell O) :=
    ⟨omissionSmallFiberEquiv P J ell (omissionOfSmallPerm P J ell (fun _ => Equiv.refl _)) O
      ⟨fun _ => Equiv.refl _, rfl⟩⟩
  have h4 : Nonempty (P.Permutations (J + ell)) := ⟨fun _ => Equiv.refl _⟩
  unfold edgeSymmetryFactor
  rw [hreal]
  field_simp [(Nat.cast_pos.mpr Fintype.card_pos).ne']

private lemma omissionSmallFiberAverage_le (P : PrimeGroups) (J ell : ℕ)
    (O : OmissionChoices P (J + ell) ell) (πB : P.BigPermutations (J + ell))
    (f : P.Permutations (J + ell) → P.Permutations (J + ell) → ℝ) (C : ℝ)
    (hterm : ∀ πS : OmissionSmallFiber P J ell O, ∀ τ : P.Permutations (J + ell),
      f (combinePermutations P πB πS.1) τ ≤ C) :
    (Fintype.card (OmissionChoices P (J + ell) ell) : ℝ) *
        edgeSymmetryFactor P (J + ell) *
        ∑ πS : OmissionSmallFiber P J ell O,
          ∑ τ : P.Permutations (J + ell), f (combinePermutations P πB πS.1) τ ≤
      C / (Fintype.card (P.BigPermutations (J + ell)) : ℝ) := by
  classical
  have houter : (∑ πS : OmissionSmallFiber P J ell O,
      ∑ τ : P.Permutations (J + ell), f (combinePermutations P πB πS.1) τ) ≤
      (Fintype.card (OmissionSmallFiber P J ell O) : ℝ) *
        ((Fintype.card (P.Permutations (J + ell)) : ℝ) * C) :=
    (Finset.sum_le_sum fun πS _ => (Finset.sum_le_sum fun τ _ => hterm πS τ).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  refine (mul_le_mul_of_nonneg_left houter (mul_nonneg (Nat.cast_nonneg _) (edgeSymmetryFactor_nonneg P _))).trans_eq ?_
  rw [show ∀ a b c d e : ℝ, a * b * (c * (d * e)) = (a * b * d * c) * e by intros; ring,
    omissionSmallFiber_symmetry_normalization P J ell O, div_eq_inv_mul]

private lemma omissionSmallFiberTargetAverage_le (P : PrimeGroups) (J ell : ℕ)
    (O : OmissionChoices P (J + ell) ell) (πB : P.BigPermutations (J + ell))
    (f : P.Permutations (J + ell) → P.Permutations (J + ell) → ℝ) (C : ℝ)
    (hterm : ∀ τS : OmissionSmallFiber P J ell O, ∀ π : P.Permutations (J + ell),
      f π (combinePermutations P πB τS.1) ≤ C) :
    (Fintype.card (OmissionChoices P (J + ell) ell) : ℝ) *
        edgeSymmetryFactor P (J + ell) *
        ∑ π : P.Permutations (J + ell),
          ∑ τS : OmissionSmallFiber P J ell O, f π (combinePermutations P πB τS.1) ≤
      C / (Fintype.card (P.BigPermutations (J + ell)) : ℝ) := by
  rw [Finset.sum_comm]
  exact omissionSmallFiberAverage_le P J ell O πB (fun τ π => f π τ) C hterm

/-! ### Prime products, growth bounds, and edge reversal -/

private abbrev SmallSlot (P : PrimeGroups) (M : ℕ) := Σ _ : P.SmallGroup, Fin M

private def omittedChoiceProduct {P : PrimeGroups} {M ell : ℕ} (a : P.Labels M)
    (O : OmissionChoices P M ell) : ℕ :=
  ∏ g : P.SmallGroup, ∏ i ∈ (O g).val, (a g.val i).val

private lemma omittedChoiceProduct_injective {P : PrimeGroups} {M ell : ℕ}
    (y : P.SmallResidues) (a : P.Labels M) (hphys : P.smallPhysical y a)
    {O O' : OmissionChoices P M ell}
    (hprod : omittedChoiceProduct a O = omittedChoiceProduct a O') : O = O' := by
  classical
  let slotP (z : SmallSlot P M) : ℕ := (a z.1.val z.2).val
  have hprime : ∀ z, Nat.Prime (slotP z) := fun z => P.prime z.1.val _ (a z.1.val z.2).property
  have hinj : Function.Injective slotP := by
    rintro ⟨g, i⟩ ⟨h, j⟩ hij
    dsimp [slotP] at hij
    have hg : g.val = h.val := by
      by_contra hne
      exact Finset.disjoint_left.mp (P.disjoint g.val h.val hne)
        (a g.val i).property (by rw [hij]; exact (a h.val j).property)
    cases Subtype.ext hg
    exact Sigma.ext rfl (heq_of_eq ((hphys g).1 (Subtype.ext hij)))
  have hfac (Q : OmissionChoices P M ell) (z : SmallSlot P M) :
      (omittedChoiceProduct a Q).factorization (slotP z) = if z.2 ∈ (Q z.1).val then 1 else 0 := by
    have hsig : omittedChoiceProduct a Q = (Finset.univ.sigma fun g => (Q g).val).prod slotP := by
      unfold omittedChoiceProduct
      exact (Finset.prod_sigma Finset.univ (fun g => (Q g).val) (fun z => slotP z)).symm
    rw [hsig, Nat.factorization_prod (fun w _ => (hprime w).ne_zero)]
    simp_rw [(hprime _).factorization]
    simp [Finsupp.single_apply, hinj.eq_iff, Finset.mem_sigma]
  funext g; apply Subtype.ext; ext i
  have h := congrArg (fun n : ℕ => n.factorization (slotP ⟨g, i⟩)) hprod
  rw [hfac O ⟨g, i⟩, hfac O' ⟨g, i⟩] at h
  by_cases h1 : i ∈ (O g).val <;> by_cases h2 : i ∈ (O' g).val <;> simp_all

private lemma omittedChoiceProduct_pos {P : PrimeGroups} {M ell : ℕ}
    (a : P.Labels M) (O : OmissionChoices P M ell) : 0 < omittedChoiceProduct a O :=
  Finset.prod_pos fun g _ => Finset.prod_pos fun i _ =>
    (P.prime g.val _ (a g.val i).property).pos

private lemma const_log_mul_rpow_lt {C alpha beta : ℝ} (hC : 0 < C) (hαβ : alpha < beta) :
    ∀ᶠ y : ℝ in atTop, C * Real.log y * y ^ alpha < y ^ beta := by
  let d : ℝ := (beta - alpha) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  filter_upwards [(tendsto_rpow_atTop hd).eventually_gt_atTop (C / d), eventually_gt_atTop (0 : ℝ)] with y hlarge hy
  have hlog : d * Real.log y ≤ y ^ d := by
    have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy d)
    rw [Real.log_rpow hy] at this; linarith
  have hmain : C * Real.log y < y ^ (beta - alpha) := by
    calc C * Real.log y = (C / d) * (d * Real.log y) := by field_simp [hd.ne']
      _ ≤ (C / d) * y ^ d := mul_le_mul_of_nonneg_left hlog (div_pos hC hd).le
      _ < y ^ d * y ^ d := mul_lt_mul_of_pos_right hlarge (Real.rpow_pos_of_pos hy d)
      _ = y ^ (beta - alpha) := by rw [← Real.rpow_add hy]; congr 1; dsimp [d]; ring
  calc C * Real.log y * y ^ alpha < y ^ (beta - alpha) * y ^ alpha :=
        mul_lt_mul_of_pos_right hmain (Real.rpow_pos_of_pos hy alpha)
    _ = y ^ beta := by rw [← Real.rpow_add hy]; congr 1; ring

private lemma bigPrime_gt_logpow_eventually (F : FixedData) (C₂ : ℝ) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ P : PrimeGroups, P.Admissible F x →
      ∀ g : P.BigGroup, ∀ p : P.Prime g.val, (L x) ^ C₂ < (p.val : ℝ) := by
  have hc : 0 < F.c := lt_trans F.a_pos (lt_trans F.ab F.bc)
  have hC' : 0 < max 1 C₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hEv : ∀ᶠ y : ℝ in atTop, y ^ C₂ < Real.exp (y ^ F.c) := by
    filter_upwards [const_log_mul_rpow_lt hC' hc, eventually_gt_atTop (1 : ℝ)] with y hlogy hy
    have hpow : y ^ C₂ ≤ y ^ (max 1 C₂) := Real.rpow_le_rpow_of_exponent_le hy.le (le_max_right _ _)
    refine hpow.trans_lt ?_
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hy)]
    exact Real.exp_lt_exp.mpr (by simpa [mul_comm] using hlogy)
  rcases Filter.eventually_atTop.1 (Real.tendsto_log_atTop.eventually hEv) with ⟨x₀, hx₀⟩
  exact ⟨x₀, fun x hx P hAdm g p => (hx₀ x hx).trans_le
    (show Real.exp ((L x) ^ F.c) ≤ (p.val : ℝ) ∧ (p.val : ℝ) ≤ Real.exp ((L x) ^ F.d) by
      simpa [g.property] using hAdm.2.2.2.2.2 g.val p.val p.property).1⟩

private lemma omittedChoiceProduct_lt_bigPrime_eventually (F : FixedData) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ P : PrimeGroups, P.Admissible F x →
      ∀ J : ℕ, ∀ a : P.Labels (J + F.ell), ∀ O : OmissionChoices P (J + F.ell) F.ell,
        ∀ g : P.BigGroup, ∀ p : P.Prime g.val, omittedChoiceProduct a O < p.val := by
  let C : ℝ := (F.ell : ℝ) * F.C₀
  have hC : 0 < C := mul_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one F.ell_pos)) F.C₀_pos
  have hEv := (Real.tendsto_log_atTop.eventually (const_log_mul_rpow_lt hC F.bc)).and
    (Real.tendsto_log_atTop.eventually_gt_atTop 1)
  rcases Filter.eventually_atTop.1 hEv with ⟨x₀, hx₀⟩
  refine ⟨x₀, fun x hx P hAdm J a O g p => ?_⟩
  obtain ⟨hlogx, hLx⟩ := hx₀ x hx
  have hsmall : Fintype.card P.SmallGroup = P.smallGroups.card := by
    simpa [PrimeGroups.SmallGroup, PrimeGroups.smallGroups] using Fintype.card_subtype (fun g : P.Group => P.big g = false)
  have hprod : (omittedChoiceProduct a O : ℝ) ≤ Real.exp ((F.ell : ℝ) * (P.smallGroups.card : ℝ) * (L x) ^ F.b) := by
    unfold omittedChoiceProduct; push_cast
    calc (∏ g : P.SmallGroup, ∏ i ∈ (O g).val, ((a g.val i).val : ℝ))
        ≤ ∏ g : P.SmallGroup, (Real.exp ((L x) ^ F.b)) ^ F.ell :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) fun g _ =>
            (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ =>
              (show Real.exp ((L x) ^ F.a) ≤ ((a g.val i).val : ℝ) ∧ ((a g.val i).val : ℝ) ≤ Real.exp ((L x) ^ F.b) by
                simpa [g.property] using hAdm.2.2.2.2.2 g.val (a g.val i).val (a g.val i).property).2).trans_eq
              (by simp [(O g).property])
      _ = (Real.exp ((L x) ^ F.b)) ^ (F.ell * P.smallGroups.card) := by
          rw [Finset.prod_const, Finset.card_univ, ← pow_mul, hsmall]
      _ = Real.exp ((F.ell : ℝ) * (P.smallGroups.card : ℝ) * (L x) ^ F.b) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hcount : (F.ell : ℝ) * (P.smallGroups.card : ℝ) * (L x) ^ F.b ≤ C * Real.log (L x) * (L x) ^ F.b := by
    have h1 := mul_le_mul_of_nonneg_left hAdm.2.1 (Nat.cast_nonneg F.ell)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (zero_lt_one.trans hLx).le F.b)
    simpa [C, T, L, mul_assoc] using h2
  have hpLower : Real.exp ((L x) ^ F.c) ≤ (p.val : ℝ) :=
    (show Real.exp ((L x) ^ F.c) ≤ (p.val : ℝ) ∧ (p.val : ℝ) ≤ Real.exp ((L x) ^ F.d) by
      simpa [g.property] using hAdm.2.2.2.2.2 g.val p.val p.property).1
  exact_mod_cast hprod.trans_lt ((Real.exp_lt_exp.mpr (hcount.trans_lt hlogx)).trans_le hpLower)

private def smallLabelProduct {P : PrimeGroups} {M : ℕ} (a : P.Labels M) : ℕ :=
  ∏ g : P.SmallGroup, ∏ i : Fin M, (a g.val i).val

private def patternBigPart {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (a : P.Labels (J + ell)) (u : P.Aux J) : ℕ :=
  ∏ g : P.Group, ∏ j : Fin J,
    if P.big g = true then (if j ∈ ν.changed g then (u g j).val else (a g (ν.slot j)).val) else 1

private lemma bigPrime_not_dvd_smallLabelProduct {P : PrimeGroups} {M : ℕ}
    (a : P.Labels M) (g : P.BigGroup) (p : P.Prime g.val) : ¬ p.val ∣ smallLabelProduct a := by
  classical
  have hp : Nat.Prime p.val := P.prime g.val p.val p.property
  intro hdiv
  obtain ⟨g', _, hgdvd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdiv
  obtain ⟨i, _, hidvd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hgdvd
  have hne : g'.val ≠ g.val := fun he => by have := congrArg P.big he; rw [g'.property, g.property] at this; cases this
  have heq := (Nat.prime_dvd_prime_iff_eq hp (P.prime g'.val _ (a g'.val i).property)).mp hidvd
  exact Finset.disjoint_left.mp (P.disjoint g'.val g.val hne) (a g'.val i).property (heq ▸ p.property)

private lemma pattern_D_split {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (a : P.Labels (J + ell)) (u : P.Aux J) :
    ν.D a u = (∏ g : P.SmallGroup, ∏ j : Fin J, (a g.val (ν.slot j)).val) * patternBigPart ν a u := by
  classical
  have hsplit : ν.D a u = (∏ g : P.Group, ∏ j : Fin J, if P.big g = false then (a g (ν.slot j)).val else 1) *
      patternBigPart ν a u := by
    unfold Pattern.D patternBigPart
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun g _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    cases hb : P.big g with
    | false => simp [ν.small g hb]
    | true => simp
  rw [hsplit]; congr 1
  rw [show (∏ g : P.Group, ∏ j : Fin J, if P.big g = false then (a g (ν.slot j)).val else 1) =
    ∏ g ∈ P.smallGroups, ∏ j : Fin J, (a g (ν.slot j)).val by simp [PrimeGroups.smallGroups, Finset.prod_filter]]
  exact Finset.prod_subtype P.smallGroups (fun _ => by simp [PrimeGroups.smallGroups]) _

private lemma pattern_D_mul_omitted_eq {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (a : P.Labels (J + ell)) (u : P.Aux J)
    (π : P.Permutations (J + ell)) :
    ν.D (P.act π a) u * omittedChoiceProduct a (omissionOfPerm P J ell π) =
      patternBigPart ν (P.act π a) u * smallLabelProduct a := by
  classical
  rw [pattern_D_split, mul_comm (∏ g : P.SmallGroup, _), mul_assoc]; congr 1
  unfold omittedChoiceProduct smallLabelProduct; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun g _ => ?_
  have htail : ∏ i ∈ omissionSlotsFromPerm (π g.val), (a g.val i).val =
      ∏ k : Fin ell, (a g.val (π g.val (Fin.natAdd J k))).val := by
    unfold omissionSlotsFromPerm omissionTail
    rw [Finset.image_image, Finset.prod_image (fun k _ l _ h => Fin.ext (by
      have := congrArg Fin.val ((π g.val).injective h); simp only [Fin.natAdd] at this; omega))]; rfl
  rw [show (omissionOfPerm P J ell π g).val = omissionSlotsFromPerm (π g.val) from rfl, htail]
  have h1 : (∏ i : Fin (J + ell), (a g.val i).val) =
      (∏ j : Fin J, (a g.val (π g.val (Fin.castAdd ell j))).val) *
        ∏ k : Fin ell, (a g.val (π g.val (Fin.natAdd J k))).val := by
    rw [← Equiv.prod_comp (π g.val) (fun i => (a g.val i).val),
      ← Equiv.prod_comp finSumFinEquiv (fun i => (a g.val (π g.val i)).val), Fintype.prod_sum_type]
    simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  rw [h1]; rfl

private lemma finiteFiberEmbeddingOfSubmultiset {P : PrimeGroups} {g : P.Group}
    {α : Type*} [Fintype α] [DecidableEq α]
    (v : α → P.Particle g) (z : P.Memory g) (hsub : Finset.univ.val.map v ≤ z) :
    ∃ f : α ↪ Fin z.card, ∀ a, memoryEntry z (f a) = v a := by
  classical
  have hcard : ∀ q : P.Particle g, Fintype.card {a : α // v a = q} ≤ Fintype.card {i : Fin z.card // memoryEntry z i = q} := fun q => by
    have h1 : Fintype.card {a : α // v a = q} = (Finset.univ.val.map v).count q := by
      rw [Fintype.card_subtype, Multiset.count_map]
      change (Finset.univ.filter fun a => v a = q).card = (Finset.univ.filter fun a => q = v a).card
      congr 1; ext a; simp [eq_comm]
    have h2 : Fintype.card {i : Fin z.card // memoryEntry z i = q} = z.count q := by
      conv_rhs => rw [← memoryEntry_enumeration z]
      rw [Fintype.card_subtype, Multiset.count_map]
      change (Finset.univ.filter fun i => memoryEntry z i = q).card = (Finset.univ.filter fun i => q = memoryEntry z i).card
      congr 1; ext i; simp [eq_comm]
    rw [h1, h2]
    exact Multiset.count_le_of_le q hsub
  let emb (q : P.Particle g) : {a : α // v a = q} ↪ {i : Fin z.card // memoryEntry z i = q} :=
    Classical.choice (Function.Embedding.nonempty_iff_card_le.mpr (hcard q))
  refine ⟨⟨fun a => (emb (v a) ⟨a, rfl⟩).val, fun a b hab => ?_⟩, fun a => (emb (v a) ⟨a, rfl⟩).property⟩
  dsimp only at hab
  have hq : v a = v b := by
    rw [← (emb (v a) ⟨a, rfl⟩).property, ← (emb (v b) ⟨b, rfl⟩).property, hab]
  have heq : emb (v a) ⟨a, rfl⟩ = emb (v a) ⟨b, hq.symm⟩ := by
    apply Subtype.ext
    have hcoe : ∀ (q : P.Particle g) (hq' : v b = q), (emb q ⟨b, hq'⟩).val = (emb (v b) ⟨b, rfl⟩).val := by
      rintro q rfl; rfl
    rw [hcoe (v a) hq.symm]; exact hab
  exact congrArg Subtype.val ((emb (v a)).injective heq)

private lemma deleteMemoryIndices_add_fiberEmbedding {P : PrimeGroups} {g : P.Group}
    {α : Type*} [Fintype α] [DecidableEq α]
    (v : α → P.Particle g) (z : P.Memory g) (f : α ↪ Fin z.card)
    (hf : ∀ a, memoryEntry z (f a) = v a) :
    deleteMemoryIndices z (Finset.univ.map f) + Finset.univ.val.map v = z := by
  classical
  have hmap : (Finset.univ.map f).val.map (memoryEntry z) = Finset.univ.val.map v := by
    rw [Finset.map_val, Multiset.map_map]; exact Multiset.map_congr rfl fun a _ => hf a
  have hpart : (Finset.univ \ Finset.univ.map f).val + (Finset.univ.map f).val = Finset.univ.val := by
    simpa [Finset.disjUnion] using congrArg Finset.val
      (show (Finset.univ \ Finset.univ.map f).disjUnion (Finset.univ.map f) Finset.sdiff_disjoint = Finset.univ by ext i; simp)
  rw [deleteMemoryIndices_eq_map, ← hmap, ← Multiset.map_add, hpart, memoryEntry_enumeration]

private lemma translatedStoredMemory_indexed_map {P : PrimeGroups} {M : ℕ} {g : P.Group}
    (a : Fin M → P.Prime g) (B : Finset (Fin M)) (delta : ℤ) :
    Finset.univ.val.map (fun i : {i : Fin M // i ∈ B} => translateParticle delta (⟨a i.1, 0⟩ : P.Particle g)) =
      translateMemory delta (storedMemory a B) := by
  classical
  have hstored : Finset.univ.val.map (fun i : {i : Fin M // i ∈ B} => (⟨a i.1, 0⟩ : P.Particle g)) = storedMemory a B := by
    rw [show (Finset.univ : Finset {i : Fin M // i ∈ B}) = B.attach by ext i; simp, Finset.attach_val]
    unfold storedMemory; rw [← Multiset.map_coe, Finset.coe_toList]
    exact Multiset.attach_map_val' B.val (fun j => (⟨a j, 0⟩ : P.Particle g))
  unfold translateMemory
  rw [← hstored, Multiset.map_map]; rfl

private lemma translateMemory_cancel {P : PrimeGroups} {g : P.Group} (delta : ℤ) (z : P.Memory g) :
    translateMemory (-delta) (translateMemory delta z) = z := by
  simp only [translateMemory, Multiset.map_map]
  exact (Multiset.map_congr rfl fun ⟨p, r⟩ _ =>
    Sigma.ext rfl (heq_of_eq (by simp [translateParticle]))).trans (Multiset.map_id z)

private lemma rawEdgeValid_reverse {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (ν : Pattern P J F.ell m) (forward : Bool)
    (u : P.Aux J) (s t : P.MemoryState (J + F.ell)) (tr : TransferChoice s)
    (hvalid : rawEdgeValid A ν forward u s t tr) :
    ∃ trRev : TransferChoice t, (∀ g, trRev.1 g = tr.2.1 g) ∧ (∀ g, trRev.2.1 g = tr.1 g) ∧
      rawEdgeValid A ν (!forward) u t s trRev := by
  classical
  rcases hvalid with ⟨hsPhys, htPhys, hcompat, hban, hy, hgroups⟩
  have hD : ν.D s.2.1 u = ν.D t.2.1 u := compatible_D_eq ν s.2.1 t.2.1 u hcompat
  let delta := edgeDelta A ν forward s.2.1 u
  have hdelta : edgeDelta A ν (!forward) t.2.1 u = -delta := by
    cases forward <;> simp [delta, edgeDelta, hD]
  have hRevGroup (g : P.BigGroup) :
      ∃ f : {i : Fin (J + F.ell) // i ∈ tr.1 g} ↪ Fin (t.2.2 g).card,
        (∀ i, memoryEntry (t.2.2 g) (f i) = translateParticle delta (⟨s.2.1 g.val i.1, 0⟩ : P.Particle g.val)) ∧
        s.2.2 g = translateMemory (-delta) (deleteMemoryIndices (t.2.2 g) (Finset.univ.map f) +
          storedMemory (t.2.1 g.val) (tr.2.1 g)) := by
    obtain ⟨_, _, hinj, hpromData, hmem⟩ := hgroups g
    have hmemE : t.2.2 g = translateMemory delta (deleteMemoryIndices (s.2.2 g) (retrievedIndices tr g)) +
        translateMemory delta (storedMemory (s.2.1 g.val) (tr.1 g)) := by
      rw [hmem]; exact Multiset.map_add _ _ _
    obtain ⟨f, hf⟩ := finiteFiberEmbeddingOfSubmultiset
      (fun i : {i : Fin (J + F.ell) // i ∈ tr.1 g} => translateParticle delta (⟨s.2.1 g.val i.1, 0⟩ : P.Particle g.val))
      (t.2.2 g) (by rw [translatedStoredMemory_indexed_map, hmemE]; exact Multiset.le_add_left _ _)
    have hdelE := deleteMemoryIndices_add_fiberEmbedding _ (t.2.2 g) f hf
    rw [translatedStoredMemory_indexed_map] at hdelE
    have hdelRev : deleteMemoryIndices (t.2.2 g) (Finset.univ.map f) =
        translateMemory delta (deleteMemoryIndices (s.2.2 g) (retrievedIndices tr g)) :=
      Multiset.add_left_inj.mp (hdelE.trans hmemE)
    have hstoreRev : translateMemory (-delta) (storedMemory (t.2.1 g.val) (tr.2.1 g)) =
        (retrievedIndices tr g).val.map (memoryEntry (s.2.2 g)) := by
      let e : {i : Fin (J + F.ell) // i ∈ tr.2.1 g} ↪ Fin (s.2.2 g).card := ⟨tr.2.2 g, hinj⟩
      rw [← translatedStoredMemory_indexed_map]
      have hpt : ∀ i : {i : Fin (J + F.ell) // i ∈ tr.2.1 g},
          translateParticle (-delta) (⟨t.2.1 g.val i.1, 0⟩ : P.Particle g.val) = memoryEntry (s.2.2 g) (tr.2.2 g i) := fun i => by
        obtain ⟨hact, hz0, _⟩ := hpromData i
        rw [← hact]
        exact Sigma.ext rfl (heq_of_eq (by simp [delta, translateParticle, eq_neg_of_add_eq_zero_left hz0]))
      rw [Multiset.map_congr rfl fun i _ => hpt i,
        show (retrievedIndices tr g) = Finset.univ.map e by change Finset.univ.image (tr.2.2 g) = _; rw [Finset.map_eq_image]; rfl,
        Finset.map_val, Multiset.map_map]; rfl
    have hsel : deleteMemoryIndices (s.2.2 g) (retrievedIndices tr g) +
        (retrievedIndices tr g).val.map (memoryEntry (s.2.2 g)) = s.2.2 g := by
      let e : {i : Fin (s.2.2 g).card // i ∈ retrievedIndices tr g} ↪ Fin (s.2.2 g).card := ⟨Subtype.val, Subtype.val_injective⟩
      have h := deleteMemoryIndices_add_fiberEmbedding (fun i => memoryEntry (s.2.2 g) i.1) (s.2.2 g) e (fun _ => rfl)
      rw [show Finset.univ.map e = retrievedIndices tr g by ext i; simp [e],
        show Finset.univ.val.map (fun i : {i : Fin (s.2.2 g).card // i ∈ retrievedIndices tr g} => memoryEntry (s.2.2 g) i.1) =
          (retrievedIndices tr g).val.map (memoryEntry (s.2.2 g)) by
          rw [show (Finset.univ : Finset {i : Fin (s.2.2 g).card // i ∈ retrievedIndices tr g}) = (retrievedIndices tr g).attach by ext; simp,
            Finset.attach_val]; exact Multiset.attach_map_val' _ (memoryEntry (s.2.2 g))] at h
      exact h
    refine ⟨f, hf, ?_⟩
    rw [hdelRev]; simp only [translateMemory, Multiset.map_add]
    change s.2.2 g = translateMemory (-delta) (translateMemory delta _) + translateMemory (-delta) _
    rw [translateMemory_cancel, hstoreRev, hsel]
  let fRev (g : P.BigGroup) := Classical.choose (hRevGroup g)
  have hfRev (g : P.BigGroup) := Classical.choose_spec (hRevGroup g)
  let trRev : TransferChoice t := (fun g => tr.2.1 g, ⟨fun g => tr.1 g, fun g i => fRev g i⟩)
  refine ⟨trRev, fun _ => rfl, fun _ => rfl, htPhys, hsPhys, fun g i hi => (hcompat g i hi).symm,
    fun g i hi j => ⟨(hban g i hi j).2, (hban g i hi j).1⟩, ?_, fun g => ?_⟩
  · rw [hdelta, hy]; funext g p; simp [delta, translateSmallResidues, add_assoc]
  · obtain ⟨hstores, hpromNo, _, hpromData, _⟩ := hgroups g
    refine ⟨fun i hi => ⟨hpromNo i hi, by obtain ⟨hact, _, hnd⟩ := hpromData ⟨i, hi⟩; rw [← hD, ← hact]; exact hnd⟩,
      fun i hi => (hstores i hi).1, (fRev g).injective, fun i => ?_, ?_⟩
    · rw [(hfRev g).1 i]
      refine ⟨rfl, ?_, by rw [← hD]; exact (hstores i.1 i.2).2⟩
      change (0 + (delta : ZMod (s.2.1 g.val i.1).val)) + (edgeDelta A ν (!forward) t.2.1 u : ZMod _) = 0
      rw [hdelta, Int.cast_neg, zero_add, add_neg_cancel]
    · have hret : retrievedIndices trRev g = Finset.univ.map (fRev g) := by
        change Finset.univ.image (fRev g) = _; exact (Finset.map_eq_image _ _).symm
      rw [hdelta, hret]; exact (hfRev g).2

/-! ### Promotion uniqueness and bad-omission counting -/

private abbrev OldMemoryIndex {P : PrimeGroups} {M : ℕ} (s : P.MemoryState M) :=
  Σ g : P.BigGroup, Fin (s.2.2 g).card

private def PromotionWitness {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (ν : Pattern P J F.ell m) (forward : Bool)
    (u : P.Aux J) (s : P.MemoryState (J + F.ell))
    (πBig : P.BigPermutations (J + F.ell)) (idx : OldMemoryIndex s)
    (O : OmissionChoices P (J + F.ell) F.ell) : Prop :=
  ∃ (π : P.Permutations (J + F.ell)) (t : P.MemoryState (J + F.ell)) (tr : TransferChoice s),
    (∀ g : P.BigGroup, π g.val = πBig g) ∧
    rawEdgeValid A ν forward u (permuteActive π s) t tr ∧
    ∃ j : {j : Fin (J + F.ell) // j ∈ tr.2.1 idx.1}, tr.2.2 idx.1 j = idx.2 ∧ O = omissionOfPerm P J F.ell π

private lemma promotion_omission_unique {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (ν : Pattern P J F.ell m) (forward : Bool)
    (u : P.Aux J) (s : P.MemoryState (J + F.ell)) (πBig : P.BigPermutations (J + F.ell))
    (idx : OldMemoryIndex s) {O O' : OmissionChoices P (J + F.ell) F.ell}
    (h : PromotionWitness A ν forward u s πBig idx O)
    (h' : PromotionWitness A ν forward u s πBig idx O')
    (hk : ¬ ((memoryEntry (s.2.2 idx.1) idx.2).1.val : ℤ) ∣ A.k)
    (hO : omittedChoiceProduct s.2.1 O < (memoryEntry (s.2.2 idx.1) idx.2).1.val)
    (hO' : omittedChoiceProduct s.2.1 O' < (memoryEntry (s.2.2 idx.1) idx.2).1.val) : O = O' := by
  classical
  rcases h with ⟨π, t, tr, hbig, hraw, j, hj, rfl⟩
  rcases h' with ⟨π', t', tr', hbig', hraw', j', hj', rfl⟩
  have hphys : P.smallPhysical s.1 s.2.1 := fun g => by
    obtain ⟨hinj, hz⟩ := hraw.1 g
    refine ⟨fun i₁ i₂ h12 => ?_, fun i => ?_⟩
    · have h' : (permuteActive π s).2.1 g.val ((π g.val).symm i₁) = (permuteActive π s).2.1 g.val ((π g.val).symm i₂) := by
        change s.2.1 g.val ((π g.val) ((π g.val).symm i₁)) = s.2.1 g.val ((π g.val) ((π g.val).symm i₂))
        simpa using h12
      simpa using congrArg (π g.val) (hinj h')
    · have h' := hz ((π g.val).symm i)
      change s.1 g (s.2.1 g.val ((π g.val) ((π g.val).symm i))) = 0 at h'
      rwa [Equiv.apply_symm_apply] at h'
  set z := memoryEntry (s.2.2 idx.1) idx.2
  obtain ⟨_, hzero, hnd⟩ := (hraw.2.2.2.2.2 idx.1).2.2.2.1 j
  obtain ⟨_, hzero', _⟩ := (hraw'.2.2.2.2.2 idx.1).2.2.2.1 j'
  rw [hj] at hzero hnd; rw [hj'] at hzero'
  let B : ℕ := patternBigPart ν (P.act π s.2.1) u
  let S : ℕ := smallLabelProduct s.2.1
  have hB' : patternBigPart ν (P.act π' s.2.1) u = B :=
    Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun k _ => by
      cases hb : P.big g <;> simp [PrimeGroups.act]
      · rw [hbig' ⟨g, hb⟩, hbig ⟨g, hb⟩]
  have hp : Nat.Prime z.1.val := P.prime idx.1.val _ z.1.property
  have : Fact z.1.val.Prime := ⟨hp⟩
  have : NeZero z.1.val := ⟨hp.ne_zero⟩
  have hBnd : ¬ z.1.val ∣ B := fun hd => hnd (by rw [pattern_D_split]; exact dvd_mul_of_dvd_right hd _)
  have hSnd : ¬ z.1.val ∣ S := bigPrime_not_dvd_smallLabelProduct s.2.1 idx.1 z.1
  let C : ZMod z.1.val := if forward then (A.k : ZMod z.1.val) * B * S else -((A.k : ZMod z.1.val) * B * S)
  have hC : C ≠ 0 := by
    have hprod : (A.k : ZMod z.1.val) * B * S ≠ 0 :=
      mul_ne_zero (mul_ne_zero (fun h => hk ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h))
        (fun h => hBnd ((CharP.cast_eq_zero_iff (ZMod z.1.val) z.1.val B).mp h)))
        (fun h => hSnd ((CharP.cast_eq_zero_iff (ZMod z.1.val) z.1.val S).mp h))
    cases forward
    · dsimp [C]; exact neg_ne_zero.mpr hprod
    · exact hprod
  have hcong (σ : P.Permutations (J + F.ell)) (hBσ : patternBigPart ν (P.act σ s.2.1) u = B)
      (hzσ : z.2 + (edgeDelta A ν forward (P.act σ s.2.1) u : ZMod z.1.val) = 0) :
      z.2 * (omittedChoiceProduct s.2.1 (omissionOfPerm P J F.ell σ) : ZMod z.1.val) + C = 0 := by
    have hDF : (ν.D (P.act σ s.2.1) u : ZMod z.1.val) *
        (omittedChoiceProduct s.2.1 (omissionOfPerm P J F.ell σ) : ZMod z.1.val) = (B : ZMod z.1.val) * S := by
      have := congrArg (fun n : ℕ => (n : ZMod z.1.val)) (pattern_D_mul_omitted_eq ν s.2.1 u σ)
      simpa [hBσ, S] using this
    have hdel : (edgeDelta A ν forward (P.act σ s.2.1) u : ZMod z.1.val) *
        (omittedChoiceProduct s.2.1 (omissionOfPerm P J F.ell σ) : ZMod z.1.val) = C := by
      cases forward
      · dsimp [edgeDelta, C]; simp only [Int.cast_neg, Int.cast_mul, Int.cast_natCast, neg_mul, mul_assoc, hDF]; rfl
      · dsimp [edgeDelta, C]; simp only [Int.cast_mul, Int.cast_natCast, mul_assoc, hDF]
    rw [← hdel, ← add_mul, hzσ, zero_mul]
  have hprod := omission_congruence_unique z.1.val hp z.2 C hC _ _
    (omittedChoiceProduct_pos s.2.1 _) hO (omittedChoiceProduct_pos s.2.1 _) hO'
    (hcong π rfl hzero) (hcong π' hB' hzero')
  exact omittedChoiceProduct_injective s.1 s.2.1 hphys hprod

private lemma finite_bad_omission_card_le {Ω I : Type*} [Fintype Ω] [Fintype I]
    (promotes : I → Ω → Prop) (hunique : ∀ i o o', promotes i o → promotes i o' → o = o') :
    (Finset.univ.filter (fun o : Ω => ∃ i, promotes i o)).card ≤ Fintype.card I := by
  classical
  let S := Finset.univ.filter (fun o : Ω => ∃ i, promotes i o)
  have hmem (o : {o : Ω // o ∈ S}) : ∃ i, promotes i o.val := (Finset.mem_filter.mp o.property).2
  let w : {o : Ω // o ∈ S} → I := fun o => Classical.choose (hmem o)
  have hw (o : {o : Ω // o ∈ S}) : promotes (w o) o.val := Classical.choose_spec (hmem o)
  rw [← show Fintype.card {o : Ω // o ∈ S} = S.card by simpa [S] using Fintype.card_subtype _]
  exact Fintype.card_le_of_injective w fun o o' h =>
    Subtype.ext (hunique (w o) o.val o'.val (hw o) (by simpa [h] using hw o'))

private lemma promotionWitness_bad_card_le_eventually (F : FixedData) (C₂ : ℝ) (J m : ℕ) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ P : PrimeGroups, P.Admissible F x →
      ∀ A : Model F P J m, 0 < |A.k| → (|A.k| : ℝ) ≤ (L x) ^ C₂ →
      ∀ (ν : Pattern P J F.ell m) (forward : Bool) (u : P.Aux J)
        (s : P.MemoryState (J + F.ell)) (πBig : P.BigPermutations (J + F.ell)),
        P.memorySize s ≤ memoryCutoff x →
        (Finset.univ.filter (fun O : OmissionChoices P (J + F.ell) F.ell =>
          ∃ idx : OldMemoryIndex s, PromotionWitness A ν forward u s πBig idx O)).card ≤ memoryCutoff x := by
  obtain ⟨xBig, hBig⟩ := bigPrime_gt_logpow_eventually F C₂
  obtain ⟨xSmall, hSmall⟩ := omittedChoiceProduct_lt_bigPrime_eventually F
  refine ⟨max xBig xSmall, fun x hx P hAdm A hk hK ν forward u s πBig hs => ?_⟩
  have h1 := finite_bad_omission_card_le (fun idx O => PromotionWitness A ν forward u s πBig idx O)
    (fun idx O O' h h' => promotion_omission_unique A ν forward u s πBig idx h h' (fun hdvd => by
      have hk0 : A.k ≠ 0 := fun h0 => by simp [h0] at hk
      have hlt : (A.k.natAbs : ℝ) < ((memoryEntry (s.2.2 idx.1) idx.2).1.val : ℝ) := by
        rw [show (A.k.natAbs : ℝ) = (|A.k| : ℝ) by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]]
        exact hK.trans_lt (hBig x ((le_max_left _ _).trans hx) P hAdm idx.1 _)
      have hle : (memoryEntry (s.2.2 idx.1) idx.2).1.val ≤ A.k.natAbs := by
        simpa using Int.natAbs_le_of_dvd_ne_zero hdvd hk0
      exact absurd (by exact_mod_cast hlt : A.k.natAbs < _) (not_lt.mpr hle))
      (hSmall x ((le_max_right _ _).trans hx) P hAdm J s.2.1 O idx.1 _)
      (hSmall x ((le_max_right _ _).trans hx) P hAdm J s.2.1 O' idx.1 _))
  exact (h1.trans_eq (by simp [OldMemoryIndex, PrimeGroups.memorySize, Fintype.card_sigma])).trans hs

/-! ### Context kernels and weighted Schur bounds -/

private def edgeHasPromotion {A : Model F P J m} {s : P.MemoryState (J + F.ell)} (c : EdgeChoice A s) : Prop :=
  ∃ g : P.BigGroup, c.2.2.2.2.2.1 g ≠ ∅

private def edgeHasStoreOnly {A : Model F P J m} {s : P.MemoryState (J + F.ell)} (c : EdgeChoice A s) : Prop :=
  (∃ g : P.BigGroup, c.2.2.2.2.1 g ≠ ∅) ∧ ¬ edgeHasPromotion c

private abbrev EdgeTransferContext (A : Model F P J m) :=
  Fin A.patternCount × P.Aux J × P.BigPermutations (J + F.ell)

private def promotionContextKernel {n : ℕ} (A : Model F P J m) (r : MemoryParameters F)
    (theta : ℝ) (i : Fin n) (ctx : EdgeTransferContext A)
    (O : OmissionChoices P (J + F.ell) F.ell) (s t : P.MemoryState (J + F.ell)) : ℝ :=
  (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ) * edgeSymmetryFactor P (J + F.ell) *
    ∑ πS : OmissionSmallFiber P J F.ell O, ∑ τ : P.Permutations (J + F.ell), ∑ tr : TransferChoice s,
      let c : EdgeChoice A s := (combinePermutations P ctx.2.2 πS.1, τ, ctx.1, ctx.2.1, tr)
      if edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c then
        ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0

private def storeOnlyContextKernel {n : ℕ} (A : Model F P J m) (r : MemoryParameters F)
    (theta : ℝ) (i : Fin n) (ctx : EdgeTransferContext A)
    (O : OmissionChoices P (J + F.ell) F.ell) (s t : P.MemoryState (J + F.ell)) : ℝ :=
  (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ) * edgeSymmetryFactor P (J + F.ell) *
    ∑ π : P.Permutations (J + F.ell), ∑ τS : OmissionSmallFiber P J F.ell O, ∑ tr : TransferChoice s,
      let c : EdgeChoice A s := (π, combinePermutations P ctx.2.2 τS.1, ctx.1, ctx.2.1, tr)
      if edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c then
        ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0

private lemma dirty_row_inner_le {n : ℕ} (A : Model F P J m) (r : MemoryParameters F)
    (theta : ℝ) (i : Fin n) (v : Fin A.patternCount) (u : P.Aux J)
    (s : P.MemoryState (J + F.ell)) (π τ : P.Permutations (J + F.ell))
    (S : Finset (P.MemoryState (J + F.ell))) (Q : EdgeChoice A s → Prop) :
    (∑ tr : TransferChoice s, ∑ t ∈ S,
      if edgeChoiceValid A .dirty i s t (π, τ, v, u, tr) ∧ Q (π, τ, v, u, tr) then
        ‖edgeChoiceCoefficient A n r.rho theta i s t (π, τ, v, u, tr)‖ * P.memoryWeight r.v t else 0) ≤
      fixedContextRowCost A r n theta i v u s π τ S := by
  classical
  refine Finset.sum_le_sum fun tr _ => Finset.sum_le_sum fun t _ => ?_
  by_cases h : edgeChoiceValid A .dirty i s t (π, τ, v, u, tr) ∧ Q (π, τ, v, u, tr)
  · have hall : edgeChoiceValid A .all i s t (π, τ, v, u, tr) := ⟨h.1.1, by simp [transferModeAccept]⟩
    simp [h, hall]
  · rw [ite_eq_right h]
    split_ifs
    · exact mul_nonneg (norm_nonneg _) (Erdos821.P3Edge.memoryWeight_pos r t).le
    · exact le_rfl

private lemma dirty_col_inner_le {n : ℕ} (A : Model F P J m) (r : MemoryParameters F)
    (theta : ℝ) (i : Fin n) (v : Fin A.patternCount) (u : P.Aux J)
    (s t : P.MemoryState (J + F.ell)) (π τ : P.Permutations (J + F.ell))
    (Q : EdgeChoice A s → Prop) (hmass : 0 ≤ P.memoryMass F J n s) :
    P.memoryMass F J n s * (∑ tr : TransferChoice s,
      if edgeChoiceValid A .dirty i s t (π, τ, v, u, tr) ∧ Q (π, τ, v, u, tr) then
        ‖edgeChoiceCoefficient A n r.rho theta i s t (π, τ, v, u, tr)‖ else 0) * P.memoryWeight r.v s ≤
      ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
        ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
          Erdos821.P3Edge.colSourceMapSum F r n theta i A t π τ v u B A_retr s := by
  classical
  rw [Finset.mul_sum, Finset.sum_mul]
  unfold TransferChoice Erdos821.P3Edge.colSourceMapSum
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun B _ => ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_le_sum fun A_retr _ => Finset.sum_le_sum fun f _ => ?_
  by_cases hc : edgeChoiceValid A .dirty i s t (π, τ, v, u, B, ⟨A_retr, f⟩) ∧ Q (π, τ, v, u, B, ⟨A_retr, f⟩)
  · have hall : edgeChoiceValid A .all i s t (π, τ, v, u, B, ⟨A_retr, f⟩) := ⟨hc.1.1, by simp [transferModeAccept]⟩
    simp [hc, hall]
  · rw [ite_eq_right hc]
    by_cases hall : edgeChoiceValid A .all i s t (π, τ, v, u, B, ⟨A_retr, f⟩)
    · simp only [ite_eq_left hall]
      simpa using mul_nonneg (mul_nonneg hmass (norm_nonneg _)) (Erdos821.P3Edge.memoryWeight_nonneg r s)
    · simp [hall]

private theorem normBound_of_finiteSchur {α : Type*} (mass w : α → ℝ) (K : α → α → ℝ) (R C : ℝ)
    (hm : ∀ a, 0 ≤ mass a) (hw : ∀ a, 0 < w a) (hK : ∀ a b, 0 ≤ K a b) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hrow : ∀ a t, ∑ b ∈ t, K a b * w b ≤ R * w a)
    (hcol : ∀ b s, ∑ a ∈ s, mass a * K a b * w a ≤ C * mass b * w b) :
    NormBound mass (fun a b => (K a b : ℂ)) (Real.sqrt (R * C)) := by
  classical
  intro s t f g
  let U := ∑ a ∈ s, mass a * ‖f a‖ ^ 2
  let V := ∑ b ∈ t, mass b * ‖g b‖ ^ 2
  let S := s ×ˢ t
  let rho (u : α × α) := mass u.1 * K u.1 u.2 * ‖f u.1‖ * ‖g u.2‖
  let FF (u : α × α) := mass u.1 * K u.1 u.2 * w u.2 / w u.1 * ‖f u.1‖ ^ 2
  let GG (u : α × α) := mass u.1 * K u.1 u.2 * w u.1 / w u.2 * ‖g u.2‖ ^ 2
  have hU : 0 ≤ U := Finset.sum_nonneg fun a _ => mul_nonneg (hm a) (sq_nonneg _)
  have hV : 0 ≤ V := Finset.sum_nonneg fun b _ => mul_nonneg (hm b) (sq_nonneg _)
  have hGGnn : ∀ u ∈ S, 0 ≤ GG u := fun u _ =>
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (hm u.1) (hK u.1 u.2)) (hw u.1).le) (hw u.2).le) (sq_nonneg _)
  have hFs : (∑ u ∈ S, FF u) ≤ R * U := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [show ∑ b ∈ t, FF (a, b) = (mass a * ‖f a‖ ^ 2 / w a) * ∑ b ∈ t, K a b * w b by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by dsimp [FF]; ring]
    exact (mul_le_mul_of_nonneg_left (hrow a t) (div_nonneg (mul_nonneg (hm a) (sq_nonneg _)) (hw a).le)).trans_eq
      (by field_simp [(hw a).ne'])
  have hGs : (∑ u ∈ S, GG u) ≤ C * V := by
    rw [Finset.sum_product, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [show ∑ a ∈ s, GG (a, b) = (‖g b‖ ^ 2 / w b) * ∑ a ∈ s, mass a * K a b * w a by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by dsimp [GG]; ring]
    exact (mul_le_mul_of_nonneg_left (hcol b s) (div_nonneg (sq_nonneg _) (hw b).le)).trans_eq
      (by field_simp [(hw b).ne'])
  have hcs : (∑ u ∈ S, rho u) ^ 2 ≤ (∑ u ∈ S, FF u) * (∑ u ∈ S, GG u) :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (fun u _ => mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (hm u.1) (hK u.1 u.2)) (hw u.2).le) (hw u.1).le) (sq_nonneg _))
      hGGnn (fun u _ => by dsimp [rho, FF, GG]; field_simp [(hw u.1).ne', (hw u.2).ne']; exact le_rfl)
  have hnorm : ‖∑ a ∈ s, ∑ b ∈ t, (mass a : ℂ) * star (f a) * (K a b : ℂ) * g b‖ ≤ ∑ u ∈ S, rho u := by
    rw [Finset.sum_product]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_))
    simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hm a), abs_of_nonneg (hK a b), rho]
    exact le_of_eq (by ring)
  have hpos : 0 ≤ ∑ u ∈ S, rho u := Finset.sum_nonneg fun u _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (hm u.1) (hK u.1 u.2)) (norm_nonneg _)) (norm_nonneg _)
  let B := Real.sqrt (R * C) * Real.sqrt U * Real.sqrt V
  have hfinal : ‖∑ a ∈ s, ∑ b ∈ t, (mass a : ℂ) * star (f a) * (K a b : ℂ) * g b‖ ^ 2 ≤ B ^ 2 :=
    ((sq_le_sq₀ (norm_nonneg _) hpos).mpr hnorm).trans (hcs.trans
      ((mul_le_mul hFs hGs (Finset.sum_nonneg hGGnn) (mul_nonneg hR hU)).trans_eq
        (by simp only [B, mul_pow, Real.sq_sqrt (mul_nonneg hR hC), Real.sq_sqrt hU, Real.sq_sqrt hV]; ring)))
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hfinal

private theorem normBound_sum_projected_sparse {α Ω κ : Type*} [Fintype Ω] [Fintype κ]
    (mass w : α → ℝ) (keep : α → Prop) (K : κ → Ω → α → α → ℝ) (bad : κ → α → Ω → Prop)
    (R C : κ → ℝ) (B : ℕ) (isRow : Bool)
    (hm : ∀ a, 0 ≤ mass a) (hw : ∀ a, 0 < w a) (hK : ∀ j ω a b, 0 ≤ K j ω a b)
    (hR : ∀ j, 0 ≤ R j) (hC : ∀ j, 0 ≤ C j) (hD : 0 < (Fintype.card Ω : ℝ))
    (hrow : ∀ j a ω t, ∑ b ∈ t, K j ω a b * w b ≤ R j * w a)
    (hcol : ∀ j b ω s, ∑ a ∈ s, mass a * K j ω a b * w a ≤ C j * mass b * w b)
    (hbad : ∀ j a, keep a → (Finset.univ.filter (bad j a)).card ≤ B)
    (hzero : ∀ j a ω, keep a → ¬ bad j a ω → ∀ b, (if isRow then K j ω a b else K j ω b a) = 0) :
    NormBound mass
      (fun a b => (((if keep a ∧ keep b then (Fintype.card Ω : ℝ)⁻¹ * ∑ j, ∑ ω, K j ω a b else 0 : ℝ)) : ℂ))
      (∑ j, Real.sqrt (R j * C j * ((B : ℝ) / (Fintype.card Ω : ℝ)))) := by
  classical
  let d : ℝ := Fintype.card Ω
  have hctx (j : κ) : NormBound mass
      (fun a b => (((if keep a ∧ keep b then d⁻¹ * ∑ ω, K j ω a b else 0 : ℝ)) : ℂ))
      (Real.sqrt (R j * C j * ((B : ℝ) / d))) := by
    let Kj (a b : α) : ℝ := if keep a ∧ keep b then d⁻¹ * ∑ ω, K j ω a b else 0
    have hKnn : ∀ a b, 0 ≤ Kj a b := fun a b => by
      dsimp [Kj]; split_ifs
      · exact mul_nonneg (inv_nonneg.mpr hD.le) (Finset.sum_nonneg fun ω _ => hK j ω a b)
      · exact le_rfl
    have hrowGen (a : α) (t : Finset α) (hf : ∀ ω, ¬ bad j a ω → keep a → isRow = true → ∀ b, K j ω a b = 0) :
        ∑ b ∈ t, Kj a b * w b ≤ (if isRow then R j * ((B : ℝ) / d) else R j) * w a := by
      by_cases ha : keep a
      · have heq : ∑ b ∈ t, Kj a b * w b = d⁻¹ * ∑ ω, ∑ b ∈ t.filter keep, K j ω a b * w b := by
          simp_rw [Kj, ha, true_and, ite_mul, zero_mul, ← Finset.sum_filter, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
        rw [heq]
        cases hdir : isRow with
        | true =>
          have hsub : ∑ ω, ∑ b ∈ t.filter keep, K j ω a b * w b =
              ∑ ω ∈ Finset.univ.filter (bad j a), ∑ b ∈ t.filter keep, K j ω a b * w b :=
            (Finset.sum_subset (Finset.subset_univ _) fun ω _ hω => by
              simp [hf ω (by simpa using hω) ha hdir]).symm
          rw [hsub]
          have hsum : (∑ ω ∈ Finset.univ.filter (bad j a), ∑ b ∈ t.filter keep, K j ω a b * w b) ≤ (B : ℝ) * (R j * w a) :=
            (Finset.sum_le_sum fun ω _ => hrow j a ω (t.filter keep)).trans
              (by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbad j a ha) (mul_nonneg (hR j) (hw a).le))
          exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hD.le)).trans_eq (by dsimp [d]; field_simp [hD.ne'])
        | false =>
          have hsum : (∑ ω : Ω, ∑ b ∈ t.filter keep, K j ω a b * w b) ≤ d * (R j * w a) :=
            (Finset.sum_le_sum fun ω _ => hrow j a ω (t.filter keep)).trans (by simp [d])
          exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hD.le)).trans_eq (by dsimp [d]; field_simp [hD.ne'])
      · simp only [Kj, ha, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
        cases isRow <;> exact mul_nonneg (by first | exact hR j | exact mul_nonneg (hR j) (div_nonneg (Nat.cast_nonneg B) hD.le)) (hw a).le
    have hcolGen (b : α) (s : Finset α) (hf : ∀ ω, ¬ bad j b ω → keep b → isRow = false → ∀ a, K j ω a b = 0) :
        ∑ a ∈ s, mass a * Kj a b * w a ≤ (if isRow then C j else C j * ((B : ℝ) / d)) * mass b * w b := by
      by_cases hb : keep b
      · have heq : ∑ a ∈ s, mass a * Kj a b * w a = d⁻¹ * ∑ ω, ∑ a ∈ s.filter keep, mass a * K j ω a b * w a := by
          have : ∀ a ∈ s, mass a * Kj a b * w a = if keep a then d⁻¹ * ∑ ω, mass a * K j ω a b * w a else 0 := fun a _ => by
            by_cases ha : keep a <;> simp [Kj, ha, hb]; rw [mul_left_comm, mul_assoc, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_congr rfl this, ← Finset.sum_filter, ← Finset.mul_sum, Finset.sum_comm]
        rw [heq]
        cases hdir : isRow with
        | false =>
          have hsub : ∑ ω, ∑ a ∈ s.filter keep, mass a * K j ω a b * w a =
              ∑ ω ∈ Finset.univ.filter (bad j b), ∑ a ∈ s.filter keep, mass a * K j ω a b * w a :=
            (Finset.sum_subset (Finset.subset_univ _) fun ω _ hω => by
              simp [hf ω (by simpa using hω) hb hdir]).symm
          rw [hsub]
          have hsum : (∑ ω ∈ Finset.univ.filter (bad j b), ∑ a ∈ s.filter keep, mass a * K j ω a b * w a) ≤
              (B : ℝ) * (C j * mass b * w b) :=
            (Finset.sum_le_sum fun ω _ => hcol j b ω (s.filter keep)).trans
              (by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbad j b hb) (mul_nonneg (mul_nonneg (hC j) (hm b)) (hw b).le))
          exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hD.le)).trans_eq (by dsimp [d]; field_simp [hD.ne'])
        | true =>
          have hsum : (∑ ω : Ω, ∑ a ∈ s.filter keep, mass a * K j ω a b * w a) ≤ d * (C j * mass b * w b) :=
            (Finset.sum_le_sum fun ω _ => hcol j b ω (s.filter keep)).trans (by simp [d])
          exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hD.le)).trans_eq (by dsimp [d]; field_simp [hD.ne'])
      · simp only [Kj, hb, and_false, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero]
        cases isRow <;> exact mul_nonneg (mul_nonneg (by first | exact hC j | exact mul_nonneg (hC j) (div_nonneg (Nat.cast_nonneg B) hD.le)) (hm b)) (hw b).le
    have hS := normBound_of_finiteSchur mass w Kj
      (if isRow then R j * ((B : ℝ) / d) else R j) (if isRow then C j else C j * ((B : ℝ) / d))
      hm hw hKnn (by cases isRow <;> [exact hR j; exact mul_nonneg (hR j) (div_nonneg (Nat.cast_nonneg B) hD.le)])
      (by cases isRow <;> [exact mul_nonneg (hC j) (div_nonneg (Nat.cast_nonneg B) hD.le); exact hC j])
      (fun a t => hrowGen a t fun ω hnb ha hd b => by simpa [hd] using hzero j a ω ha hnb b)
      (fun b s => hcolGen b s fun ω hnb hb hd a => by simpa [hd] using hzero j b ω hb hnb a)
    have hEq : Real.sqrt ((if isRow then R j * ((B : ℝ) / d) else R j) *
        (if isRow then C j else C j * ((B : ℝ) / d))) = Real.sqrt (R j * C j * ((B : ℝ) / d)) := by
      cases isRow <;> simp <;> ring_nf
    rw [hEq] at hS; exact hS
  intro s t f g
  have hKeq : ∀ a b, (((if keep a ∧ keep b then (Fintype.card Ω : ℝ)⁻¹ * ∑ j, ∑ ω, K j ω a b else 0 : ℝ)) : ℂ) =
      ∑ j, (((if keep a ∧ keep b then d⁻¹ * ∑ ω, K j ω a b else 0 : ℝ)) : ℂ) := fun a b => by
    by_cases h : keep a ∧ keep b
    · simp only [h, d, Finset.mul_sum]; simp [Complex.ofReal_sum]
    · simp [h]
  have hsum : (∑ a ∈ s, ∑ b ∈ t, (mass a : ℂ) * star (f a) *
        (((if keep a ∧ keep b then (Fintype.card Ω : ℝ)⁻¹ * ∑ j, ∑ ω, K j ω a b else 0 : ℝ)) : ℂ) * g b) =
      ∑ j, ∑ a ∈ s, ∑ b ∈ t, (mass a : ℂ) * star (f a) *
        (((if keep a ∧ keep b then d⁻¹ * ∑ ω, K j ω a b else 0 : ℝ)) : ℂ) * g b := by
    simp_rw [hKeq, Finset.mul_sum, Finset.sum_mul]
    simp_rw [Finset.sum_comm (s := t)]; rw [Finset.sum_comm]
  rw [hsum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hctx j s t f g).trans_eq ?_)
  simp_rw [mul_assoc, ← Finset.sum_mul]; rfl

private theorem normBound_of_pointwise_domination {α : Type*}
    (mass : α → ℝ) (K : α → α → ℂ) (H : α → α → ℝ) (C : ℝ)
    (hm : ∀ a, 0 ≤ mass a) (hH : ∀ a b, 0 ≤ H a b)
    (hdom : ∀ a b, ‖K a b‖ ≤ H a b) (hbound : NormBound mass (fun a b => (H a b : ℂ)) C) :
    NormBound mass K C := by
  classical
  intro s t f g
  have htri : ‖∑ a ∈ s, ∑ b ∈ t, (mass a : ℂ) * star (f a) * K a b * g b‖ ≤
      ∑ a ∈ s, ∑ b ∈ t, mass a * ‖f a‖ * H a b * ‖g b‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => by
      simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hm a)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hdom a b) (mul_nonneg (hm a) (norm_nonneg _))) (norm_nonneg _)))
  have hbase := hbound s t (fun a => (‖f a‖ : ℝ)) (fun b => (‖g b‖ : ℝ))
  have hsum : ∑ a ∈ s, ∑ b ∈ t, (mass a : ℂ) * star ((‖f a‖ : ℝ) : ℂ) * (H a b : ℂ) * ((‖g b‖ : ℝ) : ℂ) =
      ((∑ a ∈ s, ∑ b ∈ t, mass a * ‖f a‖ * H a b * ‖g b‖ : ℝ) : ℂ) := by simp
  rw [hsum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (hm a) (norm_nonneg _)) (hH a b)) (norm_nonneg _))] at hbase
  exact htri.trans (by simpa [Complex.norm_real, Real.norm_eq_abs] using hbase)

/-! ### Main proof of `MemoryRareTask` -/

private lemma sum_edgeChoice_eq {A : Model F P J m} {s : P.MemoryState (J + F.ell)}
    (f : EdgeChoice A s → ℝ) :
    (∑ v : Fin A.patternCount, ∑ u : P.Aux J, ∑ π : P.Permutations (J + F.ell),
      ∑ τ : P.Permutations (J + F.ell), ∑ tr : TransferChoice s, f (π, τ, v, u, tr)) =
      ∑ c : EdgeChoice A s, f c := by
  have hr : (∑ c : EdgeChoice A s, f c) =
      ∑ π : P.Permutations (J + F.ell), ∑ τ : P.Permutations (J + F.ell),
        ∑ v : Fin A.patternCount, ∑ u : P.Aux J, ∑ tr : TransferChoice s, f (π, τ, v, u, tr) := by
    unfold EdgeChoice; simp_rw [Fintype.sum_prod_type]
  rw [hr]
  have h1 : ∀ v : Fin A.patternCount, (∑ u : P.Aux J, ∑ π : P.Permutations (J + F.ell),
      ∑ τ : P.Permutations (J + F.ell), ∑ tr : TransferChoice s, f (π, τ, v, u, tr)) =
      ∑ π : P.Permutations (J + F.ell), ∑ u : P.Aux J,
        ∑ τ : P.Permutations (J + F.ell), ∑ tr : TransferChoice s, f (π, τ, v, u, tr) := fun _ => Finset.sum_comm
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  have h2 : ∀ v : Fin A.patternCount, (∑ u : P.Aux J, ∑ τ : P.Permutations (J + F.ell),
      ∑ tr : TransferChoice s, f (π, τ, v, u, tr)) =
      ∑ τ : P.Permutations (J + F.ell), ∑ u : P.Aux J, ∑ tr : TransferChoice s, f (π, τ, v, u, tr) := fun _ => Finset.sum_comm
  simp_rw [h2]; rw [Finset.sum_comm]

private lemma context_sum_eq_edgeChoice {A : Model F P J m} (s : P.MemoryState (J + F.ell))
    (g : EdgeChoice A s → ℝ) (isProm : Bool) :
    (∑ ctx : EdgeTransferContext A, ∑ O : OmissionChoices P (J + F.ell) F.ell,
      if isProm then
        ∑ πS : OmissionSmallFiber P J F.ell O, ∑ τ : P.Permutations (J + F.ell), ∑ tr : TransferChoice s,
          g (combinePermutations P ctx.2.2 πS.1, τ, ctx.1, ctx.2.1, tr)
      else
        ∑ π : P.Permutations (J + F.ell), ∑ τS : OmissionSmallFiber P J F.ell O, ∑ tr : TransferChoice s,
          g (π, combinePermutations P ctx.2.2 τS.1, ctx.1, ctx.2.1, tr)) =
      ∑ c : EdgeChoice A s, g c := by
  rw [← sum_edgeChoice_eq g, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  cases isProm
  · simp only [Bool.false_eq_true, ↓reduceIte]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (OmissionChoices P (J + F.ell) F.ell)))]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun π _ =>
      (sum_perms_eq_sum_big_omission_fiber P J F.ell (fun τ => ∑ tr : TransferChoice s, g (π, τ, v, u, tr))).symm
  · simp only [↓reduceIte]
    exact (sum_perms_eq_sum_big_omission_fiber P J F.ell
      (fun π => ∑ τ : P.Permutations (J + F.ell), ∑ tr : TransferChoice s, g (π, τ, v, u, tr))).symm

private lemma promotionContext_sum_eq {n : ℕ} (A : Model F P J m) (r : MemoryParameters F)
    (theta : ℝ) (i : Fin n) (s t : P.MemoryState (J + F.ell))
    (hΩpos : 0 < (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ)) :
    (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ)⁻¹ *
        ∑ ctx : EdgeTransferContext A, ∑ O : OmissionChoices P (J + F.ell) F.ell,
          promotionContextKernel A r theta i ctx O s t =
      edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s,
        if edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c then ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0 := by
  unfold promotionContextKernel
  let Ωc : ℝ := Fintype.card (OmissionChoices P (J + F.ell) F.ell)
  rw [show (∑ ctx : EdgeTransferContext A, ∑ O : OmissionChoices P (J + F.ell) F.ell,
      (Ωc * edgeSymmetryFactor P (J + F.ell)) *
        ∑ πS : OmissionSmallFiber P J F.ell O, ∑ τ : P.Permutations (J + F.ell), ∑ tr : TransferChoice s,
          let c : EdgeChoice A s := (combinePermutations P ctx.2.2 πS.1, τ, ctx.1, ctx.2.1, tr)
          if edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c then ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0) =
      (Ωc * edgeSymmetryFactor P (J + F.ell)) * ∑ ctx : EdgeTransferContext A, ∑ O : OmissionChoices P (J + F.ell) F.ell,
        ∑ πS : OmissionSmallFiber P J F.ell O, ∑ τ : P.Permutations (J + F.ell), ∑ tr : TransferChoice s,
          let c : EdgeChoice A s := (combinePermutations P ctx.2.2 πS.1, τ, ctx.1, ctx.2.1, tr)
          if edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c then ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0 by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm,
    ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hΩpos.ne', one_mul]
  congr 1
  simpa using context_sum_eq_edgeChoice (A := A) s (fun c =>
    if edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c then ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0) true

private lemma storeOnlyContext_sum_eq {n : ℕ} (A : Model F P J m) (r : MemoryParameters F)
    (theta : ℝ) (i : Fin n) (s t : P.MemoryState (J + F.ell))
    (hΩpos : 0 < (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ)) :
    (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ)⁻¹ *
        ∑ ctx : EdgeTransferContext A, ∑ O : OmissionChoices P (J + F.ell) F.ell,
          storeOnlyContextKernel A r theta i ctx O s t =
      edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s,
        if edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c then ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0 := by
  unfold storeOnlyContextKernel
  let Ωc : ℝ := Fintype.card (OmissionChoices P (J + F.ell) F.ell)
  rw [show (∑ ctx : EdgeTransferContext A, ∑ O : OmissionChoices P (J + F.ell) F.ell,
      (Ωc * edgeSymmetryFactor P (J + F.ell)) *
        ∑ π : P.Permutations (J + F.ell), ∑ τS : OmissionSmallFiber P J F.ell O, ∑ tr : TransferChoice s,
          let c : EdgeChoice A s := (π, combinePermutations P ctx.2.2 τS.1, ctx.1, ctx.2.1, tr)
          if edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c then ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0) =
      (Ωc * edgeSymmetryFactor P (J + F.ell)) * ∑ ctx : EdgeTransferContext A, ∑ O : OmissionChoices P (J + F.ell) F.ell,
        ∑ π : P.Permutations (J + F.ell), ∑ τS : OmissionSmallFiber P J F.ell O, ∑ tr : TransferChoice s,
          let c : EdgeChoice A s := (π, combinePermutations P ctx.2.2 τS.1, ctx.1, ctx.2.1, tr)
          if edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c then ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0 by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm,
    ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hΩpos.ne', one_mul]
  congr 1
  simpa using context_sum_eq_edgeChoice (A := A) s (fun c =>
    if edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c then ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0) false

private lemma contextKernel_rowCost_le {n : ℕ} (A : Model F P J m) (r : MemoryParameters F)
    (theta : ℝ) (i : Fin n) (ctx : EdgeTransferContext A) (O : OmissionChoices P (J + F.ell) F.ell)
    (s : P.MemoryState (J + F.ell)) (S : Finset (P.MemoryState (J + F.ell))) (isProm : Bool)
    (hVlo : ∀ g : P.Group, F.vMin ≤ P.V g) (hVpos : ∀ g : P.Group, 0 < P.V g)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (htiltedSum : ∀ g : P.BigGroup, ∑ p : P.Prime g.val, tiltedMu F P n g.val p ≤ 2)
    (Cprom Csmall0 : ℝ)
    (hCprom : ∀ Z' a : ℕ, a ≤ F.ell + m → (Z' : ℝ) ^ a * r.rho ^ (Z' - a) ≤ Cprom)
    (hCsmall0 : ∀ Y : ℕ, F.ell ≤ Y → (Y : ℝ) ^ F.ell * F.q ^ ((((Y - F.ell : ℕ)) : ℝ) / 2) ≤ Csmall0) :
    (∑ t ∈ S, (if isProm then promotionContextKernel A r theta i ctx O s t else storeOnlyContextKernel A r theta i ctx O s t) *
        P.memoryWeight r.v t) ≤
      (Erdos821.P3Edge.patternSup A ctx.1 * (A.pattern ctx.1).auxMass ctx.2.1 * P.memoryWeight r.v s *
        ((Erdos821.P3Edge.bigGroupConst F r m Cprom) ^ Fintype.card P.BigGroup *
          (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^ Fintype.card P.SmallGroup)) /
        (Fintype.card (P.BigPermutations (J + F.ell)) : ℝ) := by
  classical
  let DH : ℝ := (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ) * edgeSymmetryFactor P (J + F.ell)
  have hDHnn : 0 ≤ DH := mul_nonneg (Nat.cast_nonneg _) (edgeSymmetryFactor_nonneg P _)
  cases isProm
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : (∑ t ∈ S, storeOnlyContextKernel A r theta i ctx O s t * P.memoryWeight r.v t) ≤
        DH * ∑ π : P.Permutations (J + F.ell), ∑ τS : OmissionSmallFiber P J F.ell O,
          fixedContextRowCost A r n theta i ctx.1 ctx.2.1 s π (combinePermutations P ctx.2.2 τS.1) S := by
      unfold storeOnlyContextKernel
      change (∑ t ∈ S, DH * _ * P.memoryWeight r.v t) ≤ DH * _
      simp_rw [mul_assoc DH, ← Finset.mul_sum, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := S)]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun τS _ =>
        dirty_row_inner_le A r theta i ctx.1 ctx.2.1 s π (combinePermutations P ctx.2.2 τS.1) S edgeHasStoreOnly) hDHnn
    exact h1.trans (omissionSmallFiberTargetAverage_le P J F.ell O ctx.2.2
      (fun π τ => fixedContextRowCost A r n theta i ctx.1 ctx.2.1 s π τ S) _
      (fun τS π => fixedContextRowCost_le A r n theta i ctx.1 ctx.2.1 s π _ S hVlo hVpos htilted htiltedSum Cprom Csmall0 hCprom hCsmall0))
  · simp only [↓reduceIte]
    have h1 : (∑ t ∈ S, promotionContextKernel A r theta i ctx O s t * P.memoryWeight r.v t) ≤
        DH * ∑ πS : OmissionSmallFiber P J F.ell O, ∑ τ : P.Permutations (J + F.ell),
          fixedContextRowCost A r n theta i ctx.1 ctx.2.1 s (combinePermutations P ctx.2.2 πS.1) τ S := by
      unfold promotionContextKernel
      change (∑ t ∈ S, DH * _ * P.memoryWeight r.v t) ≤ DH * _
      simp_rw [mul_assoc DH, ← Finset.mul_sum, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := S)]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun πS _ => Finset.sum_le_sum fun τ _ =>
        dirty_row_inner_le A r theta i ctx.1 ctx.2.1 s (combinePermutations P ctx.2.2 πS.1) τ S edgeHasPromotion) hDHnn
    exact h1.trans (omissionSmallFiberAverage_le P J F.ell O ctx.2.2
      (fun π τ => fixedContextRowCost A r n theta i ctx.1 ctx.2.1 s π τ S) _
      (fun πS τ => fixedContextRowCost_le A r n theta i ctx.1 ctx.2.1 s _ τ S hVlo hVpos htilted htiltedSum Cprom Csmall0 hCprom hCsmall0))

private lemma contextKernel_colCost_le {n : ℕ} (A : Model F P J m) (r : MemoryParameters F)
    (theta : ℝ) (i : Fin n) (ctx : EdgeTransferContext A) (O : OmissionChoices P (J + F.ell) F.ell)
    (t : P.MemoryState (J + F.ell)) (S : Finset (P.MemoryState (J + F.ell))) (isProm : Bool)
    (hVlo : ∀ g : P.Group, F.vMin ≤ P.V g) (hVhi : ∀ g : P.Group, P.V g ≤ F.vMax)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (htiltedSum : ∀ g : P.BigGroup, ∑ p : P.Prime g.val, tiltedMu F P n g.val p ≤ 2)
    (Cprom Csmall0 : ℝ)
    (hCprom : ∀ Z' a : ℕ, a ≤ F.ell + m → (Z' : ℝ) ^ a * r.rho ^ (Z' - a) ≤ Cprom)
    (hCsmall0 : ∀ Y : ℕ, F.ell ≤ Y → (Y : ℝ) ^ F.ell * F.q ^ ((((Y - F.ell : ℕ)) : ℝ) / 2) ≤ Csmall0) :
    (∑ s ∈ S, P.memoryMass F J n s *
        (if isProm then promotionContextKernel A r theta i ctx O s t else storeOnlyContextKernel A r theta i ctx O s t) *
        P.memoryWeight r.v s) ≤
      (Erdos821.P3Edge.patternSup A ctx.1 * (A.pattern ctx.1).auxMass ctx.2.1 * P.memoryMass F J n t * P.memoryWeight r.v t *
        ((Erdos821.P3Edge.colRevConst F m) ^ Fintype.card P.BigGroup *
          (Erdos821.P3Edge.bigGroupConst F r m Cprom) ^ Fintype.card P.BigGroup *
          (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^ Fintype.card P.SmallGroup)) /
        (Fintype.card (P.BigPermutations (J + F.ell)) : ℝ) := by
  classical
  have hVpos : ∀ g : P.Group, 0 < P.V g := fun g => lt_of_lt_of_le F.vMin_pos (hVlo g)
  let DH : ℝ := (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ) * edgeSymmetryFactor P (J + F.ell)
  have hDHnn : 0 ≤ DH := mul_nonneg (Nat.cast_nonneg _) (edgeSymmetryFactor_nonneg P _)
  cases isProm
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : (∑ s ∈ S, P.memoryMass F J n s * storeOnlyContextKernel A r theta i ctx O s t * P.memoryWeight r.v s) ≤
        DH * ∑ π : P.Permutations (J + F.ell), ∑ τS : OmissionSmallFiber P J F.ell O,
          fixedContextColumnCost A r n theta i ctx.1 ctx.2.1 t π (combinePermutations P ctx.2.2 τS.1) S := by
      unfold storeOnlyContextKernel fixedContextColumnCost
      have hpt : ∀ s ∈ S, P.memoryMass F J n s * (DH * ∑ π : P.Permutations (J + F.ell), ∑ τS : OmissionSmallFiber P J F.ell O,
          ∑ tr : TransferChoice s, if edgeChoiceValid A .dirty i s t (π, combinePermutations P ctx.2.2 τS.1, ctx.1, ctx.2.1, tr) ∧
              edgeHasStoreOnly (π, combinePermutations P ctx.2.2 τS.1, ctx.1, ctx.2.1, tr) then
            ‖edgeChoiceCoefficient A n r.rho theta i s t (π, combinePermutations P ctx.2.2 τS.1, ctx.1, ctx.2.1, tr)‖ else 0) *
          P.memoryWeight r.v s ≤
          DH * ∑ π : P.Permutations (J + F.ell), ∑ τS : OmissionSmallFiber P J F.ell O,
            ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)), ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
              Erdos821.P3Edge.colSourceMapSum F r n theta i A t π (combinePermutations P ctx.2.2 τS.1) ctx.1 ctx.2.1 B A_retr s := fun s _ => by
        rw [show ∀ x y z : ℝ, x * (DH * y) * z = DH * (x * y * z) by intros; ring]
        refine mul_le_mul_of_nonneg_left ?_ hDHnn
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun π _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_le_sum fun τS _ =>
          dirty_col_inner_le A r theta i ctx.1 ctx.2.1 s t π (combinePermutations P ctx.2.2 τS.1) edgeHasStoreOnly
            (Erdos821.P3Edge.memoryMass_nonneg F J n hVpos htilted s)
      refine (Finset.sum_le_sum hpt).trans_eq ?_
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := S)]
    exact h1.trans (omissionSmallFiberTargetAverage_le P J F.ell O ctx.2.2
      (fun π τ => fixedContextColumnCost A r n theta i ctx.1 ctx.2.1 t π τ S) _
      (fun τS π => fixedContextColumnCost_le A r n theta i ctx.1 ctx.2.1 t π _ S hVlo hVhi htilted htiltedSum Cprom Csmall0 hCprom hCsmall0))
  · simp only [↓reduceIte]
    have h1 : (∑ s ∈ S, P.memoryMass F J n s * promotionContextKernel A r theta i ctx O s t * P.memoryWeight r.v s) ≤
        DH * ∑ πS : OmissionSmallFiber P J F.ell O, ∑ τ : P.Permutations (J + F.ell),
          fixedContextColumnCost A r n theta i ctx.1 ctx.2.1 t (combinePermutations P ctx.2.2 πS.1) τ S := by
      unfold promotionContextKernel fixedContextColumnCost
      have hpt : ∀ s ∈ S, P.memoryMass F J n s * (DH * ∑ πS : OmissionSmallFiber P J F.ell O, ∑ τ : P.Permutations (J + F.ell),
          ∑ tr : TransferChoice s, if edgeChoiceValid A .dirty i s t (combinePermutations P ctx.2.2 πS.1, τ, ctx.1, ctx.2.1, tr) ∧
              edgeHasPromotion (combinePermutations P ctx.2.2 πS.1, τ, ctx.1, ctx.2.1, tr) then
            ‖edgeChoiceCoefficient A n r.rho theta i s t (combinePermutations P ctx.2.2 πS.1, τ, ctx.1, ctx.2.1, tr)‖ else 0) *
          P.memoryWeight r.v s ≤
          DH * ∑ πS : OmissionSmallFiber P J F.ell O, ∑ τ : P.Permutations (J + F.ell),
            ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)), ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
              Erdos821.P3Edge.colSourceMapSum F r n theta i A t (combinePermutations P ctx.2.2 πS.1) τ ctx.1 ctx.2.1 B A_retr s := fun s _ => by
        rw [show ∀ x y z : ℝ, x * (DH * y) * z = DH * (x * y * z) by intros; ring]
        refine mul_le_mul_of_nonneg_left ?_ hDHnn
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun πS _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_le_sum fun τ _ =>
          dirty_col_inner_le A r theta i ctx.1 ctx.2.1 s t (combinePermutations P ctx.2.2 πS.1) τ edgeHasPromotion
            (Erdos821.P3Edge.memoryMass_nonneg F J n hVpos htilted s)
      refine (Finset.sum_le_sum hpt).trans_eq ?_
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := S)]
    exact h1.trans (omissionSmallFiberAverage_le P J F.ell O ctx.2.2
      (fun π τ => fixedContextColumnCost A r n theta i ctx.1 ctx.2.1 t π τ S) _
      (fun πS τ => fixedContextColumnCost_le A r n theta i ctx.1 ctx.2.1 t _ τ S hVlo hVhi htilted htiltedSum Cprom Csmall0 hCprom hCsmall0))

theorem memoryRareTask_holds (F : FixedData) (r : MemoryParameters F) :
    MemoryRareTask F r := by
  classical
  intro m C₁
  obtain ⟨Cprom, _, hCprom⟩ := Erdos821.P3Edge.promo_allmaps_bound r.rho r.rho_pos r.rho_lt (F.ell + m)
  obtain ⟨Csmall0, _, hCsmall0⟩ := Erdos821.P3Edge.small_count_damp F.q F.q_pos F.q_lt F.ell
  have hCb_ge := Erdos821.P3Edge.bigGroupConst_ge_one F r m Cprom
  have hCcol_ge := Erdos821.P3Edge.colRevConst_ge_one F m
  have hCs_ge : 1 ≤ max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0) := le_max_left _ _
  let CB2 := Erdos821.P3Edge.colRevConst F m * Erdos821.P3Edge.bigGroupConst F r m Cprom *
    Erdos821.P3Edge.bigGroupConst F r m Cprom
  let CS2 := max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0) *
    max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)
  have hCB2_ge : 1 ≤ CB2 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCcol_ge hCb_ge) hCb_ge
  have hCS2_ge : 1 ≤ CS2 := one_le_mul_of_one_le_of_one_le hCs_ge hCs_ge
  let Kbig := F.C₀ * Real.log CB2
  let Ksmall := F.C₀ * Real.log CS2
  refine ⟨C₁ + Kbig + Ksmall, fun J C₂ => ?_⟩
  obtain ⟨xbad, hxbad⟩ := promotionWitness_bad_card_le_eventually F C₂ J m
  let xfact : ℝ := 10 * ((Erdos821.P3Edge.taylorTerms F).factorial : ℝ)
  refine ⟨max (max 3 (Real.exp xfact)) xbad, fun x hx P hP A hA hk0 hk theta i phi hphi => ?_⟩
  have hx3 : 3 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hxexp : Real.exp xfact ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hxbad' : xbad ≤ x := (le_max_right _ _).trans hx
  have hL1 : 1 < L x := Erdos821.P3Edge.one_lt_L hx3
  have hLpos : 0 < L x := zero_lt_one.trans hL1
  have hL10 : xfact ≤ L x := by have := Real.log_le_log (Real.exp_pos _) hxexp; rwa [Real.log_exp] at this
  have hVlo : ∀ g : P.Group, F.vMin ≤ P.V g := fun g => (hP.2.2.2.2.1 g).1
  have hVhi : ∀ g : P.Group, P.V g ≤ F.vMax := fun g => (hP.2.2.2.2.1 g).2
  have hVpos : ∀ g : P.Group, 0 < P.V g := fun g => Erdos821.P3Edge.V_pos_of_adm hP g
  have htilted_nn : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P (N x) g.val p :=
    fun g p => (Erdos821.P3Edge.tiltedMu_pos hL1.le hP (N x) rfl hL10 g p).le
  have htilted_sum : ∀ g : P.BigGroup, ∑ p : P.Prime g.val, tiltedMu F P (N x) g.val p ≤ 2 :=
    fun g => Erdos821.P3Edge.tiltedMu_sum_le_two hL1.le hP (N x) rfl hL10 g
  have hbig_pow : CB2 ^ Fintype.card P.BigGroup ≤ (L x) ^ Kbig :=
    Erdos821.P3Edge.pow_groups_le_rpow CB2 (zero_lt_one.trans_le hCB2_ge) _ F.C₀ (L x) Kbig
      F.C₀_pos hL1 (mul_nonneg F.C₀_pos.le (Real.log_nonneg hCB2_ge)) le_rfl
      (by simpa [PrimeGroups.bigGroups, Fintype.card_subtype, T] using hP.2.2.2.1)
  have hsmall_pow : CS2 ^ Fintype.card P.SmallGroup ≤ (L x) ^ Ksmall :=
    Erdos821.P3Edge.pow_groups_le_rpow CS2 (zero_lt_one.trans_le hCS2_ge) _ F.C₀ (L x) Ksmall
      F.C₀_pos hL1 (mul_nonneg F.C₀_pos.le (Real.log_nonneg hCS2_ge)) le_rfl
      (by simpa [PrimeGroups.smallGroups, Fintype.card_subtype, T] using hP.2.1)
  let Gr := Erdos821.P3Edge.bigGroupConst F r m Cprom ^ Fintype.card P.BigGroup *
    (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^ Fintype.card P.SmallGroup
  let Gc := Erdos821.P3Edge.colRevConst F m ^ Fintype.card P.BigGroup * Gr
  have hGr : 1 ≤ Gr := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCb_ge) (one_le_pow₀ hCs_ge)
  have hGc : 1 ≤ Gc := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCcol_ge) hGr
  let BP : ℝ := Fintype.card (P.BigPermutations (J + F.ell))
  have hBP : 0 < BP := by have : Nonempty (P.BigPermutations (J + F.ell)) := ⟨fun _ => Equiv.refl _⟩; exact Nat.cast_pos.mpr Fintype.card_pos
  let a : EdgeTransferContext A → ℝ := fun ctx => Erdos821.P3Edge.patternSup A ctx.1 * (A.pattern ctx.1).auxMass ctx.2.1 / BP
  have ha : ∀ ctx, 0 ≤ a ctx := fun ctx =>
    div_nonneg (mul_nonneg (Erdos821.P3Edge.patternSup_nonneg A ctx.1) (auxMass_nonneg _ _ hVpos)) hBP.le
  let R : EdgeTransferContext A → ℝ := fun ctx => a ctx * Gr
  let C : EdgeTransferContext A → ℝ := fun ctx => a ctx * Gc
  let keep (s : P.MemoryState (J + F.ell)) : Prop := P.memorySize s ≤ memoryCutoff x
  let mass := P.memoryMass F J (N x)
  have hm : ∀ s, 0 ≤ mass s := fun s => Erdos821.P3Edge.memoryMass_nonneg F J (N x) hVpos htilted_nn s
  have hw : ∀ s : P.MemoryState (J + F.ell), 0 < P.memoryWeight r.v s := fun s => Erdos821.P3Edge.memoryWeight_pos r s
  let Ωc : ℝ := Fintype.card (OmissionChoices P (J + F.ell) F.ell)
  have hΩ : Ωc = (omissionNumber F P J : ℝ) := by dsimp [Ωc]; rw [omissionChoices_card_eq_number]
  have hΩpos : 0 < Ωc := by rw [hΩ]; exact_mod_cast pow_pos (Nat.choose_pos (Nat.le_add_left _ _)) _
  let DH : ℝ := Ωc * edgeSymmetryFactor P (J + F.ell)
  have hDHnn : 0 ≤ DH := mul_nonneg (Nat.cast_nonneg _) (edgeSymmetryFactor_nonneg P _)
  have hpromNB := normBound_sum_projected_sparse mass (P.memoryWeight r.v) keep
    (fun ctx O s t => promotionContextKernel A r theta i ctx O s t)
    (fun ctx s O => ∃ idx : OldMemoryIndex s, PromotionWitness A (A.pattern ctx.1) (edgeForward i) ctx.2.1 s ctx.2.2 idx O)
    R C (memoryCutoff x) true hm hw
    (fun ctx O s t => mul_nonneg hDHnn (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by dsimp only; split_ifs <;> positivity))
    (fun ctx => mul_nonneg (ha ctx) (by linarith)) (fun ctx => mul_nonneg (ha ctx) (by linarith))
    hΩpos
    (fun ctx s O S => by
      have h := contextKernel_rowCost_le A r theta i ctx O s S true hVlo hVpos htilted_nn htilted_sum Cprom Csmall0 hCprom hCsmall0
      simp only [↓reduceIte] at h
      exact h.trans_eq (by simp only [R, a, Gr, BP]; ring))
    (fun ctx t O S => by
      have h := contextKernel_colCost_le A r theta i ctx O t S true hVlo hVhi htilted_nn htilted_sum Cprom Csmall0 hCprom hCsmall0
      simp only [↓reduceIte] at h
      exact h.trans_eq (by simp only [C, a, Gc, Gr, BP]; ring))
    (fun ctx s hs => by convert hxbad x hxbad' P hP A hk0 hk (A.pattern ctx.1) (edgeForward i) ctx.2.1 s ctx.2.2 hs)
    (fun ctx s O _ hnb t => by
      simp only [↓reduceIte]
      unfold promotionContextKernel
      rw [Finset.sum_eq_zero fun πS _ => Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun tr _ => ?_, mul_zero]
      dsimp only
      by_cases hp : edgeChoiceValid A .dirty i s t (combinePermutations P ctx.2.2 πS.1, τ, ctx.1, ctx.2.1, tr) ∧
          edgeHasPromotion (combinePermutations P ctx.2.2 πS.1, τ, ctx.1, ctx.2.1, tr)
      · obtain ⟨g, hne⟩ := hp.2; obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        exact False.elim (hnb ⟨⟨g, tr.2.2 g ⟨j, hj⟩⟩, combinePermutations P ctx.2.2 πS.1, permuteActive τ t, tr,
          fun g' => by simp [combinePermutations, g'.property], hp.1.1, ⟨j, hj⟩, rfl,
          (omissionOfPerm_combinePermutations P J F.ell _ _).trans πS.2 |>.symm⟩)
      · simp [hp])
  have hstoreNB := normBound_sum_projected_sparse mass (P.memoryWeight r.v) keep
    (fun ctx O s t => storeOnlyContextKernel A r theta i ctx O s t)
    (fun ctx t O => ∃ idx : OldMemoryIndex t, PromotionWitness A (A.pattern ctx.1) (!(edgeForward i)) ctx.2.1 t ctx.2.2 idx O)
    R C (memoryCutoff x) false hm hw
    (fun ctx O s t => mul_nonneg hDHnn (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by dsimp only; split_ifs <;> positivity))
    (fun ctx => mul_nonneg (ha ctx) (by linarith)) (fun ctx => mul_nonneg (ha ctx) (by linarith))
    hΩpos
    (fun ctx s O S => by
      have h := contextKernel_rowCost_le A r theta i ctx O s S false hVlo hVpos htilted_nn htilted_sum Cprom Csmall0 hCprom hCsmall0
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact h.trans_eq (by simp only [R, a, Gr, BP]; ring))
    (fun ctx t O S => by
      have h := contextKernel_colCost_le A r theta i ctx O t S false hVlo hVhi htilted_nn htilted_sum Cprom Csmall0 hCprom hCsmall0
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact h.trans_eq (by simp only [C, a, Gc, Gr, BP]; ring))
    (fun ctx t ht => by convert hxbad x hxbad' P hP A hk0 hk (A.pattern ctx.1) (!(edgeForward i)) ctx.2.1 t ctx.2.2 ht)
    (fun ctx t O _ hnb s => by
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold storeOnlyContextKernel
      rw [Finset.sum_eq_zero fun π _ => Finset.sum_eq_zero fun τS _ => Finset.sum_eq_zero fun tr _ => ?_, mul_zero]
      dsimp only
      by_cases hp : edgeChoiceValid A .dirty i s t (π, combinePermutations P ctx.2.2 τS.1, ctx.1, ctx.2.1, tr) ∧
          edgeHasStoreOnly (π, combinePermutations P ctx.2.2 τS.1, ctx.1, ctx.2.1, tr)
      · obtain ⟨g, hne⟩ := hp.2.1; obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        obtain ⟨trRev, _, hprom, hrev⟩ := rawEdgeValid_reverse A (A.pattern ctx.1) (edgeForward i) ctx.2.1
          (permuteActive π s) (permuteActive (combinePermutations P ctx.2.2 τS.1) t) tr hp.1.1
        have hj' : j ∈ trRev.2.1 g := by rw [hprom g]; exact hj
        exact False.elim (hnb ⟨⟨g, trRev.2.2 g ⟨j, hj'⟩⟩, combinePermutations P ctx.2.2 τS.1, permuteActive π s, trRev,
          fun g' => by simp [combinePermutations, g'.property], hrev, ⟨j, hj'⟩, rfl,
          (omissionOfPerm_combinePermutations P J F.ell _ _).trans τS.2 |>.symm⟩)
      · simp [hp])
  let K₁ (s t : P.MemoryState (J + F.ell)) : ℝ :=
    if keep s ∧ keep t then Ωc⁻¹ * ∑ ctx : EdgeTransferContext A, ∑ O : OmissionChoices P (J + F.ell) F.ell,
      promotionContextKernel A r theta i ctx O s t else 0
  let K₂ (s t : P.MemoryState (J + F.ell)) : ℝ :=
    if keep s ∧ keep t then Ωc⁻¹ * ∑ ctx : EdgeTransferContext A, ∑ O : OmissionChoices P (J + F.ell) F.ell,
      storeOnlyContextKernel A r theta i ctx O s t else 0
  have hdirty : NormBound mass (projectKernel keep (memoryEdgeKernel A (N x) r.rho theta i .dirty phi))
      ((∑ ctx : EdgeTransferContext A, Real.sqrt (R ctx * C ctx * ((memoryCutoff x : ℝ) / Ωc))) +
        ∑ ctx : EdgeTransferContext A, Real.sqrt (R ctx * C ctx * ((memoryCutoff x : ℝ) / Ωc))) :=
    normBound_of_pointwise_domination mass _ (fun s t => K₁ s t + K₂ s t) _ hm
      (fun s t => add_nonneg
        (by dsimp [K₁]; split_ifs
            · exact mul_nonneg (inv_nonneg.mpr hΩpos.le) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                mul_nonneg hDHnn (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by dsimp only; split_ifs <;> positivity))
            · exact le_rfl)
        (by dsimp [K₂]; split_ifs
            · exact mul_nonneg (inv_nonneg.mpr hΩpos.le) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                mul_nonneg hDHnn (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by dsimp only; split_ifs <;> positivity))
            · exact le_rfl))
      (fun s t => by
        by_cases hk' : keep s ∧ keep t
        · simp only [projectKernel, K₁, K₂, hk'.1, hk'.2, and_self, ↓reduceIte]
          rw [promotionContext_sum_eq A r theta i s t hΩpos, storeOnlyContext_sum_eq A r theta i s t hΩpos,
            ← mul_add, ← Finset.sum_add_distrib]
          refine (memoryEdgeKernel_norm_le A (N x) r.rho theta i .dirty phi hphi s t).trans_eq ?_
          unfold absoluteMemoryEdgeKernel; congr 1
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases hv : edgeChoiceValid A .dirty i s t c
          · by_cases hp : edgeHasPromotion c
            · simp [hv, hp, edgeHasStoreOnly]
            · have hs : ∃ g : P.BigGroup, c.2.2.2.2.1 g ≠ ∅ := by
                rcases hv.2 with ⟨g, hne⟩
                exact hne.elim (fun h => ⟨g, h⟩) (fun h => False.elim (hp ⟨g, h⟩))
              simp [hv, hp, edgeHasStoreOnly, hs]
          · simp [hv]
        · simp [projectKernel, K₁, K₂, hk'])
      (by
        convert Erdos821.S2Core.normBound_add mass _ _ _ _ hpromNB hstoreNB using 1
        funext a b; by_cases h : keep a ∧ keep b <;> simp [K₁, K₂, Ωc, h])
  let X := Real.sqrt (Gr * Gc * ((memoryCutoff x : ℝ) / Ωc))
  have hsum_a : ∑ ctx : EdgeTransferContext A, a ctx = A.patternMass := by
    rw [← Erdos821.P3Edge.sum_patternSup_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Fintype.sum_prod_type]
    dsimp only [a]
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hbp : ∀ u : P.Aux J, BP * (Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u / BP) =
        Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u := fun u => by field_simp [hBP.ne']
    simp_rw [show ∀ u, (Fintype.card (P.BigPermutations (J + F.ell)) : ℝ) *
      (Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u / BP) = _ from hbp]
    rw [← Finset.mul_sum, Erdos821.P3Edge.auxMass_sum_eq_one (A.pattern v) (fun g => (hVpos g).ne'), mul_one]
  have hconst : (∑ ctx : EdgeTransferContext A, Real.sqrt (R ctx * C ctx * ((memoryCutoff x : ℝ) / Ωc))) =
      A.patternMass * X := by
    have hpt : ∀ ctx, Real.sqrt (R ctx * C ctx * ((memoryCutoff x : ℝ) / Ωc)) = a ctx * X := fun ctx => by
      rw [show R ctx * C ctx * ((memoryCutoff x : ℝ) / Ωc) = (a ctx) ^ 2 * (Gr * Gc * ((memoryCutoff x : ℝ) / Ωc)) by
        simp only [R, C]; ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (ha ctx)]
    simp_rw [hpt]; rw [← Finset.sum_mul, hsum_a]
  have hGG1 : 1 ≤ Gr * Gc := one_le_mul_of_one_le_of_one_le hGr hGc
  have hsqrtGG : Real.sqrt (Gr * Gc) ≤ (L x) ^ Kbig * (L x) ^ Ksmall := by
    calc Real.sqrt (Gr * Gc) ≤ Gr * Gc := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
      _ = CB2 ^ Fintype.card P.BigGroup * CS2 ^ Fintype.card P.SmallGroup := by simp only [Gr, Gc, CB2, CS2, mul_pow]; ring
      _ ≤ (L x) ^ Kbig * (L x) ^ Ksmall := mul_le_mul hbig_pow hsmall_pow (pow_nonneg (by linarith) _) (Real.rpow_nonneg hLpos.le _)
  have hmain : A.patternMass * X ≤ (L x) ^ (C₁ + Kbig + Ksmall) * Real.sqrt ((memoryCutoff x : ℝ) / (omissionNumber F P J : ℝ)) := by
    rw [show X = Real.sqrt (Gr * Gc) * Real.sqrt ((memoryCutoff x : ℝ) / Ωc) from Real.sqrt_mul (by linarith) _,
      ← hΩ, Real.rpow_add hLpos, Real.rpow_add hLpos, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hA hsqrtGG (Real.sqrt_nonneg _) (Real.rpow_nonneg hLpos.le _))
      (Real.sqrt_nonneg _)).trans_eq (by ring)
  rw [hconst] at hdirty
  intro S T f g
  exact (hdirty S T f g).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

end Erdos821.P3Rare

open Erdos821.Blueprint.Graph Erdos821.S2Core in
theorem Erdos821.S2Core.MemoryRareTask_proof (F : FixedData) (r : MemoryParameters F) :
    Erdos821.S2Core.MemoryRareTask F r :=
  Erdos821.P3Rare.memoryRareTask_holds F r
