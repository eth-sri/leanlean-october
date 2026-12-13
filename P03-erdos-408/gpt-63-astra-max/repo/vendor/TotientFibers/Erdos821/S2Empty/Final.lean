module

public import Erdos821.S2Empty.BoundaryAssembly
public import Erdos821.S2.MassDecomposition

@[expose] public noncomputable section

namespace Erdos821.S2Empty
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable

theorem fintype_sum_const_mul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    (∑ x, c * f x) = c * ∑ x, f x := by
  classical
  exact Finset.mul_sum (s := Finset.univ) f c |>.symm

theorem initial_boundary_mass_factorization (F : FixedData) (P : PrimeGroups)
    (J m n : ℕ) (A : Model F P J m)
    (hV : ∀ g, 0 < P.V g)
    (hbase : ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      0 < baselinePrime F n p.val) :
    Erdos821.S2Core.initialMemoryBoundaryMass A n =
      (Fintype.card P.SmallResidues : ℝ)⁻¹ *
        (∏ g : P.SmallGroup, (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ)) *
        ((∑ y : P.SmallResidues, ∑ s : SmallLabels P (J + F.ell),
            if ∀ g : P.SmallGroup, smallLocalGood g (y g) <| s g then (1 : ℝ) else 0) *
          ∑ b : BigLabels P (J + F.ell), bigLabelWeight F P n (J + F.ell) b) := by
  classical
  let M := J + F.ell
  let C := (Fintype.card P.SmallResidues : ℝ)⁻¹ *
    ∏ g : P.SmallGroup, (P.V g.val) ^ (-(M : ℕ) : ℤ)
  have hCardNat : 0 < Fintype.card P.SmallResidues := Fintype.card_pos_iff.mpr ⟨fun _ _ => 0⟩
  have hCard : 0 < (Fintype.card P.SmallResidues : ℝ) := by exact_mod_cast hCardNat
  have hsmallProd : 0 < ∏ g : P.SmallGroup, (P.V g.val) ^ (-(M : ℕ) : ℤ) := by
    apply Finset.prod_pos
    intro g _
    exact zpow_pos (hV g.val) _
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos (inv_pos.mpr hCard) hsmallProd
  have htilt (g : P.BigGroup) (p : P.Prime g.val) :
      0 < tiltedMu F P n g.val p := by
    unfold tiltedMu
    exact inv_pos.mpr <| mul_pos (mul_pos (hV g.val) <| by
      exact_mod_cast (P.prime g.val p.val p.property).pos) <| hbase g p
  have hweight (b : BigLabels P M) : 0 ≤ bigLabelWeight F P n M b := by
    apply Finset.prod_nonneg
    intro g _
    apply Finset.prod_nonneg
    intro j _
    exact (htilt g (b g j)).le
  have hterm (y : P.SmallResidues) (a : P.Labels M) :
      |P.memoryMass F J n (y, a, fun _ => 0)| =
        if P.smallPhysical y a then
          C * bigLabelWeight F P n M ((labelSplitEquiv P M a).2) else 0 := by
    rw [Erdos821.S2Core.memoryMass_empty]
    by_cases hs : P.smallPhysical y a
    · rw [ite_eq_left hs]
      have hcoeff :
          (Fintype.card P.SmallResidues : ℝ)⁻¹ *
              (∏ g : P.SmallGroup, (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ)) = C := rfl
      have hbig :
          (∏ g : P.BigGroup, ∏ j : Fin (J + F.ell),
            tiltedMu F P n g.val (a g.val j)) =
              bigLabelWeight F P n M ((labelSplitEquiv P M a).2) := rfl
      calc
        _ = |C * bigLabelWeight F P n M ((labelSplitEquiv P M a).2)| := rfl
        _ = _ := by
          rw [abs_of_nonneg <| mul_nonneg hC.le <| hweight _, ite_eq_left hs]
    · simp [hs]
  unfold Erdos821.S2Core.initialMemoryBoundaryMass
  simp_rw [hterm]
  change
    (∑ y : P.SmallResidues, ∑ a : P.Labels M,
      if P.smallPhysical y a then
        C * bigLabelWeight F P n M ((labelSplitEquiv P M a).2) else 0) = _
  calc
    _ = ∑ y : P.SmallResidues, ∑ a : P.Labels M,
        C * (if P.smallPhysical y a then
          bigLabelWeight F P n M ((labelSplitEquiv P M a).2) else 0) := by
      grind
    _ = C * ∑ y : P.SmallResidues, ∑ a : P.Labels M,
        if P.smallPhysical y a then
          bigLabelWeight F P n M ((labelSplitEquiv P M a).2) else 0 := Eq.trans (by
          apply Finset.sum_congr rfl
          intro y _
          apply fintype_sum_const_mul)
        <| fintype_sum_const_mul C fun y =>
          ∑ a : P.Labels M,
            if P.smallPhysical y a then
              bigLabelWeight F P n M ((labelSplitEquiv P M a).2) else 0
    _ = C * ((∑ y : P.SmallResidues, ∑ s : SmallLabels P M,
          if ∀ g : P.SmallGroup, smallLocalGood g (y g) <| s g then (1 : ℝ) else 0) *
        ∑ b : BigLabels P M, bigLabelWeight F P n M b) := by
      congr 1
      calc
        _ = ∑ y : P.SmallResidues,
            (∑ s : SmallLabels P M,
              if ∀ g : P.SmallGroup, smallLocalGood g (y g) <| s g then (1 : ℝ) else 0) *
              ∑ b : BigLabels P M, bigLabelWeight F P n M b := by
          apply Finset.sum_congr rfl
          intro y _
          apply full_label_sum_factor
        _ = _ := by rw [Finset.sum_mul]
    _ = _ := rfl

theorem small_boundary_factor_le_one (P : PrimeGroups) (M : ℕ)
    (hV : ∀ g, 0 < P.V g) :
    (Fintype.card P.SmallResidues : ℝ)⁻¹ *
      (∏ g : P.SmallGroup, P.V g.val ^ (-(M : ℤ))) *
      (∑ y : P.SmallResidues, ∑ s : SmallLabels P M,
        if ∀ g : P.SmallGroup, smallLocalGood g (y g) <| s g then (1 : ℝ) else 0) ≤ 1 := by
  classical
  let localFactor (g : P.SmallGroup) : ℝ :=
    (Fintype.card <| SmallLocalResidues P g : ℝ)⁻¹ *
      P.V g.val ^ (-(M : ℤ)) *
      (∑ a : Fin M → P.Prime g.val, ∑ y : SmallLocalResidues P g,
        if smallLocalGood g y a then (1 : ℝ) else 0)
  have hcardInv : (Fintype.card P.SmallResidues : ℝ)⁻¹ =
      ∏ g : P.SmallGroup, (Fintype.card <| SmallLocalResidues P g : ℝ)⁻¹ := by
    rw [show (Fintype.card P.SmallResidues : ℝ) =
      ∏ g : P.SmallGroup, (Fintype.card <| SmallLocalResidues P g : ℝ) by
      simp [PrimeGroups.SmallResidues, SmallLocalResidues, Fintype.card_pi]]
    simp [Finset.prod_inv_distrib]
  have hfactor :
      (Fintype.card P.SmallResidues : ℝ)⁻¹ *
        (∏ g : P.SmallGroup, P.V g.val ^ (-(M : ℤ))) *
        (∑ y : P.SmallResidues, ∑ s : SmallLabels P M,
          if ∀ g : P.SmallGroup, smallLocalGood g (y g) <| s g then (1 : ℝ) else 0) =
        ∏ g : P.SmallGroup, localFactor g := by
    rw [small_choice_sum_eq_prod P M, hcardInv]
    dsimp [localFactor]
    symm
    trans (∏ g : P.SmallGroup,
            (Fintype.card <| SmallLocalResidues P g : ℝ)⁻¹ *
              P.V g.val ^ (-(M : ℤ))) *
            (∏ g : P.SmallGroup,
              ∑ a : Fin M → P.Prime g.val, ∑ y : SmallLocalResidues P g,
                if smallLocalGood g y a then (1 : ℝ) else 0)
    · rw [Finset.prod_mul_distrib]
    · rw [Finset.prod_mul_distrib]
  have hlocal_le (g : P.SmallGroup) : localFactor g ≤ 1 := by
    dsimp [localFactor]
    change (Fintype.card ((p : P.Prime g.val) → ZMod p.val) : ℝ)⁻¹ *
        P.V g.val ^ (-(M : ℤ)) *
        (∑ a : Fin M → P.Prime g.val, ∑ y : SmallLocalResidues P g,
          if smallLocalGood g y a then (1 : ℝ) else 0) ≤ 1
    have hsumEq :
        (∑ a : Fin M → P.Prime g.val, ∑ y : SmallLocalResidues P g,
          if smallLocalGood g y a then (1 : ℝ) else 0) =
        (∑ a : Fin M → P.Prime g.val, ∑ y : (p : P.Prime g.val) → ZMod p.val,
          if Function.Injective a ∧ (∀ i, y (a i) = 0) then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : Function.Injective a ∧ (∀ i, y (a i) = 0)
      · simp [smallLocalGood, h]
      · simp [smallLocalGood, h]
    rw [hsumEq]
    exact local_small_group_mass_le_one P g.val M <| hV g.val
  have hlocal_nonneg (g : P.SmallGroup) : 0 ≤ localFactor g := by
    dsimp [localFactor]
    apply mul_nonneg
    · apply mul_nonneg
      · positivity
      · exact zpow_nonneg (hV g.val).le _
    · apply Finset.sum_nonneg
      intro a _
      apply Finset.sum_nonneg
      intro y _
      split_ifs <;> positivity
  rw [hfactor]
  calc
    _ ≤ ∏ _g : P.SmallGroup, (1 : ℝ) := by
      apply Finset.prod_le_prod₀
      · intro g _
        exact hlocal_nonneg g
      · intro g _
        exact hlocal_le g
    _ = 1 := by simp

section
variable (F : FixedData)

theorem eta_unit_bounds (n : ℕ) (i : Fin <| n + 1) :
    0 ≤ eta F n i ∧ eta F n i ≤ 1 := by
  have hs : Real.sqrt F.q ≤ 1 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · simpa using F.q_lt.le
  have hv0 : 0 ≤ visitQ F.q n i := by
    unfold visitQ
    split_ifs
    · exact Real.sqrt_nonneg _
    · exact le_of_lt F.q_pos
  have hv1 : visitQ F.q n i ≤ 1 := by
    unfold visitQ
    split_ifs
    · exact hs
    · exact le_of_lt F.q_lt
  unfold eta
  constructor <;> linarith

variable (P : PrimeGroups)

theorem baseline_prime_floor_of_admissible (x : ℝ)
    (hP : P.Admissible F x) :
    ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      1 - ((N x : ℝ) + 1) / Real.exp (L x ^ F.c) ≤
        baselinePrime F (N x) p.val := by
  intro g p
  let epsilon := ((N x : ℝ) + 1) / Real.exp (L x ^ F.c)
  have hsum_nonneg : 0 ≤ ∑ i : Fin (N x + 1), eta F (N x) i := by
    apply Finset.sum_nonneg
    intro i _
    exact eta_unit_bounds F (N x) i |>.1
  have hsum_le : ∑ i : Fin (N x + 1), eta F (N x) i ≤ (N x : ℝ) + 1 := by
    calc
      _ ≤ ∑ i : Fin (N x + 1), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        exact eta_unit_bounds F (N x) i |>.2
      _ = _ := by simp
  have hpInfo : Real.exp (L x ^ F.c) ≤ (p.val : ℝ) ∧
      (p.val : ℝ) ≤ Real.exp (L x ^ F.d) := by
    simpa [g.property] using hP.2.2.2.2.2 g.val p.val p.property
  have hpPos := lt_of_lt_of_le (Real.exp_pos _) hpInfo.1
  have hmass :
      (p.val : ℝ)⁻¹ * ∑ i : Fin (N x + 1), eta F (N x) i ≤ epsilon := le_trans (mul_le_mul_of_nonneg_right (inv_le_inv₀ hpPos (Real.exp_pos _) |>.mpr hpInfo.1) hsum_nonneg) <| le_of_le_of_eq (mul_le_mul_of_nonneg_left hsum_le <| by positivity) <| by
        ring
  unfold baselinePrime
  linarith

theorem big_tilted_sum_le_inv (n : ℕ)
    (g : P.BigGroup) (e : ℝ) (hV : 0 < P.V g.val) (he : e < 1)
    (hfloor : ∀ p : P.Prime g.val, 1 - e ≤ baselinePrime F n p.val) :
    (∑ p : P.Prime g.val, tiltedMu F P n g.val p) ≤ (1 - e)⁻¹ := by
  classical
  have hden : 0 < 1 - e := by linarith
  have hVeq : (∑ p : P.Prime g.val, (p.val : ℝ)⁻¹) = P.V g.val := by
    change (∑ p : P.primes g.val, (p : ℝ)⁻¹) =
      ∑ p ∈ P.primes g.val, (p : ℝ)⁻¹
    exact Finset.sum_coe_sort (P.primes g.val) fun p => (p : ℝ)⁻¹
  have hmuSum : (∑ p : P.Prime g.val, P.mu g.val p) = 1 := by
    calc
      _ = ∑ p : P.Prime g.val, (P.V g.val)⁻¹ * (p.val : ℝ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro p hp
        simp [PrimeGroups.mu]
        ring
      _ = (P.V g.val)⁻¹ * ∑ p : P.Prime g.val, (p.val : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
      _ = 1 := by rw [hVeq, inv_mul_cancel₀ hV.ne']
  have hterm (p : P.Prime g.val) :
      tiltedMu F P n g.val p ≤ P.mu g.val p * (1 - e)⁻¹ := by
    have hp : (p.val : ℝ) ≠ 0 := by
      exact_mod_cast P.prime g.val p.val p.property |>.ne_zero
    have hpPos : 0 < (p.val : ℝ) := by
      exact_mod_cast P.prime g.val p.val p.property |>.pos
    have hbasePos : 0 < baselinePrime F n p.val :=
      lt_of_lt_of_le (by linarith) <| hfloor p
    rw [show tiltedMu F P n g.val p =
        P.mu g.val p * (baselinePrime F n p.val)⁻¹ by
      unfold tiltedMu PrimeGroups.mu
      field_simp [hV.ne', hp, hbasePos.ne']]
    exact mul_le_mul_of_nonneg_left (inv_le_inv₀ hbasePos hden |>.mpr <| hfloor p) <| by
      unfold PrimeGroups.mu
      positivity
  calc
    _ ≤ ∑ p : P.Prime g.val, P.mu g.val p * (1 - e)⁻¹ := by
      apply Finset.sum_le_sum
      intro p hp
      exact hterm p
    _ = 1 * (1 - e)⁻¹ := by rw [← Finset.sum_mul, hmuSum]
    _ = _ := by ring

theorem big_boundary_factor_le_two (n M : ℕ)
    (e : ℝ) (hehalf : e ≤ 1 / 2)
    (hbudget : (M : ℝ) * (Fintype.card P.BigGroup : ℝ) * e ≤ 1 / 2)
    (hV : ∀ g, 0 < P.V g)
    (hfloor : ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      1 - e ≤ baselinePrime F n p.val) :
    (∑ b : BigLabels P M, bigLabelWeight F P n M b) ≤ 2 := by
  classical
  let S : P.BigGroup → ℝ := fun g => ∑ p : P.Prime g.val, tiltedMu F P n g.val p
  have htermPos (g : P.BigGroup) (p : P.Prime g.val) :
      0 < tiltedMu F P n g.val p := by
    have hp : 0 < (p.val : ℝ) := by
      exact_mod_cast P.prime g.val p.val p.property |>.pos
    have hbase : 0 < baselinePrime F n p.val :=
      lt_of_lt_of_le (by linarith [hehalf]) <| hfloor g p
    unfold tiltedMu
    exact inv_pos.mpr <| mul_pos (mul_pos (hV g.val) hp) hbase
  have hS (g : P.BigGroup) : 0 ≤ S g ∧ S g ≤ (1 - e)⁻¹ := by
    constructor
    · apply Finset.sum_nonneg
      intro p hp
      exact htermPos g p |>.le
    · exact big_tilted_sum_le_inv F P n g e (hV g.val)
        (by linarith [hehalf]) <| hfloor g
  change (∑ b : BigLabels P M,
    ∏ g : P.BigGroup, ∏ j : Fin M, tiltedMu F P n g.val (b g j)) ≤ 2
  rw [big_label_sum_eq_prod F P n M]
  exact big_label_product_le_two P M e hehalf hbudget S hS

theorem initial_boundary_mass_le_two_of_budget (J m n : ℕ) (A : Model F P J m)
    (e : ℝ) (hehalf : e ≤ 1 / 2)
    (hbudget : (J + F.ell : ℝ) * (Fintype.card P.BigGroup : ℝ) * e ≤ 1 / 2)
    (hV : ∀ g, 0 < P.V g)
    (hfloor : ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      1 - e ≤ baselinePrime F n p.val) :
    Erdos821.S2Core.initialMemoryBoundaryMass A n ≤ 2 := by
  classical
  let M := J + F.ell
  let smallTerm :=
    (Fintype.card P.SmallResidues : ℝ)⁻¹ *
      (∏ g : P.SmallGroup, P.V g.val ^ (-(M : ℤ))) *
      (∑ y : P.SmallResidues, ∑ s : SmallLabels P M,
        if ∀ g : P.SmallGroup, smallLocalGood g (y g) <| s g then (1 : ℝ) else 0)
  let bigTerm := ∑ b : BigLabels P M, bigLabelWeight F P n M b
  have hfactor : Erdos821.S2Core.initialMemoryBoundaryMass A n = smallTerm * bigTerm := by
    rw [initial_boundary_mass_factorization F P J m n A hV <| by
      intro g p
      exact lt_of_lt_of_le (by linarith [hehalf]) <| hfloor g p]
    dsimp [smallTerm, bigTerm, M]
    ring
  have hsmall_le : smallTerm ≤ 1 := by
    simpa [smallTerm, M] using small_boundary_factor_le_one P (J + F.ell) hV
  have hbig_le : bigTerm ≤ 2 := by
    simpa [bigTerm, M] using big_boundary_factor_le_two F P n (J + F.ell)
      e hehalf (by
        simpa [Nat.cast_add] using hbudget) hV hfloor
  have htermPos (g : P.BigGroup) (p : P.Prime g.val) :
      0 < tiltedMu F P n g.val p := by
    have hp : 0 < (p.val : ℝ) := by
      exact_mod_cast P.prime g.val p.val p.property |>.pos
    have hbaseP : 0 < baselinePrime F n p.val :=
      lt_of_lt_of_le (by linarith [hehalf]) <| hfloor g p
    unfold tiltedMu
    exact inv_pos.mpr <| mul_pos (mul_pos (hV g.val) hp) hbaseP
  have hsmallProduct :
      0 ≤ ∏ g : P.SmallGroup, P.V g.val ^ (-(M : ℤ)) := by
    apply Finset.prod_nonneg
    intro g hg
    exact zpow_nonneg (hV g.val).le _
  have hsmallSum :
      0 ≤ ∑ y : P.SmallResidues, ∑ s : SmallLabels P M,
        if ∀ g : P.SmallGroup, smallLocalGood g (y g) <| s g then (1 : ℝ) else 0 := by
    apply Finset.sum_nonneg
    intro y hy
    apply Finset.sum_nonneg
    intro s hs
    split_ifs <;> positivity
  have hweight0 (b : BigLabels P M) : 0 ≤ bigLabelWeight F P n M b := by
    unfold bigLabelWeight
    apply Finset.prod_nonneg
    intro g hg
    apply Finset.prod_nonneg
    intro j hj
    exact htermPos g (b g j) |>.le
  exact le_trans (le_of_eq_of_le hfactor <| mul_le_mul_of_nonneg_right hsmall_le <| by
      dsimp [bigTerm]
      apply Finset.sum_nonneg
      intro b hb
      exact hweight0 b) <| le_of_le_of_eq (mul_le_mul_of_nonneg_left hbig_le <| by norm_num) <| by norm_num

end

theorem EmptyBoundaryMassTask_proof : Erdos821.S2Core.EmptyBoundaryMassTask := by
  intro F J
  let M := J + F.ell
  rcases Filter.eventually_atTop.1 <| eventually_big_deficit_budget F M with ⟨x₀, hx₀⟩
  refine ⟨x₀, ?_⟩
  intro x hx P hP m A
  let e := ((N x : ℝ) + 1) / Real.exp (L x ^ F.c)
  rcases hx₀ x hx with ⟨hL, hT, hTle, hN, hdecay, hbudgetRaw⟩
  have hePos : 0 < e := by
    dsimp [e]
    exact div_pos (by positivity) <| Real.exp_pos _
  have he0 := hePos.le
  have hLsq : 5 * L x ≤ 5 * L x ^ (2 : ℕ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hL)
      (show 0 ≤ 5 * L x by positivity)]
  have hehalf : e ≤ 1 / 2 := by
    dsimp [e]
    exact le_trans
      (le_trans (div_le_div_of_nonneg_right hN (Real.exp_pos _).le) <| div_le_div_of_nonneg_right hLsq (Real.exp_pos _).le)
      <| le_of_eq_of_le (by
        rw [div_eq_mul_inv, Real.exp_neg]) <| le_of_lt hdecay
  have hV : ∀ g, 0 < P.V g := fun g => lt_of_lt_of_le F.vMin_pos (hP.2.2.2.2.1 g).1
  have hfloor : ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      1 - e ≤ baselinePrime F (N x) p.val := by
    intro g p
    simpa [e] using (baseline_prime_floor_of_admissible F P x hP g p)
  have hcardBig : Fintype.card P.BigGroup = P.bigGroups.card := by
    unfold PrimeGroups.BigGroup PrimeGroups.bigGroups
    exact Fintype.card_of_subtype
      (Finset.univ.filter (P.big · = true))
      <| by simp
  have hBigCard : (Fintype.card P.BigGroup : ℝ) ≤ F.C₀ * T x := by
    rw [hcardBig]
    exact hP.2.2.2.1
  have hbudget : (J + F.ell : ℝ) * (Fintype.card P.BigGroup : ℝ) * e ≤ 1 / 2 := by
    calc
      _ ≤ (J + F.ell : ℝ) * (F.C₀ * T x) * e := by
        gcongr
      _ = (J + F.ell : ℝ) * F.C₀ * T x *
          ((N x : ℝ) + 1) / Real.exp (L x ^ F.c) := by
        ring
    simpa [M, Nat.cast_add] using hbudgetRaw
  exact initial_boundary_mass_le_two_of_budget F P J m (N x) A e
    hehalf hbudget hV hfloor

end Erdos821.S2Empty
