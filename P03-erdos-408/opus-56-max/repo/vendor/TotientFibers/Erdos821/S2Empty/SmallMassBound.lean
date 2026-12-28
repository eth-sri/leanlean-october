module

public import Erdos821.S2Empty.MassAssembly

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Empty

open Erdos821.Blueprint.Graph

theorem small_boundary_factor_le_one (P) (M : ℕ)
    (hV : ∀ g, 0 < P.V g) :
    (Fintype.card P.SmallResidues : ℝ)⁻¹ *
      (∏ g : P.SmallGroup, P.V g.val ^ (-(M : ℤ))) *
      (∑ y : P.SmallResidues, ∑ s : SmallLabels P M,
        if ∀ g : P.SmallGroup, smallLocalGood g (y g) (s g) then (1 : ℝ) else 0) ≤ 1 := by
  classical
  let localFactor (g : P.SmallGroup) : ℝ :=
    (Fintype.card (SmallLocalResidues P g) : ℝ)⁻¹ *
      P.V g.val ^ (-(M : ℤ)) *
      ∑ a : Fin M → P.Prime g.val, ∑ y : SmallLocalResidues P g,
        if smallLocalGood g y a then (1 : ℝ) else 0
  have hcard : (Fintype.card P.SmallResidues : ℝ) =
      ∏ g : P.SmallGroup, (Fintype.card (SmallLocalResidues P g) : ℝ) := by
    simp [PrimeGroups.SmallResidues, SmallLocalResidues, Fintype.card_pi]
  have hlocal_le (g : P.SmallGroup) : localFactor g ≤ 1 := by
    change (Fintype.card ((p : P.Prime g.val) → ZMod p.val) : ℝ)⁻¹ *
        P.V g.val ^ (-(M : ℤ)) *
        (∑ a : Fin M → P.Prime g.val, ∑ y : SmallLocalResidues P g,
          if smallLocalGood g y a then 1 else 0) ≤ 1
    rw [show (∑ a : Fin M → P.Prime g.val, ∑ y : SmallLocalResidues P g, if smallLocalGood g y a then (1 : ℝ) else 0) = ∑ a : Fin M → P.Prime g.val, ∑ y : (p : P.Prime g.val) → ZMod p.val, if Function.Injective a ∧ ∀ i, y (a i) = 0 then (1 : ℝ) else 0 by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro y _
        by_cases h : Function.Injective a ∧ ∀ i, y (a i) = 0
        · simp [smallLocalGood, h]
        · simp [smallLocalGood, h]]
    have hV := (hV g.val)
    classical
    let Y := (p : P.Prime g.val) → ZMod p.val
    let cardY : ℝ := (Fintype.card Y : ℝ)
    have hcardNat : 0 < Fintype.card Y := by
      positivity
    have hcard : 0 < cardY := by positivity
    have havg (a : Fin M → P.Prime g.val) (ha : Function.Injective a) :
        ∑ y : Y, (if ∀ i, y (a i) = 0 then (1 : ℝ) else 0) =
          cardY * ∏ i : Fin M, ((a i).val : ℝ)⁻¹ := by
      grind [group_zeroAverage_eq]
    have hsum :
        (∑ a : Fin M → P.Prime g.val, ∑ y : Y,
          if Function.Injective a ∧ ∀ i, y (a i) = 0 then 1 else 0) =
        cardY * ∑ a : Fin M → P.Prime g.val,
          if Function.Injective a then ∏ i : Fin M, ((a i).val : ℝ)⁻¹ else 0 := by
      calc
        _ = ∑ a : Fin M → P.Prime g.val,
            if ha : Function.Injective a then
              ∑ y : Y, if ∀ i, y (a i) = 0 then (1 : ℝ) else 0
            else 0 := by
          apply Finset.sum_congr rfl
          intro a _
          by_cases ha : Function.Injective a <;> simp [ha]
        _ = ∑ a : Fin M → P.Prime g.val,
            if ha : Function.Injective a then
              cardY * ∏ i : Fin M, ((a i).val : ℝ)⁻¹
            else 0 := by
          grind
        _ = _ := by
          rw [Finset.mul_sum]
          grind
    have hVeq : ∑ p : P.Prime g.val, (p.val : ℝ)⁻¹ = P.V g.val := by
      exact Finset.sum_coe_sort (P.primes g.val) (fun p => (p : ℝ)⁻¹)
    calc
      _ = P.V g.val ^ (-(M : ℤ)) *
          ∑ a : Fin M → P.Prime g.val,
            if Function.Injective a then ∏ i : Fin M, ((a i).val : ℝ)⁻¹ else 0 := by
        grind
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left (show (∑ a : Fin M → P.Prime g.val, if Function.Injective a then ∏ i : Fin M, ((a i).val : ℝ)⁻¹ else 0) ≤ P.V g.val ^ M by
            calc
              _ ≤ ∑ a : Fin M → P.Prime g.val, ∏ i : Fin M, ((a i).val : ℝ)⁻¹ := by
                apply Finset.sum_le_sum
                intro a _
                by_cases ha : Function.Injective a
                · grind
                · simp only [ite_eq_right ha]
                  positivity
              _ = _ := by
                calc
                  _ = ∏ i : Fin M, P.V g.val := by
                    calc
                      _ = _ :=
                        sum_pi_prod (fun _ (p : P.Prime g.val) => (p.val : ℝ)⁻¹)
                      _ = ∏ i : Fin M, P.V g.val := by
                        grind
                  _ = _ := by simp) (by positivity)
      _ = 1 := by
        rw [show P.V g.val ^ (-(M : ℤ)) = (P.V g.val ^ M)⁻¹ by simp]
        exact inv_mul_cancel₀ (pow_ne_zero _ hV.ne')
  have hlocal_nonneg (g : P.SmallGroup) : 0 ≤ localFactor g := by
    apply mul_nonneg
    · apply mul_nonneg
      · positivity
      · exact zpow_nonneg (hV g.val).le _
    · apply Finset.sum_nonneg
      intro a _
      positivity
  rw [show (Fintype.card P.SmallResidues : ℝ)⁻¹ * (∏ g : P.SmallGroup, P.V g.val ^ (-(M : ℤ))) * (∑ y : P.SmallResidues, ∑ s : SmallLabels P M, if ∀ g : P.SmallGroup, smallLocalGood g (y g) (s g) then (1 : ℝ) else 0) = ∏ g : P.SmallGroup, localFactor g by
      rw [show (∑ y : P.SmallResidues, ∑ a : SmallLabels P M, if ∀ g : P.SmallGroup, smallLocalGood g (y g) (a g) then (1 : ℝ) else 0) = ∏ g : P.SmallGroup, ∑ a : Fin M → P.Prime g.val, ∑ y : SmallLocalResidues P g, if smallLocalGood g y a then (1 : ℝ) else 0 by
          classical
          let A : P.SmallGroup → Type := fun g => Fin M → P.Prime g.val
          let Y : P.SmallGroup → Type := SmallLocalResidues P
          let e := piProductEquiv (G := P.SmallGroup) (A := Y) (B := A)
          let fPi : ((g : P.SmallGroup) → Y g) × ((g : P.SmallGroup) → A g) → ℝ :=
            fun z => if ∀ g : P.SmallGroup, smallLocalGood g (z.1 g) (z.2 g) then 1 else 0
          let f : P.SmallResidues → SmallLabels P M → ℝ := fun y a =>
            if ∀ g : P.SmallGroup, smallLocalGood g (y g) (a g) then 1 else 0
          calc
            _ = _ := (Fintype.sum_prod_type' f).symm
            _ = ∑ z : (g : P.SmallGroup) → Y g × A g,
                if ∀ g : P.SmallGroup, smallLocalGood g (z g).1 (z g).2 then 1 else 0 := by
              exact Fintype.sum_equiv e fPi _ (by intro z; rfl)
            _ = ∑ z : (g : P.SmallGroup) → Y g × A g,
                ∏ g : P.SmallGroup,
                  if smallLocalGood g (z g).1 (z g).2 then 1 else 0 := by
              apply Finset.sum_congr rfl
              intro z _
              classical
              by_cases h : ∀ g, (fun g => Erdos821.S2Empty.smallLocalGood g (z g).1 (z g).2) g
              · simp [h]
              · obtain ⟨g, hg⟩ := not_forall.mp h
                have hz : (∏ g, if (fun g => Erdos821.S2Empty.smallLocalGood g (z g).1 (z g).2) g then (1 : ℝ) else 0) = 0 := by
                  apply Finset.prod_eq_zero (Finset.mem_univ g)
                  grind
                grind
            _ = ∏ g : P.SmallGroup, ∑ z : Y g × A g,
                if smallLocalGood g z.1 z.2 then (1 : ℝ) else 0 := by
              exact sum_pi_prod (fun g (z : Y g × A g) =>
                if smallLocalGood g z.1 z.2 then 1 else 0)
            _ = _ := by
              apply Finset.prod_congr rfl
              intro g _
              exact Fintype.sum_prod_type_right'
                (fun y => fun a =>
                  if smallLocalGood g y a then 1 else 0), show (Fintype.card P.SmallResidues : ℝ)⁻¹ = ∏ g : P.SmallGroup, (Fintype.card (SmallLocalResidues P g) : ℝ)⁻¹ by
          rw [hcard]
          simp [Finset.prod_inv_distrib]]
      dsimp [localFactor]
      symm
      calc
        _ =
            _ := by
          rw [Finset.prod_mul_distrib]
        _ = _ := by rw [Finset.prod_mul_distrib]]
  calc
    _ ≤ ∏ _g : P.SmallGroup, (1 : ℝ) := by
      apply Finset.prod_le_prod₀
      · intro g _
        exact hlocal_nonneg g
      · intro g _
        exact hlocal_le g
    _ = 1 := by simp
