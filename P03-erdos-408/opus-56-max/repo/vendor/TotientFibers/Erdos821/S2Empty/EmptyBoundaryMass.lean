module

public import Erdos821.S2.AnalyticParametersTasks
public import Erdos821.S2Empty.FiniteProducts
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Tactic.Positivity.Finset

public section

namespace Erdos821.S2Empty

open Erdos821.Blueprint.Graph

theorem sum_zeroCoordinates {α : Type*} [DecidableEq α] [Fintype α]
    {β : α → Type*} [∀ a, Fintype (β a)] [∀ a, DecidableEq (β a)] [∀ a, Zero (β a)]
    (S) [DecidablePred S] :
    (∑ x : (a : α) → β a,
      if ∀ a, S a → x a = 0 then (1 : ℝ) else 0) =
      ∏ a : {a : α // ¬ S a}, (Fintype.card (β a.1) : ℝ) := by
  classical
  let C : ((a : α) → β a) → Prop := fun x => ∀ a, S a → x a = 0
  have hcard : (Finset.univ.filter C).card = Fintype.card {x : (a : α) → β a // C x} := by
    exact (Fintype.card_of_subtype (Finset.univ.filter C) (by simp)).symm
  calc
    _ = ((Finset.univ.filter C).card : ℝ) := by simp [C]
    _ = Fintype.card {x : (a : α) → β a // C x} := by exact_mod_cast hcard
    _ = (Fintype.card ((a : {a : α // ¬ S a}) → β a.1) : ℝ) := by
      exact_mod_cast Fintype.card_congr (zeroCoordinatesEquiv S)
    _ = _ := by simp [Fintype.card_pi]

/-- Distinct selected primes impose independent zero-residue conditions. -/
theorem group_zeroAverage_eq (P : PrimeGroups) (g) (M)
    (a) (ha : Function.Injective a) :
    (Fintype.card ((p : P.Prime g) → ZMod p.val) : ℝ)⁻¹ *
      (∑ y : (p : P.Prime g) → ZMod p.val,
        if ∀ i, y (a i) = 0 then (1 : ℝ) else 0) =
      ∏ i : Fin M, ((a i).val : ℝ)⁻¹ := by
  classical
  let S : P.Prime g → Prop := fun p => ∃ i, a i = p
  have hcond (y : (p : P.Prime g) → ZMod p.val) :
      (∀ p, S p → y p = 0) ↔ ∀ i, y (a i) = 0 := by
    grind
  have hcount := sum_zeroCoordinates (α := P.Prime g)
      (β := fun p => ZMod p.val) S
  have hcount' :
      (∑ y : (p : P.Prime g) → ZMod p.val,
        if ∀ i, y (a i) = 0 then (1 : ℝ) else 0) =
        ∏ p : {p : P.Prime g // ¬ S p},
          (Fintype.card (ZMod p.val) : ℝ) := by
    simpa only [hcond] using hcount
  let e : Fin M ≃ {p : P.Prime g // S p} :=
    { toFun := fun i => ⟨a i, ⟨i, rfl⟩⟩
      invFun := fun p => Classical.choose p.property
      left_inv := fun i =>
        ha (Classical.choose_spec (show ∃ j, a j = a i from ⟨i, rfl⟩))
      right_inv := fun p => by
        grind }
  have hsel :
      ∏ p : {p : P.Prime g // S p}, (p.val.val : ℝ) =
        ∏ i : Fin M, ((a i).val : ℝ) := by
    symm
    exact Fintype.prod_equiv e _ _ (fun _ => rfl)
  have hsplit :
      (∏ p : {p : P.Prime g // S p}, (p.val.val : ℝ)) *
        ∏ p : {p : P.Prime g // ¬ S p}, (p.val.val : ℝ) =
          ∏ p : P.Prime g, (p.val : ℝ) := by
    simpa using Fintype.prod_subtype_mul_prod_subtype S
          (fun p : P.Prime g => (Fintype.card (ZMod p.val) : ℝ))
  have hcomp : 0 < ∏ p : {p : P.Prime g // ¬ S p}, (p.val.val : ℝ) := by
    apply Finset.prod_pos
    intro p hp
    exact_mod_cast (P.prime g p.val.val p.val.property).pos
  have hlist : 0 < ∏ i : Fin M, ((a i).val : ℝ) := by
    apply Finset.prod_pos
    intro i hi
    exact_mod_cast (P.prime g (a i).val (a i).property).pos
  rw [hcount', show Fintype.card ((p : P.Prime g) → ZMod p.val) = (∏ i : Fin M, ((a i).val : ℝ)) * ∏ p : {p : P.Prime g // ¬ S p}, (p.val.val : ℝ) by
      calc
        _ = ∏ p : P.Prime g, (Fintype.card (ZMod p.val) : ℝ) := by simp
        _ = ∏ p : P.Prime g, (p.val : ℝ) := by simp
        _ = _ := by grind]
  simp only [ZMod.card]
  rw [Finset.prod_inv_distrib]
  grind
