module

public import Erdos821.P3Clean.FreshDensityFactor

/-! Uniform bounds for the fresh density factors. -/

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph

theorem freshDensity_bounds (F : FixedData) (P : PrimeGroups) (n) {J m : ℕ}
    (ν : Pattern P J F.ell m) (eps) (he : 0 ≤ eps)
    (hmu : ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      1 ≤ (baselinePrime F n p.val)⁻¹ ∧ (baselinePrime F n p.val)⁻¹ ≤ 1 + eps)
    (a) :
    1 ≤ freshDensity F n ν a ∧
      freshDensity F n ν a ≤ (1 + eps) ^ ((J + F.ell) * Fintype.card P.BigGroup) :=
  show 1 ≤ bigFreshMass ν (fun g p => (Erdos821.Blueprint.Graph.baselinePrime F n ↑p)⁻¹) a ∧ bigFreshMass ν (fun g p => (Erdos821.Blueprint.Graph.baselinePrime F n ↑p)⁻¹) a ≤ (1 + eps) ^ ((J + F.ell) * Fintype.card P.BigGroup) by
      have hlo (g : P.BigGroup) (i : Fin (J + F.ell)) :
          1 ≤ if ν.shared g.val i then (1 : ℝ) else (fun g p => (Erdos821.Blueprint.Graph.baselinePrime F n ↑p)⁻¹) g (a g i) := by
        grind
      have hhi (g : P.BigGroup) (i : Fin (J + F.ell)) :
          (if ν.shared g.val i then (1 : ℝ) else (fun g p => (Erdos821.Blueprint.Graph.baselinePrime F n ↑p)⁻¹) g (a g i)) ≤ 1 + eps := by
        grind
      have hlg (g : P.BigGroup) : 1 ≤
          ∏ i : Fin (J + F.ell), if ν.shared g.val i then (1 : ℝ) else (fun g p => (Erdos821.Blueprint.Graph.baselinePrime F n ↑p)⁻¹) g (a g i) := by
        simpa only [Finset.prod_const_one] using
          Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin (J + F.ell) => (1 : ℝ))
            (fun _ _ => zero_le_one) (fun i _ => hlo g i)
      refine ⟨?_, ?_⟩
      · simpa only [Finset.prod_const_one, bigFreshMass] using
          Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ => 1)
            (fun _ _ => zero_le_one) (fun g _ => hlg g)
      have hg (g : P.BigGroup) :
          (∏ i : Fin (J + F.ell), if ν.shared g.val i then 1 else (fun g p => (Erdos821.Blueprint.Graph.baselinePrime F n ↑p)⁻¹) g (a g i)) ≤
            (1 + eps) ^ (J + F.ell) := by
        calc
          _ ≤ _ := Finset.prod_le_prod₀
            (fun i _ => zero_le_one.trans (hlo g i)) (fun i _ => hhi g i)
          _ = _ := by simp
      calc
        _ ≤ _ := Finset.prod_le_prod₀
          (fun g _ => Finset.prod_nonneg (fun i _ => zero_le_one.trans (hlo g i))) (fun g _ => hg g)
        _ = _ := by simp only [Finset.prod_const, Finset.card_univ, ← pow_mul]
