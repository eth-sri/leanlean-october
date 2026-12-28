module

public import Erdos821.P4Probe.Family
public import Mathlib.Algebra.Order.Star.Real

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe

open Blueprint.Graph

noncomputable section

section
variable (P : PrimeGroups)

section
variable (g : P.Group) (hV : 0 < P.V g)
include hV

lemma graph_mu_pos
    (p) : 0 < P.mu g p := inv_pos.mpr (mul_pos hV (by exact_mod_cast (P.prime g p.val p.property).pos))

lemma graph_mu_sum :
    ∑ p : P.Prime g, P.mu g p = 1 := by
  simp only [PrimeGroups.mu, mul_inv_rev]
  rw [← Finset.sum_mul, show ∑ p : P.Prime g, (p.val : ℝ)⁻¹ = P.V g by
      exact Finset.sum_attach (P.primes g) (fun p => (p : ℝ)⁻¹), mul_inv_cancel₀ hV.ne']

end

section
variable (M : ℕ) (hV : ∀ g, 0 < P.V g)
include hV

lemma idealMass_pos
    (a : P.BigLabels M) : 0 < P.idealMass a := by
  apply Finset.prod_pos
  intro g _
  exact Finset.prod_pos (fun i _ => graph_mu_pos P g.val (hV g.val) _)

lemma idealMass_sum :
    ∑ a : P.BigLabels M, P.idealMass a = 1 := by
  unfold PrimeGroups.idealMass
  trans ∏ g : P.BigGroup, ∑ a : Fin M → P.Prime g.val, ∏ i, P.mu g.val (a i)
  · exact (Fintype.prod_sum (fun (g : P.BigGroup) (a : Fin M → P.Prime g.val) =>
      ∏ i, P.mu g.val (a i))).symm
  apply Finset.prod_eq_one
  intro g _
  trans ∏ _i : Fin M, ∑ a : P.Prime g.val, P.mu g.val a
  · exact (Fintype.prod_sum (fun _i a => P.mu g.val a)).symm
  · simp only [graph_mu_sum P g.val (hV g.val), Finset.prod_const_one]

end

lemma idealMass_act {M : ℕ} (π : P.BigPermutations M)
    (a : P.BigLabels M) : P.idealMass (P.actBig π a) = P.idealMass a := by
  unfold PrimeGroups.idealMass PrimeGroups.actBig
  apply Finset.prod_congr rfl
  intro g _
  exact Equiv.prod_comp (π g) (fun i => P.mu g.val (a g i))

end

/-- Weighted Cauchy–Schwarz for conditional L2 norms on shared labels. -/
lemma weighted_sqrt_cauchy {β } [Fintype β]
    (w a b : β → ℝ) (hw : ∀ z, 0 ≤ w z) (ha : ∀ z, 0 ≤ a z) (hb : ∀ z, 0 ≤ b z) :
    ∑ z, w z * Real.sqrt (a z) * Real.sqrt (b z) ≤
      Real.sqrt (∑ z, w z * a z) * Real.sqrt (∑ z, w z * b z) := by
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun z => w z * Real.sqrt (a z) * Real.sqrt (b z))
    (f := fun z => w z * a z) (g := fun z => w z * b z)
    (fun z _ => mul_nonneg (hw z) (ha z))
    (fun z _ => mul_nonneg (hw z) (hb z))
    (fun z _ => le_of_eq (by
      grind))
  have hsa : 0 ≤ ∑ z, w z * a z := Finset.sum_nonneg (fun z _ => mul_nonneg (hw z) (ha z))
  have hsb : 0 ≤ ∑ z, w z * b z := Finset.sum_nonneg (fun z _ => mul_nonneg (hw z) (hb z))
  have hsq : (Real.sqrt (∑ z, w z * a z) * Real.sqrt (∑ z, w z * b z)) ^ 2 =
      (∑ z, w z * a z) * ∑ z, w z * b z := by
    grind
  have hn : 0 ≤ Real.sqrt (∑ z, w z * a z) * Real.sqrt (∑ z, w z * b z) := by positivity
  nlinarith
