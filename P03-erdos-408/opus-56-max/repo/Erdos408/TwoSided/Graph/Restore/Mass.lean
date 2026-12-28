module

public import Erdos408.TwoSided.Graph.Restore.Strip

/-!
# Label masses

Labels `a ∈ auxLabels P S` (a prime of `P g` in each slot of `S g`, `1` elsewhere) carry the
product mass `labelMass P S a = ∏_g ∏_{i ∈ S g} μ_g(a_{g,i})`, `μ_g(p) = 1/(V_g p)`, of total
mass `1` (both in `Setup.lean`). It is a product measure (`sum_auxLabels_prod`). Its one- and
two-slot marginals bound the suppressed restrictions of S4 (blueprint §4.4):

* a label in a given slot satisfies `Q` with mass `∑_{p ∈ P_g, Q p} μ_g(p)`
  (`sum_labelMass_mul_ite`);
* two given slots of a group coincide with mass `∑_p μ_g(p)²` (`sum_labelMass_mul_ite_eq`).
-/

@[expose] public section

namespace Erdos408.TwoSided.Restore

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : ℕ}

section
variable (P : ι → Finset ℕ) (S : ι → Finset (Fin J))

/-- The factor of the label mass at one slot. -/
noncomputable def slotMass (g) (i)
    (v : ℕ)  :=
  if i ∈ S g then (harmonicMass (P g) * v)⁻¹ else 1

omit [DecidableEq ι] in
/-- The label mass is a product over all slots. -/
lemma labelMass_eq_prod (a) :
    labelMass P S a = ∏ g, ∏ i, slotMass P S g i (a g i) := by
  unfold labelMass slotMass
  exact prod_congr rfl fun g _ => (Fintype.prod_ite_mem (S g) _).symm

/-- The label mass is a product measure. -/
lemma sum_auxLabels_prod
    (f : ι → Fin J → ℕ → ℝ) :
    ∑ a ∈ auxLabels P S, ∏ g, ∏ i, f g i (a g i) =
      ∏ g, ∏ i, ∑ v ∈ if i ∈ S g then P g else {1}, f g i v := by
  unfold auxLabels
  calc _ = _ := (prod_univ_sum _ _).symm
    _ = _ := prod_congr rfl fun g _ => (prod_univ_sum _ _).symm

end

variable {P : ι → Finset ℕ} (hV : ∀ g, harmonicMass (P g) ≠ 0) (S : ι → Finset (Fin J))
include hV

omit [Fintype ι] [DecidableEq ι] in
/-- Each slot has mass `1`. -/
lemma sum_slotMass (g) (i) :
    ∑ v ∈ if i ∈ S g then P g else {1}, slotMass P S g i v = 1 := by
  unfold slotMass
  by_cases hi : i ∈ S g
  · simp only [hi, ite_true, mul_inv]
    rw [← mul_sum]
    have h : ∑ p ∈ P g, (p : ℝ)⁻¹ = harmonicMass (P g) := by simp [harmonicMass]
    grind
  grind

/-- The mass of the labels equal to `p` in the slots `R ⊆ S g₀` is `μ_{g₀}(p)^{|R|}`. -/
lemma sum_labelMass_mul_prod_ite {g₀ } {R } (hR : R ⊆ S g₀) {p }
    (hp : p ∈ P g₀) :
    ∑ a ∈ auxLabels P S, labelMass P S a * ∏ i ∈ R, (if a g₀ i = p then 1 else 0) =
      (harmonicMass (P g₀) * p)⁻¹ ^ R.card := by
  set e : ι → Fin J → ℕ → ℝ := fun g i v =>
    if g = g₀ ∧ i ∈ R then if v = p then 1 else 0 else 1
  simp_rw [show ∀ a : ι → Fin J → ℕ, ∏ i ∈ R, (if a g₀ i = p then (1 : ℝ) else 0) = ∏ g, ∏ i, e g i (a g i) by
      intro a
      rw [Fintype.prod_eq_single g₀ fun g hg => prod_eq_one fun i _ => by grind]
      rw [← Fintype.prod_ite_mem R]
      grind, labelMass_eq_prod, ← prod_mul_distrib]
  rw [sum_auxLabels_prod P S fun g i v => slotMass P S g i v * e g i v, Fintype.prod_eq_single g₀ fun g hg => prod_eq_one fun i _ => by
    simp only [e, hg, false_and, ite_false, mul_one]; exact sum_slotMass hV S g i, ← prod_const, ← Fintype.prod_ite_mem R]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ R
  · simp only [hi, ite_true, e, and_self, mul_ite, mul_one, mul_zero]
    rw [ite_eq_left (hR hi), sum_ite_eq' (P g₀) p, ite_eq_left hp, slotMass, ite_eq_left (hR hi)]
  · simp only [hi, ite_false, e, and_false, mul_one]
    exact sum_slotMass hV S g₀ i
