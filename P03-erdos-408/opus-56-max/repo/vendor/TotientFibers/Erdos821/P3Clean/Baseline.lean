module

public import Erdos821.P3Clean.Laws
public import Erdos821.Leaves.Arith

/-! Positivity and a uniform density ratio for the tilted active laws. -/

public section

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph

variable (F : FixedData)

theorem baselinePrime_bounds (n p) (hp : 0 < p)
    (hn : 2 * (n + 1) ≤ p) :
    0 < baselinePrime F n p ∧ 1 ≤ (baselinePrime F n p)⁻¹ ∧
      (baselinePrime F n p)⁻¹ ≤ 1 + 2 * (n + 1 : ℕ) / p := by
  obtain ⟨he0, he1⟩ := show 0 ≤ ∑ i : Fin (n + 1), eta F n i ∧ ∑ i : Fin (n + 1), eta F n i ≤ (n + 1 : ℕ) by
      refine ⟨Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (show visitQ F.q n i < 1 by
            unfold visitQ
            split_ifs
            · simpa  using Real.sqrt_lt_sqrt F.q_pos.le F.q_lt
            · exact F.q_lt).le), ?_⟩
      calc
        _ ≤ _ := Finset.sum_le_sum (fun i _ => sub_le_self 1 (show 0 < visitQ F.q n i by
              unfold visitQ
              split_ifs
              · exact Real.sqrt_pos.mpr F.q_pos
              · exact F.q_pos).le)
        _ = _ := by simp
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have h := tilted_density_bound (p : ℝ) (∑ i : Fin (n + 1), eta F n i) hpR he0 (by
      have hnR : 2 * (n + 1 : ℕ) ≤ (p : ℝ) := by exact_mod_cast hn
      linarith)
  rw [show baselinePrime F n p = 1 - (∑ i : Fin (n + 1), eta F n i) / (p : ℝ) by
      unfold baselinePrime
      ring]
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  simpa  using add_le_add_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he1 (by norm_num)) hpR.le) 1

theorem tiltedMu_eq_mu_mul (P) (n)
    (g) (p) :
    tiltedMu F P n g p = P.mu g p * (baselinePrime F n p.val)⁻¹ := by
  unfold tiltedMu PrimeGroups.mu
  ring
