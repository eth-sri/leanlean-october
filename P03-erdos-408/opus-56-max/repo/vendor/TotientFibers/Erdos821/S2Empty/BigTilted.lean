module

public import Erdos821.S2Empty.SmallMassBound

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Empty

open Erdos821.Blueprint.Graph

variable (F : FixedData)

theorem eta_unit_bounds (n) (i) :
    0 ≤ eta F n i ∧ eta F n i ≤ 1 := by
  have hv0 : 0 ≤ visitQ F.q n i := by
    unfold visitQ
    split_ifs
    · exact Real.sqrt_nonneg _
    · exact le_of_lt F.q_pos
  have hv1 : visitQ F.q n i ≤ 1 := by
    unfold visitQ
    split_ifs
    · apply Real.sqrt_le_iff.mpr
      constructor
      · norm_num
      · simpa using F.q_lt.le
    · exact le_of_lt F.q_lt
  unfold eta
  grind

theorem baseline_prime_floor_of_admissible (P : PrimeGroups) (x)
    (hP : P.Admissible F x) :
    ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      1 - ((N x : ℝ) + 1) / Real.exp (L x ^ F.c) ≤
        baselinePrime F (N x) p.val := by
  intro g p
  let epsilon : ℝ := (N x + 1) / Real.exp (L x ^ F.c)
  have hpInfo : Real.exp (L x ^ F.c) ≤ p.val ∧
      p.val ≤ Real.exp (L x ^ F.d) := by
    simpa [g.property] using hP.2.2.2.2.2 g.val p.val p.property
  have hmass :
      (p.val : ℝ)⁻¹ * ∑ i : Fin (N x + 1), eta F (N x) i ≤ epsilon := by
    calc
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right ((inv_le_inv₀ (lt_of_lt_of_le (Real.exp_pos _) hpInfo.1) (Real.exp_pos _)).mpr hpInfo.1) (by
            apply Finset.sum_nonneg
            grind [eta_unit_bounds])
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left (by
            calc
              _ ≤ ∑ i : Fin (N x + 1), (1 : ℝ) := by
                apply Finset.sum_le_sum
                grind [eta_unit_bounds]
              _ = (N x : ℝ) + 1 := by simp) (by positivity)
      _ = epsilon := by
        ring
  unfold baselinePrime
  linarith
