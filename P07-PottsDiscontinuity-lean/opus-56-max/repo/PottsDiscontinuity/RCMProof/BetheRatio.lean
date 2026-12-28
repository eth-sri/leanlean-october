module

public import PottsDiscontinuity.Bethe.RatioFourierLimit
public import PottsDiscontinuity.SixVertex.Cor34FinalExistence

/-! # Theorem 1.3 for even deficits at the critical six-vertex parameter -/

@[expose] public section

open Filter Topology PottsDiscontinuity.Bethe PottsDiscontinuity.SixVertex

namespace PottsDiscontinuity.RCMProof

/-- Equation (1.7) for even `r`, along `N ∈ 4ℕ`. -/
theorem Lambda_ratio_tendsto {q : ℝ} (hq : 4 < q) {r : ℕ} (hr : Even r) (hr1 : 1 ≤ r) :
    ∃ S : ℝ, Tendsto (altTanhPartial (Real.arcosh (√q / 2))) atTop (𝓝 S) ∧
      Tendsto (fun i : ℕ => Lambda (√(2 + √q)) (4 * i) r / Lambda (√(2 + √q)) (4 * i) 0) atTop
        (𝓝 (Real.exp (-r * (Real.arcosh (√q / 2) + 2 * S)))) := by
  have hs : 2 < √q := Real.lt_sqrt_of_sq_lt (by linarith)
  have hΔ : -(√q / 2) < -1 := by linarith
  have hc' : 2 - 2 * -(√q / 2) = 2 + √q := by ring
  have hc : 2 < √(2 + √q) := Real.lt_sqrt_of_sq_lt (by linarith)
  have hcΔ : BetheAnsatz.anisotropy (√(2 + √q)) = -(√q / 2) := by
    rw [BetheAnsatz.anisotropy, Real.sq_sqrt (by linarith)]; ring
  have hlam : lamOf (-(√q / 2)) = Real.arcosh (√q / 2) := by rw [lamOf, neg_neg]
  obtain ⟨Kq, hKq, Nq, -, hQ⟩ := cor34_final_exists_family_at_endpoint r hΔ
  obtain ⟨Kp, hKp, Np, -, hP⟩ := cor34_final_exists_family_at_endpoint 0 hΔ
  rw [hc'] at hQ hP
  let B := Nq + Np + r + 1
  let N (i : ℕ) := 4 * (i + B)
  have hN2 (i) : N i / 2 = 2 * (i + B) := by simp only [N]; omega
  have hNe (i) : Even (N i) := ⟨2 * (i + B), by simp only [N]; ring⟩
  choose hnq hsq q' hq' hBEq hDq hLq using fun i => hQ (N i) (by simp only [N, B]; omega) (hNe i) (by
    rw [hN2]; exact (Nat.even_sub (by omega)).2 (by simp [hr]))
  choose hnp hsp p hp hBEp hDp hLp using fun i => hP (N i) (by simp only [N, B]; omega) (hNe i) (by
    rw [hN2]; simp)
  have hK (i) (K' : ℝ) (h : K' ≤ max Kp Kq) : K' / N i ≤ max Kp Kq / N i := div_le_div_of_nonneg_right h (Nat.cast_nonneg _)
  obtain ⟨S, hS, h⟩ := ratio_even_eigenvalue_limit_fourier hΔ r N (fun i => ⟨_, rfl⟩) (fun i => by rw [hN2]; omega)
    (fun i => by simp only [N, B]; omega) hnq p q' hp hq' hBEp hBEq (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun i => by change i ≤ _; simp only [N]; omega) tendsto_id)) (fun i => rootStepDensity_error_bddAbove hΔ _ (hp i) (hnp i) (hsp i))
    (fun i => rootStepDensity_error_bddAbove hΔ _ (hq' i) (hnq i) (hsq i)) (K := max Kp Kq) (hKp.le.trans (le_max_left _ _))
    (.of_forall fun i => ⟨(hDp i).trans (hK i _ (le_max_left _ _)), (hDq i).trans (hK i _ (le_max_right _ _))⟩)
    (Nat.even_iff.1 hr) hr1 hc hcΔ
  rw [hlam] at hS h
  refine ⟨S, hS, (tendsto_add_atTop_iff_nat B).1 (tendsto_ofReal_iff.1 (h.congr fun i => ?_))⟩
  rw [← hLq, ← hLp]
  push_cast
  rfl

end PottsDiscontinuity.RCMProof
