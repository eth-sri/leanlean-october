module

public import PottsDiscontinuity.Duality.DiagonalComparison
public import PottsDiscontinuity.RCMProof.XiLower

@[expose] public section

open MeasureTheory Filter Topology

namespace PottsDiscontinuity.RCMProof

open PottsDiscontinuity FK Duality CorrLength

/-- Absence of percolation for the critical free measure, derived from the positive lower
bound on the inverse correlation length. -/
theorem routeB_free_nonpercolation_and_boundary_decay
    (hW12i : contract_cor313_i) (hW12ii : contract_cor313_ii) (hW21 : contract_eq315)
    (q : Set.Ici (1 : ℝ)) (hh319 : TorusRC.h319 q) (hq : 4 < q.val)
    (μ : Measure FK.LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit (FK.criticalParameters q).toP
      (FK.criticalParameters q).toQ 0 μ)
    (ξinv : ℝ)
    (hRate : Tendsto (fun n : ℕ =>
      -Real.log (μ.real (CorrLength.connectionEvent (0, 0) (diagonalSite n))) /
        (n : ℝ)) atTop (𝓝 ξinv)) :
    ∃ S : ℝ,
      Tendsto (altTanhPartial (Real.arcosh (Real.sqrt q.val / 2))) atTop (𝓝 S) ∧
      ξinv ≥ Real.arcosh (Real.sqrt q.val / 2) + 2 * S ∧
      μ (Duality.infiniteClusterAt (0, 0)) = 0 := by
  have := hμ.1
  obtain ⟨S, hS, hxi⟩ := xi_inverse_ge_critical_rate hW12i hW12ii hW21 q hh319 hq μ hμ ξinv hRate
  let lam := Real.arcosh (Real.sqrt q.val / 2)
  have hlam : 0 < lam := Real.arcosh_pos (by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ q.val), Real.sqrt_nonneg q.val])
  obtain ⟨S₀, _, hS₀, _, hpos, _⟩ := PottsDiscontinuity.identity44 lam hlam
  have hxiPos : 0 < ξinv := lt_of_lt_of_le ((tendsto_nhds_unique hS hS₀) ▸ hpos) hxi
  have hRateDual : Tendsto (fun n : ℕ =>
      -(1 / (n : ℝ)) * Real.log (Duality.twoPoint μ (diagonalSite n))) atTop (𝓝 ξinv) := by
    refine hRate.congr' (Eventually.of_forall fun n => ?_)
    have hev : CorrLength.connectionEvent (0, 0) (diagonalSite n) = Duality.connectionEvent 0 (diagonalSite n) := by
      ext ω; exact CorrLength.connectionEvent_iff_rcInfiniteReachable (0, 0) (diagonalSite n) ω
    simp only [Duality.twoPoint, ← hev]; ring
  obtain ⟨C, c, _, hc, hdecay⟩ :=
    Duality.free_exponential_decay_of_pos_diagonal_rate (FK.criticalParameters q) μ hμ ξinv hxiPos hRateDual
  have hno := Duality.infiniteClusterAt_zero_of_exponential_decay μ C c hc fun x => by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal (hdecay x)
  exact ⟨S, hS, hxi, hno⟩

end PottsDiscontinuity.RCMProof
