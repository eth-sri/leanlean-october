module

public import PottsDiscontinuity.RCMProof.DominanceAssembly
public import PottsDiscontinuity.RCMProof.FinalAssembly
public import PottsDiscontinuity.RCMProof.Cor313Adapters
public import PottsDiscontinuity.RCMProof.TorusRCAdapters
public import PottsDiscontinuity.TorusExploration.Contract

@[expose] public section

open MeasureTheory Filter Topology

namespace PottsDiscontinuity.RCMProof

open PottsDiscontinuity

/-- Theorem 1.2 item 3 for every free critical box limit. -/
theorem rcItem3ForEveryFreeLimit_proved
    (hW21h319 : contract_h319)
    (q : ℝ) (hq : 4 < q) : rcItem3ForEveryFreeLimit q hq := by
  intro μ hμ lam hlam hcosh
  let qI : Set.Ici (1 : ℝ) := ⟨q, Set.mem_Ici.2 (by linarith)⟩
  have hμFK : IsRCInfiniteVolumeLimit (FK.criticalParameters qI).toP (FK.criticalParameters qI).toQ 0 μ := by
    simpa [qI, FK.criticalParameters, FK.Parameters.toP, FK.Parameters.toQ, FK.edgeParameter] using hμ
  obtain ⟨aInf, _, _, hdiag⟩ := CorrLength.rotated_correlation_rate_exists_for_limit (FK.criticalParameters qI) μ hμFK
  obtain ⟨Slo, hSlo, hLower⟩ := xi_inverse_ge_critical_rate
    contract_cor313_i_proved contract_cor313_ii_proved contract_eq315_proved qI (hW21h319 qI) hq μ hμFK (aInf / 2) hdiag
  obtain ⟨Shi, hShi, hUpper⟩ := rc_xi_inverse_le_critical_rate
    contract_cor313_i_proved contract_cor313_ii_proved contract_cor313_iii_proved contract_eq315_proved
    TorusExploration.contract_eq316 qI (hW21h319 qI) hq μ hμFK (aInf / 2) hdiag
  have hxi : aInf / 2 = Real.arcosh (Real.sqrt q / 2) + 2 * Slo :=
    le_antisymm (by simpa [tendsto_nhds_unique hSlo hShi] using hUpper) hLower
  obtain ⟨hlam0, hcosh0⟩ := arcosh_pos_of_gt4 q hq
  have hlamEq : lam = Real.arcosh (Real.sqrt q / 2) :=
    Real.cosh_injOn hlam.le hlam0.le (hcosh.trans hcosh0.symm)
  refine ⟨Slo, ?_, ?_⟩
  · rw [hlamEq]; exact hSlo
  rw [← hlamEq] at hxi; rw [← hxi]
  refine hdiag.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hev : CorrLength.connectionEvent (0, 0) (diagonalSite n) =
      {ω | (rcInfiniteOpenGraph ω).Reachable (0, 0) (diagonalSite n)} :=
    Set.ext fun ω => CorrLength.connectionEvent_iff_rcInfiniteReachable (0, 0) (diagonalSite n) ω
  rw [hev]; field_simp [(Nat.cast_pos.2 hn).ne']

end PottsDiscontinuity.RCMProof
