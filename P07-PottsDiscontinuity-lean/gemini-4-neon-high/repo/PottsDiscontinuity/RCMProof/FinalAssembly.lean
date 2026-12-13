module

public import PottsDiscontinuity.Analysis.Identity44
public import PottsDiscontinuity.Duality.Discontinuity
public import PottsDiscontinuity.Infra.Lambda

@[expose] public section

open MeasureTheory Filter Topology Real

namespace PottsDiscontinuity.RCMProof

/-- Item 3 of Theorem 1.2, uniformly for every free critical box limit. -/
def rcItem3ForEveryFreeLimit (q : ℝ) (hq : 4 < q) : Prop :=
  ∀ (μ : Measure (squareLattice.edgeSet → Bool)),
    IsRCInfiniteVolumeLimit
      (rcCriticalParameter ⟨q, le_trans (by norm_num : (1 : ℝ) ≤ 4) hq.le⟩)
      ⟨q, lt_trans (by norm_num : (0 : ℝ) < 4) hq⟩ 0 μ →
  ∀ lam : ℝ, 0 < lam → Real.cosh lam = Real.sqrt q / 2 →
    ∃ S : ℝ,
      Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N,
          (-1 : ℝ) ^ k / k * Real.tanh (k * lam)) atTop (𝓝 S) ∧
      Tendsto (fun n : ℕ => -(1 / (n : ℝ)) *
          Real.log (μ.real {ω | (rcInfiniteOpenGraph ω).Reachable (0, 0)
            (diagonalSite n)})) atTop (𝓝 (lam + 2 * S))

theorem rc_theorem_1_2_from_item3 (q : ℝ) (hq : 4 < q)
    (hitem3 : rcItem3ForEveryFreeLimit q hq) :
    ∃ φ : Fin 2 → Measure (squareLattice.edgeSet → Bool),
      (∀ i, IsRCInfiniteVolumeLimit
        (rcCriticalParameter ⟨q, Set.mem_Ici.2 (by linarith)⟩)
        ⟨q, Set.mem_Ioi.2 (by linarith)⟩ i (φ i)) ∧
      φ 1 ≠ φ 0 ∧
      (φ 1).real {ω | ∃ x, {y | (rcInfiniteOpenGraph ω).Reachable x y}.Infinite} = 1 ∧
      (∀ lam : ℝ, 0 < lam → Real.cosh lam = Real.sqrt q / 2 →
        ∃ S : ℝ,
          Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N,
              (-1 : ℝ) ^ k / k * Real.tanh (k * lam)) atTop (𝓝 S) ∧
          Tendsto (fun n : ℕ => -(1 / (n : ℝ)) *
              Real.log ((φ 0).real {ω | (rcInfiniteOpenGraph ω).Reachable
                (0, 0) (diagonalSite n)})) atTop (𝓝 (lam + 2 * S))) := by
  let qI : Set.Ici (1 : ℝ) := ⟨q, Set.mem_Ici.2 (by linarith)⟩
  let qO : Set.Ioi (0 : ℝ) := ⟨q, Set.mem_Ioi.2 (by linarith)⟩
  obtain ⟨μ₀, hμ₀⟩ := FK.exists_isRCInfiniteVolumeLimit (rcCriticalParameter qI) qO (by linarith) 0
  obtain ⟨μ₁, hμ₁⟩ := FK.exists_isRCInfiniteVolumeLimit (rcCriticalParameter qI) qO (by linarith) 1
  let φ : Fin 2 → Measure (squareLattice.edgeSet → Bool) := fun i => if i = 0 then μ₀ else μ₁
  have hφ : ∀ i, IsRCInfiniteVolumeLimit (rcCriticalParameter qI) qO i (φ i) := fun i => by
    fin_cases i <;> simp [φ, hμ₀, hμ₁]
  obtain ⟨hLam, hcosh⟩ := PottsDiscontinuity.arcosh_pos_of_gt4 q hq
  obtain ⟨S, hS, hRate⟩ := hitem3 (φ 0) (hφ 0) _ hLam hcosh
  obtain ⟨S₀, _, hS₀, _, hpos, _⟩ := PottsDiscontinuity.identity44 _ hLam
  have hitems := Duality.rcm_items_one_two_of_pos_diagonal_rate q hq φ hφ
    (Real.arcosh (Real.sqrt q / 2) + 2 * S) ((tendsto_nhds_unique hS hS₀) ▸ hpos) hRate
  exact ⟨φ, hφ, hitems.1, hitems.2, hitem3 (φ 0) (hφ 0)⟩

end PottsDiscontinuity.RCMProof
