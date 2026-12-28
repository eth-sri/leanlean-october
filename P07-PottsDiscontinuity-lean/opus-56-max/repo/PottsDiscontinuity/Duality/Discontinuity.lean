module

public import PottsDiscontinuity.Duality.TorusPercolation
public import PottsDiscontinuity.RC.Adapter

/-! # Discontinuity from a positive rate -/

@[expose] public section

open MeasureTheory Filter Topology

namespace PottsDiscontinuity.Duality
open RC

/-- If the free two-point function decays exponentially along the diagonal, then only the wired state percolates. -/
theorem discontinuity (q : Set.Ici (1 : ℝ)) {ξ : ℝ} (hξ : 0 < ξ)
    (h : Tendsto (fun n : ℕ => -Real.log (pr (ofFK (FK.criticalParameters q)) (0, 0) (diagonalSite n)) / n) atTop (𝓝 ξ)) :
    (state (ofFK (FK.criticalParameters q)) lat false).toMeasure {ω | ∃ x, label lat ω x = none} = 0 ∧
      0 < (state (ofFK (FK.criticalParameters q)) lat true).toMeasure {ω | label lat ω (0, 0) = none} ∧
        (state (ofFK (FK.criticalParameters q)) lat true).toMeasure {ω | ∃ x, label lat ω x = none} = 1 := by
  have hs i : IsRCInfiniteVolumeLimit (FK.criticalParameters q).toP (FK.criticalParameters q).toQ i
      (state (ofFK (FK.criticalParameters q)) lat (decide (i = 1))).toMeasure := (isRCInfiniteVolumeLimit_iff (P := ofFK (FK.criticalParameters q))).2 rfl
  obtain ⟨c, hc, hd⟩ := exists_decay hξ h
  obtain ⟨C, c', hC, hc', hd'⟩ := exists_l1_decay hξ h
  have h₁ := wired_origin_pos_of_decay q _ _ (hs 0) (hs 1) C c' hC hc' fun x => (real_connection (hs 0) _ x).trans_le (hd' x)
  replace h₁ : 0 < (state (ofFK (FK.criticalParameters q)) lat true).toMeasure {ω | label lat ω (0, 0) = none} :=
    h₁.trans_eq (congrArg _ (Set.ext fun ω => by rw [Set.mem_ofPred_eq, label_eq_none, RC.cluster, graph_lat]; rfl))
  have hm : MeasurableSet {ω | ∃ x, label lat ω x = none} := by
    simp only [Set.ofPred_exists]
    exact .iUnion fun x => (isClosed_lab finite_incident (some x) none).measurableSet
  refine ⟨free_null hc hd, h₁, (prob_compl_eq_zero_iff hm).1 ((mixing_bond.zero_one hm fun a => Set.ext fun ω => ?_).resolve_left fun h => ?_)⟩
  · simp only [Set.mem_preimage, Set.mem_ofPred_eq, label_eq_none, infinite_symm (lat_shift a)]
    exact ((Equiv.addRight a).surjective.exists (p := fun x => (RC.cluster lat ω x).Infinite)).symm
  · exact h₁.ne' (measure_mono_null (t := {ω | ∃ x, label lat ω x = none}) (fun ω hω => ⟨_, hω⟩) h)

end PottsDiscontinuity.Duality
