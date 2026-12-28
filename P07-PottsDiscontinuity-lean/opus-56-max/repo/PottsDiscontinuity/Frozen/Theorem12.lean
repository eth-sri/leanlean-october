module

public import PottsDiscontinuity.Duality.Discontinuity
public import PottsDiscontinuity.Infra.Lambda
public import PottsDiscontinuity.RCMProof.Rate

/-!
# Theorem statement `rc_theorem_1_2` (arXiv:1611.09877v2)

This declaration is reproduced verbatim in `Challenge.lean`; Comparator checks that the two agree.
-/

@[expose] public section

open MeasureTheory Filter Topology Real
open scoped ENNReal

namespace PottsDiscontinuity

/-- **Theorem 1.2**, items 1–3 including (1.2) (arXiv:1611.09877v2, p. 4). -/
theorem rc_theorem_1_2 (q : ℝ) (hq : 4 < q) :
    ∃ φ : Fin 2 → Measure (squareLattice.edgeSet → Bool),
      (∀ i, IsRCInfiniteVolumeLimit (rcCriticalParameter ⟨q, Set.mem_Ici.2 (by linarith)⟩)
        ⟨q, Set.mem_Ioi.2 (by linarith)⟩ i
        (φ i)) ∧
      φ 1 ≠ φ 0 ∧
      (φ 1).real {ω | ∃ x, {y | (rcInfiniteOpenGraph ω).Reachable x y}.Infinite} = 1 ∧
      (∀ lam : ℝ, 0 < lam → Real.cosh lam = Real.sqrt q / 2 →
        ∃ S : ℝ,
          Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N,
              (-1 : ℝ) ^ k / k * Real.tanh (k * lam)) atTop (𝓝 S) ∧
          Tendsto (fun n : ℕ => -(1 / (n : ℝ)) *
              Real.log ((φ 0).real {ω | (rcInfiniteOpenGraph ω).Reachable (0, 0) (diagonalSite n)}))
            atTop (𝓝 (lam + 2 * S))) := by
  have h lam (hlam : 0 < lam) (hcosh : Real.cosh lam = √q / 2) := RCMProof.rc_rate hq hlam hcosh
  obtain ⟨S, -, hpos, hr⟩ := h _ (arcosh_pos_of_gt4 q hq).1 (arcosh_pos_of_gt4 q hq).2
  obtain ⟨h₀, -, h₁⟩ := Duality.discontinuity _ hpos hr
  let φ (b : Bool) := (RC.state (RC.ofFK (FK.criticalParameters ⟨q, Set.mem_Ici.2 (by linarith)⟩)) RC.lat b).toMeasure
  have hφ (i : Fin 2) : IsRCInfiniteVolumeLimit (rcCriticalParameter ⟨q, Set.mem_Ici.2 (by linarith)⟩) ⟨q, Set.mem_Ioi.2 (by linarith)⟩ i (φ (decide (i = 1))) :=
    (RC.isRCInfiniteVolumeLimit_iff (P := RC.ofFK (FK.criticalParameters ⟨q, Set.mem_Ici.2 (by linarith)⟩))).2 rfl
  have hc ω x : RC.label RC.lat ω x = none ↔ {y | (rcInfiniteOpenGraph ω).Reachable x y}.Infinite := by
    rw [RC.label_eq_none, RC.cluster, RC.graph_lat]
  have h₂ : φ true {ω | ∃ x, {y | (rcInfiniteOpenGraph ω).Reachable x y}.Infinite} = 1 := by
    simpa only [hc] using h₁
  refine ⟨fun i => φ (decide (i = 1)), hφ, fun e => ?_, (ENNReal.toReal_eq_one_iff _).2 h₂, fun lam hlam hcosh => ?_⟩
  · have e : φ true = φ false := e
    exact zero_ne_one (h₀.symm.trans ((congrArg (· {ω | ∃ x, RC.label RC.lat ω x = none}) e).symm.trans h₁))
  · obtain ⟨S, hS, -, hr⟩ := h lam hlam hcosh
    refine ⟨S, hS, hr.congr fun n => ?_⟩
    rw [RC.pr]
    simp only [RC.graph_lat]
    change _ = -(1 / (n : ℝ)) * Real.log ((φ false).real _)
    rw [neg_mul, one_div_mul_eq_div, neg_div]

end PottsDiscontinuity
