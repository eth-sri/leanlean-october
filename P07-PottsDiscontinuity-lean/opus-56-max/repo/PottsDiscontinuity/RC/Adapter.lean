module

public import PottsDiscontinuity.RC.Decay
public import PottsDiscontinuity.CorrLength.ConnectionEvents

/-! # Infinite volume limits and states

The facts about the infinite volume limits which are used on the torus. -/

@[expose] public section

open MeasureTheory Filter Topology

namespace PottsDiscontinuity.RC

/-- The parameters of the finite volume laws. -/
def ofFK (θ : FK.Parameters) : Param := ⟨θ.edgeProbability, θ.val, θ.edgeProbability.2.1, θ.edgeProbability.2.2, θ.property⟩

theorem eq_state {θ : FK.Parameters} {i : Fin 2} {μ : Measure (Bond → Bool)} (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ i μ) :
    μ = (state (ofFK θ) lat (decide (i = 1))).toMeasure := (isRCInfiniteVolumeLimit_iff (P := ofFK θ)).1 hμ

theorem graph_lat (ω : Bond → Bool) : graph lat ω = rcInfiniteOpenGraph ω :=
  congrArg SimpleGraph.fromEdgeSet (Set.ext fun e => ⟨fun ⟨e', h, h'⟩ => h' ▸ ⟨e'.2, h⟩, fun ⟨h, h'⟩ => ⟨⟨e, h⟩, h', rfl⟩⟩)

variable {θ : FK.Parameters} {μ : Measure (Bond → Bool)} (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ 0 μ)
include hμ

theorem real_reachable (u v : ℤ × ℤ) : μ.real {ω | (rcInfiniteOpenGraph ω).Reachable u v} = pr (ofFK θ) u v := by
  rw [eq_state hμ, pr]
  simp only [graph_lat]
  rfl

theorem real_connection (u v : ℤ × ℤ) : μ.real (CorrLength.connectionEvent u v) = pr (ofFK θ) u v :=
  (congrArg μ.real (Set.ext (CorrLength.connectionEvent_iff_rcInfiniteReachable u v))).trans (real_reachable hμ u v)

theorem connection_translate (a u v : ℤ × ℤ) : μ.real (CorrLength.connectionEvent (u + a) (v + a)) = μ.real (CorrLength.connectionEvent u v) := by
  rw [real_connection hμ, real_connection hμ]
  exact pr_iso (transl a)

/-- Reflection in the diagonal and positive association. -/
theorem connection_sq_le (x : ℤ × ℤ) {k : ℕ} (hk : x.1 + x.2 = k) :
    μ.real (CorrLength.connectionEvent (0, 0) x) ^ 2 ≤ μ.real (CorrLength.connectionEvent (0, 0) (diagonalSite (2 * k))) := by
  rw [real_connection hμ, real_connection hμ, sq]
  have h := (pr_iso (P := ofFK θ) (x := (0, 0)) (y := x.swap) (transl x)).trans (pr_iso (x := (0, 0)) (y := x) swap)
  nth_rewrite 2 [← h]
  convert pr_mul_le (P := ofFK θ) (x := (0, 0)) (y := x) (z := diagonalSite (2 * k)) using 3
  · simp [transl]
  · simp [transl, diagonalSite, Prod.ext_iff, ← hk, add_comm]

omit hμ in
theorem exists_l1_decay {P : Param} {ξ : ℝ} (hξ : 0 < ξ) (h : Tendsto (fun n : ℕ => -Real.log (pr P (0, 0) (diagonalSite n)) / n) atTop (𝓝 ξ)) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ x : ℤ × ℤ, pr P (0, 0) x ≤ C * Real.exp (-c * (|(x.1 : ℝ)| + |(x.2 : ℝ)|)) := by
  obtain ⟨c, hc, h⟩ := exists_decay hξ h
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  refine ⟨Real.exp (c * M), c / 2, (Real.exp_pos _).le, half_pos hc, fun x => ?_⟩
  have h₁ : |(x.1 : ℝ)| = x.1.natAbs := by simp
  have h₂ : |(x.2 : ℝ)| = x.2.natAbs := by simp
  rw [h₁, h₂, ← Real.exp_add]
  have hM0 := mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) M)
  rcases le_total M (max x.1.natAbs x.2.natAbs) with hx | hx
  · refine (hM _ hx (0, 0) x (by simp [le_max_iff, le_total])).trans (Real.exp_le_exp.2 ?_)
    have h₃ : ((x.1.natAbs : ℝ)) ≤ (max x.1.natAbs x.2.natAbs : ℕ) := by exact_mod_cast le_max_left _ _
    have h₄ : ((x.2.natAbs : ℝ)) ≤ (max x.1.natAbs x.2.natAbs : ℕ) := by exact_mod_cast le_max_right _ _
    nlinarith
  · refine pr_le_one.trans (Real.one_le_exp ?_)
    have h₃ : ((x.1.natAbs : ℝ)) ≤ M := by exact_mod_cast (le_max_left _ _).trans hx
    have h₄ : ((x.2.natAbs : ℝ)) ≤ M := by exact_mod_cast (le_max_right _ _).trans hx
    nlinarith

end PottsDiscontinuity.RC
