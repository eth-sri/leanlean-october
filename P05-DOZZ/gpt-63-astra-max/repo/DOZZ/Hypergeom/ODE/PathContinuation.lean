/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Hypergeom.ODE.HomotopyGridLifts

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter Set Metric Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {H : ℂ → E →L[ℂ] E} {f F G : ℂ → E} {S T : Set ℂ}

/-! Continue along each ray separately. Reachability is relatively closed along a ray:
center a Picard disk at a nearby reachable point, then shrink the union of the two
charts to a convex tube around the longer segment. -/

theorem ContinuationChart.differentiableAt (h : ContinuationChart H f S F)
    {U : Set ℂ} (ho : IsOpen U) (hd : DifferentiableOn ℂ H U) {z : ℂ}
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, t • z ≠ 0 → t • z ∈ U) :
    DifferentiableAt ℂ (radialContinuation H f) z := by
  let p := LinearMap.toSpanSingleton ℝ ℂ z
  have hp : Continuous p := by change Continuous (fun t : ℝ => t • z); fun_prop
  let R : Set ℝ := {t | ∃ S F, ContinuationChart H f S F ∧ p t ∈ S}
  have hR : IsOpen R := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨A, G, a, ht⟩
    filter_upwards [hp.continuousAt.eventually (a.op.mem_nhds ht)] with s hs using ⟨A, G, a, hs⟩
  have h0 : 0 ∈ R := ⟨S, F, h, by rw [map_zero]; exact h.zero⟩
  have hclosed : IsClosed (R ∩ Icc 0 1) := by
    apply isClosed_of_closure_subset
    intro t ht
    have ht' := closure_minimal inter_subset_right isClosed_Icc ht
    refine ⟨?_, ht'⟩
    by_cases hz : p t = 0
    · exact ⟨S, F, h, hz ▸ h.zero⟩
    have hu := hreg t ht' hz
    let M := ‖H (p t)‖ + 1
    have hb : ∀ᶠ x in 𝓝 (p t), ‖H x‖ < M :=
      (hd.differentiableAt (ho.mem_nhds hu)).continuousAt.norm.eventually
        (gt_mem_nhds (show ‖H (p t)‖ < M by unfold M; linarith))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp <|
      inter_mem (ho.mem_nhds hu) <| inter_mem (isClosed_singleton.isOpen_compl.mem_nhds hz) hb
    let r := δ / 2
    have hr : 0 < r := half_pos hδ
    obtain ⟨s, hdist, ⟨A, G, a, hs⟩, -⟩ := mem_closure_iff_nhds.mp ht _
      (hp.continuousAt.preimage_mem_nhds (ball_mem_nhds (p t) hr))
    have hx : p t ∈ ball (p s) r := by rw [mem_ball, dist_comm]; exact hdist
    have hb' : ball (p s) r ⊆ ball (p t) δ := by
      intro x hxs
      exact mem_ball.mpr ((dist_triangle x (p s) (p t)).trans_lt <| by
        have hxs' := mem_ball.mp hxs
        have hd' : dist (p s) (p t) < r := hdist
        dsimp [r] at *; linarith)
    have seg : p '' Icc 0 t ⊆ A ∪ ball (p s) r := by
      rintro _ ⟨v, hv, rfl⟩
      rcases le_total v s with hv' | hv'
      · exact Or.inl (((a.cv.linear_preimage p).isPreconnected).Icc_subset
          (show p 0 ∈ A by rw [map_zero]; exact a.zero) hs ⟨hv.1, hv'⟩)
      exact Or.inr ((((convex_ball _ _).linear_preimage p).isPreconnected).Icc_subset
        (mem_ball_self hr) hx ⟨hv', hv.2⟩)
    obtain ⟨ε, hε, sub⟩ := (isCompact_Icc.image hp).exists_thickening_subset_open
      (a.op.union isOpen_ball) seg
    have incl := self_subset_thickening hε (p '' Icc 0 t)
    obtain ⟨K, hK⟩ := a.extend hs hr (show 0 ≤ M by unfold M; positivity)
      (hd.mono (fun _ hy => (hball (hb' hy)).1))
      (fun _ hy => (hball (hb' hy)).2.2.le) (fun _ hy => (hball (hb' hy)).2.1)
      (((convex_Icc _ _).linear_image p).thickening ε) isOpen_thickening
      (incl ⟨0, left_mem_Icc.mpr ht'.1, map_zero p⟩) sub
    exact ⟨_, K, hK, incl (mem_image_of_mem _ (right_mem_Icc.mpr ht'.1))⟩
  obtain ⟨A, G, a, ha⟩ := hclosed.Icc_subset_of_forall_mem_nhdsWithin h0
    (fun _ ht => mem_nhdsWithin_of_mem_nhds (hR.mem_nhds ht.1)) (right_mem_Icc.mpr zero_le_one)
  have hz : z ∈ A := by simpa [p] using ha
  exact (a.diff z hz).congr_of_eventuallyEq (a.agree.eventuallyEq_of_mem (a.op.mem_nhds hz))

end DOZZ.Proofs
