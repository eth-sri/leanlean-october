/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Hypergeom.ODE.ConnectionEulerPlusCoefficient
public import DOZZ.Hypergeom.ODE.PathLift
public import Mathlib.Topology.Homotopy.Path

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter Set Metric Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {H : ℂ → E →L[ℂ] E} {f F G : ℂ → E} {S T : Set ℂ}

/-! A continuation chart is a solution on a convex neighborhood of the origin.
There is no regularity requirement on the coefficient at the origin: the germ is given
there. Uniqueness on overlaps follows from the identity theorem. -/

structure ContinuationChart (H : ℂ → E →L[ℂ] E) (f : ℂ → E) (S : Set ℂ) (F : ℂ → E) : Prop where
  cv : Convex ℝ S
  op : IsOpen S
  zero : 0 ∈ S
  germ : F =ᶠ[𝓝 0] f
  diff : ∀ z ∈ S, DifferentiableAt ℂ F z
  sol : ∀ z ∈ S, z ≠ 0 → HasDerivAt F (H z (F z)) z

/-- The continuation is only specified where a chart exists. -/
def radialContinuation (H : ℂ → E →L[ℂ] E) (f : ℂ → E) (z : ℂ) :=
  Classical.epsilon fun v => ∀ S F, ContinuationChart H f S F → z ∈ S → v = F z

theorem ContinuationChart.agree (h : ContinuationChart H f S F) :
    EqOn (radialContinuation H f) F S := by
  intro z hz
  have hA {U g} (a : ContinuationChart H f U g) : AnalyticOnNhd ℂ g U :=
    DifferentiableOn.analyticOnNhd (fun x hx => (a.diff x hx).differentiableWithinAt) a.op
  apply Classical.epsilon_spec (p := fun v => ∀ T G, ContinuationChart H f T G →
    z ∈ T → v = G z) _ S F h hz
  exact ⟨F z, fun T G a hy => AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    ((hA h).mono inter_subset_left) ((hA a).mono inter_subset_right)
    (h.cv.inter a.cv).isPreconnected ⟨h.zero, a.zero⟩ (h.germ.trans a.germ.symm) ⟨hz, hy⟩⟩

/-- Extend through a ball centered at a regular point, retaining any convex neighborhood
of zero covered by the two domains. -/
theorem ContinuationChart.extend (h : ContinuationChart H f S F)
    {w : ℂ} (hw : w ∈ S) {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hd : DifferentiableOn ℂ H (ball w r)) (hb : ∀ z ∈ ball w r, ‖H z‖ ≤ M)
    (hne : ∀ z ∈ ball w r, z ≠ 0) (hc : Convex ℝ T) (ho : IsOpen T) (ht : 0 ∈ T)
    (hT : T ⊆ S ∪ ball w r) : ∃ G, ContinuationChart H f T G := by
  classical
  let g := holomorphicPicardSolution w r H hd (F w)
  have hg : ∀ z ∈ ball w r, HasDerivAt g (H z (g z)) z := fun _ =>
    holomorphicPicardSolution_hasDerivAt w r M H hd _ hM hb
  have he : EqOn F g (S ∩ ball w r) := fun z hz =>
    holomorphic_linear_system_solution_unique_of_eq_at (h.cv.inter (convex_ball w r))
      M H hM (fun u hu => hb u hu.2) (fun u hu => h.sol u hu.1 (hne u hu.2))
      (fun u hu => hg u hu.2) ⟨hw, mem_ball_self hr⟩ hz
      (holomorphicPicardSolution_apply_center w r H hd _).symm
  let G := S.piecewise F g
  have left {z} (hz : z ∈ S) : G =ᶠ[𝓝 z] F := by
    filter_upwards [h.op.mem_nhds hz] with x hx using piecewise_eq_of_mem _ _ _ hx
  have right {z} (hz : z ∈ ball w r) : G =ᶠ[𝓝 z] g := by
    filter_upwards [isOpen_ball.mem_nhds hz] with x hx
    by_cases hu : x ∈ S
    · exact (piecewise_eq_of_mem _ _ _ hu).trans (he ⟨hu, hx⟩)
    exact piecewise_eq_of_notMem _ _ _ hu
  refine ⟨G, hc, ho, ht, (left h.zero).trans h.germ, ?_, ?_⟩
  · intro z hz
    rcases hT hz with hs | hs
    · exact (h.diff z hs).congr_of_eventuallyEq (left hs)
    exact (hg z hs).differentiableAt.congr_of_eventuallyEq (right hs)
  intro z hz hn
  rcases hT hz with hs | hs
  · rw [(left hs).eq_of_nhds]
    exact (h.sol z hs hn).congr_of_eventuallyEq (left hs)
  rw [(right hs).eq_of_nhds]
  exact (hg z hs).congr_of_eventuallyEq (right hs)

end DOZZ.Proofs
