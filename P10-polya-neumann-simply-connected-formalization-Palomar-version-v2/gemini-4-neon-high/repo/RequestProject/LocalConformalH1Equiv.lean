module

public import RequestProject.LocalConformalMass
public import RequestProject.LocalConformalTests
public import Mathlib.Analysis.Normed.Operator.Banach

@[expose] public section

noncomputable section

namespace PolyaNeumann

open MeasureTheory Set Metric
open scoped Topology

section Chart
variable (D : ConformalChart)

theorem localConformalH1Pullback_reverse_norm_sq (u : NeumannH1 D.Ω) :
    ‖u‖ ^ 2 ≤ max (D.K ^ 2) 1 * ‖D.pull u‖ ^ 2 := by
  set v := D.pull u
  have hK0 : 0 ≤ D.K := (norm_nonneg _).trans (D.hK 0 (by simp))
  have hm := norm_sq_localConformalMassPullback D.hR D.F D.hFs D.hb D.hL D.hhol D.hinj D.hC D.hK u
  have hg := localConformalH1Pullback_gradient_energy D.hR D.F D.hFs D.hb D.hL D.hhol D.hinj D.hC u
  have hmul : ‖localConformalMassPullback D.hR D.F D.hFs D.hL D.hK u‖ ≤ D.K * ‖h1Value (ball (0 : ℂ) 1) v‖ :=
    norm_lpBoundedMulLin_le (localConformalMassDensity D.F)
      (localConformalMassDensity_aemeasurable D.hR D.F D.hFs)
      (localConformalMassDensity_ae_bound D.F D.hK) _
  have hmulSq : ‖localConformalMassPullback D.hR D.F D.hFs D.hL D.hK u‖ ^ 2 ≤ D.K ^ 2 * ‖h1Value (ball (0 : ℂ) 1) v‖ ^ 2 := by
    simpa [mul_pow] using (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hmul
  have hgrad0 : 0 ≤ ∑ i : Fin 2, ‖h1Gradient (ball (0 : ℂ) 1) i v‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [h1_norm_sq, h1_norm_sq]; dsimp [ConformalChart.Ω]; rw [← hm]
  nlinarith [hg, le_max_left (D.K ^ 2) 1, le_max_right (D.K ^ 2) 1, sq_nonneg ‖h1Value (ball (0 : ℂ) 1) v‖]

theorem localConformalH1Pullback_antilipschitz :
    AntilipschitzWith (Real.toNNReal (Real.sqrt (max (D.K ^ 2) 1))) D.pull :=
  D.pull.antilipschitz_of_bound fun u => by
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (le_trans zero_le_one (le_max_right _ _))]
    exact localConformalH1Pullback_reverse_norm_sq D u

theorem localConformalH1Pullback_surjective : Function.Surjective D.pull := fun v => by
  have hd : DenseRange D.pull := fun w => closure_mono (by
      rintro _ ⟨φ, rfl⟩
      obtain ⟨f, _, hp⟩ := exists_localConformal_physical_test D.hR D.F D.hFs D.hb D.hL D.hhol D.hinj D.hC
        D.e D.he D.hsource D.hes φ.property.1
      exact ⟨smoothTraceH1 D.Ω f, hp.trans (smoothTraceH1_eq_of_eqOn isOpen_ball _ _ fun _ hz =>
        diskHarmonicCutoff_eq_closedDisk _ (ball_subset_closedBall hz))⟩)
    (denseRange_smoothTraceH1Lin unitDisk_bounded isLipschitzDomain_unitDisk w)
  have hcl := (localConformalH1Pullback_antilipschitz D).isClosed_range D.pull.uniformContinuous
  have hv := hd v
  rwa [hcl.closure_eq] at hv

def localConformalH1Equiv : NeumannH1 D.Ω ≃L[ℂ] NeumannH1 (ball (0 : ℂ) 1) :=
  ContinuousLinearEquiv.ofBijective D.pull
    (LinearMap.ker_eq_bot.mpr (localConformalH1Pullback_antilipschitz D).injective)
    (LinearMap.range_eq_top.mpr (localConformalH1Pullback_surjective D))

def localConformalH1Pushforward : NeumannH1 (ball (0 : ℂ) 1) →L[ℂ] NeumannH1 D.Ω :=
  (localConformalH1Equiv D).symm.toContinuousLinearMap

@[simp] theorem localConformalH1Pullback_pushforward (v : NeumannH1 (ball (0 : ℂ) 1)) :
    D.pull (localConformalH1Pushforward D v) = v :=
  (localConformalH1Equiv D).apply_symm_apply v

end Chart

end PolyaNeumann

end
