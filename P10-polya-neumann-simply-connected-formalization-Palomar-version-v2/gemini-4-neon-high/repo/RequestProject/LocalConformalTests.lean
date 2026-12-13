module

public import RequestProject.LocalConformalInverse
public import RequestProject.LocalConformalGradient
public import RequestProject.DiskHarmonicModes

@[expose] public section

noncomputable section

namespace PolyaNeumann

open MeasureTheory Set Metric
open scoped Topology

structure ConformalChart where
  R : ℝ
  C : ℝ
  K : ℝ
  hR : 1 < R
  F : ℂ → ℂ
  hFs : ContDiffOn ℝ (⊤ : ℕ∞) F (ball (0 : ℂ) R)
  hb : Bornology.IsBounded (F '' ball (0 : ℂ) 1)
  hL : IsLipschitzDomain (F '' ball (0 : ℂ) 1)
  hhol : DifferentiableOn ℂ F (ball (0 : ℂ) 1)
  hinj : InjOn F (ball (0 : ℂ) 1)
  hC : ∀ z ∈ ball (0 : ℂ) 1, 1 ≤ C * ‖deriv F z‖ ^ 2
  hK : ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ F z 1‖ ≤ K
  e : OpenPartialHomeomorph ℂ ℂ
  he : (e : ℂ → ℂ) = F
  hsource : closedBall (0 : ℂ) 1 ⊆ e.source
  hes : ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target

abbrev ConformalChart.Ω (D : ConformalChart) : Set ℂ := D.F '' ball (0 : ℂ) 1
abbrev ConformalChart.pull (D : ConformalChart) := localConformalH1Pullback D.hR D.F D.hFs D.hL

theorem smoothTraceH1_eq_of_eqOn {U : Set ℂ} (hU : IsOpen U)
    (f g : smoothTraceTests) (hfg : EqOn (f : ℂ → ℂ) (g : ℂ → ℂ) U) :
    smoothTraceH1 U f = smoothTraceH1 U g := by
  apply h1Value_injective hU
  rw [h1Value_smoothTraceH1, h1Value_smoothTraceH1]
  apply Lp.ext
  filter_upwards [(smoothTraceTests_memLp U f).coeFn_toLp,
    (smoothTraceTests_memLp U g).coeFn_toLp, ae_restrict_mem hU.measurableSet] with z hf hg hz
  rw [hf, hg, hfg hz]

theorem exists_localConformal_physical_test {R : ℝ} (hR : 1 < R) (F : ℂ → ℂ)
    (hFs : ContDiffOn ℝ (⊤ : ℕ∞) F (ball (0 : ℂ) R))
    (hb : Bornology.IsBounded (F '' ball (0 : ℂ) 1))
    (hL : IsLipschitzDomain (F '' ball (0 : ℂ) 1))
    (hhol : DifferentiableOn ℂ F (ball (0 : ℂ) 1))
    (hinj : InjOn F (ball (0 : ℂ) 1)) {C : ℝ}
    (hC : ∀ z ∈ ball (0 : ℂ) 1, 1 ≤ C * ‖deriv F z‖ ^ 2)
    (e : OpenPartialHomeomorph ℂ ℂ) (he : (e : ℂ → ℂ) = F)
    (hsource : closedBall (0 : ℂ) 1 ⊆ e.source)
    (hes : ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target)
    {φ : ℂ → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ∃ f : smoothTraceTests,
      (∀ z ∈ closedBall (0 : ℂ) 1, f (F z) = φ z) ∧
      localConformalH1Pullback hR F hFs hL (smoothTraceH1 (F '' ball (0 : ℂ) 1) f) =
        smoothTraceH1 (ball (0 : ℂ) 1)
          ⟨diskHarmonicCutoff φ, diskHarmonicCutoff_testFunction hφ⟩ := by
  obtain ⟨f, hf, hfe⟩ := localSmoothInverse_testFunction e hes
    (isCompact_closedBall (0 : ℂ) 1) hsource hφ
  let f₀ : smoothTraceTests := ⟨f, hf⟩
  have hp : ∀ z ∈ closedBall (0 : ℂ) 1, f₀ (F z) = φ z := fun z hz => by
    have hp' : f (e z) = φ (e.symm (e z)) := (hfe (e z) (mem_image_of_mem e hz)).self_of_nhds
    rw [e.left_inv (hsource hz)] at hp'
    simpa only [f₀, he] using hp'
  refine ⟨f₀, hp, ?_⟩
  rw [localConformalH1Pullback_smooth hR F hFs hb hL hhol hinj hC]
  exact smoothTraceH1_eq_of_eqOn isOpen_ball _ _ fun z hz => by
    rw [smoothDiskCompositionLin_eq_closedDisk hR F hFs f₀ (ball_subset_closedBall hz),
      hp z (ball_subset_closedBall hz)]
    exact (diskHarmonicCutoff_eq_closedDisk φ (ball_subset_closedBall hz)).symm

end PolyaNeumann

end
