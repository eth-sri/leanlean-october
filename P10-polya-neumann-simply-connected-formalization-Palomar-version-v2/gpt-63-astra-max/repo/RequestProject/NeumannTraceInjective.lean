module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Topology.DenseEmbedding
public import RequestProject.NeumannBoundaryResolvent

public import RequestProject.NeumannH1FirstOrderGreen

/-! Testing the form against smooth functions. -/

@[expose] public section

noncomputable section

namespace PolyaNeumann

open MeasureTheory Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

variable {Ω : Set ℂ} {γ : ℝ → ℂ}

theorem green_test (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) (E : ℝ) (u : NeumannH1 Ω) {φ} (hφ : TestFunction univ φ) :
    ⟪smoothTraceH1 Ω ⟨_,hφ.conj⟩, h1HelmholtzForm Ω E u⟫_ℂ =
      doubleLayer γ (h1BoundaryTrace hb hL hγ u) φ -
        ∫ z in Ω, h1Value Ω u z * (lap φ z + E * φ z) := by
  have he (i) : h1Gradient Ω i (smoothTraceH1 Ω ⟨_, hφ.conj⟩) =
      ((hφ.dirD (coordDir i)).conj.memLp' 2).toLp (fun z => conj (dirD φ (coordDir i) z)) := by
    rw [h1Gradient_smoothTraceH1]
    apply MemLp.toLp_congr
    exact Eventually.of_forall (dirD_conj (hφ.1.of_le (by simp)) _)
  have hi := Lp.memLp (h1Value Ω u)
  have hv : ∫ z in Ω, h1Value Ω u z * (lap φ z + E * φ z) =
      (∫ z in Ω, h1Value Ω u z * lap φ z) + E * ∫ z in Ω, h1Value Ω u z * φ z := by
    rw [← integral_const_mul, ← integral_add (integrable_mul_test hi hφ.lap)
      ((integrable_mul_test hi hφ).const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  rw [hv, doubleLayer, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ← h1_doubleLayer_green hb hL hγ hφ u, h1HelmholtzForm_inner]
  simp only [he, inner_conj_test_toLp (hφ.dirD _)]
  erw [inner_conj_test_toLp hφ]
  ring

theorem helmholtz_kernel_iff (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) (E : ℝ) (u : NeumannH1 Ω) :
    h1HelmholtzForm Ω E u = 0 ↔ ∀ φ : ℂ → ℂ, TestFunction univ φ →
      ∫ z in Ω, h1Value Ω u z * (lap φ z + E * φ z) = doubleLayer γ (h1BoundaryTrace hb hL hγ u) φ := by
  have key (φ) (hφ : TestFunction univ φ) := green_test hb hL hγ E u hφ
  constructor
  · intro hu φ hφ
    rw [eq_comm, ← sub_eq_zero, ← key φ hφ, hu, inner_zero_right]
  intro h
  apply ext_inner_left ℂ
  intro v
  refine (dense_smooth Ω).induction_on v
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
    (fun f => ?_)
  have hh := key _ f.property.conj
  rw [h _ f.property.conj,sub_self] at hh
  rw [show (⟨_, f.property.conj.conj⟩ : smoothTraceTests) = f by
    ext z; exact Complex.conj_conj _] at hh
  exact hh.trans (inner_zero_right _).symm

lemma lap_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : lap f z = lap g z := by
  have hd (v) : dirD f v =ᶠ[𝓝 z] dirD g v := by
    filter_upwards [h.eventuallyEq_nhds] with w hw using congrArg (· v) (hw.fderiv_eq (𝕜 := ℝ))
  unfold lap
  exact congrArg₂ (· + ·) (congrArg (· 1) ((hd 1).fderiv_eq (𝕜 := ℝ)))
    (congrArg (· Complex.I) ((hd Complex.I).fderiv_eq (𝕜 := ℝ)))

/-- Removing the test-function cutoff on a bounded domain. -/
theorem h1_layer (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) (u : NeumannH1 Ω) {φ : ℂ → ℂ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    (∫ z in Ω, (h1Value Ω u z * lap φ z + ∑ i, h1Gradient Ω i u z * dirD φ (coordDir i) z)) =
      doubleLayer γ (h1BoundaryTrace hb hL hγ u) φ := by
  obtain ⟨ψ,h⟩ := smooth_cut hb hφ
  have hp := ψ.property
  have he z hz := (h z hz).symm
  have hmv := integrable_mul_test (Lp.memLp (h1Value Ω u)) hp.lap
  have hmg (i) := integrable_mul_test (Lp.memLp (h1Gradient Ω i u)) (hp.dirD (coordDir i))
  rw [doubleLayer, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine Eq.trans ?_ ((h1_doubleLayer_green hb hL hγ hp u).trans ?_)
  · rw [← integral_finsetSum _ (fun i _ => hmg i), ← integral_add hmv (integrable_finsetSum _ (fun i _ => hmg i))]
    refine setIntegral_congr_fun hL.1.1.measurableSet fun z hz => ?_
    have hz' := subset_closure hz
    simp only [lap_congr (he z hz'),dirD,(he z hz').fderiv_eq (𝕜 := ℝ)]
  · apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      simp only [(he _ (frontier_subset_closure (hγ.mem_frontier t))).fderiv_eq (𝕜 := ℝ)]

end PolyaNeumann
end
