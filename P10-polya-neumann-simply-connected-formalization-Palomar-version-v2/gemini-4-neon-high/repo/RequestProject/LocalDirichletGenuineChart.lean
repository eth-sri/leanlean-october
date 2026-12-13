module

public import RequestProject.LocalDirichletNormalBootstrap

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace PolyaNeumann
open Set Metric Filter Complex MeasureTheory
open scoped Topology

theorem exists_riemannMapping_flattened_genuine_chart_all_mixed_orders {Ω : Set ℂ}
    (hb : Bornology.IsBounded Ω) (hS : IsSmoothDomain Ω) (hsc : SimplyConnectedSpace Ω)
    (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1))
    (hinj : InjOn F (ball (0 : ℂ) 1)) (himage : F '' ball (0 : ℂ) 1 = Ω)
    {p : ℂ} (hp : p ∈ frontier Ω) :
    ∃ (d : smoothTraceTests) (c : ℂ) (hc : c ≠ 0)
      (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (K : NNReal) (A b : ℝ),
      ‖c‖ = 1 ∧ LipschitzWith K f ∧ f 0 = 0 ∧ 0 < A ∧ 0 < b ∧
      (let Ψ := smoothDirichletGraphChart p c hc f hf.continuous
       let u := riemannMappingDirichletRemainder F d ∘ Ψ
       let U := smoothDirichletHalfBox A b
       (∀ z : ℂ, |z.re| < A → |z.im| < b → (Ψ z ∈ Ω ↔ 0 < z.im)) ∧
       MapsTo Ψ (smoothDirichletClosedHalfBox A b) (closure Ω) ∧
       MapsTo Ψ U Ω ∧ ContinuousOn u (smoothDirichletClosedHalfBox A b) ∧
       ContDiffOn ℝ (⊤ : ℕ∞) u U ∧ (∀ x : ℝ, |x| < A → u (x : ℂ) = 0) ∧
       MemLp u 2 (volume.restrict U) ∧ (∀ i : Fin 2, MemLp (dirD u (coordDir i)) 2 (volume.restrict U)) ∧
       ∀ N : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ρ < A / 2 ∧ ρ < b ∧
         ∀ j q : ℕ, j + q ≤ N → MemLp (dirichletMixedDerivative j q u) 2 (volume.restrict (smoothDirichletHalfBox ρ ρ))) := by
  obtain ⟨d, u₀, hvcont, hvsmooth, hvzero, hu, hgu, _, _⟩ :=
    exists_riemannMapping_zero_boundary_poisson_problem hb hS hsc F hF hinj himage
  obtain ⟨c, hc, f, hf, K, a, b, hc₁, hLip, hf₀, ha, hb₀, hchart⟩ := exists_smoothDomain_flattening_rectangle hS hp
  let Ψ := smoothDirichletGraphChart p c hc f hf.continuous
  let V := smoothDirichletHalfBox (a / 2) (b / 2)
  let u := riemannMappingDirichletRemainder F d ∘ Ψ
  have hmap : MapsTo Ψ V Ω := fun z hz =>
    (hchart z (hz.1.trans (by linarith)) (by rw [abs_of_pos hz.2.1]; exact hz.2.2.trans (by linarith))).mpr hz.2.1
  have hclosed : MapsTo Ψ (smoothDirichletClosedHalfBox (a / 2) (b / 2)) (closure Ω) := fun z hz => by
    have hzr : |z.re| < a := hz.1.trans_lt (by linarith)
    have hzi : |z.im| < b := by rw [abs_of_nonneg hz.2.1]; linarith [hz.2.2]
    rcases eq_or_lt_of_le hz.2.1 with heq | hpos
    · rw [show z = (z.re : ℂ) by apply Complex.ext <;> simp [← heq]]
      exact frontier_subset_closure (smoothDirichletGraphChart_mem_frontier hS.1.1 p c hc f hf.continuous hb₀ hchart hzr)
    · exact subset_closure ((hchart z hzr hzi).mpr hpos)
  have hvs : ContDiffOn ℝ (⊤ : ℕ∞) u V := hvsmooth.comp (smoothDirichletGraphChart_contDiff p c hc hf).contDiffOn hmap
  obtain ⟨hvm, hgm⟩ := smoothDirichletGraphChart_pullback_memLp hS.1.1 (isOpen_smoothDirichletHalfBox _ _) p c hc hc₁ hf hLip
    (mapsTo_iff_image_subset.mp hmap) hvsmooth ((Lp.memLp (h1Value Ω u₀)).ae_eq hu) (fun i => (Lp.memLp (h1Gradient Ω i u₀)).ae_eq (hgu i))
  have huc := hvcont.comp Ψ.continuous.continuousOn hclosed
  have huz : ∀ x : ℝ, |x| < a / 2 → u (x : ℂ) = 0 := fun x hx =>
    smoothDirichletGraphChart_zero_boundary hS.1.1 p c hc f hf.continuous hb₀ hchart _ hvzero (hx.trans (by linarith))
  refine ⟨d, c, hc, f, hf, K, a / 2, b / 2, hc₁, hLip, hf₀, by positivity, by positivity,
    fun z hzr hzi => hchart z (hzr.trans (by linarith)) (hzi.trans (by linarith)), hclosed, hmap, huc, hvs, huz, hvm, hgm, fun N =>
      exists_dirichlet_halfBox_mixed_derivative_memLp (by positivity) (by positivity) hf hLip huc hvs huz hvm hgm
        (fun z hzV => by
          rw [dirichletFlattenedDivergence_pullback hS.1.1 p c hc hc₁ hf (riemannMappingDirichletRemainder_contDiffOn hb hS hsc F hF hinj himage d) (hmap hzV)]
          exact riemannMappingDirichletRemainder_lap hb hS hsc F hF hinj himage d (hmap hzV))
        (d.property.lap.1.comp (smoothDirichletGraphChart_contDiff p c hc hf)) N⟩

end PolyaNeumann
end
