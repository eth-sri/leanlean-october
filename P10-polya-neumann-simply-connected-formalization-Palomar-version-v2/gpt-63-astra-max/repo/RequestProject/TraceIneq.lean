module

public import RequestProject.ReconChordArc
public import RequestProject.ReconGreen

/-!
# A smooth multiplier for the trace estimate
-/

@[expose] public section
noncomputable section
namespace PolyaNeumann
open MeasureTheory Set Metric Filter Topology
open scoped ComplexConjugate Real

/-- Patch the positive projections from the individual charts with bumps. -/
theorem positive_field {Ω : Set ℂ} {γ : ℝ → ℂ} (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) (hγ : IsBoundaryParam Ω γ) :
    ∃ Y : smoothTraceTests, ∀ᵐ t, 1 ≤ (Y (γ t) * deriv γ t).re := by
  classical
  have local_field (p : ℂ) (hp : p ∈ frontier Ω) : ∃ U ∈ 𝓝 p, ∃ Y : smoothTraceTests,
      ∀ᵐ t, 0 ≤ (Y (γ t) * deriv γ t).re ∧ (γ t ∈ U → 1 ≤ (Y (γ t) * deriv γ t).re) := by
    obtain ⟨V,hV,c,hc,-⟩ := chart_projection hL hγ p hp
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hV
    let b : ContDiffBump p := ⟨r/2,r,by positivity,by linarith⟩
    refine ⟨closedBall p (r/2),closedBall_mem_nhds _ (half_pos hr),
      ⟨fun z => (b z:ℂ)*c, (Complex.ofRealCLM.contDiff.comp b.contDiff).mul contDiff_const,
        (b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right, subset_univ _⟩,?_⟩
    filter_upwards [hc] with t ht
    change 0 ≤ ((b (γ t):ℂ)*c*_).re ∧ (_ → 1 ≤ ((b (γ t):ℂ)*c*_).re)
    rw [mul_assoc,Complex.re_ofReal_mul]
    constructor
    · by_cases h : b (γ t) = 0
      · simp [h]
      apply mul_nonneg b.nonneg (zero_le_one.trans (ht (hs _)))
      exact b.support_eq ▸ (show γ t ∈ Function.support b from h)
    intro h
    rw [b.one_of_mem_closedBall h,one_mul]
    exact ht (hs (closedBall_subset_ball b.rIn_lt_rOut h))
  choose! U hu Y hy using local_field
  obtain ⟨s,hs,hm⟩ := (frontier_isCompact hb).elim_nhds_subcover U hu
  refine ⟨∑ p ∈ s, Y p, ?_⟩
  filter_upwards [s.finite_toSet.eventually_all.mpr (fun p hp => hy p (hs _ hp))] with t ht
  obtain ⟨p,hp,h⟩ := mem_iUnion₂.mp (hm (hγ.mem_frontier t))
  rw [Submodule.coe_sum,Finset.sum_apply,Finset.sum_mul,Complex.re_sum]
  exact ((ht p hp).2 h).trans (Finset.single_le_sum (fun i hi => (ht i hi).1) hp)

lemma dbar_mul_of_differentiableAt {F G : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F z)
    (hG : DifferentiableAt ℝ G z) :
    dbar (fun x => F x * G x) z = F z * dbar G z + G z * dbar F z := by
  unfold dbar
  rw [(hF.hasFDerivAt.fun_mul hG.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma norm_dbar_le_half (F : ℂ → ℂ) (z : ℂ) :
    ‖dbar F z‖ ≤ (‖fderiv ℝ F z 1‖ + ‖fderiv ℝ F z Complex.I‖) / 2 := by
  unfold dbar
  rw [norm_div, Complex.norm_ofNat]
  gcongr
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]

lemma fderiv_conj_apply {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (w : ℂ) :
    fderiv ℝ (fun x => conj (f x)) z w = conj (fderiv ℝ f z w) := by
  have := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := f z)).comp z hf.hasFDerivAt
  rw [show (fun x => conj (f x)) = (Complex.conjCLE.toContinuousLinearMap ∘ f) from rfl,
    this.fderiv]
  rfl

lemma norm_dbar_normSq_mul_le {f Y : ℂ → ℂ} {z : ℂ} {LY : NNReal} {M : ℝ}
    (hf : DifferentiableAt ℝ f z) (hY : DifferentiableAt ℝ Y z) (hYL : LipschitzWith LY Y)
    (hYM : ‖Y z‖ ≤ M) :
    ‖dbar (fun x => (f x * conj (f x)) * Y x) z‖ ≤
      ‖f z‖ * (‖f z‖ * LY + M * (‖fderiv ℝ f z 1‖ + ‖fderiv ℝ f z Complex.I‖)) := by
  have hcf : DifferentiableAt ℝ (fun x => conj (f x)) z :=
    (Complex.conjCLE.toContinuousLinearMap.differentiableAt).comp z hf
  have hN : DifferentiableAt ℝ (fun x => f x * conj (f x)) z := hf.mul hcf
  rw [dbar_mul_of_differentiableAt hN hY, dbar_mul_of_differentiableAt hf hcf]
  set a := ‖fderiv ℝ f z 1‖
  set b := ‖fderiv ℝ f z Complex.I‖
  have h1 : ‖dbar f z‖ ≤ (a + b) / 2 := norm_dbar_le_half f z
  have h2 : ‖dbar (fun x => conj (f x)) z‖ ≤ (a + b) / 2 := by
    refine (norm_dbar_le_half _ z).trans ?_
    rw [fderiv_conj_apply hf, fderiv_conj_apply hf, Complex.norm_conj, Complex.norm_conj]
  have h3 : ‖dbar Y z‖ ≤ LY := norm_dbar_le hYL z
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hYM
  have hfz : ‖f z * conj (f z)‖ = ‖f z‖ ^ 2 := by rw [norm_mul, Complex.norm_conj]; ring
  calc ‖f z * conj (f z) * dbar Y z + Y z * (f z * dbar (fun x => conj (f x)) z +
        conj (f z) * dbar f z)‖
      ≤ ‖f z‖ ^ 2 * LY + M * (‖f z‖ * (a + b)) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, hfz]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
        · rw [norm_mul]
          refine mul_le_mul hYM ?_ (norm_nonneg _) hM0
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_conj]
          nlinarith [norm_nonneg (f z)]
    _ = _ := by ring

end PolyaNeumann
