module
public import RequestProject.BoundaryCompact
public import RequestProject.ReconDensity
public import RequestProject.ReconChordArc
public import RequestProject.NeumannH1FirstOrderGreen
@[expose] public section
noncomputable section
namespace PolyaNeumann
open MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate InnerProductSpace Interval

local notation "L" => (2 * π)
local notation "r" => (Real.sqrt 2 : ℂ)
local notation "J" => Icc (0 : ℝ) L
local notation "Op" => (Ell2 →L[ℂ] Ell2)
local notation "σ" => volume.restrict (Ioc (0 : ℝ) L)

variable {Ω : Set ℂ} {γ : ℝ → ℂ}

/-- Boundary densities can be tested against global test functions: transport
them by the measurable embedding given by the curve on a half-open period. -/
lemma boundary_separation (hγ : IsBoundaryParam Ω γ) {b : BoundaryL2}
    (h : ∀ φ : ℂ → ℂ, TestFunction univ φ →
      ∫ t in Ioc (0:ℝ) L, b t * (φ (γ t) * deriv γ t) = 0) : b = 0 := by
  obtain ⟨K, hK⟩ := hγ.lipschitz
  have hm := hK.continuous.measurable
  letI := (measurableSet_Ico (a := (0:ℝ)) (b := L)).standardBorel
  have he := (hm.comp measurable_subtype_coe).measurableEmbedding
    (show Function.Injective ((Ico (0:ℝ) L).domRestrict γ) from injOn_iff_injective.mp hγ.injOn)
  obtain ⟨G, hg, hG⟩ := he.exists_measurable_extend
    ((Lp.stronglyMeasurable b).measurable.mul (measurable_deriv γ) |>.comp measurable_subtype_coe)
    (fun _ => inferInstance)
  have ha : ∀ᵐ t ∂σ, G (γ t) = b t * deriv γ t := by
    have ht : ∀ᵐ t ∂σ, t ∈ Ico 0 L := by
      rw [← Measure.restrict_congr_set Ico_ae_eq_Ioc]; exact ae_restrict_mem measurableSet_Ico
    filter_upwards [ht] with t ht using congrFun hG ⟨t,ht⟩
  have hi : Integrable G (Measure.map γ σ) := by
    rw [integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable]
    have hD : IsDirDensity (deriv γ) := MemLp.of_bound (measurable_deriv γ).aestronglyMeasurable K
      (Eventually.of_forall (norm_deriv_le_of_lipschitzWith hK))
    exact ((Lp.memLp b).integrable_mul hD).congr (ha.mono fun x h => h.symm)
  have hz := isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hi.locallyIntegrable.locallyIntegrableOn _)
    (fun p hp hc _ => by
      rw [integral_map (f := fun x => p x • G x) hm.aemeasurable (hp.continuous.measurable.smul hg).aestronglyMeasurable,
        ← h (fun z => (p z : ℂ)) ⟨Complex.ofRealCLM.contDiff.comp hp,
          hc.comp_left Complex.ofReal_zero, subset_univ _⟩]
      apply integral_congr_ae
      filter_upwards [ha] with t ht
      rw [Complex.real_smul, ht]; ring)
  obtain ⟨c, hc, hs⟩ := hγ.speed
  apply Lp.ext
  filter_upwards [ae_of_ae_map hm.aemeasurable hz, ha, ae_restrict_of_ae hs,
    Lp.coeFn_zero ℂ 2 σ] with t hz ht heq h0
  rw [h0]
  exact (mul_eq_zero.mp (ht.symm.trans (hz trivial))).resolve_right
    (norm_pos_iff.mp (hc.trans_le heq))

private lemma lip_mollify {V : ℂ → ℂ} {K : NNReal} (hV : LipschitzWith K V)
    (ψ : ContDiffBump (0:ℂ)) : LipschitzWith K (mollify (ψ.normed volume) V) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, mollify_apply, mollify_apply, ← integral_sub
    (integrable_mollify_integrand ψ hV.continuous.locallyIntegrable x)
    (integrable_mollify_integrand ψ hV.continuous.locallyIntegrable y)]
  have hm : Integrable (fun t => ψ.normed volume t * (K * dist x y)) :=
    ψ.integrable_normed.mul_const _
  refine (norm_integral_le_of_norm_le hm (Eventually.of_forall fun t => ?_)).trans_eq ?_
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (ψ.nonneg_normed t), ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (by simpa using hV.dist_le_mul (x-t) (y-t)) (ψ.nonneg_normed t)
  rw [integral_mul_const, ψ.integral_normed, one_mul]

theorem lift_lip (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) {f : ℝ → ℂ} (hf : Lip f) (he : f L = f 0) :
    ∃ u, h1BoundaryTrace hb hL hγ u = hf.vec := by
  obtain ⟨V, ⟨K,hK⟩, hc, hV⟩ := exists_lipschitz_extension_of_trace hb hL hγ hf.choose_spec he
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hK.continuous
  let F (n : ℕ) : smoothTraceTests := ⟨mollify ((stdBump n).normed volume) V,
    HasCompactSupport.contDiff_convolution_left _ (stdBump n).hasCompactSupport_normed
      (stdBump n).contDiff_normed hK.continuous.locallyIntegrable,
    HasCompactSupport.convolution _ (stdBump n).hasCompactSupport_normed hc, subset_univ _⟩
  have hFb (n) (z : ℂ) : ‖F n z‖ ≤ B := by
    change ‖mollify _ _ _‖ ≤ _
    rw [mollify_apply]
    refine (norm_integral_le_of_norm_le ((stdBump n).integrable_normed.mul_const B)
      (Eventually.of_forall fun t => ?_)).trans_eq ?_
    · rw [norm_smul, Real.norm_of_nonneg ((stdBump n).nonneg_normed t)]
      exact mul_le_mul_of_nonneg_left (hB _) ((stdBump n).nonneg_normed t)
    rw [integral_mul_const, ContDiffBump.integral_normed, one_mul]
  have hnorm (n) : ‖smoothTraceH1 Ω (F n)‖ ≤ Real.sqrt (∫ _ in Ω, (B^2 + 2 * K^2 : ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    rw [norm_sq_smoothTraceH1]
    have hg := fun i => (smoothTraceTests_memLp_deriv Ω (F n) i).integrable_norm_pow (by decide : 2 ≠ 0)
    have h0 := (smoothTraceTests_memLp Ω (F n)).integrable_norm_pow (by decide : 2 ≠ 0)
    erw [← integral_add h0 (hg 0 |>.add (hg 1))]
    refine integral_mono (h0.add ((hg 0).add (hg 1))) (integrableOn_const hb.measure_lt_top.ne) (fun z => ?_)
    have h (i) : ‖fderiv ℝ (F n : ℂ → ℂ) z (coordDir i)‖ ≤ K := by
      simpa only [norm_coordDir, mul_one] using (fderiv ℝ (F n : ℂ → ℂ) z).le_of_opNorm_le
        (norm_fderiv_le_of_lipschitz ℝ (lip_mollify hK (stdBump n))) (coordDir i)
    dsimp only [Pi.add_apply]; rw [two_mul]; gcongr; exact hFb _ _; exact h 0; exact h 1
  obtain ⟨φ, hφ, u, -, -, ht⟩ := compact_h1_trace hb hL hγ _ hnorm
  refine ⟨u, tendsto_nhds_unique ht ?_⟩
  simp_rw [h1BoundaryTrace_smooth]
  refine boundary_dominated (fun n => smoothTraceBoundary_memLp hγ (F (φ n))) hf.mem
    (fun n t _ => hFb _ _) (fun t ht => ?_)
  rw [← hV t ht]
  exact (ContDiffBump.convolution_tendsto_right (g := fun _ => V) (μ := volume)
    tendsto_stdBump_rOut (Eventually.of_forall fun _ => hK.continuous.aestronglyMeasurable)
    ((hK.continuous.tendsto (γ t)).comp tendsto_snd) tendsto_const_nhds).comp hφ.tendsto_atTop

end PolyaNeumann
end
