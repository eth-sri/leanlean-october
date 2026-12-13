module

public import RequestProject.ReconVanish
public import RequestProject.NeumannSobolev

/-! Restrictions of whole-plane weak H¹ functions lie in the trial space.
There is no mollification across the boundary of Ω here: all data are global. -/

@[expose] public section
noncomputable section
namespace PolyaNeumann
open MeasureTheory Set Filter Topology

variable {Ω : Set ℂ} {w : ℂ → ℂ} {g : Fin 2 → ℂ → ℂ}

private lemma diff_smooth (hw : MemLp w 2 volume) (hg : IsWeakGradOn univ w g)
    (b : ContDiffBump (0 : ℂ)) (i : Fin 2) :
    dirD (mollify (b.normed volume) w) (coordDir i) = mollify (b.normed volume) (g i) := by
  rw [dirD_mollify b.contDiff_normed b.hasCompactSupport_normed (hw.locallyIntegrable one_le_two)]
  funext x
  have hi := hg _ (testFunction_reflBump b x (subset_univ _)) i
  let F := b.normed volume
  change (∫ z, w z * dirD (reflK F x) (coordDir i) z) = -∫ z, g i z * reflK F x z at hi
  rw [dirD_reflK (g := F) b.contDiff_normed] at hi
  simp only [Pi.neg_apply, mul_neg, integral_neg,neg_inj] at hi
  simpa only [mollify_eq_flip,Complex.real_smul,reflK,F,mul_comm] using hi

lemma globalJet (hb : Bornology.IsBounded Ω) (ho : MeasurableSet Ω)
    (hw : MemLp w 2 volume) (hg : ∀ i, MemLp (g i) 2 volume) (hd : IsWeakGradOn univ w g) :
    (WithLp.toLp 2 (Fin.cons ((hw.restrict Ω).toLp _) (fun i => ((hg i).restrict Ω).toLp _)) : H1Jet Ω)
      ∈ NeumannH1 Ω := by
  let M (y : ℂ → ℂ) (n : ℕ) := mollify ((stdBump n).normed volume) y
  have h (n) : ContDiff ℝ (⊤ : ℕ∞) (M w n) :=
    HasCompactSupport.contDiff_convolution_left _ (stdBump n).hasCompactSupport_normed
      (stdBump n).contDiff_normed (hw.locallyIntegrable one_le_two)
  choose f hf using fun n => smooth_cut hb (h n)
  have ha {y : ℂ → ℂ} (hy : MemLp y 2 volume) {v : ℕ → ℂ → ℂ}
      (hv : ∀ n, MemLp (v n) 2 (volume.restrict Ω)) (he : ∀ n z, z ∈ Ω → v n z = M y n z) :
      Tendsto (fun n => (hv n).toLp _) atTop (𝓝 ((hy.restrict Ω).toLp _)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hv y _).2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_mollify_L2 tendsto_stdBump_rOut hy) (fun _ => zero_le) (fun n => ?_)
    refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self)
    filter_upwards [ae_restrict_mem ho] with z hz using congrArg (· - y z) (he n z hz)
  have ht : Tendsto (fun n => WithLp.ofLp (smoothJet Ω (f n))) atTop
      (𝓝 (Fin.cons ((hw.restrict Ω).toLp _) (fun i => ((hg i).restrict Ω).toLp _))) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    induction i using Fin.cases with
    | zero =>
      exact ha hw (fun n => smoothTraceTests_memLp Ω (f n))
        (fun n _ hz => (hf n _ (subset_closure hz)).eq_of_nhds)
    | succ i =>
      refine ha (hg i) (fun n => smoothTraceTests_memLp_deriv Ω (f n) i) (fun n z hz => ?_)
      rw [(hf n z (subset_closure hz)).fderiv_eq]
      exact congrFun (diff_smooth hw hd (stdBump n) i) z
  exact mem_closure_of_tendsto (((PiLp.continuous_toLp 2 (fun _ : Fin 3 => L2 Ω)).tendsto _).comp ht)
    (Eventually.of_forall fun n => show smoothJet Ω (f n) ∈ (smoothJet Ω).range from ⟨_,rfl⟩)

end PolyaNeumann
end
