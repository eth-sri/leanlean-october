module
public import RequestProject.TraceH1
public import RequestProject.LipschitzCover

/-!
# Compactness by inward averages

In each patch compare a smooth function with an average of small
translations. The L² error is uniformly small by integrating on segments.
For weakly null sequences each fixed average tends to zero pointwise.
-/
@[expose] public section
noncomputable section
namespace PolyaNeumann
open MeasureTheory Filter Set Metric Topology
open scoped InnerProductSpace

variable {W Ω : Set ℂ}

private lemma average_est {A : Type} [MeasureSpace A] [MetricSpace A] [ProperSpace A]
    [BorelSpace A] [IsLocallyFiniteMeasure (volume : Measure A)] {B : Set A}
    (hW : Bornology.IsBounded W) (hb : Bornology.IsBounded B) (hm : MeasurableSet B)
    {F : ℂ → A → ℂ} (hc : Continuous (Function.uncurry F)) {C : ℝ}
    (hh : ∀ z ∈ B, ∫ x in W, ‖F x z‖^2 ≤ C) :
    ∫ x in W, ‖∫ z in B, F x z‖^2 ≤ volume.real B ^ 2 * C := by
  letI : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hi : Integrable (fun p : ℂ × A => ‖F p.1 p.2‖^2)
      ((volume.restrict W).prod (volume.restrict B)) := by
    rw [Measure.prod_restrict]
    exact ((hc.norm.pow 2).continuousOn.integrableOn_compact
      (hW.isCompact_closure.prod hb.isCompact_closure)).mono_set (prod_mono subset_closure subset_closure)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
    (hi.integral_prod_left.const_mul (volume.real B)) (Eventually.of_forall fun x => ?_)).trans ?_
  · have hm := (memLp_continuousOn_compact (μ := volume) hb.isCompact_closure
      (hc.comp (continuous_const.prodMk continuous_id : Continuous fun z : A => (x,z)))).mono_measure
        (Measure.restrict_mono subset_closure le_rfl)
    simpa only [measureReal_restrict_apply_univ] using! norm_integral_sq_le hm
  dsimp only
  rw [integral_const_mul,integral_integral_swap hi,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  simpa only [setIntegral_const,smul_eq_mul] using! setIntegral_mono_on hi.integral_prod_right
    (integrableOn_const (C := C) hb.measure_lt_top.ne) hm hh

private lemma shift_est (hb : Bornology.IsBounded Ω) (hW : W ⊆ Ω)
    {z : ℂ} {ε : ℝ} (hz : ‖z‖ ≤ ε) (hs : ∀ x ∈ W, ∀ t ∈ Icc (0:ℝ) 1, x + t • z ∈ Ω)
    (f : smoothTraceTests) : ∫ x in W, ‖f x - f (x+z)‖^2 ≤ 2*ε^2*‖smoothTraceH1 Ω f‖^2 := by
  let F (x : ℂ) (t : ℝ) := fderiv ℝ (f : ℂ → ℂ) (x+t • z) z
  have hd := f.property.1.continuous_fderiv (by simp)
  have hc : Continuous (Function.uncurry F) := by unfold F Function.uncurry; fun_prop
  have he (x) : ‖f x - f (x+z)‖ = ‖∫ t in Icc (0:ℝ) 1, F x t‖ := by
    have h (t : ℝ) : HasDerivAt (fun t : ℝ => f (x+t • z)) (F x t) t := by
      have h : HasDerivAt (fun t : ℝ => x+t • z) z t := by
        simpa using ((hasDerivAt_id' t).smul_const z).const_add x
      exact (f.property.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
        ((show Continuous (F x) by unfold F; fun_prop).intervalIntegrable _ _)]
    simp [norm_sub_rev]
  simp_rw [he]
  have hdiff (x) : ‖fderiv ℝ (f : ℂ → ℂ) x z‖^2 ≤ 2*ε^2*gradSq f x := by
    let D := fderiv ℝ (f : ℂ → ℂ) x
    have e : D z = z.re • D 1 + z.im • D Complex.I := by
      rw [← map_smul,← map_smul,← map_add,Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
    change ‖D z‖^2 ≤ _
    rw [e,gradSq]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    simp only [norm_smul, Real.norm_eq_abs]
    have h : 0 ≤ ε := (norm_nonneg _).trans hz
    refine le_trans (pow_le_pow_left₀ (by positivity) (add_le_add
      (mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm z).trans hz) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right ((Complex.abs_im_le_norm z).trans hz) (norm_nonneg _))) 2) ?_
    unfold D; nlinarith [sq_nonneg (ε * (‖fderiv ℝ (f : ℂ → ℂ) x 1‖ - ‖fderiv ℝ (f : ℂ → ℂ) x Complex.I‖))]
  have hi : IntegrableOn (gradSq f) Ω := ((show Continuous (gradSq f) by unfold gradSq; fun_prop).continuousOn.integrableOn_compact
    hb.isCompact_closure).mono_set subset_closure
  suffices h : ∀ t ∈ Icc (0:ℝ) 1, ∫ x in W, ‖F x t‖^2 ≤ 2*ε^2*‖smoothTraceH1 Ω f‖^2 by
    simpa [Real.volume_real_Icc] using average_est (hb.subset hW) (isBounded_Icc 0 1) measurableSet_Icc hc h
  intro t ht
  rw [← (measurePreserving_add_right volume (t • z)).setIntegral_image_emb
    (MeasurableEquiv.addRight _).measurableEmbedding (fun x => ‖fderiv ℝ (f : ℂ → ℂ) x z‖^2)]
  have hm : (fun x => x + t • z) '' W ⊆ Ω := image_subset_iff.mpr fun x hx => hs _ hx _ ht
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    ((hi.mono_set hm).const_mul _) (Eventually.of_forall hdiff)).trans ?_
  rw [integral_const_mul,norm_sq_smoothTraceH1]
  exact mul_le_mul_of_nonneg_left ((setIntegral_mono_set hi (Eventually.of_forall fun x =>
    add_nonneg (sq_nonneg _) (sq_nonneg _)) hm.eventuallyLE).trans (le_add_of_nonneg_left
      (integral_nonneg fun _ => sq_nonneg _))) (by positivity)

variable {f : ℕ → smoothTraceTests} {M : ℝ}
  (hb : Bornology.IsBounded Ω) (hΩ : IsOpen Ω)
  (hf : ∀ n, ‖smoothTraceH1 Ω (f n)‖ ≤ M)
  (hw : ∀ v, Tendsto (fun n => ⟪v, h1Value Ω (smoothTraceH1 Ω (f n))⟫_ℂ) atTop (𝓝 0))

include hb hf hw in
private lemma patch (ho : MeasurableSet W) (hs : W ⊆ Ω)
    (hh : ∀ ε > 0, ∃ B : Set ℂ, IsOpen B ∧ B.Nonempty ∧ B ⊆ ball 0 ε ∧
      ∀ z ∈ B, ∀ x ∈ W, ∀ t ∈ Icc (0:ℝ) 1, x + t • z ∈ Ω) :
    Tendsto (fun n => ∫ x in W, ‖f n x‖^2) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hδ : ∀ᶠ x in 𝓝[>] (0:ℝ), 4*x^2*M^2 < ε :=
    ((show Continuous fun x : ℝ => 4*x^2*M^2 by fun_prop).continuousWithinAt).eventually
      (gt_mem_nhds (by simpa))
  obtain ⟨δ,h0,h1⟩ := (eventually_mem_nhdsWithin.and hδ).exists
  obtain ⟨B,hB,hn,hd,ht⟩ := hh δ h0
  have hbB := (isBounded_ball (x := (0:ℂ)) (r := δ)).subset hd
  have hm : 0 < volume.real B := ENNReal.toReal_pos (hB.measure_pos volume hn).ne' hbB.measure_lt_top.ne
  have hbW := hb.subset hs
  letI : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  letI : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr hbW.measure_lt_top.ne
  let g (k : ℕ) (x : ℂ) := ∫ z in B, f k (x+z)
  let S (x : ℂ) := (fun z => x + z) '' B
  have hS (x) : MeasurableSet (S x) := (MeasurableEquiv.addLeft x).measurableEmbedding.measurableSet_image' hB.measurableSet
  let v x : L2 Ω := indicatorConstLp 2 (hS x) (measure_ne_top _ _) 1
  have hv x : ‖v x‖ ≤ Real.sqrt (volume.real Ω) := by
    rw [Real.sqrt_eq_rpow]
    refine norm_indicatorConstLp_le.trans ?_
    rw [norm_one,one_mul,ENNReal.toReal_ofNat]
    exact Real.rpow_le_rpow measureReal_nonneg (by simpa using
      (measureReal_mono (μ := volume.restrict Ω) (subset_univ (S x)))) (by positivity)
  have hg (k x) (hx : x ∈ W) : g k x = ⟪v x,h1Value Ω (smoothTraceH1 Ω (f k))⟫_ℂ := by
    have hsub : S x ⊆ Ω := image_subset_iff.mpr fun z hz => by
      simpa using ht z hz x hx 1 (right_mem_Icc.mpr zero_le_one)
    unfold v g
    rw [L2.inner_indicatorConstLp_one,Measure.restrict_restrict (hS x),inter_eq_left.mpr hsub,
      h1Value_smoothTraceH1,← (measurePreserving_add_left volume x).setIntegral_image_emb
        (MeasurableEquiv.addLeft _).measurableEmbedding (f k : ℂ → ℂ)]
    exact integral_congr_ae ((smoothTraceTests_memLp Ω (f k)).coeFn_toLp.symm.filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl)))
  let D := Real.sqrt (volume.real Ω) * M
  have hmG (k) : MemLp (g k) 2 (volume.restrict W) := by
    have hc : Continuous fun p : ℂ × ℂ => f k (p.1+p.2) := (f k).property.1.continuous.comp (by fun_prop)
    refine MemLp.of_bound hc.aestronglyMeasurable.integral_prod_right' D ?_
    filter_upwards [ae_restrict_mem ho] with x hx
    rw [hg k x hx]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hv _) ((h1_component_le _).1.trans (hf _))
      (norm_nonneg _) (by positivity))
  have hg0 : Tendsto (fun n => ∫ x in W, ‖g n x‖^2) atTop (𝓝 0) := by
    rw [show (0:ℝ) = ∫ _ in W, (0:ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ => D^2)
      (fun k => ((hmG k).integrable_norm_pow (by decide : 2 ≠ 0)).aestronglyMeasurable)
      (integrable_const _) (fun k => ?_) ?_
    · filter_upwards [ae_restrict_mem ho] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _),hg k x hx]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans
        (mul_le_mul (hv _) ((h1_component_le _).1.trans (hf _)) (norm_nonneg _) (by positivity))) _
    filter_upwards [ae_restrict_mem ho] with x hx
    simp only [fun k => hg k x hx]
    simpa using (hw (v x)).norm.pow 2
  filter_upwards [hg0.eventually (gt_mem_nhds (show 0 < volume.real B^2 * (ε - 4*δ^2*M^2) / 2
    from by have := sub_pos.mpr h1; positivity))] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  have hi := average_est hbW hbB hB.measurableSet (F := fun x z => f n x - f n (x+z)) (by
    have := (f n).property.1.continuous; unfold Function.uncurry; fun_prop)
    (fun z hz => (shift_est hb hs (ε := δ) (by simpa [mem_ball] using (mem_ball.mp (hd hz)).le)
      (ht z hz) (f n)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hf n) 2) (by positivity)))
  have heq (x) : (∫ z in B, f n x - f n (x+z)) = volume.real B • f n x - g n x := by
    have hc : Continuous fun z => f n (x+z) := (f n).property.1.continuous.comp (by fun_prop)
    rw [integral_sub (integrableOn_const (C := f n x) (μ := volume) hbB.measure_lt_top.ne)
      ((hc.continuousOn.integrableOn_compact (μ := volume) hbB.isCompact_closure).mono_set subset_closure),setIntegral_const]
  simp_rw [heq] at hi
  have hfn := smoothTraceTests_memLp W (f n)
  rw [← norm_sq_toLp_eq_integral hfn]
  rw [← norm_sq_toLp_eq_integral (hmG n)] at hn
  erw [← norm_sq_toLp_eq_integral ((hfn.const_smul (volume.real B)).sub (hmG n)),
    MemLp.toLp_sub (hfn.const_smul (volume.real B)) (hmG n), MemLp.toLp_const_smul (volume.real B) hfn] at hi
  refine lt_of_mul_lt_mul_left ?_ (sq_nonneg (volume.real B))
  let X := volume.real B • hfn.toLp _
  let Y := (hmG n).toLp _
  have hl : ‖X‖^2 ≤ 2*(‖X-Y‖^2 + ‖Y‖^2) := by
    nlinarith [norm_le_norm_sub_add X Y,sq_nonneg (‖X-Y‖-‖Y‖),norm_nonneg X]
  unfold X Y at hl
  rw [norm_smul,Real.norm_of_nonneg hm.le,mul_pow] at hl
  linarith only [hl,hi,hn]

include hb hf hw in
private lemma strong_smooth (hL : IsLipschitzDomain Ω) :
    Tendsto (fun n => h1Value Ω (smoothTraceH1 Ω (f n))) atTop (𝓝 0) := by
  classical
  choose! V hv ho hs using sector hL
  obtain ⟨s,hS,hc⟩ := hb.isCompact_closure.elim_nhds_subcover V hv
  have hm p hp := ho p (hS p hp) |>.measurableSet
  let G n x := ‖f n x‖^2
  have hsum : Tendsto (fun n => ∑ p ∈ s, ∫ x in Ω, (V p).indicator (G n) x) atTop (𝓝 0) := by
    rw [show (0:ℝ) = ∑ _ ∈ s, (0:ℝ) by simp]
    apply tendsto_finsetSum
    intro p hp
    simp only [setIntegral_indicator (hm p hp),inter_comm Ω]
    exact patch hb hf hw ((hm p hp).inter hL.1.1.measurableSet) inter_subset_right (hs p (hS p hp))
  have ht : Tendsto (fun n => ∫ x in Ω, G n x) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) (fun n => ?_) hsum
    have hi : IntegrableOn (G n) Ω := (smoothTraceTests_memLp Ω (f n)).integrable_norm_pow (by decide : 2 ≠ 0)
    have h p hp := hi.indicator (hm p hp)
    rw [← integral_finsetSum s h]
    refine integral_mono_ae hi (integrable_finsetSum _ h) ?_
    filter_upwards [ae_restrict_mem hL.1.1.measurableSet] with x hx
    obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp (hc (subset_closure hx))
    exact (indicator_of_mem hx (G n)).symm.le.trans (Finset.single_le_sum
      (fun i _ => indicator_nonneg (fun x _ => sq_nonneg _) _) hp)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [h1Value_smoothTraceH1,← norm_sq_toLp_eq_integral (smoothTraceTests_memLp Ω _),
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero,G] using ht.sqrt

/- Weak convergence in the graph norm implies strong convergence of values. -/
include hb in
theorem rellich (hL : IsLipschitzDomain Ω) {x : ℕ → NeumannH1 Ω} {u} (hx : ∀ n, ‖x n‖ ≤ M)
    (hu : ∀ v, Tendsto (fun n => ⟪v,x n⟫_ℂ) atTop (𝓝 ⟪v,u⟫_ℂ)) :
    Tendsto (fun n => h1Value Ω (x n)) atTop (𝓝 (h1Value Ω u)) := by
  choose f hf using fun n : ℕ => (dense_smooth Ω).exists_dist_lt (x n - u)
    (by positivity : (0:ℝ) < 1 / (n+1))
  let y n := smoothTraceH1 Ω (f n)
  have ht : Tendsto (fun n => y n - (x n-u)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [← dist_eq_norm,dist_comm]; exact (hf n).le
  have hy (n) : ‖smoothTraceH1 Ω (f n)‖ ≤ 1 + (M + ‖u‖) := by
    refine (norm_le_norm_sub_add _ (x n-u)).trans (add_le_add ?_
      ((norm_sub_le _ _).trans (add_le_add (hx n) le_rfl)))
    rw [← dist_eq_norm,dist_comm]; exact (hf n).le.trans ((one_div_le_one_div_of_le (by norm_num)
      (show (1:ℝ) ≤ n+1 by simp)).trans (by norm_num))
  have hl (v) : Tendsto (fun n => ⟪v,h1Value Ω (smoothTraceH1 Ω (f n))⟫_ℂ) atTop (𝓝 0) := by
    let w := ContinuousLinearMap.adjoint (h1Value Ω) v
    simpa only [inner_sub_right,w,ContinuousLinearMap.adjoint_inner_left,y,inner_zero_right,
      sub_add_cancel, sub_self, zero_add] using
      ((tendsto_const_nhds (x := w)).inner (𝕜 := ℂ) ht).add ((hu w).sub_const ⟪w,u⟫_ℂ)
  rw [tendsto_iff_norm_sub_tendsto_zero,← tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Function.comp_def,y,map_sub,map_zero,sub_sub_cancel,sub_zero] using
    (strong_smooth hb hy hl hL).sub (((h1Value Ω).continuous.tendsto _).comp ht)

lemma weak_norm_one {x : ℕ → NeumannH1 Ω} {u} (hx : ∀ n, ‖x n‖ ≤ 1)
    (hu : ∀ v, Tendsto (fun n => ⟪v,x n⟫_ℂ) atTop (𝓝 ⟪v,u⟫_ℂ)) : ‖u‖ ≤ 1 := by
  have h := le_of_tendsto (hu u).norm (Eventually.of_forall fun n =>
    (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hx n)))
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at h
  nlinarith

theorem h1Value_isCompactOperator {Ω : Set ℂ} (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) : IsCompactOperator (h1Value Ω) := by
  refine (isCompactOperator_iff_image_closedBall_subset_compact (h1Value Ω).toLinearMap one_pos).mpr
    ⟨_, isCompact_iff_isSeqCompact.mpr ?_, subset_rfl⟩
  intro v hv
  choose x hx he using hv
  simp only [mem_closedBall,dist_zero_right] at hx
  obtain ⟨φ,hφ,u,hu⟩ := exists_weak_subseq x 1 hx
  refine ⟨h1Value Ω u,⟨u,?_,rfl⟩,φ,hφ,?_⟩
  · rw [mem_closedBall,dist_zero_right]; exact weak_norm_one (fun n => hx _) hu
  simpa only [Function.comp_def,← he, ContinuousLinearMap.coe_coe] using
    (rellich hb hL (fun n => hx _) hu)

end PolyaNeumann
end
