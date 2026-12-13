/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import DOZZ.GFFStructure.PoissonFormula
public import DOZZ.GFFStructure.GaussianIntegration
/-! # Harmonic Poisson limits on the original realization -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set Metric
open scoped Topology ENNReal NNReal InnerProductSpace
namespace DOZZ.Proofs

/-- The exact harmonic covariance makes the original Poisson family continuous in L²
throughout the open disk. -/
theorem continuous_poisson_gaussian_toLp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (c : ℂ) (R ρ : ℝ) (hρ : 0 < ρ)
    (H : {z : ℂ // z ∈ ball c ρ} → Ω → ℝ)
    (hmem : ∀ z, MemLp (H z) 2 P) (hmean : ∀ z, (∫ ω, H z ω ∂P) = 0)
    (hcov : ∀ z w, covariance (H z) (H w) P = Real.log R + Real.log ρ -
      Real.log ‖(ρ : ℂ) ^ 2 - (z.1 - c) * star (w.1 - c)‖) :
    Continuous (fun z => (hmem z).toLp (H z)) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  have hz := poissonNumerator_pos c z.1 ρ hρ z.2
  have hn : ContinuousAt (fun w : {z : ℂ // z ∈ ball c ρ} =>
      1 + ρ ^ 2 * ‖w.1 - z.1‖ ^ 2 / ((ρ ^ 2 - ‖w.1 - c‖ ^ 2) * (ρ ^ 2 - ‖z.1 - c‖ ^ 2))) z :=
    continuousAt_const.add (ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero hz.ne' hz.ne'))
  have hlim : Tendsto (fun w : {z : ℂ // z ∈ ball c ρ} =>
      Real.log (1 + ρ ^ 2 * ‖w.1 - z.1‖ ^ 2 / ((ρ ^ 2 - ‖w.1 - c‖ ^ 2) * (ρ ^ 2 - ‖z.1 - c‖ ^ 2))))
      (𝓝 z) (𝓝 0) := by
    simpa [Real.log_one] using (hn.log (by simp)).tendsto
  have hsq : ∀ w, ‖(hmem w).toLp (H w) - (hmem z).toLp (H z)‖ ^ 2 =
      variance (fun ω => H w ω - H z ω) P := fun w => by
    let D := (hmem w).toLp (H w) - (hmem z).toLp (H z)
    have hae : D =ᵐ[P] fun ω => H w ω - H z ω := by
      filter_upwards [Lp.coeFn_sub ((hmem w).toLp (H w)) ((hmem z).toLp (H z)),
        (hmem w).coeFn_toLp, (hmem z).coeFn_toLp] with ω hD hw hz'
      rw [hD, Pi.sub_apply, hw, hz']
    have hzero : (∫ ω, D ω ∂P) = 0 := by
      rw [integral_congr_ae hae, integral_sub ((hmem w).integrable (by norm_num))
        ((hmem z).integrable (by norm_num)), hmean, hmean, sub_self]
    have hcovD := covariance_L2_eq D D
    rw [hzero, zero_mul, sub_zero, real_inner_self_eq_norm_sq] at hcovD
    have hsubm : MemLp (fun ω => H w ω - H z ω) 2 P := (hmem w).sub (hmem z)
    rw [← covariance_self hsubm.aestronglyMeasurable.aemeasurable,
      ← covariance_congr_ae hae hae]
    exact hcovD.symm
  have hs : Tendsto (fun w => ‖(hmem w).toLp (H w) - (hmem z).toLp (H z)‖ ^ 2) (𝓝 z) (𝓝 0) := by
    simp_rw [hsq, poisson_gaussian_increment_variance P c R ρ hρ H hmem hcov]; exact hlim
  exact tendsto_iff_norm_sub_tendsto_zero.2 <| by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hs

/-- The Poisson kernel is continuous on a boundary circle containing its pole strictly inside. -/
theorem continuousOn_poissonKernel_sphere (c z : ℂ) (b : ℝ) (_hb : 0 < b)
    (hz : z ∈ ball c b) : ContinuousOn (poissonKernel c z) (sphere c b) := by
  rw [show poissonKernel c z = fun v : ℂ =>
    (‖v - c‖ ^ 2 - ‖z - c‖ ^ 2) / ‖(v - c) - (z - c)‖ ^ 2 from funext (poissonKernel_def c z)]
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun v hv =>
    pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 fun h => ?_))
  have hcz : v = z := sub_left_injective h
  subst v; exact (mem_ball_iff_norm.1 hz).ne (mem_sphere_iff_norm.1 hv)

/-- Circle averages of L²-valued maps have the literal samplewise representatives. -/
theorem circleAverage_L2_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (c : ℂ) (b : ℝ) (hb : 0 ≤ b)
    (F : ℂ → Lp ℝ 2 P) (hF : CircleIntegrable F c b)
    (f : ℂ → Ω → ℝ) (hf : Measurable (Function.uncurry f))
    (heq : ∀ v ∈ sphere c b, (⇑(F v)) =ᵐ[P] f v) :
    (⇑(Real.circleAverage F c b)) =ᵐ[P] fun ω => Real.circleAverage (fun v => f v ω) c b := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  have hI : Integrable (fun θ => F (circleMap c b θ)) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).1 hF
  have hm : Measurable (fun p : ℝ × Ω => f (circleMap c b p.1) p.2) :=
    hf.comp (((measurable_circleMap c b).comp measurable_fst).prodMk measurable_snd)
  have hraw := L2_integral_ae_eq_integral μ _ hI (fun θ ω => f (circleMap c b θ) ω)
    hm.aestronglyMeasurable fun θ => heq _ (circleMap_mem_sphere c hb θ)
  rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  filter_upwards [Lp.coeFn_smul (2 * Real.pi)⁻¹ (∫ θ, F (circleMap c b θ) ∂μ), hraw] with ω hs hr
  rw [hs, Pi.smul_apply, smul_eq_mul, hr, Real.circleAverage_def,
    intervalIntegral.integral_of_le Real.two_pi_pos.le, smul_eq_mul]

/-- A continuous radial clamp into a closed disk; it fixes every point of that disk. -/
noncomputable def poissonDiskClamp (c : ℂ) (d : ℝ) (z : ℂ) : ℂ :=
  c + (d / max d ‖z - c‖) • (z - c)

/-- Positive-radius radial clamps are continuous everywhere. -/
theorem continuous_poissonDiskClamp (c : ℂ) (d : ℝ) (hd : 0 < d) :
    Continuous (poissonDiskClamp c d) :=
  continuous_const.add <| Continuous.smul
    (continuous_const.div (continuous_const.max (continuous_id.sub continuous_const).norm)
      fun _ => (hd.trans_le (le_max_left _ _)).ne') (by fun_prop)

/-- The radial clamp takes values in its stated closed disk. -/
theorem poissonDiskClamp_mem_closedBall (c z : ℂ) (d : ℝ) (hd : 0 < d) :
    poissonDiskClamp c d z ∈ closedBall c d := by
  rw [mem_closedBall_iff_norm, poissonDiskClamp, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos (div_pos hd (hd.trans_le (le_max_left _ _))),
    div_mul_eq_mul_div, div_le_iff₀ (hd.trans_le (le_max_left _ _))]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hd.le

/-- The clamp agrees exactly with the identity on its closed target disk. -/
theorem poissonDiskClamp_eq_self (c z : ℂ) (d : ℝ) (hd : 0 < d) (hz : ‖z - c‖ ≤ d) :
    poissonDiskClamp c d z = z := by
  rw [poissonDiskClamp, max_eq_left hz, div_self hd.ne', one_smul, add_sub_cancel]

/-- Every open disk has a positive-radius concentric exhaustion with a larger smoothing disk. -/
theorem exists_poisson_inner_disk_exhaustion (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ d b : ℕ → ℝ, (∀ j, 0 < d j ∧ d j < b j ∧ b j < ρ) ∧
      (∀ r : ℝ, r < ρ → ∃ j, r < d j) := by
  let d (j : ℕ) := ρ - ρ / (j + 2)
  let b (j : ℕ) := (d j + ρ) / 2
  have hlim : Tendsto d atTop (𝓝 ρ) := by
    have hr : Tendsto (fun j : ℕ => ρ / ((j : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    simpa only [d, sub_zero] using tendsto_const_nhds.sub hr
  refine ⟨d, b, fun j => ?_, fun r hr => (hlim.eventually (Ioi_mem_nhds hr)).exists⟩
  have hq : ρ / ((j : ℝ) + 2) < ρ := div_lt_self hρ (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hp : 0 < ρ / ((j : ℝ) + 2) := div_pos hρ (by positivity)
  dsimp only [d, b]; exact ⟨by linarith, by linarith, by linarith⟩

/-- The literal exterior collars admit a jointly measurable smooth harmonic Gaussian limit with
exactly the harmonic covariance formula of `DOZZ.exists_exteriorPinned_markov_uniform`, on the
original given probability space. -/
theorem exists_exteriorPinned_harmonic_poisson_family
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε δ : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε)
    (hεδ : ε < δ) (hpin : ‖c‖ + ρ + δ ≤ R) :
    ∃ V : Ω → ℂ → ℝ, Measurable (fun p : Ω × ℂ => V p.1 p.2) ∧
      (∀ᵐ ω ∂P, InnerProductSpace.HarmonicOnNhd (V ω) (ball c ρ) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (V ω) (ball c ρ)) ∧
      IsGaussianProcess (fun z : {z : ℂ // z ∈ ball c ρ} => fun ω => V ω z.1) P ∧
      (∀ z (hz : z ∈ ball c ρ), MemLp (fun ω => V ω z) 2 P ∧ (∫ ω, V ω z ∂P) = 0 ∧
        Tendsto (fun k => eLpNorm (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
          (canonicalPoissonCollarTest c z ρ ε hρ hε hz k) - V ω z) 2 P) atTop (𝓝 0)) ∧
      (∀ z w, z ∈ ball c ρ → w ∈ ball c ρ →
        covariance (fun ω => V ω z) (fun ω => V ω w) P = Real.log R + Real.log ρ -
          Real.log ‖(ρ : ℂ) ^ 2 - (z - c) * star (w - c)‖) := by
  classical
  let _ := hX.1
  obtain ⟨H, hG, hH, hcov⟩ := exists_exteriorPinned_poisson_gaussian_family_closed
    P X Xc hX hc c R ρ ε δ hR hρ hε hεδ hpin
  have hmeas : ∀ z, Measurable (H z) := fun z => (hH z).1
  have hmem : ∀ z, MemLp (H z) 2 P := fun z => (hH z).2.1
  have hmean : ∀ z, (∫ ω, H z ω ∂P) = 0 := fun z => (hH z).2.2.1
  -- Build local smooth harmonic modification on any smaller disk `ball c b` (`0 < b < ρ`)
  let U : ℂ → Lp ℝ 2 P := fun v => if hv : v ∈ ball c ρ then (hmem ⟨v, hv⟩).toLp (H ⟨v, hv⟩) else 0
  have hUc : ContinuousOn U (ball c ρ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_poisson_gaussian_toLp P c R ρ hρ H hmem hmean hcov using 1
    funext v; change (if hv : v.1 ∈ ball c ρ then (hmem ⟨v.1, hv⟩).toLp (H ⟨v.1, hv⟩) else 0) = _
    simp only [dite_eq_left v.2]
  have hUin : ∀ z ∈ ball c ρ, ∀ w ∈ ball c ρ, inner ℝ (U z) (U w) =
      Real.log R + Real.log ρ - Real.log ‖(ρ : ℂ) ^ 2 - (z - c) * star (w - c)‖ := fun z hz w hw => by
    have he := covariance_L2_eq (U z) (U w)
    have hm : (∫ ω, U z ω ∂P) = 0 := by
      simp only [U, dite_eq_left hz]; rw [integral_congr_ae (hmem ⟨z, hz⟩).coeFn_toLp]; exact hmean ⟨z, hz⟩
    rw [hm, zero_mul, sub_zero] at he
    rw [← he]; simp only [U, dite_eq_left hz, dite_eq_left hw]
    rw [covariance_congr_ae (hmem ⟨z, hz⟩).coeFn_toLp (hmem ⟨w, hw⟩).coeFn_toLp]
    exact hcov ⟨z, hz⟩ ⟨w, hw⟩
  have hloc : ∀ (b : ℝ) (_hb : 0 < b) (hbρ : b < ρ),
      ∃ W : Ω → ℂ → ℝ, Measurable (fun p : Ω × ℂ => W p.1 p.2) ∧
        (∀ ω, InnerProductSpace.HarmonicOnNhd (W ω) (ball c b) ∧
          ContDiffOn ℝ (⊤ : ℕ∞) (W ω) (ball c b)) ∧
        (∀ z (hz : z ∈ ball c b), (fun ω => W ω z) =ᵐ[P] H ⟨z, ball_subset_ball hbρ.le hz⟩) := fun b hb hbρ => by
    let a := (b + ρ) / 2
    obtain ⟨Z, hZm, hZc, hZe⟩ := exists_continuous_poisson_gaussian_on_closedBall
      P c R ρ a hρ (by dsimp [a]; linarith) (by dsimp [a]; linarith) H hG hmeas hmem hmean hcov
    have hZj : Measurable (fun p : Ω × {z : ℂ // z ∈ closedBall c a} => Z p.2 p.1) :=
      (measurable_uncurry_of_continuous_of_measurable hZc hZm).comp measurable_swap
    let B (ω : Ω) (z : ℂ) := if hz : z ∈ closedBall c a then Z ⟨z, hz⟩ ω else 0
    have hBm : Measurable (fun p : Ω × ℂ => B p.1 p.2) := by
      let S : Set (Ω × ℂ) := {p | p.2 ∈ closedBall c a}
      exact Measurable.dite (f := fun p : S => Z ⟨p.1.2, p.2⟩ p.1.1)
        (hZj.comp (measurable_subtype_coe.fst.prodMk measurable_subtype_coe.snd.subtype_mk))
        measurable_const (isClosed_closedBall.measurableSet.preimage measurable_snd)
    have hBc : ∀ ω, ContinuousOn (B ω) (closedBall c a) := fun ω => by
      rw [continuousOn_iff_continuous_domRestrict]
      convert hZc ω using 1; funext z
      change (if hz : z.1 ∈ closedBall c a then Z ⟨z.1, hz⟩ ω else 0) = Z z ω; simp only [dite_eq_left z.2]
    let W (ω : Ω) (z : ℂ) := Real.circleAverage (poissonKernel c z • B ω) c b
    have hWm : Measurable (fun p : Ω × ℂ => W p.1 p.2) := by
      have hk : Measurable (fun p : (Ω × ℂ) × ℝ => poissonKernel c p.1.2 (circleMap c b p.2)) := by
        convert (by fun_prop : Measurable fun p : (Ω × ℂ) × ℝ =>
          (‖circleMap c b p.2 - c‖ ^ 2 - ‖p.1.2 - c‖ ^ 2) / ‖(circleMap c b p.2 - c) - (p.1.2 - c)‖ ^ 2) using 1
        funext p; exact poissonKernel_def _ _ _
      have hi := (hk.mul (hBm.comp (measurable_fst.fst.prodMk
        ((measurable_circleMap c b).comp measurable_snd)))).stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Ioc 0 (2 * Real.pi))) |>.measurable
      rw [show (fun p : Ω × ℂ => W p.1 p.2) = fun p => (2 * Real.pi)⁻¹ *
          ∫ θ, poissonKernel c p.2 (circleMap c b θ) * B p.1 (circleMap c b θ)
            ∂volume.restrict (Ioc 0 (2 * Real.pi)) from funext fun p => by
        rw [show W p.1 p.2 = Real.circleAverage (poissonKernel c p.2 • B p.1) c b from rfl,
          Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]; rfl]
      exact measurable_const.mul hi
    have hWh : ∀ ω, InnerProductSpace.HarmonicOnNhd (W ω) (ball c b) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (W ω) (ball c b) := fun ω => by
      have hBs : CircleIntegrable (B ω) c b :=
        ((hBc ω).mono (sphere_subset_closedBall.trans
          (closedBall_subset_closedBall (by dsimp [a]; linarith)))).circleIntegrable hb.le
      let g (u : ℂ) := B ω (u + c)
      have hg : CircleIntegrable g 0 b := by
        change IntervalIntegrable (fun θ => B ω (circleMap 0 b θ + c)) volume 0 (2 * Real.pi)
        simpa only [show ∀ θ, circleMap 0 b θ + c = circleMap c b θ from fun θ => by simp [circleMap]; ring]
          using (show IntervalIntegrable (fun θ => B ω (circleMap c b θ)) volume 0 (2 * Real.pi) from hBs)
      have hgC : CircleIntegrable (fun u : ℂ => (g u : ℂ)) 0 b := by
        simp only [CircleIntegrable, intervalIntegrable_iff] at hg ⊢
        exact Complex.ofRealCLM.integrable_comp hg
      let F (z : ℂ) := Real.circleAverage (fun u => herglotzRieszKernel 0 (z - c) u • (g u : ℂ)) 0 b
      have hnot : ∀ z ∈ ball c b, z - c ∉ sphere 0 |b| := fun z hz hs => by
        rw [abs_of_pos hb, mem_sphere_iff_norm, sub_zero] at hs
        exact (mem_ball_iff_norm.1 hz).ne hs
      have hFa : ∀ z ∈ ball c b, AnalyticAt ℂ F z := fun z hz =>
        (analyticOnNhd_circleAverage_herglotzRieszKernel_smul hgC (z - c) (hnot z hz)).comp
          (f := fun v : ℂ => v - c) (by fun_prop)
      have heN : ∀ z ∈ ball c b, (fun y => (F y).re) =ᶠ[𝓝 z] W ω := fun z hz =>
        Filter.Eventually.mono (isOpen_ball.mem_nhds hz) fun y hy => by
          dsimp only [F, W]
          rw [re_circleAverage_herglotzRieszKernel_smul hg (hnot y hy),
            ← Real.circleAverage_map_add_const (c := c) (f := poissonKernel c y • B ω)]
          refine Real.circleAverage_congr_sphere fun u _ => ?_
          change (herglotzRieszKernel 0 (y - c) u).re * g u = poissonKernel c y (u + c) * B ω (u + c)
          rw [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply, herglotzRieszKernel_add_const]
      exact ⟨fun z hz => (InnerProductSpace.harmonicAt_congr_nhds (heN z hz)).1 (hFa z hz).harmonicAt_re,
        fun z hz => ((Complex.reCLM.contDiff.comp_contDiffAt z
          ((hFa z hz).restrictScalars (𝕜 := ℝ)).contDiffAt).congr_of_eventuallyEq
            (heN z hz).symm).contDiffWithinAt⟩
    refine ⟨W, hWm, hWh, fun z hz => ?_⟩
    have hsp : sphere c b ⊆ ball c ρ := fun _ hv => mem_ball_iff_norm.2 ((mem_sphere_iff_norm.1 hv).trans_lt hbρ)
    have hci : CircleIntegrable (poissonKernel c z • U) c b :=
      ((continuousOn_poissonKernel_sphere c z b hb hz).smul (hUc.mono hsp)).circleIntegrable hb.le
    have hJw : ∀ w ∈ ball c ρ, inner ℝ (Real.circleAverage (poissonKernel c z • U) c b) (U w) =
        inner ℝ (U z) (U w) := fun w hw => by
      have hcomm := (innerSL ℝ (U w)).circleAverage_comp_comm hci
      change Real.circleAverage (fun v => inner ℝ (U w) ((poissonKernel c z • U) v)) c b =
        inner ℝ (U w) (Real.circleAverage (poissonKernel c z • U) c b) at hcomm
      rw [real_inner_comm, ← hcomm, Real.circleAverage_congr_sphere (f₂ := poissonKernel c z •
          fun v : ℂ => Real.log R + Real.log ρ - Real.log ‖(ρ : ℂ) ^ 2 - (v - c) * star (w - c)‖) fun v hv => by
        rw [abs_of_pos hb] at hv
        change inner ℝ (U w) (poissonKernel c z v • U v) = _
        rw [real_inner_smul_right, real_inner_comm, hUin v (hsp hv) w hw]; rfl]
      have hreg : InnerProductSpace.HarmonicOnNhd
          (fun v : ℂ => Real.log R + Real.log ρ - Real.log ‖(ρ : ℂ) ^ 2 - (v - c) * star (w - c)‖) (closedBall c b) :=
        ((InnerProductSpace.harmonicOnNhd_const (Real.log R + Real.log ρ)).sub
          (harmonicOnNhd_diskGreen_regular c w ρ hρ hw)).mono (closedBall_subset_closedBall hbρ.le)
      rw [hreg.circleAverage_poissonKernel_smul hz, hUin z (ball_subset_ball hbρ.le hz) w hw]
    have hJeq : Real.circleAverage (poissonKernel c z • U) c b = U z := by
      let J := Real.circleAverage (poissonKernel c z • U) c b
      have hJJ : inner ℝ J J = inner ℝ (U z) J := by
        have hl := (innerSL ℝ J).circleAverage_comp_comm hci
        have hr := (innerSL ℝ (U z)).circleAverage_comp_comm hci
        change Real.circleAverage _ c b = inner ℝ J J at hl
        change Real.circleAverage _ c b = inner ℝ (U z) J at hr
        rw [← hl, ← hr]
        refine Real.circleAverage_congr_sphere fun v hv => ?_
        rw [abs_of_pos hb] at hv
        change inner ℝ J (poissonKernel c z v • U v) = inner ℝ (U z) (poissonKernel c z v • U v)
        rw [real_inner_smul_right, real_inner_smul_right, hJw v (hsp hv)]
      have hs : ‖J - U z‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          hJJ, ← real_inner_comm (U z) J, hJw z (ball_subset_ball hbρ.le hz)]; ring
      exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hs))
    have hf : Measurable (fun p : ℂ × Ω => poissonKernel c z p.1 * B p.2 p.1) := by
      have hk : Measurable (poissonKernel c z) := by
        rw [show poissonKernel c z = fun v : ℂ =>
          (‖v - c‖ ^ 2 - ‖z - c‖ ^ 2) / ‖(v - c) - (z - c)‖ ^ 2 from funext (poissonKernel_def c z)]
        fun_prop
      exact (hk.comp measurable_fst).mul (hBm.comp measurable_swap)
    have hraw := circleAverage_L2_ae_eq P c b hb.le _ hci (fun v ω => poissonKernel c z v * B ω v) hf fun v hv => by
      have hva : v ∈ closedBall c a := mem_closedBall_iff_norm.2 ((mem_sphere_iff_norm.1 hv).le.trans (by dsimp [a]; linarith))
      have hvρ := hsp hv
      change (⇑(poissonKernel c z v • U v)) =ᵐ[P] _
      filter_upwards [Lp.coeFn_smul (poissonKernel c z v) (U v), (hmem ⟨v, hvρ⟩).coeFn_toLp, hZe ⟨v, hva⟩] with ω hs hu hz'
      rw [hs, Pi.smul_apply, smul_eq_mul, show U v = (hmem ⟨v, hvρ⟩).toLp (H ⟨v, hvρ⟩) by simp only [U, dite_eq_left hvρ],
        hu, ← hz', show B ω v = Z ⟨v, hva⟩ ω by simp only [B, dite_eq_left hva]]
    rw [hJeq] at hraw
    have hzρ : z ∈ ball c ρ := ball_subset_ball hbρ.le hz
    exact hraw.symm.trans (by simp only [U, dite_eq_left hzρ]; exact (hmem _).coeFn_toLp)
  -- Glue local modifications over a concentric disk exhaustion
  obtain ⟨d, b, hdb, hcover⟩ := exists_poisson_inner_disk_exhaustion ρ hρ
  choose W hWm hWh hWe using fun j => hloc (b j) ((hdb j).1.trans (hdb j).2.1) (hdb j).2.2
  let Z (j : ℕ) (z : ℂ) (ω : Ω) := W j ω (poissonDiskClamp c (d j) z)
  have hZc : ∀ j ω, Continuous (fun z => Z j z ω) := fun j ω =>
    continuous_iff_continuousAt.2 fun z =>
      ((hWh j ω).1.continuousOn.continuousAt (isOpen_ball.mem_nhds
        (mem_ball_iff_norm.2 ((mem_closedBall_iff_norm.1
          (poissonDiskClamp_mem_closedBall c z (d j) (hdb j).1)).trans_lt (hdb j).2.1)))).comp
        (continuous_poissonDiskClamp c (d j) (hdb j).1).continuousAt
  let A (j : ℕ) : Set {z : ℂ // z ∈ ball c ρ} := {z | z.1 ∈ ball c (d j)}
  have hZe : ∀ j (z : {z : ℂ // z ∈ ball c ρ}), z ∈ A j → Z j z.1 =ᵐ[P] H z := fun j z hz => by
    simp only [Z, poissonDiskClamp_eq_self c z.1 (d j) (hdb j).1 (mem_ball_iff_norm.1 hz).le]
    exact hWe j z.1 (ball_subset_ball (hdb j).2.1.le hz)
  obtain ⟨Y, _, hYc, hYe, hYj⟩ := exists_continuous_modification_of_open_cover P H A
    (fun _ => isOpen_ball.preimage continuous_subtype_val)
    (fun z => let ⟨j, hj⟩ := hcover ‖z.1 - c‖ (mem_ball_iff_norm.1 z.2); ⟨j, mem_ball_iff_norm.2 hj⟩)
    (fun j z => Z j z.1) (fun j z => (hWm j).comp (measurable_id.prodMk measurable_const))
    (fun j ω => (hZc j ω).comp continuous_subtype_val) hZe
  let V (ω : Ω) (z : ℂ) := if hz : z ∈ ball c ρ then Y ⟨z, hz⟩ ω else 0
  have hVm : Measurable (fun p : Ω × ℂ => V p.1 p.2) := by
    let S : Set (Ω × ℂ) := {p | p.2 ∈ ball c ρ}
    exact Measurable.dite (f := fun p : S => Y ⟨p.1.2, p.2⟩ p.1.1)
      (hYj.comp (measurable_subtype_coe.fst.prodMk measurable_subtype_coe.snd.subtype_mk))
      measurable_const (isOpen_ball.measurableSet.preimage measurable_snd)
  have hVc : ∀ ω, ContinuousOn (V ω) (ball c ρ) := fun ω => by
    rw [continuousOn_iff_continuous_domRestrict]
    convert hYc ω using 1; funext z
    change (if hz : z.1 ∈ ball c ρ then Y ⟨z.1, hz⟩ ω else 0) = Y z ω; simp only [dite_eq_left z.2]
  have hVe : ∀ z (hz : z ∈ ball c ρ), (fun ω => V ω z) =ᵐ[P] H ⟨z, hz⟩ := fun z hz => by
    simpa only [V, dite_eq_left hz] using hYe ⟨z, hz⟩
  have hcommon : ∀ᵐ ω ∂P, ∀ j z, z ∈ ball c (d j) → V ω z = W j ω z := ae_all_iff.2 fun j => by
    have hsim := indistinguishable_of_edist_modification_on (T := ℂ) (E := ℝ) isOpen_ball
      (ae_of_all P fun ω => (hVc ω).mono (ball_subset_ball ((hdb j).2.1.trans (hdb j).2.2).le))
      (ae_of_all P fun ω => (hZc j ω).continuousOn) fun z hz => by
        have hzρ := ball_subset_ball ((hdb j).2.1.trans (hdb j).2.2).le hz
        filter_upwards [hVe z hzρ, hZe j ⟨z, hzρ⟩ hz] with ω hv hz'
        change edist (V ω z) (Z j z ω) = 0; rw [hv, hz', edist_self]
    filter_upwards [hsim] with ω hω z hz
    simpa only [Z, edist_eq_zero, poissonDiskClamp_eq_self c z (d j) (hdb j).1 (mem_ball_iff_norm.1 hz).le]
      using hω z hz
  refine ⟨V, hVm, ?_, hG.congr fun z => (hVe z.1 z.2).symm, ?_, fun z w hz hw => by
    rw [covariance_congr_ae (hVe z hz) (hVe w hw)]; exact hcov ⟨z, hz⟩ ⟨w, hw⟩⟩
  · filter_upwards [hcommon] with ω hω
    have hpt : ∀ z ∈ ball c ρ, InnerProductSpace.HarmonicAt (V ω) z ∧ ContDiffAt ℝ (⊤ : ℕ∞) (V ω) z := fun z hz => by
      obtain ⟨j, hj⟩ := hcover ‖z - c‖ (mem_ball_iff_norm.1 hz)
      have hzd : z ∈ ball c (d j) := mem_ball_iff_norm.2 hj
      have hzb : z ∈ ball c (b j) := mem_ball_iff_norm.2 (hj.trans (hdb j).2.1)
      have heq : V ω =ᶠ[𝓝 z] W j ω := Filter.Eventually.mono (isOpen_ball.mem_nhds hzd) fun x hx => hω j x hx
      exact ⟨(InnerProductSpace.harmonicAt_congr_nhds heq).2 ((hWh j ω).1 z hzb),
        (((hWh j ω).2 z hzb).contDiffAt (isOpen_ball.mem_nhds hzb)).congr_of_eventuallyEq heq⟩
    exact ⟨fun z hz => (hpt z hz).1, fun z hz => (hpt z hz).2.contDiffWithinAt⟩
  · intro z hz
    refine ⟨MemLp.ae_eq (hVe z hz).symm (hmem ⟨z, hz⟩),
      (integral_congr_ae (hVe z hz)).trans (hmean ⟨z, hz⟩), ?_⟩
    simpa only [show ∀ k, eLpNorm (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k) - V ω z) 2 P =
      eLpNorm (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k) - H ⟨z, hz⟩ ω) 2 P from
      fun k => eLpNorm_congr_ae ((ae_eq_refl _).sub (hVe z hz))] using (hH ⟨z, hz⟩).2.2.2

end DOZZ.Proofs
