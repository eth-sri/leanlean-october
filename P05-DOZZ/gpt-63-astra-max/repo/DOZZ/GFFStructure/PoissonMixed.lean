/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GFFStructure.PoissonFormula

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Metric _root_.ProbabilityTheory _root_.Set
open scoped _root_.ENNReal _root_.InnerProductSpace _root_.NNReal Topology

/-!
# Harmonic Poisson limits on the original realization

The exact covariance reproduces the collar-limit L² family under every inner-circle Poisson average.
Samplewise Fubini identifies these averages with the jointly measurable continuous boundary
representatives. Analytic Herglotz integrals give local smooth harmonic modifications. Continuous
radial clamps and the countable open-cover modification theorem glue them throughout the disk;
indistinguishability gives one common smooth harmonic event. The resulting Gaussian family retains
the literal exterior collar limits and the harmonic covariance formula of
`DOZZ.exists_exteriorPinned_markov_uniform`.
-/

/-- The exact harmonic covariance makes the original Poisson family continuous in L²
throughout the open disk. -/
theorem continuous_poisson_gaussian_toLp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (c : ℂ) (R ρ : ℝ) (hρ : 0 < ρ)
    (H : {z : ℂ // z ∈ ball c ρ} → Ω → ℝ)
    (hmem : ∀ z, MemLp (H z) 2 P) (hmean : ∀ z, (∫ ω, H z ω ∂P) = 0)
    (hcov : ∀ z w, covariance (H z) (H w) P = Real.log R+Real.log ρ-
      Real.log ‖ρ^2-(z.1-c)*star (w.1-c)‖) :
    Continuous (fun z => (hmem z).toLp (H z)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hz := poissonNumerator_pos c _ ρ hρ z.2
  have hs : Tendsto (fun w => ‖(hmem w).toLp (H w)-(hmem z).toLp (H z)‖^2) (𝓝 z) (𝓝 0) := by
    /- A centered raw L² family's increment norm equals its variance. -/
    have toLp_norm_sub_sq_eq_variance (z w : ({ z // z ∈ ball c ρ })) :
        ‖(hmem z).toLp (H z)-(hmem w).toLp (H w)‖^2 =
          variance (fun ω => H z ω-H w ω) P := by
      let D := (hmem z).toLp (H z)-(hmem w).toLp (H w)
      have hae : D =ᵐ[P] fun ω => H z ω-H w ω := by
        filter_upwards [Lp.coeFn_sub ((hmem z).toLp (H z)) _,
          (hmem z).coeFn_toLp, (hmem w).coeFn_toLp] with ω hD hz hw
        rw [hD, Pi.sub_apply, hz, hw]
      have hm : AEMeasurable (fun ω => H z ω-H w ω) P :=
        ((hmem z).sub (hmem w)).aestronglyMeasurable.aemeasurable
      have hcov := covariance_L2_eq D D
      rw [integral_congr_ae hae, integral_sub ((hmem z).integrable (by norm_num))
        ((hmem w).integrable (by norm_num)),
        hmean, hmean, sub_self, zero_mul, sub_zero, real_inner_self_eq_norm_sq] at hcov
      rw [← covariance_self hm, ← covariance_congr_ae hae hae, hcov]
    simp_rw [toLp_norm_sub_sq_eq_variance,
      poisson_gaussian_increment_variance P c R ρ hρ H hmem hcov]
    have hn : ContinuousAt (fun w =>
        1+ρ^2*‖w.1-z.1‖^2/((ρ^2-‖w.1-c‖^2)*(ρ^2-‖z.1-c‖^2))) z := by
      apply continuousAt_const.add
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      exact mul_ne_zero hz.ne' hz.ne'
    simpa only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      mul_zero, zero_div, add_zero, Real.log_one] using (hn.log (by positivity)).tendsto
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hs

/-- The Poisson kernel is continuous on a boundary circle containing its pole strictly inside. -/
theorem continuousOn_poissonKernel_sphere (c z : ℂ) (b : ℝ) (_hb : 0 < b)
    (hz : z ∈ ball c b) : ContinuousOn (poissonKernel c z) (sphere c b) := by
  rw [show poissonKernel c z = (fun v =>
    (‖v-c‖^2-‖z-c‖^2)/‖(v-c)-(z-c)‖^2) from funext (poissonKernel_def c z)]
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro v hv
  apply pow_ne_zero 2
  apply norm_ne_zero_iff.mpr
  apply sub_ne_zero.mpr
  intro h
  have hcz := sub_left_injective h
  subst v
  exact (mem_ball_iff_norm.mp hz).ne (mem_sphere_iff_norm.mp hv)

/-- Boundary values inside a larger disk remain interior. -/
theorem sphere_subset_larger_ball (c : ℂ) (b ρ : ℝ) (hbρ : b < ρ) :
    sphere c b ⊆ ball c ρ := fun _z hz => mem_ball_iff_norm.mpr
      ((mem_sphere_iff_norm.mp hz).trans_lt hbρ)

/-- Centering and covariance identify a centered L² pairing with the regular covariance. -/
theorem inner_poisson_gaussian_L2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (c : ℂ) (R ρ : ℝ)
    (U : ℂ → Lp ℝ 2 P) (hmean : ∀ z ∈ ball c ρ, (∫ ω, U z ω ∂P) = 0)
    (hcov : ∀ z ∈ ball c ρ, ∀ w ∈ ball c ρ,
      covariance (U z) (U w) P = Real.log R+Real.log ρ-
        Real.log ‖ρ^2-(z-c)*star (w-c)‖)
    (z w : ℂ) (hz : z ∈ ball c ρ) (hw : w ∈ ball c ρ) :
    inner ℝ (U z) (U w) = Real.log R+Real.log ρ-
      Real.log ‖ρ^2-(z-c)*star (w-c)‖ := by
  have he := covariance_L2_eq (U z) (U w)
  grind

/-- The weighted L² boundary integral pairs with every interior coordinate exactly as its pole. -/
theorem inner_poisson_circleAverage_L2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (c z w : ℂ) (R ρ b : ℝ)
    (hρ : 0 < ρ) (hb : 0 < b) (hbρ : b < ρ) (hz : z ∈ ball c b) (hw : w ∈ ball c ρ)
    (U : ℂ → Lp ℝ 2 P) (hU : ContinuousOn U (ball c ρ))
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, U z ω ∂P) = 0)
    (hcov : ∀ z ∈ ball c ρ, ∀ w ∈ ball c ρ,
      covariance (U z) (U w) P = Real.log R+Real.log ρ-
        Real.log ‖(ρ : ℂ)^2-(z-c)*star (w-c)‖) :
    inner ℝ (Real.circleAverage (poissonKernel c z • U) c b) (U w) = inner ℝ (U z) (U w) := by
  /- The closed harmonic covariance is harmonic in its first variable. -/
  have harmonicOnNhd_poisson_covariance :
      InnerProductSpace.HarmonicOnNhd (fun z => Real.log R+Real.log ρ-
        Real.log ‖ρ^2-(z-c)*star (w-c)‖) (closedBall c ρ) := (show InnerProductSpace.HarmonicOnNhd (fun _ => Real.log R+Real.log ρ)
    (closedBall c ρ) from InnerProductSpace.harmonicOnNhd_const _).sub
      (harmonicOnNhd_diskGreen_regular c w ρ hρ hw)
  have hcomm := (innerSL ℝ (U w)).circleAverage_comp_comm (((continuousOn_poissonKernel_sphere c z b hb hz).smul
    (hU.mono (sphere_subset_larger_ball c b ρ hbρ))).circleIntegrable hb.le)
  change Real.circleAverage (fun v => inner ℝ (U w) ((poissonKernel c z • U) v)) c b =
    inner ℝ (U w) (Real.circleAverage (poissonKernel c z • U) c b) at hcomm
  rw [real_inner_comm, ← hcomm]
  have he : Set.EqOn (fun v => inner ℝ (U w) ((poissonKernel c z • U) v))
      (poissonKernel c z • (fun v => Real.log R+Real.log ρ-
        Real.log ‖ρ^2-(v-c)*star (w-c)‖)) (sphere c |b|) := by
    intro v hv
    rw [abs_of_pos hb] at hv
    change inner ℝ (U w) (poissonKernel c z v • U v) =
      poissonKernel c z v*(Real.log R+Real.log ρ-Real.log ‖ρ^2-(v-c)*star (w-c)‖)
    rw [real_inner_smul_right, real_inner_comm, inner_poisson_gaussian_L2 P c R ρ U hmean hcov v w
      (sphere_subset_larger_ball c b ρ hbρ hv) hw]
  rw [Real.circleAverage_congr_sphere he, ((harmonicOnNhd_poisson_covariance).mono
      (closedBall_subset_closedBall hbρ.le)).circleAverage_poissonKernel_smul hz, inner_poisson_gaussian_L2 P c R ρ U hmean hcov z w
        (ball_subset_ball hbρ.le hz) hw]

/-- The Poisson boundary Bochner average reproduces the actual L² harmonic coordinate. -/
theorem poisson_circleAverage_L2_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (c z : ℂ) (R ρ b : ℝ)
    (hρ : 0 < ρ) (hb : 0 < b) (hbρ : b < ρ) (hz : z ∈ ball c b)
    (U : ℂ → Lp ℝ 2 P) (hU : ContinuousOn U (ball c ρ))
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, U z ω ∂P) = 0)
    (hcov : ∀ z ∈ ball c ρ, ∀ w ∈ ball c ρ,
      covariance (U z) (U w) P = Real.log R+Real.log ρ-
        Real.log ‖ρ^2-(z-c)*star (w-c)‖) :
    Real.circleAverage (poissonKernel c z • U) c b = U z := by
  let J := Real.circleAverage (poissonKernel c z • U) c b
  have hc :=
    ((continuousOn_poissonKernel_sphere c z b hb hz).smul
      (hU.mono (sphere_subset_larger_ball c b ρ hbρ))).circleIntegrable hb.le
  have hJw w hw := inner_poisson_circleAverage_L2 P c z w R ρ b hρ hb hbρ hz hw U hU hmean hcov
  have hJJ : inner ℝ J J = inner ℝ (U z) J := by
    have hleft := (innerSL ℝ J).circleAverage_comp_comm hc
    have hright := (innerSL ℝ (U z)).circleAverage_comp_comm hc
    change Real.circleAverage (fun v => inner ℝ J ((poissonKernel c z • U) v)) c b =
      inner ℝ J (Real.circleAverage (poissonKernel c z • U) c b) at hleft
    change Real.circleAverage (fun v => inner ℝ (U z) ((poissonKernel c z • U) v)) c b =
      inner ℝ (U z) (Real.circleAverage (poissonKernel c z • U) c b) at hright
    rw [← hleft, ← hright]
    apply Real.circleAverage_congr_sphere
    intro v hv
    rw [abs_of_pos hb] at hv
    change inner ℝ J (poissonKernel c z v • U v) =
      inner ℝ (U z) (poissonKernel c z v • U v)
    rw [real_inner_smul_right, real_inner_smul_right]
    exact congrArg _
      (hJw v (sphere_subset_larger_ball c b ρ hbρ hv))
  refine sub_eq_zero.mp (norm_eq_zero.mp ((sq_eq_zero_iff).mp ?_))
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    hJJ, ← real_inner_comm, hJw z (ball_subset_ball hbρ.le hz)]
  ring

/-- Circle averages of L²-valued maps have the literal samplewise representatives. -/
theorem circleAverage_L2_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (c : ℂ) (b : ℝ) (hb : 0 ≤ b)
    (F : ℂ → Lp ℝ 2 P) (hF : CircleIntegrable F c b)
    (f : ℂ → Ω → ℝ) (hf : Measurable (Function.uncurry f))
    (heq : ∀ v ∈ sphere c b, (⇑(F v)) =ᵐ[P] f v) :
    (⇑(Real.circleAverage F c b)) =ᵐ[P] fun ω => Real.circleAverage (f · ω) c b := by
  let μ := volume.restrict (Ioc 0 (2*Real.pi))
  have he θ :=
    heq _ (circleMap_mem_sphere c hb θ)
  rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  filter_upwards [Lp.coeFn_smul (2*Real.pi)⁻¹ (∫ θ, F (circleMap c b θ) ∂μ),(L2_integral_ae_eq_integral μ _ ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hF) (fun θ ω => f (circleMap c b θ) ω) (hf.comp (((measurable_circleMap c b).comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable he)] with ω hs hr
  rw [hs, Pi.smul_apply, smul_eq_mul, hr, Real.circleAverage_def,
    intervalIntegral.integral_of_le Real.two_pi_pos.le, smul_eq_mul]

/-- Parameter-dependent real Poisson circle averages are jointly measurable. -/
theorem measurable_poissonExtension {Ω : Type*} [MeasurableSpace Ω]
    (c : ℂ) (b : ℝ) (f : Ω → ℂ → ℝ)
    (hf : Measurable (fun p : Ω × ℂ => f p.1 p.2)) :
    Measurable (fun p : Ω × ℂ => Real.circleAverage (poissonKernel c p.2 • f p.1) c b) := by
  let μ := volume.restrict (Ioc 0 (2*Real.pi))
  have hm : Measurable (fun p : (Ω × ℂ) × ℝ =>
      poissonKernel c p.1.2 (circleMap c b p.2)*f p.1.1 (circleMap c b p.2)) := by
    have hraw : Measurable (fun p : (Ω × ℂ) × ℝ =>
        (‖circleMap c b p.2-c‖^2-‖p.1.2-c‖^2)/
          ‖(circleMap c b p.2-c)-(p.1.2-c)‖^2) := by fun_prop
    refine Measurable.mul ?_ (hf.comp ((measurable_fst.fst).prodMk
      ((measurable_circleMap c b).comp measurable_snd)))
    convert hraw using 1
    funext p
    exact poissonKernel_def _ _ _
  have hi : Measurable (fun p : Ω × ℂ => ∫ θ,
      poissonKernel c p.2 (circleMap c b θ)*f p.1 (circleMap c b θ) ∂μ) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  conv => rhs; equals (fun p => (2*Real.pi)⁻¹*(∫ θ,
    poissonKernel c p.2 (circleMap c b θ)*f p.1 (circleMap c b θ) ∂μ)) =>
    funext p
    rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    rfl
  fun_prop

/-- Smooth harmonic Poisson extension at an arbitrary disk center. -/
theorem harmonicOnNhd_poissonExtension (c : ℂ) (b : ℝ) (hb : 0 < b)
    (f : ℂ → ℝ) (hf : CircleIntegrable f c b) :
    InnerProductSpace.HarmonicOnNhd
      (fun z => Real.circleAverage (poissonKernel c z • f) c b) (ball c b) ∧
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => Real.circleAverage (poissonKernel c z • f) c b) (ball c b) := by
  let g (u : ℂ) := f (u+c)
  have hmap θ : circleMap 0 b θ+c = circleMap c b θ := by
    simp only [circleMap, zero_add]
    ring
  have hg : CircleIntegrable g 0 b := by
    change IntervalIntegrable (fun θ => f (circleMap 0 b θ+c)) volume 0 _
    simpa only [hmap] using (show IntervalIntegrable (fun θ => f (circleMap c b θ)) volume 0 (2*Real.pi) from hf)
  have hgC : CircleIntegrable (fun u => (g u : ℂ)) 0 b := by
    simp only [CircleIntegrable, intervalIntegrable_iff] at hg ⊢
    exact Complex.ofRealCLM.integrable_comp hg
  let F (z : ℂ) := Real.circleAverage
    (fun u => herglotzRieszKernel 0 (z-c) u • (g u : ℂ)) 0 b
  have hnot z (hz : z ∈ ball c b) : z-c ∉ sphere 0 |b| := by
    rw [abs_of_pos hb]
    intro hs
    have hn := mem_sphere_iff_norm.mp hs
    rw [sub_zero] at hn
    exact (mem_ball_iff_norm.mp hz).ne hn
  have hFa z (hz : z ∈ ball c b) :=
    (analyticOnNhd_circleAverage_herglotzRieszKernel_smul hgC (z-c) (hnot z hz)).comp (f := (·-c))
      (show AnalyticAt ℂ (·-c) z by fun_prop)
  have he z (hz : z ∈ ball c b) : (F z).re =
      Real.circleAverage (poissonKernel c z • f) c b := by
    rw [re_circleAverage_herglotzRieszKernel_smul hg (hnot z hz),
      ← Real.circleAverage_map_add_const (c := c) (f := poissonKernel c z • f)]
    apply Real.circleAverage_congr_sphere
    intro u _
    dsimp [HSMul.hSMul]
    rw [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply, herglotzRieszKernel_add_const]
  have heN z (hz : z ∈ ball c b) :
      (fun z => (F z).re) =ᶠ[𝓝 z] fun z => Real.circleAverage (poissonKernel c z • f) c b :=
    (show ∀ᶠ y in 𝓝 z, y ∈ ball c b from isOpen_ball.mem_nhds hz).mono he
  refine ⟨fun z hz => ?_,fun z hz => ?_⟩
  · exact (InnerProductSpace.harmonicAt_congr_nhds (heN z hz)).mp (hFa z hz).harmonicAt_re
  · have hr : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (F z).re) z :=
      Complex.reCLM.contDiff.comp_contDiffAt z ((hFa z hz).restrictScalars).contDiffAt
    exact (hr.congr_of_eventuallyEq (heN z hz).symm).contDiffWithinAt

/-- Extend jointly measurable random data from a closed disk by zero, retaining relative
sample continuity and every interior coordinate. -/
theorem exists_measurable_closedBall_extension {Ω : Type*} [MeasurableSpace Ω]
    (c : ℂ) (a : ℝ) (Z : {z : ℂ // z ∈ closedBall c a} → Ω → ℝ)
    (hZm : Measurable (fun p : Ω × {z : ℂ // z ∈ closedBall c a} => Z p.2 p.1))
    (hZc : ∀ ω, Continuous (Z · ω)) :
    ∃ B : Ω → ℂ → ℝ, Measurable (fun p : Ω × ℂ => B p.1 p.2) ∧
      (∀ ω, ContinuousOn (B ω) (closedBall c a)) ∧
      (∀ ω (z : {z : ℂ // z ∈ closedBall c a}), B ω z.1 = Z z ω) := by
  classical
  let A : Set (Ω × ℂ) := {p | p.2 ∈ closedBall c a}
  let B (ω : Ω) (z : ℂ) := if hz : z ∈ closedBall c a then Z ⟨z,hz⟩ ω else 0
  have hA : MeasurableSet A := isClosed_closedBall.measurableSet.preimage measurable_snd
  have hbranch : Measurable (fun p : A => Z ⟨p.1.2,p.2⟩ p.1.1) :=
    hZm.comp (measurable_subtype_coe.fst.prodMk
      (measurable_subtype_coe.snd.subtype_mk))
  refine ⟨B,?_,?_,fun ω z => by grind⟩
  · exact Measurable.dite hbranch measurable_const hA
  · intro ω
    rw [continuousOn_iff_continuous_domRestrict]
    convert hZc ω using 1
    grind

/-- A real Gaussian Poisson family with its exact covariance admits a jointly measurable
smooth harmonic modification on every smaller disk in the same probability space. -/
theorem exists_local_harmonic_poisson_modification
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : ℂ) (R ρ b : ℝ) (hρ : 0 < ρ) (hb : 0 < b) (hbρ : b < ρ)
    (H : {z : ℂ // z ∈ ball c ρ} → Ω → ℝ) (hG : IsGaussianProcess H P)
    (hmeas : ∀ z, Measurable (H z)) (hmem : ∀ z, MemLp (H z) 2 P)
    (hmean : ∀ z, (∫ ω, H z ω ∂P) = 0)
    (hcov : ∀ z w, covariance (H z) (H w) P = Real.log R+Real.log ρ-
      Real.log ‖ρ^2-(z.1-c)*star (w.1-c)‖) :
    ∃ V : Ω → ℂ → ℝ, Measurable (fun p : Ω × ℂ => V p.1 p.2) ∧
      (∀ ω, InnerProductSpace.HarmonicOnNhd (V ω) (ball c b) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (V ω) (ball c b)) ∧
      (∀ z (hz : z ∈ ball c b), (V · z) =ᵐ[P]
        H ⟨z,ball_subset_ball hbρ.le hz⟩) := by
  classical
  let a := (b+ρ)/2
  have hba : b < a := by dsimp only [a]; linarith
  obtain ⟨Z,hZm,hZc,hZe⟩ := exists_continuous_poisson_gaussian_on_closedBall
    P c R ρ a hρ (by linarith) (by dsimp only [a]; linarith) H hG hmeas hmem hmean hcov
  obtain ⟨B,hBm,hBc,hB⟩ := exists_measurable_closedBall_extension c a Z ((measurable_uncurry_of_continuous_of_measurable hZc hZm).comp measurable_swap) hZc
  let U (v : ℂ) := if hv : v ∈ ball c ρ then (hmem ⟨v,hv⟩).toLp (H ⟨v,hv⟩) else 0
  have hUc : ContinuousOn U (ball c ρ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_poisson_gaussian_toLp P c R ρ hρ H hmem hmean hcov using 1
    funext v
    change (if hv : v.1 ∈ ball c ρ then (hmem ⟨v.1,hv⟩).toLp (H ⟨v.1,hv⟩) else 0) = _
    simp only [dite_eq_left v.2]
  have hUm z (hz : z ∈ ball c ρ) : (∫ ω, U z ω ∂P) = 0 := by
    simp only [U, dite_eq_left hz, integral_congr_ae (hmem ⟨z,hz⟩).coeFn_toLp]
    exact hmean ⟨z,hz⟩
  have hUcov z (hz : z ∈ ball c ρ) w (hw : w ∈ ball c ρ) :
      covariance (U z) (U w) P = Real.log R+Real.log ρ-
        Real.log ‖ρ^2-(z-c)*star (w-c)‖ := by
    simp only [U, dite_eq_left hz, dite_eq_left hw,
      covariance_congr_ae (hmem ⟨z,hz⟩).coeFn_toLp (hmem ⟨w,hw⟩).coeFn_toLp]
    exact hcov ⟨z,hz⟩ ⟨w,hw⟩
  let V (ω : Ω) (z : ℂ) := Real.circleAverage (poissonKernel c z • B ω) c b
  have hBs ω :=
    ((hBc ω).mono (sphere_subset_closedBall.trans (closedBall_subset_closedBall hba.le))).circleIntegrable hb.le
  refine ⟨V,measurable_poissonExtension c b B hBm,
    fun ω => harmonicOnNhd_poissonExtension c b hb _ (hBs ω),?_⟩
  intro z hz
  have hf : Measurable (fun p : ℂ × Ω => poissonKernel c z p.1*B p.2 p.1) := by
    refine (Measurable.comp ?_ measurable_fst).mul (hBm.comp measurable_swap)
    rw [show poissonKernel c z = (fun v =>
      (‖v-c‖^2-‖z-c‖^2)/‖(v-c)-(z-c)‖^2) from funext (poissonKernel_def c z)]
    fun_prop
  have he v (hv : v ∈ sphere c b) :
      (⇑((poissonKernel c z • U) v)) =ᵐ[P] (poissonKernel c z v*B · v) := by
    have hva :=
      mem_closedBall_iff_norm.mpr ((mem_sphere_iff_norm.mp hv).le.trans hba.le)
    have hvρ := sphere_subset_larger_ball c b ρ hbρ hv
    change (⇑(poissonKernel c z v • U v)) =ᵐ[P] _
    filter_upwards [Lp.coeFn_smul (poissonKernel c z v) (U v),
      (hmem ⟨v,hvρ⟩).coeFn_toLp, hZe ⟨v,hva⟩] with ω hs hu hz
    have hUv : U v = (hmem ⟨v,hvρ⟩).toLp (H ⟨v,hvρ⟩) := by
      simp only [U, dite_eq_left hvρ]
    rw [hs, Pi.smul_apply, smul_eq_mul, hUv, hu, ← hz, ← hB ω ⟨v,hva⟩]
  have hraw := circleAverage_L2_ae_eq P c b hb.le _ (((continuousOn_poissonKernel_sphere c z b hb hz).smul
    (hUc.mono (sphere_subset_larger_ball c b ρ hbρ))).circleIntegrable hb.le)
    (fun v ω => poissonKernel c z v*B ω v) hf he
  rw [poisson_circleAverage_L2_eq P c z R ρ b hρ hb hbρ hz U hUc hUm hUcov] at hraw
  exact hraw.symm.trans (by
    simp only [U, dite_eq_left (mem_ball_iff_norm.mpr ((mem_ball_iff_norm.mp hz).trans hbρ))]
    exact (hmem _).coeFn_toLp)

/-- A continuous radial clamp into a closed disk; it fixes every point of that disk. -/
def poissonDiskClamp (c : ℂ) (d : ℝ) (z : ℂ) : ℂ :=
  c+(d/max d ‖z-c‖) • (z-c)

/-- Positive-radius radial clamps are continuous everywhere. -/
theorem continuous_poissonDiskClamp (c : ℂ) (d : ℝ) (hd : 0 < d) :
    Continuous (poissonDiskClamp c d) := by
  apply continuous_const.add
  change Continuous ((d/max d ‖·-c‖) • (·-c))
  apply Continuous.smul
  · exact continuous_const.div (continuous_const.max (continuous_id.sub continuous_const).norm)
      (fun z => ne_of_gt (hd.trans_le (le_max_left _ _)))
  · fun_prop

/-- The radial clamp takes values in its stated closed disk. -/
theorem poissonDiskClamp_mem_closedBall (c z : ℂ) (d : ℝ) (hd : 0 < d) :
    poissonDiskClamp c d z ∈ closedBall c d := by
  rw [mem_closedBall_iff_norm, poissonDiskClamp, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos (div_pos hd (hd.trans_le (le_max_left _ _))),
    div_mul_eq_mul_div, div_le_iff₀ (hd.trans_le (le_max_left _ _))]
  bound

/-- The clamp agrees exactly with the identity on its closed target disk. -/
theorem poissonDiskClamp_eq_self (c z : ℂ) (d : ℝ) (hd : 0 < d) (hz : ‖z-c‖ ≤ d) :
    poissonDiskClamp c d z = z := by
  rw [poissonDiskClamp, max_eq_left hz, div_self hd.ne', one_smul, add_sub_cancel]

/-- Every open disk has a positive-radius concentric exhaustion with a larger smoothing disk. -/
theorem exists_poisson_inner_disk_exhaustion (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ d b : ℕ → ℝ, (∀ j, 0 < d j ∧ d j < b j ∧ b j < ρ) ∧
      (∀ r : ℝ, r < ρ → ∃ j, r < d j) := by
  let d (j : ℕ) := ρ-ρ/(j+2)
  let b (j : ℕ) := (d j+ρ)/2
  have hd j : 0 < d j ∧ d j < b j ∧ b j < ρ := by
    have hj : 1 < (j : ℝ)+2 := by linarith
    have hp : 0 < ρ/(j+2) := div_pos hρ (by positivity)
    have hq : ρ/(j+2) < ρ := div_lt_self hρ hj
    dsimp only [d,b]
    constructor
    · linarith
    · constructor <;> linarith
  have hlim : Tendsto d atTop (𝓝 ρ) := by
    have hr : Tendsto (fun j : ℕ => ρ/(j+2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    simpa only [d,sub_zero] using (tendsto_const_nhds.sub hr)
  refine ⟨d,b,hd,fun r hr => ?_⟩
  exact (hlim.eventually (Ioi_mem_nhds hr)).exists

/-- Gluing the original family's local Poisson extensions gives a jointly measurable
harmonic modification throughout the disk, with one common smoothness event. -/
theorem exists_harmonic_poisson_modification
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : ℂ) (R ρ : ℝ) (hρ : 0 < ρ)
    (H : {z : ℂ // z ∈ ball c ρ} → Ω → ℝ) (hG : IsGaussianProcess H P)
    (hmeas : ∀ z, Measurable (H z)) (hmem : ∀ z, MemLp (H z) 2 P)
    (hmean : ∀ z, (∫ ω, H z ω ∂P) = 0)
    (hcov : ∀ z w, covariance (H z) (H w) P = Real.log R+Real.log ρ-
      Real.log ‖ρ^2-(z.1-c)*star (w.1-c)‖) :
    ∃ V : Ω → ℂ → ℝ, Measurable (fun p : Ω × ℂ => V p.1 p.2) ∧
      (∀ᵐ ω ∂P, InnerProductSpace.HarmonicOnNhd (V ω) (ball c ρ) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (V ω) (ball c ρ)) ∧
      (∀ z (hz : z ∈ ball c ρ), (V · z) =ᵐ[P] H ⟨z,hz⟩) := by
  classical
  obtain ⟨d,b,hdb,hcover⟩ := exists_poisson_inner_disk_exhaustion ρ hρ
  have hloc j := exists_local_harmonic_poisson_modification P c R ρ (b j) hρ
    ((hdb j).1.trans (hdb j).2.1) (hdb j).2.2 H hG hmeas hmem hmean hcov
  choose W hWm hWh hWe using hloc
  let Z (j : ℕ) (z : ℂ) (ω : Ω) := W j ω (poissonDiskClamp c (d j) z)
  have hZc j ω : Continuous (Z j · ω) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hz :=
      mem_ball_iff_norm.mpr ((mem_closedBall_iff_norm.mp
        (poissonDiskClamp_mem_closedBall c z _ (hdb j).1)).trans_lt (hdb j).2.1)
    exact ((hWh j ω).1.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).comp
      (continuous_poissonDiskClamp c _ (hdb j).1).continuousAt
  have hZm j z : Measurable (Z j z) :=
    (hWm j).comp (measurable_id.prodMk measurable_const)
  let A (j : ℕ) : Set {z : ℂ // z ∈ ball c ρ} := {z | z.1 ∈ ball c (d j)}
  have hAo j : IsOpen (A j) := isOpen_ball.preimage continuous_subtype_val
  have hAc z : ∃ j, z ∈ A j := by
    obtain ⟨j,hj⟩ := hcover ‖z.1-c‖ (mem_ball_iff_norm.mp z.2)
    exact ⟨j,mem_ball_iff_norm.mpr hj⟩
  have hZe j z (hz : z ∈ A j) : Z j z.1 =ᵐ[P] H z := by
    have hz' := (mem_ball_iff_norm.mp hz).le
    simp only [Z,poissonDiskClamp_eq_self c _ _ (hdb j).1 hz']
    exact hWe j _ (mem_ball_iff_norm.mpr ((mem_ball_iff_norm.mp hz).trans (hdb j).2.1))
  obtain ⟨Y,hYm,hYc,hYe,hYj⟩ := exists_continuous_modification_of_open_cover
    P H A hAo hAc _ (fun j z => hZm j _)
    (fun j ω => (hZc j ω).comp continuous_subtype_val) hZe
  let V (ω : Ω) (z : ℂ) := if hz : z ∈ ball c ρ then Y ⟨z,hz⟩ ω else 0
  have hVc ω : ContinuousOn (V ω) (ball c ρ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert hYc ω using 1
    funext z
    change (if hz : z.1 ∈ ball c ρ then Y ⟨z.1,hz⟩ ω else 0) = _
    simp only [dite_eq_left z.2]
  have hVe z (hz : z ∈ ball c ρ) : (V · z) =ᵐ[P] H ⟨z,hz⟩ := by
    simpa only [V,dite_eq_left hz] using hYe ⟨z,hz⟩
  have hsim j : ∀ᵐ ω ∂P, ∀ z ∈ ball c (d j), V ω z = Z j z ω := by
    have h := indistinguishable_of_edist_modification_on (T := ℂ) (E := ℝ) isOpen_ball
      (ae_of_all P (fun ω => (hVc ω).mono (ball_subset_ball ((hdb j).2.1.trans (hdb j).2.2).le)))
      (ae_of_all P (fun ω => (hZc j ω).continuousOn)) (fun z hz => ?_)
    · simpa only [edist_eq_zero] using h
    · have hzρ := mem_ball_iff_norm.mpr
        ((mem_ball_iff_norm.mp hz).trans ((hdb j).2.1.trans (hdb j).2.2))
      filter_upwards [hVe z hzρ,(hZe j ⟨z,hzρ⟩ hz)] with ω hv hz'
      have hzero : edist (V ω z) (Z j z ω) = 0 := by rw [hv,hz',edist_self]
      exact hzero
  have hcommon : ∀ᵐ ω ∂P, ∀ j z, z ∈ ball c (d j) → V ω z = W j ω z := by
    rw [ae_all_iff]
    intro j
    filter_upwards [hsim j] with ω hω
    intro z hz
    simpa only [Z,poissonDiskClamp_eq_self c z _ (hdb j).1 (mem_ball_iff_norm.mp hz).le] using hω z hz
  refine ⟨V,?_,?_,hVe⟩
  · let S : Set (Ω × ℂ) := {p | p.2 ∈ ball c ρ}
    have hS : MeasurableSet S := isOpen_ball.measurableSet.preimage measurable_snd
    have hbranch : Measurable (fun p : S => Y ⟨p.1.2,p.2⟩ p.1.1) :=
      hYj.comp (measurable_subtype_coe.fst.prodMk measurable_subtype_coe.snd.subtype_mk)
    exact Measurable.dite hbranch measurable_const hS
  filter_upwards [hcommon] with ω hω
  have hpoint z (hz : z ∈ ball c ρ) :
      InnerProductSpace.HarmonicAt (V ω) z ∧ ContDiffAt ℝ (⊤ : ℕ∞) (V ω) z := by
    obtain ⟨j,hj⟩ := hcover ‖z-c‖ (mem_ball_iff_norm.mp hz)
    have hzb := mem_ball_iff_norm.mpr (hj.trans (hdb j).2.1)
    have heq :=
      (show ∀ᶠ x in 𝓝 z, x ∈ ball c (d j) from isOpen_ball.mem_nhds (mem_ball_iff_norm.mpr hj)).mono
        (hω j)
    refine ⟨(InnerProductSpace.harmonicAt_congr_nhds heq).mpr ((hWh j ω).1 z hzb),?_⟩
    exact (((hWh j ω).2 z hzb).contDiffAt (isOpen_ball.mem_nhds hzb)).congr_of_eventuallyEq heq
  exact ⟨fun z hz => (hpoint z hz).1,fun z hz => (hpoint z hz).2.contDiffWithinAt⟩

/-- The literal exterior collars admit a jointly measurable smooth harmonic Gaussian limit with
exactly the harmonic covariance formula of `DOZZ.exists_exteriorPinned_markov_uniform`, on the
original given probability space. -/
theorem exists_exteriorPinned_harmonic_poisson_family
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε δ : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε)
    (hεδ : ε < δ) (hpin : ‖c‖+ρ+δ ≤ R) :
    ∃ V : Ω → ℂ → ℝ, Measurable (fun p : Ω × ℂ => V p.1 p.2) ∧
      (∀ᵐ ω ∂P, InnerProductSpace.HarmonicOnNhd (V ω) (ball c ρ) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (V ω) (ball c ρ)) ∧
      IsGaussianProcess (fun z : {z : ℂ // z ∈ ball c ρ} => (V · z.1)) P ∧
      (∀ z (hz : z ∈ ball c ρ), MemLp (V · z) 2 P ∧ (∫ ω, V ω z ∂P) = 0 ∧
        Tendsto (fun k => eLpNorm (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
          (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-V ω z) 2 P) atTop (𝓝 0)) ∧
      (∀ z w, z ∈ ball c ρ → w ∈ ball c ρ →
        covariance (V · z) (V · w) P = Real.log R+Real.log ρ-
          Real.log ‖ρ^2-(z-c)*star (w-c)‖) := by
  /- Actual collar limits with centered measurable Gaussian coordinates and the harmonic covariance
formula of `DOZZ.exists_exteriorPinned_markov_uniform`. -/
  have exists_exteriorPinned_poisson_gaussian_family_closed :
      ∃ H : {z : ℂ // z ∈ ball c ρ} → Ω → ℝ, IsGaussianProcess H P ∧
        (∀ z, Measurable (H z) ∧ MemLp (H z) 2 P ∧ (∫ ω, H z ω ∂P) = 0 ∧
          Tendsto (fun k => eLpNorm (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
            (canonicalPoissonCollarTest c z.1 ρ ε hρ hε z.2 k)-H z ω) 2 P) atTop (𝓝 0)) ∧
        (∀ z w, covariance (H z) (H w) P = Real.log R+Real.log ρ-
          Real.log ‖ρ^2-(z.1-c)*star (w.1-c)‖) := by
    obtain ⟨H,hG,hH⟩ := exists_exteriorPinned_poisson_gaussian_family
      P X Xc hX hc c R ρ ε δ hR hρ hε hεδ hpin
    refine ⟨H,hG,hH,fun z w => ?_⟩
    exact exteriorPinned_poisson_rawLimit_covariance_closed P X Xc hX hc c z.1 w.1 R ρ ε δ
      hR hρ hε hεδ hpin z.2 w.2 (H z) (H w) (hH z).2.1 (hH w).2.1 (hH z).2.2.2 (hH w).2.2.2
  let _ := hX.1
  obtain ⟨H,hG,hH,hcov⟩ := exists_exteriorPinned_poisson_gaussian_family_closed
  obtain ⟨V,hVm,hVh,hVe⟩ := exists_harmonic_poisson_modification P c R ρ hρ H hG
    (fun z => (hH z).1) (fun z => (hH z).2.1) (fun z => (hH z).2.2.1) hcov
  refine ⟨V,hVm,hVh,hG.congr (fun z => (hVe _ _).symm),?_,?_⟩
  · intro z hz
    refine ⟨MemLp.ae_eq (hVe z hz).symm (hH ⟨z,hz⟩).2.1,?_,?_⟩
    · exact integral_congr_ae (hVe z hz) ▸ (hH ⟨z,hz⟩).2.2.1
    · have he k : eLpNorm (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
          (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-V ω z) 2 P =
        eLpNorm (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
          (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-H ⟨z,hz⟩ ω) 2 P :=
        eLpNorm_congr_ae ((ae_eq_refl _).sub (hVe z hz))
      simp_rw [he]
      exact (hH ⟨z,hz⟩).2.2.2
  · intro z w hz hw
    exact covariance_congr_ae (hVe z hz) (hVe w hw) ▸ hcov ⟨z,hz⟩ ⟨w,hw⟩

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Metric _root_.ProbabilityTheory _root_.Set
open scoped _root_.ENNReal _root_.NNReal Topology

/-!
# Poisson/test covariance and Green cancellation

Weak convergence of literal collars holds for every continuous test potential. The original raw L²
limits therefore have their mixed covariance with all exterior-pinned test evaluations. Absolute
planar/circle Fubini and the interior, exterior and boundary Poisson logarithm formulas identify
that covariance as the pinned test potential minus the actual zero-extended Green potential. The
diagonal convention of `DOZZ.diskGreenKernel` is handled by the area-null singleton. Joint
Gaussianity of the harmonic family and all pinned tests is retained on the given realization.
-/

/-- Collar weak convergence against any continuous potential. -/
theorem tendsto_integral_canonicalPoissonCollarTest_mul (c z : ℂ) (ρ ε : ℝ)
    (hρ : 0 < ρ) (hε : 0 < ε) (hz : z ∈ ball c ρ) (h : ℂ → ℝ) (hh : Continuous h) :
    Tendsto (fun k => ∫ w, canonicalPoissonCollarTest c z ρ ε hρ hε hz k w*h w)
      atTop (𝓝 (∫ v, unitPoissonWeight c ρ z v*h (c+ρ • v) ∂circleMeasure 0 0)) := by
  let d := ρ+ε
  have hd := add_pos hρ hε
  let g : ℂ → ℝ := fun w => h (poissonDiskClamp c d w)
  obtain ⟨M,hM⟩ := (isCompact_closedBall c d).exists_bound_of_continuousOn hh.continuousOn
  have hb (w : ℂ) := hM _ (poissonDiskClamp_mem_closedBall c w d hd)
  /- Actual smooth collars converge weakly to the normalized Poisson boundary functional. -/
  have hl :
      Tendsto (fun k : ℕ => ∫ w, poissonCollarTest c z ρ (ε/((k : ℝ)+1)) hρ hz
        (poissonCollarDensity ε hε k) (poissonCollarDensity_contDiff ε hε k)
        (tsupport_poissonCollarDensity_subset ε hε k) w*g w)
        atTop (𝓝 (∫ v, unitPoissonWeight c ρ z v*g (c+ρ • v) ∂circleMeasure 0 0)) := by
    have hh : Continuous g := hh.comp (continuous_poissonDiskClamp c d hd)
    have he (k : ℕ) := integral_poissonCollarTest_mul_eq_mixture c z ρ _ hρ hz
      _ _
      _ g hh.measurable
      (((poissonCollarTest c z ρ _ hρ hz
        _ (poissonCollarDensity_contDiff ε hε k)
        (tsupport_poissonCollarDensity_subset ε hε k)).continuous.mul hh).integrable_of_hasCompactSupport
          (poissonCollarTest c z ρ _ hρ hz
            _ (poissonCollarDensity_contDiff ε hε k)
            (tsupport_poissonCollarDensity_subset ε hε k)).hasCompactSupport.mul_right)
    simp_rw [he]
    exact tendsto_integral_poissonCollarDensity_mul ε ρ hε _
      (continuous_poissonCircleMean_radius c z ρ hρ hz g hh M hb)
  have he k : (fun w => canonicalPoissonCollarTest c z ρ ε hρ hε hz k w*g w) =
      fun w => canonicalPoissonCollarTest c z ρ ε hρ hε hz k w*h w := by
    funext w
    by_cases hw : canonicalPoissonCollarTest c z ρ ε hρ hε hz k w = 0
    · simp [hw, zero_mul]
    · have hn := le_trans (tsupport_poissonCollarValue_annulus c z ρ (ε/(k+1)) hρ hz
        (poissonCollarDensity ε hε k) (tsupport_poissonCollarDensity_subset ε hε k) (subset_closure hw)).2.le (add_le_add_right (poissonCollarWidth_le ε hε k) ρ)
      rw [show g w = h w from congrArg h (poissonDiskClamp_eq_self c w d hd hn)]
  have hea : (fun v => unitPoissonWeight c ρ z v*g (c+ρ • v)) =ᵐ[circleMeasure 0 0]
      fun v => unitPoissonWeight c ρ z v*h (c+ρ • v) := by
    filter_upwards [ae_norm_sub_center_circleMeasure 0 0] with v hv
    rw [show g (c+ρ • v) = h (c+ρ • v) from congrArg h (poissonDiskClamp_eq_self c _ d hd (by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ,
        show ‖v‖ = 1 by simpa using hv, mul_one]
      exact le_add_of_nonneg_right hε.le))]
  change Tendsto (fun k => ∫ w, canonicalPoissonCollarTest c z ρ ε hρ hε hz k w*g w)
    atTop _ at hl
  simpa only [he, integral_congr_ae hea] using hl

/-- The difference of exterior and equator pinning potentials is continuous. -/
theorem continuous_exteriorPinDifference (R : ℝ) (hR : 0 < R) :
    Continuous (fun z => Real.log (max ‖z‖ R)-Real.log (normPlus z)) := by
  apply Continuous.sub _ continuous_log_normPlus
  exact (continuous_norm.max continuous_const).log (fun z => ne_of_gt (hR.trans_le (le_max_right _ _)))

/-- The literal exterior-pinned kernel is the equator kernel plus continuous separable terms. -/
theorem exteriorPinnedKernel_eq_gffKernel_add (R : ℝ) (hR : 0 < R) (z w : ℂ) :
    exteriorPinnedKernel R hR z w = gffKernel z w+
      (Real.log (max ‖z‖ R)-Real.log (normPlus z))+
      (Real.log (max ‖w‖ R)-Real.log (normPlus w))-Real.log R := by
  unfold exteriorPinnedKernel gffKernel
  ring

/-- Exterior-pinned kernel sections against compact tests are integrable. -/
theorem integrable_exteriorPinned_testKernel_section (R : ℝ) (hR : 0 < R) (f : TestFn) (z : ℂ) :
    Integrable (fun w => exteriorPinnedKernel R hR z w*f w) := by
  let p : ℂ → ℝ := fun w => Real.log (max ‖w‖ R)-Real.log (normPlus w)
  have hfi : Integrable f := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hp : Integrable (fun w => p w*f w) :=
    ((continuous_exteriorPinDifference R hR).mul f.continuous).integrable_of_hasCompactSupport f.hasCompactSupport.mul_left
  convert (((integrable_testKernel_section f z).add (hfi.const_mul (p z))).add hp).sub
    (hfi.const_mul (Real.log R)) using 1
  funext w
  simp only [Pi.sub_apply, Pi.add_apply, exteriorPinnedKernel_eq_gffKernel_add, p]
  ring

/-- Continuous test potentials for the literal exterior-pinned kernel. -/
theorem continuous_exteriorPinned_testKernelPotential (R : ℝ) (hR : 0 < R) (f : TestFn) :
    Continuous (fun z => ∫ w, exteriorPinnedKernel R hR z w*f w) := by
  let p : ℂ → ℝ := fun w => Real.log (max ‖w‖ R)-Real.log (normPlus w)
  have hfi : Integrable f := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hp : Integrable (fun w => p w*f w) :=
    ((continuous_exteriorPinDifference R hR).mul f.continuous).integrable_of_hasCompactSupport f.hasCompactSupport.mul_left
  have he z : (∫ w, exteriorPinnedKernel R hR z w*f w) =
      (∫ w, gffKernel z w*f w)+p z*(∫ w, f w)+(∫ w, p w*f w)-Real.log R*(∫ w, f w) := by
    have he' w : exteriorPinnedKernel R hR z w*f w =
      (gffKernel z w*f w+p z*f w)+p w*f w-Real.log R*f w := by
      rw [exteriorPinnedKernel_eq_gffKernel_add]
      ring
    simp_rw [he']
    have h₁ := integral_sub (((integrable_testKernel_section f z).add (hfi.const_mul (p z))).add hp)
      (hfi.const_mul (Real.log R))
    have h₂ := integral_add ((integrable_testKernel_section f z).add (hfi.const_mul (p z))) hp
    have h₃ := integral_add (integrable_testKernel_section f z) (hfi.const_mul (p z))
    simp only [Pi.add_apply] at h₁ h₂ h₃
    rw [h₁,h₂,h₃,integral_const_mul,integral_const_mul]
  simp_rw [he]
  exact (((continuous_testKernelPotential f).add ((continuous_exteriorPinDifference R hR).mul
    continuous_const)).add continuous_const).sub continuous_const

/-- A literal Poisson collar limit has the mixed covariance with every original test. -/
theorem exteriorPinned_poisson_rawLimit_test_covariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c z : ℂ) (R ρ ε : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε)
    (hz : z ∈ ball c ρ) (H : Ω → ℝ) (hH : MemLp H 2 P)
    (hlim : Tendsto (fun k => eLpNorm
      (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-H ω) 2 P) atTop (𝓝 0))
    (f : TestFn) :
    covariance H (exteriorPinnedEvaluation X Xc R (by linarith) · f) P =
      ∫ v, unitPoissonWeight c ρ z v*
        (∫ w, exteriorPinnedKernel R (by linarith) (c+ρ • v) w*f w) ∂circleMeasure 0 0 := by
  let _ := hX.1
  let p k := canonicalPoissonCollarTest c z ρ ε hρ hε hz k
  have hY f := exteriorPinnedEvaluation_memLp X Xc hX hc R (zero_lt_one.trans hR) f
  apply tendsto_nhds_unique (tendsto_covariance_of_eLpNorm_sub (fun k => hY (p k)) (fun _ => hY f) hH (hY f) hlim (by simp))
  simpa [(exteriorPinnedEvaluation_covariance P X Xc hX hc R hR _ f).2, p] using tendsto_integral_canonicalPoissonCollarTest_mul c z ρ ε hρ hε hz
    _
    (continuous_exteriorPinned_testKernelPotential R _ f)

/-- The full physical Poisson kernel is Borel measurable. -/
theorem measurable_poissonKernel (c z : ℂ) : Measurable (poissonKernel c z) := by
  rw [funext (poissonKernel_def c z)]
  fun_prop

/-- Poisson weights preserve integrability on their physical boundary circle. -/
theorem integrable_poissonKernel_mul_circle (c z : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ ball c ρ) (f : ℂ → ℝ) (hf : Integrable f (circleMeasure c (-Real.log ρ))) :
    Integrable (fun v => poissonKernel c z v*f v) (circleMeasure c (-Real.log ρ)) := by
  obtain ⟨M,hM⟩ := (isCompact_sphere c ρ).exists_bound_of_continuousOn
    (continuousOn_poissonKernel_sphere c z ρ hρ hz)
  apply hf.bdd_mul (measurable_poissonKernel c z).aestronglyMeasurable
  filter_upwards [ae_mem_sphere_circleMeasure c _] with v hv
  apply hM
  simpa [neg_neg, Real.exp_log hρ] using hv

/-- The first argument of the exterior kernel simplifies throughout its pinning disk. -/
theorem exteriorPinnedKernel_of_first_inside (R : ℝ) (hR : 0 < R) (v w : ℂ) (hv : ‖v‖ ≤ R) :
    exteriorPinnedKernel R hR v w = Real.log (max ‖w‖ R)-Real.log ‖v-w‖ := by
  rw [exteriorPinnedKernel, max_eq_right hv]
  ring

/-- The Poisson average of the pinned kernel removes exactly the disk Green kernel. The diagonal is
omitted here because `DOZZ.diskGreenKernel` is zero on it. -/
theorem integral_poisson_exteriorPinnedKernel_eq_sub_Green (c z w : ℂ) (R ρ : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hpin : ‖c‖+ρ ≤ R) (hz : z ∈ ball c ρ) (hzw : z ≠ w) :
    (∫ v, poissonKernel c z v*exteriorPinnedKernel R hR v w ∂circleMeasure c (-Real.log ρ)) =
      exteriorPinnedKernel R hR z w-diskGreenKernel c ρ hρ z w := by
  let μ := circleMeasure c (-Real.log ρ)
  let _ := circleMeasure_isProbability c (-Real.log ρ)
  have hk := integrable_poissonKernel_mul_circle c z ρ hρ hz _ (integrable_log_norm_sub_circleMeasure c w _)
  have hkc := integrable_poissonKernel_mul_circle c z ρ hρ hz (fun _ => Real.log (max ‖w‖ R))
    (integrable_const _)
  have he : (fun v => poissonKernel c z v*exteriorPinnedKernel R hR v w) =ᵐ[μ]
      (fun v => poissonKernel c z v*Real.log (max ‖w‖ R)-poissonKernel c z v*Real.log ‖v-w‖) := by
    filter_upwards [ae_norm_sub_center_circleMeasure c _] with v hv
    have hv' := hv
    simp [neg_neg, Real.exp_log hρ] at hv'
    have hvR : ‖v‖ ≤ R := by
      trans ‖v-c‖+‖c‖
      · simpa using norm_add_le (v-c) c
      linarith
    rw [exteriorPinnedKernel_of_first_inside R hR v w hvR]
    ring
  rw [integral_congr_ae he]
  rw [integral_sub hkc hk, integral_mul_const]
  conv_lhs => lhs; lhs; equals 1 =>
    rw [integral_circleMeasure_eq_circleAverage c (-Real.log ρ) _ (measurable_poissonKernel c z)]
    simp only [neg_neg, Real.exp_log hρ]
    exact circleAverage_poissonKernel_eq_one c z ρ hz
  rw [one_mul, exteriorPinnedKernel_of_first_inside R hR z w (by
    trans ρ+‖c‖
    · refine le_trans ?_ (add_le_add_left (mem_ball_iff_norm.mp hz).le _)
      simpa using norm_add_le (z-c) c
    linarith)]
  conv_lhs => rhs; equals Real.circleAverage (poissonKernel c z*(Real.log ‖·-w‖)) c ρ =>
    rw [integral_circleMeasure_eq_circleAverage c (-Real.log ρ) (fun v : ℂ => poissonKernel c z v*Real.log ‖v-w‖)
      ((measurable_poissonKernel c z).mul (show Measurable (fun v : ℂ => Real.log ‖v-w‖) by fun_prop))]
    simp only [neg_neg, Real.exp_log hρ]
    rfl
  by_cases hw : w ∈ ball c ρ
  · rw [max_eq_right (by
      trans ‖w-c‖+‖c‖
      · simpa using norm_add_le (w-c) c
      linarith [mem_ball_iff_norm.mp hw]), diskGreenKernel_eq_log_parts c z w ρ hρ hz hw hzw]
    have hi := integral_unitPoissonWeight_interior_log c z w ρ hρ hz hw
    rw [integral_unitPoissonWeight_mul_eq_circleAverage c z ρ hρ (fun v : ℂ => Real.log ‖v-w‖) (by fun_prop)] at hi
    rw [hi]
    ring
  · conv_rhs => rhs; simp [diskGreenKernel, hw, and_false, false_and]
    rw [sub_zero]
    by_cases hws : w ∈ closedBall c ρ
    · have hboundary : w ∈ sphere c ρ := by
        simpa using le_antisymm (mem_closedBall_iff_norm.mp hws) (not_lt.mp (fun h => hw (mem_ball_iff_norm.mpr h)))
      have hi := circleAverage_re_herglotzRieszKernel_mul_log hboundary hz
      simp only [← poissonKernel_eq_re_herglotzRieszKernel] at hi
      rw [hi]
    · congr 1
      refine InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul ?_ hz
      intro v hv
      apply AnalyticAt.harmonicAt_log_norm (by fun_prop)
      exact sub_ne_zero.mpr (fun h => hws (h ▸ hv))

/-- An exterior-pinned compact test can be paired absolutely with a circle. -/
theorem integrable_exteriorPinned_test_circleKernel (R : ℝ) (hR : 0 < R)
    (c : ℂ) (r : ℝ) (f : TestFn) :
    Integrable (fun p => exteriorPinnedKernel R hR p.2 p.1*f p.1)
      (volume.prod (circleMeasure c r)) := by
  let _ := circleMeasure_isProbability c r
  let p : ℂ → ℝ := fun w => Real.log (max ‖w‖ R)-Real.log (normPlus w)
  have hp := continuous_exteriorPinDifference R hR
  have hfi : Integrable f := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hpf : Integrable (fun w => p w*f w) :=
    (hp.mul f.continuous).integrable_of_hasCompactSupport f.hasCompactSupport.mul_left
  have hpc := integrable_circleMeasure_of_circleIntegrable c r hp.measurable
    hp.continuousOn.circleIntegrable'
  have hc : Integrable (fun _ => (1 : ℝ)) (circleMeasure c r) := integrable_const _
  convert (((integrable_test_circleKernel c r f).add (hfi.mul_prod hpc)).add
    (hpf.mul_prod hc)).sub ((hfi.const_mul (Real.log R)).mul_prod hc) using 1
  funext a
  simp only [Pi.sub_apply, Pi.add_apply, mul_one, exteriorPinnedKernel_eq_gffKernel_add, gffKernel_comm, p]
  ring

/-- Physical Poisson weights retain the absolute planar/circle test pairing. -/
theorem integrable_poisson_exteriorPinned_test_circleKernel (R : ℝ) (hR : 0 < R)
    (c z : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hz : z ∈ ball c ρ) (f : TestFn) :
    Integrable (fun p : ℂ × ℂ => poissonKernel c z p.2*exteriorPinnedKernel R hR p.2 p.1*f p.1)
      (volume.prod (circleMeasure c (-Real.log ρ))) := by
  let _ := circleMeasure_isProbability c (-Real.log ρ)
  obtain ⟨M,hM⟩ := (isCompact_sphere c ρ).exists_bound_of_continuousOn
    (continuousOn_poissonKernel_sphere c z ρ hρ hz)
  have hi := (integrable_exteriorPinned_test_circleKernel R hR c (-Real.log ρ) f).bdd_mul
    ((measurable_poissonKernel c z).comp measurable_snd).aestronglyMeasurable (by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_le ((measurable_poissonKernel c z).comp measurable_snd).norm measurable_const)).mpr
      apply ae_of_all
      intro w
      filter_upwards [ae_mem_sphere_circleMeasure c _] with v hv
      apply hM
      simpa only [neg_neg, Real.exp_log hρ] using hv)
  convert hi using 1
  grind

/-- The Green correction to any global test is genuinely integrable. -/
theorem integrable_diskGreen_test_section (c z : ℂ) (R ρ : ℝ) (hR : 0 < R)
    (hρ : 0 < ρ) (hpin : ‖c‖+ρ ≤ R) (hz : z ∈ ball c ρ) (f : TestFn) :
    Integrable (fun w => diskGreenKernel c ρ hρ z w*f w) := by
  let _ := circleMeasure_isProbability c (-Real.log ρ)
  convert (integrable_exteriorPinned_testKernel_section R hR f z).sub ((integrable_poisson_exteriorPinned_test_circleKernel R hR c z ρ hρ hz f).integral_prod_left.congr (by
    filter_upwards [volume.ae_ne z] with w hw
    rw [integral_mul_const, integral_poisson_exteriorPinnedKernel_eq_sub_Green c z w R ρ hR hρ hpin hz hw.symm])) using 1
  funext w
  simp only [Pi.sub_apply]
  ring

/-- The first Poisson/test covariance equals the pinned kernel minus the Green correction. -/
theorem integral_poisson_exteriorPinned_testPotential_eq_sub_Green (c z : ℂ) (R ρ : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hpin : ‖c‖+ρ ≤ R) (hz : z ∈ ball c ρ) (f : TestFn) :
    (∫ v, unitPoissonWeight c ρ z v*
      (∫ w, exteriorPinnedKernel R hR (c+ρ • v) w*f w) ∂circleMeasure 0 0) =
      (∫ w, exteriorPinnedKernel R hR z w*f w)-(∫ w, diskGreenKernel c ρ hρ z w*f w) := by
  /- Singular planar/circle Fubini identifies the Poisson-averaged test potential. -/
  conv_lhs => equals ∫ w, (∫ v, poissonKernel c z v*exteriorPinnedKernel R hR v w
    ∂circleMeasure c (-Real.log ρ))*f w =>
    let _ := circleMeasure_isProbability c (-Real.log ρ)
    have hp := continuous_exteriorPinned_testKernelPotential R hR f
    rw [integral_unitPoissonWeight_mul_eq_circleAverage c z ρ hρ _ hp.measurable]
    have he : Real.circleAverage (poissonKernel c z*(fun v => ∫ w, exteriorPinnedKernel R hR v w*f w)) c ρ =
        ∫ v, poissonKernel c z v*(∫ w, exteriorPinnedKernel R hR v w*f w)
          ∂circleMeasure c (-Real.log ρ) := by
      simp [integral_circleMeasure_eq_circleAverage c (-Real.log ρ) (fun v => poissonKernel c z v*(∫ w, exteriorPinnedKernel R hR v w*f w)) ((measurable_poissonKernel c z).mul hp.measurable),
        neg_neg, Real.exp_log hρ]
      rfl
    rw [he]
    trans ∫ w, ∫ v, poissonKernel c z v*exteriorPinnedKernel R hR v w*f w
      ∂circleMeasure c (-Real.log ρ)
    · refine Eq.trans ?_ (integral_integral_swap (integrable_poisson_exteriorPinned_test_circleKernel R hR c z ρ hρ hz f)).symm
      apply integral_congr_ae
      filter_upwards with v
      rw [← integral_const_mul]
      ring
    simp_rw [integral_mul_const]
  refine Eq.trans ?_ (integral_sub (integrable_exteriorPinned_testKernel_section R hR f z)
    (integrable_diskGreen_test_section c z R ρ hR hρ hpin hz f))
  apply integral_congr_ae
  filter_upwards [volume.ae_ne z] with w hw
  rw [integral_poisson_exteriorPinnedKernel_eq_sub_Green c z w R ρ hR hρ hpin hz hw.symm]
  ring

/-- Raw harmonic collar limits have the exact Green-subtraction covariance with global tests. -/
theorem exteriorPinned_poisson_rawLimit_test_covariance_sub_Green {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c z : ℂ) (R ρ ε : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε)
    (hpin : ‖c‖+ρ ≤ R) (hz : z ∈ ball c ρ) (H : Ω → ℝ) (hH : MemLp H 2 P)
    (hlim : Tendsto (fun k => eLpNorm
      (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-H ω) 2 P) atTop (𝓝 0))
    (f : TestFn) :
    covariance H (exteriorPinnedEvaluation X Xc R (by linarith) · f) P =
      (∫ w, exteriorPinnedKernel R (by linarith) z w*f w)-
        (∫ w, diskGreenKernel c ρ hρ z w*f w) := exteriorPinned_poisson_rawLimit_test_covariance P X Xc hX hc c z R ρ ε hR hρ hε hz H hH hlim f ▸ integral_poisson_exteriorPinned_testPotential_eq_sub_Green c z R ρ
    _ hρ hpin hz f

end DOZZ.Proofs
