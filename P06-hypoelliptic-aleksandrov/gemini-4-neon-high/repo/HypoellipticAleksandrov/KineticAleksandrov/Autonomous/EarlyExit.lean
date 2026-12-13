module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ExitConeTransition
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.StripMass

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open Real
open Evolution HypoellipticAleksandrov SectionTwo TheoremA

variable (hH : HormanderHypoellipticityStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E)

section
open Parabolic
/-- The affine transport coordinate used to detect finite-speed violations. -/
def reconstructionConeCoordinate (alpha beta gamma : ℝ) (p : Point) : ℝ :=
  alpha * p.time + beta * p.position 0 + gamma

/-- Composition with the cone transition is a genuine globally smooth physical test. -/
theorem reconstructionConeProbe_smooth (alpha beta gamma : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) ((expNegInvGlue ∘ reconstructionConeCoordinate alpha beta gamma) ∘
      reconstructionPhysicalHomeomorph) := by
  apply expNegInvGlue.contDiff.comp
  exact ((contDiff_const.mul (Evolution.timeCoord 1).contDiff).add
    (contDiff_const.mul ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp
      (transportedCoord 1).contDiff))).add contDiff_const

/-- A pure transport-coordinate probe has no velocity Hessian contribution. -/
theorem reconstructionConeProbe_operator (a : ℝ → ℝ → ℝ) (alpha beta gamma : ℝ)
    (p : Point) :
    forwardScalarOperator a (expNegInvGlue ∘ reconstructionConeCoordinate alpha beta gamma) p =
      (alpha + p.velocity 0 * beta) *
        deriv expNegInvGlue (reconstructionConeCoordinate alpha beta gamma p) := by
  have hd (x : ℝ) :=
    ((expNegInvGlue.contDiff : ContDiff ℝ (⊤ : ℕ∞) expNegInvGlue).differentiable (by simp) x)
  have ht : kineticTimeDerivative
      (expNegInvGlue ∘ reconstructionConeCoordinate alpha beta gamma) p =
      deriv expNegInvGlue (reconstructionConeCoordinate alpha beta gamma p) * alpha := by
    have hh := (hd _).hasDerivAt.comp p.time
      ((((hasDerivAt_id p.time).const_mul alpha).add_const (beta * p.position 0)).add_const gamma)
    simpa using! hh.deriv
  have hx : kineticPositionGradient
      (expNegInvGlue ∘ reconstructionConeCoordinate alpha beta gamma) p 0 =
      deriv expNegInvGlue (reconstructionConeCoordinate alpha beta gamma p) * beta := by
    rw [kineticPositionGradient_scalar]
    have hh := (hd _).hasDerivAt.comp (p.position 0)
      ((((hasDerivAt_id (p.position 0)).const_mul beta).const_add (alpha * p.time)).add_const gamma)
    simpa using! hh.deriv
  have hv : kineticVelocityHessian
      (expNegInvGlue ∘ reconstructionConeCoordinate alpha beta gamma) p 0 0 = 0 := by
    rw [kineticVelocityHessian_scalar]
    change deriv (deriv (fun _ : ℝ => expNegInvGlue
      (alpha * p.time + beta * p.position 0 + gamma))) (p.velocity 0) = 0
    have hh : deriv (fun _ : ℝ => expNegInvGlue
        (alpha * p.time + beta * p.position 0 + gamma)) = fun _ => 0 :=
      funext (fun x => deriv_const x _)
    rw [hh]
    exact deriv_const _ _
  unfold forwardScalarOperator
  rw [ht, hx, hv]
  ring
end

section
open Set MeasureTheory Filter
/-- A strict negative transport direction kills both actual measures on its positive side. -/
theorem reconstruction_strict_transport_cone_ae (T : ℝ) (e : StripPole H (T : WithTop ℝ))
    (alpha beta gamma delta : ℝ) (hdelta : 0 < delta)
    (he : reconstructionConeCoordinate alpha beta gamma e.1 = 0)
    (hdir : ∀ v ∈ H.carrier, alpha + v * beta ≤ -delta) :
    (∀ᵐ p ∂stripExitOfRealization hH hlam hLam A H E hE T e,
      reconstructionConeCoordinate alpha beta gamma p ≤ 0) ∧
    ∀ᵐ p ∂stripGreenOfKernel H E.2 T e, reconstructionConeCoordinate alpha beta gamma p ≤ 0 := by
  let rho := reconstructionConeCoordinate alpha beta gamma
  let phi := expNegInvGlue ∘ rho
  let Ω := stripExitOfRealization hH hlam hLam A H E hE T e
  let Γ := stripGreenOfKernel H E.2 T e
  let V := max |H.lo| |H.hi|
  let C := |alpha| + V * |beta|
  have hV : 0 ≤ V := (abs_nonneg H.lo).trans (le_max_left _ _)
  have hC : 0 ≤ C := add_nonneg (abs_nonneg _) (mul_nonneg hV (abs_nonneg _))
  have hv (v : ℝ) (hv : v ∈ H.carrier) : |v| ≤ V := by
    apply abs_le.mpr
    exact ⟨((neg_le_neg (le_max_left |H.lo| |H.hi|)).trans (neg_abs_le H.lo)).trans hv.1.le,
      hv.2.le.trans ((le_abs_self H.hi).trans (le_max_right _ _))⟩
  have hop (p : Point) :=
    reconstructionConeProbe_operator A.a alpha beta gamma p
  have hbd (p : Point) (hp : p.velocity 0 ∈ H.carrier) :
      |forwardScalarOperator A.a phi p| ≤ C * 2 := by
    rw [hop, abs_mul, abs_of_nonneg (reconstructionConeTransition_deriv_bounds _).1]
    apply mul_le_mul _ (reconstructionConeTransition_deriv_bounds _).2.1
      (reconstructionConeTransition_deriv_bounds _).1 hC
    exact (abs_add_le _ _).trans (add_le_add le_rfl (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hv _ hp) (abs_nonneg _)))
  have hi := strip_identity_bounded_smooth_of_realization hH hlam hLam A H E hE T e phi
    (reconstructionConeProbe_smooth alpha beta gamma) (by
      refine ⟨max 1 (C * 2), fun p hp => ?_⟩
      constructor
      · change |expNegInvGlue (rho p)| ≤ _
        rw [abs_of_nonneg (expNegInvGlue.nonneg _)]
        exact (reconstructionConeTransition_bound _).2.trans (le_max_left _ _)
      · exact (hbd p hp).trans (le_max_right _ _))
  have hpn : ∀ p, 0 ≤ phi p := fun p => expNegInvGlue.nonneg _
  have hint : Integrable phi Ω := by
    apply Integrable.mono' (integrable_const (1 : ℝ))
      ((reconstruction_smooth_physical_continuous phi
        (reconstructionConeProbe_smooth _ _ _)).measurable.aestronglyMeasurable)
    exact Eventually.of_forall (fun p => by
      rw [norm_eq_abs, abs_of_nonneg (hpn p)]
      exact (reconstructionConeTransition_bound _).2)
  have hkn : forwardScalarOperator A.a phi ≤ᵐ[Γ] 0 := by
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T e] with p hp
    rw [hop]
    exact mul_nonpos_of_nonpos_of_nonneg ((hdir _ hp.2).trans (neg_nonpos.mpr hdelta.le))
      (reconstructionConeTransition_deriv_bounds _).1
  have hpos := integral_nonneg_of_ae (μ := Ω) (Eventually.of_forall hpn)
  have hneg := integral_nonpos_of_ae hkn
  have hzero : phi e.1 = 0 := by
    change expNegInvGlue (reconstructionConeCoordinate alpha beta gamma e.1) = 0
    rw [he]
    exact expNegInvGlue.zero
  change phi e.1 = (∫ p, phi p ∂Ω) - (∫ p, forwardScalarOperator A.a phi p ∂Γ) at hi
  rw [hzero] at hi
  have hφint : (∫ p, phi p ∂Ω) = 0 := by linarith
  have hkint : (∫ p, forwardScalarOperator A.a phi p ∂Γ) = 0 := by linarith
  constructor
  · have hz := (integral_eq_zero_iff_of_nonneg hpn hint).mp hφint
    filter_upwards [hz] with p hp
    exact expNegInvGlue.zero_iff_nonpos.mp hp
  · have hdc : Continuous (deriv expNegInvGlue) :=
      (expNegInvGlue.contDiff : ContDiff ℝ (⊤ : ℕ∞) expNegInvGlue).continuous_deriv (by simp)
    have hrho : Continuous rho :=
      ((continuous_const.mul continuous_time).add
        (continuous_const.mul ((continuous_apply 0).comp continuous_position))).add continuous_const
    have hmeas : AEStronglyMeasurable (forwardScalarOperator A.a phi) Γ := by
      have hc : Continuous (fun p : Point => (alpha + p.velocity 0 * beta) *
          deriv expNegInvGlue (rho p)) := (((continuous_const.add
        (((continuous_apply 0).comp continuous_velocity).mul continuous_const)).mul
          (hdc.comp hrho)))
      exact hc.measurable.aestronglyMeasurable.congr
        (Eventually.of_forall (fun p => (hop p).symm))
    have hkintg : Integrable (forwardScalarOperator A.a phi) Γ := by
      apply Integrable.mono' (integrable_const (C * 2)) hmeas
      filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T e] with p hp
      rw [norm_eq_abs]
      exact hbd p hp.2
    have hz := (integral_eq_zero_iff_of_nonneg_ae (by
      filter_upwards [hkn] with p hp; exact neg_nonneg.mpr hp) hkintg.neg).mp
        (by
          change (∫ p, -forwardScalarOperator A.a phi p ∂Γ) = 0
          rw [integral_neg, hkint, neg_zero])
    filter_upwards [hz, stripGreenOfKernel_ae_mem_stripPast H E.2 T e] with p hp hs
    by_contra hposrho
    have hdr := (reconstructionConeTransition_deriv_bounds (rho p)).2.2 (not_le.mp hposrho)
    have hcoef := (hdir _ hs.2).trans_lt (neg_neg_of_pos hdelta)
    have hn := mul_neg_of_neg_of_pos hcoef hdr
    rw [← hop] at hn
    change -forwardScalarOperator A.a phi p = 0 at hp
    linarith
end

section
open Set MeasureTheory Filter
open scoped Topology
/-- A nonpositive transport direction gives closed-cone support for both actual measures. -/
theorem reconstruction_transport_cone_ae (T : ℝ) (e : StripPole H (T : WithTop ℝ))
    (alpha beta gamma : ℝ)
    (he : reconstructionConeCoordinate alpha beta gamma e.1 = 0)
    (hdir : ∀ v ∈ H.carrier, alpha + v * beta ≤ 0) :
    (∀ᵐ p ∂stripExitOfRealization hH hlam hLam A H E hE T e,
      reconstructionConeCoordinate alpha beta gamma p ≤ 0) ∧
    ∀ᵐ p ∂stripGreenOfKernel H E.2 T e, reconstructionConeCoordinate alpha beta gamma p ≤ 0 := by
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp only [r]; positivity
  have hn (n : ℕ) := reconstruction_strict_transport_cone_ae hH hlam hLam A H E hE T e
    (alpha - r n) beta (gamma + r n * e.1.time) (r n) (hr n)
    (by dsimp only [reconstructionConeCoordinate] at he ⊢; nlinarith)
    (fun v hv => by have hh := hdir v hv; linarith)
  have hlimit (μ : Measure Point)
      (ha : ∀ n, ∀ᵐ p ∂μ,
        reconstructionConeCoordinate (alpha - r n) beta (gamma + r n * e.1.time) p ≤ 0) :
      ∀ᵐ p ∂μ, reconstructionConeCoordinate alpha beta gamma p ≤ 0 := by
    have hall := ae_all_iff.mpr ha
    filter_upwards [hall] with p hp
    have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have ht : Tendsto (fun n => reconstructionConeCoordinate alpha beta gamma p -
        r n * p.time + r n * e.1.time) atTop
        (𝓝 (reconstructionConeCoordinate alpha beta gamma p)) := by
      simpa only [zero_mul, sub_zero, add_zero] using
        (tendsto_const_nhds.sub (hr0.mul_const p.time)).add (hr0.mul_const e.1.time)
    have hρ : Tendsto (fun n => reconstructionConeCoordinate (alpha - r n) beta
        (gamma + r n * e.1.time) p) atTop
        (𝓝 (reconstructionConeCoordinate alpha beta gamma p)) := by
      apply ht.congr
      intro n
      dsimp only [reconstructionConeCoordinate]
      ring
    exact le_of_tendsto hρ (Eventually.of_forall hp)
  exact ⟨hlimit _ (fun n => (hn n).1), hlimit _ (fun n => (hn n).2)⟩
end

section
open Set MeasureTheory Filter
/-- Both actual measures lie in the literal physical finite-speed cone. -/
theorem strip_cone_ae_of_realization (T : ℝ) (e : StripPole H (T : WithTop ℝ)) :
    (∀ᵐ p ∂stripExitOfRealization hH hlam hLam A H E hE T e,
      |p.position 0 - e.1.position 0| ≤ max |H.lo| |H.hi| * (p.time - e.1.time)) ∧
    ∀ᵐ p ∂stripGreenOfKernel H E.2 T e,
      |p.position 0 - e.1.position 0| ≤ max |H.lo| |H.hi| * (p.time - e.1.time) := by
  let V := max |H.lo| |H.hi|
  have hr := reconstruction_transport_cone_ae hH hlam hLam A H E hE T e
    (-V) 1 (V * e.1.time - e.1.position 0)
    (by dsimp only [reconstructionConeCoordinate]; ring)
    (fun v hv => by
      have hh : v ≤ V := hv.2.le.trans ((le_abs_self H.hi).trans (le_max_right _ _))
      linarith)
  have hl := reconstruction_transport_cone_ae hH hlam hLam A H E hE T e
    (-V) (-1) (V * e.1.time + e.1.position 0)
    (by dsimp only [reconstructionConeCoordinate]; ring)
    (fun v hv => by
      have hh := ((neg_le_neg (le_max_left |H.lo| |H.hi|)).trans
        (neg_abs_le H.lo)).trans hv.1.le
      linarith)
  have hbound (p : Point)
      (hr : reconstructionConeCoordinate (-V) 1 (V * e.1.time - e.1.position 0) p ≤ 0)
      (hl : reconstructionConeCoordinate (-V) (-1) (V * e.1.time + e.1.position 0) p ≤ 0) :
      |p.position 0 - e.1.position 0| ≤ V * (p.time - e.1.time) := by
    dsimp only [reconstructionConeCoordinate] at hr hl
    apply abs_le.mpr
    constructor <;> nlinarith
  constructor
  · filter_upwards [hr.1, hl.1] with p hp hq
    exact hbound p hp hq
  · filter_upwards [hr.2, hl.2] with p hp hq
    exact hbound p hp hq

/-- The finite-horizon Green measure gives zero mass to violations of the physical cone. -/
theorem strip_cone_finite_of_realization
    (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H (T : WithTop ℝ)) :
    stripGreenOfKernel H E.2 T e
      {p | |p.position 0 - e.1.position 0| > max |H.lo| |H.hi| * (p.time - e.1.time)} = 0 := by
  have hh := (strip_cone_ae_of_realization hH hlam hLam A H E hE T e).2
  rw [ae_iff] at hh
  simpa only [not_le] using hh
end

section
open Set MeasureTheory
/-- Finite-horizon zero-set statements pass to the actual infinite-horizon Green measure. -/
theorem reconstruction_green_infinite_zero_of_finite
    (H : Interval) (E : StripEvolution H) (e : StripPole H ⊤)
    (B : Set Point) (hB : MeasurableSet B)
    (hz : ∀ T : ℝ, ∀ hT : e.1.time < T,
      stripGreenOfKernel H E.2 T ⟨e.1, WithTop.coe_lt_coe.mpr hT, e.2.2⟩ B = 0) :
    stripGreenOfKernel H E.2 ⊤ e B = 0 := by
  let t (n : ℕ) := e.1.time + (n : ℝ) + 1
  have ht (n : ℕ) : e.1.time < t n := by grind
  have hzero (n : ℕ) : stripGreenOfKernel H E.2 ⊤ e (B ∩ {p | p.time < t n}) = 0 := by
    have hh := hz (t n) (ht n)
    rw [stripGreenOfKernel_horizonRestriction, Measure.restrict_apply hB] at hh
    exact hh
  have hcover : B = ⋃ n : ℕ, B ∩ {p | p.time < t n} := by
    ext p
    constructor
    · intro hp
      obtain ⟨n, hn⟩ := exists_nat_gt (p.time - e.1.time)
      apply mem_iUnion.mpr
      refine ⟨n, hp, ?_⟩
      change p.time < t n
      linarith
    · intro hp
      rcases mem_iUnion.mp hp with ⟨n, hn⟩
      exact hn.1
  rw [hcover]
  apply le_antisymm _ bot_le
  exact (measure_iUnion_le _).trans (by simp [hzero])

/-- The actual Green measure has finite-speed support for every terminal horizon. -/
theorem strip_cone_of_realization
    (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (T : WithTop ℝ) (e : StripPole H T) :
    stripGreenOfKernel H E.2 T e
      {p | |p.position 0 - e.1.position 0| > max |H.lo| |H.hi| * (p.time - e.1.time)} = 0 := by
  cases T with
  | coe T => exact strip_cone_finite_of_realization hH hlam hLam A H E hE T e
  | top =>
    apply reconstruction_green_infinite_zero_of_finite H E e
    · exact isOpen_lt
        ((continuous_const.mul (continuous_time.sub continuous_const)))
        ((((continuous_apply 0).comp continuous_position).sub continuous_const).abs)
          |>.measurableSet
    · intro T hT
      exact strip_cone_finite_of_realization hH hlam hLam A H E hE T _

/-- The canonical Green measure obeys the same literal physical cone for every horizon. -/
theorem strip_cone
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (T : WithTop ℝ) (e : StripPole H T) :
    stripGreen hH hLE hlam hLam A H T e
      {p | |p.position 0 - e.1.position 0| > max |H.lo| |H.hi| * (p.time - e.1.time)} = 0 :=
  strip_cone_of_realization hH hlam hLam A H _
    (stripEvolution_spec hH hLE hlam hLam A H) T e
end

section
open Set MeasureTheory Filter
open scoped ENNReal
/-- A nonnegative smooth supersolution bounds the actual exit mass of any boundary set
on which it is at least one. The identity used here is proved for the actual measures. -/
theorem stripExitOfRealization_le_supersolution (T : ℝ) (e : StripPole H (T : WithTop ℝ))
    (phi : Point → ℝ)
    (hphi : ContDiff ℝ (⊤ : ℕ∞) (phi ∘ reconstructionPhysicalHomeomorph))
    (hb : ∃ M : ℝ, ∀ p, e.1.time ≤ p.time → p.time ≤ T →
      p.velocity 0 ∈ H.carrier → |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M)
    (hop : ∀ p, e.1.time ≤ p.time → p ∈ stripPast H T →
      forwardScalarOperator A.a phi p ≤ 0)
    (hn : ∀ p, e.1.time ≤ p.time → p.time ≤ T →
      p.velocity 0 ∈ Icc H.lo H.hi → 0 ≤ phi p)
    (B : Set Point) (hB : MeasurableSet B)
    (hbd : ∀ p ∈ B, e.1.time ≤ p.time → p.time ≤ T →
      p.velocity 0 ∈ Icc H.lo H.hi → 1 ≤ phi p) :
    stripExitOfRealization hH hlam hLam A H E hE T e B ≤ ENNReal.ofReal (phi e.1) := by
  let Ω := stripExitOfRealization hH hlam hLam A H E hE T e
  let Γ := stripGreenOfKernel H E.2 T e
  have hi := strip_identity_bounded_smooth_future_of_realization hH hlam hLam A H E hE T e
    phi hphi hb
  have hnonpos : (∫ p, forwardScalarOperator A.a phi p ∂Γ) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T e,
      reconstruction_green_ae_time_gt H E.2 T e] with p hp ht
    exact hop p ht.le hp
  have hΩ := stripExitOfRealization_ae_closed_future hH hlam hLam A H E hE T e
  have hc := reconstruction_smooth_physical_continuous phi hphi
  obtain ⟨M, hM⟩ := hb
  have hint : Integrable phi Ω := by
    apply Integrable.mono' (integrable_const (max M 0)) hc.measurable.aestronglyMeasurable
    filter_upwards [hΩ] with p hp
    rw [norm_eq_abs]
    exact (reconstruction_closed_velocity_slice_bound H phi hc M p hp.2.2
      (fun v hv => (hM ⟨p.time, p.position, fun _ => v⟩ hp.1 hp.2.1 hv).1)).trans
        (le_max_left _ _)
  have hnn : 0 ≤ᵐ[Ω] phi := by
    filter_upwards [hΩ] with p hp
    exact hn p hp.1 hp.2.1 hp.2.2
  calc Ω B = ∫⁻ p, B.indicator 1 p ∂Ω := (lintegral_indicator_one hB).symm
    _ ≤ ∫⁻ p, ENNReal.ofReal (phi p) ∂Ω := by
      apply lintegral_mono_ae
      filter_upwards [hΩ] with p hp
      by_cases hpb : p ∈ B
      · rw [indicator_of_mem hpb, Pi.one_apply]
        exact ENNReal.one_le_ofReal.mpr (hbd p hpb hp.1 hp.2.1 hp.2.2)
      · simp only [indicator_of_notMem hpb, zero_le]
    _ = ENNReal.ofReal (∫ p, phi p ∂Ω) :=
      (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    _ ≤ ENNReal.ofReal (phi e.1) := ENNReal.ofReal_le_ofReal (by
      change phi e.1 = (∫ p, phi p ∂Ω) - (∫ p, forwardScalarOperator A.a phi p ∂Γ) at hi
      linarith)
end

section
open Set MeasureTheory
open scoped ENNReal
section
variable (sMinus T : ℝ) (e : StripPole H (T : WithTop ℝ)) (he : sMinus ≤ e.1.time)
include he

/-- One velocity face has the exponential early-exit estimate supplied by its literal
classical supersolution. Parameters are internal algebraic data, not analytic inputs. -/
theorem reconstruction_early_face_exponential_bound (theta k beta face d : ℝ) (_hk : 0 ≤ k)
    (hbeta : beta ^ 2 = k ^ 2)
    (hface : ∀ v ∈ Icc H.lo H.hi, beta * (v - face) ≤ 0)
    (hd : beta * (e.1.velocity 0 - face) ≤ -k * d) :
    stripExitOfRealization hH hlam hLam A H E hE T e
      {p | p.velocity 0 = face ∧ p.time ≤ sMinus + theta} ≤
        ENNReal.ofReal (exp (Lam * k ^ 2 * theta - k * d)) := by
  let c := Lam * k ^ 2
  let b := sMinus + theta
  let phi := reconstructionExponentialPlane (-c) beta (c * b - beta * face)
  have hLam0 := hlam.trans_le hLam
  have hc := mul_nonneg hLam0.le (sq_nonneg k)
  have hp (p : Point) : phi p = exp (c * (b - p.time) + beta * (p.velocity 0 - face)) := by
    dsimp only [phi, reconstructionExponentialPlane]
    congr 1
    ring
  have hpos (p : Point) : 0 < phi p := by rw [hp]; exact exp_pos _
  have hop (p : Point) : forwardScalarOperator A.a phi p =
      (A.a (p.position 0) (p.velocity 0) - Lam) * k ^ 2 * phi p := by
    rw [reconstructionExponentialPlane_operator, hbeta]
    dsimp only [c]
    ring
  have hpn (p : Point) (ht : e.1.time ≤ p.time) (hv : p.velocity 0 ∈ Icc H.lo H.hi) :
      phi p ≤ exp (c * theta) := by
    rw [hp]
    apply exp_le_exp.mpr
    have hf := hface (p.velocity 0) hv
    have hh : b - p.time ≤ theta := by dsimp only [b]; linarith
    have hh' := mul_le_mul_of_nonneg_left hh hc
    linarith
  have hbound : ∃ M : ℝ, ∀ p, e.1.time ≤ p.time → p.time ≤ T →
      p.velocity 0 ∈ H.carrier → |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M := by
    refine ⟨(1 + c) * exp (c * theta), fun p ht _ hv => ?_⟩
    have hv' : p.velocity 0 ∈ Icc H.lo H.hi := ⟨hv.1.le, hv.2.le⟩
    have hpb := hpn p ht hv'
    have ha := A.bounds (p.position 0) (p.velocity 0)
    have ha0 := hlam.le.trans ha.1
    have hpb0 := (hpos p).le
    constructor
    · rw [abs_of_nonneg hpb0]
      nlinarith [exp_pos (c * theta)]
    · rw [hop, abs_mul, abs_mul, abs_of_nonpos (sub_nonpos.mpr ha.2),
        abs_of_nonneg (sq_nonneg k), abs_of_nonneg hpb0]
      have h1 : -(A.a (p.position 0) (p.velocity 0) - Lam) * k ^ 2 ≤ c := by
        dsimp only [c]
        nlinarith [sq_nonneg k]
      have hh := mul_le_mul h1 hpb hpb0 hc
      nlinarith [exp_pos (c * theta)]
  have hB : MeasurableSet {p : Point | p.velocity 0 = face ∧ p.time ≤ b} :=
    (isClosed_eq ((continuous_apply 0).comp continuous_velocity)
      continuous_const).measurableSet.inter
      (isClosed_le continuous_time continuous_const).measurableSet
  have hmass := stripExitOfRealization_le_supersolution hH hlam hLam A H E hE T e phi
    (reconstructionExponentialPlane_smooth _ _ _) hbound
    (fun p _ _ => by
      rw [hop]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (A.bounds _ _).2) (sq_nonneg k))
        (hpos p).le)
    (fun p _ _ _ => (hpos p).le) _ hB
    (fun p hp' _ _ _ => by
      rw [hp, hp'.1, sub_self, mul_zero, add_zero]
      exact one_le_exp_iff.mpr (mul_nonneg hc (sub_nonneg.mpr hp'.2)))
  apply hmass.trans
  apply ENNReal.ofReal_le_ofReal
  rw [hp]
  apply exp_le_exp.mpr
  have ht : b - e.1.time ≤ theta := by dsimp only [b]; linarith
  have hh := mul_le_mul_of_nonneg_left ht hc
  dsimp only [c] at hh ⊢
  linarith

/-- The actual exit measure satisfies the explicit two-face Gaussian early-exit bound. -/
theorem strip_exit_early_face_of_realization (theta : ℝ) (htheta : 0 < theta) :
    stripExitOfRealization hH hlam hLam A H E hE T e
      {p | p.velocity 0 ∈ frontier H.carrier ∧ p.time ≤ sMinus + theta} ≤
        ENNReal.ofReal (2 * exp
          (-(min (e.1.velocity 0 - H.lo) (H.hi - e.1.velocity 0)) ^ 2 /
            (4 * Lam * theta))) := by
  let d := min (e.1.velocity 0 - H.lo) (H.hi - e.1.velocity 0)
  have hd := lt_min (sub_pos.mpr e.2.2.1) (sub_pos.mpr e.2.2.2)
  have hLam0 := hlam.trans_le hLam
  let k := d / (2 * Lam * theta)
  have hk : 0 < k := div_pos hd (by positivity)
  have hl := reconstruction_early_face_exponential_bound hH hlam hLam A H E hE sMinus T e he
    theta k (-k) H.lo d hk.le (by ring)
    (fun v hv => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le)
      (sub_nonneg.mpr hv.1))
    (by
      have hh := mul_le_mul_of_nonneg_left (min_le_left
        (e.1.velocity 0 - H.lo) (H.hi - e.1.velocity 0)) hk.le
      nlinarith)
  have hr := reconstruction_early_face_exponential_bound hH hlam hLam A H E hE sMinus T e he
    theta k k H.hi d hk.le rfl
    (fun v hv => mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr hv.2))
    (by
      have hh := mul_le_mul_of_nonneg_left (min_le_right
        (e.1.velocity 0 - H.lo) (H.hi - e.1.velocity 0)) hk.le
      nlinarith)
  have hfront (v : ℝ) (hv : v ∈ frontier H.carrier) : v = H.lo ∨ v = H.hi := by
    change v ∈ frontier (Ioo H.lo H.hi) at hv
    rw [frontier_Ioo H.ordered] at hv
    simpa using hv
  let Ω := stripExitOfRealization hH hlam hLam A H E hE T e
  have hsub : {p : Point | p.velocity 0 ∈ frontier H.carrier ∧ p.time ≤ sMinus + theta} ⊆
      {p | p.velocity 0 = H.lo ∧ p.time ≤ sMinus + theta} ∪
        {p | p.velocity 0 = H.hi ∧ p.time ≤ sMinus + theta} := by grind
  have hexp : Lam * k ^ 2 * theta - k * d = -d ^ 2 / (4 * Lam * theta) := by grind
  calc Ω {p | p.velocity 0 ∈ frontier H.carrier ∧ p.time ≤ sMinus + theta}
      ≤ Ω {p | p.velocity 0 = H.lo ∧ p.time ≤ sMinus + theta} +
        Ω {p | p.velocity 0 = H.hi ∧ p.time ≤ sMinus + theta} :=
          (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (exp (Lam * k ^ 2 * theta - k * d)) +
        ENNReal.ofReal (exp (Lam * k ^ 2 * theta - k * d)) := add_le_add hl hr
    _ = _ := by rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, hexp, ← two_mul]
end

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
