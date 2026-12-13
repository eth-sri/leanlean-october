module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.InfiniteHorizonProbability
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.UniversalBarrier

/-! # Compact smooth majorants of velocity intervals -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory

/-! # Smooth primitives for the capacity test -/

section
variable {f : ℝ → ℝ}

/-- A smooth real function has a smooth integral primitive. -/
theorem capacity_primitive_smooth (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    a : ContDiff ℝ (⊤ : ℕ∞) (fun v => ∫ x in a..v, f x) := by
  have hd v :=
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable a v)
      hf.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun v => (hd v).differentiableAt, ?_⟩
  rw [funext fun v => (hd v).deriv]
  exact hf

/-- The cumulative integral of a nonnegative compactly supported function is bounded
by its total integral when its support lies to the right of the starting point. -/
theorem capacity_cumulative_bounds {a}
    (hi : Integrable f volume) (hn : ∀ v, 0 ≤ f v)
    (hs : tsupport f ⊆ Ioi a) v :
    0 ≤ (∫ x in a..v, f x) ∧ (∫ x in a..v, f x) ≤ ∫ x, f x := by
  by_cases hav : a ≤ v
  · rw [intervalIntegral.integral_of_le hav]
    exact ⟨integral_nonneg hn,
      setIntegral_le_integral hi (Filter.Eventually.of_forall hn)⟩
  · have hz : (∫ x in v..a, f x) = 0 := by
      rw [intervalIntegral.integral_of_le (not_le.mp hav).le]
      apply integral_eq_zero_of_ae
      apply (ae_restrict_iff' measurableSet_Ioc).mpr
      exact Filter.Eventually.of_forall fun x hx =>
        image_eq_zero_of_notMem_tsupport (fun ht => (not_lt_of_ge hx.2) (hs ht))
    rw [intervalIntegral.integral_symm, hz, neg_zero]
    exact ⟨le_rfl, integral_nonneg hn⟩

end

/-! # The convex velocity test for strip capacity -/

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic

/-! # Velocity-only tests and their strip bounds -/

/-- The forward operator on a velocity-only test has only its diffusion term. -/
theorem capacity_velocity_operator a Phi p :
    forwardScalarOperator a (fun q => Phi (q.velocity 0)) p =
      a (p.position 0) (p.velocity 0) * deriv (deriv Phi) (p.velocity 0) := by
  rw [forwardScalarOperator, kineticPositionGradient_scalar, kineticVelocityHessian_scalar]
  simp [kineticTimeDerivative]

section
variable {Phi : ℝ → ℝ} (hPhi : ContDiff ℝ (⊤ : ℕ∞) Phi)
include hPhi

/-- Raw physical smoothness of a smooth velocity-only test. -/
theorem capacity_velocity_smooth :
    ContDiff ℝ (⊤ : ℕ∞)
      ((fun q : Point => Phi (q.velocity 0)) ∘ (KineticPoint.equivProd 1).symm) :=
  hPhi.comp ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_snd.snd)

/-- A derivative bound controls differences of the convex test on the closed strip. -/
theorem capacity_test_difference
    {D} (hD : 0 ≤ D) (hd : ∀ v, |deriv Phi v| ≤ D)
    (H : Interval) {x y} (hx : x ∈ Icc H.lo H.hi) (hy : y ∈ Icc H.lo H.hi) :
    |Phi y - Phi x| ≤ D * (H.hi - H.lo) := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun v _ => hPhi.differentiable (by norm_num) v)
    (fun v _ => hd v)
    convex_univ (mem_univ x) (mem_univ y)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hD)
  apply abs_le.mpr
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

end

/-! # Integral control from the genuine bounded strip Green identity -/

/-! # Velocity capacity of the actual finite-strip Green measure -/

/-- Velocity occupation is bounded by strip width times interval length over ellipticity. -/
theorem strip_capacity
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H (T : ℝ)
    e (E : Interval) :
    stripGreen hlam hLam A H T e {p | p.velocity 0 ∈ E.carrier} ≤
      ENNReal.ofReal ((H.hi - H.lo) / lam * (E.hi - E.lo)) := by
  let a := E.lo - (E.hi - E.lo) / 2
  let b := E.hi + (E.hi - E.lo) / 2
  have hsub : Icc E.lo E.hi ⊆ Ioo a b := by
    intro v hv
    dsimp [a, b]
    constructor <;> linarith [E.ordered, hv.1, hv.2]
  obtain ⟨chi, hchi, _hc, hsup, hn, h1⟩ :=
    HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.exists_smooth_cutoff isCompact_Icc
      isOpen_Ioo hsub
  have _hm : (∫ v, chi v) ≤ 2 * (E.hi - E.lo) := by
    have hi : Integrable chi volume := hchi.continuous.integrable_of_hasCompactSupport _hc
    rw [(setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun v hv => image_eq_zero_of_notMem_tsupport (fun ht => hv (hsup ht)))).symm]
    have _hm := integral_mono (hi.restrict (s := Ioo a b)) (integrable_const (1 : ℝ))
      (fun v => (hn v).2)
    have hab : 0 ≤ b - a := by dsimp [a, b]; linarith [E.ordered]
    have hv : (∫ _v in Ioo a b, (1 : ℝ)) = b - a := by
      simp [integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ,
        Real.volume_Ioo, ENNReal.toReal_ofReal hab]
    rw [hv] at _hm
    exact _hm.trans_eq (by ring)
  let a := E.lo - (E.hi - E.lo) / 2
  let F := fun v => 2 * (∫ x in a..v, chi x) - ∫ x, chi x
  let Phi := fun v => ∫ x in 0..v, F x
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    (contDiff_const.mul (capacity_primitive_smooth hchi a)).sub contDiff_const
  have hdF v : HasDerivAt F (2 * chi v) v := by
    exact ((intervalIntegral.integral_hasDerivAt_right
      (hchi.continuous.intervalIntegrable a v)
      hchi.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hchi.continuous.continuousAt).const_mul 2).sub_const _
  have hdPhi v :=
    intervalIntegral.integral_hasDerivAt_right (hF.continuous.intervalIntegrable 0 v)
      hF.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuous.continuousAt
  have he := funext fun v => (hdPhi v).deriv
  have hPhi := capacity_primitive_smooth hF 0
  have hsecond : ∀ v, deriv (deriv Phi) v = 2 * chi v := by
    intro v
    rw [he]
    exact (hdF v).deriv
  have hd : ∀ v, |deriv Phi v| ≤ 2 * (E.hi - E.lo) := by
    intro v
    rw [he]
    obtain ⟨hlo, hhi⟩ := capacity_cumulative_bounds (hchi.continuous.integrable_of_hasCompactSupport _hc) (fun x => (hn x).1) (fun x hx => (hsup hx).1) v
    have ht : 0 ≤ ∫ x, chi x := integral_nonneg (fun x => (hn x).1)
    apply abs_le.mpr
    constructor <;> linarith
  let Γ := stripGreen hlam hLam A H T e
  let U : Set Point := {p | p.velocity 0 ∈ E.carrier}
  have hU : MeasurableSet U :=
    isOpen_Ioo.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable
  have hfin : IsFiniteMeasure Γ := by infer_instance
  let g : Point → ℝ := fun p => 2 * A.a (p.position 0) (p.velocity 0) * chi (p.velocity 0)
  have hgn p : 0 ≤ g p :=
    mul_nonneg (mul_nonneg (by norm_num)
      (hlam.trans_le (A.bounds _ _).1).le) (hn _).1
  have hgb p : |g p| ≤ 2 * Lam := by
    rw [abs_of_nonneg (hgn p)]
    nlinarith [(A.bounds (p.position 0) (p.velocity 0)).1,
      (A.bounds (p.position 0) (p.velocity 0)).2, (hn (p.velocity 0)).1,
      (hn (p.velocity 0)).2]
  have hi : Integrable g Γ := by
    apply Integrable.mono' (integrable_const (2 * Lam)) ((continuous_const.mul (A.smooth.continuous.comp
      (((continuous_apply 0).comp continuous_position).prodMk
        ((continuous_apply 0).comp continuous_velocity)))).mul
      (hchi.continuous.comp ((continuous_apply 0).comp continuous_velocity))).measurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall hgb
  have hind : Integrable (U.indicator (fun _p => 2 * lam)) Γ :=
    (integrable_const _).indicator hU
  have hlow : 2 * lam * (Γ U).toReal ≤ ∫ p, g p ∂Γ := by
    calc
      _ = ∫ p, U.indicator (fun _p => 2 * lam) p ∂Γ := by
        rw [integral_indicator_const _ hU, Measure.real, smul_eq_mul]
        ring
      _ ≤ _ := integral_mono hind hi (fun p => by
        by_cases hp : p ∈ U
        · dsimp [g]
          rw [indicator_of_mem hp, show chi (p.velocity 0) = 1 from
            h1 _ ⟨hp.1.le, hp.2.le⟩]
          nlinarith [(A.bounds (p.position 0) (p.velocity 0)).1]
        · rw [indicator_of_notMem hp]
          exact hgn p)
  have hupper :
    (∫ p, 2 * A.a (p.position 0) (p.velocity 0) * chi (p.velocity 0)
    ∂stripGreen hlam hLam A H T e) ≤ 2 * (E.hi - E.lo) * (H.hi - H.lo) := by
    let D := 2 * (E.hi - E.lo)
    have hD : 0 ≤ D := by linarith [E.ordered]
    let phi : Point → ℝ := fun p => Phi (p.velocity 0)
    let Ω := stripExit hlam hLam A H T e
    have hdiff v (hv : v ∈ Icc H.lo H.hi) :=
      capacity_test_difference hPhi hD hd H ⟨e.2.2.1.le, e.2.2.2.le⟩ hv
    have hbound v (hv : v ∈ Icc H.lo H.hi) :
        |Phi v| ≤ |Phi (e.1.velocity 0)| + D * (H.hi - H.lo) := by
      have h := abs_add_le (Phi v - Phi (e.1.velocity 0)) (Phi (e.1.velocity 0))
      rw [sub_add_cancel] at h
      linarith [hdiff v hv]
    have hop p : forwardScalarOperator A.a phi p =
        2 * A.a (p.position 0) (p.velocity 0) * chi (p.velocity 0) := by
      rw [capacity_velocity_operator, hsecond]
      ring
    have hLam0 := (hlam.trans_le hLam).le
    have hsrc p :
        |forwardScalarOperator A.a phi p| ≤ 2 * Lam := by
      rw [hop, abs_of_nonneg]
      · nlinarith [(A.bounds (p.position 0) (p.velocity 0)).2,
          (A.bounds (p.position 0) (p.velocity 0)).1, (hn (p.velocity 0)).1,
          (hn (p.velocity 0)).2]
      · exact mul_nonneg (mul_nonneg (by norm_num)
          (hlam.trans_le (A.bounds (p.position 0) (p.velocity 0)).1).le)
          (hn (p.velocity 0)).1
    have hid := strip_identity_bounded_smooth hlam hLam A H T e phi
      (capacity_velocity_smooth hPhi) (by
        refine ⟨|Phi (e.1.velocity 0)| + D * (H.hi - H.lo) + 2 * Lam, ?_⟩
        intro p hv
        have hv' : p.velocity 0 ∈ Icc H.lo H.hi := ⟨hv.1.le, hv.2.le⟩
        exact ⟨by linarith [hbound _ hv'],
          by linarith [hsrc p, abs_nonneg (Phi (e.1.velocity 0)),
            mul_nonneg hD (sub_pos.mpr H.ordered).le]⟩)
    have hΩ : ∀ᵐ p ∂Ω, p.velocity 0 ∈ Icc H.lo H.hi := by
      filter_upwards [stripExitOfRealization_ae_closed_future hlam hLam A H _
        (stripEvolution_spec hlam hLam A H) T e] with p hp'
      exact hp'.2.2
    have hi : Integrable phi Ω := by
      apply Integrable.mono' (integrable_const
        (|Phi (e.1.velocity 0)| + D * (H.hi - H.lo)))
        (hPhi.continuous.comp ((continuous_apply 0).comp continuous_velocity)).measurable.aestronglyMeasurable
      filter_upwards [hΩ] with p hp'
      exact hbound _ hp'
    have hupper : (∫ p, phi p ∂Ω) ≤ Phi (e.1.velocity 0) + D * (H.hi - H.lo) := by
      calc
        _ ≤ ∫ _p, Phi (e.1.velocity 0) + D * (H.hi - H.lo) ∂Ω :=
          integral_mono_ae hi (integrable_const _) (by
            filter_upwards [hΩ] with p hp'
            linarith [le_abs_self (Phi (p.velocity 0) - Phi (e.1.velocity 0)), hdiff _ hp'])
        _ = _ := by simp
    rw [funext hop] at hid
    change Phi (e.1.velocity 0) = _ at hid
    linarith
  have hnon :=
    mul_nonneg (div_nonneg (sub_pos.mpr H.ordered).le hlam.le)
      (sub_pos.mpr E.ordered).le
  refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top Γ U) hnon).mpr ?_
  have heq : (H.hi - H.lo) / lam * (E.hi - E.lo) * lam =
      (H.hi - H.lo) * (E.hi - E.lo) := by field_simp
  have hmul : (Γ U).toReal * lam ≤
      (H.hi - H.lo) / lam * (E.hi - E.lo) * lam := by nlinarith
  nlinarith

/-! # No velocity atoms in the actual killed Green measure -/

/-! # Capacity in the source's forward-cylinder velocity strip -/

/-- The velocity interval of the forward cylinder. -/
def capacityCylinderInterval (Z0 : Point) (R : ℝ) (hR : 0 < R) : Interval :=
  ⟨Z0.velocity 0 - R, Z0.velocity 0 + R, by linarith⟩

/-- Every forward-cylinder point is an interior pole of its velocity strip. -/
def capacityCylinderPole (Z0 P : Point) (R : ℝ) (hR : 0 < R)
    (hP : P ∈ forwardCylinder Z0 R hR) :
    StripPole (capacityCylinderInterval Z0 R hR) (↑(Z0.time + R ^ 2) : WithTop ℝ) := by
  refine ⟨P, WithTop.coe_lt_coe.mpr hP.2.1, ?_⟩
  have hn := (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hP.2.2.1
  have hc := (PDE.abs_apply_le_vecEuclideanNorm (P.velocity - Z0.velocity) 0).trans_lt hn
  simp only [Pi.sub_apply] at hc
  obtain ⟨hl, hu⟩ := abs_lt.mp hc
  change Z0.velocity 0 - R < P.velocity 0 ∧ P.velocity 0 < Z0.velocity 0 + R
  constructor <;> linarith

/-- Exact velocity slices have zero mass in the forward-cylinder velocity strip. -/
theorem cylinder_strip_velocity_slice_zero
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) Z0 P R hR
    hP v :
    stripGreen hlam hLam A (capacityCylinderInterval Z0 R hR)
      (Z0.time + R ^ 2) (capacityCylinderPole Z0 P R hR hP) {p | p.velocity 0 = v} = 0 :=
  by
    let H := capacityCylinderInterval Z0 R hR
    let T := Z0.time + R ^ 2
    let e := capacityCylinderPole Z0 P R hR hP
    let Γ := stripGreen hlam hLam A H T e
    let S : Set Point := {p | p.velocity 0 = v}
    let C := (H.hi - H.lo) / lam
    have hC : 0 < C := div_pos (sub_pos.mpr H.ordered) hlam
    by_contra hz
    have hm :=
      ENNReal.toReal_pos (by positivity) (measure_ne_top Γ S)
    let d := (Γ S).toReal / (4 * C)
    have hd : 0 < d := div_pos hm (by positivity)
    let E : Interval := ⟨v - d, v + d, by linarith⟩
    have hcap := (measure_mono (by
      intro p hp
      change p.velocity 0 = v at hp
      change _ ∧ p.velocity 0 < v + d
      rw [hp]
      constructor <;> linarith)).trans (strip_capacity hlam hLam A H T e E)
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcap
    rw [ENNReal.toReal_ofReal (mul_nonneg hC.le (by linarith))] at hr
    change (Γ S).toReal ≤ _ at hr
    have he : C * ((v + d) - (v - d)) = (Γ S).toReal / 2 := by
      dsimp [d]
      field_simp
      ring
    linarith

open SectionTwo TheoremA Evolution

/-! # The unique actual normalized case-I killed evolution of the position clock -/

/-- The fixed normalized active interval, with the source's exact endpoints. -/
def clockNormalizedInterval : Interval := ⟨-3 / 4, 3 / 4, by norm_num⟩

section
variable {lam Lam : ℝ}

/-- Realization of the literal globally extended normalized coefficient and drift. -/
def IsClockEvolution (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point)
    (E : StripEvolution clockNormalizedInterval) : Prop :=
  RealizesTerminalEvolution (intervalDomain clockNormalizedInterval) (fun _ => 0)
    (intervalDomain_measurable clockNormalizedInterval)
    (zIndependentCoefficient (c.extendedCoefficient lam A.a e)) c.extendedVectorDrift E.1 E.2

/-- Existence and uniqueness precede the canonical normalized family. -/
theorem existsUnique_clockEvolution (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) c e :
    ∃! E, IsClockEvolution A c e E := by
  obtain ⟨E, hE⟩ : ∃ E, IsClockEvolution A c e E := by
    have hs := c.extended_sourceSetting hlam hLam A e
    obtain ⟨hBs, hBsym, hBell⟩ := sectionTwoCoefficient_fullBounds (3 * lam / 5) (3 * Lam)
      (c.extendedCoefficient lam A.a e) hs.1
    obtain ⟨S, K, hc, -, -, -, -, hi, -, -, -, -, he, hcomp, -, -, -⟩ :=
      exists_terminalEvolution_of_classical 1 (by omega) (3 * lam / 5) (3 * Lam)
        (9 / 25) 9 (by positivity) (by linarith) (by norm_num) (by norm_num)
        (intervalDomain clockNormalizedInterval) (fun _ => 0)
        (zIndependentCoefficient (c.extendedCoefficient lam A.a e)) c.extendedVectorDrift
        (intervalDomain_admissible clockNormalizedInterval) (zeroCurve_piecewiseC1 1)
        hBs hBsym hBell hs.2.1 hs.2.2.2.2.1.1 hs.2.2.2.2.1.2
    exact ⟨(S, K), hc, hi, he, hcomp⟩
  exact ⟨E, hE, fun E' hE' => by
      obtain ⟨hS, hK⟩ := terminalEvolution_unique (intervalDomain clockNormalizedInterval)
        (fun _ => 0) (intervalDomain_admissible clockNormalizedInterval)
        (zIndependentCoefficient (c.extendedCoefficient lam A.a e)) c.extendedVectorDrift
        E'.1 E.1 E'.2 E.2 hE' hE
      exact Prod.ext hS hK⟩

/-- The actual normalized clock evolution, selected only from its proved unique characterization. -/
def clockEvolution (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) :
    StripEvolution clockNormalizedInterval :=
  (existsUnique_clockEvolution hlam hLam A c e).exists.choose

/-- The selected clock pair realizes exactly the extended case-I coefficient and drift. -/
theorem clockEvolution_spec hlam hLam
    (A : SmoothAutonomous lam Lam) c e :
    IsClockEvolution A c e (clockEvolution hlam hLam A c e) :=
  (existsUnique_clockEvolution hlam hLam A c e).exists.choose_spec

end

open scoped Topology

/-! # Literal late-time vanishing of actual compact-source Duhamel potentials -/

/-! # The native normalized smoothness in literal scalar clock coordinates -/

/-- Smooth native normalized potentials are smooth in literal physical scalar coordinates. -/
theorem clock_native_smooth_to_scalar (u : Point → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ evolutionHomeomorph 1)
      {x : EvolutionVec 1 | (evolutionHomeomorph 1 x).position ∈
        intervalDomain clockNormalizedInterval}) :
    ContDiffOn ℝ (⊤ : ℕ∞) ((u ∘ sectionTwoPoint) ∘ scalarPoint)
      {q : Fin 3 → ℝ | q 2 ∈ normalizedActive} := by
  let c : (Fin 3 → ℝ) → EvolutionVec 1 := fun q =>
    (evolutionProdCLE 1).symm (q 0, fun _ => q 2, fun _ => q 1)
  have hc : ContDiff ℝ (⊤ : ℕ∞) c := (evolutionProdCLE 1).symm.contDiff.comp
    ((contDiff_apply ℝ ℝ (0 : Fin 3)).prodMk
      ((contDiff_pi.mpr (fun _ => contDiff_apply ℝ ℝ 2)).prodMk
        (contDiff_pi.mpr (fun _ => contDiff_apply ℝ ℝ 1))))
  have he q : evolutionHomeomorph 1 (c q) = sectionTwoPoint (scalarPoint q) := by
    apply (KineticPoint.equivProd 1).injective
    change evolutionProdCLE 1 ((evolutionProdCLE 1).symm _) = _
    exact ContinuousLinearEquiv.apply_symm_apply _ _
  have h := hu.comp hc.contDiffOn (by
    intro q hq
    change (evolutionHomeomorph 1 (c q)).position ∈ intervalDomain clockNormalizedInterval
    rw [he, intervalDomain, PDE.mem_oneDimensionalAxisBox_iff]
    exact hq)
  have heq : (u ∘ evolutionHomeomorph 1) ∘ c = (u ∘ sectionTwoPoint) ∘ scalarPoint := by
    funext q
    exact congrArg u (he q)
  rwa [heq] at h

open Parabolic

/-! # Literal operator vanishing on a late zero half-space -/

/-- A native function zero on a late half-space has zero transported operator strictly inside it. -/
theorem clock_transport_operator_zero_after
    B b (u : Point → ℝ)
    R (hz : ∀ p, R ≤ p.time → u p = 0) (p : Point) (hp : R < p.time) :
    transportedForwardOperator B b u p = 0 := by
  have ht : kineticTimeDerivative u p = 0 := by
    have hn : ∀ᶠ t in 𝓝 p.time, R < t := isOpen_Ioi.mem_nhds hp
    have heq : (u ⟨·, p.position, p.velocity⟩) =ᶠ[𝓝 p.time]
        (fun _ => 0) := hn.mono (fun t ht => hz _ ht.le)
    change deriv (u ⟨·, p.position, p.velocity⟩) p.time = 0
    rw [heq.deriv_eq]
    simp
  have hgrad : (kineticPositionGradient u ⟨p.time, ·, p.velocity⟩) =
      fun _ => 0 := by
    funext y
    ext i
    have hi := Fin.eq_zero i
    subst i
    rw [kineticPositionGradient_scalar]
    have heq : (fun v => u ⟨p.time, fun _ => v, p.velocity⟩) = fun _ => 0 :=
      funext (fun _ => hz _ hp.le)
    rw [heq]
    simp
  have hv : diffusedHessian u p 0 0 = 0 := by
    rw [diffusedHessian, hgrad, fderiv_const_apply]
    rfl
  have hx : kineticVelocityGradient u p 0 = 0 := by
    rw [kineticVelocityGradient_scalar]
    have heq : (fun z => u ⟨p.time, p.position, fun _ => z⟩) = fun _ => 0 :=
      funext (fun _ => hz _ hp.le)
    rw [heq]
    simp
  simp only [transportedForwardOperator_apply, matrixContraction, Fin.sum_univ_one,
    PDE.vecDot, ht, hv, hx, mul_zero, add_zero]

/-! # Actual normalized clock source potentials and their global strip equation -/

section
variable {lam Lam : ℝ}

/-- The clock test is the genuine normalized killed Duhamel potential. -/
def clockSourcePotential (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (T : ℝ)
    (f : exitProbeSubmodule) : Point → ℝ :=
  duhamelPotential (clockEvolution hlam hLam A c e).2 T
    (exitProbePhysical f ∘ sectionTwoPoint)

/-- The actual clock test is bounded, smooth on the whole normalized strip, vanishes late,
and solves the literal extended transported equation there. -/
theorem clockSourcePotential_regular hlam hLam
    (A : SmoothAutonomous lam Lam) c e R T (hRT : R < T)
    f (hfn : ∀ p, 0 ≤ exitProbePhysical f p)
    (hs : tsupport (exitProbePhysical f) ⊆
      {p | p.time < T ∧ p.velocity 0 ∈ clockNormalizedInterval.carrier})
    (hz : ∀ p, R ≤ p.time → exitProbePhysical f p = 0) :
    (∃ C, 0 ≤ C ∧ ∀ p,
      |clockSourcePotential hlam hLam A c e T f p| ≤ C) ∧
    ContDiffOn ℝ (⊤ : ℕ∞)
      ((clockSourcePotential hlam hLam A c e T f ∘ sectionTwoPoint) ∘ scalarPoint)
      {q : Fin 3 → ℝ | q 2 ∈ normalizedActive} ∧
    (∀ p, R ≤ p.time → clockSourcePotential hlam hLam A c e T f p = 0) ∧
    (∀ p, p.position ∈ intervalDomain clockNormalizedInterval →
      transportedForwardOperator (zIndependentCoefficient (c.extendedCoefficient lam A.a e))
        c.extendedVectorDrift (clockSourcePotential hlam hLam A c e T f) p =
          -exitProbePhysical f (sectionTwoPoint p)) := by
  let E := clockEvolution hlam hLam A c e
  have hsetting := c.extended_sourceSetting hlam hLam A e
  obtain ⟨hBs, hBsym, hBell⟩ := sectionTwoCoefficient_fullBounds (3 * lam / 5) (3 * Lam)
    (c.extendedCoefficient lam A.a e) hsetting.1
  obtain ⟨⟨-, C, hC, hb⟩, -, hsm, -, hop, -, -, -, -⟩ :=
    kinetic_duhamel (by omega)
      (intervalDomain_admissible clockNormalizedInterval) (zeroCurve_piecewiseC1 1)
      (by positivity : 0 < 3 * lam / 5) (by linarith : 3 * lam / 5 ≤ 3 * Lam)
      (by norm_num : (0 : ℝ) < 9 / 25)
      (zIndependentCoefficient (c.extendedCoefficient lam A.a e)) hBs hBsym hBell
      c.extendedVectorDrift hsetting.2.1 hsetting.2.2.2.2.1 E.1 E.2
      (clockEvolution_spec hlam hLam A c e) T
      (exitProbePhysical f ∘ sectionTwoPoint) (fun p => hfn _)
      (nested_native_probe_raw_smooth f) ((exitProbePhysical_continuous_compact f).2.comp_homeomorph
        (sectionTwoHomeomorph 1))
      (nested_native_probe_source_support clockNormalizedInterval T f hs)
  have hzero : ∀ p, R ≤ p.time → duhamelPotential E.2 T
      (exitProbePhysical f ∘ sectionTwoPoint) p = 0 := by
    intro p hp
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro r hr
    unfold duhamelIntegrand
    split
    · unfold duhamelSourceIntegral
      have hz : (fun w : EvolutionAmbientState 1 => (exitProbePhysical f ∘ sectionTwoPoint) ⟨r, w.1, w.2⟩) = 0 := by
        funext w
        exact (fun q ↦ hz (sectionTwoPoint q)) ⟨r, w.1, w.2⟩ (hp.trans hr.1.le)
      rw [hz]
      simp
    · rfl
  refine ⟨⟨C, hC, hb⟩,
    clock_native_smooth_to_scalar _
      (by
        intro x hx
        by_cases ht : (evolutionHomeomorph 1 x).time < T
        · have hmem : evolutionHomeomorph 1 x ∈
              evolutionPastOpenCylinder (intervalDomain clockNormalizedInterval) (fun _ => 0) T := by
            refine ⟨ht, ?_⟩
            rw [mem_movingDomain_iff, sub_zero]
            exact hx
          exact ((hsm x hmem).contDiffAt
            (((isOpen_duhamelCylinder
              (isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible clockNormalizedInterval))
              (show Continuous (fun _ => 0) from continuous_const) T).preimage (evolutionHomeomorph 1).continuous).mem_nhds hmem)).contDiffWithinAt
        · have hn : ∀ᶠ y in 𝓝 x, R < (evolutionHomeomorph 1 y).time :=
            (isOpen_lt continuous_const (continuous_time.comp (evolutionHomeomorph
              1).continuous)).mem_nhds
              (hRT.trans_le (not_lt.mp ht))
          exact (contDiffAt_const.congr_of_eventuallyEq (hn.mono (fun y hy => hzero _ hy.le))).contDiffWithinAt), hzero, ?_⟩
  intro p hp
  by_cases ht : p.time < T
  · exact hop p ⟨ht, mem_movingDomain_iff.mpr (by simpa using hp)⟩
  · have hRp := hRT.trans_le (not_lt.mp ht)
    exact (clock_transport_operator_zero_after _ _ _ R hzero p hRp).trans
      (by rw [hz (sectionTwoPoint p) hRp.le]; simp)

end

/-! # The genuine normalized Duhamel test satisfies the physical clock equation -/

/-- Local and extended normalized operators agree on the normalized active strip. -/
theorem clock_extended_operator_eq {lam Lam} (A : SmoothAutonomous lam Lam)
    (c : Clock) e (u : Point → ℝ) (p : Point)
    (hp : p.position 0 ∈ normalizedActive) :
    transportedForwardOperator (c.normalizedCoefficient A.a e) c.normalizedDrift u p =
      transportedForwardOperator (zIndependentCoefficient (c.extendedCoefficient lam A.a e))
        c.extendedVectorDrift u p := by
  have hB : fullKineticCoefficientAt (c.normalizedCoefficient A.a e) p =
      fullKineticCoefficientAt (zIndependentCoefficient (c.extendedCoefficient lam A.a e)) p := by
    ext i j
    exact (show c.extendedDiffusion lam A.a e p.time (p.position 0) = c.diffusion A.a e p.time (p.position 0) from by
        have hy' := hp
        simp [Clock.extendedDiffusion,
          clockCutoff_eq_one (abs_lt.mpr
          ⟨by linarith only [hy'.1], hy'.2⟩).le, one_mul,
          sub_self, zero_mul, add_zero]).symm
  have hb : c.normalizedDrift p.position = c.extendedVectorDrift p.position := by
    ext i
    exact (c.extendedDrift_eq hp).symm
  rw [transportedForwardOperator_apply, transportedForwardOperator_apply, hB, hb]

/-- The actual normalized compact-source test obeys the exact physical weighted source equation. -/
theorem clockSourcePotential_physical_equation
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c e R T (hRT : R < T)
    f (hfn : ∀ p, 0 ≤ exitProbePhysical f p)
    (hs : tsupport (exitProbePhysical f) ⊆
      {p | p.time < T ∧ p.velocity 0 ∈ clockNormalizedInterval.carrier})
    (hz : ∀ p, R ≤ p.time → exitProbePhysical f p = 0)
    p (hp : p.velocity 0 ∈ c.active) :
    forwardScalarOperator A.a
      ((clockSourcePotential hlam hLam A c e T f ∘ sectionTwoPoint) ∘ c.map e) p =
        -(|p.velocity 0| / (|c.vbar| * c.r ^ 2)) * exitProbePhysical f (c.map e p) := by
  obtain ⟨-, hsm, -, hop⟩ :=
    clockSourcePotential_regular hlam hLam A c e R T hRT f hfn hs hz
  rw [show forwardScalarOperator A.a ((clockSourcePotential hlam hLam A c e T f ∘ sectionTwoPoint) ∘ c.map e) p = |p.velocity 0| / (|c.vbar| * c.r ^ 2) * transportedForwardOperator (c.normalizedCoefficient A.a e) c.normalizedDrift ((clockSourcePotential hlam hLam A c e T f ∘ sectionTwoPoint) ∘ sectionTwoPoint) (sectionTwoPoint (c.map e p)) from by
      have hmem :=
        (c.mem_active_iff (p.velocity 0)).mp hp
      rw [← c.normalizedOperator_eq_transport]
      exact c.conjugacy_at A.a e p (clockSourcePotential hlam hLam A c e T f ∘ sectionTwoPoint) hp
        (((hsm _ hmem).contDiffAt ((isOpen_Ioo.preimage (continuous_apply 2)).mem_nhds hmem)).of_le (by norm_num))]
  have hi :=
    (c.mem_active_iff (p.velocity 0)).mp hp
  rw [clock_extended_operator_eq A c e _ _ hi]
  have heq : (clockSourcePotential hlam hLam A c e T f ∘ sectionTwoPoint) ∘
      sectionTwoPoint = clockSourcePotential hlam hLam A c e T f := rfl
  rw [heq, hop]
  · rw [sectionTwoPoint_involutive]
    ring
  · rw [intervalDomain, PDE.mem_oneDimensionalAxisBox_iff]
    exact hi

/-! # Compact clock tests have a genuine late cutoff -/

/-! # Genuine continuity and lateral traces of normalized clock tests -/

/-- Past closed-strip continuity and an earlier zero half-space give full closed-strip
  continuity. -/
theorem clock_continuous_of_zero_after (u : Point → ℝ) R T (hRT : R < T)
    (hu : ContinuousOn u {p | p.time ≤ T ∧
      p.position ∈ closure (intervalDomain clockNormalizedInterval)})
    (hz : ∀ p, R ≤ p.time → u p = 0) :
    ContinuousOn u {p | p.position ∈ closure (intervalDomain clockNormalizedInterval)} := by
  intro p hp
  by_cases ht : p.time < T
  · apply (hu p ⟨ht.le, hp⟩).mono_of_mem_nhdsWithin
    have hn : ∀ᶠ q in 𝓝 p, q.time < T :=
      (isOpen_lt continuous_time continuous_const).mem_nhds ht
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hmem
    exact ⟨hq.le, hmem⟩
  · have hn : ∀ᶠ q in 𝓝 p, R < q.time :=
      (isOpen_lt continuous_const continuous_time).mem_nhds (hRT.trans_le (not_lt.mp ht))
    exact (continuousAt_const.congr_of_eventuallyEq (hn.mono (fun q hq => hz q hq.le))).continuousWithinAt

/-- The actual normalized test is continuous on the full closed velocity strip and zero on
both lateral faces; the boundary conclusions come from the genuine Duhamel theorem. -/
theorem clockSourcePotential_boundary
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c e R T (hRT : R < T)
    f (hfn : ∀ p, 0 ≤ exitProbePhysical f p)
    (hs : tsupport (exitProbePhysical f) ⊆
      {p | p.time < T ∧ p.velocity 0 ∈ clockNormalizedInterval.carrier})
    (hz : ∀ p, R ≤ p.time → exitProbePhysical f p = 0) :
    ContinuousOn (clockSourcePotential hlam hLam A c e T f)
      {p | p.position ∈ closure (intervalDomain clockNormalizedInterval)} ∧
    (∀ p, p.position 0 = -3 / 4 ∨ p.position 0 = 3 / 4 →
      clockSourcePotential hlam hLam A c e T f p = 0) := by
  let E := clockEvolution hlam hLam A c e
  have hsetting := c.extended_sourceSetting hlam hLam A e
  obtain ⟨hBs, hBsym, hBell⟩ := sectionTwoCoefficient_fullBounds (3 * lam / 5) (3 * Lam)
    (c.extendedCoefficient lam A.a e) hsetting.1
  obtain ⟨-, -, -, -, -, hc, -, hv, -⟩ :=
    kinetic_duhamel (by omega)
      (intervalDomain_admissible clockNormalizedInterval) (zeroCurve_piecewiseC1 1)
      (by positivity : 0 < 3 * lam / 5) (by linarith : 3 * lam / 5 ≤ 3 * Lam)
      (by norm_num : (0 : ℝ) < 9 / 25)
      (zIndependentCoefficient (c.extendedCoefficient lam A.a e)) hBs hBsym hBell
      c.extendedVectorDrift hsetting.2.1 hsetting.2.2.2.2.1 E.1 E.2
      (clockEvolution_spec hlam hLam A c e) T
      (exitProbePhysical f ∘ sectionTwoPoint) (fun p => hfn _)
      (nested_native_probe_raw_smooth f)
      ((exitProbePhysical_continuous_compact f).2.comp_homeomorph (sectionTwoHomeomorph 1))
      (nested_native_probe_source_support clockNormalizedInterval T f hs)
  refine ⟨clock_continuous_of_zero_after _ R T hRT ?_
    (clockSourcePotential_regular hlam hLam A c e R T hRT
      f hfn hs hz).2.2.1, ?_⟩
  · apply hc.mono
    intro p hp
    refine ⟨hp.1, ?_⟩
    rw [mem_closure_movingDomain_iff, sub_zero]
    exact hp.2
  · intro p hp
    apply hv p
    rw [mem_frontier_movingDomain_iff, sub_zero]
    exact nested_intervalDomain_frontier_of_endpoint clockNormalizedInterval p.position hp

/-! # The literal physical C112 regularity of the clock pullback -/

/-! # Arbitrary almost-everywhere Green properties pass through actual horizon restrictions -/

/-- An almost-everywhere property of all finite Green measures holds for their actual infinite
  limit. -/
theorem stripGreen_infinite_ae_of_finite
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H e
    (P : Point → Prop)
    (hP : ∀ T : ℝ, ∀ ht,
      ∀ᵐ p ∂stripGreen hlam hLam A H T (stripPoleFinite H e T ht), P p) :
    ∀ᵐ p ∂stripGreen hlam hLam A H ⊤ e, P p := by
  let t (n : ℕ) := e.1.time + n + 1
  have ht n : e.1.time < t n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn n := by
    apply (ae_restrict_iff'
      (isOpen_lt continuous_time continuous_const).measurableSet).mp
    exact stripGreen_finite_restrict_infinite hlam hLam A H e (t n) (ht n) ▸ hP (t n) (ht n)
  filter_upwards [ae_all_iff.mpr hn] with p hp
  obtain ⟨n, hn⟩ := exists_nat_gt (p.time - e.1.time)
  apply hp n
  linarith

/-- Actual infinite Green measure is strictly future supported inside the velocity interval. -/
theorem stripGreen_infinite_ae_future_carrier
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H e :
    ∀ᵐ p ∂stripGreen hlam hLam A H ⊤ e,
      e.1.time < p.time ∧ p.velocity 0 ∈ H.carrier := by
  apply stripGreen_infinite_ae_of_finite hlam hLam A H e
  intro T ht
  filter_upwards [reconstruction_green_ae_time_gt H
    (stripEvolution hlam hLam A H).2 T (stripPoleFinite H e T ht),
    stripGreenOfKernel_ae_mem_stripPast H (stripEvolution hlam hLam A H).2 T
      (stripPoleFinite H e T ht)] with p hp hq
  exact ⟨hp, hq.2⟩

/-! # The physical cone forces the position clock to advance -/

/-- The physical active interval on the existing interval carrier. -/
def Clock.activeInterval (c : Clock) : Interval :=
  ⟨c.vbar - 3 * c.r / 4, c.vbar + 3 * c.r / 4, by linarith [c.positive]⟩

/-- Every active velocity advances the normalized position clock at a rate at least one half. -/
theorem Clock.active_ratio_lower (c : Clock) {v} (hv : v ∈ c.active) :
    1 / 2 ≤ v / c.vbar := by
  rcases lt_or_gt_of_ne c.nonzero with hneg | hpos
  · apply (le_div_iff_of_neg hneg).mpr
    have hr := c.radius
    rw [abs_of_neg hneg] at hr
    have hv' := hv.2
    nlinarith
  · apply (le_div_iff₀ hpos).mpr
    have hr := c.radius
    rw [abs_of_pos hpos] at hr
    have hv' := hv.1
    nlinarith

/-- The source's physical forward cone implies a lower bound on elapsed position-clock time. -/
theorem clock_forward_cone_finite
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) (c : Clock) T
    e :
    (∀ᵐ p ∂stripExit hlam hLam A c.activeInterval T e,
      p.time - e.1.time ≤ 2 * c.r ^ 2 * (c.map e.1 p).time) ∧
    ∀ᵐ p ∂stripGreen hlam hLam A c.activeInterval T e,
      p.time - e.1.time ≤ 2 * c.r ^ 2 * (c.map e.1 p).time := by
  have hh := reconstruction_transport_cone_ae hlam hLam A c.activeInterval
    (stripEvolution hlam hLam A c.activeInterval)
    (stripEvolution_spec hlam hLam A c.activeInterval) T e
    1 (-2 / c.vbar) (2 * e.1.position 0 / c.vbar - e.1.time)
    (by dsimp [reconstructionConeCoordinate]; ring) (fun v hv => by
      have hr := c.active_ratio_lower hv
      have he : v * (-2 / c.vbar) = -2 * (v / c.vbar) := by ring
      linarith)
  have hb p
      (hp : reconstructionConeCoordinate 1 (-2 / c.vbar)
        (2 * e.1.position 0 / c.vbar - e.1.time) p ≤ 0) :
      p.time - e.1.time ≤ 2 * c.r ^ 2 * (c.map e.1 p).time := by
    have he : 2 * c.r ^ 2 * (c.map e.1 p).time =
        2 * (p.position 0 - e.1.position 0) / c.vbar := by
      dsimp [Clock.map]
      field_simp [c.nonzero, ne_of_gt c.positive]
    rw [he]
    have hp' : p.time - e.1.time -
        2 * (p.position 0 - e.1.position 0) / c.vbar ≤ 0 := by
      convert hp using 1
      · dsimp [reconstructionConeCoordinate]
        ring
    linarith
  exact ⟨hh.1.mono hb, hh.2.mono hb⟩

/-! # The autonomous critical source exponent -/

/-- The source threshold is one plus the characterized homogeneous adjoint exponent. -/
def criticalP (ratio : {r : ℝ // 1 ≤ r}) : ℝ :=
  1 + bellmanAdjointExponent ratio.1 ratio.2

/-- The source threshold lies in the half-open interval from three to four. -/
theorem criticalP_bounds ratio :
    3 ≤ criticalP ratio ∧ criticalP ratio < 4 := by
  obtain ⟨hl, hu⟩ := bellmanAdjointExponent_range ratio.1 ratio.2
  unfold criticalP
  constructor <;> linarith only [hl, hu]

/-! # Choice of the autonomous barrier and conjugate density exponents -/

/-! # The explicitly conditional improved cylinder density statement

This is the exact source proposition `p:below-four-density`, not a proved density estimate.
The constant precedes all coefficient, cylinder, and pole data.
-/

/-- The source's improved density assertion for the canonical strip Green measure. -/
def BelowFourDensityStatement : Prop :=
  ∀ (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) (alpha q : ℝ),
    (bellmanAdjointExponent (Lam / lam) ((le_div_iff₀ hlam).2
      (by simpa only [one_mul] using hLam)) - 2 < alpha ∧ alpha < 1) →
    (1 < q ∧ q < (4 - (1 - alpha)) / (3 - (1 - alpha))) →
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam)
      (Z₀ : Point) (R : ℝ) (hR : 0 < R) (P : Point)
      (hP : P ∈ forwardCylinder Z₀ R hR),
      ∃ G : Point → ℝ, Measurable G ∧ (∀ z, 0 ≤ G z) ∧
        (stripGreen hlam hLam A (capacityCylinderInterval Z₀ R hR)
          (Z₀.time + R ^ 2) (capacityCylinderPole Z₀ P R hR hP)).restrict
            (forwardCylinder Z₀ R hR) =
          (volume.restrict (forwardCylinder Z₀ R hR)).withDensity
            (fun z => ENNReal.ofReal (G z)) ∧
        MemLp G (ENNReal.ofReal q) (volume.restrict (forwardCylinder Z₀ R hR)) ∧
        (eLpNorm G (ENNReal.ofReal q)
          (volume.restrict (forwardCylinder Z₀ R hR))).toReal ≤ C * R ^ (6 / q - 4)

/-! # The source improved core-band estimate as an explicit conditional input

Source: companion paper, (8.43).
The constant precedes coefficients, clocks, cylinders, and starting points.
-/

/-- The observation strip with the source's lower and upper time endpoints. -/
def densityObservationStrip (Z₀ : Point) (R : ℝ) (hR : 0 < R) : Set Point :=
  {z | Z₀.time < z.time ∧ z.time < Z₀.time + R ^ 2 ∧
    z.velocity 0 ∈ (capacityCylinderInterval Z₀ R hR).carrier}

/-- The improved band estimate for arbitrary starting velocities after first arrival. -/
def BelowFourBandStatement : Prop :=
  ∀ (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) (alpha q : ℝ),
    (bellmanAdjointExponent (Lam / lam) ((le_div_iff₀ hlam).2
      (by simpa only [one_mul] using hLam)) - 2 < alpha ∧ alpha < 1) →
    (1 < q ∧ q < 3 / 2) →
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock)
      (Z₀ : Point) (R : ℝ) (hR : 0 < R) (P : Point)
      (hP : P ∈ forwardCylinder Z₀ R hR),
      |c.vbar| = 2 * c.r → c.r ≤ 6 * R →
      ∃ G : Point → ℝ, Measurable G ∧ (∀ z, 0 ≤ G z) ∧
        (stripGreen hlam hLam A (capacityCylinderInterval Z₀ R hR)
          (Z₀.time + R ^ 2) (capacityCylinderPole Z₀ P R hR hP)).restrict
            {z | z.velocity 0 ∈ c.core} =
          (volume.restrict (densityObservationStrip Z₀ R hR)).withDensity
            (fun z => ENNReal.ofReal (G z)) ∧
        MemLp G (ENNReal.ofReal q)
          (volume.restrict (densityObservationStrip Z₀ R hR)) ∧
        (eLpNorm G (ENNReal.ofReal q)
          (volume.restrict (densityObservationStrip Z₀ R hR))).toReal ≤
          (C * R ^ (6 - 4 * q) *
            (c.r / R) ^ (4 - 3 * q + (1 - alpha) * (q - 1))) ^ (1 / q)

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
