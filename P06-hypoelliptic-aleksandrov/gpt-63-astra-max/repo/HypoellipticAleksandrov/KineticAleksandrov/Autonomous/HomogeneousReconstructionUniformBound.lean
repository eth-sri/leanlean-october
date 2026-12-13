module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ExitMeasureProbability
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.BoundedSourceInterior
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Topology.TietzeExtension

/-! # A bounded smooth increasing cone probe with positive derivative on the positive axis -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Real

theorem coneProbe_le_one (x : ℝ) : expNegInvGlue x ≤ 1 := by
  unfold expNegInvGlue
  split
  · exact zero_le_one
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (by linarith)))

/-- The exact derivative of the cone transition. -/
theorem reconstructionConeTransition_deriv x :
    deriv expNegInvGlue x = x⁻¹ ^ 2 * expNegInvGlue x := by
  simpa using (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x).deriv

/-- The derivative is bounded and strictly positive exactly on the positive axis. -/
theorem reconstructionConeTransition_deriv_bounds x :
    0 ≤ deriv expNegInvGlue x ∧ deriv expNegInvGlue x ≤ 2 ∧
      (0 < x → 0 < deriv expNegInvGlue x) := by
  rw [reconstructionConeTransition_deriv]
  refine ⟨mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg x), ?_, ?_⟩
  · by_cases hx : x ≤ 0
    · rw [expNegInvGlue.zero_of_nonpos hx, mul_zero]
      norm_num
    · have hh := Real.pow_div_factorial_le_exp x⁻¹ (inv_pos.mpr (not_le.mp hx)).le 2
      norm_num only [Nat.factorial, Nat.cast_ofNat] at hh
      have hm := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-x⁻¹)).le
      rw [expNegInvGlue, ite_eq_right hx]
      have he : Real.exp x⁻¹ * Real.exp (-x⁻¹) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith
  · intro hx
    exact mul_pos (sq_pos_of_pos (inv_pos.mpr hx)) (expNegInvGlue.pos_of_pos hx)

open HypoellipticAleksandrov Parabolic
open SectionTwo TheoremA Evolution

/-! # Exact kinetic calculus for smooth functions of affine transport coordinates -/

/-- The affine transport coordinate used to detect finite-speed violations. -/
def reconstructionConeCoordinate (alpha beta gamma : ℝ) (p : Point) : ℝ :=
  alpha * p.time + beta * p.position 0 + gamma

/-- Composition with the cone transition is a genuine globally smooth physical test. -/
theorem reconstructionConeProbe_smooth alpha beta gamma :
    ContDiff ℝ (⊤ : ℕ∞) ((expNegInvGlue ∘ reconstructionConeCoordinate alpha beta gamma) ∘
      reconstructionPhysicalHomeomorph) := by
  apply expNegInvGlue.contDiff.comp
  exact ((contDiff_const.mul (Evolution.timeCoord 1).contDiff).add
    (contDiff_const.mul ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp
      (transportedCoord 1).contDiff))).add contDiff_const

open Set MeasureTheory Filter

/-! # Vanishing of both actual measures beyond every strict transport cone -/

/-- A strict negative transport direction kills both actual measures on its positive side. -/
theorem reconstruction_strict_transport_cone_ae
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H E
    hE T e
    alpha beta gamma delta (hdelta : 0 < delta)
    (he : reconstructionConeCoordinate alpha beta gamma e.1 = 0)
    (hdir : ∀ v ∈ H.carrier, alpha + v * beta ≤ -delta) :
    (∀ᵐ p ∂stripExitOfRealization hlam hLam A H E hE T e,
      reconstructionConeCoordinate alpha beta gamma p ≤ 0) ∧
    ∀ᵐ p ∂stripGreenOfKernel H E.2 T e, reconstructionConeCoordinate alpha beta gamma p ≤ 0 := by
  let rho := reconstructionConeCoordinate alpha beta gamma
  let phi := expNegInvGlue ∘ rho
  let Ω := stripExitOfRealization hlam hLam A H E hE T e
  let Γ := stripGreenOfKernel H E.2 T e
  let V := max |H.lo| |H.hi|
  let C := |alpha| + V * |beta|
  have hv (v : ℝ) (hv : v ∈ H.carrier) : |v| ≤ V := by
    apply abs_le.mpr
    exact ⟨((neg_le_neg (le_max_left |H.lo| |H.hi|)).trans (neg_abs_le H.lo)).trans hv.1.le,
      hv.2.le.trans ((le_abs_self H.hi).trans (le_max_right _ _))⟩
  have hop (p : Point) :
    forwardScalarOperator A.a (expNegInvGlue ∘ reconstructionConeCoordinate alpha beta gamma) p =
    (alpha + p.velocity 0 * beta) *
      deriv expNegInvGlue (reconstructionConeCoordinate alpha beta gamma p) := by
    have hd x :=
      ((expNegInvGlue.contDiff : ContDiff ℝ (⊤ : ℕ∞) expNegInvGlue).differentiable (by simp) x)
    have ht : kineticTimeDerivative
        (expNegInvGlue ∘ reconstructionConeCoordinate alpha beta gamma) p =
        deriv expNegInvGlue (reconstructionConeCoordinate alpha beta gamma p) * alpha := by
      have hh := (hd _).hasDerivAt.comp p.time
        ((((hasDerivAt_id p.time).const_mul alpha).add_const (beta * p.position 0)).add_const gamma)
      simpa only [kineticTimeDerivative, reconstructionConeCoordinate, Function.comp_apply,
        id_eq, mul_one] using! hh.deriv
    have hx : kineticPositionGradient
        (expNegInvGlue ∘ reconstructionConeCoordinate alpha beta gamma) p 0 =
        deriv expNegInvGlue (reconstructionConeCoordinate alpha beta gamma p) * beta := by
      rw [kineticPositionGradient_scalar]
      have hh := (hd _).hasDerivAt.comp (p.position 0)
        ((((hasDerivAt_id (p.position 0)).const_mul beta).const_add (alpha * p.time)).add_const gamma)
      simpa only [reconstructionConeCoordinate, Function.comp_apply, id_eq, mul_one] using! hh.deriv
    have hv : kineticVelocityHessian
        (expNegInvGlue ∘ reconstructionConeCoordinate alpha beta gamma) p 0 0 = 0 := by
      rw [kineticVelocityHessian_scalar]
      change deriv (deriv (fun _ : ℝ => expNegInvGlue
        (alpha * p.time + beta * p.position 0 + gamma))) (p.velocity 0) = 0
      simp
    unfold forwardScalarOperator
    rw [ht, hx, hv]
    ring
  have hbd (p : Point) (hp : p.velocity 0 ∈ H.carrier) :
      |forwardScalarOperator A.a phi p| ≤ C * 2 := by
    rw [hop, abs_mul, abs_of_nonneg (reconstructionConeTransition_deriv_bounds _).1]
    apply mul_le_mul _ (reconstructionConeTransition_deriv_bounds _).2.1
      (reconstructionConeTransition_deriv_bounds _).1
        (add_nonneg (abs_nonneg _) (mul_nonneg ((abs_nonneg H.lo).trans (le_max_left _ _)) (abs_nonneg _)))
    exact (abs_add_le _ _).trans (add_le_add le_rfl (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hv _ hp) (abs_nonneg _)))
  have hi := strip_identity_bounded_smooth_of_realization hlam hLam A H E hE T e phi
    (reconstructionConeProbe_smooth alpha beta gamma) (by
      refine ⟨max 1 (C * 2), fun p hp => ?_⟩
      constructor
      · change |expNegInvGlue (rho p)| ≤ _
        rw [abs_of_nonneg (expNegInvGlue.nonneg _)]
        exact (coneProbe_le_one _).trans (le_max_left _ _)
      · grind)
  have hpn : ∀ p, 0 ≤ phi p := fun p => expNegInvGlue.nonneg _
  have hkn : forwardScalarOperator A.a phi ≤ᵐ[Γ] 0 := by
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T e] with p hp
    rw [hop]
    exact mul_nonpos_of_nonpos_of_nonneg ((hdir _ hp.2).trans (neg_nonpos.mpr hdelta.le))
      (reconstructionConeTransition_deriv_bounds _).1
  have hpos := integral_nonneg_of_ae (μ := Ω) (Filter.Eventually.of_forall hpn)
  have hneg := integral_nonpos_of_ae hkn
  have hzero : phi e.1 = 0 := by
    change expNegInvGlue (reconstructionConeCoordinate alpha beta gamma e.1) = 0
    rw [he]
    exact expNegInvGlue.zero
  change phi e.1 = _ at hi
  rw [hzero] at hi
  have hkint : (∫ p, forwardScalarOperator A.a phi p ∂Γ) = 0 := by linarith
  constructor
  · filter_upwards [((integral_eq_zero_iff_of_nonneg hpn (by
      apply Integrable.mono' (integrable_const 1)
        ((reconstruction_smooth_physical_continuous phi
          (reconstructionConeProbe_smooth _ _ _)).measurable.aestronglyMeasurable)
      exact Filter.Eventually.of_forall (fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hpn p)]
        exact (coneProbe_le_one _)))).mp (by linarith))] with p hp
    exact expNegInvGlue.zero_iff_nonpos.mp hp
  · have hdc :=
      (expNegInvGlue.contDiff : ContDiff ℝ (⊤ : ℕ∞) expNegInvGlue).continuous_deriv (by simp)
    have hrho : Continuous rho :=
      ((continuous_const.mul continuous_time).add
        (continuous_const.mul ((continuous_apply 0).comp continuous_position))).add continuous_const
    have hkintg : Integrable (forwardScalarOperator A.a phi) Γ := by
      apply Integrable.mono' (integrable_const (C * 2)) ((((continuous_const.add
          (((continuous_apply 0).comp continuous_velocity).mul continuous_const)).mul
            (hdc.comp hrho))).measurable.aestronglyMeasurable.congr
          (Filter.Eventually.of_forall (fun p => (hop p).symm)))
      filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T e] with p hp
      exact hbd p hp.2
    have hz := (integral_eq_zero_iff_of_nonneg_ae (by
      filter_upwards [hkn] with p hp; exact neg_nonneg.mpr hp) hkintg.neg).mp
        (by
          change (∫ p, -forwardScalarOperator A.a phi p ∂Γ) = 0
          rw [integral_neg, hkint, neg_zero])
    filter_upwards [hz, stripGreenOfKernel_ae_mem_stripPast H E.2 T e] with p hp hs
    by_contra hposrho
    have hn := mul_neg_of_neg_of_pos ((hdir _ hs.2).trans_lt (neg_neg_of_pos hdelta))
      ((reconstructionConeTransition_deriv_bounds (rho p)).2.2 (not_le.mp hposrho))
    rw [← hop] at hn
    change -forwardScalarOperator A.a phi p = 0 at hp
    linarith

open scoped Topology

/-! # Removing the strict speed margin from the actual transport cone -/

/-- A nonpositive transport direction gives closed-cone support for both actual measures. -/
theorem reconstruction_transport_cone_ae
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H E
    hE T e
    alpha beta gamma
    (he : reconstructionConeCoordinate alpha beta gamma e.1 = 0)
    (hdir : ∀ v ∈ H.carrier, alpha + v * beta ≤ 0) :
    (∀ᵐ p ∂stripExitOfRealization hlam hLam A H E hE T e,
      reconstructionConeCoordinate alpha beta gamma p ≤ 0) ∧
    ∀ᵐ p ∂stripGreenOfKernel H E.2 T e, reconstructionConeCoordinate alpha beta gamma p ≤ 0 := by
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hr n : 0 < r n := by positivity
  have hn n := reconstruction_strict_transport_cone_ae hlam hLam A H E hE T e
    (alpha - r n) beta (gamma + r n * e.1.time) (r n) (hr n)
    (by dsimp only [reconstructionConeCoordinate] at he ⊢; nlinarith)
    (fun v hv => by have hh := hdir v hv; linarith)
  have hlimit (μ : Measure Point)
      (ha : ∀ n, ∀ᵐ p ∂μ,
        reconstructionConeCoordinate (alpha - r n) beta (gamma + r n * e.1.time) p ≤ 0) :
      ∀ᵐ p ∂μ, reconstructionConeCoordinate alpha beta gamma p ≤ 0 := by
    filter_upwards [ae_all_iff.mpr ha] with p hp
    have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have ht : Tendsto (fun n => reconstructionConeCoordinate alpha beta gamma p -
        r n * p.time + r n * e.1.time) atTop
        (𝓝 (reconstructionConeCoordinate alpha beta gamma p)) := by
      simpa using
        (tendsto_const_nhds.sub (hr0.mul_const p.time)).add (hr0.mul_const e.1.time)
    exact le_of_tendsto (by
      apply ht.congr
      intro n
      dsimp [reconstructionConeCoordinate]
      ring) (Filter.Eventually.of_forall hp)
  simp_all

/-! # Finite speed for the actual finite-horizon Green and exit measures -/

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
include hlam hLam

/-- Both actual measures lie in the literal physical finite-speed cone. -/
theorem strip_cone_ae_of_realization H E
    hE T e :
    (∀ᵐ p ∂stripExitOfRealization hlam hLam A H E hE T e,
      |p.position 0 - e.1.position 0| ≤ max |H.lo| |H.hi| * (p.time - e.1.time)) ∧
    ∀ᵐ p ∂stripGreenOfKernel H E.2 T e,
      |p.position 0 - e.1.position 0| ≤ max |H.lo| |H.hi| * (p.time - e.1.time) := by
  let V := max |H.lo| |H.hi|
  have hr := reconstruction_transport_cone_ae hlam hLam A H E hE T e
    (-V) 1 (V * e.1.time - e.1.position 0)
    (by dsimp [reconstructionConeCoordinate]; ring)
    (fun v hv => by
      have hh : v ≤ V := hv.2.le.trans ((le_abs_self H.hi).trans (le_max_right _ _))
      linarith)
  have hl := reconstruction_transport_cone_ae hlam hLam A H E hE T e
    (-V) (-1) (V * e.1.time + e.1.position 0)
    (by dsimp [reconstructionConeCoordinate]; ring)
    (fun v hv => by
      have hh := ((neg_le_neg (le_max_left |H.lo| |H.hi|)).trans
        (neg_abs_le H.lo)).trans hv.1.le
      linarith)
  have hbound p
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
theorem strip_cone_finite_of_realization H E
    (hE : IsStripEvolution A H E) (T : ℝ) e :
    stripGreenOfKernel H E.2 T e
      {p | |p.position 0 - e.1.position 0| > max |H.lo| |H.hi| * (p.time - e.1.time)} = 0 := by
  have hh := (strip_cone_ae_of_realization hlam hLam A H E hE T e).2
  rw [ae_iff] at hh
  simpa using hh

end

/-! # Physical finite-speed Green support for every finite or infinite horizon -/

/-- Finite-horizon zero-set statements pass to the actual infinite-horizon Green measure. -/
theorem reconstruction_green_infinite_zero_of_finite
    H (E : StripEvolution H) e
    B (hB : MeasurableSet B)
    (hz : ∀ T : ℝ, ∀ hT : e.1.time < T,
      stripGreenOfKernel H E.2 T ⟨e.1, WithTop.coe_lt_coe.mpr hT, e.2.2⟩ B = 0) :
    stripGreenOfKernel H E.2 ⊤ e B = 0 := by
  let t (n : ℕ) := e.1.time + n + 1
  have ht n : e.1.time < t n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hzero n : stripGreenOfKernel H E.2 ⊤ e (B ∩ {p | p.time < t n}) = 0 := by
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
      dsimp only [t]
      linarith
    · intro hp
      simp_all
  rw [hcover]
  apply le_antisymm _ bot_le
  exact (measure_iUnion_le _).trans (by simp [hzero])

/-- The canonical Green measure obeys the same literal physical cone for every horizon. -/
theorem strip_cone
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) H T e :
    stripGreen hlam hLam A H T e
      {p | |p.position 0 - e.1.position 0| > max |H.lo| |H.hi| * (p.time - e.1.time)} = 0 :=
  by
    let E := stripEvolution hlam hLam A H
    cases T with
    | coe T => exact strip_cone_finite_of_realization hlam hLam A H E (stripEvolution_spec hlam hLam A H) T e
    | top =>
      apply reconstruction_green_infinite_zero_of_finite H E e
      · exact isOpen_lt
          (continuous_const.mul (continuous_time.sub continuous_const))
          (((continuous_apply 0).comp continuous_position).sub continuous_const).abs
            |>.measurableSet
      · intro T hT
        exact strip_cone_finite_of_realization hlam hLam A H E (stripEvolution_spec hlam hLam A H) T _

/-! # Closed physical slabs and continuous trace bounds -/

/-- Scalar physical coordinates retain the source's time-position-velocity order. -/
def reconstructionScalarHomeomorph : (ℝ × ℝ × ℝ) ≃ₜ Point :=
  ((Homeomorph.refl ℝ).prodCongr
    (PDE.scalarToVecOneContinuousLinearEquiv.toHomeomorph.prodCongr
      PDE.scalarToVecOneContinuousLinearEquiv.toHomeomorph)).trans
    (KineticPoint.homeomorphProd 1).symm

/-- The full physical closed slab at finite times. -/
def reconstructionClosedSlab (H : Interval) (a T : ℝ) : Set Point :=
  {p | a ≤ p.time ∧ p.time ≤ T ∧ p.velocity 0 ∈ Icc H.lo H.hi}

/-- The closure of a nonempty physical open strip is its literal closed slab. -/
theorem closure_reconstructionStrip H a T (ha : a < T) :
    closure (reconstructionStrip H a T) = reconstructionClosedSlab H a T := by
  let S : Set (ℝ × ℝ × ℝ) := Ioo a T ×ˢ (univ ×ˢ Ioo H.lo H.hi)
  have heq : reconstructionStrip H a T = reconstructionScalarHomeomorph '' S := by
    ext p
    constructor
    · intro hp
      refine ⟨(p.time, p.position 0, p.velocity 0), ⟨⟨hp.1, hp.2.1⟩, mem_univ _, hp.2.2⟩, ?_⟩
      refine KineticPoint.ext rfl ?_ ?_
      · funext i
        fin_cases i
        rfl
      · funext i
        fin_cases i
        rfl
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hq.1.1, hq.1.2, hq.2.2⟩
  rw [heq, ← Homeomorph.image_closure]
  rw [closure_prod_eq, closure_prod_eq, closure_Ioo ha.ne, closure_univ,
    closure_Ioo H.ordered.ne]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq.1.1, hq.1.2, hq.2.2⟩
  · intro hp
    refine ⟨(p.time, p.position 0, p.velocity 0), ⟨⟨hp.1, hp.2.1⟩, mem_univ _, hp.2.2⟩, ?_⟩
    refine KineticPoint.ext rfl ?_ ?_
    · funext i
      fin_cases i
      rfl
    · funext i
      fin_cases i
      rfl

section
variable (H : Interval) {lower a T : ℝ} (ha : lower < a)
include ha

/-- Every closed future slab lies in the regular strip together with its prescribed exit. -/
theorem reconstructionClosedSlab_subset_strip_union_exit :
    reconstructionClosedSlab H a T ⊆ reconstructionStrip H lower T ∪ reconstructionExit H
      lower T := by
  intro p hp
  by_cases ht : p.time = T
  · exact Or.inr (Or.inl ⟨ht, hp.2.2⟩)
  · have hpt := lt_of_le_of_ne hp.2.1 ht
    by_cases hv : p.velocity 0 ∈ H.carrier
    · exact Or.inl ⟨ha.trans_le hp.1, hpt, hv⟩
    · refine Or.inr (Or.inr ⟨ha.trans_le hp.1, hpt, ?_⟩)
      rcases not_and_or.mp hv with hv | hv
      · exact Or.inl (le_antisymm (not_lt.mp hv) hp.2.2.1)
      · exact Or.inr (le_antisymm hp.2.2.2 (not_lt.mp hv))

/-- The original interior bound extends to every closed future slab by the prescribed continuity. -/
theorem reconstruction_closed_slab_test_bound (hT : a < T)
    phi
    (hc : ContinuousOn phi (reconstructionStrip H lower T ∪ reconstructionExit H lower T))
    (M : ℝ) (hM : ∀ p ∈ reconstructionStrip H lower T, |phi p| ≤ M) :
    ∀ p ∈ reconstructionClosedSlab H a T, |phi p| ≤ M := by
  have hcl := closure_reconstructionStrip H a T hT
  intro p hp
  rw [← hcl] at hp
  apply le_on_closure
    (s := reconstructionStrip H a T)
    (fun p hp => hM p ⟨ha.trans hp.1, hp.2⟩)
  · rw [hcl]
    exact (hc.mono (reconstructionClosedSlab_subset_strip_union_exit H ha)).abs
  · exact continuousOn_const
  · exact hp

end

/-! # Native slice regularity of the actual smooth physical homogeneous reconstruction -/

/-- Actual physical joint smoothness gives native slice regularity at every interior point. -/
theorem reconstruction_physical_slice_regular
    (H : Interval) (lower T : ℝ) (u : Point → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ (KineticPoint.equivProd 1).symm)
        (KineticPoint.equivProd 1 '' reconstructionStrip H lower T))
    (p : Point) (hp : sectionTwoPoint p ∈ reconstructionStrip H lower T) :
    IsSliceRegularAt (u ∘ sectionTwoPoint) p := by
  exact reconstruction_slice_regular_of_contDiffOn ((isOpen_reconstructionStrip H lower T).preimage
    (continuous_sectionTwoPoint 1))
    (by
      exact hu.comp ((evolutionProdCLE 1).contDiff.fst.prodMk
        ((evolutionProdCLE 1).contDiff.snd.snd.prodMk (evolutionProdCLE 1).contDiff.snd.fst)).contDiffOn (fun x hx => ⟨reconstructionPhysicalHomeomorph x, hx, rfl⟩)) p hp

/-! # Comparison of smooth homogeneous solutions against a genuine spatial tail barrier -/

/-- Growth comparison controls a homogeneous solution gap by its actual exit discrepancy. -/
theorem reconstruction_homogeneous_gap_le_barrier
    {lam Lam} (hlam : 0 < lam) (A : SmoothAutonomous lam Lam)
    H (lower T : ℝ) (e : StripPole H T) (he : lower < e.1.time)
    (u v : Point → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ (KineticPoint.equivProd 1).symm)
      (KineticPoint.equivProd 1 '' reconstructionStrip H lower T))
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) (v ∘ (KineticPoint.equivProd 1).symm)
      (KineticPoint.equivProd 1 '' reconstructionStrip H lower T))
    (huop : ∀ p ∈ reconstructionStrip H lower T, forwardScalarOperator A.a u p = 0)
    (hvop : ∀ p ∈ reconstructionStrip H lower T, forwardScalarOperator A.a v p = 0)
    (huc : ContinuousOn u (reconstructionStrip H lower T ∪ reconstructionExit H lower T))
    (hvc : ContinuousOn v (reconstructionStrip H lower T ∪ reconstructionExit H lower T))
    Mu Mv
    (hub : ∀ p ∈ reconstructionClosedSlab H e.1.time T, |u p| ≤ Mu)
    (hvb : ∀ p ∈ reconstructionClosedSlab H e.1.time T, |v p| ≤ Mv)
    eps (q : Point → ℝ) (hqc : Continuous q)
    (hqr : ∀ p, IsSliceRegularAt q p) (hqn : ∀ p, 0 ≤ q p)
    (hqo : ∀ p ∈ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T,
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) q p ≤ 0)
    (hbd : ∀ p ∈ stripClosedExit H T, e.1.time ≤ p.time →
      u p - v p ≤ eps + q (sectionTwoPoint p)) :
    u e.1 - v e.1 ≤ eps + q (sectionTwoPoint e.1) := by
  let a := e.1.time
  have hact : ∀ p ∈ movingActiveSlab (intervalDomain H) (fun _ => 0) a T,
      sectionTwoPoint p ∈ reconstructionStrip H lower T := by
    intro p hp
    refine ⟨he.trans_le hp.1, hp.2.1, ?_⟩
    simpa [mem_movingDomain_iff, PDE.mem_translateSet_iff_sub_mem, sub_zero, intervalDomain,
      PDE.mem_oneDimensionalAxisBox_iff, PDE.vecOneCoordinate, Interval.carrier,
      sectionTwoPoint] using hp.2.2
  have hslab : ∀ p ∈ movingClosedSlab (intervalDomain H) (fun _ => 0) a T,
      sectionTwoPoint p ∈ reconstructionClosedSlab H a T := by
    intro p hp
    change _ ∧ p.time ≤ T ∧ p.position 0 ∈ Icc H.lo H.hi
    exact ⟨hp.1, hp.2.1, intervalDomain_closure_bounds H (by
      simpa [mem_closure_movingDomain_iff, sub_zero] using hp.2.2)⟩
  have hur p hp :=
    reconstruction_physical_slice_regular H lower T u hu p (hact p hp)
  have hvr p hp :=
    reconstruction_physical_slice_regular H lower T v hv p (hact p hp)
  have huc' := huc.comp (continuous_sectionTwoPoint 1).continuousOn
    (reconstruction_closedSlab_mapsTo H he)
  have hvc' := hvc.comp (continuous_sectionTwoPoint 1).continuousOn
    (reconstruction_closedSlab_mapsTo H he)
  have hmax := growth_comparison
    (isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H)) continuous_const
    hlam (evolutionCoefficient_bounds A) (identityDrift_bounds 1).1
    (le_refl 0) zero_le_one (a := a) (T := T)
    (u := fun p => u (sectionTwoPoint p) - v (sectionTwoPoint p) - eps - q p)
    ⟨Mu + Mv + |eps|, fun p hp => by
      have h1 := (le_abs_self _).trans (hub _ (hslab p hp))
      have h2 := (neg_le_abs _).trans (hvb _ (hslab p hp))
      have h3 := neg_le_abs eps
      have h4 := hqn p
      linarith⟩
    (((huc'.sub hvc').sub continuousOn_const).sub hqc.continuousOn)
    (fun p hp => ((hur p hp).sub (hvr p hp) |>.sub (IsSliceRegularAt.const eps p)).sub (hqr p))
    (fun p hp => by
      change 0 ≤ viscousTransportedOperator (evolutionCoefficient A.a) (identityDrift 1) 0
        (fun y => (u ∘ sectionTwoPoint) y - (v ∘ sectionTwoPoint) y -
          (fun _ : Point => eps) y - q y) p
      rw [viscousTransportedOperator_sub
        ((hur p hp).sub (hvr p hp) |>.sub (IsSliceRegularAt.const eps p)) (hqr p),
        viscousTransportedOperator_sub ((hur p hp).sub (hvr p hp)) (IsSliceRegularAt.const eps p),
        viscousTransportedOperator_sub (hur p hp) (hvr p hp),
        viscousTransportedOperator_zero, viscousTransportedOperator_zero,
        reconstruction_scalar_operator_swap, reconstruction_scalar_operator_swap,
        huop _ (hact p hp), hvop _ (hact p hp), viscousTransportedOperator_const,
        viscousTransportedOperator_zero]
      have hh := hqo p ⟨hp.2.1, hp.2.2⟩
      linarith)
    (fun p hp hpt => by
      have hvel := intervalDomain_closure_bounds H (by
        simpa [mem_closure_movingDomain_iff, sub_zero] using hp.2.2)
      have hh := hbd (sectionTwoPoint p) (Or.inl ⟨hpt, hvel⟩) hp.1
      rw [sectionTwoPoint_involutive] at hh
      linarith)
    (fun p hp hpf => by
      have hvel := reconstruction_interval_frontier_eq H (by
        simpa [movingDomain] using hpf)
      have hh := hbd (sectionTwoPoint p) (Or.inr ⟨hp.2.1, hvel⟩) hp.1
      rw [sectionTwoPoint_involutive] at hh
      linarith)
  have hp : sectionTwoPoint e.1 ∈ movingClosedSlab (intervalDomain H) (fun _ => 0) a T :=
    ⟨le_rfl, (WithTop.coe_lt_coe.mp e.2.1).le, subset_closure (stripPoleState H T e).2.1⟩
  have hh := hmax _ hp
  rw [sectionTwoPoint_involutive] at hh
  linarith

/-! # Uniform bounds of the actual homogeneous reconstruction on closed future slabs -/

/-- An actual reconstruction satisfying its proved formula and trace continuity remains
uniformly bounded up to every closed future slab. -/
theorem reconstruction_uniform_bound
    H (E : StripEvolution H) {lam Lam} (A : SmoothAutonomous lam Lam)
    (lower T : ℝ) (e : StripPole H T) (he : lower < e.1.time)
    (phi u : Point → ℝ)
    (hphi : IsKineticC112On phi (reconstructionStrip H lower T))
    (hb : ∃ M, ∀ p ∈ reconstructionStrip H lower T,
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M)
    (hformula : ∀ e, lower < e.1.time →
      u e.1 = phi e.1 - ∫ p, -forwardScalarOperator A.a phi p ∂stripGreenOfKernel H E.2 T e)
    (hc : ContinuousOn u (reconstructionStrip H lower T ∪ reconstructionExit H lower T)) :
    ∃ B, 0 ≤ B ∧ ∀ p ∈ reconstructionClosedSlab H e.1.time T, |u p| ≤ B := by
  obtain ⟨g, hg, _⟩ := exists_bounded_reconstruction_source A H lower T phi hphi hb
  obtain ⟨C, hC, hgb⟩ := g.exists_bound
  obtain ⟨M, hM⟩ := hb
  have hLT := he.trans (WithTop.coe_lt_coe.mp e.2.1)
  let B := M + C * (T - lower)
  refine ⟨B,
    add_nonneg ((abs_nonneg _).trans (hM e.1 ⟨he, WithTop.coe_lt_coe.mp e.2.1, e.2.2⟩).1) (mul_nonneg hC (sub_nonneg.mpr hLT.le)), reconstruction_closed_slab_test_bound H he
    (WithTop.coe_lt_coe.mp e.2.1) u hc B ?_⟩
  intro p hp
  let ep : StripPole H T := ⟨p, WithTop.coe_lt_coe.mpr hp.2.1, hp.2.2⟩
  have hAE : g =ᵐ[stripGreenOfKernel H E.2 T ep] fun q => -forwardScalarOperator A.a phi q := by
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T ep,
      reconstruction_green_ae_time_gt H E.2 T ep] with q hq ht
    exact hg q ⟨hp.1.trans ht, hq⟩
  have heq : u p = phi p - stripSourcePotential H E.2 T g p := by
    rw [hformula ep hp.1, stripSourcePotential_eq_green H E.2 T g ep, stripPotentialOfKernel]
    rw [integral_congr_ae hAE]
  rw [heq]
  exact (abs_sub _ _).trans (add_le_add (hM p hp).1 ((reconstruction_potential_abs_le_time H E.2 T g C hC hgb p).trans
    (mul_le_mul_of_nonneg_left (max_le (sub_le_sub_left hp.1.le T) (sub_nonneg.mpr hLT.le)) hC)))

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
