module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.IntegratedVelocity
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ReturnHolderPatch
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.SingularGreenCutoffsBarrierGreenFatou
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! # Source terminal second moments of the canonical full-space kernel -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open HypoellipticAleksandrov MeasureTheory
open scoped ENNReal

/-- The exact deterministic second-moment conditions, with constants 2 and 4/3. -/
theorem terminal_second_moments
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) z T :
    let E := fullSpaceEvolution hlam hLam A
    (∫⁻ w, ENNReal.ofReal ((w.2-z.2)^2) ∂kernelXV E T z) ≤
      ENNReal.ofReal (2*Lam*T) ∧
    (∫⁻ w, ENNReal.ofReal ((w.1-z.1)^2) ∂kernelXV E T z) ≤
      ENNReal.ofReal (2*z.2^2*T^2+4/3*Lam*T^3) := by
  let E := fullSpaceEvolution hlam hLam A
  have hE := fullSpaceEvolution_spec hlam hLam A
  refine ⟨kernelXV_velocity_2_moment hlam A E hE z T, ?_⟩
  apply (kernelXV_position_2_moment hlam A E hE z T).trans
  apply ENNReal.ofReal_le_ofReal
  have hL := hlam.le.trans hLam
  have hh : 0 ≤ z.2^2*(T : ℝ)^2+(2/3)*Lam*(T : ℝ)^3 := by positivity
  linarith only [hh]

/-- Both actual real second moments are integrable, rather than merely total integrals. -/
theorem terminal_second_moments_integrable
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) z T :
    let E := fullSpaceEvolution hlam hLam A
    Integrable (fun w => (w.2-z.2)^2) (kernelXV E T z) ∧
      Integrable (fun w => (w.1-z.1)^2) (kernelXV E T z) := by
  have h := terminal_second_moments hlam hLam A z T
  constructor
  · apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (Filter.Eventually.of_forall (fun w : Z => sq_nonneg (w.2-z.2)))).mp
    exact ne_of_lt (h.1.trans_lt ENNReal.ofReal_lt_top)
  · apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (Filter.Eventually.of_forall (fun w : Z => sq_nonneg (w.1-z.1)))).mp
    exact ne_of_lt (h.2.trans_lt ENNReal.ofReal_lt_top)

open Set Filter

/-! # Fractional endpoint moments from the actual terminal second moments -/

/-- Subunit nonnegative powers are bounded by one plus their argument. -/
theorem subunit_rpow_le_one_add {p x : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx : 0 ≤ x) :
    x ^ p ≤ 1+x := by
  by_cases hx1 : x ≤ 1
  · exact (Real.rpow_le_one hx hx1 hp0).trans (by linarith)
  · have h := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx1) hp1
    rw [Real.rpow_one] at h
    linarith

section
variable {Ω : Type*} [MeasurableSpace Ω] (mu : Measure Ω) [IsProbabilityMeasure mu] (f : Ω → ℝ)
  (hf : Measurable f)
include hf

/-- Jensen's inequality for a fractional power, with integrability proved from the first moment. -/
theorem integral_subunit_rpow_le (hf0 : ∀ x, 0 ≤ f x) (hfi : Integrable f mu)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Integrable (fun x => (f x)^p) mu ∧
      (∫ x, (f x)^p ∂mu) ≤ (∫ x, f x ∂mu)^p := by
  have hpow := by
    apply Integrable.mono' ((integrable_const (1 : ℝ)).add hfi)
      ((Real.continuous_rpow_const hp0).measurable.comp hf).aestronglyMeasurable
    filter_upwards with x
    change ‖f x^p‖ ≤ _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf0 x) _)]
    exact subunit_rpow_le_one_add hp0 hp1 (hf0 x)
  refine ⟨hpow, ?_⟩
  exact (Real.concaveOn_rpow hp0 hp1).le_map_integral
    (Real.continuous_rpow_const hp0).continuousOn isClosed_Ici
    (Eventually.of_forall hf0) hfi hpow

/-- Fractional powers of displacement are controlled by their second moment. -/
theorem integral_abs_rpow_le_second
    (hfi : Integrable (fun x => (f x)^2) mu) {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) :
    Integrable (fun x => |f x|^a) mu ∧
      (∫ x, |f x|^a ∂mu) ≤ (∫ x, (f x)^2 ∂mu)^(a/2) := by
  have hp0 : 0 ≤ a/2 := by linarith
  have hp1 : a/2 ≤ 1 := by linarith
  have he x : (f x^2)^(a/2) = |f x|^a := by
    rw [← sq_abs, ← Real.rpow_natCast_mul (abs_nonneg _) 2]
    congr 1
    ring
  simpa [he] using integral_subunit_rpow_le mu (f ·^2)
    (hf.pow_const 2) (fun _ => sq_nonneg _) hfi hp0 hp1

end

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (z : Z)
  (T : NNReal) {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2)
include ha0 ha2

/-- Actual canonical velocity fractional moments, with no moment hypothesis. -/
theorem terminal_velocity_fractional_moment :
    let E := fullSpaceEvolution hlam hLam A
    Integrable (fun w => |w.2-z.2|^a) (kernelXV E T z) ∧
      (∫ w, |w.2-z.2|^a ∂kernelXV E T z) ≤ (2*Lam*T)^(a/2) := by
  let E := fullSpaceEvolution hlam hLam A
  let : IsProbabilityMeasure (kernelXV E T z) :=
    ⟨kernelXV_mass_one hlam A E (fullSpaceEvolution_spec hlam hLam A) T z⟩
  have hi := (terminal_second_moments_integrable hlam hLam A z T).1
  obtain ⟨hfi, hle⟩ := integral_abs_rpow_le_second (kernelXV E T z)
    (·.2-z.2) (by fun_prop) hi ha0 ha2
  refine ⟨hfi, hle.trans ?_⟩
  apply Real.rpow_le_rpow (integral_nonneg (fun _ => sq_nonneg _)) ?_ (by linarith)
  have h := (terminal_second_moments hlam hLam A z T).1
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun w => sq_nonneg (w.2-z.2)))] at h
  have hL := hlam.le.trans hLam
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

/-- Actual canonical position fractional moments, with no moment hypothesis. -/
theorem terminal_position_fractional_moment :
    let E := fullSpaceEvolution hlam hLam A
    Integrable (fun w => |w.1-z.1|^a) (kernelXV E T z) ∧
      (∫ w, |w.1-z.1|^a ∂kernelXV E T z) ≤
        (2*z.2^2*T^2+4/3*Lam*T^3)^(a/2) := by
  let E := fullSpaceEvolution hlam hLam A
  let : IsProbabilityMeasure (kernelXV E T z) :=
    ⟨kernelXV_mass_one hlam A E (fullSpaceEvolution_spec hlam hLam A) T z⟩
  have hi := (terminal_second_moments_integrable hlam hLam A z T).2
  obtain ⟨hfi, hle⟩ := integral_abs_rpow_le_second (kernelXV E T z)
    (·.1-z.1) (by fun_prop) hi ha0 ha2
  refine ⟨hfi, hle.trans ?_⟩
  apply Real.rpow_le_rpow (integral_nonneg (fun _ => sq_nonneg _)) ?_ (by linarith)
  have h := (terminal_second_moments hlam hLam A z T).2
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun w => sq_nonneg (w.1-z.1)))] at h
  have hL := hlam.le.trans hLam
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

end

/-! # Signed barrier endpoint differences from the source modulus

The modulus and continuous origin extension are the explicit consumed Bellman
conclusions. This theorem proves an endpoint estimate, not a Green identity.
-/

/-- The source modulus controls signed endpoint differences using the actual kernel moments. -/
theorem deterministic_barrier_endpoint_of_modulus
    {lam Lam} hlam hLam
    (alpha B : ℝ) (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1) (hB : 0 ≤ B)
    Phi (hPhi : Continuous Phi)
    (hmod : ∀ z w : Z, |Phi z-Phi w| ≤
      B*(|z.1-w.1|^(alpha/3)+|z.2-w.2|^alpha))
    (A : SmoothAutonomous lam Lam) z T Y :
    let E := fullSpaceEvolution hlam hLam A
    Integrable (fun w => Phi (w.1-Y,w.2)-Phi (z.1-Y,z.2)) (kernelXV E T z) ∧
      (∫ w, |Phi (w.1-Y,w.2)-Phi (z.1-Y,z.2)| ∂kernelXV E T z) ≤
        B*((2*z.2^2*T^2+4/3*Lam*T^3)^(alpha/6)+
          (2*Lam*T)^(alpha/2)) := by
  have hx := terminal_position_fractional_moment hlam hLam A z T
    (a := alpha/3) (by linarith) (by linarith)
  have hv := terminal_velocity_fractional_moment hlam hLam A z T ha0 (by linarith)
  let f := fun w : Z => Phi (w.1-Y,w.2)-Phi (z.1-Y,z.2)
  have hf : Measurable f := by fun_prop
  have hb (w : Z) := by
    simpa using hmod (w.1-Y,w.2) (z.1-Y,z.2)
  have hgi := (hx.1.add hv.1).const_mul B
  have hfi := by
    apply hgi.mono' hf.aestronglyMeasurable
    exact Eventually.of_forall hb
  refine ⟨hfi, ?_⟩
  have he : alpha/3/2 = alpha/6 := by ring
  apply (integral_mono hfi.abs hgi hb).trans
  change (∫ w, B*(|w.1-z.1|^(alpha/3)+|w.2-z.2|^alpha) ∂kernelXV (fullSpaceEvolution hlam hLam A) T z) ≤ _
  rw [integral_const_mul]
  rw [integral_add hx.1 hv.1]
  simpa only [he] using (mul_le_mul_of_nonneg_left (add_le_add hx.2 hv.2) hB)

/-! # Uniform source time power for signed barrier endpoint differences -/

/-- The source velocity restriction gives the cubic position moment scale. -/
theorem position_moment_scale_le {v M T Lam} (hT : 0 ≤ T)
    (hv : |v| ≤ M*Real.sqrt T) :
    2*v^2*T^2+4/3*Lam*T^3 ≤ (2*M^2+4/3*Lam)*T^3 := by
  have hsq := by
    have h := mul_self_le_mul_self (abs_nonneg v) hv
    rw [← pow_two, ← pow_two, sq_abs, mul_pow, Real.sq_sqrt hT] at h
    exact h
  nlinarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg T)]

/-! # Actual regularized Bellman occupation, with every cutoff input discharged -/

open scoped Topology

/-! # Signed terminal endpoint convergence under actual position regularization -/

/-- Actual mollification preserves uniform integrability of signed endpoint differences. -/
theorem barrier_mollifier_endpoint_tendsto
    {lam Lam alpha} hlam hLam
    {phi : Z → ℝ} (h : IsBellmanHomogeneous alpha phi)
    (ha : 0 < alpha) (ha1 : alpha < 1)
    (A : SmoothAutonomous lam Lam) z T Y :
    let E := fullSpaceEvolution hlam hLam A
    Tendsto (fun n =>
      (∫ q, positionConvolution (barrierMollifier n) (bellmanOriginExtension phi)
        (q.1 - Y, q.2) ∂kernelXV E T z) -
      positionConvolution (barrierMollifier n) (bellmanOriginExtension phi) (z.1 - Y, z.2))
      atTop (𝓝 (∫ q, bellmanOriginExtension phi (q.1 - Y, q.2) -
        bellmanOriginExtension phi (z.1 - Y, z.2) ∂kernelXV E T z)) := by
  let E := fullSpaceEvolution hlam hLam A
  have hE := fullSpaceEvolution_spec hlam hLam A
  let : IsProbabilityMeasure (kernelXV E T z) := ⟨kernelXV_mass_one hlam A E hE T z⟩
  obtain ⟨D, hD, hm⟩ := BarrierRegularization.barrier_coordinate_modulus h ha ha1
  let Phi := fun n => positionConvolution (barrierMollifier n) (bellmanOriginExtension phi)
  have hc n :=
    (barrier_position_regularization_joint h ha ha1 _ (barrierMollifier_spec n)).continuous
  have hmod n := positionConvolution_modulus (barrierMollifier n) (barrierMollifier_spec n)
    (bellmanOriginExtension phi) (h.origin_extension_continuous ha) alpha D hD hm
  let f := fun n => fun q : Z => Phi n (q.1 - Y, q.2) - Phi n (z.1 - Y, z.2)
  have hgi := ((terminal_position_fractional_moment hlam hLam A z T
    (a := alpha / 3) (by linarith) (by linarith)).1.add
    (terminal_velocity_fractional_moment hlam hLam A z T ha.le (by linarith)).1).const_mul D
  have hfm n : Measurable (f n) :=
    ((hc n).measurable.comp ((measurable_fst.sub_const Y).prodMk measurable_snd)).sub_const _
  have hfb n (q : Z) := by
    simpa using hmod n (q.1 - Y, q.2) (z.1 - Y, z.2)
  have hlim : Tendsto (∫ q, f · q ∂kernelXV E T z) atTop
      (𝓝 (∫ q, bellmanOriginExtension phi (q.1 - Y, q.2) -
        bellmanOriginExtension phi (z.1 - Y, z.2) ∂kernelXV E T z)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun q : Z => D * (|q.1 - z.1| ^ (alpha / 3) + |q.2 - z.2| ^ alpha)) (fun n => (hfm n).aestronglyMeasurable) hgi
      (fun n => Eventually.of_forall (hfb n))
    filter_upwards with q
    exact (barrier_position_mollifier_tendsto h ha (q.1 - Y, q.2)).sub
      (barrier_position_mollifier_tendsto h ha (z.1 - Y, z.2))
  apply hlim.congr'
  filter_upwards with n
  have hdiff :=
    hgi.mono' (hfm n).aestronglyMeasurable (Eventually.of_forall (hfb n))
  have hi : Integrable (fun q => Phi n (q.1 - Y, q.2)) (kernelXV E T z) := by
    convert hdiff.add (integrable_const (Phi n (z.1 - Y, z.2))) using 1
    funext q
    simp
    ring
  rw [integral_sub hi (integrable_const _), integral_const, smul_eq_mul, measureReal_def,
    kernelXV_mass_one hlam A E hE, ENNReal.toReal_one, one_mul]

/-! # Actual Bellman endpoint estimate with the modulus discharged -/

/-- The homogeneous Bellman barrier has a uniform endpoint bound under the velocity restriction.
The constant precedes the coefficient field, pole, terminal time and position shift. -/
theorem deterministic_barrier_endpoint_uniform
    {lam Lam} hlam hLam
    {alpha} {phi : Z → ℝ} (h : IsBellmanHomogeneous alpha phi)
    (ha : 0 < alpha) (ha1 : alpha < 1) M :
    ∃ C, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) z (T : NNReal) Y,
      |z.2| ≤ M * Real.sqrt T →
      let E := fullSpaceEvolution hlam hLam A
      Integrable (fun w => bellmanOriginExtension phi (w.1 - Y, w.2) -
        bellmanOriginExtension phi (z.1 - Y, z.2)) (kernelXV E T z) ∧
      (∫ w, |bellmanOriginExtension phi (w.1 - Y, w.2) -
        bellmanOriginExtension phi (z.1 - Y, z.2)| ∂kernelXV E T z) ≤
        C * T ^ (alpha / 2) := by
  obtain ⟨B, hB, hb⟩ := BarrierRegularization.barrier_coordinate_modulus h ha ha1
  let D := 2*M^2+4/3*Lam
  let C0 := B*(D^(alpha/6)+(2*Lam)^(alpha/2))
  have hL := hlam.le.trans hLam
  have hC : 0 ≤ C0 := by positivity
  refine ⟨C0+1, by linarith, ?_⟩
  intro A z T Y hv
  have h := deterministic_barrier_endpoint_of_modulus hlam hLam
    alpha B ha.le ha1.le hB (bellmanOriginExtension phi) (h.origin_extension_continuous ha) hb A z T Y
  refine ⟨h.1, h.2.trans ?_⟩
  have hp : 0 ≤ 2*z.2^2*(T : ℝ)^2+4/3*Lam*(T : ℝ)^3 := by positivity
  have hbound := Real.rpow_le_rpow hp (position_moment_scale_le T.property hv)
    (show 0 ≤ alpha/6 by linarith)
  have he : ((T : ℝ)^3)^(alpha/6) = (T : ℝ)^(alpha/2) :=
    (Real.rpow_natCast_mul T.property 3 (alpha/6)).symm.trans
      (congrArg (fun a : ℝ => (T : ℝ)^a) (by ring))
  have hpos : (D*(T : ℝ)^(3 : ℕ))^(alpha/6) = D^(alpha/6)*(T : ℝ)^(alpha/2) :=
    (Real.mul_rpow (by positivity) (pow_nonneg T.property 3)).trans
      (congrArg (D^(alpha/6)*·) he)
  have hvel : (2*Lam*T)^(alpha/2) = (2*Lam)^(alpha/2)*(T : ℝ)^(alpha/2) :=
    Real.mul_rpow (by positivity) T.property
  calc
    _ ≤ B*((D*(T : ℝ)^3)^(alpha/6)+(2*Lam*T)^(alpha/2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hbound le_rfl) hB
    _ = C0*(T : ℝ)^(alpha/2) := by
      rw [hpos, hvel]
      ring
    _ ≤ (C0+1)*(T : ℝ)^(alpha/2) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg T.property _)

/-! # Singular Bellman Green inequality for the actual occupation measure -/

/-- Position regularization and extended Fatou retain the singular weight at every atom.
The first bound is the signed terminal endpoint difference. -/
theorem deterministic_barrier_green_fatou
    {lam Lam alpha c} hlam hLam
    {phi : Z → ℝ} (h : IsBellmanHomogeneous alpha phi)
    (ha : 0 < alpha) (ha1 : alpha < 1) (hc : 0 < c)
    (hbound : ∀ q ∈ bellmanPuncturedSet, ∀ b ∈ Icc lam Lam,
      c * bellmanGauge q ^ (alpha - 2) ≤ bellmanOperator b phi q)
    (A : SmoothAutonomous lam Lam) z (T : NNReal) (hT : 0 < (T : ℝ)) Y :
    let E := fullSpaceEvolution hlam hLam A
    ENNReal.ofReal c *
      (∫⁻ q, rhoWeight (gamma alpha) (q.1 - Y, q.2)
        ∂physicalOccupationMeasure E z T) ≤
      ENNReal.ofReal (∫ q, bellmanOriginExtension phi (q.1 - Y, q.2) -
        bellmanOriginExtension phi (z.1 - Y, z.2) ∂kernelXV E T z) := by
  let E := fullSpaceEvolution hlam hLam A
  let f := fun n => fun q : Z => ENNReal.ofReal c *
    ENNReal.ofReal (regularizedBarrierWeight alpha n (q.1 - Y, q.2))
  let F := fun q : Z => ENNReal.ofReal c * rhoWeight (gamma alpha) (q.1 - Y, q.2)
  let b := fun n =>
    (∫ q, positionConvolution (barrierMollifier n) (bellmanOriginExtension phi)
      (q.1 - Y, q.2) ∂kernelXV E T z) -
    positionConvolution (barrierMollifier n) (bellmanOriginExtension phi) (z.1 - Y, z.2)
  have hm n : Measurable (f n) := measurable_const.mul
    (ENNReal.measurable_ofReal.comp ((positionConvolution_measurable _ (barrierMollifier_spec n).1.continuous.measurable _
        (bellmanGauge_continuous.measurable.pow_const _)).comp
      ((measurable_fst.sub_const Y).prodMk measurable_snd)))
  have hp q : Tendsto (f · q) atTop (𝓝 (F q)) :=
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).tendsto
      (rhoWeight (gamma alpha) (q.1 - Y, q.2)) |>.comp
        (regularizedBarrierWeight_tendsto alpha ha ha1 (q.1 - Y, q.2))
  have hh := singular_fatou_of_real_bounds (physicalOccupationMeasure E z T) f F hm hp b _
    (barrier_mollifier_endpoint_tendsto hlam hLam h ha ha1 A z T Y) (fun (n : ℕ) => by
      rw [show f n = fun q => ENNReal.ofReal c *
        ENNReal.ofReal (regularizedBarrierWeight alpha n (q.1 - Y, q.2)) from rfl,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      let eta := barrierMollifier n
      have heta := barrierMollifier_spec n
      let E := fullSpaceEvolution hlam hLam A
      let Phi := positionConvolution eta (bellmanOriginExtension phi)
      let f := fun q : Z => Phi (q.1 - Y, q.2)
      let w := fun q : Z => positionConvolution eta
        (bellmanGauge · ^ (alpha - 2)) (q.1 - Y, q.2)
      have hE := fullSpaceEvolution_spec hlam hLam A
      let : IsProbabilityMeasure (kernelXV E T z) := ⟨kernelXV_mass_one hlam A E hE T z⟩
      have hPhi := barrier_position_regularization_joint h ha ha1 eta heta
      obtain ⟨D, hD, hm⟩ := BarrierRegularization.barrier_coordinate_modulus h ha ha1
      have hconvmod := positionConvolution_modulus eta heta (bellmanOriginExtension phi)
        (h.origin_extension_continuous ha) alpha D hD hm
      have hfm (q u : Z) := by
        simpa using hconvmod (q.1 - Y, q.2) (u.1 - Y, u.2)
      obtain ⟨Bv, hBv, hbv⟩ := barrier_smoothed_velocity_bounded h ha ha1 eta heta
      have hfbv (q : Z) := hbv (q.1 - Y, q.2)
      have hwn q : 0 ≤ w q := integral_nonneg
        (fun X => mul_nonneg (heta.2.2.1 _) (Real.rpow_nonneg (bellmanGauge_nonneg _) _))
      have hfbound q :=
        (barrier_position_regularization_of_positive_degree ha ha1 h hbound eta heta).2 A Y q
      have hdiff := (deterministic_barrier_endpoint_of_modulus hlam hLam alpha D
        ha.le ha1.le hD Phi hPhi.continuous hconvmod A z T Y).1
      refine barrier_green_cutoff_removal hlam hLam A E hE f (hPhi.comp
        ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)) alpha D Bv
        ha.le ha1.le hD hBv hfm hfbv c hc w ((positionConvolution_measurable eta heta.1.continuous.measurable
          _ (bellmanGauge_continuous.measurable.pow_const _)).comp
            ((measurable_fst.sub measurable_const).prodMk measurable_snd)) hwn hfbound Y z T hT ?_
      convert hdiff.add (integrable_const (Phi (z.1 - Y, z.2))) using 1
      funext q
      simp only [Pi.add_apply, f]
      ring)
  simpa [F, lintegral_const_mul'] using hh

/-! # Uniform deterministic box occupation, independent of return-time comparison -/

/-- The literal source box occupation estimate, with its constant before all dynamic data. -/
theorem deterministic_box_occupation
    lam Lam hlam hLam alpha
    (ha : bellmanAdjointExponent (Lam / lam)
      (by apply (le_div_iff₀ hlam).2; simpa only [one_mul] using hLam) - 2 < alpha)
    (ha1 : alpha < 1) A0 M (hA0 : 0 < A0) :
    ∃ C, 0 < C ∧ ∀ A z Y r (T : NNReal),
      0 < r → |z.2| ≤ M * Real.sqrt T →
      (∫ t in Ioc 0 (T : ℝ),
        (kernelXV (fullSpaceEvolution hlam hLam A) (Real.toNNReal t) z
          (box A0 r Y)).toReal) ≤ C * r ^ (gamma alpha) * T ^ (alpha / 2) := by
  obtain ⟨hlo, _, _⟩ := exists_bellman_barrier lam Lam hlam hLam
  have ha0 := lt_of_le_of_lt (sub_nonneg.mpr hlo) ha
  have hg : 0 < gamma alpha := by dsimp [gamma]; linarith
  obtain ⟨c, B, hc, hB, hb⟩ :
    ∃ c C, 0 < c ∧ 0 < C ∧
    ∀ A z (T : NNReal) Y,
      0 < (T : ℝ) → |z.2| ≤ M * Real.sqrt T →
      let E := fullSpaceEvolution hlam hLam A
      ENNReal.ofReal c *
        (∫⁻ q, rhoWeight (gamma alpha) (q.1 - Y, q.2)
          ∂physicalOccupationMeasure E z T) ≤
        ENNReal.ofReal (C * T ^ (alpha / 2)) := by
    obtain ⟨hlo, _, _⟩ := exists_bellman_barrier lam Lam hlam hLam
    have ha0 := lt_of_le_of_lt (sub_nonneg.mpr hlo) ha
    obtain ⟨phi, c, D, h, hc, _, hbound, _⟩ :=
      exists_bellman_barrier_with_modulus lam Lam hlam hLam alpha ha ha1
    obtain ⟨C, hC, hendpoint⟩ :=
      deterministic_barrier_endpoint_uniform hlam hLam h ha0 ha1 M
    refine ⟨c, C, hc, hC, ?_⟩
    intro A z T Y hT hz
    have he := hendpoint A z T Y hz
    apply (deterministic_barrier_green_fatou hlam hLam h ha0 ha1 hc hbound
      A z T hT Y).trans
    apply ENNReal.ofReal_le_ofReal
    apply (integral_mono he.1 he.1.abs (fun q => le_abs_self _)).trans he.2
  let D := (A0 ^ 2 + A0 ^ 6) ^ (1 / 6 : ℝ)
  have hD : 0 < D := by positivity
  refine ⟨D ^ gamma alpha * B / c, by positivity, ?_⟩
  intro A z Y r T hr hz
  let E := fullSpaceEvolution hlam hLam A
  by_cases hT : (T : ℝ) = 0
  · simp [hT]
    positivity
  have hw : (∫⁻ q, rhoWeight (gamma alpha) (q.1 - Y, q.2)
    ∂physicalOccupationMeasure E z T) ≤ ENNReal.ofReal (B * (T : ℝ) ^ (alpha / 2) / c) := by
    have hh := mul_le_mul (le_refl ((ENNReal.ofReal c)⁻¹)) (hb A z T Y
      (lt_of_le_of_ne T.property (Ne.symm hT)) hz) bot_le bot_le
    rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne'
      ENNReal.ofReal_ne_top, one_mul] at hh
    exact hh.trans_eq (by
      rw [ENNReal.ofReal_div_of_pos hc]
      exact mul_comm _ _)
  have hbox := (show (physicalOccupationMeasure E z T) (box A0 r Y) ≤ ENNReal.ofReal (((A0^2+A0^6)^(1/6 : ℝ)*r)^gamma alpha)* ∫⁻ z, rhoWeight (gamma alpha) (z.1-Y,z.2) ∂physicalOccupationMeasure E z T from by
      rw [← lintegral_indicator_one (box_measurable A0 r Y)]
      apply (lintegral_mono (box_indicator_le_weight hA0 hr hg.le)).trans_eq
      exact lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne).trans
    (mul_le_mul le_rfl hw bot_le bot_le)
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hD.le hr.le) _)] at hbox
  have he : (D * r) ^ gamma alpha * (B * (T : ℝ) ^ (alpha / 2) / c) =
      D ^ gamma alpha * B / c * r ^ gamma alpha * (T : ℝ) ^ (alpha / 2) := by
    rw [Real.mul_rpow hD.le hr.le]
    ring
  rw [he, physicalOccupationMeasure_apply _ _ _ _ (box_measurable A0 r Y),
    ← box_occupation_ofReal_integral] at hbox
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbox

/-! # Averaging a return-time comparison over the literal later time window -/

/-- Averaging over `(2t,3t]` uses its length `t` and the full occupation through `3t`. -/
theorem box_return_time_average E z A0 r Y t C
    (ht : 0 < t) (hC : 0 ≤ C)
    (hcomp : ∀ s ∈ Ioc (2 * t) (3 * t),
      (kernelXV E (Real.toNNReal t) z (box A0 r Y)).toReal ≤
        C * (kernelXV E (Real.toNNReal s) z (box A0 r Y)).toReal) :
    t * (kernelXV E (Real.toNNReal t) z (box A0 r Y)).toReal ≤
      C * ∫ s in Ioc 0 (3 * t),
        (kernelXV E (Real.toNNReal s) z (box A0 r Y)).toReal := by
  have hi := box_action_integrableOn E z A0 r Y (3 * t)
  have hs : Ioc (2 * t) (3 * t) ⊆ Ioc 0 (3 * t) :=
    fun s hs => ⟨by linarith [hs.1], hs.2⟩
  have hmono := setIntegral_mono_on
    (integrableOn_const (by simp : volume (Ioc (2 * t) (3 * t)) ≠ ⊤))
    ((hi.mono_set hs).const_mul C) measurableSet_Ioc hcomp
  have hvol : volume.real (Ioc (2 * t) (3 * t)) = t := by
    rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [setIntegral_const, hvol, smul_eq_mul, integral_const_mul] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hi (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
      (Filter.Eventually.of_forall hs)) hC)

/-- The kinetic scaling identity converts occupation decay to a dimensionless time ratio. -/
theorem box_decay_scaling {r t alpha : ℝ} (hr : 0 < r) (ht : 0 < t) :
    r ^ (gamma alpha) * t ^ (alpha / 2) / t = (t / r ^ 2) ^ (-gamma alpha / 2) := by
  have he : -gamma alpha / 2 = alpha / 2 - 1 := by dsimp [gamma]; ring
  rw [Real.div_rpow ht.le (sq_nonneg r), he, Real.rpow_sub_one ht.ne']
  have hp : (r ^ 2) ^ (alpha / 2 - 1) = r ^ (-gamma alpha) := by
    rw [← Real.rpow_natCast_mul hr.le]
    congr 1
    dsimp [gamma]
    ring
  rw [hp, Real.rpow_neg hr.le]
  field_simp

/-- Negative powers yield the source's `1+t/r²` decay, with a uniform large-time factor. -/
theorem box_decay_large_comparison {x g : ℝ} (hx : 1 ≤ x) (hg : 0 ≤ g) :
    x ^ (-g / 2) ≤ 2 ^ (g / 2) * (1 + x) ^ (-g / 2) := by
  have hx0 : 0 < x := by linarith
  have hh := Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith : 1 + x ≤ 2 * x)
    (by linarith : -g / 2 ≤ 0)
  rw [Real.mul_rpow (by norm_num) hx0.le] at hh
  have he : (2 : ℝ) ^ (g / 2) * 2 ^ (-g / 2) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    rw [show g / 2 + -g / 2 = 0 by ring, Real.rpow_zero]
  simpa [← mul_assoc, he] using
    mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (g / 2))

/-! # Averaging the velocity-band comparison over the later time window -/

/-- The later window has length `t`; its occupation is bounded by occupation through `3t`. -/
theorem velocity_return_time_average {lam Lam} (A : SmoothAutonomous lam Lam)
    E (hE : IsFullSpaceEvolution A E) z r t C
    (ht : 0 < t) (hC : 0 ≤ C)
    (hcomp : ∀ s ∈ Ioc (2 * t) (3 * t),
      velocityBandAction E r t z ≤ C * velocityBandAction E r s z) :
    t * velocityBandAction E r t z ≤
      C * ∫ s in Ioc 0 (3 * t), velocityBandAction E r s z := by
  have hi : IntegrableOn (velocityBandAction E r · z) (Ioc 0 (3 * t)) := by
    rw [funext fun t => velocityBandAction_eq_probability A E hE r t z]
    apply Integrable.mono' (integrable_const 1)
      (velocityBandProbability_measurable E r z).ennreal_toReal.aestronglyMeasurable
    exact Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono ENNReal.one_ne_top
        (velocityBandProbability_le_one E r z t)
  have hs : Ioc (2 * t) (3 * t) ⊆ Ioc 0 (3 * t) :=
    fun s hs => ⟨by linarith [hs.1], hs.2⟩
  have hmono := setIntegral_mono_on
    (integrableOn_const (by simp : volume (Ioc (2 * t) (3 * t)) ≠ ⊤))
    ((hi.mono_set hs).const_mul C) measurableSet_Ioc hcomp
  have hvol : volume.real (Ioc (2 * t) (3 * t)) = t := by
    rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [setIntegral_const, hvol, smul_eq_mul, integral_const_mul] at hmono
  have hnonneg : ∀ s, 0 ≤ velocityBandAction E r s z := fun s => by
    rw [velocityBandAction_eq_probability A E hE]
    exact ENNReal.toReal_nonneg
  exact hmono.trans (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hi (Filter.Eventually.of_forall hnonneg)
      (Filter.Eventually.of_forall hs)) hC)

/-! # Pointwise velocity return from occupation and the full source return-time comparison -/

/-- The band itself has square-root decay; the constant precedes all coefficient and pole data. -/
theorem velocity_band_return_of_return_time
    {lam Lam} hlam hLam
    (hReturn : ∃ C, 0 < C ∧ ∀ A F,
      (∀ z, 0 ≤ F z) → ∀ t s X v,
      0 < t → 2 * t ≤ s → s ≤ 3 * t → |v| ≤ Real.sqrt t →
      S hlam hLam A t F (X, v) ≤ C * S hlam hLam A s F (X, v)) :
    ∃ C, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) r z t,
      0 < r → |z.2| ≤ 3 * r →
      (kernelXV (fullSpaceEvolution hlam hLam A) t z
        {w | |w.2| ≤ 3 * r}).toReal ≤ C * (1 + t / r ^ 2) ^ (-(1 : ℝ) / 2) := by
  obtain ⟨CR, hCR, hreturn⟩ := return_time_ambient_of_scalar hlam hLam hReturn
  obtain ⟨B, hB, hocc⟩ :
    ∃ C, 0 < C ∧ ∀ A r T z,
    0 < r → 0 < T →
    let E := fullSpaceEvolution hlam hLam A
    (∫ t in Ioc 0 T, velocityBandAction E r t z) ≤ C * r * Real.sqrt T ∧
      (∫ w, (w.2 - z.2) ^ 2 ∂kernelXV E (Real.toNNReal T) z) ≤ 2 * Lam * T := by
    refine ⟨64 * Real.sqrt (2 * Lam) / lam, ?_, ?_⟩
    · have hLp := hlam.trans_le hLam
      positivity
    · intro A r T z hr hT
      let E := fullSpaceEvolution hlam hLam A
      have hE := fullSpaceEvolution_spec hlam hLam A
      refine ⟨by
          have hLn := hlam.le.trans hLam
          have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top
            (velocityGreenRaw_band_mass_le hlam hLam A E hE hr hT z)
          rw [ENNReal.toReal_ofReal (by positivity)] at hb
          have ha : (∫ t in Ioc 0 T, velocityBandAction E r t z) =
              (∫ t in Ioc 0 T, (velocityBandProbability E r z t).toReal) := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun t => velocityBandAction_eq_probability A E hE r t z
          rw [ha, (show (∫ t in Ioc 0 T, (velocityBandProbability E r z t).toReal) = (velocityGreenRaw E T hT z (velocityRawBand r)).toReal from by
              rw [integral_Ioc_eq_integral_Ioo, integral_toReal
                (velocityBandProbability_measurable E r z).aemeasurable]
              · rw [velocityGreenRaw_band_eq_lintegral]
              · exact Eventually.of_forall fun t =>
                  (velocityBandProbability_le_one E r z t).trans_lt ENNReal.one_lt_top)]
          apply hb.trans_eq
          rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Lam)]
          ring, ?_⟩
      simpa only [Real.coe_toNNReal T hT.le] using velocity_moment_le hlam A E hE (Real.toNNReal T) z
  let K := CR * B * Real.sqrt 3
  have hK : 0 < K := by positivity
  let C := (10 : ℝ) ^ ((1 : ℝ) / 2) + K * (2 : ℝ) ^ ((1 : ℝ) / 2)
  refine ⟨C, by positivity, ?_⟩
  intro A r z t hr hz
  let E := fullSpaceEvolution hlam hLam A
  have hE := fullSpaceEvolution_spec hlam hLam A
  let f := fun s => velocityBandAction E r s z
  let x := t / r ^ 2
  have hx : 0 ≤ x := div_nonneg t.property (sq_nonneg r)
  have hx1 : 0 < 1 + x := by linarith
  have hdecay : 0 ≤ (1 + x) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hx1.le _
  have hf : f t = (kernelXV E t z {w | |w.2| ≤ 3 * r}).toReal := by
    dsimp [f]
    rw [velocityBandAction_eq_probability A E hE,
      velocityBandProbability_eq_kernelXV, Real.toNNReal_coe]
  by_cases hlarge : 9 * r ^ 2 ≤ t
  · have ht := lt_of_lt_of_le (by positivity) hlarge
    have hfcomp (s : ℝ) (hs : s ∈ Ioc (2 * (t : ℝ)) (3 * (t : ℝ))) :
        f t ≤ CR * f s := by
      have hs0 : 0 ≤ s := by linarith [hs.1]
      have hh := hreturn A (velocityBandDatum r) (fun p => indicator_nonneg (fun _ _ => zero_le_one) _)
        t (Real.toNNReal s) z ht
        (by simpa only [Real.coe_toNNReal s hs0] using hs.1.le)
        (by simpa using hs.2) (hz.trans
          (Real.le_sqrt_of_sq_le (by nlinarith)))
      change fullSpaceAction E (velocityBandDatum r)
          ⟨t, fun _ => z.1, fun _ => z.2⟩ ≤
        _ at hh
      rw [← fullSpacePhysicalSemigroup_eq_action A E hE t (velocityBandDatum r)
          (fun _ => z.1, fun _ => z.2),
        ← fullSpacePhysicalSemigroup_eq_action A E hE (Real.toNNReal s)
          (velocityBandDatum r) (fun _ => z.1, fun _ => z.2)] at hh
      simpa [f, velocityBandAction] using hh
    have hraw : f t ≤ K * (r * Real.sqrt t / t) := by
      have hdiv : f t ≤ (CR * (B * r * (Real.sqrt 3 * Real.sqrt t))) /
          t := (le_div_iff₀ ht).mpr (by simpa [mul_comm] using
            ((velocity_return_time_average A E hE z r t CR ht hCR.le hfcomp).trans (mul_le_mul_of_nonneg_left (hocc A r (3 * t) z hr (by positivity)).1 hCR.le)))
      convert hdiv using 1
      ring
    have hscale : r * Real.sqrt t / t = x ^ (-(1 : ℝ) / 2) := by
      have hh := box_decay_scaling (alpha := 1) hr ht
      norm_num only [gamma, Real.rpow_one, one_div, show (2 : ℝ) - 1 = 1 by norm_num] at hh
      simpa [Real.sqrt_eq_rpow, x, neg_div] using hh
    rw [hscale] at hraw
    have hfinal := hraw.trans (mul_le_mul_of_nonneg_left
      (box_decay_large_comparison (g := 1) (by
        dsimp [x]
        apply (le_div_iff₀ (by positivity : 0 < r ^ 2)).mpr
        nlinarith) (by norm_num)) hK.le)
    rw [hf] at hfinal
    refine hfinal.trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hdecay
    exact le_add_of_nonneg_left (by positivity)
  · have hxsmall : 1 + x ≤ 10 := by
      have hh := (div_lt_iff₀ (by positivity : 0 < r ^ 2)).mpr (lt_of_not_ge hlarge)
      linarith
    have hm := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hx1 hxsmall (by norm_num : -(1 : ℝ) / 2 ≤ 0))
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 10) (1 / 2))
    have hone : (10 : ℝ) ^ ((1 : ℝ) / 2) * 10 ^ (-(1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 10)]
      norm_num
    rw [hone] at hm
    refine (((ENNReal.toReal_mono ENNReal.one_ne_top
      ((measure_mono (subset_univ _)).trans (kernelXV_mass_le_one E t z))).trans_eq
        ENNReal.toReal_one).trans hm).trans (mul_le_mul_of_nonneg_right ?_ hdecay)
    exact le_add_of_nonneg_right (by positivity)

/-! # The literal scalar semigroup statement of velocity return -/

/-- The source's active velocity indicator, as actual bounded Borel scalar data. -/
def activeVelocityDatum (c : Clock) : BoundedBorel Z := by
  let B : Set Z := {w | w.2 ∈ c.active}
  have hB : MeasurableSet B := isOpen_Ioo.measurableSet.preimage measurable_snd
  exact ⟨B.indicator (fun _ => 1), measurable_const.indicator hB,
    ⟨1, zero_le_one, fun w => by
      by_cases hw : w ∈ B
      · simp only [indicator_of_mem hw, abs_one, le_refl]
      · simp only [indicator_of_notMem hw, abs_zero, zero_le_one]⟩⟩

/-- The source active indicator action is the real mass of the same active velocity set. -/
theorem activeVelocityDatum_action_eq {lam Lam : ℝ} hlam hLam
    (A : SmoothAutonomous lam Lam) c t (ht : 0 ≤ t) z :
    S hlam hLam A t (activeVelocityDatum c) z =
      (kernelXV (fullSpaceEvolution hlam hLam A) (Real.toNNReal t) z
        {w | w.2 ∈ c.active}).toReal := by
  rw [S_eq_integral hlam hLam A t ht]
  change (∫ w, ({w : Z | w.2 ∈ c.active}).indicator (fun _ => 1) w
    ∂Kphysical hlam hLam A t z) = _
  have hB : MeasurableSet {w : Z | w.2 ∈ c.active} :=
    isOpen_Ioo.measurableSet.preimage measurable_snd
  rw [integral_indicator hB]
  simp [integral_const, smul_eq_mul, mul_one, Measure.real,
    Measure.restrict_apply, univ_inter,
    show Kphysical hlam hLam A t z = kernelXV (fullSpaceEvolution hlam hLam A) (Real.toNNReal t) z from by
        unfold Kphysical kernelXV wholeQuery
        rw [dite_eq_left ht]
        simp only [Real.coe_toNNReal t ht]
        rfl]

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
