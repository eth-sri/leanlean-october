module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.SingularGreenCutoffsMollifier
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.SingularGreenCutoffsScaling
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.TerminalMomentBoundsFractional
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.IntegratedVelocitySource
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

variable (a : ℝ → ℝ → ℝ) (f : Z → ℝ)

section
open HypoellipticAleksandrov Set MeasureTheory
/-- A fixed unit inner radius and two-unit outer radius cutoff. -/
def barrierCutoffBump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

/-- The same scalar cutoff is used on the two different kinetic scales. -/
def barrierCutoff : ℝ → ℝ := barrierCutoffBump

/-- The cutoff takes values in the source unit interval. -/
theorem barrierCutoff_bounds (x : ℝ) : 0 ≤ barrierCutoff x ∧ barrierCutoff x ≤ 1 :=
  ⟨barrierCutoffBump.nonneg, barrierCutoffBump.le_one⟩

/-- The fixed cutoff is C∞. -/
theorem barrierCutoff_contDiff : ContDiff ℝ (⊤ : ℕ∞) barrierCutoff :=
  barrierCutoffBump.contDiff

/-- The cutoff and both actual derivatives vanish outside its outer interval. -/
theorem barrierCutoff_zero_jets {x : ℝ} (hx : 2 < |x|) :
    barrierCutoff x = 0 ∧ deriv barrierCutoff x = 0 ∧
      deriv (deriv barrierCutoff) x = 0 := by
  have hn : x ∉ tsupport barrierCutoff := by
    rw [barrierCutoff, barrierCutoffBump.tsupport_eq]
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le, barrierCutoffBump] using hx
  exact ⟨image_eq_zero_of_notMem_tsupport hn, deriv_of_notMem_tsupport hn,
    deriv_of_notMem_tsupport (fun h => hn (tsupport_deriv_subset h))⟩

/-- The two scalar derivative bounds are fixed before any coefficient or spatial scale. -/
theorem barrierCutoff_derivative_bounds : ∃ D1 D2 : ℝ, 0 ≤ D1 ∧ 0 ≤ D2 ∧
    (∀ x, |deriv barrierCutoff x| ≤ D1) ∧
    (∀ x, |deriv (deriv barrierCutoff) x| ≤ D2) := by
  obtain ⟨_, D1, D2, _, hD1, hD2, _, h1, h2⟩ := barrier_kernel_uniform_bounds
    barrierCutoff (barrierCutoff_contDiff.of_le (by simp)) barrierCutoffBump.hasCompactSupport
  exact ⟨D1, D2, hD1, hD2, h1, h2⟩

section
variable (Y R : ℝ)
include Y R

/-- The physical rectangular cutoff, centered at the barrier's position singularity. -/
def barrierRectCutoff (z : ℝ × ℝ) : ℝ :=
  barrierCutoff ((z.1 - Y) / R ^ 3) * barrierCutoff (z.2 / R)

/-- The rectangular cutoff remains between zero and one. -/
theorem barrierRectCutoff_bounds (z : ℝ × ℝ) :
    0 ≤ barrierRectCutoff Y R z ∧ barrierRectCutoff Y R z ≤ 1 := by
  exact ⟨mul_nonneg (barrierCutoff_bounds _).1 (barrierCutoff_bounds _).1,
    (mul_le_mul (barrierCutoff_bounds _).2 (barrierCutoff_bounds _).2
      (barrierCutoff_bounds _).1 zero_le_one).trans_eq (one_mul _)⟩

/-- The literal rectangular cutoff is continuous on the physical plane. -/
theorem barrierRectCutoff_continuous : Continuous (barrierRectCutoff Y R) :=
  (barrierCutoff_contDiff.continuous.comp
    ((continuous_fst.sub continuous_const).div_const _)).mul
      (barrierCutoff_contDiff.continuous.comp (continuous_snd.div_const _))

/-- Multiplication by the literal kinetic rectangle produces a compact physical test. -/
theorem barrierRectCutoff_hasCompactSupport (hR : 0 < R) (f : ℝ × ℝ → ℝ) :
    HasCompactSupport (fun z => barrierRectCutoff Y R z * f z) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := Y - 2 * R ^ 3) (b := Y + 2 * R ^ 3)).prod
      (isCompact_Icc (a := -(2 * R)) (b := 2 * R)))
  intro z hz
  by_contra hn
  have hlarge : 2 < |(z.1 - Y) / R ^ 3| ∨ 2 < |z.2 / R| := by
    by_contra hh
    push Not at hh
    apply hn
    have hx := (div_le_iff₀ (pow_pos hR 3)).mp
      (by simpa only [abs_div, abs_of_pos (pow_pos hR 3)] using hh.1)
    have hv := (div_le_iff₀ hR).mp
      (by simpa only [abs_div, abs_of_pos hR] using hh.2)
    have hxb := abs_le.mp hx
    have hvb := abs_le.mp hv
    exact ⟨⟨by linarith only [hxb.1], by linarith only [hxb.2]⟩, hvb⟩
  apply hz
  rcases hlarge with hx | hv
  · simp only [barrierRectCutoff, (barrierCutoff_zero_jets hx).1, zero_mul]
  · simp only [barrierRectCutoff, (barrierCutoff_zero_jets hv).1, mul_zero, zero_mul]

/-- The literal rectangular cutoff preserves joint C² regularity. -/
theorem barrierRectCutoff_contDiff (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (fun z => barrierRectCutoff Y R z * f z) := by
  have hc : ContDiff ℝ 2 barrierCutoff := barrierCutoff_contDiff.of_le (by simp)
  exact ((hc.comp ((contDiff_fst.sub contDiff_const).div_const (R ^ 3))).mul
    (hc.comp (contDiff_snd.div_const R))).mul hf
end

end

/-- The homogeneous position power on a cutoff rectangle is at most twice the radius. -/
theorem barrier_rectangle_position_power {alpha R x : ℝ} (ha : 0 ≤ alpha)
    (ha1 : alpha ≤ 1) (hR : 1 ≤ R) (hx : |x| ≤ 2 * R ^ 3) :
    |x| ^ (alpha / 3) ≤ 2 * R := by
  have hR0 := zero_le_one.trans hR
  have hbase : 1 ≤ 2 * R := by linarith only [hR]
  have hx3 : |x| ≤ (2 * R) ^ 3 := hx.trans (by nlinarith only [hR0, pow_nonneg hR0 3])
  have he : ((2 * R) ^ (3 : ℕ)) ^ (alpha / 3) = (2 * R) ^ alpha := by
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 2 * R)]
    congr 1
    ring
  exact ((Real.rpow_le_rpow (abs_nonneg x) hx3 (by linarith)).trans_eq he).trans
    (Real.rpow_le_self_of_one_le hbase ha1)

/-- The velocity power on a cutoff rectangle is at most twice the radius. -/
theorem barrier_rectangle_velocity_power {alpha R v : ℝ} (ha : 0 ≤ alpha)
    (ha1 : alpha ≤ 1) (hR : 1 ≤ R) (hv : |v| ≤ 2 * R) :
    |v| ^ alpha ≤ 2 * R := by
  exact (Real.rpow_le_rpow (abs_nonneg v) hv ha).trans
    (Real.rpow_le_self_of_one_le (by linarith only [hR]) ha1)

/-- A coordinate modulus gives a linear majorant on the kinetic rectangle.
The barrier degree is sublinear, so this bound is sufficient for errors of order R⁻¹. -/
theorem barrier_rectangle_growth (f : (ℝ × ℝ) → ℝ) (alpha D : ℝ)
    (ha : 0 ≤ alpha) (ha1 : alpha ≤ 1) (hD : 0 ≤ D)
    (hm : ∀ z w : ℝ × ℝ, |f z - f w| ≤
      D * (|z.1 - w.1| ^ (alpha / 3) + |z.2 - w.2| ^ alpha))
    (Y R : ℝ) (hR : 1 ≤ R) (z : ℝ × ℝ)
    (hx : |z.1 - Y| ≤ 2 * R ^ 3) (hv : |z.2| ≤ 2 * R) :
    |f z| ≤ (|f (Y, 0)| + 4 * D) * R := by
  have hh := hm z (Y, 0)
  simp only [sub_zero] at hh
  have hpx := barrier_rectangle_position_power ha ha1 hR hx
  have hpv := barrier_rectangle_velocity_power ha ha1 hR hv
  have hbound : |f z - f (Y, 0)| ≤ D * (4 * R) :=
    hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hpx, hpv]) hD)
  have hcenter : |f (Y, 0)| ≤ |f (Y, 0)| * R := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hR (abs_nonneg (f (Y, 0)))
  have htriangle : |f z| ≤ |f z - f (Y, 0)| + |f (Y, 0)| := by
    convert abs_add_le (f z - f (Y, 0)) (f (Y, 0)) using 1; ring
  nlinarith

section
open HypoellipticAleksandrov Parabolic Set MeasureTheory
/-- Literal position, second velocity and cross velocity errors of the rectangular cutoff. -/
def barrierRectError (a : ℝ → ℝ → ℝ) (f : Z → ℝ) (Y R : ℝ) (z : Z) : ℝ :=
  z.2 * (deriv barrierCutoff ((z.1 - Y) / R ^ 3) / R ^ 3) *
    barrierCutoff (z.2 / R) * f z +
  a z.1 z.2 * barrierCutoff ((z.1 - Y) / R ^ 3) *
    (deriv (deriv barrierCutoff) (z.2 / R) / R ^ 2) * f z +
  2 * a z.1 z.2 * barrierCutoff ((z.1 - Y) / R ^ 3) *
    (deriv barrierCutoff (z.2 / R) / R) * deriv (fun v => f (z.1, v)) z.2

/-- Centering the position cutoff changes no derivative scale. -/
theorem barrier_position_cutoff_deriv (Y R x : ℝ) :
    deriv (fun X => barrierCutoff ((X - Y) / R ^ 3)) x =
      deriv barrierCutoff ((x - Y) / R ^ 3) / R ^ 3 := by
  have hc := (barrierCutoff_contDiff.differentiable (by simp) ((x - Y) / R ^ 3)).hasDerivAt
  have hx := ((hasDerivAt_id x).sub_const Y).div_const (R ^ 3)
  simpa only [one_div, div_eq_mul_inv, Function.comp_def, id_eq, one_mul] using (hc.comp x hx).deriv

/-- The literal error is exactly the generator product rule for a joint C² physical test. -/
theorem barrierRectError_eq_operator
    (hf : ContDiff ℝ 2 f) (Y R : ℝ) (hR : 0 < R) (z : Z) :
    physicalSpatialOperator a (fun w => barrierRectCutoff Y R w * f w) z =
      barrierRectCutoff Y R z * physicalSpatialOperator a f z + barrierRectError a f Y R z := by
  let chi := fun X => barrierCutoff ((X - Y) / R ^ 3)
  let psi := scaledScalarCutoff barrierCutoff R
  let Phi := fun p : Point => f (p.position 0, p.velocity 0)
  let p : Point := ⟨0, fun _ => z.1, fun _ => z.2⟩
  have hc : ContDiff ℝ 2 barrierCutoff := barrierCutoff_contDiff.of_le (by simp)
  have hchi : ContDiff ℝ 2 chi := hc.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hpsi : ContDiff ℝ 2 psi := scaledScalarCutoff_contDiff _ hc _
  have ht : DifferentiableAt ℝ (fun t => Phi ⟨t, p.position, p.velocity⟩) p.time := by
    change DifferentiableAt ℝ (fun _ : ℝ => f z) 0
    exact differentiableAt_const _
  have hx : DifferentiableAt ℝ (fun X => Phi ⟨p.time, fun _ => X, p.velocity⟩)
      (p.position 0) := by
    have hs : ContDiff ℝ 2 (fun X : ℝ => f (X, z.2)) :=
      hf.comp (contDiff_id.prodMk contDiff_const)
    exact hs.differentiable (by norm_num) z.1
  have hv : ContDiff ℝ 2 (fun v => Phi ⟨p.time, p.position, fun _ => v⟩) :=
    hf.comp (contDiff_const.prodMk contDiff_id)
  have hh := spatialCutoffTest_operator a chi psi hchi hpsi Phi p ht hx hv
  have he : spatialCutoffTest chi psi Phi =
      fun q : Point => (fun w => barrierRectCutoff Y R w * f w)
        (q.position 0, q.velocity 0) := rfl
  rw [he, ← physicalSpatialOperator_eq_forward a
    (fun w => barrierRectCutoff Y R w * f w) p] at hh
  change physicalSpatialOperator a (fun w => barrierRectCutoff Y R w * f w) z = _ at hh
  rw [← physicalSpatialOperator_eq_forward a f p, kineticVelocityGradient_scalar] at hh
  dsimp only [chi] at hh
  rw [barrier_position_cutoff_deriv, scaledScalarCutoff_second_deriv _ hc hR.ne',
    scaledScalarCutoff_deriv _ hc] at hh
  simpa only [psi, Phi, p, barrierRectCutoff, barrierRectError, scaledScalarCutoff, Prod.mk.eta,
    add_assoc] using hh
end

section
open HypoellipticAleksandrov Set MeasureTheory
/-- The actual cutoff error vanishes outside the same physical rectangle. -/
theorem barrierRectError_zero_outside (Y R : ℝ) (z : Z)
    (hz : 2 < |(z.1 - Y) / R ^ 3| ∨ 2 < |z.2 / R|) :
    barrierRectError a f Y R z = 0 := by
  rcases hz with hx | hv
  · obtain ⟨h0, h1, _⟩ := barrierCutoff_zero_jets hx
    simp only [barrierRectError, h0, h1, zero_div, mul_zero, zero_mul, add_zero]
  · obtain ⟨h0, h1, h2⟩ := barrierCutoff_zero_jets hv
    simp only [barrierRectError, h0, h1, h2, zero_div, mul_zero, zero_mul, add_zero]

/-- The three actual errors have an explicit uniform inverse-radius bound.
Only the coefficient value, the coordinate modulus and the actual first velocity jet enter. -/
theorem barrierRectError_quantitative
    (Lam alpha D Bv D1 D2 Y R : ℝ)
    (hLam : 0 ≤ Lam) (ha : 0 ≤ alpha) (ha1 : alpha ≤ 1)
    (hD : 0 ≤ D) (hBv : 0 ≤ Bv) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2)
    (hm : ∀ z w : Z, |f z - f w| ≤
      D * (|z.1 - w.1| ^ (alpha / 3) + |z.2 - w.2| ^ alpha))
    (hbv : ∀ z : Z, |deriv (fun v => f (z.1, v)) z.2| ≤ Bv)
    (hb1 : ∀ x, |deriv barrierCutoff x| ≤ D1)
    (hb2 : ∀ x, |deriv (deriv barrierCutoff) x| ≤ D2)
    (hR : 1 ≤ R) (z : Z) (haz : 0 ≤ a z.1 z.2) (haL : a z.1 z.2 ≤ Lam) :
    |barrierRectError a f Y R z| ≤
      ((2 * D1 + Lam * D2) * (|f (Y, 0)| + 4 * D) + 2 * Lam * D1 * Bv) / R := by
  have hR0 := lt_of_lt_of_le zero_lt_one hR
  have hC : 0 ≤ (2 * D1 + Lam * D2) * (|f (Y, 0)| + 4 * D) +
      2 * Lam * D1 * Bv := by positivity
  by_cases hx : |(z.1 - Y) / R ^ 3| ≤ 2
  swap
  · rw [barrierRectError_zero_outside a f Y R z (Or.inl (lt_of_not_ge hx)), abs_zero]
    exact div_nonneg hC hR0.le
  by_cases hv : |z.2 / R| ≤ 2
  swap
  · rw [barrierRectError_zero_outside a f Y R z (Or.inr (lt_of_not_ge hv)), abs_zero]
    exact div_nonneg hC hR0.le
  have hxp := (div_le_iff₀ (pow_pos hR0 3)).mp
    (by simpa only [abs_div, abs_of_pos (pow_pos hR0 3)] using hx)
  have hvp := (div_le_iff₀ hR0).mp
    (by simpa only [abs_div, abs_of_pos hR0] using hv)
  let B := |f (Y, 0)| + 4 * D
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hfg := barrier_rectangle_growth f alpha D ha ha1 hD hm Y R hR z hxp hvp
  have hχ (x : ℝ) : |barrierCutoff x| ≤ 1 := by
    rw [abs_of_nonneg (barrierCutoff_bounds x).1]
    exact (barrierCutoff_bounds x).2
  have hdx : |deriv barrierCutoff ((z.1 - Y) / R ^ 3) / R ^ 3| ≤ D1 / R ^ 3 := by
    rw [abs_div, abs_of_pos (pow_pos hR0 3)]
    exact div_le_div_of_nonneg_right (hb1 _) (pow_nonneg hR0.le 3)
  have hdv : |deriv barrierCutoff (z.2 / R) / R| ≤ D1 / R := by
    rw [abs_div, abs_of_pos hR0]
    exact div_le_div_of_nonneg_right (hb1 _) hR0.le
  have hdvv : |deriv (deriv barrierCutoff) (z.2 / R) / R ^ 2| ≤ D2 / R ^ 2 := by
    rw [abs_div, abs_of_pos (pow_pos hR0 2)]
    exact div_le_div_of_nonneg_right (hb2 _) (pow_nonneg hR0.le 2)
  have hh := cutoff_error_abs_le (a z.1 z.2) Lam z.2
    (barrierCutoff ((z.1 - Y) / R ^ 3)) (barrierCutoff (z.2 / R))
    (deriv barrierCutoff ((z.1 - Y) / R ^ 3) / R ^ 3)
    (deriv barrierCutoff (z.2 / R) / R) (deriv (deriv barrierCutoff) (z.2 / R) / R ^ 2)
    (f z) (deriv (fun v => f (z.1, v)) z.2) (D1 / R ^ 3) (D1 / R) (D2 / R ^ 2)
    (B * R) Bv haz haL (hχ _) (hχ _) hdx hdv hdvv hfg (hbv z)
  apply hh.trans
  calc
    _ ≤ (2 * R) * (D1 / R ^ 3) * (B * R) + Lam * (D2 / R ^ 2) * (B * R) +
        2 * Lam * (D1 / R) * Bv := by gcongr
    _ = _ := by dsimp only [B]; field_simp
end

section
open Set MeasureTheory Filter
open scoped Topology ENNReal
/-- The literal scalar cutoff equals one throughout its inner unit interval. -/
theorem barrierCutoff_eq_one {x : ℝ} (hx : |x| ≤ 1) : barrierCutoff x = 1 := by
  apply barrierCutoffBump.one_of_mem_closedBall
  simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, barrierCutoffBump] using hx

/-- At every physical point, the expanding kinetic cutoff is eventually exactly one. -/
theorem barrierRectCutoff_eventually_one (Y : ℝ) (z : Z) :
    ∀ᶠ n : ℕ in atTop, barrierRectCutoff Y ((n : ℝ) + 1) z = 1 := by
  have hn : ∀ᶠ n : ℕ in atTop, max |z.1 - Y| |z.2| ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hn] with n hn
  have hR : 1 ≤ (n : ℝ) + 1 := by
    have hn0 : (0 : ℝ) ≤ n := by positivity
    linarith only [hn0]
  have hR0 : 0 < (n : ℝ) + 1 := by positivity
  have hcube : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 3 := by
    have hh := mul_nonneg hR0.le (show 0 ≤ ((n : ℝ) + 1) ^ 2 - 1 by nlinarith [hR])
    nlinarith only [hh]
  have hx : |z.1 - Y| ≤ ((n : ℝ) + 1) ^ 3 :=
    (le_max_left _ _).trans (hn.trans ((by linarith : (n : ℝ) ≤ n + 1).trans hcube))
  have hv : |z.2| ≤ (n : ℝ) + 1 :=
    (le_max_right _ _).trans (hn.trans (by linarith))
  have hx' : |(z.1 - Y) / ((n : ℝ) + 1) ^ 3| ≤ 1 := by
    rw [abs_div, abs_of_pos (pow_pos hR0 3), div_le_iff₀ (pow_pos hR0 3), one_mul]
    exact hx
  have hv' : |z.2 / ((n : ℝ) + 1)| ≤ 1 := by
    rw [abs_div, abs_of_pos hR0, div_le_iff₀ hR0, one_mul]
    exact hv
  simp only [barrierRectCutoff, barrierCutoff_eq_one hx', barrierCutoff_eq_one hv', one_mul]

/-- Actual integrable endpoint tests converge under the expanding kinetic cutoff. -/
theorem barrierRectCutoff_integral_tendsto (mu : Measure Z) (f : Z → ℝ)
    (hf : Measurable f) (hi : Integrable f mu) (Y : ℝ) :
    Tendsto (fun n : ℕ => ∫ z, barrierRectCutoff Y ((n : ℝ) + 1) z * f z ∂mu)
      atTop (𝓝 (∫ z, f z ∂mu)) := by
  apply tendsto_integral_of_dominated_convergence (fun z => |f z|)
  · intro n
    have hc : Continuous (barrierRectCutoff Y ((n : ℝ) + 1)) :=
      (barrierCutoff_contDiff.continuous.comp
        ((continuous_fst.sub continuous_const).div_const _)).mul
          (barrierCutoff_contDiff.continuous.comp (continuous_snd.div_const _))
    exact (hc.measurable.mul hf).aestronglyMeasurable
  · exact hi.abs
  · intro n
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (barrierRectCutoff_bounds _ _ _).1]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (barrierRectCutoff_bounds Y ((n : ℝ) + 1) z).2 (abs_nonneg (f z))
  · filter_upwards with z
    apply Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [barrierRectCutoff_eventually_one Y z] with n hn
    simp only [hn, one_mul]

/-- Extended Fatou passes quantitative finite bounds without removing singular atoms. -/
theorem singular_fatou_of_real_bounds {W : Type*} [MeasurableSpace W]
    (mu : Measure W) (f : ℕ → W → ENNReal) (F : W → ENNReal)
    (hm : ∀ n, Measurable (f n))
    (hp : ∀ w, Tendsto (fun n => f n w) atTop (𝓝 (F w)))
    (b : ℕ → ℝ) (B : ℝ) (hb : Tendsto b atTop (𝓝 B))
    (hi : ∀ n, (∫⁻ w, f n w ∂mu) ≤ ENNReal.ofReal (b n)) :
    (∫⁻ w, F w ∂mu) ≤ ENNReal.ofReal B := by
  have he :=
    funext (fun w => (hp w).liminf_eq)
  rw [← he]
  apply (lintegral_liminf_le hm).trans
  apply (liminf_le_liminf (Eventually.of_forall hi)).trans_eq
  exact ((ENNReal.continuous_ofReal.tendsto B).comp hb).liminf_eq
end

section
open HypoellipticAleksandrov MeasureTheory Set Filter
open scoped ENNReal
/-- Derived compact Green bounds have a vanishing, explicit inverse-radius error.
The premises describe the actual test and its generator, and no Green identity is assumed. -/
theorem barrier_cutoff_green_bounds
    (hH : HormanderHypoellipticityStatement) {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
    (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E)
    (f : Z → ℝ) (hf : ContDiff ℝ 2 f) (alpha D Bv : ℝ)
    (ha : 0 ≤ alpha) (ha1 : alpha ≤ 1) (hD : 0 ≤ D) (hBv : 0 ≤ Bv)
    (hm : ∀ z w : Z, |f z - f w| ≤
      D * (|z.1 - w.1| ^ (alpha / 3) + |z.2 - w.2| ^ alpha))
    (hbv : ∀ z : Z, |deriv (fun v => f (z.1, v)) z.2| ≤ Bv)
    (c : ℝ) (hc : 0 < c) (w : Z → ℝ) (hw : Measurable w) (hwn : ∀ q, 0 ≤ w q)
    (hbound : ∀ q, c * w q ≤ physicalSpatialOperator A.a f q)
    (Y : ℝ) (z : Z) (T : NNReal) (hT : 0 < (T : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      (∫⁻ q, ENNReal.ofReal (c * (barrierRectCutoff Y R q * w q))
        ∂physicalOccupationMeasure E z T) ≤
      ENNReal.ofReal ((∫ q, barrierRectCutoff Y R q * f q ∂kernelXV E T z) -
        barrierRectCutoff Y R z * f z + C * (T : ℝ) / R) := by
  obtain ⟨D1, D2, hD1, hD2, hb1, hb2⟩ := barrierCutoff_derivative_bounds
  let C := (2 * D1 + Lam * D2) * (|f (Y, 0)| + 4 * D) + 2 * Lam * D1 * Bv
  have hL := hlam.le.trans hLam
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, fun R hR => ?_⟩
  have hR0 := zero_lt_one.trans_le hR
  let F := fun q : Z => barrierRectCutoff Y R q * f q
  let G := fun q : Z => c * (barrierRectCutoff Y R q * w q)
  let mu := physicalOccupationMeasure E z T
  have hFc := barrierRectCutoff_contDiff Y R f hf
  have hFs := barrierRectCutoff_hasCompactSupport Y R hR0 f
  have hFL := physicalSpatialOperator_continuous_compact A F hFc hFs
  have hFi := physicalSpatialOperator_occupation_integrable A F hFc hFs E z T
  have hcut : Continuous (barrierRectCutoff Y R) := by
    exact (barrierCutoff_contDiff.continuous.comp
      ((continuous_fst.sub continuous_const).div_const _)).mul
        (barrierCutoff_contDiff.continuous.comp (continuous_snd.div_const _))
  have hGm : Measurable G := (hcut.measurable.mul hw).const_mul c
  have hGn (q : Z) : 0 ≤ G q :=
    mul_nonneg hc.le (mul_nonneg (barrierRectCutoff_bounds _ _ _).1 (hwn q))
  have hGb (q : Z) : G q ≤ physicalSpatialOperator A.a F q + C / R := by
    have herr := barrierRectError_quantitative A.a f Lam alpha D Bv D1 D2 Y R
      hL ha ha1 hD hBv hD1 hD2 hm hbv hb1 hb2 hR q
      (hlam.le.trans (A.bounds _ _).1) (A.bounds _ _).2
    have hid := barrierRectError_eq_operator A.a f hf Y R hR0 q
    have hlift := mul_le_mul_of_nonneg_left (hbound q) (barrierRectCutoff_bounds Y R q).1
    have heG : G q = barrierRectCutoff Y R q * (c * w q) := by dsimp only [G]; ring
    rw [← heG] at hlift
    have he := (neg_le_abs (barrierRectError A.a f Y R q)).trans herr
    change G q ≤ physicalSpatialOperator A.a F q + C / R
    linarith only [hid, hlift, he]
  obtain ⟨K, hbK⟩ := hFL.1.bounded_above_of_compact_support hFL.2
  have hGi : Integrable G mu := by
    apply (integrable_const (K + C / R)).mono' hGm.aestronglyMeasurable
    filter_upwards with q
    rw [Real.norm_eq_abs, abs_of_nonneg (hGn q)]
    have hLb : physicalSpatialOperator A.a F q ≤ K :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hbK q)
    exact (hGb q).trans (add_le_add hLb le_rfl)
  have hi := integral_mono hGi (hFi.add (integrable_const (C / R))) hGb
  change (∫ q, G q ∂physicalOccupationMeasure E z T) ≤
    ∫ q, physicalSpatialOperator A.a F q + C / R ∂physicalOccupationMeasure E z T at hi
  rw [integral_add hFi (integrable_const (C / R)), integral_const,
    smul_eq_mul, measureReal_def, physicalOccupationMeasure_mass_eq hlam A E hE,
    ENNReal.toReal_ofReal hT.le] at hi
  rw [fullspace_physical_green_compact_c2 hH hlam hLam A E hE F hFc hFs z T hT] at hi
  rw [← ofReal_integral_eq_lintegral_ofReal hGi (Eventually.of_forall hGn)]
  apply ENNReal.ofReal_le_ofReal
  exact hi.trans_eq (by dsimp only [F]; ring)
end

section
open HypoellipticAleksandrov MeasureTheory Filter Set
open scoped Topology ENNReal
/-- Compact Green bounds pass to the noncompact sublinear barrier by extended Fatou.
All cutoff generator errors have been proved quantitatively, and the signed endpoint is retained. -/
theorem barrier_green_cutoff_removal
    (hH : HormanderHypoellipticityStatement) {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
    (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E)
    (f : Z → ℝ) (hf : ContDiff ℝ 2 f) (alpha D Bv : ℝ)
    (ha : 0 ≤ alpha) (ha1 : alpha ≤ 1) (hD : 0 ≤ D) (hBv : 0 ≤ Bv)
    (hm : ∀ z w : Z, |f z - f w| ≤
      D * (|z.1 - w.1| ^ (alpha / 3) + |z.2 - w.2| ^ alpha))
    (hbv : ∀ z : Z, |deriv (fun v => f (z.1, v)) z.2| ≤ Bv)
    (c : ℝ) (hc : 0 < c) (w : Z → ℝ) (hw : Measurable w) (hwn : ∀ q, 0 ≤ w q)
    (hbound : ∀ q, c * w q ≤ physicalSpatialOperator A.a f q)
    (Y : ℝ) (z : Z) (T : NNReal) (hT : 0 < (T : ℝ))
    (hfi : Integrable f (kernelXV E T z)) :
    ENNReal.ofReal c * (∫⁻ q, ENNReal.ofReal (w q) ∂physicalOccupationMeasure E z T) ≤
      ENNReal.ofReal ((∫ q, f q ∂kernelXV E T z) - f z) := by
  obtain ⟨C, hC, hb⟩ := barrier_cutoff_green_bounds hH hlam hLam A E hE f hf alpha D Bv
    ha ha1 hD hBv hm hbv c hc w hw hwn hbound Y z T hT
  let F := fun n : ℕ => fun q : Z =>
    ENNReal.ofReal (c * (barrierRectCutoff Y ((n : ℝ) + 1) q * w q))
  let b := fun n : ℕ => (∫ q, barrierRectCutoff Y ((n : ℝ) + 1) q * f q ∂kernelXV E T z) -
    barrierRectCutoff Y ((n : ℝ) + 1) z * f z + C * (T : ℝ) / ((n : ℝ) + 1)
  have hmF (n : ℕ) : Measurable (F n) :=
    (((barrierRectCutoff_continuous _ _).measurable.mul hw).const_mul c).ennreal_ofReal
  have hpF (q : Z) : Tendsto (fun n => F n q) atTop (𝓝 (ENNReal.ofReal (c * w q))) := by
    apply Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [barrierRectCutoff_eventually_one Y q] with n hn
    simp only [F, hn, one_mul]
  have hcut0 : Tendsto (fun n : ℕ => barrierRectCutoff Y ((n : ℝ) + 1) z * f z)
      atTop (𝓝 (f z)) := by
    apply Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [barrierRectCutoff_eventually_one Y z] with n hn
    simp only [hn, one_mul]
  have herr : Tendsto (fun n : ℕ => C * (T : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_one_div] using
      (tendsto_const_nhds (x := C * (T : ℝ))).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hbt : Tendsto b atTop (𝓝 ((∫ q, f q ∂kernelXV E T z) - f z)) := by
    have hi := barrierRectCutoff_integral_tendsto (kernelXV E T z) f
      hf.continuous.measurable hfi Y
    simpa only [add_zero] using (hi.sub hcut0).add herr
  have hboundF (n : ℕ) : (∫⁻ q, F n q ∂physicalOccupationMeasure E z T) ≤ ENNReal.ofReal (b n) :=
    hb ((n : ℝ) + 1) (by
      have hn : (0 : ℝ) ≤ n := by positivity
      linarith only [hn])
  have hh := singular_fatou_of_real_bounds (physicalOccupationMeasure E z T) F
    (fun q => ENNReal.ofReal (c * w q)) hmF hpF b _ hbt hboundF
  simpa only [ENNReal.ofReal_mul hc.le,
    lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne] using hh
end

section
open HypoellipticAleksandrov Set MeasureTheory
/-- Outside a fixed rectangle, every nonzero convolution summand has gauge at least one. -/
theorem barrier_convolution_far_gauge (eta : ℝ → ℝ) (S : ℝ)
    (hb : ∀ x ∈ tsupport eta, |x| < S) (q : ℝ × ℝ)
    (hq : S + 1 < |q.1| ∨ 1 ≤ |q.2|) (Y : ℝ) (hη : eta (q.1 - Y) ≠ 0) :
    1 ≤ bellmanGauge (Y, q.2) := by
  rcases hq with hx | hv
  · have he := hb (q.1 - Y) (subset_tsupport eta hη)
    have ht : |q.1| ≤ |q.1 - Y| + |Y| := by
      calc
        |q.1| = |q.1 - Y + Y| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    have hY : 1 ≤ |Y| := by linarith only [hx, he, ht]
    exact (Real.one_le_rpow hY (by norm_num : 0 ≤ (1 / 3 : ℝ))).trans
      (BarrierRegularization.barrier_position_gauge_lower (Y, q.2))
  · exact hv.trans (bellmanGauge_coordinate_bounds (Y, q.2)).2

section
variable {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ} (h : IsBellmanHomogeneous alpha phi) (ha : 0 < alpha) (ha1 : alpha < 1) (eta : ℝ → ℝ) (heta : IsNonnegativeUnitSmoothMollifier eta)
include h ha ha1 heta

/-- The actual regularized velocity derivative is bounded outside a fixed rectangle. -/
theorem barrier_smoothed_velocity_far :
    ∃ S Cv : ℝ, 0 < S ∧ 0 ≤ Cv ∧ ∀ q : ℝ × ℝ,
      S + 1 < |q.1| ∨ 1 ≤ |q.2| →
      |deriv (fun v => positionConvolution eta (bellmanOriginExtension phi) (q.1, v)) q.2| ≤ Cv
        := by
  obtain ⟨S, hS, hbS⟩ := heta.2.1.isBounded.exists_pos_norm_lt
  have hbS' : ∀ x ∈ tsupport eta, |x| < S := by
    simpa using hbS
  obtain ⟨_, _, hv, _⟩ := h.origin_jet_bounds
  obtain ⟨Cv, hCv, hbv⟩ := hv
  refine ⟨S, Cv, hS, hCv, fun q hq => ?_⟩
  have hj := (barrier_position_convolution_velocity_jets h ha ha1 eta heta q.1 q.2).1
  rw [hj.deriv]
  have hi := position_kernel_integrable eta (fun Y => bellmanDv phi (Y, q.2))
    heta.1.continuous heta.2.1
    (barrier_velocity_fibers_locallyIntegrable h ha ha1 q.2).1 q.1
  have hηi : Integrable eta volume :=
    heta.1.continuous.integrable_of_hasCompactSupport heta.2.1
  have hbound (Y : ℝ) : |eta (q.1 - Y) * bellmanDv phi (Y, q.2)| ≤
      eta (q.1 - Y) * Cv := by
    by_cases hη : eta (q.1 - Y) = 0
    · simp only [hη, zero_mul, abs_zero, le_refl]
    have hρ := barrier_convolution_far_gauge eta S hbS' q hq Y hη
    have hn := BarrierRegularization.barrier_gauge_one_ne_zero hρ
    have hv := (hbv (Y, q.2) hn).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hρ (by linarith)) hCv)
    rw [mul_one] at hv
    rw [abs_mul, abs_of_nonneg (heta.2.2.1 _)]
    exact mul_le_mul_of_nonneg_left hv (heta.2.2.1 _)
  unfold positionConvolution
  calc
    _ ≤ ∫ Y, |eta (q.1 - Y) * bellmanDv phi (Y, q.2)| := abs_integral_le_integral_abs
    _ ≤ ∫ Y, eta (q.1 - Y) * Cv :=
      integral_mono hi.abs ((hηi.comp_sub_left q.1).mul_const Cv) hbound
    _ = Cv := by
      rw [integral_mul_const, integral_sub_left_eq_self, heta.2.2.2, one_mul]

/-- Position regularization has a global bounded actual velocity derivative.
The bound is proved from joint C² regularity on a compact rectangle and homogeneous decay
  outside. -/
theorem barrier_smoothed_velocity_bounded :
    ∃ Bv : ℝ, 0 ≤ Bv ∧ ∀ q : ℝ × ℝ,
      |deriv (fun v => positionConvolution eta (bellmanOriginExtension phi) (q.1, v)) q.2| ≤ Bv
        := by
  let f := positionConvolution eta (bellmanOriginExtension phi)
  have hf := barrier_position_regularization_joint h ha ha1 eta heta
  have hc : Continuous (fun q : ℝ × ℝ => (fderiv ℝ f q) (0, 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp (hf.continuous_fderiv (by norm_num))
  have he (q : ℝ × ℝ) : deriv (fun v => f (q.1, v)) q.2 = (fderiv ℝ f q) (0, 1) :=
    (bellman_hasDerivAt_second (hf.differentiable (by norm_num) q)).deriv
  obtain ⟨S, Cv, hS, hCv, hbfar⟩ := barrier_smoothed_velocity_far h ha ha1 eta heta
  obtain ⟨B, hb⟩ := ((isCompact_Icc (a := -(S + 1)) (b := S + 1)).prod
    (isCompact_Icc (a := -1) (b := 1))).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B Cv, hCv.trans (le_max_right _ _), fun q => ?_⟩
  by_cases hq : q ∈ Icc (-(S + 1)) (S + 1) ×ˢ Icc (-1) 1
  · rw [he q]
    have hqb : |(fderiv ℝ f q) (0, 1)| ≤ B := by
      simpa using hb q hq
    exact hqb.trans (le_max_left _ _)
  · have hfar : S + 1 < |q.1| ∨ 1 ≤ |q.2| := by
      by_contra hn
      push Not at hn
      exact hq ⟨abs_le.mp hn.1, (abs_le.mp hn.2.le)⟩
    exact (hbfar q hfar).trans (le_max_right _ _)
end

end

section
open HypoellipticAleksandrov MeasureTheory Set
/-- A measurable position convolution is a measurable physical-plane function. -/
theorem positionConvolution_measurable (eta : ℝ → ℝ) (heta : Measurable eta)
    (Phi : Z → ℝ) (hPhi : Measurable Phi) : Measurable (positionConvolution eta Phi) := by
  have hm :=
    (heta.comp ((measurable_fst.comp measurable_fst).sub measurable_snd)).mul
      (hPhi.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- The actual source singular-weight regularization at the n-th position scale. -/
def regularizedBarrierWeight (alpha : ℝ) (n : ℕ) : Z → ℝ :=
  positionConvolution (barrierMollifier n) (fun q => bellmanGauge q ^ (alpha - 2))

/-- The regularized weight is measurable in the physical plane. -/
theorem regularizedBarrierWeight_measurable (alpha : ℝ) (n : ℕ) :
    Measurable (regularizedBarrierWeight alpha n) :=
  positionConvolution_measurable _ (barrierMollifier_spec n).1.continuous.measurable _
    (bellmanGauge_continuous.measurable.pow_const _)

/-- On the zero-velocity axis, the weight has precisely the integrable position power. -/
theorem barrier_weight_position_axis (beta X : ℝ) :
    bellmanGauge (X, 0) ^ beta = |X| ^ (beta / 3) := by
  have he := (sq_abs X).symm
  simp only [bellmanGauge, bellmanGaugePower, zero_pow (by decide : 6 ≠ 0),
    add_zero, he]
  rw [← Real.rpow_natCast_mul (abs_nonneg X), ← Real.rpow_mul (abs_nonneg X)]
  congr 1
  ring
end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
