module

public import DOZZ.Statements.Complex.ComplexPolydisc
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import DOZZ.GFFStructure.CirclePotential
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import DOZZ.GMC.FiniteGaussianTilt
public import DOZZ.GMC.FiniteGaussianExponentialIntegrability
public import DOZZ.GMC.FiniteGaussianProduct
public import Mathlib.Probability.Moments.Covariance
public import DOZZ.GMC.FieldChaosNegativePower

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal Distributions

namespace DOZZ.Proofs

def circleKernel (x : ℂ) (r : ℝ) (y : ℂ) (s : ℝ) : ℝ :=
  ∫ u, ∫ v, gffKernel u v ∂circleMeasure y s ∂circleMeasure x r

variable (v : ℝ≥0) (u : ℂ) {Ω ι S : Type*} [MeasurableSpace Ω] (y x : ℂ) [Fintype ι]
  [MeasurableSpace S] {a R : ℝ} {P : Measure Ω} (Z : Ω → ι → ℝ)
  (hZ : IsCenteredJointlyGaussian P Z) {ρ C k b : ℝ} (g : ℝ) {Φ : Ω → S → ℝ} {p : ℝ} (γ : ℝ)
  (ν : Measure S) (hΦ : DOZZ.IsCenteredGaussianField P Φ) (r : ℝ) (hg : 0 < g) (h : S → ℝ≥0)
  (hv : 0 < v) (hk : 0 < k) (s c : ℝ) (hb : 0 < b) (hρ : 0 < ρ) (j : ι) (hρ1 : ρ ≤ 1)

/-- Integrals against `circleMeasure x r` are circle averages over the circle of radius
`e^{-r}`. -/
theorem CirclePotential.integral_circleMeasure_eq_circleAverage {f : ℂ → ℝ} (hf : Measurable f) : ∫ u, f u ∂circleMeasure x r = circleAverage f x (Real.exp (-r)) := DOZZ.Proofs.integral_circleMeasure_eq_circleAverage x r hf

include hb in
/-- `log` is `1/b`-Lipschitz on `[b, ∞)`. -/
theorem CirclePotential.abs_log_sub_log_le {q : ℝ} (hp : b ≤ p) (hq : b ≤ q) :
    |Real.log p - Real.log q| ≤ |p - q| / b := by
  wlog hpq : q ≤ p generalizing p q
  · grind
  have hq0  := lt_of_lt_of_le hb hq
  have hp0  := lt_of_lt_of_le hb hp
  rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hq0 hpq)), abs_of_nonneg (sub_nonneg.2 hpq), ← Real.log_div hp0.ne' hq0.ne']
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans (Eq.trans_le (by field_simp) (div_le_div_of_nonneg_left (sub_nonneg.2 hpq) hb hq))

theorem CirclePotential.log_normPlus_nonneg : 0 ≤ Real.log (normPlus u) :=
  Real.log_nonneg (le_max_left _ _)

/-- `h = log |·|_+` is `1`-Lipschitz. -/
theorem CirclePotential.abs_log_normPlus_sub_le :
    |Real.log (normPlus u) - Real.log (normPlus x)| ≤ ‖u - x‖ := by
  have := CirclePotential.abs_log_sub_log_le one_pos (le_max_left 1 ‖u‖) (le_max_left 1 ‖x‖)
  calc _ ≤ |max ‖u‖ 1 - max ‖x‖ 1| := this.trans_eq (by grind)
    _ ≤ _ := (abs_max_sub_max_le_abs _ _ _).trans (abs_norm_sub_norm_le u x)

include hb

theorem CirclePotential.continuous_log_max :
    Continuous  fun u  => Real.log (max ‖u - y‖ b)  :=
  Continuous.log (by fun_prop)
    fun _ => (lt_of_lt_of_le hb (by simp)).ne'

theorem CirclePotential.abs_log_max_sub_le :
    |Real.log (max ‖u - y‖ b) - Real.log (max ‖x - y‖ b)| ≤ ‖u - x‖ / b := ((CirclePotential.abs_log_sub_log_le hb (by simp) (by simp)).trans (div_le_div_of_nonneg_right (abs_max_sub_max_le_abs _ _ _) hb.le)).trans (by
                                                                             gcongr
                                                                             exact (abs_norm_sub_norm_le ..).trans_eq (by simp))

omit hb in
/-- Mathlib's circle average of `log ‖· - w‖`, in `max` form. -/
theorem CirclePotential.circleAverage_log_norm_sub {c w : ℂ} (hR : 0 < R) :
    circleAverage (fun v => Real.log ‖v - w‖) c R = Real.log (max ‖w - c‖ R) := by
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hR.ne',
    show Real.log R + Real.posLog (R⁻¹ *  ‖c - w‖ ) = Real.log (max  ‖c - w‖  R) by
      rw [Real.posLog_eq_log_max_one (by positivity), ← Real.log_mul hR.ne' (by positivity),
        mul_max_of_nonneg _ _ hR.le, mul_one, mul_inv_cancel_left₀ hR.ne', max_comm], norm_sub_rev]

/-- The circle average of `log ‖· - y‖` is at most that of `log (max ‖· - y‖ b)`
(the two integrands are ordered off the single point `y`). -/
theorem CirclePotential.circleAverage_log_norm_sub_le (ha : a ≠ 0) :
    circleAverage (fun u => Real.log ‖u - y‖) x a ≤
      circleAverage (fun u => Real.log (max ‖u - y‖ b)) x a := by
  have hsub : circleAverage (fun u => Real.log (max ‖u - y‖ b) - Real.log ‖u - y‖) x a =
      _ -
        _ :=
    circleAverage_fun_sub (CirclePotential.continuous_log_max _ hb).continuousOn.circleIntegrable'
      (circleIntegrable_log_norm_sub_const a)
  have hcongr : circleAverage (fun u => Real.log (max ‖u - y‖ b) - Real.log ‖u - y‖) x a =
      circleAverage (fun u => max (Real.log (max ‖u - y‖ b) - Real.log ‖u - y‖) 0) x a := by
    apply circleAverage_congr_codiscreteWithin _ ha
    filter_upwards [compl_singleton_mem_codiscreteWithin y] with u hu
    exact (max_eq_left (sub_nonneg.2 (Real.log_le_log (norm_pos_iff.2 (sub_ne_zero.2 (Set.mem_compl_singleton_iff.1 hu))) (by simp)))).symm
  grind [circleAverage_nonneg_of_nonneg]

omit hb

/-- The circle average `C_y = ∫ h dσ_{y,s}` of the regular part. -/
def CirclePotential.regAvg (y : ℂ) (s : ℝ) : ℝ :=
  circleAverage (fun v => Real.log (normPlus v)) y (Real.exp (-s))

/-- The inner potential `φ(u) = ∫ G(u, v) dσ_{y,s}(v)`. -/
def CirclePotential.innerPot (y : ℂ) (s : ℝ) (u : ℂ) : ℝ :=
  -Real.log (max ‖u - y‖ (Real.exp (-s))) + Real.log (normPlus u) + CirclePotential.regAvg y s

theorem CirclePotential.continuous_innerPot : Continuous (CirclePotential.innerPot y s) := ((CirclePotential.continuous_log_max _ (Real.exp_pos _)).neg.add continuous_log_normPlus).add
                                                                       continuous_const

theorem CirclePotential.measurable_gffKernel : Measurable (gffKernel u) := ((Real.measurable_log.comp (by fun_prop)).neg.add
                                                               measurable_const).add continuous_log_normPlus.measurable

theorem CirclePotential.integral_gffKernel_circleMeasure :
    ∫ v, gffKernel u v ∂circleMeasure y s = CirclePotential.innerPot y s u := by
  rw [ fun x r => CirclePotential.integral_circleMeasure_eq_circleAverage x r (CirclePotential.measurable_gffKernel u) , show gffKernel u = ((fun _ => Real.log (normPlus u)) + fun v => Real.log (normPlus v)) -
      fun v => Real.log _ by
      funext v
      simp only [gffKernel, Pi.add_apply, Pi.sub_apply, norm_sub_rev u v]
      ring, circleAverage_sub ((circleIntegrable_const ..).add continuous_log_normPlus.continuousOn.circleIntegrable') (circleIntegrable_log_norm_sub_const _),
    circleAverage_add (by simp)
      continuous_log_normPlus.continuousOn.circleIntegrable',
    circleAverage_const, CirclePotential.circleAverage_log_norm_sub (Real.exp_pos _)]
  unfold CirclePotential.innerPot CirclePotential.regAvg
  ring

theorem CirclePotential.circleKernel_eq :
    circleKernel x r y s = circleAverage (CirclePotential.innerPot y s) x (Real.exp (-r)) := by
  unfold circleKernel
  rw [funext fun u => CirclePotential.integral_gffKernel_circleMeasure ..,  fun x r => CirclePotential.integral_circleMeasure_eq_circleAverage x r (CirclePotential.continuous_innerPot ..).measurable ]

theorem CirclePotential.circleAverage_innerPot :
    circleAverage (CirclePotential.innerPot y s) x (Real.exp (-r)) =
      -circleAverage (fun u => Real.log (max ‖u - y‖ (Real.exp (-s)))) x (Real.exp (-r)) +
        circleAverage (fun u => Real.log (normPlus u)) x (Real.exp (-r)) + CirclePotential.regAvg y s := by
  rw [show CirclePotential.innerPot y s = ((fun u => Real.log (normPlus u)) + fun _ => CirclePotential.regAvg ..) -
      fun u => Real.log _ by
      funext u
      simp only [CirclePotential.innerPot, Pi.add_apply, Pi.sub_apply]
      ring, circleAverage_sub (continuous_log_normPlus.continuousOn.circleIntegrable'.add (by simp))
      (CirclePotential.continuous_log_max _ (Real.exp_pos _)).continuousOn.circleIntegrable',
    circleAverage_add continuous_log_normPlus.continuousOn.circleIntegrable'
      (by simp), circleAverage_const]
  ring

theorem CirclePotential.abs_circleAverage_sub_le {g : ℂ → ℝ} {c : ℂ} {K : ℝ} (hg : CircleIntegrable g c R) (hK : ∀ u ∈ Metric.sphere c |R|, |g u - g c| ≤ K) : |circleAverage g c R - g c| ≤ K := by
  rw [abs_sub_le_iff]
  constructor
  · have := circleAverage_mono_on_of_le_circle (a := g c + K) hg
      fun u hu => by grind
    linarith
  · have := circleAverage_mono (circleIntegrable_const (g c - K) c R) hg
      fun u hu => by grind
    rw [circleAverage_const] at this
    linarith

include hρ in
theorem CirclePotential.abs_circleAverage_log_normPlus_sub_le (c : ℂ) :
    |circleAverage (fun u => Real.log (normPlus u)) c ρ - Real.log (normPlus c)| ≤ ρ := by
  grind [CirclePotential.abs_circleAverage_sub_le, continuous_log_normPlus.continuousOn.circleIntegrable', mem_sphere_iff_norm, CirclePotential.abs_log_normPlus_sub_le]

include hρ1 in
theorem CirclePotential.circleAverage_log_normPlus_bounds {c : ℂ} (hR : 0 ≤ R) (hc : ‖c‖ ≤ R) (hρ0 : 0 < ρ) :
    0 ≤ circleAverage (fun u => Real.log (normPlus u)) c ρ ∧
      circleAverage (fun u => Real.log (normPlus u)) c ρ ≤ Real.log (1 + R) := by
  constructor
  · grind [circleAverage_nonneg_of_nonneg, CirclePotential.log_normPlus_nonneg]
  · apply circleAverage_mono_on_of_le_circle continuous_log_normPlus.continuousOn.circleIntegrable'
    intro u hu
    rw [mem_sphere_iff_norm, abs_of_pos hρ0] at hu
    apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left ..))
    have := norm_sub_norm_le u c
    grind

theorem abs_circleKernel_sub_log_le : ∀ R , 0 ≤ R → ∀ x y , ‖x‖ ≤ R → ‖y‖ ≤ R → ∀ r s , 0 ≤ r → 0 ≤ s →
    |circleKernel x r y s -
        Real.log (1 / max ‖x - y‖ (max (Real.exp (-r)) (Real.exp (-s))))| ≤
      Real.log 3 + 2 * Real.log (1 + R) := by
  intro R hR x y hx hy r s hr hs
  have ha : 0 < Real.exp (-r) := Real.exp_pos _
  have hb : 0 < Real.exp (-s) := Real.exp_pos _
  have hgI : CircleIntegrable (fun u => Real.log (max ‖u - y‖ _)) x
      (Real.exp (-r)) := (CirclePotential.continuous_log_max _ hb).continuousOn.circleIntegrable'
  -- upper bound on the average of the truncated logarithm
  have hg_upper : circleAverage (fun u => Real.log (max ‖u - y‖ (Real.exp (-s)))) x
      (Real.exp (-r)) ≤
        Real.log 3 + Real.log (max ‖x - y‖ (max (Real.exp (-r)) (Real.exp (-s)))) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    apply circleAverage_mono_on_of_le_circle hgI
    intro u hu
    rw [mem_sphere_iff_norm, abs_of_pos ha] at hu
    apply Real.log_le_log (by positivity)
    have := norm_sub_le_norm_sub_add_norm_sub u x y
    grind
  -- lower bound on the average of the truncated logarithm
  have hg_lower : Real.log (max ‖x - y‖ (max (Real.exp (-r)) (Real.exp (-s)))) ≤
      circleAverage (fun u => Real.log (max ‖u - y‖ (Real.exp (-s)))) x (Real.exp (-r)) := by
    have hb_le : Real.log (Real.exp (-s)) ≤
        circleAverage (fun u => Real.log (max ‖u - y‖ (Real.exp (-s)))) x (Real.exp (-r)) := by
      have := circleAverage_mono (by simp) hgI fun u _ => Real.log_le_log hb (by simp)
      rwa [circleAverage_const] at this
    have hxy_le : Real.log (max ‖x - y‖ (Real.exp (-r))) ≤
        circleAverage (fun u => Real.log (max ‖u - y‖ (Real.exp (-s)))) x (Real.exp (-r)) := by
      have h1 := CirclePotential.circleAverage_log_norm_sub_le y x hb ha.ne'
      grind [CirclePotential.circleAverage_log_norm_sub, norm_sub_rev]
    grind
  -- the regular parts
  have hhx := CirclePotential.circleAverage_log_normPlus_bounds (Real.exp_le_one_iff.2 (by linarith)) hR hx ha
  have hhy := CirclePotential.circleAverage_log_normPlus_bounds (Real.exp_le_one_iff.2 (by linarith)) hR hy hb
  rw [CirclePotential.circleKernel_eq, CirclePotential.circleAverage_innerPot, one_div, Real.log_inv]
  unfold CirclePotential.regAvg
  grind

theorem abs_circleKernel_sub_gffKernel_le : ∀ x y , ∀ r s , Real.exp (-r) + Real.exp (-s) ≤ ‖x - y‖ →
    |circleKernel x r y s - gffKernel x y| ≤ Real.exp (-r) + Real.exp (-s) := by
  intro x y r s hxy
  have ha : 0 < Real.exp (-r) := Real.exp_pos _
  have hb : 0 < Real.exp (-s) := Real.exp_pos _
  have hsphere : Set.EqOn (fun u => Real.log (max ‖u - y‖ (Real.exp (-s))))
      (fun u => Real.log ‖u - y‖) (Metric.sphere x |Real.exp (-r)|) := by
    intro u hu
    rw [mem_sphere_iff_norm, abs_of_pos ha] at hu
    have := norm_sub_le_norm_sub_add_norm_sub x u y
    grind [norm_sub_rev, max_eq_left]
  have hlog : circleAverage (fun u => Real.log (max ‖u - y‖ (Real.exp (-s)))) x
      (Real.exp (-r)) = Real.log ‖x - y‖ := by
    grind [circleAverage_congr_sphere, CirclePotential.circleAverage_log_norm_sub, norm_sub_rev]
  have hX := CirclePotential.abs_circleAverage_log_normPlus_sub_le ha x
  have hY := CirclePotential.abs_circleAverage_log_normPlus_sub_le hb y
  rw [CirclePotential.circleKernel_eq, CirclePotential.circleAverage_innerPot, hlog]
  unfold gffKernel CirclePotential.regAvg
  grind

theorem abs_circleKernel_sub_integral_gffKernel_le : ∀ x y : ℂ, ∀ r s : ℝ,
    |circleKernel x r y s - ∫ v, gffKernel x v ∂circleMeasure y s| ≤
      (Real.exp s + 1) * Real.exp (-r) := by
  intro x y r s
  rw [CirclePotential.circleKernel_eq, CirclePotential.integral_gffKernel_circleMeasure]
  have ha : 0 < Real.exp (-r) := Real.exp_pos _
  have hb : 0 < Real.exp (-s) := Real.exp_pos _
  refine CirclePotential.abs_circleAverage_sub_le (CirclePotential.continuous_innerPot y s).continuousOn.circleIntegrable'
    fun u hu => ?_
  rw [mem_sphere_iff_norm, abs_of_pos ha] at hu
  have h1 := CirclePotential.abs_log_max_sub_le u y x hb
  have h2 := CirclePotential.abs_log_normPlus_sub_le u x
  have heq : CirclePotential.innerPot y s u - CirclePotential.innerPot y s x =
      -(Real.log (max ‖u - y‖ (Real.exp (-s))) - Real.log (max ‖x - y‖ (Real.exp (-s)))) +
        (Real.log (normPlus u) - Real.log (normPlus x)) := by
    unfold CirclePotential.innerPot
    ring
  have h3 : ‖u - x‖ / Real.exp (-s) = Real.exp s * Real.exp (-r) := by
    rw [hu, Real.exp_neg s, div_inv_eq_mul, mul_comm]
  grind

include hv

/-- Chernoff's upper-tail bound for a centered Gaussian with positive variance. -/
theorem gaussianReal_upper_tail_bound (hb : 0 ≤ b) :
    gaussianReal 0 v (Set.Ioi b) ≤
      ENNReal.ofReal (Real.exp (-b ^ 2 / (2 * v))) := by
  let s  := b / v
  let f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (s * x))
  let ε  := ENNReal.ofReal (Real.exp (s * b))
  calc
    _ ≤ (∫⁻ x, f x ∂gaussianReal 0 v) / ε := (measure_mono (by
        intro x hx
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left hx.le (by positivity))).trans (meas_ge_le_lintegral_div (by fun_prop) (by positivity) (by simp [ε]))
    _ = ENNReal.ofReal (Real.exp (-b ^ 2 / (2 * v))) := by
      rw [show  ∫⁻ x, f x ∂gaussianReal 0 v  =
      ENNReal.ofReal (Real.exp (v * s ^ 2 / 2)) by
          exact (ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal s) (ae_of_all _ fun x => (Real.exp_pos _).le)).symm.trans (by
                  congr 1
                  change mgf id (gaussianReal ..) s = _
                  rw [mgf_id_gaussianReal]
                  simp), show ε = ENNReal.ofReal _ by rfl,
        ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
      grind

/-- Chernoff's lower-tail bound for a centered Gaussian; obtained by symmetry from the upper-tail
bound. -/
theorem gaussianReal_lower_tail_bound (hb : b ≤ 0) :
    gaussianReal 0 v (Set.Iio b) ≤
      ENNReal.ofReal (Real.exp (-b ^ 2 / (2 * v))) := by
  calc
    _ =
        gaussianReal 0 v ((fun x  => -x) ⁻¹' Set.Ioi (-b)) := by simp
    _ = (gaussianReal 0 v).map (fun x  => -x) (Set.Ioi (-b)) := by
          rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
    _ ≤ _ := Eq.trans_le (by
          rw [gaussianReal_map_neg]
          simp) ((gaussianReal_upper_tail_bound v hv (neg_nonneg.mpr hb)).trans_eq (by simp))

omit hv

include hZ in
/-- A finite Wick tilt shifts a Gaussian barrier coordinate by the covariance pairing; the
barrier-violation expectation is bounded by the Gaussian Chernoff tail of that shifted coordinate.
This form includes the two-root tilt used in the mixed-cutoff GMC kernel. -/
theorem finite_gaussian_tilt_barrier_tail_bound (tilt : ι → ℝ) (hgap : ∑ k, gaussianCovariance P (fun ω => Z ω j)
      (fun ω => Z ω k) * tilt k < b) (hv : 0 < gaussianVariance P (fun ω => Z ω j)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp
        ((∑ k, tilt k * Z ω k) -
          (∑ k, ∑ l, tilt k * gaussianCovariance P
            (fun ω => Z ω k) (fun ω => Z ω l) * tilt l) / 2)) *
      (Set.indicator {ω | b < Z ω j} (fun _ => 1) ω) ∂P ≤
        ENNReal.ofReal (Real.exp
          (-(b - ∑ k, gaussianCovariance P (fun ω => Z ω j)
              (fun ω => Z ω k) * tilt k) ^ 2 /
            (2 * gaussianVariance P (fun ω => Z ω j)))) := by
  classical
  obtain ⟨v, hmap, _, hvar⟩ := coordinate_mean_variance hZ j
  let Zi : Ω → ℝ := fun ω => Z ω j
  let shift : ι → ℝ := fun k => ∑ l, gaussianCovariance P
    (fun ω => Z ω k) (fun ω => Z ω l) * tilt l
  let m  := ∑ k, gaussianCovariance P
    (fun ω => Z ω j) (fun ω => Z ω k) * tilt k
  let event : (ι → ℝ) → ℝ≥0∞ := fun z => if b < z j then 1 else 0
  have hZi  := hZ.2.1 j
  have hvR : 0 < (v : ℝ) := by linarith
  have hTilt := finite_gaussian_tilt hZ tilt event (by
      refine Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply j)) ?_ ?_
      · fun_prop
      fun_prop)
  have hshiftEvent ω :
      event (fun k => Z ω k + shift k) =
        Set.indicator {ω' | b - m < Zi ω'} (fun _ => (1 : ℝ≥0∞)) ω := by
    change (if b < _ + m then 1 else 0) =
       if _ < Zi ω then 1 else 0 
    grind
  calc
    _ = ∫⁻ ω, ENNReal.ofReal (Real.exp
          ( ∑ k, tilt k * Z ω k  -
            (∑ k, ∑ l, tilt k * gaussianCovariance P
              (fun ω => Z ω k) (fun ω => Z ω l) * tilt l) / 2)) *
            event (Z ω) ∂P := by
              rfl
    _ ≤ _ := Eq.trans_le (by assumption) (by
      have hpre :
           ∫⁻ ω, event  fun k => Z ω k + shift k  ∂P  =
            gaussianReal 0 v (Set.Ioi (b - m)) := by
        calc
          _ = ∫⁻ ω,  Set.indicator {ω | b - m < Zi ω}
              (fun _ => (1 : ℝ≥0∞)) ω  ∂P := by
                grind
          _ = P.map Zi (Set.Ioi (b - m)) := by
                rw [show {ω | b - m < Zi ω} = Zi ⁻¹' Set.Ioi _ by rfl]
                exact (lintegral_indicator_one₀
                        (hZi.nullMeasurableSet_preimage measurableSet_Ioi)).trans (Measure.map_apply_of_aemeasurable hZi measurableSet_Ioi).symm
          _ = _ := by grind
      have hgauss := gaussianReal_upper_tail_bound v (by assumption) (sub_pos.mpr hgap).le
      grind)

/-- The finite Gaussian tilt corresponding to two equal-charge roots. -/
def twoRootTilt {ι : Type*} [DecidableEq ι]
    (root₁ root₂ : ι) (g : ℝ) : ι → ℝ :=
  fun i => if i = root₁ then g else if i = root₂ then g else 0

/-- The Wick product of two root exponentials is the common two-root Gaussian tilt density,
multiplied by the deterministic exponential of the cross covariance. -/
theorem finite_gaussian_two_root_wick_tilt_integral_identity [DecidableEq ι] (root₁ root₂ : ι) (h₁₂ : root₁ ≠ root₂) (B : Ω → ℝ≥0∞) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp
        (g * Z ω root₁ - g ^ 2 / 2 * gaussianVariance P
            (fun ω => Z ω root₁))) *
      ENNReal.ofReal (Real.exp
        (g * Z ω root₂ - g ^ 2 / 2 * gaussianVariance P
            (fun ω => Z ω root₂))) * B ω ∂P =
      ENNReal.ofReal (Real.exp (g ^ 2 * gaussianCovariance P
        (fun ω => Z ω root₁) (fun ω => Z ω root₂))) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp
          ((∑ i, twoRootTilt root₁ root₂ g i * Z ω i) -
            (∑ i, ∑ j, twoRootTilt root₁ root₂ g i *
              gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) *
              twoRootTilt root₁ root₂ g j) / 2)) * B ω ∂P := by
  classical
  let tilt  := twoRootTilt root₁ root₂ g
  have hcoef i : tilt i =
      (if i = root₁ then g else 0) + (if i = root₂ then g else 0) := by
    by_cases hi₁ : i = root₁
    · simp_all [tilt, twoRootTilt]
    simp [tilt, twoRootTilt, hi₁]
  have hlin ω : ∑ i, tilt i * Z ω i =
      g * Z ω root₁ + g * Z ω root₂ := by
    rw [show (∑ i, tilt i * Z ..) =
        ∑ i, ((if i = root₁ then g else 0) * Z ω i +
          (if i = root₂ then g else 0) * Z ω i) by
          grind, Finset.sum_add_distrib]
    simp
  have hquad : (∑ i, ∑ j, tilt i *
      gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) * tilt j) =
      g ^ 2 * gaussianVariance P (fun ω => Z ω root₁) +
        g ^ 2 * gaussianCovariance P (fun ω => Z ω root₁)
          (fun ω => Z ω root₂) +
        g ^ 2 * gaussianCovariance P (fun ω => Z ω root₂)
          (fun ω => Z ω root₁) +
        g ^ 2 * gaussianVariance P (fun ω => Z ω root₂) := by
    simp_rw [hcoef]
    simp only [Finset.sum_add_distrib, add_mul, mul_add]
    simp [gaussianVariance]
    ring
  have hcovsym : gaussianCovariance P (fun ω => Z ω root₁)
      (fun ω => Z ω root₂) = gaussianCovariance P
        (fun ω => Z ω root₂) (fun ω => Z ω root₁) := by
    unfold gaussianCovariance
    grind
  have hexp ω :
      (g * Z ω root₁ - g ^ 2 / 2 * gaussianVariance P
          (fun ω => Z ω root₁) +
        (g * Z ω root₂ - g ^ 2 / 2 * gaussianVariance P
          fun ω => Z ω root₂)) =
        g ^ 2 * gaussianCovariance P (fun ω => Z ω root₁)
          (fun ω => Z ω root₂) +
          ((∑ i, tilt i * Z ω i) -
            (∑ i, ∑ j, tilt i * gaussianCovariance P
              (fun ω => Z ω i) (fun ω => Z ω j) * tilt j) / 2) := by
    grind
  calc
    _ = ∫⁻ ω, ENNReal.ofReal (Real.exp
          ((g * Z ω root₁ - g ^ 2 / 2 * gaussianVariance P
              fun ω => Z ω root₁) +
            (g * Z ω root₂ - g ^ 2 / 2 * gaussianVariance P
              fun ω => Z ω root₂))) * B ω ∂P := by
          grind [ENNReal.ofReal_mul, Real.exp_pos, Real.exp_add]
    _ = ∫⁻ ω, ENNReal.ofReal (Real.exp
          (g ^ 2 * gaussianCovariance P (fun ω => Z ω root₁)
            fun ω => Z ω root₂)) *
          (ENNReal.ofReal (Real.exp
            ((∑ i, tilt i * Z ω i) -
              (∑ i, ∑ j, tilt i * gaussianCovariance P
                (fun ω => Z ω i) (fun ω => Z ω j) * tilt j) / 2)) * B ω) ∂P := by
          apply lintegral_congr_ae
          exact ae_of_all _ fun ω => by
           change ENNReal.ofReal _ * B ω = _
           rw [hexp ω, Real.exp_add, ENNReal.ofReal_mul (by positivity)]
           ac_rfl
    _ = _ := by
          rw [lintegral_const_mul' _ _ (by simp)]

include hk

/-- Once the barrier slope exceeds the tilted mean slope, Gaussian tails decay exponentially
uniformly when the variance is at most linear in the scale. -/
theorem gaussian_barrier_tail_rate (m : ℝ) {v : ℝ} (hgap : g < a) (hC : C ≤ (a - g) * k / 2) (hmean : m ≤ g * k + C) (hv : 0 < v) (hvUpper : v ≤ 2 * k) :
    Real.exp (- (a * k - m) ^ 2  / (2 * v)) ≤
      Real.exp (-((a - g) ^ 2 * k / 16)) := by
  have hquad : (a - g) ^ 2 * k / 16 ≤ (a * k - m) ^ 2 / (2 * v) := by
    apply (le_div_iff₀ (by positivity)).2
    calc
      _ ≤
           (a - g) ^ 2 * k / 16  * (4 * k) := by
            apply mul_le_mul_of_nonneg_left
            · linarith
            positivity
      _ = ((a - g) * k / 2) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) 2
  apply Real.exp_le_exp.mpr
  grind

include hZ hg

/-- A one-root Wick tilt has an exponentially small coarse-scale barrier tail when the tilted
mean and variance differ from their linear scale asymptotics by a bounded amount. This is the
uniform estimate used for the discarded mass in the good/bad circle construction. -/
theorem finite_gaussian_tilt_coarse_barrier_tail_rate (fine coarse : ι) (hga : g < a) (hCk : C < k) (hvar : |gaussianVariance P (fun ω => Z ω coarse) - k| ≤ C) (hcov : |gaussianCovariance P (fun ω => Z ω coarse)
      (fun ω => Z ω fine) - k| ≤ C) (hgapScale : g * C ≤ (a - g) * k / 2) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp
        (g * Z ω fine - g ^ 2 / 2 * gaussianVariance P (fun ω => Z ω fine))) *
      (Set.indicator {ω | a * k < Z ω coarse}
        (fun _ => 1) ω) ∂P ≤
      ENNReal.ofReal (Real.exp (-((a - g) ^ 2 * k / 16))) := by
  have hcovUpper : gaussianCovariance P (fun ω => Z ω coarse)
      (fun ω => Z ω fine) ≤ k + C := by
    grind
  have hvarLower : k - C ≤ gaussianVariance P (fun ω => Z ω coarse) := by
    grind
  have hvarUpper : gaussianVariance P (fun ω => Z ω coarse) ≤ k + C := by
    grind
  have hvariancePos : 0 < gaussianVariance P (fun ω => Z ω coarse) := by
    linarith
  have hrate := gaussian_barrier_tail_rate g hk (g * gaussianCovariance P (fun ω => Z ..) fun ω => Z ..) hga hgapScale (by nlinarith) hvariancePos (by linarith)
  calc
    _ ≤ ENNReal.ofReal (Real.exp
        (-(a * k - g * gaussianCovariance P (fun ω => Z ω coarse)
          fun ω => Z ω fine) ^ 2 /
          (2 * gaussianVariance P fun ω => Z ω coarse))) := by
            classical
            let tilt : ι → ℝ := fun k => if k = fine then g else 0
            have hlin (ω : Ω) : ∑ k, tilt k * Z ω k = g * Z ω fine := by
              simp [tilt]
            have hquad : (∑ k, ∑ l, tilt k * gaussianCovariance P
                (fun ω => Z ω k) (fun ω => Z ω l) * tilt l) =
                g ^ 2 * gaussianVariance P (fun ω => Z ω fine) := by
              simp [tilt, gaussianVariance]
              ring
            have hshift : ∑ k, gaussianCovariance P (fun ω => Z ω coarse)
                (fun ω => Z ω k) * tilt k =
                  g * gaussianCovariance P (fun ω => Z ω coarse) (fun ω => Z ω fine) := by
              simp [tilt]
              ring
            have hgen := finite_gaussian_tilt_barrier_tail_bound (b := a * k) Z hZ coarse tilt (by nlinarith) hvariancePos
            grind
    _ ≤ _ := by
          gcongr

include hρ hρ1 in
/-- A pair of Wick roots restricted to the good coarse barrier has the expected spatial power
bound once the admissible covariance errors are small relative to scale. The two-root tilt tail
and the logarithmic cross-covariance estimate enter separately, matching the good-mass second
moment calculation. -/
theorem finite_gaussian_wick_pair_good_barrier_power_bound [DecidableEq ι] (root₁ : ι) {root₂ coarse : ι} (h₁₂ : root₁ ≠ root₂) {η d κ : ℝ} (hga : a < 2 * g) (hη : 0 < η) (hη1 : η < 1) (hCsmall : C ≤ η * k) (hoffset : 2 * g * C + 1 ≤ η * (2 * g - a) * k) (hvar : |gaussianVariance P (fun ω => Z ω coarse) - k| ≤ C) (hcov₁ : |gaussianCovariance P (fun ω => Z ω coarse)
      (fun ω => Z ω root₁) - k| ≤ C) (hcov₂ : |gaussianCovariance P (fun ω => Z ω coarse)
      (fun ω => Z ω root₂) - k| ≤ C) (hd : 0 < d) (hdρ : d ≤ ρ) (hcov : gaussianCovariance P (fun ω => Z ω root₁)
      (fun ω => Z ω root₂) ≤ Real.log (1 / ρ) + C) (hfloor : Real.log (1 / ρ) - 1 < k) (hκ : 0 ≤ κ) (hκrate : g ^ 2 -
      ((1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η))) ≤ κ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp
        (g * Z ω root₁ - g ^ 2 / 2 * gaussianVariance P
            (fun ω => Z ω root₁))) *
      ENNReal.ofReal (Real.exp
        (g * Z ω root₂ - g ^ 2 / 2 * gaussianVariance P
            (fun ω => Z ω root₂))) *
      Set.indicator {ω | Z ω coarse ≤ a * k} (fun _ => 1) ω ∂P ≤
      ENNReal.ofReal ((Real.exp (g ^ 2 * C +
        ((1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η)))) * d ^ (-κ))) := by
  let θ  := (1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η))
  let good  := Set.indicator {ω | Z ω coarse ≤ a * k}
    fun _ => (1 : ℝ≥0∞)
  have htail : ∫⁻ ω, ENNReal.ofReal (Real.exp ((∑ i, twoRootTilt root₁ root₂ g i * Z ω i) - (∑ i, ∑ j, twoRootTilt root₁ root₂ g i * gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) * twoRootTilt root₁ root₂ g j) / 2)) * (Set.indicator {ω | Z ω coarse ≤ a * k} (fun _ => (1 : ℝ≥0∞)) ω) ∂P ≤ ENNReal.ofReal (Real.exp (-((1 - η) ^ 2 * (2 * g - a) ^ 2 * k / (2 * (1 + η))))) := by
      classical
      let tilt  := twoRootTilt root₁ root₂ g
      let m  := ∑ i, gaussianCovariance P (fun ω => Z ω coarse)
        (fun ω => Z ω i) * tilt i
      have hm : m = g * gaussianCovariance P (fun ω => Z ω coarse)
            (fun ω => Z ω root₁) +
          g * gaussianCovariance P (fun ω => Z ω coarse) (fun ω => Z ω root₂) := by
        dsimp only [m]
        have hpoint i :
            gaussianCovariance P (fun ω => Z ω coarse) (fun ω => Z ω i) * tilt i =
              (if i = root₁ then gaussianCovariance P (fun ω => Z ω coarse)
                (fun ω => Z ω i) * g else 0) +
              (if i = root₂ then gaussianCovariance P (fun ω => Z ω coarse)
                (fun ω => Z ω i) * g else 0) := by
          by_cases hi₁ : i = root₁
          · subst i
            change gaussianCovariance P (fun ω => Z ω coarse)
                (fun ω => Z ω root₁) *
                (if root₁ = root₁ then g else if root₁ = root₂ then g else 0) =
              (if root₁ = root₁ then
                gaussianCovariance P (fun ω => Z ω coarse) (fun ω => Z ω root₁) * g
                else 0) +
              (if root₁ = root₂ then
                gaussianCovariance P (fun ω => Z ω coarse) (fun ω => Z ω root₁) * g
                else 0)
            grind
          simp [tilt, twoRootTilt, hi₁]
        rw [show (∑ i, gaussianCovariance P (fun ω => Z ω coarse)
            (fun ω => Z ω i) * tilt i) =
            ∑ i, ((if i = root₁ then gaussianCovariance P (fun ω => Z ω coarse)
              (fun ω => Z ω i) * g else 0) +
              (if i = root₂ then gaussianCovariance P (fun ω => Z ω coarse)
                (fun ω => Z ω i) * g else 0)) by
              grind, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        grind
      have hcov₁lower : k - C ≤ gaussianCovariance P (fun ω => Z ω coarse)
          (fun ω => Z ω root₁) := by grind
      have hcov₂lower : k - C ≤ gaussianCovariance P (fun ω => Z ω coarse)
          (fun ω => Z ω root₂) := by grind
      have hmLower : 2 * g * k - 2 * g * C ≤ m := by
        nlinarith
      have hvarLower : k - C ≤ gaussianVariance P (fun ω => Z ω coarse) := by
        grind
      have hvarUpper : gaussianVariance P (fun ω => Z ω coarse) ≤ (1 + η) * k := by
        grind
      have hv : 0 < gaussianVariance P (fun ω => Z ω coarse) := by
        nlinarith
      have hbarrierGap : (1 - η) * (2 * g - a) * k ≤ m - (a * k + 1) := by
        linarith
      have hclosed ω :
          (Set.indicator {ω | Z ω coarse ≤ a * k} (fun _ => (1 : ℝ≥0∞)) ω) ≤
            (Set.indicator {ω | Z ω coarse < a * k + 1}
              (fun _ => (1 : ℝ≥0∞)) ω) := by
        by_cases h : Z ω coarse ≤ a * k
        · simp [h, show Z ω coarse < a * k + 1 by linarith]
        · simp [h]
      calc
        _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp
              ((∑ i, tilt i * Z ω i) -
                (∑ i, ∑ j, tilt i * gaussianCovariance P
                  (fun ω => Z ω i) (fun ω => Z ω j) * tilt j) / 2)) *
              (Set.indicator {ω | Z ω coarse < a * k + 1}
                (fun _ => (1 : ℝ≥0∞)) ω) ∂P := by
              apply lintegral_mono_ae
              exact ae_of_all _ fun ω => mul_le_mul_of_nonneg_left (hclosed ω) (by positivity)
        _ ≤ ENNReal.ofReal (Real.exp
              (-((m - (a * k + 1)) ^ 2 /
                (2 * gaussianVariance P fun ω => Z ω coarse)))) := by
              have hmean : (∑ i, gaussianCovariance P (fun ω => Z ω coarse)
                  (fun ω => Z ω i) * tilt i) = m := rfl
              rw [← hmean]
              simpa [neg_div] using (by
                  classical
                  obtain ⟨v, hmap, _, hvar⟩ := coordinate_mean_variance (P := P) (Z := Z) hZ coarse
                  let Zi : Ω → ℝ := fun ω => Z ω coarse
                  let shift : ι → ℝ := fun k => ∑ l, gaussianCovariance P
                    (fun ω => Z ω k) (fun ω => Z ω l) * tilt l
                  let m  := ∑ k, gaussianCovariance P
                    (fun ω => Z ω coarse) (fun ω => Z ω k) * tilt k
                  let event : (ι → ℝ) → ℝ≥0∞ := fun z => if z coarse < (a * k + 1) then 1 else 0
                  have hZi  := hZ.2.1 coarse
                  have hvR : 0 < (v : ℝ) := by linarith
                  have hTilt := finite_gaussian_tilt (P := P) (Z := Z) hZ tilt event (by
                      refine Measurable.ite (measurableSet_lt (measurable_pi_apply coarse) measurable_const) ?_ ?_
                      · fun_prop
                      fun_prop)
                  have hshiftEvent ω :
                      event (fun k => Z ω k + shift k) =
                        Set.indicator {ω' | Zi ω' < (a * k + 1) - m} (fun _ => (1 : ℝ≥0∞)) ω := by
                    change (if Z ω coarse + m < (a * k + 1) then 1 else 0) =
                      (if Zi ω < (a * k + 1) - m then 1 else 0)
                    grind
                  calc
                    _ = ∫⁻ ω, ENNReal.ofReal (Real.exp
                          ((∑ k, tilt k * Z ω k) -
                            (∑ k, ∑ l, tilt k * gaussianCovariance P
                              (fun ω => Z ω k) (fun ω => Z ω l) * tilt l) / 2)) *
                            event (Z ω) ∂P := by
                              rfl
                    _ ≤ _ := Eq.trans_le (by assumption) (by
                      have hpre :
                          (∫⁻ ω, event (fun k => Z ω k + shift k) ∂P) =
                            gaussianReal 0 v (Set.Iio ((a * k + 1) - m)) := by
                        calc
                          _ = ∫⁻ ω, (Set.indicator {ω | Zi ω < (a * k + 1) - m}
                              (fun _ => (1 : ℝ≥0∞)) ω) ∂P := by
                                grind
                          _ = P.map Zi (Set.Iio ((a * k + 1) - m)) := by
                                rw [show {ω | (a * k + 1) - m > Zi ω} = Zi ⁻¹' Set.Iio ((a * k + 1) - m) by rfl]
                                exact (lintegral_indicator_one₀
                                        (hZi.nullMeasurableSet_preimage measurableSet_Iio)).trans (Measure.map_apply_of_aemeasurable hZi measurableSet_Iio).symm
                          _ = gaussianReal 0 v (Set.Iio ((a * k + 1) - m)) := by grind
                      have hgauss := gaussianReal_lower_tail_bound (b := (a * k + 1) - m) v (by assumption) (sub_neg.mpr (by
                                           have hpositive : 0 < (1 - η) * (2 * g - a) * k := by positivity
                                           linarith)).le
                      grind))
        _ ≤ ENNReal.ofReal (Real.exp
              (-((1 - η) ^ 2 * (2 * g - a) ^ 2 * k / (2 * (1 + η))))) := by
              simpa [neg_div] using ENNReal.ofReal_le_ofReal (by
                  have hquad : (1 - η) ^ 2 * (2 * g - a) ^ 2 * k /
                      (2 * (1 + η)) ≤
                      (m - (a * k + 1)) ^ 2 /
                        (2 * gaussianVariance P fun ω => Z ω coarse) := by
                    apply (le_div_iff₀ (by positivity)).2
                    calc
                      ((1 - η) ^ 2 * (2 * g - a) ^ 2 * k /
                          (2 * (1 + η))) *
                          (2 * gaussianVariance P fun ω => Z ω coarse) ≤
                        ((1 - η) ^ 2 * (2 * g - a) ^ 2 * k /
                          (2 * (1 + η))) * (2 * ((1 + η) * k)) := by
                            gcongr
                      _ = ((1 - η) * (2 * g - a) * k) ^ 2 := by field_simp
                      _ ≤ (m - (a * k + 1)) ^ 2 := by
                            gcongr
                  exact Real.exp_le_exp.mpr (by
                    grind))
  have hpair := finite_gaussian_two_root_wick_tilt_integral_identity (P := P) Z g root₁ root₂ h₁₂ good
  have htail' : ∫⁻ ω, ENNReal.ofReal (Real.exp
      ((∑ i, twoRootTilt root₁ root₂ g i * Z ω i) -
        (∑ i, ∑ j, twoRootTilt root₁ root₂ g i *
          gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) *
          twoRootTilt root₁ root₂ g j) / 2)) * good ω ∂P ≤
      ENNReal.ofReal (Real.exp (-θ * k)) := by
    grind
  calc
    _ = ENNReal.ofReal (Real.exp (g ^ 2 * gaussianCovariance P
          (fun ω => Z ω root₁) fun ω => Z ω root₂)) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp
          ((∑ i, twoRootTilt root₁ root₂ g i * Z ω i) -
            (∑ i, ∑ j, twoRootTilt root₁ root₂ g i *
              gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) *
              twoRootTilt root₁ root₂ g j) / 2)) * good ω ∂P := by
          assumption
    _ ≤ ENNReal.ofReal (Real.exp (g ^ 2 * gaussianCovariance P
          (fun ω => Z ω root₁) fun ω => Z ω root₂)) *
        ENNReal.ofReal (Real.exp (-θ * k)) := by
          gcongr
    _ ≤ ENNReal.ofReal (Real.exp (g ^ 2 * C + θ) * d ^ (-κ)) := (by
      simpa only [← ENNReal.ofReal_mul (Real.exp_nonneg _)] using
        ENNReal.ofReal_le_ofReal (by
          have hθ : 0 ≤ θ := (by positivity)
          have hlogρ : 0 ≤ Real.log (1 / ρ) := by
            bound
          have hinv : 1 / ρ ≤ 1 / d := by
            gcongr
          have hlog  :=
            Real.log_le_log (by positivity) hinv
          have hexponent : g ^ 2 * (gaussianCovariance P (fun ω => Z ω root₁) fun ω => Z ω root₂) - θ * k ≤
              g ^ 2 * C + θ + κ * Real.log (1 / d) := by
            nlinarith
          have hExp := Real.exp_le_exp.mpr hexponent
          have hfactor : Real.exp (g ^ 2 * C + θ + κ * Real.log (1 / d)) =
              Real.exp (g ^ 2 * C + θ) * d ^ (-κ) := by
            grind [Real.exp_add, Real.rpow_def_of_pos, Real.log_inv]
          calc
            Real.exp (g ^ 2 * (gaussianCovariance P (fun ω => Z ω root₁) fun ω => Z ω root₂)) * Real.exp (-θ * k) ≤ Real.exp (g ^ 2 * C + θ + κ * Real.log (1 / d)) := Eq.trans_le (by
                  rw [← Real.exp_add]
                  ring_nf) hExp
            _ = _ := hfactor))
    _ = ENNReal.ofReal (Real.exp (g ^ 2 * C +
          ((1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η)))) * d ^ (-κ)) := by
          rfl

omit hZ hk hg

/-- A fixed subcritical charge admits a barrier slope whose two-root power is locally integrable.
This is the scalar parameter choice underlying the good-mass construction. -/
theorem exists_fixed_charge_barrier_parameters (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∃ a κ , γ < a ∧ a < 2 * γ ∧
      κ = γ ^ 2 - (2 * γ - a) ^ 2 / 2 ∧ 0 < κ ∧ κ < 2 := by
  let gap  := 2 - γ ^ 2 / 2
  let δ  := min (γ / 2) (gap / (2 * γ + 1))
  have hgap : 0 < gap := by
    have hγsq  := pow_lt_pow_left₀ hγ2 hγ.le two_ne_zero
    grind
  have hδpos : 0 < δ := by
    positivity
  have hδγ : δ ≤ _ := min_le_left ..
  have hδgap' : _ * δ ≤ gap := (mul_comm ..).trans_le ((le_div_iff₀ (by positivity)).mp (min_le_right ..))
  have hγδ : γ * δ < gap := by
    linarith
  refine ⟨γ + δ, γ ^ 2 - (2 * γ - (γ + δ)) ^ 2 / 2, ?_, ?_, rfl, ?_, ?_⟩
  · linarith
  · linarith
  · nlinarith
  · rw [show 2 * γ - (γ + δ) = γ - δ by ring]
    dsimp [gap] at hγδ
    nlinarith

theorem gaussianReal_standard_scale_map :
    (gaussianReal 0 1).map (fun x  => c * x) =
      gaussianReal 0 ⟨c ^ 2, sq_nonneg c⟩ := by
  rw [gaussianReal_map_const_mul]
  congr 1
  · ring
  · apply Subtype.ext
    simp

/-- The sum of an arbitrary centered jointly Gaussian finite family and an independent common
centered Gaussian coordinate is again centered jointly Gaussian. -/
theorem independent_common_scalar_add_isCenteredJointlyGaussian (hZ : DOZZ.IsCenteredJointlyGaussian P Z) :
    DOZZ.IsCenteredJointlyGaussian (P.prod (gaussianReal 0 1))
       fun ω i => Z ω.1 i + c * ω.2  := by
  classical
  let Q  := gaussianReal 0 1
  let  := hZ.1
  let  := (inferInstance : IsProbabilityMeasure Q)
  refine ⟨inferInstance, ?_, ?_⟩
  · intro i
    exact (hZ.2.1 i).comp_fst.add (by fun_prop)
  · intro a
    let U : Ω → ℝ := fun ω => ∑ i, a i * Z ω i
    let V : ℝ → ℝ := fun x => (∑ i, a i) * c * x
    let S : Ω × ℝ → ℝ := fun ω => U ω.1 + V ω.2
    obtain ⟨hUmem, ⟨vU, hUmap⟩⟩ := hZ.2.2 a
    have hUlaw : HasLaw U _ P := ⟨hUmem.aemeasurable, hUmap⟩
    let d  := (∑ i, a i) * c
    have hUprod : HasLaw (fun ω : _ => U ω.1) _ (P.prod Q) :=
      hUlaw.comp measurePreserving_fst.hasLaw
    have hVprod : HasLaw (fun ω : _ => V ω.2)
        _ (P.prod Q) :=
      (show HasLaw V _ Q by
        refine ⟨?_, gaussianReal_standard_scale_map d⟩
        · fun_prop).comp measurePreserving_snd.hasLaw
    have hSumLaw : HasLaw S (gaussianReal 0 (vU + ⟨d ^ 2, sq_nonneg d⟩)) (P.prod Q) := by
      refine ⟨hUprod.aemeasurable.add hVprod.aemeasurable, ?_⟩
      convert gaussianReal_add_gaussianReal_of_indepFun (indepFun_prod₀ hUmem.aemeasurable
                                       (by fun_prop)) hUprod hVprod using 1; simp
    have hSsum ω :
        (∑ i, a i * (Z ω.1 i + c * ω.2)) = S ω := by
      calc
        _ =
            ∑ i, (a i * Z ω.1 i + a i * (c * ω.2)) := by
              field_simp
        _ = _ := Finset.sum_add_distrib.trans (by
              rw [← Finset.sum_mul]
              ring)
    refine ⟨?_, ⟨vU + ⟨d ^ 2, sq_nonneg d⟩, ?_⟩⟩
    · simpa only [hSsum] using (hSumLaw.memLp (memLp_id_gaussianReal (2 : ℝ≥0)) : MemLp S 2 (P.prod Q))
    · simpa only [hSsum] using hSumLaw.map_eq

/-- The common scalar increases every covariance entry by its variance. -/
theorem gaussianCovariance_independent_common_scalar_add (hZ : DOZZ.IsCenteredJointlyGaussian P Z) (i : ι) :
    DOZZ.gaussianCovariance (P.prod (gaussianReal 0 1))
      (fun ω => Z ω.1 i + c * ω.2) (fun ω => Z ω.1 j + c * ω.2) =
        DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) + c ^ 2 := by
  classical
  let Q  := gaussianReal 0 1
  let μ  := P.prod Q
  let Xi : Ω × ℝ → ℝ := fun ω => Z ω.1 i
  let Xj : Ω × ℝ → ℝ := fun ω => Z ω.1 j
  let N : Ω × ℝ → ℝ := fun ω => c * ω.2
  let Zi : Ω → ℝ := fun ω => Z ω i
  let Zj : Ω → ℝ := fun ω => Z ω j
  let v : ℝ≥0 := ⟨c ^ 2, sq_nonneg c⟩
  have  := hZ.1
  let hfst : MeasurePreserving Prod.fst μ P := measurePreserving_fst
  let hsnd : MeasurePreserving Prod.snd μ Q := measurePreserving_snd
  have hiMem : MemLp Zi 2 P := by
    obtain ⟨hm, _⟩ := hZ.2.2 (Pi.single i 1)
    simpa [Pi.single_apply] using hm
  have hjMem : MemLp Zj 2 P := by
    obtain ⟨hm, _⟩ := hZ.2.2 (Pi.single j 1)
    simpa [Pi.single_apply] using hm
  have hXi2 : MemLp Xi 2 μ := hiMem.comp_measurePreserving hfst
  have hXj2 : MemLp Xj 2 μ := hjMem.comp_measurePreserving hfst
  have hN2 : MemLp N 2 μ := (show MemLp _ 2 Q by exact (memLp_id_gaussianReal _).const_mul c).comp_measurePreserving hsnd
  obtain ⟨_, _, hmeanZi, _⟩ := coordinate_mean_variance hZ i
  obtain ⟨_, _, hmeanZj, _⟩ := coordinate_mean_variance hZ j
  have hmeanXi : (∫ ω, Xi ω ∂μ) = 0 := by
    have hmap := integral_map hfst.aemeasurable
      (by
        rw [hfst.map_eq]
        exact (hiMem.integrable (by simp)).aestronglyMeasurable)
    grind [hfst.map_eq]
  have hmeanXj : (∫ ω, Xj ω ∂μ) = 0 := by
    have hmap := integral_map hfst.aemeasurable
      (by
        rw [hfst.map_eq]
        exact (hjMem.integrable (by simp)).aestronglyMeasurable)
    grind [hfst.map_eq]
  have hNlaw : HasLaw N (gaussianReal 0 v) μ := by
    exact (show HasLaw _
_ Q by
refine ⟨by fun_prop, ?_⟩
exact gaussianReal_standard_scale_map c).comp hsnd.hasLaw
  have hmeanN : (∫ ω, N ω ∂μ) = 0 := hNlaw.integral_eq.trans (by simp)
  have hvarN : _ = c ^ 2 := (ProbabilityTheory.covariance_self hN2.aemeasurable).trans (hNlaw.variance_eq.trans (by rw [variance_id_gaussianReal]; rfl))
  have hN  := hN2
  have hXiN : Xi ⟂ᵢ[μ] N := indepFun_prod₀ (hZ.2.1 i)
                        (by fun_prop)
  have hXjN : Xj ⟂ᵢ[μ] N := indepFun_prod₀ (hZ.2.1 j)
                        (by fun_prop)
  have hNj  := hXjN.symm
  have hsumCov : ProbabilityTheory.covariance (Xi + N) (Xj + N) μ =
      ProbabilityTheory.covariance Xi Xj μ + ProbabilityTheory.covariance N N μ := by
    rw [ProbabilityTheory.covariance_add_left hXi2 hN (hXj2.add hN),
      ProbabilityTheory.covariance_add_right    hXi2 hXj2 hN,
      ProbabilityTheory.covariance_add_right    hN hXj2 hN]
    grind [ProbabilityTheory.IndepFun.covariance_eq_zero]
  have hcovXiXj : ProbabilityTheory.covariance Xi Xj μ =
      DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) := by
    have hcovMap : ProbabilityTheory.covariance Zi Zj _ =
        ProbabilityTheory.covariance (fun ω => Zi _)
          (fun ω => Zj _) μ :=
      ProbabilityTheory.covariance_map (by
        rw [hfst.map_eq]
        exact (hZ.2.1 i).aestronglyMeasurable) (by
        rw [hfst.map_eq]
        exact (hZ.2.1 j).aestronglyMeasurable) hfst.aemeasurable
    have hcovOrig : ProbabilityTheory.covariance Zi Zj P =
        DOZZ.gaussianCovariance P Zi Zj := by
      rw [ProbabilityTheory.covariance_eq_sub hiMem hjMem, hmeanZi, hmeanZj]
      simp [DOZZ.gaussianCovariance]
    grind [hfst.map_eq]
  rw [show (fun ω  => Z ω.1 i + c * ω.2) = Xi + N by rfl,
    show (fun ω  => Z ω.1 j + c * ω.2) = Xj + N by rfl, show DOZZ.gaussianCovariance μ _ _ =
      ProbabilityTheory.covariance (Xi + N) (Xj + N) μ by
        rw [ProbabilityTheory.covariance_eq_sub (hXi2.add hN) (hXj2.add hN), show (∫ ω, (Xi + N) ω ∂μ) = 0 by exact rfl.trans ((integral_add (hXi2.integrable (by norm_num)) (hN.integrable (by norm_num))).trans (by grind)), show (∫ ω, (Xj + N) ω ∂μ) = 0 by exact rfl.trans ((integral_add (hXj2.integrable (by norm_num)) (hN.integrable (by norm_num))).trans (by grind))]
        simp [DOZZ.gaussianCovariance]]
  grind

include hΦ

/-- A common independent Gaussian scalar preserves jointly measurable Gaussian fields. -/
theorem independent_common_scalar_add_isCenteredGaussianField :
    DOZZ.IsCenteredGaussianField (P.prod (gaussianReal 0 1))
       fun ω x => Φ ω.1 x + c * ω.2  := by
  constructor
  · exact (hΦ.1.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).add (measurable_const.mul (measurable_snd.comp measurable_fst))
  · intro n x
    exact independent_common_scalar_add_isCenteredJointlyGaussian _ c (hΦ.2 n x)

/-- The common scalar adds its variance to every field covariance. -/
theorem gaussianCovariance_field_independent_common_scalar_add (x y : S) :
    DOZZ.gaussianCovariance (P.prod (gaussianReal 0 1))
      (fun ω => Φ ω.1 x + c * ω.2) (fun ω => Φ ω.1 y + c * ω.2) =
        DOZZ.gaussianCovariance P (fun ω => Φ ω x) (fun ω => Φ ω y) + c ^ 2 := by
  let xy : Fin 2 → S := fun i => if i = 0 then x else y
  exact gaussianCovariance_independent_common_scalar_add _ c (1 : Fin 2) (hΦ.2 2 xy) (0 : Fin 2)

/-- The common Gaussian scalar multiplies the continuum mass by one Wick exponential. -/
theorem fieldChaosMass_independent_common_scalar_factor (ω : Ω) (z : ℝ) :
    DOZZ.fieldChaosMass (P.prod (gaussianReal 0 1))
        (fun ω x => Φ ω.1 x + c * ω.2) ν h γ (ω, z) =
      ENNReal.ofReal (Real.exp (γ * c * z - γ ^ 2 / 2 * c ^ 2)) *
        DOZZ.fieldChaosMass P Φ ν h γ ω := by
  have hvar x :
       ∫ u , (Φ u.1 x + c * u.2) ^ 2 ∂P.prod (gaussianReal 0 1)  =
         ∫ u, Φ u x ^ 2 ∂P  + c ^ 2 := by
    simpa [DOZZ.gaussianCovariance, pow_two] using
      gaussianCovariance_field_independent_common_scalar_add hΦ ..
  unfold DOZZ.fieldChaosMass
  have hpoint x :
      (h x : ℝ≥0∞) * ENNReal.ofReal (Real.exp (γ * (Φ ω x + c * z) - γ ^ 2 / 2 *
        ∫ u , (Φ u.1 x + c * u.2) ^ 2 ∂P.prod (gaussianReal 0 1))) =
      ENNReal.ofReal (Real.exp (γ * c * z - γ ^ 2 / 2 * c ^ 2)) *
        ((h x : ℝ≥0∞) * ENNReal.ofReal (Real.exp
          (γ * Φ ω x - γ ^ 2 / 2 * ∫ u, Φ u x ^ 2 ∂P))) := by
    rw [hvar, show γ * (Φ .. + c * z) - γ ^ 2 / 2 * ( ∫ u, Φ .. ^ 2 ∂P  + c ^ 2) =
       γ * c * z - γ ^ 2 / 2 * c ^ 2  +
        (γ * Φ .. - γ ^ 2 / 2 * ∫ u, Φ .. ^ 2 ∂P) by ring,
      Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    ac_rfl
  grind [lintegral_const_mul', ENNReal.ofReal_ne_top]

/-- The common Gaussian scalar contributes the usual exponential factor to every field moment. -/
theorem fieldChaosMoment_independent_common_scalar_factor [IsFiniteMeasure ν] (hh : Measurable h) (hhb : ∃ b , ∀ x, h x ≤ b) :
     ∫⁻ ω, DOZZ.fieldChaosMass (P.prod (gaussianReal 0 1))
        (fun ω x => Φ ω.1 x + c * ω.2) ν h γ ω ^ p ∂P.prod (gaussianReal 0 1)  =
      ENNReal.ofReal (Real.exp (γ ^ 2 * c ^ 2 / 2 * (p ^ 2 - p))) *
        ∫⁻ ω, DOZZ.fieldChaosMass P Φ ν h γ ω ^ p ∂P := by
  classical
  let Q  := gaussianReal 0 1
  let M  := (DOZZ.fieldChaosMass P Φ ν h γ)
  let G : ℝ → ℝ := fun z => Real.exp (γ * c * z - γ ^ 2 / 2 * c ^ 2)
  let F : Ω → ℝ≥0∞ := fun ω => M ω ^ p
  let H : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (G z) ^ p
  have hFmeas : AEMeasurable F P :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
      (centeredGaussianField_fieldChaosMass_measurable Φ hΦ h hh ..).aemeasurable
  have hmassFinite : ∀ᵐ ω ∂P, M ω ≠ ∞ := by
    by_cases hνzero : ν = 0
    · simp_all [M, DOZZ.fieldChaosMass]
    · have hS : Nonempty S := by
        obtain ⟨x, _⟩ := nonempty_of_measure_ne_zero
          (Measure.measure_univ_ne_zero.mpr hνzero)
        exact ⟨x⟩
      let  := hS
      exact centeredGaussianField_fieldChaosMass_ne_top_ae hΦ ⟨ν, inferInstance⟩ h hh hhb γ
  have hHmeas : AEMeasurable H Q := by
    fun_prop
  have hGpositive z : 0 < G z := Real.exp_pos _
  have hGpow z : G z ^ p =
      Real.exp ((p * γ * c) * z - p * (γ ^ 2 / 2 * c ^ 2)) := by
    grind [Real.rpow_def_of_pos, Real.log_exp]
  have hHintegral : (∫⁻ z, H z ∂Q) =
      ENNReal.ofReal (Real.exp (γ ^ 2 * c ^ 2 / 2 * (p ^ 2 - p))) := by
    rw [show (H) = fun z => ENNReal.ofReal _ by
      funext z
      exact ENNReal.ofReal_rpow_of_pos (hGpositive z), ← ofReal_integral_eq_lintegral_ofReal (by
        have hbase : Integrable (fun z : ℝ => Real.exp ((p * γ * c) * z)) Q :=
          integrable_exp_mul_gaussianReal _
        have hrepr : (fun z : ℝ => G z ^ p) = fun z =>
            Real.exp (-(p * (γ ^ 2 / 2 * c ^ 2))) * Real.exp ((p * γ * c) * z) := by
          funext z
          rw [hGpow z, ← Real.exp_add]
          ring_nf
        rw [hrepr]
        fun_prop) (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (by positivity) p), show (∫ z, G z ^ p ∂Q) =
      Real.exp _ by
        have hmgf : (∫ z , Real.exp ((p * γ * c) * z) ∂Q) =
            Real.exp ((p * γ * c) ^ 2 / 2) := by
          calc
            (∫ z , Real.exp ((p * γ * c) * z) ∂Q) = mgf id Q (p * γ * c) := rfl
            _ = Real.exp ((p * γ * c) ^ 2 / 2) := by
              rw [mgf_id_gaussianReal]
              simp
        calc
          (∫ z, G z ^ p ∂Q) =
              Real.exp (-(p * (γ ^ 2 / 2 * c ^ 2))) *
                ∫ z, Real.exp ((p * γ * c) * z) ∂Q := Eq.trans (by
                                                        congr 1
                                                        funext z
                                                        rw [hGpow z, ← Real.exp_add]
                                                        ring_nf) (integral_const_mul ..)
          _ = Real.exp (-(p * (γ ^ 2 / 2 * c ^ 2))) *
                Real.exp ((p * γ * c) ^ 2 / 2) := by grind
          _ = Real.exp (γ ^ 2 * c ^ 2 / 2 * (p ^ 2 - p)) := by
                rw [← Real.exp_add]
                ring_nf]
  have hfactor : ∀ᵐ u ∂P.prod Q,
      DOZZ.fieldChaosMass (P.prod Q) (fun ω x => Φ ω.1 x + c * ω.2) ν h γ u ^ p =
        F u.1 * H u.2 := by
    have hfst : MeasurePreserving Prod.fst (P.prod Q) P := measurePreserving_fst
    filter_upwards [hfst.quasiMeasurePreserving.ae hmassFinite] with u hu
    grind [fieldChaosMass_independent_common_scalar_factor, ENNReal.mul_rpow_of_ne_top, ENNReal.ofReal_ne_top]
  exact (lintegral_congr_ae hfactor).trans ((lintegral_prod_mul hFmeas hHmeas).trans (by rw [hHintegral]; ring))

end DOZZ.Proofs
