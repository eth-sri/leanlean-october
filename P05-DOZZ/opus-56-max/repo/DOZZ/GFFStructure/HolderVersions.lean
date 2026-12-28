module

public import DOZZ.GFFStructure.CirclePotential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology Interval

namespace DOZZ.Proofs

/-- Fourier coefficient in the clipped circle potential `DOZZ.circleLogPotential`. -/
def circleLogSeriesTerm (u θ : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ)^k * u^(k+1) * Real.sin ((k+1 : ℕ)*θ) / ((k+1 : ℕ) : ℝ)^2

variable {d u a b θ : ℝ} (hu : u ∈ Icc 0 1) (hd : 0 < d) (t : ℝ) (ha : 0 < a)
  (hθ : θ ∈ Ico 0 Real.pi) (k : ℕ)

include hu in
/-- Endpoint-uniform quadratic decay of the integrated Fourier coefficients. -/
theorem norm_circleLogSeriesTerm_le :
    ‖circleLogSeriesTerm u θ k‖ ≤ 1 / (k+1 : ℕ)^2 := by
  have hp : |u|^(k+1) ≤ 1 :=
    pow_le_one₀ (abs_nonneg u) (by grind)
  have hs := Real.abs_sin_le_one ((k+1 : ℕ)*θ)
  simp only [circleLogSeriesTerm, Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg (k+1) : (0 : ℝ) ≤ ((k+1 : ℕ) : ℝ))]
  bound

/-- The quadratic majorant is summable without excluding the endpoint u = 1. -/
theorem summable_circleLogSeries_majorant :
    Summable  fun k  => 1 / ((k+1 : ℕ) : ℝ)^2  :=
  (summable_nat_add_iff  1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num))

/-- Joint continuity of the integrated Fourier series up to the unit-radius endpoint. -/
theorem continuous_circleLogSeries :
    Continuous  fun p : Icc (0 : ℝ) 1 × ℝ => ∑' k, circleLogSeriesTerm p.1.val p.2 k  := by
  apply continuous_tsum  fun k => by unfold circleLogSeriesTerm; fun_prop 
    summable_circleLogSeries_majorant
  intro k p
  exact norm_circleLogSeriesTerm_le p.1.property k

/-- Integration of the k-th cosine yields the denominator squared in the series of
`DOZZ.circleLogPotential`. -/
theorem integral_circleLogCosine :
     ∫ t in 0..θ, (-1)^k * u^(k+1) * Real.cos ((k+1 : ℕ)*t) /
      (k+1 : ℕ)  = circleLogSeriesTerm u θ k := by
  rw [show (fun t : ℝ => (-1 : ℝ)^k * u^(k+1) * Real.cos _ /
    ((k+1 : ℕ) : ℝ)) =  fun t =>  (-1 : ℝ)^k * u^(k+1) /
    ((k+1 : ℕ) : ℝ)  * Real.cos (((k+1 : ℕ) : ℝ)*t)  by grind, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ (by positivity),
    integral_cos]
  simp only [mul_zero, Real.sin_zero, sub_zero, circleLogSeriesTerm]
  ring

/-- The real part of one complex Taylor coefficient is the circle cosine coefficient. -/
theorem re_circleLogTaylorTerm :
    ((-1)^(k+1+1) * (u * Complex.exp (t*Complex.I))^(k+1) /
      (k+1 : ℕ)).re =
      (-1)^k * u^(k+1) * Real.cos ((k+1 : ℕ)*t) / (k+1 : ℕ) := by
  rw [show (-1 : ℂ)^(k+1+1) = ((-1 : ℝ)^k : ℂ) by
      simp [pow_add], mul_pow, show Complex.exp _^(k+1) =
      Complex.exp (((k+1 : ℕ)*t : ℝ) * Complex.I) by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring]
  simp only [← Complex.ofReal_pow]
  rw [← mul_assoc, ← Complex.ofReal_mul]
  change ( _ *
    _  /
    (↑(_ : ℝ) : ℂ)).re = _
  rw [Complex.div_ofReal_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Real Fourier expansion of the logarithmic circle section inside the unit disk. -/
theorem hasSum_circleLogCosine (hu : |u| < 1) :
    HasSum (fun k  => (-1)^k * u^(k+1) * Real.cos ((k+1 : ℕ)*t) /
      (k+1 : ℕ)) (Real.log ‖1 + u * Complex.exp (t*Complex.I)‖) := by
  let z  := u * Complex.exp (t*Complex.I)
  have hz : ‖z‖ < 1 := by
    simp_all [z]
  have h0 := Complex.hasSum_taylorSeries_log hz
  have hshift : HasSum _ (Complex.log (1+z)) :=
    (hasSum_nat_add_iff 1 (f := fun n : ℕ => (-1 : ℂ)^(n+1) * z^n / (n : ℂ))).mpr
      (by simp_all)
  have h := Complex.hasSum_re hshift
  rw [Complex.log_re] at h
  exact h.congr_fun fun k => (re_circleLogTaylorTerm  ..).symm

include hu in
/-- A geometric majorant for the nonintegrated logarithmic cosine expansion. -/
theorem norm_circleLogCosine_le :
    ‖(-1)^k * u^(k+1) * Real.cos ((k+1 : ℕ)*t) / (k+1 : ℕ)‖ ≤ u^k := by
  have hp : 0 ≤ u^(k+1) := pow_nonneg hu.1 _
  simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_nonneg hu.1,
    abs_of_nonneg (Nat.cast_nonneg (k+1) : (0 : ℝ) ≤ ((k+1 : ℕ) : ℝ))]
  exact ((div_le_div_of_nonneg_right (mul_le_of_le_one_right hp (Real.abs_cos_le_one _)) (by positivity)).trans (div_le_self hp (by simp))).trans (by grind [mul_le_of_le_one_right, pow_nonneg])

/-- Termwise integration of the logarithmic Fourier expansion in the open disk. -/
theorem hasSum_integral_circleLogCosine (hu : u ∈ Ico 0 1) :
    HasSum (circleLogSeriesTerm u θ)
      (∫ t in 0..θ, Real.log ‖1 + u * Complex.exp (t*Complex.I)‖) := by
  simpa only [integral_circleLogCosine] using (intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
                                       (fun k (_ : ℝ) => u^k)
                                       (fun k => (show Continuous (fun t : ℝ =>
                                         (-1 : ℝ)^k * u^(k+1) * Real.cos ((k+1 : ℕ)*t) /
                                           ((k+1 : ℕ) : ℝ)) from by fun_prop).aestronglyMeasurable)
                                       (fun k => Eventually.of_forall fun t _ => norm_circleLogCosine_le ⟨hu.1, hu.2.le⟩ t k)
                                       (Eventually.of_forall fun _ _ => summable_geometric_of_lt_one hu.1 hu.2)
                                       (intervalIntegrable_const (a := 0) (b := θ))
                                       (Eventually.of_forall fun t _ => hasSum_circleLogCosine t (by grind)))

include hu in
/-- The logarithmic arc section has no pole before the antipodal angle, including u = 1. -/
theorem circleLogSection_ne_zero (ht : t ∈ Ico 0 Real.pi) :
    1 + u * Complex.exp (t*Complex.I) ≠ 0 := by
  have hc : -1 < Real.cos t := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi ht.1 le_rfl ht.2
  have hp : 0 < 1 + u * Real.cos t := by
    by_cases hcos : 0 ≤ Real.cos t
    · grind [add_pos_of_pos_of_nonneg, mul_nonneg]
    · have hm := mul_le_mul_of_nonpos_right hu.2 (le_of_not_ge hcos)
      linarith
  intro h
  have hr := congrArg Complex.re h
  simp at hr
  grind

include hθ

/-- The arc integral is continuous in the radius ratio all the way to the endpoint. -/
theorem continuous_circleLogArc :
    Continuous  fun u : Icc (0 : ℝ) 1 =>
      ∫ t in 0..θ, Real.log ‖1 + u.val * Complex.exp (t*Complex.I)‖  := by
  let clip : ℝ → ℝ := fun t => max 0 (min θ t)
  have hclip t : clip t ∈ Ico 0 Real.pi := by
    grind
  apply (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
(μ := volume) (f := fun u : Icc (0 : ℝ) 1 => fun t : ℝ =>
  Real.log ‖1 + (u.val : ℂ) * Complex.exp ((clip t : ℂ)*Complex.I)‖) (by
  apply Continuous.log (by fun_prop)
  intro p
  exact norm_ne_zero_iff.mpr (circleLogSection_ne_zero p.1.property _ (hclip p.2))) 0 θ).congr
  intro u
  apply intervalIntegral.integral_congr
  intro t ht
  grind [uIcc_of_le]

include hu

/-- The arc Fourier formula holds at unit radius ratio by continuous extension. -/
theorem integral_circleLog_eq_tsum_closed :
     ∫ t in 0..θ, Real.log ‖1 + u * Complex.exp (t*Complex.I)‖  =
      ∑' k, circleLogSeriesTerm u θ k := by
  apply (show EqOn _
      _
      {u : Icc (0 : ℝ) 1 | u.val < 1} by
      intro v hv
      exact (hasSum_integral_circleLogCosine (θ := θ) ⟨v.property.1, hv⟩).tsum_eq.symm).closure (continuous_circleLogArc hθ) (continuous_circleLogSeries.comp (continuous_id.prodMk continuous_const)) (x := ⟨u, hu⟩)
  rw [closure_subtype, show Subtype.val '' {u : Icc _ 1 | u.val < 1} = Ico (0 : ℝ) 1 by
      ext v
      constructor
      · grind
      · intro hv
        exact ⟨⟨v, hv.1, hv.2.le⟩, hv.2, rfl⟩, closure_Ico (by positivity)]
  assumption

omit hu hθ

/-- Squared geometric circle distance in cosine coordinates. -/
theorem norm_circleLogSection_sq :
    ‖d + a * Complex.exp (t*Complex.I)‖^2 =
      d^2 + a^2 + 2*d*a*Real.cos t := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  grind [Real.sin_sq_add_cos_sq]

/-- Swapping the center distance and circle radius preserves the geometric section norm. -/
theorem norm_circleLogSection_swap :
    ‖d + a * Complex.exp (t*Complex.I)‖ =
      ‖a + d * Complex.exp (t*Complex.I)‖ := by
  grind [norm_circleLogSection_sq, pow_left_inj₀]

include hd ha

/-- Interior intersection produces an arccos argument strictly between minus one and one. -/
theorem circleLog_intersection_argument (hb : 0 < b) (hupper : b < d+a) (hlower : |d-a| < b) :
    (b^2-d^2-a^2)/(2*d*a) ∈ Ioo (-1) 1 := by
  constructor
  · apply (lt_div_iff₀ (by positivity)).mpr
    have hs : (d-a)^2 < b^2 := by
      grind [sq_abs, sq, mul_self_lt_mul_self] 
    linarith
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith

include hθ

/-- Arc integration of the unnormalized section gives the quadratic Fourier series
`circleLogSeriesTerm`. -/
theorem integral_geometric_circleLog_arc :
     ∫ t in 0..θ, Real.log ‖d+a*Complex.exp (t*Complex.I)‖  =
      θ*Real.log (max d a) + ∑' k, circleLogSeriesTerm (min d a / max d a) θ k := by
  have hu : min d a / max d a ∈ Icc (0 : ℝ) 1 := by
      have hc : 0 < max d a := hd.trans_le (by simp)
      exact ⟨by positivity,
        (div_le_one hc).mpr (by simp)⟩
  have hc : 0 < max d a := hd.trans_le (by simp)
  have heq : EqOn (fun t : ℝ => Real.log
      ‖(d : ℂ)+(a : ℂ)*Complex.exp ((t : ℂ)*Complex.I)‖)
      (fun t => Real.log (max d a) + Real.log
        ‖1+((min d a/max d a : ℝ) : ℂ)*Complex.exp ((t : ℂ)*Complex.I)‖) (uIcc 0 θ) := by
    intro t ht
    rw [uIcc_of_le hθ.1] at ht
    dsimp only
    rw [show ‖(d : ℂ) + (a : ℂ)*Complex.exp _‖ = max d a * ‖1 + ((min d a / max d a : ℝ) : ℂ)*Complex.exp ((t : ℂ)*Complex.I)‖ by
        have hfactor (c b : ℝ) (hc : 0 < c) :
            ‖c + b*Complex.exp (t*Complex.I)‖ =
              c * ‖1 + (b/c : ℝ)*Complex.exp (t*Complex.I)‖ := by
          rw [show (c : ℂ) + (b : ℂ)*Complex.exp _ =
              (c : ℂ)*(1 + ((b/c : ℝ) : ℂ)*Complex.exp _) by
              push_cast
              field_simp [Complex.ofReal_ne_zero.mpr hc.ne'], norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
        grind [norm_circleLogSection_swap], Real.log_mul hc.ne'
      (norm_ne_zero_iff.mpr (circleLogSection_ne_zero hu _ ⟨ht.1, ht.2.trans_lt hθ.2⟩))]
  rw [intervalIntegral.integral_congr heq,
    intervalIntegral.integral_add intervalIntegrable_const ((show ContinuousOn _ _ by
                                                          apply ContinuousOn.log (by fun_prop)
                                                          intro t ht
                                                          rw [uIcc_of_le hθ.1] at ht
                                                          exact norm_ne_zero_iff.mpr (circleLogSection_ne_zero hu _ ⟨ht.1, ht.2.trans_lt hθ.2⟩)).intervalIntegrable),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, integral_circleLog_eq_tsum_closed hu hθ]

omit hθ hd ha

/-- The clipped upper-semicircle potential has the exact intersecting-circle series of
`DOZZ.circleLogPotential`. -/
theorem clipped_circleLog_integral_intersection {d a b : ℝ} (hd : 0 < d) (ha : 0 < a)
    (hb : 0 < b) (hupper : b < d+a) (hlower : |d-a| < b) :
     1/Real.pi  *  ∫ t in 0..Real.pi,
      Real.log (max b ‖d+a*Complex.exp (t*Complex.I)‖)  =
      let θ := Real.arccos ((b^2-d^2-a^2)/(2*d*a))
      let c := max d a
      let u := min d a/c
      Real.log b + θ/Real.pi*Real.log (c/b) +
         1/Real.pi * ∑' k, circleLogSeriesTerm u θ k  := by
  let θ := Real.arccos ((b^2-d^2-a^2)/(2*d*a))
  let f : ℝ → ℝ := fun t => Real.log
    (max b ‖d+a*Complex.exp (t*Complex.I)‖)
  have hθ : Real.arccos ((b^2-d^2-a^2)/(2*d*a)) ∈ Ioo (0 : ℝ) Real.pi := by
      have h := circleLog_intersection_argument hd ha hb hupper hlower
      exact ⟨Real.arccos_pos.mpr h.2, Real.arccos_lt_pi.mpr h.1⟩
  have hf : Continuous f := by
    apply Continuous.log (by fun_prop)
    grind
  have hcut : ‖(d : ℂ)+(a : ℂ)*Complex.exp ((Real.arccos ((b^2-d^2-a^2)/(2*d*a)) : ℂ)*Complex.I)‖ = b := by
      have hk := circleLog_intersection_argument hd ha hb hupper hlower
      have hnorm := norm_circleLogSection_sq (d := d) (a := a) (Real.arccos ((b^2-d^2-a^2)/(2*d*a)))
      rw [Real.cos_arccos hk.1.le hk.2.le, mul_div_cancel₀ _ (by positivity)] at hnorm
      grind [norm_nonneg]
  have hmono : AntitoneOn (fun t : ℝ => ‖(d : ℂ)+(a : ℂ)*Complex.exp ((t : ℂ)*Complex.I)‖) (Icc (0 : ℝ) Real.pi) := by
      intro t ht s hs hts
      have hm := mul_le_mul_of_nonneg_left (Real.antitoneOn_cos ht hs hts) (show 0 ≤ 2*d*a by positivity)
      have h1 := norm_circleLogSection_sq (d := d) (a := a) t
      have h2 := norm_circleLogSection_sq (d := d) (a := a) s
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 θ)
      (hf.intervalIntegrable θ Real.pi), show  ∫ t in 0..θ, f t  =
      ∫ t in 0..θ, Real.log ‖d+a*Complex.exp (t*Complex.I)‖ by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hθ.1.le] at ht
      have hbound := hmono ⟨ht.1, ht.2.trans hθ.2.le⟩ ⟨hθ.1.le, hθ.2.le⟩ ht.2
      grind, show  ∫ t in θ..Real.pi, f t  = (Real.pi-θ)*Real.log b by
      calc
        _ = ∫ _t in θ..Real.pi, Real.log b := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le hθ.2.le] at ht
          have hbound := hmono ⟨hθ.1.le, hθ.2.le⟩ ⟨hθ.1.le.trans ht.1, ht.2⟩ ht.1
          grind
        _ = _ := by simp,
    integral_geometric_circleLog_arc hd ha ⟨hθ.1.le, hθ.2⟩]
  change  _ *(θ*_ +
     ∑' k, circleLogSeriesTerm _ θ k  +
    _) = _ + θ/Real.pi*_ +
     _ * ∑' k, circleLogSeriesTerm _ θ k 
  rw [Real.log_div (by positivity) hb.ne']
  grind

end DOZZ.Proofs

section

open MeasureTheory Filter Bornology _root_.ProbabilityTheory

open scoped ENNReal NNReal Topology Asymptotics

namespace DOZZ.Proofs

end DOZZ.Proofs

end

section

open MeasureTheory Filter _root_.ProbabilityTheory

open scoped ENNReal NNReal Topology Asymptotics

namespace DOZZ.Proofs

end DOZZ.Proofs

end

section

open MeasureTheory Filter _root_.ProbabilityTheory _root_.Set _root_.Metric

open scoped ENNReal NNReal Topology Asymptotics

namespace DOZZ.Proofs

end DOZZ.Proofs

end
