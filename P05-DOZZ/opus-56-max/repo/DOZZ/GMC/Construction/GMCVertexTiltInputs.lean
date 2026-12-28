module

public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GMC.Moments.InversionMixedCovariance
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import DOZZ.GFFStructure.CirclePotential
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.GMC.FieldGaussianCommonScalar
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Distributions ENNReal NNReal BoundedContinuousFunction

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {N : ℕ}
  {Xc : Ω → ℂ → ℝ → ℝ} (α : Fin N → ℝ) (z : Fin N → ℂ) (r : ℝ)

/-- A finite linear combination of circle averages belongs to the Gaussian `L²` closure of test
evaluations. Approximate each circle average by tests and combine those tests linearly. -/
theorem circleAverage_sum_isGaussianL2Limit (hX : IsEquatorGFF P X) (hXc : IsCircleAverage P X Xc) :
    IsGaussianL2Limit P X  fun ω => ∑ k, α k * Xc ω (z k) r  := by
  classical
  let L : Fin N → Ω → ℝ := fun k ω => Xc ω (z k) r
  let f : Fin N → ℕ → TestFn := fun k => Classical.choose
    (isCircleAverage_isGaussianL2Limit hX hXc (z k) r).2
  have hf k :
      Tendsto (fun n => eLpNorm (fun ω => L k ω - X ω (f k n)) 2 P) atTop (𝓝 0) := by
    simpa using Classical.choose_spec
      (isCircleAverage_isGaussianL2Limit hX hXc ..).2
  classical
  let g (n : ℕ) := ∑ k, α k • f k n
  have hmem'  :=
    memLp_finsetSum Finset.univ fun k hk => ((fun k => hXc.right.left (z k) r) k).const_mul (α k)
  have herror k :
      Tendsto (fun n => eLpNorm (fun ω => α k • (L k ω - X ω (f k n))) 2 P)
        atTop (𝓝 0) := by
    rw [show (fun n => eLpNorm _ 2 P) =
        fun n => ‖α k‖ₑ * eLpNorm (fun ω => L .. - X ω (f ..)) 2 P by
      funext n
      exact eLpNorm_const_smul (α k) _ ..]
    simpa using ENNReal.Tendsto.const_mul (hf k) (by simp)
  have hbound n :
      eLpNorm (fun ω => _ - X ω _) 2 P ≤
        ∑ k, eLpNorm (fun ω => α k • (L k ω - X ω (f k n))) 2 P := Eq.trans_le (by
                                                                     apply eLpNorm_congr_ae
                                                                     exact ae_of_all _ fun ω => by
                                                                       show (∑ k, α k * L k ω) - X ω (∑ k, α k • (fun k => f k n) k) = ∑ k, α k • (L k ω - X ω ((fun k => f k n) k))
                                                                       calc
                                                                         _ =
                                                                              ∑ k, α k * L k ω  - ∑ k, α k * X ω ((fun k => f k n) k) := by
                                                                               simp
                                                                         _ = ∑ k, α k * (L k ω - X ω ((fun k => f k n) k)) := by
                                                                               rw [← Finset.sum_sub_distrib]
                                                                               ring_nf
                                                                         _ = _ := by
                                                                               rfl) (Eq.trans_le (by
                                                         congr 1
                                                         funext ω
                                                         simp) (eLpNorm_sum_le
 

                                                          (by norm_num)))
  exact ⟨by assumption, g, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
                          simpa using tendsto_finsetSum Finset.univ
                            fun k hk => herror k)
                        (by simp) (Eventually.of_forall hbound)⟩

/-- The averaged Green potential of a fixed insertion circle is bounded on the whole plane. -/
theorem innerPot_abs_le (y : ℂ) (s : ℝ) (x : ℂ) :
    |CirclePotential.innerPot y s x| ≤
      max |Real.log (max (Real.exp (-s))⁻¹ (1 + ‖y‖ / Real.exp (-s)))|
        |Real.log (max (1 + ‖y‖) (Real.exp (-s)))| + |CirclePotential.regAvg y s| := by
  let b  := Real.exp (-s)
  let m  := max ‖x - y‖ b
  let q  := normPlus x
  let A  := max b⁻¹ (1 + ‖y‖ / b)
  let D  := max (1 + ‖y‖) b
  have hb : 0 < b := by positivity
  have hm : 0 < m := lt_of_lt_of_le hb (le_max_right ..)
  have hq  := normPlus_pos x
  have hm_b : b ≤ m := le_max_right ..
  have hm_d : _ ≤ m := le_max_left ..
  have hq_le : q ≤ A * m := by
    have hy : _ ≤  ‖y‖ / b  * m := Eq.trans_le (by field_simp) (mul_le_mul_of_nonneg_left hm_b (div_nonneg (norm_nonneg _) hb.le))
    exact max_le
      (le_trans (Eq.trans_le (by field_simp) (mul_le_mul_of_nonneg_left hm_b (inv_nonneg.mpr hb.le))) (mul_le_mul_of_nonneg_right (le_max_left ..) hm.le))
      (le_trans ((Eq.trans_le (by simp) (norm_add_le ..)).trans ((add_le_add hm_d hy).trans_eq (by ring))) (mul_le_mul_of_nonneg_right (le_max_right ..) hm.le))
  have hupper : Real.log q - Real.log m ≤ Real.log A := by
    have h := Real.log_le_log hq hq_le
    rw [Real.log_mul (lt_of_lt_of_le (by positivity) (le_max_left ..)).ne' hm.ne'] at h
    linarith
  have hlower : -Real.log D ≤ Real.log q - Real.log m := by
    have h := Real.log_le_log hm (by
        have hq1 : 1 ≤ q := le_max_left ..
        exact max_le
          (le_trans (by
            calc
              ‖x - y‖ ≤ q + ‖y‖ * q := (norm_sub_le x y).trans (add_le_add (le_max_right _ _)
      (by bound))
              _ = (1 + ‖y‖) * q := by ring) (mul_le_mul_of_nonneg_right (le_max_left ..) hq.le))
          (le_trans (by nlinarith [mul_le_mul_of_nonneg_left hq1 hb.le]) (mul_le_mul_of_nonneg_right (le_max_right ..) hq.le)))
    rw [Real.log_mul (by positivity) hq.ne'] at h
    linarith
  have hdiff : |Real.log q - Real.log m| ≤ max |Real.log A| |Real.log D| := by
    grind
  calc
    _ ≤ |Real.log q - Real.log m| + |CirclePotential.regAvg y s| := Eq.trans_le (by
          grind [CirclePotential.innerPot]) (abs_add_le _ _)
    _ ≤ _ := (add_le_add hdiff le_rfl).trans_eq (by rfl)

def boundedInnerPot (y : ℂ) (s : ℝ) :
    BoundedContinuousFunction ℂ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨CirclePotential.innerPot y s, CirclePotential.continuous_innerPot y s⟩
    (2 * (max |Real.log (max (Real.exp (-s))⁻¹ (1 + ‖y‖ / Real.exp (-s)))|
      |Real.log (max (1 + ‖y‖) (Real.exp (-s)))| + |CirclePotential.regAvg y s|))
    (by
      intro x x'
      rw [Real.dist_eq]
      calc
        |CirclePotential.innerPot y s x - CirclePotential.innerPot y s x'| ≤ |CirclePotential.innerPot y s x| + |CirclePotential.innerPot y s x'| := abs_sub _ _
        _ ≤ 2 * (max |Real.log (max (Real.exp (-s))⁻¹ (1 + ‖y‖ / Real.exp (-s)))|
            |Real.log (max (1 + ‖y‖) (Real.exp (-s)))| + |CirclePotential.regAvg y s|) := by
              have hx := innerPot_abs_le y s x
              have hx' := innerPot_abs_le y s x'
              linarith)

/-- Bounded-continuous potential for a finite weighted collection of insertion circles. -/
def circleVertexPotential {N : ℕ} (α : Fin N → ℝ)
    (z : Fin N → ℂ) (r : ℝ) : BoundedContinuousFunction ℂ ℝ :=
  ∑ k, α k • boundedInnerPot (z k) r

theorem gaussianCovariance_eq_covariance_of_mean_zero {Y : Ω → ℝ} (Z : Ω → ℝ) (hY :  ∫ ω, Y ω ∂P  = 0) (hZ :  ∫ ω, Z ω ∂P  = 0) :
    gaussianCovariance P Y Z = ProbabilityTheory.covariance Y Z P := by
  simp only [gaussianCovariance, ProbabilityTheory.covariance]
  grind

/-- The covariance potential of a finite weighted set of insertion circles converges uniformly
to the averaged Green potential, which is a bounded continuous function. -/
theorem circleAverage_sum_covariance_uniform (hX : IsEquatorGFF P X) (hXc : IsCircleAverage P X Xc) :
    ∃ c : BoundedContinuousFunction ℂ ℝ,
      (∀ x, c x = ∑ k, α k * ∫ v, gffKernel x v ∂circleMeasure (z k) r) ∧
      TendstoUniformly
        (fun s x => gaussianCovariance P
          (fun ω => Xc ω x s) (fun ω => ∑ k, α k * Xc ω (z k) r)) c atTop := by
  classical
  let C  := (∑ k, |α k|) * (Real.exp r + 1)
  let c  := circleVertexPotential α z r
  have hc x : circleVertexPotential α z r x = ∑ k, α k * ∫ v, gffKernel x v ∂circleMeasure (z k) r := by
      have hreg k : CirclePotential.regAvg (z k) r =
          ∫ w, Real.log (normPlus w) ∂circleMeasure (z k) r := by
        grind [CirclePotential.regAvg, DOZZ.Proofs.CirclePotential.integral_circleMeasure_eq_circleAverage, continuous_log_normPlus.measurable]
      simp_all [circleVertexPotential, boundedInnerPot, integral_gffKernel_circleMeasure, CirclePotential.innerPot, norm_sub_rev, max_comm]
  have hcov s x :
      gaussianCovariance P (fun ω => Xc ω x s)
        (fun ω => ∑ k, α k * Xc ω (z k) r) =
        ∑ k, α k * circleKernel x s (z k) r := by
    rw [show gaussianCovariance .. = ∑ k, α k * gaussianCovariance .. by
        classical
        let _  := hX.1
        have hmean := (circleAverage_isGaussianProcess P X Xc hX hXc).2
        have hmeanY  := hmean x s
        have htermMem k  :=
          (hXc.2.1 (z k) r).const_mul (α k)
        exact ((gaussianCovariance_eq_covariance_of_mean_zero _ hmeanY (by
    rw [integral_finsetSum]
    · simp [integral_const_mul, hmean]
    · intro k hk
      exact (htermMem k).integrable (by norm_num))).trans (ProbabilityTheory.covariance_fun_sum_right
                          (htermMem) (hXc.2.1 x s))).trans (by
                apply Finset.sum_congr rfl
                intro k hk
                rw [ProbabilityTheory.covariance_const_mul_right, ← gaussianCovariance_eq_covariance_of_mean_zero _ hmeanY (hmean _ r)])]
    apply Finset.sum_congr rfl
    intro k hk
    exact congrArg _
      (isCircleAverage_covariance hX x hXc ..)
  have hbound s x :
      |(∑ k, α k * circleKernel x s (z k) r) - c x| ≤ C * Real.exp (-s) := by
    rw [hc x, show (∑ k, α k * circleKernel ..) -
            ∑ k, α k * ∫ v, gffKernel .. ∂circleMeasure .. =
          ∑ k, α k * (circleKernel x s (z k) r -
            ∫ v, gffKernel x v ∂circleMeasure (z k) r) by
        rw [← Finset.sum_sub_distrib]
        ring_nf]
    calc
      _ ≤ ∑ k, |α k| * ((Real.exp r + 1) * Real.exp (-s)) := (Finset.abs_sum_le_sum_abs _ _).trans (by
            apply Finset.sum_le_sum
            grind [mul_le_mul_of_nonneg_left, abs_circleKernel_sub_integral_gffKernel_le])
      _ = _ := by
            rw [← Finset.sum_mul]
            ring
  refine ⟨c, hc, ?_⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [((show Tendsto (fun s : ℝ => C * Real.exp (-s)) atTop _ by
      have hmul  :=
        (tendsto_const_nhds : Tendsto _ atTop (𝓝 C)).mul
          Real.tendsto_exp_neg_atTop_nhds_zero
      grind).eventually (Iio_mem_nhds hε))] with s hs x
  rw [Real.dist_eq, hcov]
  exact lt_of_le_of_lt (by rw [abs_sub_comm]; grind) hs

end DOZZ.Proofs
