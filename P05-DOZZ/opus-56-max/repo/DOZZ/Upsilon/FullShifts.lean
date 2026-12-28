module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Upsilon.IntegralHolomorphy
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace DOZZ.Proofs

def malmstenRealNumerator (x u : ℝ) : ℝ :=
  (x - 1) * Real.exp (-u) * (1 - Real.exp (-u)) +
    Real.exp (-x * u) - Real.exp (-u)

def malmstenRealIntegrand (x u : ℝ) : ℝ :=
  ((x - 1) * Real.exp (-u) +
    (Real.exp (-x * u) - Real.exp (-u)) / (1 - Real.exp (-u))) / u

variable {γ b x u : ℝ} (hγ : 0 < γ) (hx : 0 < x) (hb : 0 < b) {z : ℂ} {t : ℝ} (hu : 0 < u)
  (hz0 : 0 < z.re) (ht : 0 < t) (hzQ : z.re < 2 / γ)

include hu in
theorem malmstenRealIntegrand_eq_num :
    malmstenRealIntegrand x u =
      malmstenRealNumerator x u / (u * (1 - Real.exp (-u))) := by
  rw [malmstenRealIntegrand, malmstenRealNumerator]
  have hden : 1 - Real.exp (-u) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
  grind

theorem malmstenRealNumerator_contDiff :
    ContDiff ℝ 2 (malmstenRealNumerator x) := by
  unfold malmstenRealNumerator
  fun_prop

theorem malmstenRealNumerator_taylorWithinEval_zero :
    taylorWithinEval (malmstenRealNumerator x) 1 (Icc 0 1) 0 u = 0 := by
  rw [taylor_within_apply]
  simp [Finset.sum_range_succ, show iteratedDerivWithin 0 (malmstenRealNumerator x) (Icc 0 1) 0 = 0 by simp [malmstenRealNumerator], show iteratedDerivWithin 1 (malmstenRealNumerator x) .. = 0 by
      have hf : ContDiffAt ℝ 1 (malmstenRealNumerator x) 0 :=
        (malmstenRealNumerator_contDiff ).contDiffAt.of_le (by norm_num)
      have hEq := iteratedDerivWithin_eq_iteratedDeriv
        (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) hf (by simp)
      rw [hEq]
      exact (by
    unfold malmstenRealNumerator
    simp (disch := fun_prop)
    ring)]

include hu in
theorem malmstenRealIntegrand_norm_le_local {C : ℝ} (hC : 0 ≤ C) (hTaylor : ∀ u ∈ Icc 0 1, |malmstenRealNumerator x u| ≤ C * u ^ 2) (hu1 : u ≤ 1) :
    |malmstenRealIntegrand x u| ≤ C / (1 - Real.exp (-1)) := by
  have hc : 0 < 1 - Real.exp (-1) := by
    simp
  have hden : 0 < u * (1 - Real.exp (-u)) := by
    simp_all
  have hdenLower : (1 - Real.exp (-1)) * u ^ 2 ≤ u * (1 - Real.exp (-u)) := by
    have hlinear : (1 - Real.exp (-1)) * u ≤ 1 - Real.exp (-u) := by
        have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1))
          (by positivity : 0 ≤ 1 - u) hu.le (by ring :  1 - u  + u = 1)
        have hchord : Real.exp (-u) ≤ (1 - u) * Real.exp 0 + u * Real.exp (-1) := by
          simpa using hconv
        have h := sub_le_sub_left hchord 1
        exact Eq.trans_le (by
                simp
                ring) h
    nlinarith
  rw [malmstenRealIntegrand_eq_num hu, abs_div, abs_of_pos hden]
  apply (div_le_iff₀ hden).2
  have hnum := hTaylor u ⟨hu.le, hu1⟩
  exact hnum.trans (Eq.trans_le (by field_simp) (mul_le_mul_of_nonneg_left hdenLower (by positivity)))

theorem malmstenRealIntegrand_aestronglyMeasurable :
    AEStronglyMeasurable (malmstenRealIntegrand x) volume :=
  (show Measurable _ by
      unfold malmstenRealIntegrand
      fun_prop).aestronglyMeasurable

theorem malmstenRealIntegrand_norm_le_tail (_hx : 0 < x) (hu : 1 ≤ u) :
    |malmstenRealIntegrand x u| ≤
       (|x - 1| + 1) / (1 - Real.exp (-1))  * Real.exp (-u) +
         1 / (1 - Real.exp (-1))  * Real.exp (-x * u) := by
  have hc : 0 < 1 - Real.exp (-1) := by
    simp
  have hexp : Real.exp (-u) ≤ Real.exp (-1) :=
    Real.exp_le_exp.mpr (by linarith)
  have hden : 1 - Real.exp (-1) ≤ 1 - Real.exp (-u) := by linarith
  have hden' : 0 < u * (1 - Real.exp (-u)) := by
    bound
  have hfac : 0 ≤ 1 - Real.exp _ :=
    sub_nonneg.mpr (by linarith)
  have hdenLower : 1 - Real.exp (-1) ≤ u * (1 - Real.exp (-u)) := by
    nlinarith
  have hfac' : 1 - Real.exp (-u) ≤ 1 := by
    grind [Real.exp_pos]
  rw [malmstenRealIntegrand_eq_num (by linarith), abs_div, abs_of_pos hden']
  exact ((div_le_div_of_nonneg_right (by
 unfold malmstenRealNumerator
 have ha :
     |(x - 1) * Real.exp (-u) * (1 - Real.exp (-u))| =
       |x - 1| * Real.exp (-u) * (1 - Real.exp (-u)) := by
   simp_all
 have hb :
     |Real.exp (-x * u) - Real.exp (-u)| ≤ Real.exp (-x * u) + Real.exp (-u) := by
   simpa using  abs_sub_le (Real.exp (-x * u)) 0 (Real.exp (-u)) 
 calc
   |(x - 1) * Real.exp (-u) * (1 - Real.exp (-u)) +
       Real.exp (-x * u) - Real.exp (-u)| =
       |(x - 1) * Real.exp (-u) * (1 - Real.exp (-u)) +
         (Real.exp (-x * u) - Real.exp (-u))| := by ring_nf
   _ ≤ |x - 1| * Real.exp (-u) * (1 - Real.exp (-u)) +
         Real.exp (-x * u) + Real.exp (-u) := (abs_add_le _ _).trans (by linarith)
   _ ≤ (|x - 1| + 1) * Real.exp (-u) + Real.exp (-x * u) := by
     have hp : 0 ≤ |x - 1| * Real.exp (-u) :=
       mul_nonneg (abs_nonneg _) (by positivity)
     nlinarith) (le_of_lt hden')).trans (Eq.trans_le (by rfl) (mul_le_mul_of_nonneg_left ((inv_le_inv₀ hden' hc).2 hdenLower) (by positivity)))).trans_eq (by ring)

include hx in
theorem malmstenRealIntegrand_integrableOn :
    IntegrableOn (malmstenRealIntegrand x) (Ioi 0) := by
  rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 by simp, integrableOn_union]
  exact ⟨by
      obtain ⟨C, hC, hTaylor⟩ := (show ∃ C , 0 ≤ C ∧ ∀ u ∈ Icc 0 1, |malmstenRealNumerator x u| ≤ C * u ^ 2 by
          have hcont : ContDiffOn ℝ _ (malmstenRealNumerator x) (Icc 0 1) := (malmstenRealNumerator_contDiff (x := x)).contDiffOn.mono (Set.subset_univ _)
          obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound
                (by norm_num) hcont
          refine ⟨C, ?_, ?_⟩
          · have h := hC 1 (by norm_num)
            rw [malmstenRealNumerator_taylorWithinEval_zero (x := x) (u := 1)] at h
            have h' : |malmstenRealNumerator x 1| ≤ C := by simpa using h
            grind
          · intro u hu
            have h := hC u hu
            rw [malmstenRealNumerator_taylorWithinEval_zero (x := x) (u := u)] at h
            simpa using h)
      apply Measure.integrableOn_of_bounded   (by simp) (malmstenRealIntegrand_aestronglyMeasurable )
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      simpa using  malmstenRealIntegrand_norm_le_local hu.1 hC hTaylor hu.2,
    by
      let A  := (|x - 1| + 1) / (1 - Real.exp (-1))
      let B  := 1 / (1 - Real.exp (-1))
      have hmajor  := (show IntegrableOn (fun u  => A * Real.exp (-u)) _ by
          change Integrable _ _
          simpa using (exp_neg_integrableOn_Ioi 1 (b := 1) (by norm_num)).const_mul A).add (by
          exact (exp_neg_integrableOn_Ioi 1  hx).const_mul B)
      apply Integrable.mono' hmajor (malmstenRealIntegrand_aestronglyMeasurable ).restrict
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact malmstenRealIntegrand_norm_le_tail hx hu.le⟩

def malmstenRealH (x : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), malmstenRealIntegrand x u

theorem malmstenRealIntegrand_add_one_sub {x u : ℝ} (hu : 0 < u) :
    malmstenRealIntegrand (x + 1) u - malmstenRealIntegrand x u =
      u⁻¹ * (Real.exp (-u) - Real.exp (-x * u)) := by
  rw [malmstenRealIntegrand_eq_num hu, malmstenRealIntegrand_eq_num hu]
  unfold malmstenRealNumerator
  have hden : 1 - Real.exp (-u) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
  rw [show -(x + 1) * u = -u + -(x * u) by ring, Real.exp_add]
  grind

def malmstenRealExp (x : ℝ) : ℝ := Real.exp (malmstenRealH x)

include hx in
theorem malmstenRealH_exp_eq_Gamma :
    Real.exp (malmstenRealH x) = Real.Gamma x := (Real.eq_Gamma_of_log_convex (by
                                               rw [show  Real.log ∘ malmstenRealExp  = malmstenRealH by
                                                   funext y
                                                   simp [malmstenRealExp]]
                                               refine ⟨convex_Ioi _, ?_⟩
                                               intro x hx y hy a b ha hb hab
                                               have hz : 0 < a * x + b * y := by
                                                 rcases le_total x y with hxy | hyx
                                                 · have hmul := mul_le_mul_of_nonneg_left hxy hb
                                                   have hle : x ≤ a * x + b * y := by
                                                     calc
                                                       x = (a + b) * x := by grind
                                                       _ = a * x + b * x := by ring
                                                       _ ≤ _ := by linarith
                                                   grind
                                                 · have hmul  := mul_le_mul_of_nonneg_left hyx ha
                                                   have hle : y ≤ a * x + b * y := by
                                                     calc
                                                       y = (a + b) * y := by grind
                                                       _ = a * y + b * y := by ring
                                                       _ ≤ _ := by linarith
                                                   grind
                                               have hix := malmstenRealIntegrand_integrableOn hx
                                               have hiy := malmstenRealIntegrand_integrableOn hy
                                               have hpoint : malmstenRealIntegrand (a * x + b * y) ≤ᵐ[volume.restrict (Ioi 0)]
                                                    fun u  => a * malmstenRealIntegrand x u + b * malmstenRealIntegrand y u  := by
                                                 filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
                                                 have hden : 0 < u * (1 - Real.exp (-u)) := by
                                                   simp_all
                                                 have hexp : Real.exp (-(a * x + b * y) * u) ≤
                                                     a * Real.exp (-x * u) + b * Real.exp (-y * u) := by
                                                   convert  convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab  using 1; ring_nf
                                                 have hnum :
                                                   malmstenRealNumerator (a * x + b * y) u ≤
                                                       a * malmstenRealNumerator x u + b * malmstenRealNumerator y u := by
                                                   unfold malmstenRealNumerator
                                                   have hlinear :
                                                       (a * x + b * y - 1) * Real.exp (-u) * (1 - Real.exp (-u)) -
                                                           Real.exp (-u) =
                                                         a * ((x - 1) * Real.exp (-u) * (1 - Real.exp (-u)) - Real.exp (-u)) +
                                                           b * ((y - 1) * Real.exp (-u) * (1 - Real.exp (-u)) - Real.exp (-u)) := by
                                                     grind
                                                   linarith
                                                 rw [malmstenRealIntegrand_eq_num hu, malmstenRealIntegrand_eq_num hu,
                                                   malmstenRealIntegrand_eq_num hu]
                                                 exact (div_le_div_of_nonneg_right hnum (le_of_lt hden)).trans_eq (by ring)
                                               have hle := integral_mono_ae  (malmstenRealIntegrand_integrableOn hz) (by
                                                   exact (hix.const_mul a).add (hiy.const_mul b)) hpoint
                                               rw [integral_add (hix.const_mul a) (hiy.const_mul b), integral_const_mul,
                                                 integral_const_mul] at hle
                                               assumption) (by
                                               intro y hy
                                               rw [malmstenRealExp, malmstenRealExp, show malmstenRealH (y + 1) = malmstenRealH y + Real.log y by
                                                   have hix1 := malmstenRealIntegrand_integrableOn (add_pos hy one_pos)
                                                   have hix := malmstenRealIntegrand_integrableOn hy
                                                   have hpoint : ∀ u ∈ Ioi _,
                                                       _ - malmstenRealIntegrand y u =
                                                         _ := fun u => malmstenRealIntegrand_add_one_sub
                                                   have hint : IntegrableOn
                                                       (fun u  => u⁻¹ * (Real.exp (-u) - Real.exp (-y * u))) (Ioi 0) := by
                                                     apply (hix1.sub hix).congr
                                                     filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
                                                     exact hpoint u hu
                                                   have hloc : LocallyIntegrableOn (fun u  => Real.exp (-u)) (Ioi 0) := (show Continuous _ by fun_prop).continuousOn.locallyIntegrableOn measurableSet_Ioi
                                                   have hzero : Tendsto (fun u  => Real.exp (-u)) (𝓝[>] 0) (𝓝 1) := by
                                                     simpa using (show ContinuousAt (fun u  => Real.exp (-u)) 0 by fun_prop).tendsto.mono_left nhdsWithin_le_nhds
                                                   have hinf  :=
                                                     Real.tendsto_exp_neg_atTop_nhds_zero
                                                   have hintF : IntegrableOn
                                                       (fun u  => u⁻¹ • (Real.exp (-(1 * u)) - Real.exp (-(y * u)))) (Ioi 0) := by
                                                     simpa using hint
                                                   have hfr := Frullani.integral_Ioi_eq hloc one_pos hy hzero hinf hintF
                                                   have hfr' :
                                                       ∫ u in Ioi (0 : ℝ), u⁻¹ * (Real.exp (-u) - Real.exp (-y * u)) = Real.log y := by
                                                     simp_all
                                                   have hInt :
                                                       ∫ u in Ioi (0 : ℝ),
                                                           (malmstenRealIntegrand (y + 1) u - malmstenRealIntegrand y u) =
                                                         ∫ u in Ioi (0 : ℝ), u⁻¹ * (Real.exp (-u) - Real.exp (-y * u)) := by
                                                     apply setIntegral_congr_fun measurableSet_Ioi
                                                     assumption
                                                   have hsubEq :
                                                       (∫ u in Ioi (0 : ℝ), malmstenRealIntegrand (y + 1) u) -
                                                         ∫ u in Ioi (0 : ℝ), malmstenRealIntegrand y u =
                                                       ∫ u in Ioi (0 : ℝ),
                                                         (malmstenRealIntegrand (y + 1) u - malmstenRealIntegrand y u) := by
                                                     rw [integral_sub hix1 hix]
                                                   unfold malmstenRealH
                                                   grind,
                                                 Real.exp_add, Real.exp_log hy]
                                               ring) (by
                                               intro y hy
                                               exact Real.exp_pos _) (by rw [malmstenRealExp, show malmstenRealH 1 = 0 by
                                                                             unfold malmstenRealH malmstenRealIntegrand
                                                                             simp, Real.exp_zero])) hx

def upsilonRealIntegrand (γ z t : ℝ) : ℝ :=
  ((Q γ / 2 - z) ^ 2 * Real.exp (-t) -
      Real.sinh ((Q γ / 2 - z) * (t / 2)) ^ 2 /
        (Real.sinh (t * γ / 4) * Real.sinh (t / γ))) / t

theorem upsilonLogIntegrand_real {z : ℝ} :
    upsilonLogIntegrand γ z t =  upsilonRealIntegrand γ z t  := by
  simp [upsilonLogIntegrand, upsilonRealIntegrand]

include hγ in
theorem Q_eq_b_add_inv_b :
    Q γ = γ / 2 + (γ / 2)⁻¹ := by
  unfold Q
  ring

def realKernel (γ z t : ℝ) : ℝ :=
  (Real.exp (-z * t) + Real.exp (-(Q γ - z) * t) -
      2 * Real.exp (-(Q γ / 2) * t)) /
    ((1 - Real.exp (-(γ / 2) * t)) * (1 - Real.exp (-t / (γ / 2))))

include hγ ht

theorem upsilonRealIntegrand_eq_kernel {z : ℝ} :
    upsilonRealIntegrand γ z t =
      ((Q γ / 2 - z) ^ 2 * Real.exp (-t) - realKernel γ z t) / t := by
  rw [upsilonRealIntegrand, show Real.sinh ((Q γ / 2 - z) * (t / 2)) ^ 2 / (Real.sinh (t * γ / 4) * Real.sinh (t / γ)) = realKernel γ z t from  show Real.sinh ((Q γ / 2 - z) * (t / 2)) ^ 2 / (Real.sinh (t * γ / 4) * Real.sinh (t / γ)) = (Real.exp (-z * t) + Real.exp (-(Q γ - z) * t) - 2 * Real.exp (-(Q γ / 2) * t)) / ((1 - Real.exp (-(γ / 2) * t)) * (1 - Real.exp (-t / (γ / 2)))) by
      let b  := γ / 2
      have hQ  := Q_eq_b_add_inv_b hγ
      have hSinh1 : Real.sinh (b * t / 2) =
          Real.exp (b * t / 2) * (1 - Real.exp (-b * t)) / 2 := by
        rw [Real.sinh_eq]
        have he : Real.exp (-(b * t / 2)) = Real.exp (b * t / 2) * Real.exp (-b * t) := by
          rw [← Real.exp_add]
          ring_nf
        grind
      have hSinh2 : Real.sinh (t / (2 * b)) =
          Real.exp (t / (2 * b)) * (1 - Real.exp (-t / b)) / 2 := by
        rw [Real.sinh_eq]
        have he : Real.exp (-(t / (2 * b))) = Real.exp (t / (2 * b)) * Real.exp (-t / b) := by
          rw [← Real.exp_add]
          ring_nf
        grind
      have hSinhNum : Real.sinh ((Q γ / 2 - z) * (t / 2)) ^ 2 =
          (Real.exp ((Q γ / 2 - z) * t) - 2 +
            Real.exp (-((Q γ / 2 - z) * t))) / 4 := by
        rw [Real.sinh_eq]
        have hmul : Real.exp ((Q γ / 2 - z) * (t / 2)) *
            Real.exp ((Q γ / 2 - z) * (t / 2)) =
            Real.exp ((Q γ / 2 - z) * t) := by
          rw [← Real.exp_add]
          ring_nf
        have hmul' : Real.exp (-((Q γ / 2 - z) * (t / 2))) *
            Real.exp (-((Q γ / 2 - z) * (t / 2))) =
            Real.exp (-((Q γ / 2 - z) * t)) := by
          rw [← Real.exp_add]
          ring_nf
        have hcross₁ : Real.exp ((Q γ / 2 - z) * (t / 2)) *
            Real.exp (-((Q γ / 2 - z) * (t / 2))) = 1 := by
          rw [← Real.exp_add]
          simp
        grind
      have hscale : Real.exp (b * t / 2) * Real.exp (t / (2 * b)) =
          Real.exp ((b + b⁻¹) * t / 2) := by
        rw [← Real.exp_add]
        ring_nf
      have he₁ : Real.exp ((b + b⁻¹) * t / 2) *
          Real.exp (-((b + b⁻¹) / 2 * t)) = 1 := by
        rw [← Real.exp_add, show (b + b⁻¹) * t / 2 + -((b + b⁻¹) / 2 * t) = 0 by ring,
          Real.exp_zero]
      have he₂ : Real.exp ((b + b⁻¹) * t / 2) *
          Real.exp (-z * t) =
            Real.exp (((b + b⁻¹) / 2 - z) * t) := by
        rw [← Real.exp_add]
        ring_nf
      have he₃ : Real.exp ((b + b⁻¹) * t / 2) *
          Real.exp (-(b + b⁻¹ - z) * t) =
            Real.exp (-(((b + b⁻¹) / 2 - z) * t)) := by
        rw [← Real.exp_add]
        ring_nf
      grind ]

theorem upsilonRealIntegrand_shift_b_pointwise {z : ℝ} :
    upsilonRealIntegrand γ (z + γ / 2) t - upsilonRealIntegrand γ z t =
      ((2 * (γ / 2) * z - 1) * Real.exp (-t) +
        (Real.exp (-z * t) - Real.exp (-((γ / 2)⁻¹ - z) * t)) /
          (1 - Real.exp (-t / (γ / 2)))) / t := by
  have hb : γ / 2 ≠ 0 := by positivity
  rw [upsilonRealIntegrand_eq_kernel    hγ ht,
    upsilonRealIntegrand_eq_kernel    hγ ht, show ((Q γ / 2 - (z + γ / 2)) ^ 2 * Real.exp _ - realKernel ..) / t -
        ((Q γ / 2 - z) ^ 2 * Real.exp _ - realKernel ..) / t =
      (((Q γ / 2 - (z + γ / 2)) ^ 2 - (Q γ / 2 - z) ^ 2) * Real.exp _ -
        (realKernel .. - realKernel γ z t)) / t by ring, show (Q γ / 2 - (z + γ / 2)) ^ 2 - (Q γ / 2 - z) ^ 2 =
        2 * (γ / 2) * z - 1 by
      rw [Q_eq_b_add_inv_b hγ]
      grind, show realKernel .. - realKernel .. = (Real.exp (-((γ / 2)⁻¹ - z) * t) - Real.exp (-z * t)) / (1 - Real.exp (-t / (γ / 2))) by
      let b  := γ / 2
      have hb : 0 < b := by positivity
      have hQ  := Q_eq_b_add_inv_b hγ
      have hP₁ : 1 - Real.exp (-b * t) ≠ 0 := by
        apply ne_of_gt
        simp_all
      have hP₂ : 1 - Real.exp (-t / b) ≠ 0 := by
        apply ne_of_gt
        simp_all [neg_div]
      have hA : Real.exp (-(z + b) * t) = Real.exp (-z * t) * Real.exp (-b * t) := by
        rw [show -(z + b) * t =  -z * t  +  -b * t  by ring, Real.exp_add]
      have hC : Real.exp (-(Q γ - z) * t) =
          Real.exp (-(b⁻¹ - z) * t) * Real.exp (-b * t) := by
        rw [hQ, show -(b + b⁻¹ - z) * t =  -(b⁻¹ - z) * t  +  -b * t  by ring,
          Real.exp_add]
      unfold realKernel
      grind]
  ring

omit hγ ht

theorem upsilonRealIntegrand_integrableOn_of_complex (hComplex : IntegrableOn (fun t  => upsilonLogIntegrand γ x t)
      (Ioi 0)) : IntegrableOn (upsilonRealIntegrand γ x) (Ioi 0) := (IntegrableOn.iff_ofReal).2 (by
                                                                  apply hComplex.congr
                                                                  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
                                                                  exact upsilonLogIntegrand_real)

theorem upsilonLog_real_integral :
    upsilonLog γ x =
       ∫ t in Ioi 0, upsilonRealIntegrand γ x t ∂volume  := Eq.trans (by
                                                              apply setIntegral_congr_fun measurableSet_Ioi
                                                              intro t ht
                                                              exact upsilonLogIntegrand_real) integral_ofReal

def upsilonScaledShiftKernel (b z u : ℝ) : ℝ :=
  ((2 * b * z - 1) * Real.exp (-b * u) +
    (Real.exp (-(b * z) * u) - Real.exp (-(1 - b * z) * u)) /
      (1 - Real.exp (-u))) / u

include hb

theorem exp_frullani_integrableOn :
    IntegrableOn (fun u  => u⁻¹ * (Real.exp (-b * u) - Real.exp (-u)))
      (Ioi 0) := by
  apply ((malmstenRealIntegrand_integrableOn (add_pos hb one_pos)).sub (malmstenRealIntegrand_integrableOn hb)).neg.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  change -(malmstenRealIntegrand (b + 1) u - _) = _
  rw [malmstenRealIntegrand_add_one_sub hu]
  ring

theorem exp_frullani_integral :
    ∫ u in Ioi 0, u⁻¹ * (Real.exp (-b * u) - Real.exp (-u)) ∂volume =
      -Real.log b := by
  have hfr := Frullani.integral_Ioi_eq ((show Continuous _ by fun_prop).continuousOn.locallyIntegrableOn measurableSet_Ioi) hb one_pos (by
      exact (show ContinuousAt (fun u  => Real.exp (-u)) 0 by fun_prop).tendsto.mono_left nhdsWithin_le_nhds) Real.tendsto_exp_neg_atTop_nhds_zero (by simpa using exp_frullani_integrableOn hb)
  simp_all

omit hb

include hγ in
theorem exp_upsilonLog_shift_b_real {z : ℝ} (hz0 : 0 < z) (hzQ : z < 2 / γ) (hI₀ : IntegrableOn (upsilonRealIntegrand γ z) (Ioi 0)) (hI₁ : IntegrableOn (upsilonRealIntegrand γ (z + γ / 2)) (Ioi 0)) :
    Complex.exp (upsilonLog γ (z + γ / 2 : ℝ)) =
      lFun ( γ / 2  * z) *
        (γ / 2 : ℝ) ^ ((1 - γ * z : ℝ) : ℂ) *
        Complex.exp (upsilonLog γ z) := by
  let b  := γ / 2
  let x  := b * z
  have hb : 0 < b := by positivity
  have hx0 : 0 < x := by positivity
  have hx1 : 0 < 1 - x := by
    have hmul := mul_lt_mul_of_pos_left hzQ (by positivity)
    grind
  have hlogDiff :
      upsilonLog γ (z + γ / 2 : ℝ) - upsilonLog γ z =
        (malmstenRealH x - malmstenRealH (1 - x) +
         (1 - 2 * x) * Real.log b : ℝ) := by
    rw [upsilonLog_real_integral, upsilonLog_real_integral]
    have hreal : (∫ t in Ioi (0 : ℝ), upsilonRealIntegrand γ (z + γ / 2) t ∂volume) - ∫ t in Ioi (0 : ℝ), upsilonRealIntegrand γ z t ∂volume = malmstenRealH ((γ / 2) * z) - malmstenRealH (1 - (γ / 2) * z) + (1 - 2 * (γ / 2) * z) * Real.log (γ / 2) := by
        let b  := γ / 2
        have hb : 0 < b := by positivity
        have hx1 : 0 < 1 - b * z := by
          assumption
        have hxI := malmstenRealIntegrand_integrableOn (mul_pos hb hz0)
        have hyI := malmstenRealIntegrand_integrableOn hx1
        rw [← show (∫ t in Ioi _,
                (upsilonRealIntegrand .. - upsilonRealIntegrand ..) ∂volume) =
              (∫ t in Ioi _, upsilonRealIntegrand .. ∂volume) -
                ∫ t in Ioi _, upsilonRealIntegrand .. ∂volume by rw [integral_sub hI₁ hI₀], show (∫ t in Ioi _,
                upsilonRealIntegrand .. - upsilonRealIntegrand .. ∂volume) =
              ∫ u in Ioi _, upsilonScaledShiftKernel .. ∂volume by
            calc
              _ = b * ∫ u in Ioi (0 : ℝ),
                  (upsilonRealIntegrand γ (z + γ / 2) (b * u) -
                    upsilonRealIntegrand γ z (b * u)) ∂volume := by
                have hchange := integral_comp_mul_left_Ioi'
                  (fun t  => upsilonRealIntegrand γ (z + γ / 2) t -
                    upsilonRealIntegrand γ z t) 0 hb
                simp_all
              _ = ∫ u in Ioi _,
                  b * (upsilonRealIntegrand .. -
                    upsilonRealIntegrand ..) ∂volume := by
                rw [integral_const_mul]
              _ = _ := by
                apply setIntegral_congr_fun measurableSet_Ioi
                intro u hu
                simpa using
                  (show (γ / 2) * (upsilonRealIntegrand γ (z + γ / 2) ((γ / 2) * u) - upsilonRealIntegrand γ z ((γ / 2) * u)) = upsilonScaledShiftKernel (γ / 2) z u by
                    let b  := γ / 2
                    have hb : 0 < b := by positivity
                    have hbne  := ne_of_gt hb
                    rw [upsilonRealIntegrand_shift_b_pointwise hγ (mul_pos hb hu)]
                    simp_rw [show γ / 2 = b by rfl]
                    rw [show Real.exp (-z * (b * u)) = Real.exp (-(b * z) * u) by ring_nf, show Real.exp (-(b⁻¹ - z) * (b * u)) =
                        Real.exp (-(1 - b * z) * u) by field_simp, show 1 - Real.exp (-(b * u) / b) = 1 - Real.exp (-u) by field_simp]
                    unfold upsilonScaledShiftKernel
                    field_simp), show (∫ u in Ioi _, upsilonScaledShiftKernel .. ∂volume) =
              malmstenRealH (b * z) - malmstenRealH _ +
                (2 * b * z - 1) *
                  (∫ u in Ioi _, u⁻¹ * (Real.exp _ - Real.exp _) ∂volume) by
            calc
              _ = ∫ u in Ioi _,
                  (malmstenRealIntegrand (b * z) u - malmstenRealIntegrand (1 - b * z) u +
                    (2 * b * z - 1) * (u⁻¹ * (Real.exp _ - Real.exp (-u)))) ∂volume := by
                apply setIntegral_congr_fun measurableSet_Ioi
                intro u hu
                unfold upsilonScaledShiftKernel malmstenRealIntegrand
                ring
              _ = _ := by
                change (∫ u in Ioi (0 : ℝ),
                    ((malmstenRealIntegrand (b * z) -
                      malmstenRealIntegrand (1 - b * z)) u +
                      (2 * b * z - 1) *
                        (u⁻¹ * (Real.exp (-b * u) - Real.exp (-u)))) ∂volume) = _
                rw [integral_add (hxI.sub hyI) ((exp_frullani_integrableOn hb).const_mul (2 * b * z - 1))]
                change (∫ u in Ioi (0 : ℝ),
                    malmstenRealIntegrand (b * z) u - malmstenRealIntegrand (1 - b * z) u) +
                  ∫ u in Ioi (0 : ℝ),
                    (2 * b * z - 1) * (u⁻¹ * (Real.exp (-b * u) - Real.exp (-u))) = _
                rw [integral_sub hxI hyI, integral_const_mul, exp_frullani_integral hb]
                rfl, exp_frullani_integral hb]
        ring
    exact_mod_cast (by grind)
  have hRealExp :
      Real.exp (malmstenRealH x - malmstenRealH (1 - x) +
          (1 - 2 * x) * Real.log b) =
        Real.Gamma x / Real.Gamma (1 - x) * b ^ (1 - 2 * x) := by
    grind [Real.rpow_def_of_pos, Real.exp_add, Real.exp_sub, malmstenRealH_exp_eq_Gamma]
  have hLfun : lFun ((γ / 2) * z) =
      ((Real.Gamma x / Real.Gamma (1 - x) : ℝ) : ℂ) := by
    unfold lFun
    rw [show (γ / 2) * z = (x : ℂ) by
        simp [x, b], show (1 : ℂ) - x = (1 - x : ℝ) by simp, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      Complex.ofReal_div]
  have hpower :
      ((γ / 2 : ℝ) : ℂ) ^ ((1 - γ * z : ℝ) : ℂ) =
        ((b ^ (1 - 2 * x) : ℝ) : ℂ) := by
    rw [show (γ / 2 : ℝ) = b by rfl,
      show (1 - γ * z : ℝ) = 1 - 2 * x by ring]
    exact (Complex.ofReal_cpow (le_of_lt hb) _).symm
  calc
    _ =
        Complex.exp ((malmstenRealH x - malmstenRealH (1 - x) +
         (1 - 2 * x) * Real.log b : ℝ) + upsilonLog γ z) := by
            grind
    _ = Complex.exp (malmstenRealH x - malmstenRealH (1 - x) +
         (1 - 2 * x) * Real.log b : ℝ) *
          Complex.exp (upsilonLog γ z) := by rw [Complex.exp_add]
    _ = _ := by rw [← Complex.ofReal_exp, show lFun ((γ / 2 : ℂ) * (z : ℂ)) *
        ((γ / 2 : ℝ) : ℂ) ^ ((1 - γ * z : ℝ) : ℂ) =
      ((Real.exp (malmstenRealH x - malmstenRealH (1 - x) +
        (1 - 2 * x) * Real.log b) : ℝ) : ℂ) by simp_all]

def upsilonBForwardFactor (γ : ℝ) (z : ℂ) : ℂ :=
  lFun ((γ / 2 : ℂ) * z) * ((γ / 2 : ℝ) : ℂ) ^ (1 - (γ : ℂ) * z)

include hγ

theorem upsilonBForwardFactor_differentiableAt (hz : 0 < z.re) :
    DifferentiableAt ℂ (upsilonBForwardFactor γ) z := by
  let b  := (γ / 2 : ℂ)
  have hbzre : (b * z).re =  γ / 2  * z.re := by
    simp [b]
  have hOneMinusDiff : DifferentiableAt ℂ (fun w : ℂ => 1 - b * w) z := by fun_prop
  have hGamma  :=
    Complex.differentiableAt_Gamma (b * z) fun n hn => (Complex.Gamma_ne_zero_of_re_pos (by nlinarith)) (by grind)
  have hInvGammaComp  := DifferentiableAt.fun_comp' z 
                                                    (g := fun v : ℂ => (Complex.Gamma v)⁻¹)
                                                    Complex.differentiable_one_div_Gamma.differentiableAt hOneMinusDiff
  have hPow : DifferentiableAt ℂ
      (fun w : ℂ => ((γ / 2 : ℝ) : ℂ) ^ (1 - (γ : ℂ) * w)) z := by
    apply DifferentiableAt.const_cpow
    · fun_prop
    aesop
  change DifferentiableAt ℂ
    (fun w => Complex.Gamma (b * w) * (Complex.Gamma (1 - b * w))⁻¹ *
      ((γ / 2 : ℝ) : ℂ) ^ _) z
  fun_prop

include hz0 hzQ

/-- Forward strip shift from the defining integral, assuming the source integral and its
derivative are available on the full strip. This form also applies to the dual parameter. -/
theorem exp_upsilonLog_shift_b_of_integrable (hDiff : DifferentiableOn ℂ (fun z => upsilonLog γ z)
      {z | 0 < z.re ∧ z.re < Q γ}) (hInt : ∀ x , 0 < x → x < Q γ →
      IntegrableOn (fun t  => upsilonLogIntegrand γ x t) (Ioi 0)) :
    Complex.exp (upsilonLog γ (z + (γ / 2))) =
      lFun ((γ / 2) * z) * (γ / 2 : ℝ) ^ (1 - γ * z) *
        Complex.exp (upsilonLog γ z) := by
  let O : Set ℂ := {w | 0 < w.re ∧ w.re < 2 / γ}
  let T : Set ℂ := {w | 0 < w.re ∧ w.re < Q γ}
  let bC  :=  γ / 2 
  let f : ℂ → ℂ := fun w => Complex.exp (upsilonLog γ (w + bC))
  let g : ℂ → ℂ := fun w => upsilonBForwardFactor γ w *
    Complex.exp (upsilonLog γ w)
  have hrecip : 2 / γ = (γ / 2)⁻¹ := by simp
  have hQ  := Q_eq_b_add_inv_b hγ
  have hOOpen : IsOpen O := (Complex.isOpen_re_gt 0).inter (Complex.isOpen_re_lt _)
  have hOsubT : O ⊆ T := by
    grind
  have hshiftT (w : ℂ) : w ∈ O → w + bC ∈ T := by
    intro hw
    change _ ∧ _ at hw
    have hre : (w + bC).re = w.re + γ / 2 := by rfl
    grind
  have htrans : DifferentiableOn ℂ (fun w : ℂ => w + bC) O := by
    fun_prop
  have hshiftLog  :=
    hDiff.fun_comp htrans hshiftT
  let x₀  := 1 / γ
  let w₀  := (x₀ : ℂ)
  have hx₀ : 0 < x₀ := by positivity
  have hx₀upper : x₀ < 2 / γ := by
    grind
  have hclosure : w₀ ∈ closure ({w | f w = g w} \ {w₀}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let d  := min (ε / 2) (1 / (2 * γ))
    let r  := x₀ + d
    refine ⟨(r : ℂ), ⟨(show ∀ r : ℝ, 0 < r → r < 2 / γ → f r = g r by
        intro r hr0 hrUpper
        simpa [f, g, upsilonBForwardFactor, bC] using  exp_upsilonLog_shift_b_real hγ hr0 hrUpper (upsilonRealIntegrand_integrableOn_of_complex (hInt r hr0 (by linarith))) (upsilonRealIntegrand_integrableOn_of_complex
                                                                                             (hInt _ (by positivity) (by linarith))) ) r (by positivity) (by
        have hdle : d ≤ _ := min_le_right ..
        dsimp [r, x₀]
        calc
          _ ≤ 1 / γ + 1 / (2 * γ) := by
            linarith
          _ = 1 / γ +  1 / 2  * (1 / γ) := by ring
          _ =  3 / 2  / γ := by ring
          _ < _ := div_lt_div_of_pos_right (by norm_num) hγ), by
        intro heq
        have hreal  := Complex.ofReal_inj.mp (by exact heq)
        grind⟩, ?_⟩
    rw [dist_comm, show dist .. = d by
        rw [dist_eq_norm, ← Complex.ofReal_sub]
        grind [Complex.norm_real, Real.norm_eq_abs, abs_of_pos]]
    grind
  simpa [f, g, upsilonBForwardFactor, bC] using AnalyticOnNhd.eqOn_of_preconnected_of_mem_closure
                                     ((show DifferentiableOn ℂ f O by fun_prop).analyticOnNhd hOOpen) ((show DifferentiableOn ℂ g O by
      intro w hw
      exact (upsilonBForwardFactor_differentiableAt hγ hw.1).differentiableWithinAt.mul (differentiable_exp.differentiableAt.comp_differentiableWithinAt w ((hDiff w (hOsubT hw)).mono hOsubT))).analyticOnNhd hOOpen) (show Convex ℝ O by
                                                                              exact (convex_halfSpace_re_gt 0).inter
                                                                                (convex_halfSpace_re_lt _)).isPreconnected (by tauto) hclosure ⟨hz0, hzQ⟩

/-- Forward strip shift, using the convergence and holomorphy results for `upsilonLog` on the
defining strip. -/
theorem exp_upsilonLog_shift_b (hγ2 : γ < 2) :
    Complex.exp (upsilonLog γ (z +  γ / 2 )) =
      lFun ( γ / 2  * z) * (γ / 2 : ℝ) ^ (1 - γ * z) *
        Complex.exp (upsilonLog γ z) := exp_upsilonLog_shift_b_of_integrable hγ hz0 hzQ (upsilonLog_differentiableOn hγ hγ2) (by
                                      intro x hx0 hxQ
                                      apply upsilonLogIntegrand_integrableOn <;> assumption)

omit hz0 hzQ

theorem dual_Q : Q (4 / γ) = Q γ := by
  unfold Q
  grind

theorem dual_log_integrand :
    upsilonLogIntegrand (4 / γ) z t = upsilonLogIntegrand γ z t := by
  rw [upsilonLogIntegrand, dual_Q hγ, show t * (4 / γ) / 4 = t / γ by ring, show t / (4 / γ) = t * γ / 4 by field_simp]
  congr 1
  ring

theorem dual_upsilonLog :
    upsilonLog (4 / γ) z = upsilonLog γ z := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact dual_log_integrand hγ

end DOZZ.Proofs

section

open Complex Set Filter Topology

namespace DOZZ.Proofs

variable {γ : ℝ}

def upsilonBForwardMultiplier (γ : ℝ) (z : ℂ) : ℂ :=
  Complex.Gamma ((γ / 2 : ℂ) * z) *
    (Complex.Gamma (1 - (γ / 2 : ℂ) * z))⁻¹ *
    ((γ / 2 : ℝ) : ℂ) ^ (1 - (γ : ℂ) * z)

def upsilonBInverseMultiplier (γ : ℝ) (z : ℂ) : ℂ :=
  ((γ / 2 : ℝ) : ℂ) ^ (-(1 - (γ : ℂ) * z)) *
    Complex.Gamma (1 - (γ / 2 : ℂ) * z) *
    (Complex.Gamma ((γ / 2 : ℂ) * z))⁻¹

def upsilonBinvForwardMultiplier (γ : ℝ) (z : ℂ) : ℂ :=
  Complex.Gamma ((2 / γ : ℂ) * z) *
    (Complex.Gamma (1 - (2 / γ : ℂ) * z))⁻¹ *
    ((γ / 2 : ℝ) : ℂ) ^ (4 / (γ : ℂ) * z - 1)

def upsilonBinvInverseMultiplier (γ : ℝ) (z : ℂ) : ℂ :=
  ((γ / 2 : ℝ) : ℂ) ^ (-(4 / (γ : ℂ) * z - 1)) *
    Complex.Gamma (1 - (2 / γ : ℂ) * z) *
    (Complex.Gamma ((2 / γ : ℂ) * z))⁻¹

theorem complex_half_re (γ : ℝ) : ((γ / 2 : ℂ)).re = γ / 2 := by
  simp

theorem complex_dual_re (γ : ℝ) : ((2 / γ : ℂ)).re = 2 / γ := by
  simp

theorem differentiableOn_eqOn_of_open
    {s o : Set ℂ} {f g : ℂ → ℂ}
    (hsOpen : IsOpen s) (hsConn : IsPreconnected s)
    (hf : DifferentiableOn ℂ f s) (hg : DifferentiableOn ℂ g s)
    (hoOpen : IsOpen o) (hoSub : o ⊆ s) (z₀ : ℂ) (hz₀ : z₀ ∈ o)
    (heq : EqOn f g o) : EqOn f g s := fun z hz => (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hf.analyticOnNhd hsOpen) (hg.analyticOnNhd hsOpen) hsConn
                                               (hoSub hz₀) (by
                                                 filter_upwards [hoOpen.mem_nhds hz₀] with z hz
                                                 grind)) hz

theorem differentiableAt_upsilonBForwardMultiplier
    (hγ : 0 < γ) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (upsilonBForwardMultiplier γ) z := by
  let b  := (γ / 2 : ℂ)
  have hbzre : (b * z).re =  γ / 2  * z.re := by
    simp [b]
  have hArgRe : 0 < (b * z).re := by simp_all
  have hOneMinusDiff : DifferentiableAt ℂ (fun w : ℂ => 1 - b * w) z := by fun_prop
  have hGamma  :=
    Complex.differentiableAt_Gamma (b * z) (by
      intro n hn
      have hzero : Complex.Gamma (b * z) = 0 := by
        grind
      exact (Complex.Gamma_ne_zero_of_re_pos hArgRe) hzero)
  have hInvGammaComp  := DifferentiableAt.fun_comp' z 
                                                    (g := fun v : ℂ => (Complex.Gamma v)⁻¹)
                                                    Complex.differentiable_one_div_Gamma.differentiableAt hOneMinusDiff
  have hPow : DifferentiableAt ℂ
      (fun w : ℂ => ((γ / 2 : ℝ) : ℂ) ^ (1 - (γ : ℂ) * w)) z := by
    apply DifferentiableAt.const_cpow
    · fun_prop
    grind [Complex.ofReal_ne_zero.mpr]
  change DifferentiableAt ℂ
    (fun w => Complex.Gamma (b * w) * (Complex.Gamma (1 - b * w))⁻¹ *
      ((γ / 2 : ℝ) : ℂ) ^ _) z
  fun_prop

theorem differentiableAt_upsilonBInverseMultiplier
    (hγ : 0 < γ) {z : ℂ} (hz : z.re < 2 / γ) :
    DifferentiableAt ℂ (upsilonBInverseMultiplier γ) z := by
  let b  := (γ / 2 : ℂ)
  have hbzre : (b * z).re =  γ / 2  * z.re := by
    simp [b]
  have hscale :  γ / 2  * z.re < 1 := by
    have hmul := mul_lt_mul_of_pos_left hz (by positivity)
    grind
  have hArgRe : 0 < (1 - b * z).re := by
    simp_all
  have hbDiff : DifferentiableAt ℂ (fun w : ℂ => b * w) z := by fun_prop
  have hGamma  :=
    Complex.differentiableAt_Gamma (1 - b * z) (by
      intro n hn
      have hzero : Complex.Gamma (1 - b * z) = 0 := by
        grind
      exact (Complex.Gamma_ne_zero_of_re_pos hArgRe) hzero)
  have hInvGammaComp  := DifferentiableAt.fun_comp' z 
                                                (g := fun v : ℂ => (Complex.Gamma v)⁻¹)
                                                Complex.differentiable_one_div_Gamma.differentiableAt hbDiff
  have hPow : DifferentiableAt ℂ
      (fun w : ℂ => ((γ / 2 : ℝ) : ℂ) ^ (-(1 - (γ : ℂ) * w))) z := by
    apply DifferentiableAt.const_cpow
    · fun_prop
    grind [Complex.ofReal_ne_zero.mpr]
  change DifferentiableAt ℂ
    (fun w => ((γ / 2 : ℝ) : ℂ) ^ _ *
      Complex.Gamma (1 - b * w) * (Complex.Gamma (b * w))⁻¹) z
  fun_prop

theorem differentiableAt_upsilonBinvForwardMultiplier
    (hγ : 0 < γ) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (upsilonBinvForwardMultiplier γ) z := by
  let c  := (2 / γ : ℂ)
  have hczre : (c * z).re =  2 / γ  * z.re := by
    simp [c]
  have hArgRe : 0 < (c * z).re := by simp_all
  have hOneMinusDiff : DifferentiableAt ℂ (fun w : ℂ => 1 - c * w) z := by fun_prop
  have hGamma  :=
    Complex.differentiableAt_Gamma (c * z) (by
      intro n hn
      have hzero : Complex.Gamma (c * z) = 0 := by
        grind
      exact (Complex.Gamma_ne_zero_of_re_pos hArgRe) hzero)
  have hInvGammaComp  := DifferentiableAt.fun_comp' z 
                                                    (g := fun v : ℂ => (Complex.Gamma v)⁻¹)
                                                    Complex.differentiable_one_div_Gamma.differentiableAt hOneMinusDiff
  have hPow : DifferentiableAt ℂ
      (fun w : ℂ => ((γ / 2 : ℝ) : ℂ) ^ (4 / (γ : ℂ) * w - 1)) z := by
    apply DifferentiableAt.const_cpow
    · fun_prop
    grind [Complex.ofReal_ne_zero.mpr]
  change DifferentiableAt ℂ
    (fun w => Complex.Gamma (c * w) * (Complex.Gamma (1 - c * w))⁻¹ *
      ((γ / 2 : ℝ) : ℂ) ^ (4 / _ * w - 1)) z
  fun_prop

theorem upsilonBMultipliers_cancel_of_nonzero
    (hγ : 0 < γ) {z : ℂ}
    (hΓ : Complex.Gamma ( γ / 2  * z) ≠ 0)
    (hΓ1 : Complex.Gamma (1 -  γ / 2  * z) ≠ 0) :
    upsilonBInverseMultiplier γ z * upsilonBForwardMultiplier γ z = 1 := by
  have hpow : ((γ / 2 : ℝ) : ℂ) ^ (1 - γ * z) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (by
      apply Complex.ofReal_ne_zero.mpr
      positivity))
  change
     ((γ / 2 : ℝ) : ℂ) ^ _ *
      Complex.Gamma (1 - (γ / 2 : ℂ) * z) *
      (Complex.Gamma ((γ / 2 : ℂ) * z))⁻¹  *
    (Complex.Gamma ((γ / 2 : ℂ) * z) *
      (Complex.Gamma (1 - (γ / 2 : ℂ) * z))⁻¹ *
      ((γ / 2 : ℝ) : ℂ) ^ (1 - (γ : ℂ) * z)) = 1
  rw [Complex.cpow_neg]
  grind

theorem upsilonBinvMultipliers_cancel_of_nonzero
    (hγ : 0 < γ) {z : ℂ}
    (hΓ : Complex.Gamma ( 2 / γ  * z) ≠ 0)
    (hΓ1 : Complex.Gamma (1 -  2 / γ  * z) ≠ 0) :
    upsilonBinvInverseMultiplier γ z * upsilonBinvForwardMultiplier γ z = 1 := by
  have hpow : ((γ / 2 : ℝ) : ℂ) ^ (4 / γ * z - 1) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (by
      apply Complex.ofReal_ne_zero.mpr
      positivity))
  change
     ((γ / 2 : ℝ) : ℂ) ^ (-(4 / _ * z - 1)) *
      Complex.Gamma (1 - (2 / γ : ℂ) * z) *
      (Complex.Gamma ((2 / γ : ℂ) * z))⁻¹  *
    (Complex.Gamma ((2 / γ : ℂ) * z) *
      (Complex.Gamma (1 - (2 / γ : ℂ) * z))⁻¹ *
      ((γ / 2 : ℝ) : ℂ) ^ (4 / (γ : ℂ) * z - 1)) = 1
  rw [Complex.cpow_neg]
  grind

theorem upsilonB_shift_on_right
    (hγ : 0 < γ) (hγ2 : γ < 2) {U : ℂ → ℂ} (hU : IsUpsilon γ U) :
    ∀ z , 0 < z.re →
      U (z +  γ / 2 ) = upsilonBForwardMultiplier γ z * U z := by
  let s : Set ℂ := {z | 0 < z.re}
  let o : Set ℂ := {z | 0 < z.re ∧ z.re < 2 / γ}
  let f : ℂ → ℂ := fun z => U (z +  γ / 2 )
  let g : ℂ → ℂ := fun z => upsilonBForwardMultiplier γ z * U z
  have hoSub : o ⊆ s := by
    grind
  have hg : DifferentiableOn ℂ g s := by
    intro z hz
    exact (differentiableAt_upsilonBForwardMultiplier hγ hz).differentiableWithinAt.mul
      (hU.1 z).differentiableWithinAt
  exact differentiableOn_eqOn_of_open (Complex.isOpen_re_gt 0) (convex_halfSpace_re_gt 0).isPreconnected (by
      intro z hz
      exact (DifferentiableAt.fun_comp' z 
         (hU.1 _) (by fun_prop)).differentiableWithinAt) hg (by exact (Complex.isOpen_re_gt 0).inter (Complex.isOpen_re_lt (2 / γ))) hoSub 1 (by
      simp_all [o, one_lt_div hγ]) (by
      intro z hz
      dsimp [f, g, o] at hz ⊢
      exact (hU.2 _ (by
          grind [Complex.add_re, complex_half_re]) (by
          simp_all [Q])).trans ((exp_upsilonLog_shift_b hγ hz.1 hz.2 hγ2).trans (by
  rw [hU.2 z hz.1 (by
      unfold Q
      linarith)]
  rfl)))

theorem upsilonB_shift_reciprocal_on_left
    (hγ : 0 < γ) (hγ2 : γ < 2) {U : ℂ → ℂ} (hU : IsUpsilon γ U) :
    ∀ z , z.re < 2 / γ →
      upsilonBInverseMultiplier γ z * U (z +  γ / 2 ) = U z := by
  let o : Set ℂ := {z | 0 < z.re ∧ z.re < 2 / γ}
  let f : ℂ → ℂ := fun z => upsilonBInverseMultiplier γ z *
    U (z +  γ / 2 )
  let g  := U
  exact differentiableOn_eqOn_of_open (Complex.isOpen_re_lt _) (convex_halfSpace_re_lt _).isPreconnected (fun z hz => (differentiableAt_upsilonBInverseMultiplier hγ hz).differentiableWithinAt.mul <|
                                                                                                                              (DifferentiableAt.fun_comp' z 
                                                                                                                                 (hU.1 _) (by fun_prop)).differentiableWithinAt) (fun z hz => (hU.1 z).differentiableWithinAt) ((Complex.isOpen_re_gt 0).inter (Complex.isOpen_re_lt _)) (fun _ hz => hz.2) 1 (by simp_all [o, one_lt_div hγ]) (by
      intro z hz
      dsimp at hz ⊢
      have hΓ : Complex.Gamma ((γ / 2 : ℂ) * z) ≠ 0 :=
        Complex.Gamma_ne_zero_of_re_pos (by
          simp_all)
      have hΓ1 : Complex.Gamma (1 -  γ / 2  * z) ≠ 0 :=
        Complex.Gamma_ne_zero_of_re_pos (by
          have hb : 0 < γ / 2 := by positivity
          have hlt := mul_lt_mul_of_pos_left hz.2 hb
          have hcancel :  γ / 2  * (2 / γ) = 1 := by field_simp
          simp_all)
      grind [upsilonBMultipliers_cancel_of_nonzero, upsilonB_shift_on_right])

theorem upsilonBinv_shift_on_right
    (hγ : 0 < γ) (hγ2 : γ < 2) {U : ℂ → ℂ} (hU : IsUpsilon γ U) :
    ∀ z : ℂ, 0 < z.re →
      U (z + (2 / γ : ℂ)) = upsilonBinvForwardMultiplier γ z * U z := by
  let o : Set ℂ := {z | 0 < z.re ∧ z.re < γ / 2}
  let f : ℂ → ℂ := fun z => U (z +  2 / γ )
  let g : ℂ → ℂ := fun z => upsilonBinvForwardMultiplier γ z * U z
  let z₀ : ℂ := (γ / 4 : ℝ)
  have hz₀ : z₀ ∈ o := by
    dsimp [z₀, o]
    grind
  have heq : EqOn f g o := by
    intro z hz
    dsimp [f, g, o] at hz ⊢
    exact (hU.2 _ (by
        rw [Complex.add_re, complex_dual_re]
        exact add_pos hz.1 (by positivity)) (by
        rw [Complex.add_re, complex_dual_re]
        unfold Q
        linarith)).trans ((show Complex.exp (upsilonLog γ (z + 2 / γ)) = lFun (2 / γ * z) * ((γ / 2 : ℝ) : ℂ) ^ (4 / γ * z - 1) * Complex.exp (upsilonLog γ z) by
        let δ  := 4 / γ
        have hδ : 0 < δ := by positivity
        have hzδ : z.re < 2 / δ := by
          show z.re < 2 / (4 / γ)
          linarith
        have hInt (x : ℝ) : 0 < x → x < Q δ →
            MeasureTheory.IntegrableOn (upsilonLogIntegrand δ x) (Ioi 0) := by
          intro hx0 hxQ
          have hxQ' : x < Q γ := by rwa [dual_Q hγ] at hxQ
          apply (upsilonLogIntegrand_integrableOn hγ hγ2 x (by assumption)
         (by assumption)).congr
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
          exact (dual_log_integrand (z := x) (t := t) hγ).symm
        have hforward := exp_upsilonLog_shift_b_of_integrable hδ hz.1 hzδ (by
                  have hlog := upsilonLog_differentiableOn hγ hγ2
                  rw [show {z : ℂ | 0 < z.re ∧ z.re < Q _} =
                      {z | 0 < z.re ∧ z.re < Q γ} by rw [dual_Q hγ], show (fun z  => upsilonLog _ z) =
                       fun z => upsilonLog γ z  by
                      funext z
                      exact dual_upsilonLog hγ]
                  assumption) hInt
        have hδhalf : δ / 2 = 2 / γ := by
          ring
        have hδcast : δ = (4 / γ : ℂ) := by
          change ((4 / γ : ℝ) : ℂ) = _
          simp
        have hδhalfC :  (δ : ℂ) / 2  = (2 : ℂ) / (γ : ℂ) := by
          grind
        have hdualLog w : upsilonLog δ w = upsilonLog γ w := by
          exact dual_upsilonLog hγ
        have hpower :
            ((2 / γ : ℝ) : ℂ) ^ (1 - (4 / γ : ℂ) * z) =
              ((γ / 2 : ℝ) : ℂ) ^ ((4 / γ : ℂ) * z - 1) := by
          have hexp : 1 - (4 / γ : ℂ) * z = -((4 / γ : ℂ) * z - 1) := by ring
          rw [show (2 / γ : ℝ) = ((γ / 2 : ℝ) : ℂ)⁻¹ by simp, hexp, Complex.inv_cpow_ofReal_nonneg (by positivity : 0 ≤ γ / 2),
            Complex.cpow_neg]
          simp
        grind).trans (by
rw [hU.2 z hz.1 (by
    unfold Q
    have hpos : 0 < 2 / γ := by positivity
    linarith)]
rfl))
  exact differentiableOn_eqOn_of_open (Complex.isOpen_re_gt 0) (convex_halfSpace_re_gt 0).isPreconnected (by
      intro z hz
      exact (DifferentiableAt.fun_comp' z 
         (hU.1 (z +  2 / γ )) (by fun_prop)).differentiableWithinAt) (by
      intro z hz
      exact (differentiableAt_upsilonBinvForwardMultiplier hγ hz).differentiableWithinAt.mul
        (hU.1 z).differentiableWithinAt) ((Complex.isOpen_re_gt 0).inter (Complex.isOpen_re_lt (γ / 2))) (fun _ hz => hz.1) z₀ hz₀ heq

/-- Reciprocal form of the first shift. The reciprocal Gamma is entire and its
totalized zeros encode the zeros created by continuation to the left. -/
theorem IsUpsilon.shift_b_reciprocal {U : ℂ → ℂ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hU : IsUpsilon γ U) (z : ℂ) (hz : z.re < 2 / γ) :
    (γ / 2 : ℝ) ^ (-(1 - γ * z)) *
      Complex.Gamma (1 -  γ / 2  * z) *
      (Complex.Gamma ( γ / 2  * z))⁻¹ * U (z +  γ / 2 ) = U z := by
  apply upsilonB_shift_reciprocal_on_left <;> assumption

/-- First shift ([KRV, (shiftUpsilon)]), away from the poles of `Γ(γz/2)`. -/
theorem IsUpsilon.shift_b {U : ℂ → ℂ} (hγ : 0 < γ) (hγ2 : γ < 2) (hU : IsUpsilon γ U)
    (z : ℂ) (hz : ∀ n : ℕ,  γ / 2  * z ≠ -n) :
    U (z + γ / 2) = lFun (γ / 2 * z) * (γ / 2 : ℝ) ^ (1 - γ * z) * U z := by
  by_cases hzRe : 0 < z.re
  · apply upsilonB_shift_on_right <;> assumption
  · have hrecip := upsilonB_shift_reciprocal_on_left hγ hγ2 hU z (by
      have hbound : 0 < 2 / γ := by positivity
      linarith)
    have hcancel := upsilonBMultipliers_cancel_of_nonzero hγ (Complex.Gamma_ne_zero hz) (Complex.Gamma_ne_zero_of_re_pos (by
                                                                   rw [Complex.sub_re, Complex.one_re, show ( γ / 2  * z).re =  γ / 2  * z.re by simp]
                                                                   nlinarith))
    calc
      _ = (upsilonBInverseMultiplier γ z)⁻¹ * U z := by
        grind
      _ = upsilonBForwardMultiplier γ z * U z := by grind
      _ = _ := by rfl

/-- Second shift ([KRV, (shiftUpsilon)]), away from the poles of `Γ(2z/γ)`. -/
theorem IsUpsilon.shift_binv {U : ℂ → ℂ} (hγ : 0 < γ) (hγ2 : γ < 2) (hU : IsUpsilon γ U)
    (z : ℂ) (hz : ∀ n : ℕ, (2 / γ : ℂ) * z ≠ -(n : ℂ)) :
    U (z + 2 / γ) = lFun (2 / γ * z) * ((γ / 2 : ℝ) : ℂ) ^ (4 / γ * z - 1) * U z := by
  by_cases hzRe : 0 < z.re
  · exact upsilonBinv_shift_on_right hγ hγ2 hU z hzRe
  · have hrecip := (show ∀ z : ℂ, z.re < γ / 2 → upsilonBinvInverseMultiplier γ z * U (z + (2 / γ : ℂ)) = U z by
        let o : Set ℂ := {z | 0 < z.re ∧ z.re < γ / 2}
        let f : ℂ → ℂ := fun z => upsilonBinvInverseMultiplier γ z *
          U (z +  2 / γ )
        let g  := U
        let z₀ : ℂ := (γ / 4 : ℝ)
        have hz₀ : z₀ ∈ o := by
          dsimp [z₀, o]
          grind
        have heq : EqOn f g o := by
          intro z hz
          dsimp [f, g, o] at hz ⊢
          have hΓ : Complex.Gamma ((2 / γ : ℂ) * z) ≠ 0 :=
            Complex.Gamma_ne_zero_of_re_pos (by
              simp_all)
          have hΓ1 : Complex.Gamma (1 -  2 / γ  * z) ≠ 0 :=
            Complex.Gamma_ne_zero_of_re_pos (by
              have hc : 0 < 2 / γ := by positivity
              have hlt := mul_lt_mul_of_pos_left hz.2 hc
              have hcancel :  2 / γ  * (γ / 2) = 1 := by field_simp
              simp_all)
          have hcancel := upsilonBinvMultipliers_cancel_of_nonzero hγ hΓ hΓ1
          have hforward := upsilonBinv_shift_on_right hγ hγ2 hU z hz.1
          grind
        exact differentiableOn_eqOn_of_open (Complex.isOpen_re_lt (γ / 2)) (convex_halfSpace_re_lt (γ / 2)).isPreconnected (by
            intro z hz
            exact (show DifferentiableAt ℂ (upsilonBinvInverseMultiplier γ) z by
                let c  := (2 / γ : ℂ)
                have hcR : 0 < 2 / γ := by positivity
                have hczre : (c * z).re =  2 / γ  * z.re := by
                  simp [c]
                have hscale :  2 / γ  * z.re < 1 := by
                  have hmul := mul_lt_mul_of_pos_left hz hcR
                  grind
                have hArgRe : 0 < (1 - c * z).re := by
                  simp_all
                have hcDiff : DifferentiableAt ℂ (fun w : ℂ => c * w) z := by fun_prop
                have hGamma  :=
                  Complex.differentiableAt_Gamma (1 - c * z) (by
                    intro n hn
                    have hzero : Complex.Gamma (1 - c * z) = 0 := by
                      grind
                    exact (Complex.Gamma_ne_zero_of_re_pos hArgRe) hzero)
                have hInvGammaComp  := DifferentiableAt.fun_comp' z 
                                                              (g := fun v : ℂ => (Complex.Gamma v)⁻¹)
                                                              Complex.differentiable_one_div_Gamma.differentiableAt hcDiff
                have hPow : DifferentiableAt ℂ
                    (fun w : ℂ => ((γ / 2 : ℝ) : ℂ) ^ (-(4 / (γ : ℂ) * w - 1))) z := by
                  apply DifferentiableAt.const_cpow
                  · fun_prop
                  · exact Or.inl (by
                      apply Complex.ofReal_ne_zero.mpr
                      positivity)
                change DifferentiableAt ℂ
                  (fun w => ((γ / 2 : ℝ) : ℂ) ^ (-(4 / (γ : ℂ) * w - 1)) *
                    Complex.Gamma (1 - c * w) * (Complex.Gamma (c * w))⁻¹) z
                fun_prop).differentiableWithinAt.mul <|
              (DifferentiableAt.fun_comp' z 
                 (hU.1 (z +  2 / γ )) (by fun_prop)).differentiableWithinAt) (fun z hz => (hU.1 z).differentiableWithinAt) ((Complex.isOpen_re_gt 0).inter (Complex.isOpen_re_lt (γ / 2))) (fun _ hz => hz.2) z₀ hz₀ heq) z (by
      linarith)
    have hcancel := upsilonBinvMultipliers_cancel_of_nonzero hγ (Complex.Gamma_ne_zero hz) (Complex.Gamma_ne_zero_of_re_pos (by
                                                                      rw [Complex.sub_re, Complex.one_re, show ( 2 / γ  * z).re =  2 / γ  * z.re by simp]
                                                                      have hc : 0 < 2 / γ := by positivity
                                                                      nlinarith))
    have hmulNe : upsilonBinvInverseMultiplier γ z ≠ 0 := by
      grind
    have hinv : (upsilonBinvInverseMultiplier γ z)⁻¹ =
        upsilonBinvForwardMultiplier γ z := by
      grind
    calc
      U (z + 2 / γ) = (upsilonBinvInverseMultiplier γ z)⁻¹ * U z := by
        grind
      _ = upsilonBinvForwardMultiplier γ z * U z := by grind
      _ = _ := by rfl

end DOZZ.Proofs

end
