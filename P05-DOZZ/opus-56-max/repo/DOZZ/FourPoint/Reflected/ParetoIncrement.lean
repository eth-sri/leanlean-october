module

public import DOZZ.FourPoint.Reflected.Normalization
public import DOZZ.GMC.SharpMoments.ExteriorScale
import Mathlib.Tactic
public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
import DOZZ.Hypergeom.ConnectionDiagonalCoefficients
import Mathlib.Analysis.InnerProductSpace.Calculus
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.FourPoint.Reflected.MaximumParetoLaw
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import DOZZ.Hypergeom.Planar.TaylorFiniteDifference
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)

include ht

/-- Every nonpositive moment of a convex mass segment is bounded by the two endpoint moments. -/
theorem fusion_convexMass_inverse_bound {a b : ℝ≥0∞} {s : ℝ} (hs : s ≤ 0) :
    (ENNReal.ofReal t * a + ENNReal.ofReal (1 - t) * b) ^ s ≤ a ^ s + b ^ s := by
  have hsum : ENNReal.ofReal t + ENNReal.ofReal (1 - t) = 1 := by
    rw [← ENNReal.ofReal_add ht.1 (sub_nonneg.mpr ht.2)]
    simp
  rcases le_total a b with hab | hba
  · exact (ennreal_rpow_antitone_of_nonpos (by
        calc
          a = (ENNReal.ofReal t + ENNReal.ofReal (1 - t)) * a := by grind
          _ ≤ _ := by rw [add_mul]; gcongr) hs).trans le_self_add
  · exact (ennreal_rpow_antitone_of_nonpos (by
        calc
          b = (ENNReal.ofReal t + ENNReal.ofReal (1 - t)) * b := by grind
          _ ≤ _ := by rw [add_mul]; gcongr) hs).trans le_add_self

/-- Positive finite endpoints give a positive finite segment, including its endpoints. -/
theorem fusion_convexMass_pos_finite {a b : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤) (hb0 : b ≠ 0) (hbt : b ≠ ⊤) :
    ENNReal.ofReal t * a + ENNReal.ofReal (1 - t) * b ≠ 0 ∧
      ENNReal.ofReal t * a + ENNReal.ofReal (1 - t) * b ≠ ⊤ := by
  refine ⟨?_, ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hat,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbt⟩⟩
  by_cases ht0 : t = 0
  · simp_all
  · exact ne_of_gt ((ENNReal.mul_pos (ENNReal.ofReal_pos.mpr
      (lt_of_le_of_ne ht.1 (Ne.symm ht0))).ne' ha0).trans_le le_self_add)

/-- Convex combinations of finite endpoint masses converging to the same limit also converge
in probability. Independence is not needed. -/
theorem fusion_convexMass_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {a b : ℕ → Ω → ℝ≥0∞} {g : Ω → ℝ≥0∞} (ha : ∀ n, AEMeasurable (a n) P) (hb : ∀ n, AEMeasurable (b n) P) (haf : ∀ n, ∀ᵐ ω ∂P, a n ω ≠ ⊤) (hbf : ∀ n, ∀ᵐ ω ∂P, b n ω ≠ ⊤) (hac : TendstoInMeasure P (fun n ω => (a n ω).toReal) atTop  fun ω => (g ω).toReal ) (hbc : TendstoInMeasure P (fun n ω => (b n ω).toReal) atTop  fun ω => (g ω).toReal ) :
    TendstoInMeasure P (fun n ω =>
      (ENNReal.ofReal t * a n ω + ENNReal.ofReal (1 - t) * b n ω).toReal)
      atTop  fun ω => (g ω).toReal  := by
  let f n ω := t * (a n ω).toReal + (1 - t) * (b n ω).toReal
  have ham n  := (ha n).ennreal_toReal.aestronglyMeasurable
  have hbm n  := (hb n).ennreal_toReal.aestronglyMeasurable
  have hfm n : AEStronglyMeasurable (f n) P := ((ham n).const_mul t).add (by fun_prop)
  apply TendstoInMeasure.congr_left _ (by
      apply (exists_seq_tendstoInMeasure_atTop_iff hfm).mpr
      intro ns hns
      obtain ⟨u, hu, hua⟩ := (exists_seq_tendstoInMeasure_atTop_iff ham).mp hac ns hns
      obtain ⟨v, hv, hvb⟩ := (exists_seq_tendstoInMeasure_atTop_iff hbm).mp hbc _ (hns.comp hu)
      refine ⟨u ∘ v, hu.comp hv, ?_⟩
      filter_upwards [hua, hvb] with ω hωa hωb
      have h := ((hωa.comp hv.tendsto_atTop).const_mul t).add (hωb.const_mul (1 - t))
      grind)
  intro n
  filter_upwards [haf n, hbf n] with ω hωa hωb
  grind [ENNReal.toReal_add, ENNReal.mul_ne_top, ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal]

omit ht

/-- Any fusion coefficient of the same diagonal observable equals its Gauss coefficient. -/
theorem dual_diagonal_coefficient_identification {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H) (a b : ℂ) {c : ℝ} (C d D : ℝ) (hc : 0 < c) (hc₁ : c < 1) (hκ : 2 * (1 - c) < 1) (T : ℂ → ℝ) (hdiag : ∀ z ∈ gaussCutPlane, T z =
      C * (‖gaussFMinus H a b c z‖ ^ 2 + d * ‖gaussFPlus H a b c z‖ ^ 2)) (hfusion : Tendsto (fun t : ℝ => (T t - C) / t ^ (2 * (1 - c)))
      (nhdsWithin 0 (Ioi 0)) (nhds D)) : D = C * d := by
  have he : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), (t : ℂ) ∈ gaussCutPlane := by
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht ht₁
    tauto
  exact tendsto_nhds_unique hfusion (by
      apply (show Tendsto (fun t : ℝ => (C * (‖gaussFMinus H a b c (t : ℂ)‖ ^ 2 + d * ‖gaussFPlus H a b c (t : ℂ)‖ ^ 2) - C) / t ^ (2 * (1 - c))) _ _ by
          have hn (n : ℕ) : (c : ℂ) ≠ -(n : ℂ) := by
            intro h
            have he := congrArg Complex.re h
            simp at he
            grind
          have hn₂ (n : ℕ) :  2 - (c : ℂ)  ≠ -(n : ℂ) := by
            intro h
            have he := congrArg Complex.re h
            simp at he
            grind
          have hsum := (((show Tendsto (fun z : ℂ => (‖gaussFMinus H a b c z‖ ^ 2 - 1) / ‖z‖ ^ ( 2 * (1 - c)  : ℝ)) _ _ by
              obtain ⟨hd, hz⟩ :=  show DifferentiableAt ℂ (H a b c) 0 ∧ H .. = 1 by
                  have hchar := hH a b c hn
                  have hopen : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
                  refine ⟨hchar.1.differentiableAt (by
                      apply mem_of_superset (hopen.mem_nhds (by simp))
                      intro z hz
                      exact Or.inr hz), ?_⟩
                  simpa using hchar.2 0 (by norm_num) 
              show Tendsto (fun z : ℂ => (‖( H a b ↑c  : ℂ → ℂ) z‖ ^ 2 - 1) / ‖z‖ ^ ( 2 * (1 - c)  : ℝ)) _ _
              obtain ⟨C, hC⟩ := ((hd.restrictScalars ℝ).norm_sq ℂ).isBigO_sub.bound
              exact (isComplexLittleOAtZero_ofReal_iff (κ := ( 2 * (1 - c)  : ℝ)) _).mp
                (isComplexLittleOAtZero_of_norm_le_power hκ (by
                  simpa only [hz, norm_one, one_pow, sub_zero, Complex.norm_real, Real.rpow_one] using  hC.filter_mono (nhdsWithin_le_nhds (s := {z  | z ≠ 0})) ))).comp (by
              apply tendsto_nhdsWithin_iff.mpr
              refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.comp
                (tendsto_id.mono_left nhdsWithin_le_nhds), ?_⟩
              filter_upwards [self_mem_nhdsWithin] with t ht
              simpa using ne_of_gt ht)).const_mul C).add ((show Tendsto (fun t : ℝ => ‖gaussFPlus H a b (c : ℂ) (t : ℂ)‖ ^ 2 / t ^ (2 * (1 - c))) (nhdsWithin 0 (Ioi 0)) (nhds 1) by
              have hnorm := ((gaussFamily_tendsto_one_at_zero hH (a - c + 1) (b - c + 1) _ hn₂).comp (Complex.continuous_ofReal.continuousAt.tendsto.comp
                                     (tendsto_id.mono_left nhdsWithin_le_nhds) : Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin 0 (Ioi 0)) _)).norm.pow 2
              apply (show Tendsto (fun t : ℝ => ‖H (a - c + 1) (b - c + 1) (2 - c) (t : ℂ)‖ ^ 2)
                  _ _ by simp_all).congr'
              filter_upwards [self_mem_nhdsWithin] with t ht0
              unfold gaussFPlus
              rw [norm_mul, mul_pow, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
              simp
              rw [show (t ^ (1 - c)) ^ (2 : ℕ) = t ^ (2 * (1 - c)) by
                  rw [← Real.rpow_two, ← Real.rpow_mul ht0.le]
                  ring_nf]
              have hp : t ^ (2 * (1 - c)) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
              field_simp).const_mul (C * d))
          simp only [mul_zero, mul_one, zero_add] at hsum
          apply (show Tendsto (fun t : ℝ =>
              C * ((‖gaussFMinus H a b c (t : ℂ)‖ ^ 2 - 1) / t ^ (2 * (1 - c))) +
               C * d  * (‖gaussFPlus H a b c (t : ℂ)‖ ^ 2 / t ^ (2 * (1 - c))))
              _ _ by
              apply hsum.congr'
              filter_upwards [self_mem_nhdsWithin] with t ht
              simp [abs_of_pos ht]).congr'
          filter_upwards [] with t
          ring).congr'
      filter_upwards [he] with t ht
      grind)

/-- The actual Pareto increment differs from its Gamma coefficient by an explicit first-order term. -/
theorem reflected_pareto_increment_error {p a A b : ℝ} (hp : 0 < p) (ha : 0 < a) (ha₁ : a < 1) (hA : 0 < A) (hb : 0 < b) :
    |(∫ v,  (A + b * v) ^ (-p) - A ^ (-p)  ∂paretoMeasure 1 a) -
       a * Real.Gamma (-a) * Real.Gamma (p + a) / Real.Gamma p  *
        A ^ (-p) * (b / A) ^ a| ≤
       a * p / (1 - a)  * A ^ (-p) * (b / A) := by
  rw [show  ∫ v,  (A + b * v) ^ (-p) - A ^ (-p)  ∂paretoMeasure 1 a  = a * A ^ (-p) * (b / A) ^ a * ∫ w in Ioi (b / A), ((1 + w) ^ (-p) - 1) * w ^ (-a - 1) by
      let x := b / A
      have hx : 0 < x := div_pos hb hA
      let g (w : ℝ) := ((1 + w) ^ (-p) - 1) * w ^ (-a - 1)
      have hd v : (paretoPDF 1 a v).toReal = _ := ENNReal.toReal_ofReal (paretoPDFReal_nonneg (by norm_num) ha.le v)
      rw [paretoMeasure, integral_withDensity_eq_integral_toReal_smul
        (show Measurable (paretoPDF 1 a) from ENNReal.measurable_ofReal.comp
          (by fun_prop))
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [hd, smul_eq_mul]
      rw [show (fun v : ℝ => paretoPDFReal .. * ((A + b * v) ^ (-p) - A ^ (-p))) =
          (Ici _).indicator  fun v => a * v ^ (-a - 1) * ((A + b * v) ^ (-p) - A ^ (-p)) by
          funext v
          by_cases hv : 1 ≤ v
          · rw [indicator_of_mem (show v ∈ Ici _ from hv), paretoPDFReal, ite_eq_left hv, Real.one_rpow, mul_one]
            ring_nf
          simp_all [paretoPDFReal], integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
      have hpoint v (hv : v ∈ Ioi (1 : ℝ)) :
          a * v ^ (-a - 1) * ((A + b * v) ^ (-p) - A ^ (-p)) =
             a * A ^ (-p) * x ^ (a + 1)  * g (x * v) := by
        have hvp  := zero_lt_one.trans hv
        have hsum : A + b * v = A * (1 + x * v) := by
          grind
        have hpw : x ^ (a + 1) * (x * v) ^ (-a - 1) = v ^ (-a - 1) := by
          simp [Real.mul_rpow hx.le hvp.le, ← mul_assoc, ← Real.rpow_add hx]
        rw [hsum, Real.mul_rpow hA.le (by positivity)]
        grind
      rw [setIntegral_congr_fun measurableSet_Ioi hpoint, integral_const_mul,
        integral_comp_mul_left_Ioi g 1 hx, mul_one, smul_eq_mul]
      grind [Real.rpow_add, Real.rpow_one]]
  have hx :=  div_pos hb hA 
  have hcoef : 0 ≤ a * A ^ (-p) * ( b / A  : ℝ) ^ a :=
    mul_nonneg (by positivity) (by positivity)
  rw [show a * A ^ (-p) * (b / A) ^ a *
        (∫ w  in Ioi _, ((1 + w) ^ (-p) - 1) * w ^ (-a - 1)) -
       a * Real.Gamma _ * Real.Gamma _ / Real.Gamma p  * A ^ (-p) * (b / A) ^ a =
       a * A ^ (-p) * (b / A) ^ a  *
        ((∫ w  in Ioi _, ((1 + w) ^ (-p) - 1) * w ^ (-a - 1)) -
          Real.Gamma _ * Real.Gamma (p + a) / Real.Gamma p) by ring, abs_mul, abs_of_nonneg hcoef]
  exact (mul_le_mul_of_nonneg_left (show |(∫ w  in Ioi _, ((1 + w) ^ (-p) - 1) * w ^ (-a - 1)) - Real.Gamma _ * Real.Gamma _ / Real.Gamma p| ≤ p * (b / A) ^ (1 - a) / (1 - a) by
      obtain ⟨hf, hfull⟩ := reflected_pareto_integral hp ha ha₁
      have hid := intervalIntegral.integral_Ioi_sub_Ioi hf hx.le
      rw [intervalIntegral.integral_of_le hx.le] at hid
      rw [show (∫ w  in Ioi _, ((1 + w) ^ (-p) - 1) * w ^ (-a - 1)) -
          Real.Gamma _ * Real.Gamma _ / Real.Gamma p =
          - ∫ w  in Ioc 0 (b / A), ((1 + w) ^ (-p) - 1) * w ^ (-a - 1)  by grind, abs_neg]
      exact ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans ((integral_mono_ae ((reflected_pareto_integral hp ha ha₁).1.mono_set
                                                                                                     fun _ hw => hw.1).norm ((intervalIntegral.intervalIntegrable_rpow'  
                                                                                                                                                                  (by linarith : -1 < -a)).1.const_mul p) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
          have hwpos  := hw.1
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hwpos _)]
          exact (mul_le_mul_of_nonneg_right (reflected_negative_power_increment hp hwpos.le)
                  (Real.rpow_nonneg hwpos.le _)).trans_eq (by
                  have he : w * w ^ (-a - 1) = w ^ (-a) := by
                    calc
                      _ = w ^ (1 + (-a - 1)) := Eq.trans (by simp) (Real.rpow_add hwpos _ _).symm
                      _ = w ^ (-a) := by simp
                  grind))).trans_eq (by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le hx.le,
            integral_rpow (Or.inl (by linarith : -1 < -a)), show -a + 1 = 1 - a by ring, Real.zero_rpow (by positivity), sub_zero]
          ring)))
          hcoef).trans_eq (by
          have hpow : (b / A) ^ a * (b / A) ^ (1 - a) =  b / A  := by
            simp [← Real.rpow_add hx]
          grind)

end DOZZ.Proofs
