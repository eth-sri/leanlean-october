module

public import DOZZ.FourPoint.Reflected.Normalization
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
import DOZZ.GMC.SharpMoments.SeibergWeight
import Mathlib.Tactic
public import DOZZ.FourPoint.ReflectedOuter.KernelPerturbation
public import DOZZ.FourPoint.Dual.SourceDecouplingBound
public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.FourPoint.Dual.OuterInverseGuard
public import DOZZ.FourPoint.Reflected.MassFiniteness
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.FourPoint.ReflectedOuter.ZeroMass
public import DOZZ.FourPoint.Reflected.IndependentRegroup
public import DOZZ.Correlations.Tails.OffCenterMultiplier
public import DOZZ.Correlations.Tails.ParameterMassMeasurability
public import Mathlib.MeasureTheory.Integral.Prod
public import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
public import DOZZ.Brownian.Reflection.LastCut
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public noncomputable section

open MeasureTheory Set ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {p : ℝ} {Ω : Type*} (γ : ℝ) {A : ℝ} [MeasurableSpace Ω] {P : Measure Ω} (α₁ ν : ℝ)
  (hp : 0 < p) (z : ℂ) (hA : 0 < A)

/-- The actual retained dual mass is a measurable functional of its supplied measure. -/
theorem dual_outerMass_measure_measurable (α₂ α₃ ξ : ℝ) :
    Measurable  fun μ  => dualOuterMass γ α₁ α₂ α₃ μ z ξ  := by
  have hD : MeasurableSet ({x | ‖z‖ ^ (1 - ξ) ≤ ‖x‖} : Set ℂ) := (isClosed_le continuous_const continuous_norm).measurableSet
  convert  Measure.measurable_lintegral ((measurable_coulombWeight ![-2 / γ, α₁, α₂] γ ![z, 0, 1] α₃).indicator hD)  using 1
  simp [dualOuterMass, coulombMass_eq_lintegral_coulombWeight, lintegral_indicator hD]

/-- The restarted inner radius divided by the retained exterior radius. -/
theorem dual_restart_radius_ratio (hz : z ≠ 0) (h ξ : ℝ) :
     Real.exp (-h)*‖z‖ /‖z‖^(1-ξ) = Real.exp (-h)*‖z‖^ξ := by
  have hn := norm_pos_iff.mpr hz
  have he : ‖z‖ = ‖z‖^(1-ξ)*‖z‖^ξ := by
    simp [← Real.rpow_add hn]
  grind

/-- The actual retained source mass is positive and finite on one full-measure event. -/
theorem dual_source_outerMass_positive_finite_ae {X : Ω → Distr} (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ₂ : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {α₂ α₃ : ℝ} (ξ : ℝ) (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz : ‖z‖ ≤ 1) (hr : ‖z‖^(1-ξ) ≤ 1) :
    ∀ᵐ ω ∂P, 0 < dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ∧
      dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ < ⊤ := by
  obtain ⟨C, _, hb⟩ := dual_outerMass_inverse_moment_uniform (q := 1) hX hγ hγ₂ hM α₁ α₂ α₃ (by norm_num)
  filter_upwards [ reflected_coulombMass_ae_finite γ hX hγ hγ₂ hM ![z,0,1] (by
         intro i j hij
         fin_cases i <;> fin_cases j <;> simp_all) ![-2/γ,α₁,α₂] (by
         intro i
         fin_cases i
         · change _/γ < _
           rw [neg_div]
           unfold Q
           have hinv : 0 < 2/γ := div_pos (by norm_num) hγ
           linarith
         · assumption
         assumption) hα₃ , ae_lt_top' (((dual_outerMass_measure_measurable γ α₁ z α₂ α₃ ξ).comp_aemeasurable
                                        (equatorGFF_GMC_aemeasurable hX hγ hγ₂ hM)).pow_const _) ((hb z ξ hz hr).trans_lt ENNReal.ofReal_lt_top).ne] with ω hf hi
  constructor
  · apply pos_iff_ne_zero.mpr
    intro he
    simp_all
  · have hle : dualOuterMass γ α₁ α₂ α₃ _ z ξ ≤
        coulombMass γ (M ω) ![-2/γ,α₁,α₂] .. := lintegral_mono' Measure.restrict_le_self le_rfl
    grind

/-- Two almost-sure additive comparisons bound the difference of finite expectations. -/
theorem reflected_lintegral_toReal_difference_bound {F G R : Ω → ℝ≥0∞} (hFm : AEMeasurable F P) (hGm : AEMeasurable G P) (hF :  ∫⁻ ω, F ω ∂P  ≠ ⊤) (hG :  ∫⁻ ω, G ω ∂P  ≠ ⊤) (hR :  ∫⁻ ω, R ω ∂P  ≠ ⊤) (hFG : ∀ᵐ ω ∂P, F ω ≤ G ω + R ω) (hGF : ∀ᵐ ω ∂P, G ω ≤ F ω + R ω) :
    |(∫⁻ ω, F ω ∂P).toReal - (∫⁻ ω, G ω ∂P).toReal| ≤
      (∫⁻ ω, R ω ∂P).toReal := by
  have h1 := lintegral_mono_ae hFG
  have h2 := lintegral_mono_ae hGF
  rw [lintegral_add_left' hGm] at h1
  rw [lintegral_add_left' hFm] at h2
  have hr1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hG, hR⟩) h1
  have hr2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hF, hR⟩) h2
  grind [ENNReal.toReal_add]

include hp in
/-- Adding a nonnegative mass has a first-order inverse-power error controlled by the
retained mass, including the literal ENNReal totalizations. -/
theorem reflected_ennreal_inverse_add_bound {S I : ℝ≥0∞} (hS : S ≠ 0) (hSt : S ≠ ⊤) (hIt : I ≠ ⊤) :
    S ^ (-p) ≤ (S + I) ^ (-p) + ENNReal.ofReal p * I * S ^ (-(p + 1)) := by
  have ht  := ENNReal.add_ne_top.mpr ⟨hSt, hIt⟩
  have hsz : S + I ≠ 0 := ne_zero_of_lt (by positivity)
  apply (ENNReal.toReal_le_toReal (ENNReal.rpow_ne_top_of_ne_zero hS hSt) (ENNReal.add_ne_top.mpr ⟨ENNReal.rpow_ne_top_of_ne_zero hsz ht,
                                                                             ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIt)
                                                                               (ENNReal.rpow_ne_top_of_ne_zero hS hSt)⟩)).mp
  rw [ENNReal.toReal_add (ENNReal.rpow_ne_top_of_ne_zero hsz ht)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIt)
      (ENNReal.rpow_ne_top_of_ne_zero hS hSt)),
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ENNReal.toReal_add hSt hIt, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.toReal_rpow]
  have hh := dual_negative_power_lipschitz (S.toReal + I.toReal) hp (ENNReal.toReal_pos hS hSt) le_rfl (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  rw [show -p - 1 = -(p + 1) by ring,
    show S.toReal - (S.toReal + I.toReal) = -I.toReal by ring,
    abs_neg, abs_of_nonneg ENNReal.toReal_nonneg] at hh
  grind

/-- Independent source copies push forward to the product of their actual marginal laws. -/
theorem dual_independent_copy_map_law {Λ α β : Type*} [MeasurableSpace Λ] [MeasurableSpace α] [MeasurableSpace β] {Q : Measure Λ} [IsProbabilityMeasure Q] [IsProbabilityMeasure P] {F : Λ → α} {G : Ω → β} (hF : AEMeasurable F Q) (hG : AEMeasurable G P) :
    (Q.prod P).map (fun ω  => (F ω.1, G ω.2)) = (Q.map F).prod (P.map G) := by
  have hf : ∀ᵐ ω  ∂Q.prod P, _ :=
    measurePreserving_fst.quasiMeasurePreserving.ae hF.ae_eq_mk
  have hg : ∀ᵐ ω  ∂Q.prod P, _ :=
    measurePreserving_snd.quasiMeasurePreserving.ae hG.ae_eq_mk
  have he : (fun ω  => (F ω.1, G ω.2)) =ᵐ[Q.prod P]
      Prod.map (hF.mk F) (hG.mk G) := by
    filter_upwards [hf, hg] with ω hω hω'
    grind
  rw [Measure.map_congr he, ← Measure.map_prod_map Q P hF.measurable_mk hG.measurable_mk,
    ← Measure.map_congr hF.ae_eq_mk, ← Measure.map_congr hG.ae_eq_mk]

include hp hA

/-- The signed inverse-power increment has its exact first-order majorant. -/
theorem reflected_negative_add_increment_bound {t : ℝ} (ht : 0 ≤ t) :
    |(A+t)^(-p)-A^(-p)| ≤ p*A^(-p-1)*t := by
  rw [show (A+t)^(-p)-A^(-p) = A^(-p)*((1+t/A)^(-p)-1) by
      rw [show A+t = A*(1+t/A) by field_simp, Real.mul_rpow hA.le (by positivity)]
      ring, abs_mul, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (reflected_negative_power_increment hp (by positivity)) (by positivity)).trans_eq (by grind [Real.rpow_sub_one])

/-- A bounded Williams maximum and a cut below the full reflection mass are dominated by
its first moment, with the explicit retained inverse-power factor. -/
theorem reflected_bounded_maximum_increment_bound {b H m J j : ℝ} (hb : 0 ≤ b) (hγ : 0 ≤ γ) (hm : m ≤ H) (hj : 0 ≤ j) (hjJ : j ≤ J) :
    |(A+b*Real.exp (γ*m)*j)^(-p)-A^(-p)| ≤
      p*A^(-p-1)*b*Real.exp (γ*H)*J := (reflected_negative_add_increment_bound hp hA (by positivity)).trans ((mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm hγ)) hb) hjJ hj (by positivity)) (by positivity)).trans_eq (by ring))

omit hp hA

/-- A measurable code for the inward exponential mass on all measure-valued inputs. -/
def reflectedInwardPolarMassCode (γ ν : ℝ)
    (p : BrownianPath × Measure ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, ∫⁻ t, (if 0 < t then ENNReal.ofReal
    (Real.exp (γ * (p.1 (Real.toNNReal t) - ν * t))) else 0)
      ∂(finiteRestrictionOnSet (translationShell n) p.2 : Measure ℝ)

/-- The measurable code agrees with the literal polar integral on every locally finite input. -/
theorem reflected_inwardPolarMassCode_eq {D : BrownianPath} {Z : Measure ℝ} (hfin : ∀ a b , Z (Icc a b) < ⊤) :
    reflectedInwardPolarMassCode γ ν (D,Z) =
      ∫⁻ t,  if 0 < t then ENNReal.ofReal
        (Real.exp (γ * (D (Real.toNNReal t) - ν * t))) else 0  ∂Z := by
  have hshell n  :=
    lt_of_le_of_lt (measure_mono (translationShell_subset_window n)) (hfin ..)
  exact (lintegral_eq_tsum_finiteRestrictionOnSet_translationShell _ hshell).symm

/-- The polar mass is jointly measurable in the continuous Brownian path and lateral measure. -/
theorem reflected_measurable_inwardPolarMassCode :
    Measurable (reflectedInwardPolarMassCode γ ν) := by
  apply Measurable.tsum
  intro n
  exact (measurable_lintegral_finiteMeasure_parameter (Measurable.ite (measurableSet_lt measurable_const measurable_snd)
                                                          (((continuous_eval.measurable.comp (measurable_fst.prodMk
                                                               (continuous_real_toNNReal.measurable.comp measurable_snd))).sub (measurable_snd.const_mul ν)).const_mul γ).exp.ennreal_ofReal  measurable_const)).comp
    (measurable_fst.prodMk
      ((measurable_finiteRestrictionOnSet (measurableSet_translationShell n)).comp measurable_snd))

end DOZZ.Proofs
