module

public import DOZZ.Correlations.Continuity.MomentLimit
public import DOZZ.Correlations.Residue.ChartMass
public import DOZZ.Correlations.Symmetry.InversionSwap
public import DOZZ.GMC.Construction.CircleAverageJointVersion
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Correlations.Tails.ExponentialParameterTest
public import DOZZ.GMC.SharpMoments.LimitWeightedFatou
public import DOZZ.GMC.WeightedCutoff.ReferenceUniform
public import DOZZ.GMC.Moments.ExactScaleBallMass
import DOZZ.Correlations.Tails.MultiplierVariation
public import DOZZ.Correlations.Tails.PinWickBound
public import DOZZ.GFFStructure.HarmonicMoments
public import DOZZ.Correlations.Tails.WilliamsAuxiliaryLaw
public import DOZZ.GMC.SharpMoments.CoulombCutoffDefs
public import DOZZ.Correlations.Symmetry.SymmetricExtended
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Correlations.Tails.TranslatedField

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ}
  (z : ℂ) (γ : ℝ) (hc : IsCircleAverage P X Xc) (hγ : 0 < γ) {K : Set ℂ} (hX : IsEquatorGFF P X)
  (hγ2 : γ < 2) {d : ℝ} (hK : IsCompact K) {s : ℝ} (ρ : ℝ) {b R : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s)
  (hb : 0 ≤ b) (hR : 0 < R)

include hX

/-- The source frame has three finite roots and the fourth charge at infinity. -/
theorem fourPointMoment_jointly_continuous_parameters (M : ℝ → Ω → Measure ℂ) (hz : z ≠ 0 ∧ z ≠ 1) {K : Set (ℝ × (Fin 4 → ℝ))} (hK : IsCompact K) (hKdom : ∀ q ∈ K, 0 < q.1 ∧ q.1 < 2 ∧ ExtendedSeibergN q.1 q.2) (hM : ∀ q ∈ K, IsGMCOf P X q.1 (M q.1)) :
    ContinuousOn (fun q  =>
      (∫⁻ ω, ENNReal.rpow
        (coulombMass q.1 (M q.1 ω) ![q.2 0, q.2 1, q.2 2] ![z, 0, 1] (q.2 3))
        (-nPointSExp q.1 q.2) ∂P).toReal) K := by
  classical
  obtain ⟨Mfam, hMf, hMeq⟩ := extendGMCFamily_on_compact hX hM
  obtain ⟨Xc, hXc⟩ := exists_equatorGFF_circle_average_witness hX
  let J (q : ℝ × (Fin 4 → ℝ)) := (q.1, (![z, 0, 1], ![q.2 0, q.2 1, q.2 2], q.2 3))
  have hJ : Continuous J := by fun_prop
  have hp q : continuityCoulombPower (J q) = -nPointSExp q.1 q.2 := by
    simp [continuityCoulombPower, J, nPointSExp, Fin.sum_univ_three, Fin.sum_univ_four]
    ring
  have hz' : Function.Injective  ![z, 0, 1]  := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hm := (continuity_coulomb_moment_on_compact hX hXc (hK.image hJ) hMf (by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨hγ, hγ2, hα, hbulk, hroot⟩ := hKdom q hq
      refine ⟨hγ, hγ2, hz', ?_, hα 3, ?_, ?_, ?_⟩
      · intro k
        fin_cases k
        · exact hα 0
        · exact hα 1
        · exact hα 2
      · grind
      · intro k
        rw [hp]
        fin_cases k
        · exact hroot 0
        · exact hroot 1
        · exact hroot 2
      grind)).comp hJ.continuousOn (mapsTo_image ..)
  apply hm.congr
  intro q hq
  simp [J, hp, hMeq q hq]

include hγ hγ2 hK hb hR in
theorem annular_remainder_moment_uniform {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) (A : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hRbulk : R < 4/γ^2) :
    ∃ C , C < ⊤ ∧ ∀ z ∈ K, ∀ α r ,
      0 ≤ α → α ≤ A → 0 < r → r ≤ R →
      ∀ F : ℂ → ℝ, (∀ x, 0 ≤ F x ∧ F x ≤ b) →
       ∫⁻ ω, (∫⁻ x in Metric.ball z 1 \ Metric.ball z ρ,
        ENNReal.ofReal (F x)* ENNReal.ofReal ‖x-z‖ ^(-γ*α) ∂M ω)^r ∂P  ≤ C := by
  let  := hX.1
  obtain ⟨D,_,hbound⟩ := equatorGFF_GMC_ball_moment_bound hX hγ hγ2 hM hRbulk hK
  let k := ENNReal.ofReal (1+b*ρ^(-γ*A))
  refine ⟨k^R*(1+ENNReal.ofReal D),ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hR.le ENNReal.ofReal_ne_top) (by simp),?_⟩
  intro z hzk α r hα hαA hr hrR F hF
  have hpoint ω :  ∫⁻ x in Metric.ball z 1 \ Metric.ball z ρ,
      ENNReal.ofReal (F x)* ENNReal.ofReal ‖x-z‖ ^(-γ*α) ∂M ω  ≤
      k*M ω (Metric.ball z 1) := by
    calc _ ≤ ∫⁻ x in Metric.ball z 1 \ Metric.ball z ρ, k ∂M ω := by
          apply setLIntegral_mono' (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet)
          intro x hx
          exact (mul_le_mul' (ENNReal.ofReal_le_ofReal (hF x).2)
                  (show  ENNReal.ofReal _ ^(-γ*α) ≤ ENNReal.ofReal (ρ^(-γ*A)) by
              have hx :=  by simpa only [Metric.mem_ball,dist_eq_norm,not_lt] using hx.2 
              rw [ENNReal.ofReal_rpow_of_pos (hρ.trans_le hx)]
              apply ENNReal.ofReal_le_ofReal
              exact (Real.rpow_le_rpow_of_nonpos hρ hx (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) hα)).trans (Real.rpow_le_rpow_of_exponent_ge hρ  hρ1 
            (by nlinarith)))).trans (by
                  rw [← ENNReal.ofReal_mul hb]
                  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one))
      _ ≤ _ := by
          rw [lintegral_const,Measure.restrict_apply_univ]
          grind [mul_le_mul', measure_mono]
  exact (lintegral_mono fun ω => ENNReal.rpow_le_rpow (hpoint ω) hr.le).trans (Eq.trans_le (by
simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le]
exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr.le ENNReal.ofReal_ne_top)) (mul_le_mul'
(ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.mpr (by
                    bound)) hrR) (by
      have hbig := (hbound z hzk 1 zero_lt_one le_rfl).2
      simp only [Real.rpow_eq_pow,Real.one_rpow,mul_one,gmcMassMoment,ENNReal.rpow_eq_pow] at hbig
      exact (lintegral_rpow_le_measure_add_larger_order (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM
                                                    _ Metric.isOpen_ball.measurableSet) hr.le hrR).trans (by bound))))

omit hX

include hd hs

theorem complete_envelope_gaussian_bound (N Nbar : ℝ) {a : ℝ} (hz : 2 ≤ ‖z‖) (ha : |γ|/(2*Real.log ‖z‖) ≤ a) :
    Real.exp (γ*Nbar-γ^2*Real.log ‖z‖) *
      ((d+s*(pinCorrectionEnvelope z γ N Nbar+4))*
        Real.exp (pinCorrectionEnvelope z γ N Nbar+4)) ≤
       (d+5*s)*Real.exp (2*γ^2+4) *
        Real.exp ((|γ|+2*a)*(|Nbar|+|N|)) := by
  have hln : 0 ≤ Real.log ‖z‖ := Real.log_nonneg (by linarith)
  have hD0 : 0 ≤ pinCorrectionEnvelope z γ N Nbar := by
    unfold pinCorrectionEnvelope
    positivity
  have hD : pinCorrectionEnvelope z γ N Nbar ≤ a * (|Nbar| + |N|) + γ ^ 2 := by
      apply add_le_add _ le_rfl
      exact (mul_le_mul_of_nonneg_left (abs_sub ..)
        (by positivity)).trans
        (mul_le_mul_of_nonneg_right ha (by positivity))
  have hg : γ*Nbar ≤ |γ| *|Nbar| := by simpa using le_abs_self (γ*Nbar)
  have hn := mul_nonneg (abs_nonneg γ) (abs_nonneg N)
  have hsub := mul_nonneg (sq_nonneg γ) hln
  calc
    _ ≤  (d+5*s)*Real.exp 4 *
        Real.exp (γ*Nbar-γ^2*Real.log ‖z‖+2*pinCorrectionEnvelope z γ N Nbar) := (mul_le_mul_of_nonneg_left (polynomial_pin_envelope_le hD0 hd hs) (Real.exp_nonneg _)).trans_eq (by
          rw [Real.exp_add]
          ring)
    _ ≤  (d+5*s)*Real.exp 4 *Real.exp (2*γ^2+(|γ|+2*a)*(|Nbar|+|N|)) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      linarith
    _ = _ := by
      simp_rw [Real.exp_add]
      ring

include hK hR

theorem complete_envelope_moment_uniform_compact [IsProbabilityMeasure P] (hz : ∀ z ∈ K, 2 ≤ ‖z‖) :
    ∃ C , C < ⊤ ∧ ∀ z ∈ K, ∀ N Nbar ,
      HasGaussianLaw N P → HasGaussianLaw Nbar P →
       ∫ ω, N ω ∂P  = 0 →  ∫ ω, Nbar ω ∂P  = 0 →
      variance N P = 2*Real.log ‖z‖ → variance Nbar P = 2*Real.log ‖z‖ →
      ∀ r , 0 < r → r ≤ R →
         ∫⁻ ω, ENNReal.ofReal (Real.exp (γ*Nbar ω-γ^2*Real.log ‖z‖) *
          ((d+s*(pinCorrectionEnvelope z γ (N ω) (Nbar ω)+4))*
            Real.exp (pinCorrectionEnvelope z γ (N ω) (Nbar ω)+4))) ^ r ∂P  ≤ C := by
  obtain ⟨v,a,hv,ha,hpar⟩ :=  show ∃ v a , 0 ≤ v ∧ 0 ≤ a ∧ ∀ z ∈ K, 2 * Real.log ‖z‖ ≤ v ∧ |γ| / (2 * Real.log ‖z‖) ≤ a by
      rcases K.eq_empty_or_nonempty with he | hn
      · grind
      obtain ⟨zmax, hzmax, hmax⟩ := hK.exists_isMaxOn hn continuous_norm.continuousOn
      refine ⟨2 * Real.log _, |γ| / (2 * Real.log 2),
        (offCenter_pin_variance_pos zmax (hz zmax hzmax)).le,
        by positivity, ?_⟩
      intro z hzk
      have hlog2  := Real.log_le_log (by norm_num) (hz z hzk)
      have hlogmax  :=
        Real.log_le_log (by linarith [hz z hzk]) (hmax hzk)
      exact ⟨by linarith, div_le_div_of_nonneg_left (abs_nonneg γ)
        (by positivity) (by linarith)⟩ 
  let L := (d+5*s)*Real.exp (2*γ^2+4)
  have hL : 0 ≤ L := by positivity
  let k := |γ|+2*a
  let C := 1+ ENNReal.ofReal L ^R* ENNReal.ofReal (2*(Real.exp (v*(2*(R*k))^2/2)+Real.exp (v*(2*(R*k))^2/2))) 
  refine ⟨C,ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hR.le ENNReal.ofReal_ne_top)
ENNReal.ofReal_lt_top⟩,?_⟩
  intro z hzk N Nb hN hNb hmN hmNb hvN hvNb r hr hrR
  let E ω := ENNReal.ofReal (Real.exp (γ*Nb ω-γ^2*Real.log ‖z‖) *
((d+s*(pinCorrectionEnvelope z γ (N ω) (Nb ω)+4))*
Real.exp (pinCorrectionEnvelope z γ (N ω) (Nb ω)+4)))
  have hpoint ω : E ω^R ≤  ENNReal.ofReal L ^R*
      (ENNReal.ofReal (Real.exp ( R*k *|Nb ω|))*ENNReal.ofReal (Real.exp ( R*k *|N ω|))) := by
    have h := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
      (complete_envelope_gaussian_bound z γ hd hs (N ω) (Nb ω) (hz z hzk) (hpar z hzk).2)) hR.le
    rw [ENNReal.ofReal_mul hL, ENNReal.mul_rpow_of_nonneg _ _ hR.le,
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul] at h
    have he :  (|γ|+2*a)*(|Nb ω|+|N ω|) *R =  R*k *|Nb ω|+ R*k *|N ω| := by ring
    grind [Real.exp_add, ENNReal.ofReal_mul, Real.exp_nonneg]
  calc
    _ ≤ 1+∫⁻ ω, E ω^R ∂P := (lintegral_mono fun ω =>
weightedGrid_ennreal_rpow_le_one_add_rpow (E ω) hr hrR).trans_eq (by simp)
    _ ≤ C := LE.le.trans (by
          apply add_le_add le_rfl
          exact (lintegral_mono hpoint).trans_eq (lintegral_const_mul' _ _
         (ENNReal.rpow_lt_top_of_nonneg hR.le ENNReal.ofReal_ne_top).ne)) (add_le_add le_rfl (mul_le_mul' le_rfl (gaussian_product_lintegral_exp_abs_le   (R*k) hNb hN hmNb hmN (by grind) (by grind))))

omit hd hs

include hX hb hc

theorem actual_prefactor_moment_uniform (hz : ∀ z ∈ K, 2 ≤ ‖z‖) :
    ∃ C , C < ⊤ ∧ ∀ z ∈ K, ∀ f , 0 ≤ f → f ≤ b →
      ∀ r , 0 < r → r ≤ R →
         ∫⁻ ω, ENNReal.ofReal (f*‖z‖^(-4 : ℝ)*
          Real.exp (γ*Xc ω z 0-γ^2*Real.log ‖z‖))^r ∂P  ≤ C := by
  let  := hX.1
  obtain ⟨C,hC,hbound⟩ := complete_envelope_moment_uniform_compact (P := P) γ hK hb le_rfl hR hz
  refine ⟨C,hC,?_⟩
  intro z hzk f hf hfb r hr hrR
  have hN := offCenter_pin_law hX hc (hz z hzk)
  have hm :  ∫ ω, Xc ω z 0 ∂P  = 0 := by
    simpa using hN.integral_eq
  have hv : variance (fun ω => Xc ω z 0) P = 2*Real.log ‖z‖ := by
    simpa only [variance_id_gaussianReal,
      Real.coe_toNNReal _ (offCenter_pin_variance_pos z (hz z hzk)).le] using hN.variance_eq
  apply le_trans (lintegral_mono fun ω => ?_) (hbound z hzk _ _ hN.hasGaussianLaw hN.hasGaussianLaw hm hm hv hv r hr hrR)
  apply ENNReal.rpow_le_rpow _ hr.le
  apply ENNReal.ofReal_le_ofReal
  simp only [zero_mul,add_zero,show pinCorrectionEnvelope z γ (Xc ω z 0) (Xc ω z 0) = γ^2 by
      unfold pinCorrectionEnvelope
      simp]
  exact (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hf (Real.rpow_le_one_of_one_le_of_nonpos (by grind) (by norm_num))).trans hfb) (Real.exp_nonneg _)).trans ((mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hb (Real.one_le_exp_iff.mpr (by positivity))) (Real.exp_nonneg _)).trans_eq (mul_comm ..))

omit hK hb hR

include hγ hγ2

theorem prefactored_annular_remainder_aemeasurable (f α : ℝ) {N : Ω → Measure ℂ} (hN : IsGMCOf P (translatedField X Xc z) γ N) :
    AEMeasurable (fun q  =>
      ENNReal.ofReal (f*‖z‖^(-4 : ℝ)*Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖))*
        ∫⁻ x in Metric.ball 0 1 \ Metric.ball 0 ρ,
          (ENNReal.ofReal ‖x‖)^(-γ*α) ∂N q.1) (P.prod P) := by
  let  := hX.1
  have hd : MeasurableSet (Metric.ball (0 : ℂ) 1 \ Metric.ball (0 : ℂ) ρ) :=
    Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
  exact (((((((hc.1 0).comp (measurable_id.prodMk measurable_const)).comp measurable_snd).const_mul γ).sub_const _).exp).const_mul
_).ennreal_ofReal.aemeasurable.mul ((show AEMeasurable _ P by simpa only [lintegral_indicator hd,Function.comp_def] using  (Measure.measurable_lintegral ((show Measurable  fun x  =>  ENNReal.ofReal ‖x‖ ^(-γ*α)  by fun_prop).indicator hd)).comp_aemeasurable
                                                                                                 (equatorGFF_GMC_aemeasurable (translated_field_isEquatorGFF hX hc z) hγ hγ2 hN) ).comp_quasiMeasurePreserving
    (measurePreserving_fst  ).quasiMeasurePreserving)

end DOZZ.Proofs
