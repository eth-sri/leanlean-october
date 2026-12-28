module

public import DOZZ.GMC.Moments.WeightedCutoffPositiveSubunit
import DOZZ.GMC.Annulus.CutoffScale
import DOZZ.GMC.Moments.CutoffBallScale
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.GMC.Moments.WeightedCutoffSubunit
public import DOZZ.Statements.Complex.RealUpperTail
import Mathlib.MeasureTheory.Measure.GiryMonad
public import DOZZ.GMC.Moments.WeightedDyadic
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.GMC.WeightedCutoff.ReferenceUniform
public import DOZZ.GMC.WeightedCutoff.RootUniform
public import DOZZ.GMC.Construction.RootedMeasureKernel
import DOZZ.GMC.Annulus.PositiveBase
import DOZZ.GMC.Construction.GMCRootedIdentity
public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import DOZZ.GMC.WeightedCutoff.OrderCap
public import DOZZ.GMC.FieldChaosConstantTrickConcave

public section

open MeasureTheory ProbabilityTheory
open scoped Distributions ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  {Xc : Ω → ℂ → ℝ → ℝ} {γ : ℝ} (hXc : IsCircleAverage P X Xc) {α : ℝ} {Γ : Set ℝ} (hγ : 0 < γ)
  (hΓ : IsCompact Γ) {p : ℝ} (hΓ2 : Γ ⊆ Set.Ioo (0 : ℝ) 2) {T : Set (ℝ × ℝ)} (hT : IsCompact T)

include hX hXc hγ in
/-- Explicit scale constant in the nonsingular sector, for use in compact parameter families. -/
theorem cutoffWeightedGmcBallMoment_nonpos_subunit_scale_formula (hγ2 : γ < 2) (hα : α ≤ 0) {z : ℂ} {R δ : ℝ} (hR : 0 < R) (hR1 : R ≤ 1 / 2) (hδ : 0 < δ) (hδR : δ ≤ R) (hchart : ‖z‖ + 2 * R ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1) :
     ∫⁻ ω, ENNReal.rpow
      (cutoffWeightedGmcBallMass P Xc γ α z R δ ω) p ∂P  ≤
        ENNReal.ofReal (2 ^ weightedCutoffMomentScaleExponent γ α p) *
          (1 + gmcReferenceMeasure (Metric.ball 0 (1 / 2))) *
          ENNReal.ofReal (R ^ weightedCutoffMomentScaleExponent γ α p) := by
  let ξ  := 2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2
  let η  := weightedCutoffMomentScaleExponent γ α p
  let base  := 1 + gmcReferenceMeasure (Metric.ball 0 (1 / 2))
  let s  := 2 * R
  have hη : -γ * α * p + ξ = η := by
    grind [weightedCutoffMomentScaleExponent, Q]
  have hsub :  ∫⁻ ω, ENNReal.rpow (cutoffWeightedGmcBallMass P Xc γ α z R δ ω) p ∂P  ≤ ENNReal.rpow (ENNReal.ofReal ((2 * R) ^ (-γ * α))) p * (ENNReal.ofReal ((2 * R) ^ (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2)) * (1 + gmcReferenceMeasure (Metric.ball 0 (1 / 2)))) := by
      let c  := ENNReal.ofReal ((2 * R) ^ (-γ * α))
      have hscale := regularizedGMC_openBall_subunit_scale_bound hX hXc γ z hR hR1 hδ hδR hchart hp.le hp1
      calc
        _ ≤ ENNReal.rpow c p * ∫⁻ ω, ENNReal.rpow
            (regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z R)) p ∂P := LE.le.trans_eq (by
              apply lintegral_mono
              intro ω
              exact ENNReal.rpow_le_rpow
                (cutoffWeightedGmcBallMass_le_outer_scale z hγ hα hδ hδR) hp.le) (Eq.trans (by
              apply lintegral_congr
              intro ω
              exact ENNReal.mul_rpow_of_nonneg _ _ hp.le) (lintegral_const_mul'' _ (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
                                                                                (regularizedGMC_mass_aemeasurable γ (Real.log (1 / δ)) hX hXc Metric.isOpen_ball.measurableSet))))
        _ ≤ ENNReal.rpow c p * (ENNReal.ofReal ((2 * R) ^
              (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2)) *
              (1 + gmcReferenceMeasure (Metric.ball 0 (1 / 2)))) := by
          gcongr
        _ = _ := by rfl
  have hpowProd : s ^ (-γ * α * p) * s ^ ξ = s ^ η := by
    grind [Real.rpow_add]
  calc
    _ ≤ ENNReal.rpow (ENNReal.ofReal (s ^ (-γ * α))) p *
        (ENNReal.ofReal (s ^ ξ) * base) := by
      assumption
    _ = ENNReal.ofReal (s ^ η) * base := by
      rw [show ENNReal.rpow .. =
      ENNReal.ofReal _ by
          calc
            _ = ENNReal.rpow (ENNReal.rpow (ENNReal.ofReal s) ..) p := by
              rw [← ennreal_ofReal_rpow_of_pos (by positivity)]
            _ = _ := (ENNReal.rpow_mul ..).symm.trans (ennreal_ofReal_rpow_of_pos (by positivity))]
      calc
        _ =  ENNReal.ofReal (s ^ (-γ * α * p)) * ENNReal.ofReal (s ^ ξ)  * base := by
          ac_rfl
        _ = ENNReal.ofReal (s ^ (-γ * α * p) * s ^ ξ) * base := by
          grind [ENNReal.ofReal_mul, Real.rpow_nonneg]
        _ = _ := by grind
    _ = ENNReal.ofReal (2 ^ η) * base * ENNReal.ofReal (R ^ η) := by
      rw [show s ^ η = (2 : ℝ) ^ η * R ^ η by grind [Real.mul_rpow]]
      calc
        _ =  ENNReal.ofReal ((2 : ℝ) ^ η) * ENNReal.ofReal (R ^ η)  * base := by
          grind [ENNReal.ofReal_mul, Real.rpow_nonneg]
        _ = _ := by ac_rfl
    _ = _ := by rfl

theorem compact_real_nonneg_upper_bound {ι : Type*} [TopologicalSpace ι]
    {T : Set ι} (hT : IsCompact T) (f : ι → ℝ) (hf : ContinuousOn f T) :
    ∃ A , 0 ≤ A ∧ ∀ t ∈ T, f t ≤ A := by
  rcases T.eq_empty_or_nonempty with hEmpty | hNonempty
  · refine ⟨0, le_rfl, ?_⟩
    grind
  · obtain ⟨t, ht, hmax⟩ := hT.exists_isMaxOn hNonempty hf
    refine ⟨max 0 (f t), by positivity, ?_⟩
    bound

include hX hXc hγ

theorem cutoffWeightedGmcBallMoment_positive_scale_of_root_bound_ge_one (hα : 0 < α) (hp : 1 ≤ p) (hpRange : p < min (4 / γ ^ 2) (2 / γ * (Q γ - α))) {ε : ℝ} (hε : 0 < ε) (hεbeta : ε ≤ weightedCutoffMomentScaleExponent γ α p / p) {A : ℝ≥0∞} (hA : A < ⊤) (hballRoot : ∀ z R δ,
      0 < R → R ≤ 1 / 2 → 0 < δ → δ ≤ R → ‖z‖ + 2 * R ≤ 1 →
        (∫⁻ ω, ENNReal.rpow
        (regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z R)) p ∂P) ^
          (1 / p) ≤ A * ENNReal.ofReal ((R / (1 / 8)) ^
            ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p))  ∧
         ∫⁻ ω, ENNReal.rpow
          (regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z R)) p ∂P  < ⊤ ) :
    cutoffWeightedPositiveScaleRootBoundConstant A γ p ε ^ p < ⊤ ∧
      ∀ z , ∀ R ,
      0 < R → R ≤ 1 / 2 → ‖z‖ + 2 * R ≤ 1 →
      ∀ δ , 0 < δ → δ ≤ R →
       ∫⁻ ω, ENNReal.rpow
        (cutoffWeightedGmcBallMass P Xc γ α z R δ ω) p ∂P  ≤
        cutoffWeightedPositiveScaleRootBoundConstant A γ p ε ^ p * ENNReal.ofReal
          (R ^ weightedCutoffMomentScaleExponent γ α p) := by
  classical
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let xi  := 2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2
  let beta  := weightedCutoffMomentScaleExponent γ α p / p
  have hbeta : 0 < beta := div_pos (weightedGmcMomentExponent_pos_of_sharp_range _ hγ hp0 hpRange) hp0
  let halfRatioReal  := (1 / 2 : ℝ) ^ beta
  let halfRatio  := ENNReal.ofReal halfRatioReal
  let halfRatio0Real  := (1 / 2 : ℝ) ^ ε
  let halfRatio0  := ENNReal.ofReal halfRatio0Real
  let coreCoefReal  :=  (1 / 8 : ℝ)⁻¹  ^ (xi / p)
  let shellCoefReal  := (2 / (1 / 8 : ℝ)) ^ (xi / p)
  have hhalfRatioLt : halfRatioReal < 1 := by
    apply Real.rpow_lt_one <;> grind
  have hhalfRatio  :=
    ENNReal.ofReal_lt_one.mpr (by assumption)
  have hhalfRatio0Lt : halfRatio0Real < 1 := by
    apply Real.rpow_lt_one <;> grind
  have hhalfRatio0  :=
    ENNReal.ofReal_lt_one.mpr (by assumption)
  have hratioReal : halfRatioReal ≤ halfRatio0Real := by
    bound
  have hratio  := ENNReal.ofReal_le_ofReal hratioReal
  have hden : 1 - halfRatio0 ≠ 0 := fun h => (not_le_of_gt hhalfRatio0) (tsub_eq_zero_iff_le.mp h)
  have hgeomTop : (1 - halfRatio0)⁻¹ < ⊤ :=
    lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hden)
  have hhalfRatio0Top : halfRatio0 < ⊤ := ENNReal.ofReal_lt_top
  have hcoreCoefPos : 0 < coreCoefReal := by
    positivity
  have hcoreCoefTop : ENNReal.ofReal coreCoefReal < ⊤ := ENNReal.ofReal_lt_top
  have hshellCoefPos : 0 < shellCoefReal := by
    positivity
  have hshellCoefTop : ENNReal.ofReal shellCoefReal < ⊤ := ENNReal.ofReal_lt_top
  let D  := ENNReal.ofReal coreCoefReal +
    ENNReal.ofReal shellCoefReal * halfRatio0 * (1 - halfRatio0)⁻¹
  let K  := A * D
  have hD : D < ⊤ := ENNReal.add_lt_top.mpr ⟨hcoreCoefTop,
                 ENNReal.mul_lt_top (ENNReal.mul_lt_top hshellCoefTop hhalfRatio0Top) hgeomTop⟩
  have hK : K < ⊤ := by
    exact ENNReal.mul_lt_top hA hD
  have hKeq : K = cutoffWeightedPositiveScaleRootBoundConstant A γ p ε := by
    rfl
  refine ⟨?_, ?_⟩
  · grind [ENNReal.rpow_ne_top_of_nonneg, hK.ne]
  · intro z R hR hRsmall hchart δ hδ hδR
    obtain ⟨N, hNlo, hNhi⟩ : ∃ N ,
        cutoffDyadicBallRadius R (N + 1) ≤ δ ∧ δ ≤ cutoffDyadicBallRadius R N := by
      by_cases hδeq : δ = R
      · refine ⟨0, ?_, ?_⟩
        · grind [cutoffDyadicBallRadius]
        simp [hδeq, cutoffDyadicBallRadius]
      · have hδlt  := lt_of_le_of_ne hδR hδeq
        obtain ⟨N, hlow, hhigh⟩ := exists_dyadic_shell_index hδ hδlt
        exact ⟨N, hlow, hhigh.le⟩
    have hδchart : ‖z‖ + 2 * δ ≤ 1 := by linarith only [hchart, hδR]
    have hcoreBase := hballRoot z δ δ hδ (by linarith) hδ le_rfl hδchart
    let coreMass : Ω → ℝ≥0∞ := fun ω =>
      regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z δ)
    let coreCoeff  := ENNReal.ofReal (δ ^ (-γ * α))
    have hcoreId : δ ^ (-γ * α) * (δ / (1 / 8)) ^ (xi / p) =
        coreCoefReal * δ ^ beta := by
      grind [Real.mul_rpow, Real.rpow_add, weighted_cutoff_rpow_exponent_relation] 
    have hcoreMassMeas  := regularizedGMC_mass_aemeasurable (P := P) (X := X) (Xc := Xc) (A := Metric.ball z δ) γ (Real.log (1 / δ)) hX hXc Metric.isOpen_ball.measurableSet
    have hcoreRoot :
        (∫⁻ ω, (coreCoeff * coreMass ω) ^ p ∂P) ^ (1 / p) ≤
          A * ENNReal.ofReal coreCoefReal * ENNReal.ofReal (R ^ beta) := by
      have hrootEq := ennreal_lintegral_rpow_const_mul_root_eq (p := p) (c := coreCoeff) (f := coreMass) hp0 ENNReal.ofReal_lt_top hcoreMassMeas hcoreBase.2
      have hrealBound :
          δ ^ (-γ * α) * (δ / (1 / 8)) ^ (xi / p) ≤
            coreCoefReal * R ^ beta := by
        grind [Real.rpow_le_rpow, mul_le_mul_of_nonneg_left]
      have hrealNonneg : 0 ≤ δ ^ (-γ * α) := Real.rpow_nonneg hδ.le _
      have hcoeffBound :
          ENNReal.ofReal (δ ^ (-γ * α)) *
            ENNReal.ofReal ((δ / (1 / 8)) ^ (xi / p)) ≤
              ENNReal.ofReal (coreCoefReal * R ^ beta) := by
        rw [← ENNReal.ofReal_mul hrealNonneg]
        exact ENNReal.ofReal_le_ofReal hrealBound
      calc
        _ ≤ coreCoeff * (A * ENNReal.ofReal ((δ / (1 / 8)) ^ (xi / p))) := hrootEq.trans_le (mul_le_mul_of_nonneg_left hcoreBase.1 (by positivity))
        _ = A * (coreCoeff * ENNReal.ofReal
            ((δ / (1 / 8)) ^ (xi / p))) := by ac_rfl
        _ ≤ A * ENNReal.ofReal coreCoefReal * ENNReal.ofReal (R ^ beta) := (mul_le_mul_of_nonneg_left hcoeffBound (by positivity)).trans_eq (by
              rw [ENNReal.ofReal_mul (le_of_lt hcoreCoefPos)]
              ac_rfl)
    let shellMass n ω  :=
      regularizedGMC P Xc γ (Real.log (1 / δ)) ω
        (Metric.ball z (cutoffDyadicBallRadius R n))
    let shellCoeff n  := cutoffDyadicBallWeight γ α R N n
    have hshellRoot n (hn : n ∈ Finset.range (N + 1)) :
        (∫⁻ ω, (shellCoeff n * shellMass n ω) ^ p ∂P) ^ (1 / p) ≤
          A * ENNReal.ofReal shellCoefReal * ENNReal.ofReal (R ^ beta) *
            halfRatio ^ (n + 1) := by
      have hnle : n ≤ N := by
        have hnlt  := Finset.mem_range.mp hn
        omega
      have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ N :=
        pow_le_pow_right₀ (by norm_num) hnle
      have hradN : cutoffDyadicBallRadius R N ≤ cutoffDyadicBallRadius R n := div_le_div_of_nonneg_left hR.le (by positivity) hpow
      have hδn  := hNhi.trans hradN
      have hRn : cutoffDyadicBallRadius R n ≤ R := by
        apply (div_le_iff₀ (by positivity)).2
        grind [one_le_pow₀, le_mul_of_one_le_right]
      have hchartn : ‖z‖ + 2 * cutoffDyadicBallRadius R n ≤ 1 := by
        linarith only [hchart, hRn]
      have hρpos : 0 < cutoffDyadicBallRadius R n := by
        dsimp [cutoffDyadicBallRadius]
        positivity
      have hmassBase := hballRoot z (cutoffDyadicBallRadius R n) δ
        hρpos (hRn.trans hRsmall) hδ hδn hchartn
      have hmassMeas : AEMeasurable (shellMass n) P := regularizedGMC_mass_aemeasurable (P := P) (X := X) (Xc := Xc) (A := Metric.ball z (cutoffDyadicBallRadius R n)) γ (Real.log (1 / δ)) hX hXc Metric.isOpen_ball.measurableSet
      have hρnext : 0 < cutoffDyadicBallRadius R (n + 1) := by
        dsimp [cutoffDyadicBallRadius]
        positivity
      have hcoeffR : cutoffDyadicBallRadius R (n + 1) ^ (-γ * α) > 0 :=
        Real.rpow_pos_of_pos hρnext _
      have hcoeff : shellCoeff n = ENNReal.ofReal
          (cutoffDyadicBallRadius R (n + 1) ^ (-γ * α)) := by
        grind [cutoffDyadicBallWeight]
      rw [hcoeff]
      have hrootEq := ennreal_lintegral_rpow_const_mul_root_eq (p := p) (c := ENNReal.ofReal (cutoffDyadicBallRadius R (n + 1) ^ (-γ * α))) (f := shellMass n) hp0 ENNReal.ofReal_lt_top hmassMeas hmassBase.2
      have hrealEq := weighted_cutoff_shell_rpow_identity (p := p) (R := R) n α γ hγ hp0 hR
      have hrealSplit :
          ENNReal.ofReal
            ((2 / (1 / 8)) ^ (xi / p) * R ^ beta *
              ((1 / 2) ^ beta) ^ (n + 1)) =
            ENNReal.ofReal shellCoefReal * ENNReal.ofReal (R ^ beta) *
              halfRatio ^ (n + 1) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by positivity)]
      have hrealNonneg : 0 ≤ cutoffDyadicBallRadius R (n + 1) ^ (-γ * α) :=
        Real.rpow_nonneg hρnext.le _
      have hrealForm :
          ENNReal.ofReal (cutoffDyadicBallRadius R (n + 1) ^ (-γ * α)) *
            ENNReal.ofReal ((cutoffDyadicBallRadius R n / (1 / 8)) ^ (xi / p)) =
          ENNReal.ofReal shellCoefReal * ENNReal.ofReal (R ^ beta) *
            halfRatio ^ (n + 1) := by
        grind [ENNReal.ofReal_mul]
      calc
        _ ≤ ENNReal.ofReal
            (cutoffDyadicBallRadius R (n + 1) ^ (-γ * α)) *
              (A * ENNReal.ofReal
                ((cutoffDyadicBallRadius R n / (1 / 8)) ^ (xi / p))) := hrootEq.trans_le (mul_le_mul_of_nonneg_left hmassBase.1 (by positivity))
        _ = A * (ENNReal.ofReal
              (cutoffDyadicBallRadius R (n + 1) ^ (-γ * α)) *
                ENNReal.ofReal
                  ((cutoffDyadicBallRadius R n / (1 / 8)) ^ (xi / p))) := by ac_rfl
        _ = A * (ENNReal.ofReal shellCoefReal * ENNReal.ofReal (R ^ beta) *
              halfRatio ^ (n + 1)) := by rw [hrealForm]
        _ = _ := by ac_rfl
    have hshellSumActual :
         ∑ n ∈ Finset.range (N + 1),
          (∫⁻ ω, (shellCoeff n * shellMass n ω) ^ p ∂P) ^ (1 / p)  ≤
          A * ENNReal.ofReal shellCoefReal * ENNReal.ofReal (R ^ beta) *
            (halfRatio * (1 - halfRatio)⁻¹) := (LE.le.trans (by
                                   apply Finset.sum_le_sum
                                   intro n hn
                                   exact hshellRoot n hn) (ENNReal.sum_le_tsum _)).trans_eq (by
                                                 calc
                                                   _ = ∑' n ,
                                                        A * ENNReal.ofReal shellCoefReal * ENNReal.ofReal (R ^ beta) * halfRatio  *
                                                         halfRatio ^ n := by
                                                     apply tsum_congr
                                                     intro n
                                                     rw [pow_succ]
                                                     ac_rfl
                                                   _ = _ := ENNReal.tsum_mul_left.trans (by rw [ENNReal.tsum_geometric]; ac_rfl))
    have hgeomCompare : halfRatio * (1 - halfRatio)⁻¹ ≤
        halfRatio0 * (1 - halfRatio0)⁻¹ := by
      have hdenom  :=
        tsub_le_tsub_left hratio 1
      have hinv : (1 - halfRatio)⁻¹ ≤ (1 - halfRatio0)⁻¹ := by
        apply ENNReal.inv_le_inv'
        exact hdenom
      exact (mul_le_mul_of_nonneg_right hratio (by positivity)).trans (mul_le_mul_of_nonneg_left hinv (by positivity))
    have hshellSum  := hshellSumActual.trans
                                             (mul_le_mul_of_nonneg_left hgeomCompare (by positivity))
    have hdecomp := cutoffWeightedGmcBallMoment_positive_lp_shell_bound (P := P) (X := X) (Xc := Xc) (R := R) (δ := δ) (p := p) (N := N) α γ hX hXc hγ hR hα z hδ hNlo hp
    have hrightPow : (K * ENNReal.ofReal (R ^ beta)) ^ p =
        K ^ p * ENNReal.ofReal (R ^ weightedCutoffMomentScaleExponent γ α p) := by
      rw [ENNReal.mul_rpow_of_ne_top hK.ne ENNReal.ofReal_ne_top, ENNReal.ofReal_rpow_of_pos
(p := p) (by positivity), show (R ^ beta) ^ p =
          R ^ weightedCutoffMomentScaleExponent γ α p by
          simp [← Real.rpow_mul hR.le, beta, ne_of_gt hp0]]
    exact ((show ((∫⁻ ω, ENNReal.rpow
          (cutoffWeightedGmcBallMass P Xc γ α z R δ ω) p ∂P) ^ (1 / p)) ^ p =
            ∫⁻ ω, ENNReal.rpow
              (cutoffWeightedGmcBallMass P Xc γ α z R δ ω) p ∂P by rw [← ENNReal.rpow_mul, show 1 / p * p = 1 by field_simp [ne_of_gt hp0], ENNReal.rpow_one]).symm.trans_le (ENNReal.rpow_le_rpow ((hdecomp.trans (add_le_add hcoreRoot hshellSum)).trans_eq (by
                                                                                                                                                                                                      dsimp [K, D]
                                                                                                                                                                                                      ring)) hp0.le)).trans_eq (hrightPow.trans (by rw [hKeq]))

omit hγ

include hΓ hΓ2 hT

/-- Compact parameter uniformity for positive charges and orders at least one. The compact
set may contain charges of either sign; the estimate is asserted at its positive charges. -/
theorem cutoffWeightedGmcBallMoment_positive_compact_gamma_chart (hTadm : ∀ γ ∈ Γ, ∀ t ∈ T, 1 ≤ t.2 ∧
      t.2 < min (4 / γ ^ 2) (2 / γ * (Q γ - t.1))) {q : ℝ} (hq : 1 < q) (hcrit : ∀ γ ∈ Γ, q < 4 / γ ^ 2) (hordersBound : ∀ t ∈ T, t.2 ≤ q) :
    ∃ C , C < ⊤ ∧ ∀ γ ∈ Γ, ∀ t ∈ T, 0 < t.1 →
      ∀ z , ∀ R , 0 < R → R ≤ 1 / 2 → ‖z‖ + 2 * R ≤ 1 →
      ∀ δ , 0 < δ → δ ≤ R →
       ∫⁻ ω, cutoffWeightedGmcBallMass P Xc γ t.1 z R δ ω ^ t.2 ∂P  ≤
        C * ENNReal.ofReal (R ^ weightedCutoffMomentScaleExponent γ t.1 t.2) := by
  obtain ⟨Aroot, hAroot, hballRoot⟩ := regularizedGMC_openBall_root_bound_compact_gamma_chart hX hXc hΓ (fun γ hγ => (hΓ2 hγ).1) hq hcrit
  let U  := Γ ×ˢ T
  have hQcomp : ContinuousOn (fun u : _ => Q u.1) U :=
    (show ContinuousOn (fun γ  => Q γ) Γ by
      dsimp [Q]
      apply ContinuousOn.add
      · exact continuousOn_const.div continuousOn_id fun γ hγ => (hΓ2 hγ).1.ne'
      fun_prop).comp continuousOn_fst fun u hu => hu.1
  let eta (u : ℝ × (ℝ × ℝ)) := weightedCutoffMomentScaleExponent u.1 u.2.1 u.2.2
  have hetaCont : ContinuousOn eta U := by
    fun_prop [weightedCutoffMomentScaleExponent]
  obtain ⟨ε₀, hε₀, hε₀lower⟩ := (hΓ.prod hT).exists_forall_le' hetaCont (by
      intro u hu
      have hadm := hTadm u.1 hu.1 u.2 hu.2
      exact weightedGmcMomentExponent_pos_of_sharp_range _ (hΓ2 hu.1).1 (by linarith) hadm.2)
  let ε  := ε₀ / q
  let halfRatio : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) ^ ε)
  have hhalfReal : (1 / 2 : ℝ) ^ ε < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hgeomTop  :=
    lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr fun h => (not_le_of_gt (ENNReal.ofReal_lt_one.mpr (by assumption))) (tsub_eq_zero_iff_le.mp h))
  let B  := max 1 (Aroot * (ENNReal.ofReal ((8 : ℝ) ^ (4 : ℝ)) +
                    ENNReal.ofReal ((16 : ℝ) ^ (4 : ℝ)) * halfRatio * (1 - halfRatio)⁻¹))
  refine ⟨B ^ q, lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by positivity) (max_lt_iff.mpr ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top hAroot (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
                                                                                                                                                  ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
                                                                                                                                                    hgeomTop⟩)⟩).ne), ?_⟩
  intro γ hγmem t ht hα z R hR hRhi hchart δ hδ hδR
  have hγ  := (hΓ2 hγmem).1
  have hadm := hTadm γ hγmem t ht
  have hp0  := lt_of_lt_of_le zero_lt_one hadm.1
  have hpq'  := hordersBound t ht
  have hetaLower : ε₀ ≤ weightedCutoffMomentScaleExponent γ t.1 t.2 := by
    exact hε₀lower (γ, t) ⟨hγmem, ht⟩
  have hγsqP : γ ^ 2 * t.2 < 4 := by
    have h := (lt_div_iff₀ (sq_pos_of_pos hγ)).mp (lt_of_lt_of_le hadm.2 (min_le_left ..))
    linarith
  have hγsq : γ ^ 2 < 4 := by
    nlinarith
  have hβupper :
      (2 * t.2 + γ ^ 2 * t.2 / 2 - γ ^ 2 * t.2 ^ 2 / 2) / t.2 ≤ 4 := by
    rw [show (2 * t.2 + γ ^ 2 * t.2 / 2 - γ ^ 2 * t.2 ^ 2 / 2) / t.2 =
        2 + γ ^ 2 / 2 - γ ^ 2 * t.2 / 2 by field_simp]
    nlinarith
  have hK : cutoffWeightedPositiveScaleRootBoundConstant Aroot γ t.2 ε ≤ B := LE.le.trans (mul_le_mul_of_nonneg_left (by
                                                                                         apply add_le_add (by
                                                                                             apply ENNReal.ofReal_le_ofReal
                                                                                             grind [Real.rpow_le_rpow_of_exponent_le])
                                                                                         exact mul_le_mul_of_nonneg_right
                                                                                           (mul_le_mul_of_nonneg_right (by
                                                                                             apply ENNReal.ofReal_le_ofReal
                                                                                             grind [Real.rpow_le_rpow_of_exponent_le]) (by positivity)) (by positivity)) (by positivity)) (le_max_right ..)
  exact ((cutoffWeightedGmcBallMoment_positive_scale_of_root_bound_ge_one hX hXc hγ hα hadm.1 hadm.2 (by positivity) (by bound) hAroot fun z R δ hR hRhalf hδ =>
hballRoot γ hγmem t.2 hadm.1 hpq' z R δ hR hRhalf hδ).2 z R hR hRhi hchart δ hδ hδR).trans
    (mul_le_mul_of_nonneg_right ((ENNReal.rpow_le_rpow hK (le_of_lt hp0)).trans ((ENNReal.rpow_le_rpow_of_exponent_le (by grind) hpq').trans_eq (by rfl))) (by positivity))

theorem cutoffWeightedGmcBallMoment_compact_gamma_small_bound (hTadm : ∀ γ ∈ Γ, ∀ t ∈ T, 0 < t.2 ∧
      t.2 < min (4 / γ ^ 2) (2 / γ * (Q γ - t.1))) {K : Set ℂ} (hK : IsCompact K) :
    ∃ C , 0 < C ∧ ∀ γ ∈ Γ, ∀ t ∈ T, ∀ z ∈ K, ∀ R δ ,
      0 < R → R ≤ 1 / 2 → 0 < δ → δ ≤ R →
       ∫⁻ ω, cutoffWeightedGmcBallMass P Xc γ t.1 z R δ ω ^ t.2 ∂P  ≤
        ENNReal.ofReal (C * R ^ weightedCutoffMomentScaleExponent γ t.1 t.2) := by
  obtain ⟨A, hA, hmove⟩ := cutoffWeightedGmcBallMoment_translate_compact hX hXc hΓ hT hK
  obtain ⟨D, hD, hchart⟩ := (show ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Γ, ∀ t ∈ T, ∀ z : ℂ, ∀ R δ : ℝ, 0 < R → R ≤ 1 / 2 → ‖z‖ + 2 * R ≤ 1 → 0 < δ → δ ≤ R → (∫⁻ ω, cutoffWeightedGmcBallMass P Xc γ t.1 z R δ ω ^ t.2 ∂P) ≤ C * ENNReal.ofReal (R ^ weightedCutoffMomentScaleExponent γ t.1 t.2) by
      classical
      rcases Set.eq_empty_or_nonempty Γ with hΓe | hΓn
      · refine ⟨0, by simp, ?_⟩
        grind
      rcases Set.eq_empty_or_nonempty T with hTe | hTn
      · refine ⟨0, by simp, ?_⟩
        grind
      obtain ⟨q, hq, hqcrit, hqorders⟩ := exists_weighted_cutoff_order_cap hΓ hΓn hΓ2 hT hTn fun γ hγ t ht => lt_of_lt_of_le (hTadm γ hγ t ht).2 (min_le_left _ _)
      let Tp  := T ∩ {t | 1 ≤ t.2}
      have hTp : IsCompact Tp := hT.inter_right (isClosed_Ici.preimage continuous_snd)
      obtain ⟨Cs, hCs, hs⟩ := (show ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ z : ℂ, ∀ R : ℝ, 0 < R → R ≤ 1 / 2 → ‖z‖ + 2 * R ≤ 1 → ∀ γ ∈ Γ, ∀ t ∈ (T ∩ {t | t.2 ≤ 1}), ∀ δ : ℝ, 0 < δ → δ ≤ R → (∫⁻ ω, ENNReal.rpow (cutoffWeightedGmcBallMass P Xc γ t.1 z R δ ω) t.2 ∂P) ≤ C * ENNReal.ofReal (R ^ weightedCutoffMomentScaleExponent γ t.1 t.2) by
          have hT : IsCompact (T ∩ {t | t.2 ≤ 1}) := (hT.inter_right (isClosed_Iic.preimage continuous_snd))
          have hTadm : ∀ γ ∈ Γ, ∀ t ∈ (T ∩ {t | t.2 ≤ 1}), 0 < t.2 ∧ t.2 ≤ 1 ∧ t.2 < min (4 / γ ^ 2) (2 / γ * (Q γ - t.1)) := (by grind)
          let U  := Γ ×ˢ (T ∩ {t | t.2 ≤ 1})
          have hU  := hΓ.prod hT
          have hγpos (g : ℝ) (hg : g ∈ Γ)  := (hΓ2 hg).1
          have hQcont : ContinuousOn (Q) Γ := by
            apply ContinuousOn.add
            · exact continuousOn_const.div continuousOn_id fun g hg => (hγpos g hg).ne'
            fun_prop
          let eta : ℝ × (ℝ × ℝ) → ℝ := fun u =>
            weightedCutoffMomentScaleExponent u.1 u.2.1 u.2.2
          have hQcomp : ContinuousOn (fun u : _ => Q u.1) U :=
            hQcont.comp continuousOn_fst fun u hu => hu.1
          have hetaCont : ContinuousOn eta U := by
            fun_prop [weightedCutoffMomentScaleExponent]
          have hpositive : ∀ u ∈ U, 0 < eta u := by
            intro u hu
            have hadm := hTadm u.1 hu.1 u.2 hu.2
            apply weightedGmcMomentExponent_pos_of_sharp_range <;> grind
          obtain ⟨ε, hε, hεlower⟩ := hU.exists_forall_le' hetaCont hpositive
          let xi : ℝ × (ℝ × ℝ) → ℝ := fun u =>
            2 * u.2.2 + u.1 ^ 2 * u.2.2 / 2 - u.1 ^ 2 * u.2.2 ^ 2 / 2
          let shellCoef : ℝ × (ℝ × ℝ) → ℝ := fun u =>
            (1 / 2) ^ (-u.1 * u.2.1 * u.2.2) * 2 ^ xi u
          have hxiCont : Continuous xi := by
            fun_prop
          have hpowXiCont  :=
            (Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).comp hxiCont
          have hhalfExpCont : Continuous (fun u : ℝ × (ℝ × ℝ) =>
              -u.1 * u.2.1 * u.2.2) := by fun_prop
          have hhalfPowCont : Continuous (fun u : ℝ × (ℝ × ℝ) =>
              _ ^ _) :=
            (Real.continuous_const_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)).comp hhalfExpCont
          have hshellCont : Continuous shellCoef := by
            fun_prop
          obtain ⟨A, hA, hAupper⟩ := compact_real_nonneg_upper_bound hU (fun u => max (2 ^ xi u) (2 ^ eta u)) (by
              have hpair  :=
                hpowXiCont.continuousOn.prodMk ((Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).continuousOn.comp
                                                  hetaCont (by intro u hu; exact Set.mem_univ _))
              fun_prop)
          obtain ⟨B, hB, hBupper⟩ :=
            compact_real_nonneg_upper_bound hU shellCoef hshellCont.continuousOn
          let q0Real  := (1 / 2 : ℝ) ^ ε
          let q0  := ENNReal.ofReal q0Real
          let refBase  := 1 + gmcReferenceMeasure (Metric.ball 0 (1 / 2))
          let C  := ENNReal.ofReal A * refBase +
            ENNReal.ofReal B * refBase * (1 - q0)⁻¹
          have hq0Real : q0Real < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hε
          have hq0  := ENNReal.ofReal_lt_one.mpr (by assumption)
          have hden0 : 1 - q0 ≠ 0 := by
            intro h
            have hq0le  := tsub_eq_zero_iff_le.mp h
            grind
          have hRefTop : refBase < ⊤ := ENNReal.add_lt_top.mpr
                                    ⟨ENNReal.one_lt_top,
                                      lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (lt_top_iff_ne_top.mpr gmcReferenceMeasure_univ_ne_top)⟩
          have hq_bound u (hu : u ∈ U) :
              ENNReal.ofReal ((1 / 2) ^ eta u) ≤ q0 := by
            bound
          have hgeom_bound u (hu : u ∈ U) :
              (1 - ENNReal.ofReal ((1 / 2) ^ eta u))⁻¹ ≤ (1 - q0)⁻¹ := by
            apply ENNReal.inv_le_inv'
            apply tsub_le_tsub_left <;> grind
          refine ⟨C, ENNReal.add_lt_top.mpr ⟨
                 ENNReal.mul_lt_top ENNReal.ofReal_lt_top hRefTop,
                 ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hRefTop) (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hden0))⟩, ?_⟩
          intro z R hR hR1 hchart g hg t ht δ hδ hδR
          let u  := (g, t)
          have hu : u ∈ U := ⟨hg, ht⟩
          have hadm := hTadm g hg t ht
          have hcoefPos (hαpos : 0 < t.1) :
              cutoffWeightedPositiveSubunitScaleConstant g t.1 t.2 ≤ C := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_trans (le_max_left _ _) (hAupper u hu))) (by positivity)
            · exact (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hBupper u hu)) (by positivity)) (by positivity)).trans (mul_le_mul_of_nonneg_left (by exact hgeom_bound u hu) (by positivity))
          by_cases hα : t.1 ≤ 0
          · calc
              _ ≤ ENNReal.ofReal (2 ^ eta u) * refBase *
                  ENNReal.ofReal (R ^ eta u) := by
                grind [cutoffWeightedGmcBallMoment_nonpos_subunit_scale_formula]
              _ ≤ _ := by
                exact (mul_le_mul_of_nonneg_right (by
                        dsimp [C]
                        exact (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_trans (le_max_right _ _) (hAupper u hu))) (by positivity)).trans (le_add_of_nonneg_right (by positivity))) (by positivity))
          · have hαpos  := lt_of_not_ge hα
            obtain ⟨_, hformula⟩ := cutoffWeightedGmcBallMoment_positive_subunit_scale_formula z (hγpos g hg) hαpos hR hX hXc hR1 hchart hadm.1 hadm.2.1 hadm.2.2
            exact (hformula δ hδ hδR).trans (mul_le_mul_of_nonneg_right (hcoefPos hαpos) (by positivity)))
      obtain ⟨Cp, hCp, hpos⟩ := cutoffWeightedGmcBallMoment_positive_compact_gamma_chart hX hXc hΓ hΓ2 hTp (by grind) hq hqcrit fun t ht => hqorders t ht.1
      obtain ⟨Cn, hCn, hnonpos⟩ := (show ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Γ, ∀ t ∈ Tp, t.1 ≤ 0 → ∀ z : ℂ, ∀ R : ℝ, 0 < R → R ≤ 1 / 2 → ‖z‖ + 2 * R ≤ 1 → ∀ δ : ℝ, 0 < δ → δ ≤ R → (∫⁻ ω, cutoffWeightedGmcBallMass P Xc γ t.1 z R δ ω ^ t.2 ∂P) ≤ C * ENNReal.ofReal (R ^ weightedCutoffMomentScaleExponent γ t.1 t.2) by
          have hΓpos : ∀ γ ∈ Γ, 0 < γ := (fun γ hγ => (hΓ2 hγ).1)
          have horders : ∀ t ∈ Tp, 1 ≤ t.2 := (fun t ht => ht.2)
          have hordersBound : ∀ t ∈ Tp, t.2 ≤ q := fun t ht => hqorders t ht.1
          classical
          rcases Set.eq_empty_or_nonempty (Γ ×ˢ Tp) with hEmpty | hNonempty
          · refine ⟨0, by simp, ?_⟩
            intro γ hγ t ht
            have : (γ, t) ∈ Γ ×ˢ Tp := ⟨hγ, ht⟩
            grind
          obtain ⟨A, hA, hroot⟩ := regularizedGMC_openBall_root_bound_compact_gamma_chart hX hXc hΓ hΓpos hq hqcrit
          let B  := max 1 A
          let beta : ℝ ×  ℝ × ℝ  → ℝ := fun u =>
            2 * u.2.2 + u.1 ^ 2 * u.2.2 / 2 - u.1 ^ 2 * u.2.2 ^ 2 / 2
          let coeff : ℝ ×  ℝ × ℝ  → ℝ := fun u =>
            (2 : ℝ) ^ (-u.1 * u.2.1 * u.2.2) * (1 / 8 : ℝ) ^ (-beta u)
          have htwo : (2 : ℝ) ≠ 0 := by norm_num
          have heighth : (1 / 8 : ℝ) ≠ 0 := by norm_num
          obtain ⟨umax, humax, hmax⟩ := (hΓ.prod hTp).exists_isMaxOn hNonempty (show Continuous coeff by fun_prop).continuousOn
          let C  := ENNReal.ofReal (coeff umax) * B ^ q
          refine ⟨C, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by linarith) (max_lt_iff.mpr ⟨ENNReal.one_lt_top, hA⟩).ne)), ?_⟩
          intro γ hγ t ht hα z R hR hRhalf hchart δ hδ hδR
          have hp  := horders t ht
          have hp0  := lt_of_lt_of_le zero_lt_one hp
          have hγpos := hΓpos γ hγ
          calc
            _ ≤ ENNReal.ofReal ((2 * R) ^ (-γ * t.1)) ^ t.2 *
                (B ^ q * ENNReal.ofReal ((R / (1 / 8)) ^ beta (γ, t))) :=
              (show (∫⁻ ω, ENNReal.rpow (cutoffWeightedGmcBallMass P Xc γ t.1 z R δ ω) t.2 ∂P) ≤ ENNReal.rpow (ENNReal.ofReal ((2 * R) ^ (-γ * t.1))) t.2 * ∫⁻ ω, ENNReal.rpow (regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z R)) t.2 ∂P by
              let c  := ENNReal.ofReal ((2 * R) ^ (-γ * t.1))
              calc
                _ ≤ ∫⁻ ω, ENNReal.rpow
                    (c * regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z R)) t.2 ∂P := by
                  apply lintegral_mono
                  intro ω
                  exact ENNReal.rpow_le_rpow
                    (cutoffWeightedGmcBallMass_le_outer_scale z hγpos hα hδ hδR) hp0.le
                _ = _ := Eq.trans (by
                                                                                             apply lintegral_congr
                                                                                             intro ω
                                                                                             exact ENNReal.mul_rpow_of_nonneg _ _ hp0.le) (lintegral_const_mul'' _ (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
                                                                                                                                                            (regularizedGMC_mass_aemeasurable γ (Real.log (1 / δ)) hX hXc Metric.isOpen_ball.measurableSet)))).trans (mul_le_mul_right (by
              have hr := (hroot γ hγ t.2 hp (hordersBound t ht) z R δ hR hRhalf hδ hδR hchart).1
              have hm :  ∫⁻ ω,  regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z R)  ^ t.2 ∂P  ≤
                  (A * ENNReal.ofReal ((R / (1 / 8)) ^ (beta (γ, t) / t.2))) ^ t.2 := by
                apply (ENNReal.rpow_inv_le_iff hp0).mp
                grind
              have hratio : 0 < R / (1 / 8) := by positivity
              rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
                ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hratio _), show  ((R / (1 / 8)) ^ (beta _ / t.2)) ^ t.2  =
                  (R / (1 / 8)) ^ beta _ by rw [← Real.rpow_mul hratio.le, div_mul_cancel₀ _ hp0.ne']] at hm
              exact hm.trans (mul_le_mul_left ((ENNReal.rpow_le_rpow (le_max_right 1 A) hp0.le).trans
                                    (ENNReal.rpow_le_rpow_of_exponent_le (le_max_left _ _) (hordersBound t ht))) _)) _)
            _ =  ENNReal.ofReal ((2 * R) ^ (-γ * t.1)) ^ t.2 *
                ENNReal.ofReal ((R / (1 / 8)) ^ beta (γ, t))  * B ^ q := by ac_rfl
            _ =  ENNReal.ofReal (coeff (γ, t)) * ENNReal.ofReal
                (R ^ weightedCutoffMomentScaleExponent γ t.1 t.2)  * B ^ q := by rw [show ENNReal.ofReal ((2 * R) ^ (-γ * t.1)) ^ t.2 *
              ENNReal.ofReal ((R / (1 / 8)) ^ beta (γ, t)) =
              ENNReal.ofReal (coeff (γ, t)) * ENNReal.ofReal (R ^ weightedCutoffMomentScaleExponent γ t.1 t.2) by
                                                                                     rw [ENNReal.ofReal_rpow_of_pos (by positivity),
                                                                                       ← ENNReal.ofReal_mul (by positivity), show ((2 * R) ^ (-γ * t.1)) ^ t.2 * (R / (1 / 8)) ^ beta (γ, t) =
              coeff (γ, t) * R ^ weightedCutoffMomentScaleExponent γ t.1 t.2 by
                                                                                         rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * R), Real.mul_rpow (by norm_num) hR.le,
                                                                                           div_eq_mul_inv, Real.mul_rpow hR.le (by positivity),
                                                                                           Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 1 / 8),
                                                                                           ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
                                                                                         calc
                                                                                           _ = coeff (γ, t) * (R ^ (-γ * t.1 * t.2) * R ^ beta (γ, t)) := by ring
                                                                                           _ = _ := by rw [← Real.rpow_add hR, show -γ * t.1 * t.2 + beta (γ, t) = weightedCutoffMomentScaleExponent γ t.1 t.2 by
                                                                                                           dsimp [beta, weightedCutoffMomentScaleExponent, Q]
                                                                                                           field_simp
                                                                                                          ; ring], ENNReal.ofReal_mul (by positivity)]]
            _ ≤ _ := by
              rw [mul_right_comm]
              apply mul_le_mul_left
              apply mul_le_mul_left
              exact ENNReal.ofReal_le_ofReal (hmax ⟨hγ, ht⟩))
      refine ⟨max Cs (max Cp Cn), max_lt_iff.mpr ⟨hCs, max_lt_iff.mpr ⟨hCp, hCn⟩⟩, ?_⟩
      intro γ hγ t ht z R δ hR hRhalf hchart hδ hδR
      by_cases hp : t.2 ≤ 1
      · exact (hs z R hR hRhalf hchart γ hγ t ⟨ht, hp⟩ δ hδ hδR).trans
          (mul_le_mul_left (le_max_left _ _) _)
      have htp : t ∈ Tp := ⟨ht,  le_of_not_ge hp ⟩
      by_cases hα : 0 < t.1
      · exact (hpos γ hγ t htp hα z R hR hRhalf hchart δ hδ hδR).trans
          (mul_le_mul_left ((le_max_left _ _).trans (le_max_right _ _)) _)
      · exact (hnonpos γ hγ t htp (le_of_not_gt hα) z R hR hRhalf hchart δ hδ hδR).trans
          (mul_le_mul_left ((le_max_right _ _).trans (le_max_right _ _)) _))
  let E : ℝ≥0∞ := ENNReal.ofReal A * D
  have hE : E < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD
  let C : ℝ := E.toReal + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hEC : E ≤ ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_toReal hE.ne]
    apply ENNReal.ofReal_le_ofReal
    dsimp [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro γ hγ t ht z hz R δ hR hRhalf hδ hδR
  have hfirst := hmove γ hγ t ht z hz R δ hR hRhalf hδ hδR
  have hsecond := hchart γ hγ t ht 0 R δ hR hRhalf (by simp; linarith) hδ hδR
  calc
    _ ≤ ENNReal.ofReal A * _ := hfirst
    _ ≤ ENNReal.ofReal A * (D * _) := mul_le_mul_right hsecond _
    _ = E * ENNReal.ofReal (R ^ weightedCutoffMomentScaleExponent γ t.1 t.2) :=
      (mul_assoc _ _ _).symm
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (R ^ weightedCutoffMomentScaleExponent γ t.1 t.2) :=
      mul_le_mul_left hEC _
    _ = _ := (ENNReal.ofReal_mul hC.le).symm

end DOZZ.Proofs
