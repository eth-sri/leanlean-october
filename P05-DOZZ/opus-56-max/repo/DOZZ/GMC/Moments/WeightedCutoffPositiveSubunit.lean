module

public import DOZZ.GMC.Moments.WeightedCutoffSubunit
public import DOZZ.GMC.Moments.WeightedDyadic
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.Moments.CutoffBallScale
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public noncomputable section

open MeasureTheory
open scoped Distributions ENNReal NNReal

namespace DOZZ.Proofs

def cutoffDyadicBallRadius (R : ℝ) (n : ℕ) : ℝ :=
  R / (2 : ℝ) ^ n

def cutoffDyadicBallWeight (γ α R : ℝ) (N n : ℕ) : ℝ≥0∞ :=
  if n ≤ N then ENNReal.ofReal
    ((cutoffDyadicBallRadius R (n + 1)) ^ (-γ * α)) else 0

def weightedCutoffMomentScaleExponent (γ α p : ℝ) : ℝ :=
  γ * (Q γ - α) * p - γ ^ 2 * p ^ 2 / 2

def cutoffWeightedPositiveSubunitScaleConstant (γ α p : ℝ) : ℝ≥0∞ :=
  let xi : ℝ := 2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2
  let eta : ℝ := weightedCutoffMomentScaleExponent γ α p
  let q : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) ^ eta)
  let refBase : ℝ≥0∞ := 1 + gmcReferenceMeasure (Metric.ball 0 (1 / 2))
  ENNReal.ofReal (2 ^ xi) * refBase +
    ENNReal.ofReal ((1 / 2 : ℝ) ^ (-γ * α * p) * 2 ^ xi) *
      refBase * (1 - q)⁻¹

variable {γ α R : ℝ} (z : ℂ) (hγ : 0 < γ) (hα : 0 < α) (hR : 0 < R)

include hR

theorem cutoff_positive_shell_base_scale {a ξ η : ℝ} (haξ : a + ξ = η) :
    (R / 2) ^ a * (2 * R) ^ ξ =
       (1 / 2) ^ a * 2 ^ ξ  * R ^ η := by
  grind [Real.mul_rpow, Real.rpow_add]

include hγ hα

/-- The smoothed positive-charge mass is dominated by its core and finitely many dyadic
annular masses. -/
theorem cutoffWeightedGmcBallMass_le_positive_dyadic_cover (μ : Measure ℂ) {δ : ℝ} {N : ℕ} (hδ : 0 < δ) (hNlo : cutoffDyadicBallRadius R (N + 1) ≤ δ) :
     ∫⁻ x in Metric.ball z R,
      ENNReal.ofReal ((‖x - z‖ + δ) ^ (-γ * α)) ∂μ  ≤
      ENNReal.ofReal (δ ^ (-γ * α)) * μ (Metric.ball z δ) +
        ∑' n ,  if n ≤ N then
          ENNReal.ofReal ( cutoffDyadicBallRadius R (n + 1)  ^ (-γ * α)) *
            μ (Metric.ball z (cutoffDyadicBallRadius R n)) else 0  := by
  classical
  let B  := Metric.ball z R
  let core  := Metric.ball z δ
  let f  := B.indicator
    fun x => ENNReal.ofReal ((‖x - z‖ + δ) ^ (-γ * α))
  let coreTerm  := core.indicator
    fun _ => ENNReal.ofReal (δ ^ (-γ * α))
  let shellTerm : ℕ → ℂ → ℝ≥0∞ := fun n =>
    (Metric.ball z (cutoffDyadicBallRadius R n)).indicator
      fun _ => cutoffDyadicBallWeight γ α R N n
  have hexp : -γ * α < 0 := by simp_all
  have hpoint x : f x ≤ coreTerm x + ∑' n , shellTerm n x := by
    by_cases hx : x ∈ B
    · by_cases hcore : ‖x - z‖ < δ
      · simpa [f, hx, show coreTerm x = ENNReal.ofReal (δ ^ (-γ * α)) by simp [coreTerm, show x ∈ core by simpa [core, dist_eq_norm] using hcore]] using (show ENNReal.ofReal ((‖x - z‖ + δ) ^ (-γ * α)) ≤
            ENNReal.ofReal (δ ^ (-γ * α)) by
            apply ENNReal.ofReal_le_ofReal
            exact Real.rpow_le_rpow_of_nonpos (by positivity) (by simp) hexp.le).trans (by norm_num)
      · obtain ⟨n, hlow, hhigh⟩ := exists_dyadic_shell_index (by linarith) (by simpa [B, dist_eq_norm] using hx)
        have hlow' : cutoffDyadicBallRadius R (n + 1) ≤ ‖x - z‖ := by
          assumption
        have hshell : shellTerm n x =
            ENNReal.ofReal ( cutoffDyadicBallRadius R (n + 1)  ^ (-γ * α)) := by
          simp [shellTerm, show x ∈ Metric.ball z (cutoffDyadicBallRadius R n) by simpa [cutoffDyadicBallRadius, dist_eq_norm] using hhigh, show cutoffDyadicBallWeight γ α R N n =
            ENNReal.ofReal ( cutoffDyadicBallRadius R (n + 1)  ^ (-γ * α)) by
              simp [cutoffDyadicBallWeight, show n ≤ N by
                  by_contra hn
                  have hNlt  := Nat.lt_of_not_ge hn
                  have hpow : (2 : ℝ) ^ (N + 1) ≤ (2 : ℝ) ^ n := by
                    bound
                  have : _ < δ := lt_of_lt_of_le hhigh
                    (le_trans (by
                      dsimp [cutoffDyadicBallRadius]
                      gcongr) hNlo)
                  grind]]
        simpa [f, hx] using (show ENNReal.ofReal ((‖x - z‖ + δ) ^ (-γ * α)) ≤
            ENNReal.ofReal ( cutoffDyadicBallRadius R (n + 1)  ^ (-γ * α)) by
            apply ENNReal.ofReal_le_ofReal
            exact Real.rpow_le_rpow_of_nonpos (by
                dsimp [cutoffDyadicBallRadius]
                positivity) (by linarith) hexp.le).trans (by
            calc
              _ = 0 + ENNReal.ofReal ( cutoffDyadicBallRadius R (n + 1)  ^ (-γ * α)) := by simp
              _ ≤ _ := ((add_le_add_left (bot_le : (0 : ℝ≥0∞) ≤ coreTerm x) _).trans_eq (by grind)).trans (add_le_add_right (ENNReal.le_tsum  n) _))
    · rw [show f x = 0 by simp [f, hx]]
      positivity
  calc
    _ = ∫⁻ x, f x ∂μ := by
      rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
    _ ≤ _  := (lintegral_mono hpoint).trans_eq (by
          rw [lintegral_add_left'  (measurable_const.indicator
            Metric.isOpen_ball.measurableSet).aemeasurable , show ∫⁻ x, coreTerm x ∂μ =
              ENNReal.ofReal _ * μ _ by
              rw [show coreTerm = core.indicator
                 _  by rfl,
                lintegral_indicator_const Metric.isOpen_ball.measurableSet], lintegral_tsum]
          · apply congrArg _
            apply tsum_congr
            intro n
            rw [show shellTerm n = (Metric.ball z _).indicator
               _  by rfl,
              lintegral_indicator_const Metric.isOpen_ball.measurableSet]
            simp [cutoffDyadicBallWeight]
          · intro n
            exact (measurable_const.indicator Metric.isOpen_ball.measurableSet).aemeasurable)

/-- For positive insertion charge and strict insertion slack, the cutoff weighted moment is
uniformly bounded as the regularization scale tends to zero, at every subunit order. -/
theorem cutoffWeightedGmcBallMoment_positive_subunit_scale_formula {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) {p : ℝ} (hR1 : R ≤ 1 / 2) (hchart : ‖z‖ + 2 * R ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1) (hpRange : p < min (4 / γ ^ 2) (2 / γ * (Q γ - α))) :
    cutoffWeightedPositiveSubunitScaleConstant γ α p < ⊤ ∧
       ∀ δ , 0 < δ → δ ≤ R →
       ∫⁻ ω, ENNReal.rpow
        (cutoffWeightedGmcBallMass P Xc γ α z R δ ω) p ∂P  ≤
          cutoffWeightedPositiveSubunitScaleConstant γ α p *
            ENNReal.ofReal (R ^ weightedCutoffMomentScaleExponent γ α p)  := by
  classical
  let xi  := 2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2
  let eta  := weightedCutoffMomentScaleExponent γ α p
  let q  := ENNReal.ofReal ((1 / 2) ^ eta)
  let scale  := ENNReal.ofReal (R ^ eta)
  let shellConst  := ENNReal.ofReal
    ((1 / 2) ^ (-γ * α * p) * 2 ^ xi) * scale
  let refBase  := 1 + gmcReferenceMeasure (Metric.ball 0 (1 / 2))
  let coreConst  := ENNReal.ofReal (2 ^ xi) * scale * refBase
  let C : ℝ≥0∞ := ENNReal.ofReal (2 ^ xi) * refBase +
    ENNReal.ofReal ((1 / 2 : ℝ) ^ (-γ * α * p) * 2 ^ xi) *
      refBase * (1 - q)⁻¹
  change C < ⊤ ∧  ∀ δ : ℝ, 0 < δ → δ ≤ R →
     ∫⁻ ω, ENNReal.rpow
      (cutoffWeightedGmcBallMass P Xc γ α z R δ ω) p ∂P  ≤
        C * ENNReal.ofReal (R ^ eta) 
  have heta : γ * (Q γ - α) * p - γ ^ 2 * p ^ 2 / 2 = eta := rfl
  have hEtaDyad : -γ * α * p + xi = eta := by
    grind [Q]
  have hetaPos : 0 < eta := by
    grind [weightedGmcMomentExponent_pos_of_sharp_range]
  have hqReal : (1 / 2 : ℝ) ^ eta < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) hetaPos
  have hq  := ENNReal.ofReal_lt_one.mpr (by assumption)
  have hden : 1 - q ≠ 0 := by
    intro h
    have hqle  := tsub_eq_zero_iff_le.mp h
    grind
  have hgeom  :=
    lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hden)
  have hRefBall : gmcReferenceMeasure (Metric.ball 0 (1 / 2)) ≤
      gmcReferenceMeasure Set.univ :=
    measure_mono (Set.subset_univ _)
  have hRefBallTop  :=
    lt_of_le_of_lt hRefBall (lt_top_iff_ne_top.mpr gmcReferenceMeasure_univ_ne_top)
  have hrefBase : refBase < ⊤ := by
    dsimp [refBase]
    simp_all
  refine ⟨ENNReal.add_lt_top.mpr ⟨
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hrefBase,
      ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hrefBase) hgeom⟩, ?_⟩
  intro δ hδ hδR
  obtain ⟨N, hNlo, hNhi⟩ : ∃ N ,
      cutoffDyadicBallRadius R (N + 1) ≤ δ ∧ δ ≤ cutoffDyadicBallRadius R N := by
    by_cases hδeq : δ = R
    · refine ⟨0, ?_, ?_⟩
      · grind [cutoffDyadicBallRadius] 
      simp [hδeq, cutoffDyadicBallRadius]
    · obtain ⟨N, hlow, hhigh⟩ := exists_dyadic_shell_index hδ (lt_of_le_of_ne hδR hδeq)
      exact ⟨N, hlow, hhigh.le⟩
  let coreCoeff  := ENNReal.ofReal (δ ^ (-γ * α))
  have hcoreScale := regularizedGMC_openBall_subunit_scale_bound hX hXc γ z hδ (by linarith) hδ le_rfl (by linarith) hp.le hp1
  have hcoreReal : δ ^ (-γ * α * p) * (2 * δ) ^ xi ≤ 2 ^ xi * R ^ eta := (show δ ^ (-γ * α * p) * (2 * δ) ^ xi = 2 ^ xi * δ ^ eta by grind [Real.mul_rpow, Real.rpow_add]).trans_le (by gcongr)
  have htermBound n :
       cutoffDyadicBallWeight γ α R N n  ^ p *
         ∫⁻ ω, ENNReal.rpow
          (regularizedGMC P Xc γ (Real.log (1 / δ)) ω
            (Metric.ball z (cutoffDyadicBallRadius R n))) p ∂P  ≤
        shellConst * q ^ n * refBase := by
    by_cases hn : n ≤ N
    · have hRn : cutoffDyadicBallRadius R n ≤ R := by
        dsimp [cutoffDyadicBallRadius]
        apply (div_le_iff₀ (by positivity)).2
        grind [le_mul_of_one_le_right, one_le_pow₀]
      have hscale := regularizedGMC_openBall_subunit_scale_bound hX hXc γ z (by
          dsimp [cutoffDyadicBallRadius]
          positivity) (hRn.trans hR1) hδ (hNhi.trans (div_le_div_of_nonneg_left hR.le (by positivity) (pow_le_pow_right₀ (by norm_num) hn))) (by linarith only [hchart, hRn]) hp.le hp1
      have hradpos : 0 < cutoffDyadicBallRadius R (n + 1) := by
        dsimp [cutoffDyadicBallRadius]
        positivity
      have hradDecomp : cutoffDyadicBallRadius R (n + 1) =
           R / 2  * (1 / 2) ^ n := by
        dsimp [cutoffDyadicBallRadius]
        rw [pow_succ, div_pow]
        field_simp
        ring
      calc
        _ ≤ ENNReal.ofReal
            ( cutoffDyadicBallRadius R (n + 1)  ^ (-γ * α * p)) *
              (ENNReal.ofReal ((2 * cutoffDyadicBallRadius R n) ^ xi) * refBase) := by
          rw [show  cutoffDyadicBallWeight γ α R N n  ^ p =
          ENNReal.ofReal
            ( cutoffDyadicBallRadius R (n + 1)  ^ (-γ * α * p)) by
              calc
                _ =  ENNReal.ofReal (cutoffDyadicBallRadius R (n + 1) ^ (-γ * α))  ^ p := by
                  simp [cutoffDyadicBallWeight, hn]
                _ =  ENNReal.rpow (ENNReal.ofReal (cutoffDyadicBallRadius R (n + 1)))
                    (-γ * α)  ^ p := by
                  rw [← ennreal_ofReal_rpow_of_pos hradpos]
                _ = _ := ((ENNReal.rpow_mul _ _ _).symm.trans (ennreal_ofReal_rpow_of_pos hradpos)).trans (by congr 1)]
          gcongr
        _ = ENNReal.ofReal
              ( cutoffDyadicBallRadius R (n + 1)  ^ (-γ * α * p) *
                (2 * cutoffDyadicBallRadius R n) ^ xi) * refBase := by
          calc
            _ =  ENNReal.ofReal ( cutoffDyadicBallRadius R (n + 1)  ^ (-γ * α * p)) *
                ENNReal.ofReal ((2 * cutoffDyadicBallRadius R n) ^ xi)  * refBase := by ac_rfl
            _ = _ := by grind [ENNReal.ofReal_mul, Real.rpow_nonneg]
        _ = shellConst * q ^ n * refBase := by
          rw [show  cutoffDyadicBallRadius R (n + 1)  ^ (-γ * α * p) *
            (2 * cutoffDyadicBallRadius R n) ^ xi =
           (R / 2) ^ (-γ * α * p) * (2 * R) ^ xi  *
            ((1 / 2) ^ eta) ^ n by
              rw [hradDecomp, show 2 * cutoffDyadicBallRadius R n =
                 2 * R  * (1 / 2) ^ n by
                  grind [cutoffDyadicBallRadius]]
              have hhalf : 0 < (1 / 2 : ℝ) := by norm_num
              rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_natCast_mul hhalf.le n (-γ * α * p),
                ← Real.rpow_natCast_mul hhalf.le n xi]
              calc
                _ =  (R / 2) ^ (-γ * α * p) * (2 * R) ^ xi  *
                    ((1 / 2) ^ (n * (-γ * α * p)) * (1 / 2) ^ (n * xi)) := by ring
                _ =  (R / 2) ^ (-γ * α * p) * (2 * R) ^ xi  * (1 / 2) ^ (n * (-γ * α * p) + n * xi) := by
                  grind [Real.rpow_add]
                _ =  (R / 2) ^ (-γ * α * p) * (2 * R) ^ xi  * (1 / 2) ^ (n * eta) := by
                  grind
                _ = _ := by
                  rw [show n * eta = eta * n by ring,
                    Real.rpow_mul_natCast hhalf.le eta n], cutoff_positive_shell_base_scale hR hEtaDyad, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
    simp [cutoffDyadicBallWeight, hn, ENNReal.zero_rpow_of_pos hp]
  exact ((show (∫⁻ ω, ENNReal.rpow (cutoffWeightedGmcBallMass P Xc γ α z R δ ω) p ∂P) ≤ (ENNReal.ofReal (δ ^ (-γ * α))) ^ p * (∫⁻ ω, ENNReal.rpow (regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z δ)) p ∂P) + ∑' n , (cutoffDyadicBallWeight γ α R N n) ^ p * (∫⁻ ω, ENNReal.rpow (regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z (cutoffDyadicBallRadius R n))) p ∂P) by
      classical
      let coreCoeff  := ENNReal.ofReal (δ ^ (-γ * α))
      let coreMass ω  :=
        regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z δ)
      let shellMass n ω  :=
        regularizedGMC P Xc γ (Real.log (1 / δ)) ω
          (Metric.ball z (cutoffDyadicBallRadius R n))
      let shellCoeff n  := cutoffDyadicBallWeight γ α R N n
      let shellTerm n ω  := shellCoeff n * shellMass n ω
      have hcoreMassMeas : AEMeasurable coreMass P := regularizedGMC_mass_aemeasurable γ (Real.log (1 / δ)) hX hXc Metric.isOpen_ball.measurableSet
      have hcorePowMeas : AEMeasurable (fun ω => ENNReal.rpow (coreMass ω) p) P :=
        ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hcoreMassMeas
      have hcoreTermMeas : AEMeasurable (fun ω => coreCoeff * coreMass ω) P :=
        aemeasurable_const.mul hcoreMassMeas
      have hcoreTermPowMeas : AEMeasurable
          (fun ω => ENNReal.rpow (coreCoeff * coreMass ω) p) P :=
        ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hcoreTermMeas
      have hshellMassMeas n : AEMeasurable (shellMass n) P := regularizedGMC_mass_aemeasurable γ (Real.log (1 / δ)) hX hXc Metric.isOpen_ball.measurableSet
      have hshellTermPowMeas n : AEMeasurable
          (fun ω => ENNReal.rpow (shellTerm n ω) p) P := ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
                                                     (by fun_prop)
      have hpoint ω :
          ENNReal.rpow (cutoffWeightedGmcBallMass P Xc γ α z R δ ω) p ≤
            ENNReal.rpow (coreCoeff * coreMass ω) p +
              ∑' n , ENNReal.rpow (shellTerm n ω) p := by
        have hcover := cutoffWeightedGmcBallMass_le_positive_dyadic_cover z hγ hα hR (regularizedGMC P Xc γ (Real.log (1 / δ)) ω) hδ hNlo
        have hmass : cutoffWeightedGmcBallMass P Xc γ α z R δ ω ≤
            coreCoeff * coreMass ω + ∑' n , shellTerm n ω := by
          simp_all [cutoffWeightedGmcBallMass, coreCoeff, coreMass, shellTerm, shellCoeff, cutoffDyadicBallWeight, shellMass]
        exact (ENNReal.rpow_le_rpow hmass hp.le).trans ((ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1).trans (add_le_add_right
    (ennreal_rpow_tsum_le_tsum_rpow (fun n => shellTerm n ω) hp hp1) _))
      calc
        _ ≤ coreCoeff ^ p * (∫⁻ ω, ENNReal.rpow (coreMass ω) p ∂P) +
            ∑' n , shellCoeff n ^ p *
              (∫⁻ ω, ENNReal.rpow (shellMass n ω) p ∂P) := ((lintegral_mono hpoint).trans_eq (by
    rw [lintegral_add_left' hcoreTermPowMeas, lintegral_tsum]
    assumption)).trans_eq (by
              congr 1
              · exact Eq.trans (by
                        apply lintegral_congr
                        intro ω
                        exact ENNReal.mul_rpow_of_nonneg _ _ hp.le) (lintegral_const_mul'' _ hcorePowMeas)
              · apply tsum_congr
                intro n
                exact Eq.trans (by
                        apply lintegral_congr
                        intro ω
                        exact ENNReal.mul_rpow_of_nonneg _ _ hp.le) (lintegral_const_mul'' _ (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
                                           (hshellMassMeas n))))
        _ = _ := by rfl).trans (add_le_add (by
      calc
        _ ≤ ENNReal.ofReal (δ ^ (-γ * α * p)) *
            (ENNReal.ofReal ((2 * δ) ^ xi) * refBase) := by
          rw [show coreCoeff ^ p = ENNReal.ofReal (δ ^ (-γ * α * p)) by
              exact (Eq.trans (by
          dsimp [coreCoeff]
          rw [← ennreal_ofReal_rpow_of_pos hδ]
          exact (ENNReal.rpow_mul (ENNReal.ofReal δ) (-γ * α) p).symm) (ennreal_ofReal_rpow_of_pos hδ)).trans (by rfl)]
          gcongr
        _ = ENNReal.ofReal
            (δ ^ (-γ * α * p) * (2 * δ) ^ xi) * refBase := by
          calc
            _ =  ENNReal.ofReal (δ ^ (-γ * α * p)) *
                ENNReal.ofReal ((2 * δ) ^ xi)  * refBase := by ac_rfl
            _ = _ := by grind [ENNReal.ofReal_mul, Real.rpow_nonneg]
        _ ≤ ENNReal.ofReal (2 ^ xi * R ^ eta) * refBase := by
          gcongr
        _ = coreConst := by
          grind [ENNReal.ofReal_mul, Real.rpow_nonneg]) ((ENNReal.tsum_le_tsum htermBound).trans_eq (by
                                                                                           calc
                                                                                             _ = ∑' n ,  shellConst * refBase  * q ^ n := by
                                                                                               apply tsum_congr
                                                                                               intro n
                                                                                               ac_rfl
                                                                                             _ = _ := ENNReal.tsum_mul_left.trans (by rw [ENNReal.tsum_geometric]))))).trans_eq (by
          grind)

end DOZZ.Proofs
