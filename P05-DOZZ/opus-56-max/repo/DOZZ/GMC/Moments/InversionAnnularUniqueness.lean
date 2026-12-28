module

public import DOZZ.GMC.Construction.RootedContinuousCutoff
public import DOZZ.GMC.FieldGaussianCommonScalar
public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.GFFStructure.CirclePotential
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GFFStructure.CircleCovariance
public import DOZZ.GFFStructure.AnnularWeakLimit
public import DOZZ.GMC.Moments.InversionMixedCovariance
import DOZZ.GMC.Moments.InversionKernelLaw
import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import DOZZ.GMC.Moments.InversionCircleJointLaw
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GFFStructure.AnnularCircleEnergy
public import DOZZ.GFFStructure.DirichletCircleVersion
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.GMC.Assembly.AdmissibleGMC
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Brownian.Lateral.CutoffLaw
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.GMC.FieldChaosConstantTrick
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.GMC.Moments.WeightedCutoffSubunit
import DOZZ.GMC.Moments.ExactScaleBallMass
import DOZZ.GMC.Moments.InversionCircleFamily
public import DOZZ.GMC.Construction.CircleAverageJointVersion
public import DOZZ.GMC.Construction.CircleAverageL2Geometry

@[expose] public noncomputable section

open MeasureTheory Set Metric Real Filter ProbabilityTheory Topology
open scoped Distributions ENNReal CompactlySupported NNReal

namespace DOZZ.Proofs

/-- The inverse circle potential in coordinates that are regular at zero. -/
def inversionCirclePotential (y : ℂ) (s : ℝ) (x : ℂ) : ℝ :=
  -Real.log (max ‖1 - x * y‖ (Real.exp (-s) * ‖x‖)) +
    Real.log (normPlus x) + CirclePotential.regAvg y s

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (y : ℂ)
  (hX : IsEquatorGFF P X) {V : Set ℂ} {r : ℝ} {x : ℂ} {s m : ℝ} {Xc : Ω → ℂ → ℝ → ℝ} {R : ℝ}
  (hXc : IsCircleAverage P X Xc) {U : Set ℂ} (hxlo : 2 * m ≤ ‖x‖) (γ : ℝ) (hm : 0 < m)
  (hxhi : ‖x‖ ≤ R) (hR : 0 ≤ R) (hr : 0 ≤ r) (hs : 0 ≤ s)

/-- The clipped argument never vanishes, including at zero. -/
theorem inversionCirclePotential_clip_pos :
    0 < max ‖1 - x * y‖ (Real.exp (-s) * ‖x‖) := by
  by_cases hx : x = 0
  · simp [hx]
  positivity

/-- Away from zero the continuous extension is the literal inverted circle potential. -/
theorem inversionCirclePotential_eq_innerPot (hx : x ≠ 0) :
    inversionCirclePotential y s x = CirclePotential.innerPot y s x⁻¹ := by
  have hn  := norm_pos_iff.mpr hx
  have hp : 0 < normPlus x := lt_of_lt_of_le one_pos (le_max_left ..)
  unfold inversionCirclePotential CirclePotential.innerPot
  rw [show max _ (Real.exp (-s)) =
      max ‖1 - x * y‖ (Real.exp (-s) * ‖x‖) / ‖x‖ by
      rw [show ‖x⁻¹ - y‖ = ‖1 - x * y‖ / ‖x‖ by
          have hm : x * (x⁻¹ - y) = 1 - x * y := by
            field_simp
          grind [norm_mul], ← max_div_div_right hn.le, mul_div_cancel_right₀ _ hn.ne'], Real.log_div (by positivity) hn.ne',
    normPlus_inv_identity hx, Real.log_div hp.ne' hn.ne']
  ring

include hm

/-- Fine target circles approach the fixed source-circle potential with an explicit uniform
error. The source center is arbitrary; only the target chart needs a lower norm bound. -/
theorem inversion_circleAverage_fixed_source_error_le {ε : ℝ} (hε : 0 < ε) (hsmall : m + ε ≤ ‖x‖) :
    |circleAverage (fun u => CirclePotential.innerPot y s u⁻¹) x ε - CirclePotential.innerPot y s x⁻¹| ≤
       (Real.exp s + 1) / m ^ 2  * ε := by
  have hnorm : ∀ u ∈ sphere x |ε|, m ≤ ‖u‖ := by
    grind [norm_sub_le, sub_sub_cancel, mem_sphere_iff_norm]
  apply CirclePotential.abs_circleAverage_sub_le ((CirclePotential.continuous_innerPot ..).comp_continuousOn
                                    (continuousOn_inv₀.mono (by
                                    intro u hu
                                    apply norm_pos_iff.mp <;> grind))).circleIntegrable'
  intro u hu
  have ht : |CirclePotential.innerPot y s u⁻¹ - CirclePotential.innerPot y s x⁻¹| ≤  (Real.exp s + 1) / m ^ 2  * ‖u - x‖ := by
      have hu  :=  hnorm u hu 
      have hx : m ≤ ‖x‖ :=  by linarith 
      have hu0  := norm_pos_iff.mp (hm.trans_le hu)
      have hx0  := norm_pos_iff.mp (hm.trans_le hx)
      have hlog := CirclePotential.abs_log_max_sub_le u⁻¹ y x⁻¹ (Real.exp_pos (-s))
      have hpin := CirclePotential.abs_log_normPlus_sub_le u⁻¹ x⁻¹
      have he : CirclePotential.innerPot y s u⁻¹ - CirclePotential.innerPot y s x⁻¹ =
          -(Real.log (max ‖u⁻¹ - y‖ (Real.exp (-s))) -
            Real.log (max ‖x⁻¹ - y‖ (Real.exp (-s)))) +
          (Real.log (normPlus u⁻¹) - Real.log (normPlus x⁻¹)) := by
        unfold CirclePotential.innerPot
        ring
      have hdist : ‖u⁻¹ - x⁻¹‖ ≤ ‖u - x‖ / m ^ 2 := by
        rw [complexInv_distance_of_ne_zero hu0 hx0]
        apply div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hm)
        nlinarith
      rw [he]
      calc
        _ ≤ ‖u⁻¹ - x⁻¹‖ / Real.exp (-s) + ‖u⁻¹ - x⁻¹‖ := (abs_add_le _ _).trans (by grind)
        _ = (Real.exp s + 1) * ‖u⁻¹ - x⁻¹‖ := by
          grind [Real.exp_neg]
        _ ≤ _ := (mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq (by ring)
  simp_all [abs_of_pos hε]

/-- The transformed fine-circle/source-coarse covariance and the pulled-source covariance
have the same fixed-coarse limit, with error linear in the fine cutoff. -/
theorem inversion_mixed_fixed_coarse_difference_le (hsmall : m + Real.exp (-r) ≤ ‖x‖) :
    |circleAverage (fun u => CirclePotential.innerPot y s u⁻¹) x (Real.exp (-r)) -
      circleKernel x⁻¹ r y s| ≤
      ((Real.exp s + 1) / m ^ 2 + (Real.exp s + 1)) * Real.exp (-r) := by
  have ht := inversion_circleAverage_fixed_source_error_le (s := s) y hm (Real.exp_pos _) hsmall
  have ho := abs_circleKernel_sub_integral_gffKernel_le x⁻¹ y r s
  rw [CirclePotential.integral_gffKernel_circleMeasure] at ho
  exact (abs_sub_le _ (CirclePotential.innerPot y s x⁻¹) _).trans ((add_le_add ht ((abs_sub_comm _ _).trans_le ho)).trans_eq (by ring))

include hR

/-- Norm bounds on an annulus control the absolute logarithmic norm. -/
theorem inversion_log_norm_bound_on_annulus {u : ℂ} (hlo : m ≤ ‖u‖) (hhi : ‖u‖ ≤ R + 1) :
    |Real.log ‖u‖| ≤ |Real.log m| + Real.log (R + 1) := by
  have hloglo  := Real.log_le_log hm hlo
  have hloghi  :=
    Real.log_le_log (hm.trans_le hlo) hhi
  grind [Real.log_nonneg]

include hxlo hxhi hr hs

/-- Fine target and pulled-source circles obey one common logarithmic covariance estimate
throughout a bounded annulus, including equal centers. -/
theorem inversion_mixed_log_bound_on_annulus (hylo : 2 * m ≤ ‖y‖) (hyhi : ‖y‖ ≤ R) (hε : Real.exp (-r) ≤ min m 1) :
    |circleAverage (fun u => CirclePotential.innerPot y⁻¹ s u⁻¹) x (Real.exp (-r)) -
      Real.log (1 / max ‖x - y‖ (max (Real.exp (-r)) (Real.exp (-s))))| ≤
       2 * (|Real.log m| + Real.log (R + 1)) + 2  +
        (Real.log 3 + 2 * Real.log (1 + R)) := by
  apply  show ∀ (hcircle : ∀ u ∈ sphere x (Real.exp (-r)), u ≠ 0 ∧ |Real.log ‖u‖| ≤  |log m| + log (R + 1) ), |circleAverage _ x _ - Real.log _| ≤  2 * (|log m| + log _) + 2  + (Real.log 3 + 2 * Real.log _) by
      have hy :=  norm_pos_iff.mp (by linarith) 
      have hylog :=  inversion_log_norm_bound_on_annulus hm hR (by linarith) (by linarith) 
      intro hcircle
      have hU : sphere x |Real.exp (-r)| ⊆ ({0})ᶜ := by
        intro u hu
        simp_all
      have hf  :=
        ((CirclePotential.continuous_innerPot y⁻¹ s).comp_continuousOn
          (continuousOn_inv₀.mono hU)).circleIntegrable'
      have hcomp : |circleAverage (fun u => CirclePotential.innerPot y⁻¹ s u⁻¹) x (Real.exp (-r)) -
          circleAverage (CirclePotential.innerPot y s) x (Real.exp (-r))| ≤ 2 * (|log m| + log (R + 1)) + 2 := by
        apply abs_circleAverage_sub_circleAverage_le hf
          (CirclePotential.continuous_innerPot y s).continuousOn.circleIntegrable'
        intro u hu
        obtain ⟨hu0, hulog⟩ := hcircle u (by
          simp_all)
        have hlog : |Real.log (‖u‖ * ‖y‖)| ≤ 2 * (|log m| + log (R + 1)) := by
          grind [Real.log_mul]
        have hexp : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        exact (show |CirclePotential.innerPot y⁻¹ s u⁻¹ - CirclePotential.innerPot y s u| ≤ |Real.log (‖u‖ * ‖y‖)| + 2 * Real.exp (-s) by
            rw [inversion_innerPot_eq hu0 hy s]
            unfold CirclePotential.innerPot
            rw [show -Real.log _ +
                  Real.log _ + Real.log _ +
                  (CirclePotential.regAvg _ s - Real.log _) -
                  (-Real.log _ + Real.log _ + CirclePotential.regAvg y s) =
                -(Real.log _ -
                  Real.log (max ‖u - y‖ (Real.exp (-s)))) +
                (CirclePotential.regAvg _ s - Real.log (normPlus y⁻¹)) -
                  (CirclePotential.regAvg y s - Real.log (normPlus y)) by ring]
            calc
              _ ≤ |-(Real.log (max ‖u - y‖ (Real.exp (-s) * (‖u‖ * ‖y‖))) -
                  Real.log (max ‖u - y‖ (Real.exp (-s)))) +
                  (CirclePotential.regAvg y⁻¹ s - Real.log (normPlus y⁻¹))| +
                  |CirclePotential.regAvg y s - Real.log (normPlus y)| := by
                grind
              _ ≤ |Real.log (max ‖u - y‖ (Real.exp (-s) * (‖u‖ * ‖y‖))) -
                  Real.log (max ‖u - y‖ (Real.exp (-s)))| +
                  |CirclePotential.regAvg y⁻¹ s - Real.log (normPlus y⁻¹)| +
                  |CirclePotential.regAvg y s - Real.log (normPlus y)| := by
                grind
              _ ≤ _ := (add_le_add (add_le_add (inversion_logmax_mul_scale_bound (by positivity)
                                    (by positivity) (by positivity)) (CirclePotential.abs_circleAverage_log_normPlus_sub_le (by positivity) y⁻¹)) (CirclePotential.abs_circleAverage_log_normPlus_sub_le (by positivity) y)).trans_eq (by ring)).trans (by linarith)
      have hstandard := abs_circleKernel_sub_log_le R hR x y hxhi hyhi r s hr hs
      grind [CirclePotential.circleKernel_eq] 
  intro u hu
  have hux : ‖u - x‖ = Real.exp (-r) := by
    simp_all
  have hulo : m ≤ ‖u‖ := by
    grind [norm_sub_le, sub_sub_cancel]
  exact ⟨norm_pos_iff.mp (hm.trans_le hulo),
    inversion_log_norm_bound_on_annulus hm hR hulo (by
      grind [norm_add_le, add_sub_cancel])⟩

/-- The same annular bound controls a fine transformed circle against the source coarse
barrier at the same target center. -/
theorem inversion_mixed_coarse_center_bound_on_annulus (hε : Real.exp (-s) ≤ min m 1) (hscales : Real.exp (-s) ≤ Real.exp (-r)) :
    |circleAverage (fun u => CirclePotential.innerPot x⁻¹ r u⁻¹) x (Real.exp (-s)) - r| ≤
       2 * (|Real.log m| + Real.log (R + 1)) + 2  +
        (Real.log 3 + 2 * Real.log (1 + R)) := by
  simpa only [sub_self, norm_zero, max_eq_right hscales,
    max_eq_right (Real.exp_pos (-r)).le, show Real.log (1 / Real.exp (-r)) = r by simp] using  inversion_mixed_log_bound_on_annulus _ hxlo hm hxhi hR hs hr hxlo hxhi hε

omit hxlo hxhi hr hs

omit hm hR in
include hX hXc in
/-- The same mixed identity in the second-moment and angular-average form used by the
admissible-regularization compatibility bounds. -/
theorem inversionCircle_source_gaussianCovariance (hsmall : 2 * Real.exp (-r) < ‖x‖) {Z : Ω → ℝ} (hZ : MemLp Z 2 P) {f : ℕ → TestFn} (hf : ∀ n, tsupport (f n : ℂ → ℝ) ⊆ inversionChart) (hgap : Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 0)) (hlim : Tendsto (fun n => eLpNorm (fun ω =>
      X ω (inversionTest (f n) (hf n)) - Z ω) 2 P) atTop (𝓝 0)) :
    gaussianCovariance P (fun ω => Xc ω y s) Z =
      Real.circleAverage (fun u => CirclePotential.innerPot y s u⁻¹) x (Real.exp (-r)) := by
  let  := hX.1
  obtain ⟨_hg, hmeanXc⟩ := circleAverage_isGaussianProcess P X Xc hX hXc
  rw [show gaussianCovariance P _ Z =
      covariance (fun ω => Xc ω y s) Z P by simp only [gaussianCovariance, covariance, integral_eq_zero_of_eLpNorm_sub
                                                                                          (fun n => equatorGFF_test_memLp X hX _) hZ
                                                                                          (fun n => equatorGFF_test_integral X hX _) hlim, hmeanXc, sub_zero], show covariance (fun ω => Xc ω y s) Z P = ∫ u, CirclePotential.innerPot y s u⁻¹ ∂circleMeasure x r by
      let  := hX.1
      obtain ⟨g, hg, hggap, hweak⟩ := (show ∃ f : ℕ → TestFn, (∀ n, tsupport (f n : ℂ → ℝ) ⊆ inversionChart) ∧ Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 0) ∧ ∀ k : ℂ → ℝ, Continuous k → Tendsto (fun n => ∫ z, f n z * k z) atTop (𝓝 (∫ z, k z ∂circleMeasure x r)) by
          let R := ‖x‖ + 2 * Real.exp (-r)
          have hU n : tsupport (circleAnnularDensity x r n) ⊆ inversionChart := by
            intro z hz
            change z ≠ 0
            intro hz0
            have ht := Metric.mem_closedBall.mp (tsupport_circleAnnularDensity_subset_centered (x := x) r n hz)
            simp only [hz0, dist_zero_left] at ht
            linarith
          have hc n : HasCompactSupport _ :=
            (isCompact_closedBall _ R).of_isClosed_subset isClosed_closure
              (tsupport_circleAnnularDensity_subset x r n)
          choose a ha hab hag haU using fun n => exists_inversion_test_mask (hc n) (hU n)
          have hex n := exists_testFn_tendsto_densityCircleGap x r (by positivity) (continuous_circleAnnularDensity x r n) (tsupport_circleAnnularDensity_subset x r n)
          choose F hFs hFa _hFg using hex
          have hchoose (n : ℕ) : ∃ m : ℕ, 1 / ((m : ℝ) + 2) < _ := ((show Tendsto _ atTop _ by
                                                                                     convert (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
                                                                                       (tendsto_add_atTop_nat 2) using 1
                                                                                     grind).eventually (gt_mem_nhds (by positivity : 0 < 1 / ((n : ℝ) + 2) ^ 3))).exists
          choose m hm using hchoose
          let f : ℕ → TestFn := fun n =>
            ⟨fun z => F n (m n) z * a n z, (F n (m n)).contDiff.mul (ha n),
              (F n (m n)).hasCompactSupport.mul_right, Set.subset_univ _⟩
          have hs n : tsupport (f n : _) ⊆ Metric.closedBall _ (R + 1) :=
            tsupport_mul_subset_left.trans (hFs n _)
          have he n z : |f n z - circleAnnularDensity x r n z| < 1 / ((n : ℝ) + 2) ^ 3 := by
            change |F n _ z * a n z - circleAnnularDensity x r n z| < _
            rw [← show circleAnnularDensity x r n z * a n z = circleAnnularDensity x r n z by
                by_cases hz : z ∈ tsupport (circleAnnularDensity x r n)
                · grind
                · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul], ← sub_mul, abs_mul, abs_of_nonneg (hab n z).1]
            exact (mul_le_of_le_one_right (abs_nonneg _) (hab n z).2).trans_lt
              ((hFa n _ z).trans (hm n))
          refine ⟨f, fun n => tsupport_mul_subset_right.trans (haU n),
            tendsto_circleEnergyGap_of_cubic_approx x r hs he, ?_⟩
          intro k hk
          exact tendsto_integral_testFn_mul_of_circleAnnular_approx (R := R + 1) x r f (fun n => by positivity) (by
            simpa only [div_pow, one_pow, zero_pow (by norm_num : 3 ≠ 0)] using (show Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) by
                                                                              convert (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
                                                                                (tendsto_add_atTop_nat 2) using 1
                                                                              grind).pow 3) (by positivity) (fun n => (subset_tsupport _).trans (hs n)) (fun n => (support_circleAnnularDensity_subset x r n).trans
              (Metric.closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one))) (fun n z => (he n z).le) hk)
      have hfLp n := equatorGFF_test_memLp X hX (inversionTest (f n) (hf n))
      have he n : covariance (fun ω => Xc ω y s)
          (fun ω => X ω (inversionTest (g n) (hg n))) P =
          ∫ u, g n u * inversionCirclePotential y s u := by
        rw [show ∀ (y : ℂ) (s : ℝ) (f : TestFn) (hf : tsupport (f : ℂ → ℝ) ⊆ inversionChart), covariance (fun ω => Xc ω y s) (fun ω => X ω (inversionTest f hf)) P = ∫ x, f x * CirclePotential.innerPot y s x⁻¹ by
            intro y s f hf
            rw [(fun x r g => circleAverage_test_covariance x hX r hXc g), circleCross_inversionTest]]
        apply integral_congr_ae
        filter_upwards [volume.ae_ne 0] with u hu
        rw [inversionCirclePotential_eq_innerPot (s := s) y hu]
      refine (tendsto_nhds_unique ((tendsto_covariance_of_eLpNorm_sub
                           (fun _ => hXc.2.1 y s)
                           (fun n => equatorGFF_test_memLp X hX _)
                           (hXc.2.1 y s) hZ (by simp) (tendsto_eLpNorm_sub_of_L2_versions (fun n => (equatorGFF_test_memLp X hX _).coeFn_toLp.symm) hZ.coeFn_toLp.symm (by
          let U n := (equatorGFF_test_memLp X hX (inversionTest (g n) (hg n))).toLp fun ω => X ω (inversionTest (g n) (hg n))
          let V n := (equatorGFF_test_memLp X hX (inversionTest (f n) (hf n))).toLp fun ω => X ω (inversionTest (f n) (hf n))
          rw [Metric.tendsto_nhds]
          intro ε hε
          let η := ε / 4
          have hη : 0 < η := by positivity
          have hδ : 0 < η ^ 2 / 8 := by positivity
          obtain ⟨m, hm⟩ := ((hgap.eventually (gt_mem_nhds hδ)).and (((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n ω => (X ω) (inversionTest (f n) (hf n))) hfLp Z hZ).mpr hlim).eventually (Metric.ball_mem_nhds ((MemLp.toLp Z hZ) : Lp ℝ 2 P) (by positivity)) : ∀ᶠ m in atTop, dist _ ((MemLp.toLp Z hZ) : Lp ℝ 2 P) < ε / 2)).exists
          filter_upwards [(hggap.eventually (gt_mem_nhds hδ) : ∀ᶠ n in atTop, circleEnergyGap x r _ < η ^ 2 / 8)] with n hqn
          have hnorm : dist (U n) (V m) < η := by
            dsimp [U, V]
            rw [equatorGFF_inversion_testL2_dist hX, dist_eq_norm]
            have heq := equatorGFF_testL2_sub_norm_sq _ hX (g n) (f m)
            have hbound := gffCov_sub_le_circleEnergyGaps x r (g n) (f m)
            nlinarith
          have htriangle : dist _ ((MemLp.toLp Z hZ) : Lp ℝ 2 P) ≤ dist (U n) _ + dist (V m) ((MemLp.toLp Z hZ) : Lp ℝ 2 P) :=
            dist_triangle _ _ _
          grind))).congr' (Eventually.of_forall he))
    (hweak _ (by
          have hclip : Continuous (fun x : ℂ => max ‖1 - x * y‖ (Real.exp (-s) * ‖x‖)) :=
            (continuous_const.sub (continuous_id.mul continuous_const)).norm.max
              (continuous_const.mul continuous_norm)
          exact ((hclip.log (fun x => (inversionCirclePotential_clip_pos (s := s) (x := x) y).ne')).neg.add
            continuous_log_normPlus).add continuous_const))).trans (integral_congr_ae ?_)
      filter_upwards [ae_norm_sub_center_circleMeasure x r] with u hu
      apply inversionCirclePotential_eq_innerPot
      intro hu0
      have h := hu
      simp only [hu0, zero_sub, norm_neg] at h
      linarith [Real.exp_pos (-r)], integral_circleMeasure_eq_circleAverage]
  exact (CirclePotential.continuous_innerPot y s).measurable.comp measurable_inv

/-- Both separated kernel differences converge uniformly on every bounded annulus. -/
theorem inversion_separated_kernel_uniform {d η : ℝ} (hd : 0 < d) (hη : 0 < η) :
    ∃ δ , 0 < δ ∧ ∀ r s ,
      Real.exp (-r) ≤ δ → Real.exp (-s) ≤ δ → ∀ x y ,
      2 * m ≤ ‖x‖ → 2 * m ≤ ‖y‖ → ‖x‖ ≤ R → ‖y‖ ≤ R → d ≤ ‖x - y‖ →
      |circleAverage (fun u => CirclePotential.innerPot y⁻¹ s u⁻¹) x (Real.exp (-r)) -
        circleKernel x⁻¹ r y⁻¹ s| < η ∧
      |circleKernel x r y s - circleKernel x⁻¹ r y⁻¹ s| < η := by
  let A := (R + 1) ^ 2 + 1
  have hA1 : 1 ≤ A := by bound
  let δ := min (m / 2) (min 1 (min (d / (2 * A)) (η / 8)))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, ?_⟩
  intro r s hr hs x y hxlo hylo hxhi hyhi hdist
  have hδm : δ ≤ _ := min_le_left _ _
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (by simp)
  have hx : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hy : y ≠ 0 := norm_pos_iff.mp (by linarith)
  have hδA : 2 * δ * A ≤ d := by
    have ht := (le_div_iff₀ (by positivity : 0 < 2 * A)).mp ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)) : δ ≤ d / (2 * A))
    linarith
  have hproduct : (‖x‖ + Real.exp (-r)) * ‖y‖ ≤ A - 1 := by
    nlinarith
  have hmixed : Real.exp (-s) * ((‖x‖ + Real.exp (-r)) * ‖y‖) ≤
      ‖x - y‖ - Real.exp (-r) := by
    have hp := mul_le_mul hs hproduct (by positivity) hδ.le
    linarith
  have ht : |circleAverage (fun u => CirclePotential.innerPot y⁻¹ s u⁻¹) x (Real.exp (-r)) - circleKernel x⁻¹ r y⁻¹ s| ≤ 2 * (Real.exp (-r) + Real.exp (-s)) ∧ |circleKernel x r y s - circleKernel x⁻¹ r y⁻¹ s| ≤ 2 * (Real.exp (-r) + Real.exp (-s)) := by
      have hsmall : Real.exp (-r) < ‖x‖ := (by linarith)
      have htarget : Real.exp (-r) + Real.exp (-s) ≤ ‖x - y‖ := (by nlinarith)
      have hmix : |circleAverage (fun u => CirclePotential.innerPot y⁻¹ s u⁻¹) x (Real.exp (-r)) - gffKernel x y| ≤ Real.exp (-s) + Real.exp (-r) := by
          have hmixed : |circleAverage (fun u => CirclePotential.innerPot y⁻¹ s u⁻¹) x (rexp (-r)) - circleAverage (fun u => gffKernel u y) x (rexp (-r))| ≤ Real.exp (-s) := by
              have hU : sphere x |(rexp (-r))| ⊆ ({0})ᶜ := by
                intro u hu hu0
                simp_all
              apply abs_circleAverage_sub_circleAverage_le ((CirclePotential.continuous_innerPot _ s).comp_continuousOn
                                                              (continuousOn_inv₀.mono hU)).circleIntegrable' (((circleIntegrable_log_norm_sub_const (rexp (-r))).neg.add continuous_log_normPlus.continuousOn.circleIntegrable').add
                                                                                                          (by simp))
              intro u hu
              have hux : ‖u - x‖ = (rexp (-r)) := by
                simp_all
              apply (show ∀ (hsep : Real.exp (-s) * (‖u‖ * ‖y‖) ≤ ‖u - y‖), |CirclePotential.innerPot y⁻¹ s u⁻¹ - gffKernel u y| ≤ Real.exp (-s) by
                  intro hsep
                  simpa only [max_eq_left hsep, gffKernel] using  (show |CirclePotential.innerPot y⁻¹ s u⁻¹ - (-Real.log (max ‖u - y‖ (Real.exp (-s) * (‖u‖ * ‖y‖))) + Real.log (normPlus u) + Real.log (normPlus y))| ≤ Real.exp (-s) by
                      grind [CirclePotential.regAvg, inversion_innerPot_eq, add_sub_cancel_left, CirclePotential.abs_circleAverage_log_normPlus_sub_le, Real.exp_pos]))
              exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by
                  have h := norm_add_le x (u - x)
                  grind) (norm_nonneg _))
                      (by positivity)).trans (hmixed.trans (by
                  have h := norm_sub_le_norm_sub_add_norm_sub x u y
                  grind [norm_sub_rev]))
          have hpoint : |circleAverage (fun u => gffKernel u y) x (Real.exp (-r)) -
              gffKernel x y| ≤ Real.exp (-r) := by
            rw [show circleAverage _ x _ =
                gffKernel x y + (CirclePotential.regAvg x r - Real.log (normPlus x)) by
                rw [← integral_circleMeasure_eq_circleAverage (x := x) (r := r)
                  (f := fun u => gffKernel u y) (by fun_prop [gffKernel, normPlus])]
                simp_rw [gffKernel_comm]
                rw [CirclePotential.integral_gffKernel_circleMeasure]
                unfold CirclePotential.innerPot gffKernel
                grind [norm_sub_rev, exp_pos]]
            grind [CirclePotential.regAvg, add_sub_cancel_left, CirclePotential.abs_circleAverage_log_normPlus_sub_le, Real.exp_pos]
          grind
      have hsrc := abs_circleKernel_sub_gffKernel_le _ _ r s (by
rw [complexInv_distance_of_ne_zero hx hy]
apply (le_div_iff₀ (by positivity)).mpr
exact (mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity)).trans (hδA.trans hdist))
      rw [gffKernel_inv hx hy (by
          intro h
          have hz : ‖x - y‖ = 0 := by simp_all
          grind)] at hsrc
      have htgt := abs_circleKernel_sub_gffKernel_le x y r s htarget
      grind
  grind

include hX hXc in
/-- The actual inverted-test circle limits are compatible with the pulled source circles on
any bounded annular chart. Every clause is uniform on compact subsets of that chart. -/
theorem inversionCircle_compatible_of_coupled_limits {f : (ℂ × ℝ) → ℕ → TestFn} (hf : ∀ p n, tsupport (f p n : ℂ → ℝ) ⊆ inversionChart) {Z : Ω → ℂ → ℝ → ℝ} (hgap : ∀ p, Tendsto (fun n => circleEnergyGap p.1 p.2 (f p n)) atTop (𝓝 0)) (hmem : ∀ x r, MemLp (fun ω => Z ω x r) 2 P) (hlim : ∀ p, Tendsto (fun n => eLpNorm (fun ω =>
      X ω (inversionTest (f p n) (hf p n)) - Z ω p.1 p.2) 2 P) atTop (𝓝 0)) (hcov : ∀ x y r s, gaussianCovariance P (fun ω => Z ω x r) (fun ω => Z ω y s) =
      circleKernel x r y s) (hU : ∀ x ∈ U, 2 * m ≤ ‖x‖ ∧ ‖x‖ ≤ R) :
    IsCompatibleAdmissibleRegularizations P U 1 (min (m / 2) 1)
      (fun ω ε x => Xc ω x⁻¹ (Real.log (1 / ε)))
      (fun ω ε x => Z ω x (Real.log (1 / ε))) := by
  let e := min (m / 2) 1
  have he1 : e ≤ 1 := min_le_right _ _
  have hexp {ε : ℝ} (hε : 0 < ε)  :=
    exp_neg_log_one_div hε
  have hlog {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)  :=
    log_one_div_nonneg_of_le_one hε hε1
  have hsrc x y r s  :=
    isCircleAverage_covariance hX x⁻¹ hXc r y⁻¹ s
  have hsym x y r s : circleKernel x r y s = circleKernel y s x r := by
    unfold circleKernel
    rw [← isCircleAverage_covariance hX x hXc r y s,
      ← isCircleAverage_covariance hX y hXc s x r]
    exact DOZZ.Assembly.gaussianCovariance_comm P _ _
  have hmix {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδe : δ ≤ e)
      x y (hy : y ∈ U) :
      gaussianCovariance P (fun ω => Xc ω x⁻¹ (Real.log (1 / ε)))
        (fun ω => Z ω y (Real.log (1 / δ))) =
      circleAverage (fun u => CirclePotential.innerPot x⁻¹ (Real.log (1 / ε)) u⁻¹) y δ := by
    have ht := inversionCircle_source_gaussianCovariance (s := Real.log (1 / ε)) (x := y) (r := Real.log (1 / δ)) x⁻¹ hX hXc (by grind) (hmem _ _) (hf (y, Real.log (1 / δ))) (hgap _) (hlim _)
    grind
  let C := (2 * (|Real.log m| + Real.log (R + 1)) + 2) +
    (Real.log 3 + 2 * Real.log (1 + R))
  have hC : 0 ≤ C := by
    bound
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n q _hq
    exact inversionCircle_source_jointly_gaussian hX _ (fun i => hmem _ _) (fun i => f ((q i).2.2, Real.log (1 / (q i).2.1))) (fun i => hf _) (fun i => hlim _) hXc (q := fun i => ((q i).1, ((q i).2.2)⁻¹, Real.log (1 / (q i).2.1)))
  · intro K _hK hKU
    refine ⟨C, hC, ?_⟩
    intro ε δ hε hε1 hδ hδe x hx y hy
    rw [hmix hε hδ hδe x y (hKU hy)]
    simpa only [hexp hδ, hexp hε, norm_sub_rev y x, max_comm δ ε] using (inversion_mixed_log_bound_on_annulus _ (hU y (hKU hy)).1 hm (hU y (hKU hy)).2 hR (hlog hδ (hδe.trans he1)) (hlog hε hε1) (hU x (hKU hx)).1 (hU x (hKU hx)).2 (show Real.exp _ ≤ min m 1 by
                                                                  grind))
  · intro K _hK hKU
    refine ⟨C, hC, ?_⟩
    intro k _hk ε hε hεb x hx
    have hεe := hεb.trans (min_le_left _ _)
    rw [hmix (Real.exp_pos _) hε hεe x x (hKU hx)]
    rw [log_one_div_exp_neg_eq]
    have ht := inversion_mixed_coarse_center_bound_on_annulus (hU x (hKU hx)).1 hm (hU x (hKU hx)).2 hR (Nat.cast_nonneg k) (hlog hε (hεe.trans he1)) (show Real.exp _ ≤ min m 1 by
        rw [hexp hε]; exact le_min (by linarith only [hεe, (min_le_left _ _ : e ≤ m / 2), hm]) (hεe.trans he1)) (by rw [hexp hε]; exact hεb.trans (min_le_right _ _))
    grind
  · intro K _hK hKU d hd η hη
    obtain ⟨δ, hδ, hb⟩ := inversion_separated_kernel_uniform hm hR hd hη
    refine ⟨δ, hδ, ?_⟩
    intro ε δ' hε hεb hδ' hδ'b x hx y hy hdist
    rw [hmix hε hδ' (hδ'b.trans ((min_le_right _ _).trans (min_le_right _ _))) x y (hKU hy), hsrc, hcov]
    have ht := hb _ _
      (by rw [hexp hδ']; exact hδ'b.trans (min_le_left _ _))
      (by rw [hexp hε]; exact hεb.trans (min_le_left _ _))
      y x (hU y (hKU hy)).1 (hU x (hKU hx)).1
      (hU y (hKU hy)).2 (hU x (hKU hx)).2 (by simpa only [norm_sub_rev] using hdist)
    rw [hexp hδ', hsym _ _ _ _,
      hsym y x _ _] at ht
    exact ht
  · intro K _hK hKU k _hk η hη
    obtain ⟨δ, hδ, hb⟩ := (show ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 < ε → ε ≤ δ → ∀ x : ℂ, 2 * m ≤ ‖x‖ → ∀ y : ℂ, |circleAverage (fun u => CirclePotential.innerPot y k u⁻¹) x ε - circleKernel x⁻¹ (Real.log (1 / ε)) y k| < η by
        let C := (Real.exp k + 1) / m ^ 2 + (Real.exp k + 1)
        have hC : 0 < C := by positivity
        refine ⟨min m (η / (2 * C)), lt_min hm (by positivity), ?_⟩
        intro ε hε hεδ x hx y
        have hεm  := hεδ.trans (min_le_left _ _)
        have hεη  := hεδ.trans (min_le_right _ _)
        have hexp : Real.exp (-Real.log (1 / ε)) = ε := by
          rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε]
        have hsmall : m + Real.exp (-Real.log (1 / ε)) ≤ ‖x‖ := by
          linarith
        have ht := inversion_mixed_fixed_coarse_difference_le (s := k) y hm hsmall
        rw [hexp] at ht
        have hbound : _ ≤ η / 2 := (mul_le_mul_of_nonneg_left hεη hC.le).trans_eq (by field_simp)
        linarith)
    refine ⟨δ, hδ, ?_⟩
    intro ε hε hεb x hx y hy
    rw [DOZZ.Assembly.gaussianCovariance_comm P fun ω => Z ω x (Real.log (1 / ε))]
    rw [hmix (Real.exp_pos _) hε (hεb.trans ((min_le_right _ _).trans (min_le_right _ _))) y x (hKU hx), hsrc]
    rw [log_one_div_exp_neg_eq]
    exact hb ε hε (hεb.trans (min_le_left _ _)) x (hU x (hKU hx)).1 _

omit hm hR

/-- Admissibility restricts to any open subchart with the same density and cutoff ceiling. -/
theorem isAdmissibleLogRegularization_on_subchart {dens : ℂ → ℝ} {ε₀ : ℝ} {Y : Ω → ℝ → ℂ → ℝ} (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsAdmissibleLogRegularization P V dens ε₀ Y := by
  refine
    { measurableAtScale := hY.measurableAtScale
      openChart := hV
      densityContinuous := hY.densityContinuous.mono hVU
      densityPositive := fun x hx => hY.densityPositive x (hVU hx)
      cutoffPositive := hY.cutoffPositive
      gaussian := hY.gaussian
      covarianceBound := fun K hK hKV => hY.covarianceBound K hK (hKV.trans hVU)
      coarseVarianceBound := fun K hK hKV => hY.coarseVarianceBound K hK (hKV.trans hVU)
      coarseMixedBound := fun K hK hKV => hY.coarseMixedBound K hK (hKV.trans hVU)
      offDiagonalLimit := ?_
      fixedCoarseLimit := ?_ }
  · obtain ⟨H, hH, hb⟩ := hY.offDiagonalLimit
    exact ⟨H, hH.mono (Set.prod_mono hVU hVU), fun K hK hKV => hb K hK (hKV.trans hVU)⟩
  · obtain ⟨C, hb⟩ := hY.fixedCoarseLimit
    exact ⟨C, fun K hK hKV => hb K hK (hKV.trans hVU)⟩

/-- Matching the reference measure and fields makes the two regularized test masses agree under
an open partial homeomorphism. -/
theorem regularizedLogChaosTestMass_coordinate_change [IsProbabilityMeasure P] {densU densV : ℂ → ℝ} {εU : ℝ} (εV : ℝ) {YU : Ω → ℝ → ℂ → ℝ} (YV : Ω → ℝ → ℂ → ℝ) (hYU : IsAdmissibleLogRegularization P U densU εU YU) (hYV : IsAdmissibleLogRegularization P V densV εV YV) {φ : OpenPartialHomeomorph ℂ ℂ} (hφU : φ.source = U) (hφV : φ.target = V) (hReference : logRegularizationReference V densV =
      (logRegularizationReference U densU).map φ) (hField : ∀ ω ε, ∀ y ∈ V, YV ω ε y = YU ω ε (φ.symm y)) {f : BoundedContinuousFunction ℂ ℝ} (hfCompact : HasCompactSupport f) (hfV : tsupport f ⊆ V) :
    ∃ g : BoundedContinuousFunction ℂ ℝ,
      HasCompactSupport g ∧ tsupport g ⊆ U ∧
      (∀ x ∈ U, g x = f (φ x)) ∧ (∀ x ∉ U, g x = 0) ∧
      ∀ r ω, regularizedLogChaosTestMass P V densV YV γ r ω f =
        regularizedLogChaosTestMass P U densU YU γ r ω g := by
  classical
  obtain ⟨g, hgCompact, hgU, hgOn, hgOff⟩ :=
     show ∃ g : BoundedContinuousFunction ℂ ℝ, HasCompactSupport (g : ℂ → ℝ) ∧ tsupport (g : ℂ → ℝ) ⊆ U ∧ (∀ x ∈ U, g x = f (φ x)) ∧  ∀ x ∉ U, g x = 0  by
      classical
      let K  := φ.symm '' tsupport f
      have hKcompact : IsCompact K := hfCompact.image_of_continuousOn (φ.symm.continuousOn.mono (by
                                  simp_all))
      have hKU : K ⊆ U := by
        rintro x ⟨y, hy, rfl⟩
        have hyV : y ∈ φ.target := by grind
        have hySource := φ.map_target hyV
        grind
      let g (x : ℂ) := if x ∈ U then f (φ x) else 0
      have hsupport : Function.support g ⊆ K := by
        intro x hx
        by_cases hxU : x ∈ U
        · have hφx  :=
            subset_tsupport _ (Function.mem_support.mpr (by simpa [g, hxU, Function.mem_support] using hx))
          exact ⟨φ x, hφx, by
            simp_all⟩
        · simp [g, hxU] at hx
      have htsupport : tsupport g ⊆ K := closure_minimal hsupport hKcompact.isClosed
      have hgcont : Continuous g := by
        refine continuous_iff_continuousAt.mpr fun x => ?_
        by_cases hxU : x ∈ U
        · have hnear  := (show IsOpen U by simpa [hφU] using φ.open_source).mem_nhds hxU
          have hct := (f.continuous.continuousOn.comp (by
                         simpa [hφU] using φ.continuousOn) (by
                         intro y hy
                         have hySource : y ∈ φ.source := by grind
                         have hφy := φ.map_source hySource
                         exact hφy)).continuousAt hnear
          exact hct.congr (show  g  =ᶠ[𝓝 x] fun y => f _ by
              filter_upwards [hnear] with y hy
              grind).symm
        · have hnear  := hKcompact.isClosed.isOpen_compl.mem_nhds fun hxK => hxU (hKU hxK)
          exact continuousAt_const.congr (show  g  =ᶠ[𝓝 x] fun _ => (0 : ℝ) by
              filter_upwards [hnear] with y hy
              by_contra hne
              simp_all).symm
      let gc : C_c(ℂ, ℝ) := ⟨⟨g, hgcont⟩, hKcompact.of_isClosed_subset (isClosed_tsupport g) htsupport⟩
      refine ⟨gc.toBoundedContinuousFunction, gc.hasCompactSupport, htsupport.trans hKU, ?_⟩
      · constructor
        · intro x hx
          change g x = _
          grind
        · intro x hx
          change g x = 0
          grind 
  refine ⟨g, hgCompact, hgU, hgOn, hgOff, ?_⟩
  intro r ω
  let ε  := Real.exp (-r)
  let μU  := logRegularizationReference U densU
  let μV  := logRegularizationReference V densV
  let varU (x : ℂ) := ∫ ω', YU ω' ε x ^ 2 ∂P
  let varV (y : ℂ) := ∫ ω', YV ω' ε y ^ 2 ∂P
  let targetIntegrand (y : ℂ) := f y * Real.exp (γ * YV ω ε y - γ ^ 2 / 2 * varV y)
  let sourceIntegrand (x : ℂ) := g x * Real.exp (γ * YU ω ε x - γ ^ 2 / 2 * varU x)
  have hUmeas  := hYU.openChart.measurableSet
  have hμUrestrict : μU = μU.restrict U := by
    grind [logRegularizationReference_restrict_of_subset]
  have hsectionV : Measurable (YV ω ε) := (hYV.measurableAtScale ε).comp (measurable_const.prodMk measurable_id)
  have hvarV : Measurable varV := (((hYV.measurableAtScale ε).comp measurable_swap |>.pow_const 2).stronglyMeasurable.integral_prod_right' ).measurable
  have hpoint x (hx : x ∈ U) : targetIntegrand (φ x) = sourceIntegrand x := by
    have hxSource : x ∈ φ.source := by grind
    have hφxV : φ x ∈ V := by
      have h := φ.map_source hxSource
      grind
    have hleft  := φ.left_inv hxSource
    grind
  have hcompAE : (fun x => targetIntegrand (φ x)) =ᵐ[μU] sourceIntegrand := by
    rw [hμUrestrict]
    filter_upwards [ae_restrict_mem hUmeas] with x hx
    grind
  change ∫ y, targetIntegrand y ∂μV = ∫ x, sourceIntegrand x ∂μU
  exact Eq.trans (by grind) ((integral_map (by
      rw [hμUrestrict]
      exact (show ContinuousOn .. by simpa [hφU] using φ.continuousOn).aemeasurable hUmeas) (show Measurable targetIntegrand by fun_prop).aestronglyMeasurable).trans (integral_congr_ae hcompAE))

theorem gmcReferenceMeasure_restrict_inversionChart_map :
    (gmcReferenceMeasure.restrict inversionChart).map (fun x  => x⁻¹) =
      gmcReferenceMeasure.restrict inversionChart := by
  classical
  have hU : MeasurableSet inversionChart := isOpen_compl_singleton.measurableSet
  have hpre : (fun x  => x⁻¹) ⁻¹' inversionChart = inversionChart := by
    ext x
    simp [inversionChart]
  let hpres : MeasurePreserving (fun x  => x⁻¹)
      gmcReferenceMeasure gmcReferenceMeasure := ⟨by fun_prop, gmcReferenceMeasure_map_complexInv⟩
  have hrestrict := hpres.restrict_preimage hU
  grind [hrestrict.map_eq]

/-- The finite-cutoff logarithmic chaos test mass transports exactly under inversion, with the
target test pulled back by the inverse chart map. -/
theorem regularizedLogChaosTestMass_inversion_coordinate_change
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P inversionChart
      (fun x => normPlus x ^ (-4 : ℝ)) 1 Y)
    (γ : ℝ) (f : BoundedContinuousFunction ℂ ℝ)
    (hfCompact : HasCompactSupport f)
    (hfSupport : tsupport f ⊆ inversionChart) :
    ∃ g : BoundedContinuousFunction ℂ ℝ,
      HasCompactSupport g ∧
      tsupport g ⊆ inversionChart ∧
      (∀ x ∈ inversionChart, g x = f (complexInvOpenPartialHomeomorph x)) ∧
      (∀ x ∉ inversionChart, g x = 0) ∧
      ∀ r ω,
        regularizedLogChaosTestMass P inversionChart
            (fun x => normPlus x ^ (-4 : ℝ)) Y γ r ω g =
          regularizedLogChaosTestMass P inversionChart
            (fun x => normPlus x ^ (-4 : ℝ))
            (fun ω ε x => Y ω ε (complexInvOpenPartialHomeomorph x)) γ r ω f := by
  obtain ⟨g, hgCompact, hgSupport, hgOn, hgOff, hmass⟩ :=
    regularizedLogChaosTestMass_coordinate_change      (φ := complexInvOpenPartialHomeomorph) (f := f) γ 1 (fun ω ε x => Y ω ε (complexInvOpenPartialHomeomorph x)) hY (isAdmissibleLogRegularization_complexInv (P := P) (dens := (fun x => normPlus x ^ (-4 : ℝ))) (ε₀ := 1) (Y := Y) hY) rfl rfl (by
      rw [show logRegularizationReference .. =
            gmcReferenceMeasure.restrict inversionChart by
          rw [logRegularizationReference_restrict_of_subset (U := Set.univ) (V := inversionChart) _ isOpen_compl_singleton.measurableSet (Set.subset_univ _)]
          simp [logRegularizationReference, gmcReferenceMeasure]]
      exact gmcReferenceMeasure_restrict_inversionChart_map.symm) (by
        intro ω ε y hy
        rfl) hfCompact hfSupport
  grind

include hm hR hX hXc

/-- The transformed-circle chaos is almost surely the inverted arbitrary GMC measure, restricted to
the bounded annular chart. This applies `DOZZ.admissibleLogRegularization_GMC_unique_ae` to the
actual compatible pair on the original probability space. -/
theorem isGMCOf_inversion_annular_version (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) (hUopen : IsOpen U) (hU : ∀ x ∈ U, 2 * m ≤ ‖x‖ ∧ ‖x‖ ≤ R) :
    ∃ f : (ℂ × ℝ) → ℕ → TestFn,
    ∃ hf : ∀ p n, tsupport (f p n : ℂ → ℝ) ⊆ inversionChart,
    ∃ Z : Ω → ℂ → ℝ → ℝ, ∃ N ,
      (∀ p, Tendsto (fun n => circleEnergyGap p.1 p.2 (f p n)) atTop (𝓝 0)) ∧
      (∀ x r, MemLp (fun ω => Z ω x r) 2 P) ∧
      (∀ p, Tendsto (fun n => eLpNorm (fun ω =>
        X ω (inversionTest (f p n) (hf p n)) - Z ω p.1 p.2) 2 P) atTop (𝓝 0)) ∧
      IsAdmissibleLogRegularization P U (fun x => normPlus x ^ (-4 : ℝ)) (min (m / 2) 1)
        (fun ω ε x => Z ω x (Real.log (1 / ε))) ∧
      IsAdmissibleGMCVersion P U (fun x => normPlus x ^ (-4 : ℝ))
        (fun ω ε x => Z ω x (Real.log (1 / ε))) γ N ∧
      ∀ᵐ ω ∂P, N ω = ((M ω).map (fun x  => x⁻¹)).restrict U := by
  obtain ⟨f, hf, Z, hgap, hmem, hlim, hY, hZ, hcompat⟩ :=
    (show ∃ f : (ℂ × ℝ) → ℕ → TestFn, ∃ hf : ∀ p n, tsupport _ ⊆ inversionChart, ∃ Z : Ω → ℂ → ℝ → ℝ, (∀ p, Tendsto (fun n => circleEnergyGap p.1 p.2 (f p n)) atTop _) ∧ (∀ x r, MemLp (fun ω => Z ω x r) 2 P) ∧ (∀ p, Tendsto (fun n => eLpNorm (fun ω => X ω (inversionTest (f p n) (hf p n)) - Z ω p.1 p.2) 2 P) atTop _) ∧ IsAdmissibleLogRegularization P U _ 1 _ ∧ IsAdmissibleLogRegularization P U _ (min (m / 2) 1) (fun ω ε x => Z ω x (Real.log (1 / ε))) ∧ IsCompatibleAdmissibleRegularizations P U 1 _ _ _ by
      obtain ⟨f, hf, Z, hgap, hmeas, hmem, hlim, hproc, hmean, hcov⟩ :=
        exists_equatorGFF_inversion_circle_joint_version  hX
      have hcovZ x y r s : gaussianCovariance P (fun ω => Z ω x r) (fun ω => Z ω y s) =
          circleKernel x r y s := by
        rw [show gaussianCovariance .. =
            ProbabilityTheory.covariance (fun ω => Z ω x r) (fun ω => Z ω y s) P by simp [gaussianCovariance, ProbabilityTheory.covariance, hmean (x, r), hmean (y, s)], ProbabilityTheory.covariance_comm]
        exact hcov (y, s) (x, r)
      exact ⟨f, hf, Z, hgap, hmem, hlim,
        isAdmissibleLogRegularization_on_subchart (isAdmissibleLogRegularization_complexInv (P := P) (ε₀ := 1) (isCircleAverage_admissible (P := P) (X := X) (Xc := Xc) (U := inversionChart) hX hXc isOpen_compl_singleton)) hUopen (by
          intro x hx
          exact norm_pos_iff.mp (by grind)),
        isAdmissibleLogRegularization_smaller_cutoff (P := P) (ε₀ := 1) U (by
          obtain ⟨Xc, hXc⟩ := exists_equatorGFF_circle_average_witness (X := X) hX
          apply isAdmissibleLogRegularization_of_covariance_eq
            (isCircleAverage_admissible (P := P) (X := X) (Xc := Xc) (U := U) hX hXc hUopen)
            fun ε => hmeas _
          · intro n q _
            exact centeredJointlyGaussian_of_isGaussianProcess (P := P) _ (hproc.comp_right fun i => ((q i).2, Real.log (1 / (q i).1))) fun i => hmean ((q i).2, Real.log (1 / (q i).1))
          · intro ε δ x y
            rw [show gaussianCovariance .. =
                ProbabilityTheory.covariance (fun ω => Z ω x (Real.log (1 / ε)))
                  (fun ω => Z ω y (Real.log (1 / δ))) P by
                simp_all [gaussianCovariance, ProbabilityTheory.covariance], hcov (x, Real.log (1 / ε)) (y, Real.log (1 / δ)),
              (fun x y r s => isCircleAverage_covariance (P := P) (X := X) (Xc := Xc) hX x hXc r y s)]
            obtain ⟨_, _, Y0, _, _, _, _, _, _, hc0⟩ :=
              exists_equatorGFF_circle_L2_geometry (X := X) hX
            rw [← hc0 _ _,
              ← hc0 (y, Real.log (1 / δ)) (x, Real.log (1 / ε))]
            exact ProbabilityTheory.covariance_comm ..) (by positivity) (by simp), inversionCircle_compatible_of_coupled_limits (X := X) (Xc := Xc) (f := f) (Z := Z) (U := U) hX hXc hm hR hf hgap hmem hlim hcovZ hU⟩)
  obtain ⟨A, hA, hAeq⟩ := (show ∃ N : Ω → Measure ℂ, IsAdmissibleGMCVersion P inversionChart (fun x => normPlus x ^ (-4 : ℝ)) (fun ω ε x => Xc ω (complexInvOpenPartialHomeomorph x) (Real.log (1 / ε))) γ N ∧ ∀ᵐ ω ∂P, (M ω).map complexInvOpenPartialHomeomorph = N ω by
      classical
      let U  := inversionChart
      let dens (x : ℂ) := normPlus x ^ (-4 : ℝ)
      let Y : Ω → ℝ → ℂ → ℝ := fun ω ε x => Xc ω x (Real.log (1 / ε))
      let φ  := complexInvOpenPartialHomeomorph
      have hφ : Measurable φ := by
        change Measurable fun x : ℂ => x⁻¹
        fun_prop
      obtain ⟨Mchart, hMchart, hMchartFinite, hMrestrict⟩ :=
        isGMCOf_restrict_admissible_version      (U := U) hX hXc hγ hγ2 hM isOpen_compl_singleton
      let N (ω : Ω) := (Mchart ω).map φ
      have hNlimit (f : BoundedContinuousFunction ℂ ℝ)
          (hfcompact : HasCompactSupport f)
          (hfU : tsupport (f : ℂ → ℝ) ⊆ U) :
          TendstoInMeasure P
            (fun r ω => regularizedLogChaosTestMass P U dens
              (fun ω ε x => Y ω ε (φ x)) γ r ω f) atTop
            (fun ω => ∫ x, f x ∂N ω) := by
        obtain ⟨g, hgcompact, hgU, hgOn, _hgOff, hmass⟩ :=
          @regularizedLogChaosTestMass_inversion_coordinate_change Ω _ P hX.1 Y (isCircleAverage_admissible (P := P) (X := X) (Xc := Xc) (U := U) hX hXc isOpen_compl_singleton : IsAdmissibleLogRegularization ..) γ f
            hfcompact hfU
        have hMlim := hMchart.2.2.2 g hgcompact hgU
        have hMapTest (ω : Ω) :
            ∫ x, f x ∂N ω = ∫ x, g x ∂Mchart ω := by
          have hUae : ∀ᵐ x ∂Mchart ω, x ∈ U := by
            rw [ae_iff]
            exact hMchart.2.1 ω
          calc
            _ = ∫ x, f (φ x) ∂Mchart ω := by
              dsimp [N]
              exact integral_map hφ.aemeasurable f.continuous.aestronglyMeasurable
            _ = _ := by
              apply integral_congr_ae
              filter_upwards [hUae] with x hx
              grind
        grind
      have hN : IsAdmissibleGMCVersion .. :=
        ⟨by
          apply Measure.measurable_of_measurable_coe
          intro A hA
          rw [show (fun ω => N ω A) = fun ω => Mchart ω _ by
              funext ω
              exact Measure.map_apply hφ hA]
          exact (Measure.measurable_coe (hA.preimage hφ)).comp hMchart.1, by
          intro ω
          apply le_antisymm
          · exact (Eq.trans_le (by
      rw [show N ω = (Mchart ω).map φ by rfl,
      Measure.map_apply hφ (by
          have hUmeas : MeasurableSet U := by
            change MeasurableSet (_ᶜ)
            measurability
          measurability)]) (measure_mono (by
                intro x hx
                by_contra hxU
                have hx0 : x ≠ 0 := by grind [inversionChart]
                have hφx : φ x ≠ 0 := by
                  change x⁻¹ ≠ 0
                  positivity
                exact hx (by assumption)))).trans_eq (hMchart.2.1 ω)
          positivity, by norm_num, hNlimit⟩
      have hAtom := gmc_atomless_at_zero_of_isGMCOf  (X := X) (γ := γ) (M := M) hγ hX hγ2 hM
      have hfull : ∀ᵐ ω ∂P, (M ω).map (fun x : ℂ => x⁻¹) = N ω := by
        filter_upwards [hAtom, hMrestrict] with ω hωAtom hωrestrict
        have hUae : ∀ᵐ x ∂M ω, x ∈ U := by
          rw [ae_iff]
          simpa [U, inversionChart] using hωAtom
        have hMself  :=
          Measure.restrict_eq_self_of_ae_mem hUae
        aesop
      tauto)
  obtain ⟨N, hN⟩ := admissibleLogRegularization_GMC_exists P U
    _ _
    _ hZ γ hγ hγ2
  refine ⟨f, hf, Z, N, hgap, hmem, hlim, hZ, hN, ?_⟩
  filter_upwards [ admissibleLogRegularization_GMC_unique_ae P U
         _ 1 _
         _
         _ hY hZ hcompat γ hγ hγ2
         _ N (admissibleGMCVersion_restrict_of_subset     _ γ hUopen.measurableSet (fun x hx => norm_pos_iff.mp (by grind)) hA) hN , hAeq] with ω hω hωA
  exact hω.symm.trans (congrArg _ hωA.symm)

end DOZZ.Proofs
