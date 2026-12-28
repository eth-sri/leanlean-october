module

public import DOZZ.GMC.Construction.CircleAverageL2Geometry
public import DOZZ.GFFStructure.CircleVersion
public import DOZZ.GFFStructure.AnnularCircleEnergy
public import DOZZ.GFFStructure.CircleCovariance
public import DOZZ.GFFStructure.DirichletCircleLimits
public import DOZZ.GFFStructure.DirichletCircleVersion
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.GFFStructure.HolderVersions
public import DOZZ.GMC.Construction.CircleAverageL2Limit
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*}

/-- A continuous sample modification at one fixed logarithmic radius. -/
theorem exists_continuous_circleL2_modification_at_radius [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : (ℂ × ℝ) → Ω → ℝ} (hmeas : ∀ p, Measurable (Y p)) (hmem : ∀ p, MemLp (Y p) 2 P) (hproc : IsGaussianProcess (fun p ω => Y p ω) P) (hmean : ∀ p, (∫ ω, Y p ω ∂P) = 0) (hcov : ∀ p q, covariance (Y p) (Y q) P =
      ∫ z, ∫ w, gffKernel z w ∂circleMeasure p.1 p.2 ∂circleMeasure q.1 q.2) (r : ℝ) :
    ∃ Z : ℂ → Ω → ℝ,
      (∀ x, Measurable (Z x)) ∧
      (∀ ω, Continuous (fun x => Z x ω)) ∧
      ∀ x, Z x =ᵐ[P] fun ω => Y (x, r) ω := by
  have hV x y : variance (fun ω => Y (x, r) ω - Y (y, r) ω) P ≤ 2 * Real.exp r * ‖x-y‖ := by
      let A := ∫ z, Real.log (max (Real.exp (-r)) ‖x-z‖) ∂circleMeasure y r
      let B := ∫ z, Real.log (max (Real.exp (-r)) ‖y-z‖) ∂circleMeasure x r
      rw [show variance (fun ω => Y (x, r) ω - Y (y, r) ω) P = r + r + (∫ z, Real.log (max (Real.exp (-r)) ‖x-z‖) ∂circleMeasure y r) + (∫ z, Real.log (max (Real.exp (-r)) ‖y-z‖) ∂circleMeasure x r) by
          let p  := (x, r)
          let q  := (y, r)
          let Lp := ∫ z, Real.log (normPlus z) ∂circleMeasure x r
          let Lq := ∫ z, Real.log (normPlus z) ∂circleMeasure y r
          let A := ∫ z, Real.log (max (Real.exp (-r)) ‖x-z‖) ∂circleMeasure y r
          let B := ∫ z, Real.log (max (Real.exp (-r)) ‖y-z‖) ∂circleMeasure x r
          have hdiagP : covariance (Y p) (Y p) P = r + 2 * Lp := by
            calc
              _ = circleSelfEnergy x r := by
                exact hcov p p
              _ = _ := by exact circleSelfEnergy_eq x r
          have hdiagQ : covariance (Y q) (Y q) P = r + 2 * Lq := by
            calc
              _ = circleSelfEnergy y r := by
                exact hcov q q
              _ = _ := by exact circleSelfEnergy_eq y r
          have hcrossPQ  := (hcov p q).trans (by
                                                                       exact (integral_integral_gffKernel_eq_logmax y x r r))
          have hcrossQP  := (hcov q p).trans (by
                                                                       exact (integral_integral_gffKernel_eq_logmax x y r r))
          have hdiff : AEMeasurable (fun ω => _ - Y q ω) P :=
            (hmem p).aemeasurable.sub (hmem q).aemeasurable
          have hVariance : variance (fun ω => Y p ω - Y q ω) P =
              covariance (Y p) (Y p) P - covariance (Y p) (Y q) P -
                covariance (Y q) (Y p) P + covariance (Y q) (Y q) P := by
            rw [← covariance_self hdiff, covariance_fun_sub_fun_sub (hmem p) (hmem q) (hmem p) (hmem q)]
          grind]
      have hB := integral_circle_logmax_sub_le r r x y
      have hA' : A + r ≤ ‖x-y‖ / Real.exp (-r) := by
        simpa only [Real.log_exp, sub_neg_eq_add, abs_zero, sub_self, add_zero,
          norm_sub_rev] using  integral_circle_logmax_sub_le r r y x 
      have hB' : B + r ≤ ‖x-y‖ / Real.exp (-r) := by
        dsimp [B] at hB ⊢
        simp_all
      have hexp : (Real.exp (-r))⁻¹ = Real.exp r := by
        rw [Real.exp_neg, inv_inv]
      exact (show r + r + A + B ≤ 2 * (‖x-y‖ / Real.exp _) by nlinarith).trans_eq (by grind)
  obtain ⟨Z, hZm, hZc, hZe⟩ := exists_continuous_gaussian_modification (P := P) (X := fun t ω => Y (t.1, r) ω) (fun t => hmeas _) isOpen_univ fun t _ =>
    ⟨Set.univ, univ_mem, 2 * Real.exp r, fun p _ q _ => ⟨hproc.hasGaussianLaw_fun_sub (s := (p.1, r)) (t := (q.1, r)), by
      rw [integral_sub ((hmem _).integrable (by norm_num)) ((hmem _).integrable (by norm_num)), hmean, hmean, sub_self],
      (hV p.1 q.1).trans (mul_le_mul_of_nonneg_left ((dist_eq_norm p.1 q.1).ge.trans (le_max_left _ _)) (by positivity))⟩⟩
  exact ⟨fun x => Z (x, 0), fun x => hZm.comp (measurable_id.prodMk measurable_const), fun ω => (continuousOn_univ.1 (hZc ω)).comp (by fun_prop), fun x => hZe (x, 0) trivial⟩

/-- The supplied equator field has a jointly measurable circle-average process on its raw space. -/
theorem exists_equatorGFF_circle_average_witness [mΩ : MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) :
    ∃ Xc , IsCircleAverage P X Xc := by
  let  := hX.1
  obtain ⟨f, W, Y, hgap, hcross, hW, hY, hproc, hmean, hcov⟩ :=
    exists_equatorGFF_circle_L2_geometry hX
  have hmeas p  := (hY p).2.1
  have hmem p  := (hY p).2.2.1
  have hmod r := exists_continuous_circleL2_modification_at_radius hmeas hmem hproc hmean hcov r
  choose Z hZmeas hZcont hZeq using hmod
  have hjoint r := exists_raw_joint_continuous_modification P
    _
    _ (ae_of_all P (hZcont r))
    fun x => ⟨Y _, (hY _).1, (hZeq ..).symm⟩
  choose G hGjoint hGae using hjoint
  let Xc : Ω → ℂ → ℝ → ℝ := fun ω x r => G r ω x
  have hm0 : equatorGFFRawDistributionSigma X ≤ mΩ := by
    dsimp [equatorGFFRawDistributionSigma]
    exact (measurable_pi_iff.mpr fun g => (hX.2 g).1).comap_le
  let mℂ  := borel ℂ
  have hprod : (equatorGFFRawDistributionSigma X).prod mℂ ≤ mΩ.prod mℂ := by
    rw [MeasurableSpace.prod, MeasurableSpace.prod]
    gcongr
  have hmeasXc r : Measurable  fun p : Ω × ℂ => Xc p.1 p.2 r  := by
    change Measurable fun p : Ω × ℂ => G r p.1 p.2
    exact (hGjoint r).mono hprod le_rfl
  have hXcY x r : (fun ω => Xc ω x r) =ᵐ[P]  Y (x, r)  := by
    filter_upwards [hGae r, hZeq r x] with ω hG hZ
    grind
  refine ⟨Xc, hmeasXc, fun x r =>  MemLp.ae_eq (hXcY ..).symm (hmem _) , ?_⟩
  · intro x r g hg
    let p  := (x, r)
    exact tendsto_eLpNorm_sub_of_L2_versions (fun n => (equatorGFF_test_memLp X hX _).coeFn_toLp.symm) ((hXcY x r).trans (hY p).2.2.2.1) (equatorGFF_testL2_tendsto_to_circle_limit hX (hgap p) (hW p) hg)

end DOZZ.Proofs
