/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Lateral.LawUniqueness
public import DOZZ.GMC.Construction.RootedCircleMassLimit

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory
open scoped Distributions _root_.ENNReal Topology

/-! Exact mixed covariances of source circles and inverted local tests. -/

/-- The Jacobian-pulled test integrates an arbitrary potential against its inverted argument. -/
theorem integral_inversionTest_mul (f : TestFn)
    (hf : tsupport f ⊆ inversionChart) (p : ℂ → ℝ) :
    (∫ x, inversionTest f hf x * p x) = ∫ x, f x * p x⁻¹ := by
  rw [integral_volume_eq_integral_gmcReferenceMeasure,
    integral_volume_eq_integral_gmcReferenceMeasure]
  trans ∫ x, f x⁻¹ * (normPlus x⁻¹ ^ (-4 : ℝ))⁻¹ * p x ∂gmcReferenceMeasure
  · apply integral_congr_ae
    filter_upwards [gmcReferenceMeasure_ae_ne 0] with x hx
    erw [← mul_assoc, mul_comm ((normPlus x ^ (-4))⁻¹),
      inversionTestFunction_reference_weight f hx]
  simpa only [complexInvMeasurableEquiv, MeasurableEquiv.coe_mk,
    Equiv.coe_fn_mk, inv_inv, mul_assoc, mul_comm, mul_left_comm] using complexInvMeasurableEquiv_measurePreserving.integral_comp'
      (fun x => (normPlus x ^ (-4))⁻¹ * (f x * p x⁻¹))

/-- The deterministic mixed circle/test energy is the inverse point/source-circle potential. -/
theorem circleCross_inversionTest (y : ℂ) (s : ℝ) (f : TestFn)
    (hf : tsupport f ⊆ inversionChart) :
    circleCross y s (inversionTest f hf) =
      ∫ x, f x * CirclePotential.innerPot y s x⁻¹ := by
  unfold DOZZ.circleCross
  simp [integral_inversionTest_mul, CirclePotential.integral_gffKernel_circleMeasure]

/-! Mixed covariance of the actual coupled transformed circles and source circles. -/

/-- The coupled transformed circle has the exact inverse point/source-circle covariance. -/
theorem inversionCircle_source_covariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (x : ℂ) (r : ℝ) (hsmall : 2 * Real.exp (-r) < ‖x‖)
    (Z : Ω → ℝ) (hZ : MemLp Z 2 P)
    (f : ℕ → TestFn) (hf : ∀ n, tsupport (f n) ⊆ inversionChart)
    (hgap : Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 0))
    (hlim : Tendsto (fun n => eLpNorm (fun ω =>
      X ω (inversionTest (f n) (hf n)) - Z ω) 2 P) atTop (𝓝 0))
    (y : ℂ) (s : ℝ) :
    covariance (Xc · y s) Z P =
      ∫ u, CirclePotential.innerPot y s u⁻¹ ∂circleMeasure x r := by
  let : IsProbabilityMeasure P := hX.1
  obtain ⟨g, hg, hggap, hweak⟩ := exists_inversionChart_circle_weak_approximation x r hsmall
  have hfLp n := equatorGFF_test_memLp X hX (inversionTest (f n) (hf n))
  have hc := tendsto_covariance_of_eLpNorm_sub
    (fun _ => hXc.2.1 y s)
    (fun n => equatorGFF_test_memLp X hX (inversionTest (g n) (hg n)))
    (hXc.2.1 y s) hZ (by simp) (tendsto_eLpNorm_sub_of_L2_versions P _ (hZ.toLp Z)
      (fun n ω => X ω (inversionTest (g n) (hg n))) Z
      (fun n => (equatorGFF_test_memLp X hX (inversionTest (g n) (hg n))).coeFn_toLp.symm)
      hZ.coeFn_toLp.symm (equatorGFF_inversion_testL2_tendsto_to_circle_limit X hX x r
        f hgap hf (hZ.toLp Z) ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hfLp Z hZ).mpr hlim) g hggap hg))
  have he n : covariance (Xc · y s)
      (fun ω => X ω (inversionTest _ (hg n))) P =
      ∫ u, g n u * inversionCirclePotential y s u := by
    /- The source circle and every inverted local test have the literal mixed-potential covariance
on the original field probability space. -/
    have circleAverage_inversionTest_covariance (y : ℂ) (s : ℝ) (f : TestFn)
        (hf : tsupport f ⊆ inversionChart) :
        covariance (Xc · y s) (X · (inversionTest f hf)) P =
          ∫ x, f x * CirclePotential.innerPot y s x⁻¹ := by
      rw [circleAverage_test_covariance P X Xc hX hXc, circleCross_inversionTest]
    rw [circleAverage_inversionTest_covariance]
    apply integral_congr_ae
    filter_upwards [volume.ae_ne 0] with u hu
    rw [inversionCirclePotential_eq_innerPot y s hu]
  refine (tendsto_nhds_unique (hc.congr' (Eventually.of_forall he))
    (hweak _ (continuous_inversionCirclePotential y s))).trans (integral_congr_ae ?_)
  filter_upwards [ae_norm_sub_center_circleMeasure x r] with u hu
  apply inversionCirclePotential_eq_innerPot
  intro hu0
  simp only [hu0, zero_sub, norm_neg] at hu
  linarith [Real.exp_pos (-r)]

/-- The same mixed identity in the second-moment and angular-average form used by the
admissible-regularization compatibility bounds. -/
theorem inversionCircle_source_gaussianCovariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (x : ℂ) (r : ℝ) (hsmall : 2 * Real.exp (-r) < ‖x‖)
    (Z : Ω → ℝ) (hZ : MemLp Z 2 P)
    (f : ℕ → TestFn) (hf : ∀ n, tsupport (f n) ⊆ inversionChart)
    (hgap : Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 0))
    (hlim : Tendsto (fun n => eLpNorm (fun ω =>
      X ω (inversionTest (f n) (hf n)) - Z ω) 2 P) atTop (𝓝 0))
    (y : ℂ) (s : ℝ) :
    gaussianCovariance P (fun ω => Xc ω y s) Z =
      Real.circleAverage (fun u => CirclePotential.innerPot y s u⁻¹) x (Real.exp (-r)) := by
  let : IsProbabilityMeasure P := hX.1
  obtain ⟨_hg, hmeanXc⟩ := circleAverage_isGaussianProcess P X Xc hX hXc
  trans covariance (fun ω => Xc ω y s) Z P
  · simp [gaussianCovariance, covariance, integral_eq_zero_of_eLpNorm_sub
      (fun n => equatorGFF_test_memLp X hX _) hZ
      (fun n => equatorGFF_test_integral X hX _) hlim, hmeanXc, sub_zero]
  rw [inversionCircle_source_covariance X hX Xc hXc x r hsmall Z hZ
    f hf hgap hlim y s,
    integral_circleMeasure_eq_circleAverage]
  exact (CirclePotential.continuous_innerPot y s).measurable.comp measurable_inv

end DOZZ.Proofs

namespace DOZZ.Proofs

open DOZZ.Proofs.CirclePotential Filter MeasureTheory _root_.ProbabilityTheory Real _root_.Set
open scoped Distributions _root_.ENNReal Topology

/-! Compatibility of the coupled inversion circle regularizations on bounded annular charts. -/

/-- The actual inverted-test circle limits are compatible with the pulled source circles on
any bounded annular chart. Every clause is uniform on compact subsets of that chart. -/
theorem inversionCircle_compatible_of_coupled_limits
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (f : (ℂ × ℝ) → ℕ → TestFn)
    (hf : ∀ p n, tsupport (f p n) ⊆ inversionChart)
    (Z : Ω → ℂ → ℝ → ℝ)
    (hgap : ∀ p, Tendsto (fun n => circleEnergyGap p.1 p.2 (f p n)) atTop (𝓝 0))
    (hmem : ∀ x r, MemLp (Z · x r) 2 P)
    (hlim : ∀ p, Tendsto (fun n => eLpNorm (fun ω =>
      X ω (inversionTest (f p n) (hf p n)) - Z ω p.1 p.2) 2 P) atTop (𝓝 0))
    (hcov : ∀ x y r s, gaussianCovariance P (fun ω => Z ω x r) (fun ω => Z ω y s) =
      circleKernel x r y s)
    (U : Set ℂ) {m R : ℝ} (hm : 0 < m) (hR : 0 ≤ R)
    (hU : ∀ x ∈ U, 2 * m ≤ ‖x‖ ∧ ‖x‖ ≤ R) :
    IsCompatibleAdmissibleRegularizations P U 1 (min (m / 2) 1)
      (fun ω ε x => Xc ω x⁻¹ (Real.log (1 / ε)))
      (fun ω ε x => Z ω x (Real.log (1 / ε))) := by
  let : IsProbabilityMeasure P := hX.1
  let e := min (m / 2) 1
  have he1 : e ≤ 1 := min_le_right _ _
  have hem : e ≤ m / 2 := min_le_left _ _
  have hexp {ε : ℝ} (hε : 0 < ε) : Real.exp (-Real.log (1 / ε)) = ε :=
    exp_neg_log_one_div hε
  have hlog {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : 0 ≤ Real.log (1 / ε) :=
    log_one_div_nonneg_of_le_one hε hε1
  have hsrc x y r s : gaussianCovariance P (fun ω => Xc ω x⁻¹ r)
      (fun ω => Xc ω y⁻¹ s) = circleKernel x⁻¹ r y⁻¹ s :=
    isCircleAverage_covariance P X hX Xc hXc x⁻¹ y⁻¹ r s
  have hsym x y r s : circleKernel x r y s = circleKernel y s x r := by
    unfold circleKernel
    rw [← isCircleAverage_covariance P X hX Xc hXc x y r s,
      ← isCircleAverage_covariance P X hX Xc hXc y x s r]
    exact DOZZ.Assembly.gaussianCovariance_comm P _ _
  have hmix {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδe : δ ≤ e)
      (x y : ℂ) (hy : y ∈ U) :
      gaussianCovariance P (fun ω => Xc ω x⁻¹ (Real.log (1 / ε)))
        (fun ω => Z ω y (Real.log (1 / δ))) =
      circleAverage (fun u => innerPot x⁻¹ (Real.log (1 / ε)) u⁻¹) y δ := by
    have ht := inversionCircle_source_gaussianCovariance X hX Xc hXc y
      (Real.log (1 / δ)) (by
        rw [hexp hδ]
        have hd := hδe.trans hem
        linarith only [hd, (hU y hy).1, hm]) (Z · y (Real.log (1 / δ)))
      (hmem _ _) (f (y, Real.log (1 / δ))) (hf _)
      (hgap _) (hlim _) x⁻¹ (Real.log (1 / ε))
    simpa only [hexp hδ] using ht
  let C := (2 * (|Real.log m| + Real.log (R + 1)) + 2) +
    (Real.log 3 + 2 * Real.log (1 + R))
  have hC : 0 ≤ C := by
    have h1 := Real.log_nonneg (show 1 ≤ R + 1 by linarith)
    have h2 := Real.log_nonneg (show 1 ≤ 1 + R by linarith)
    have h3 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
    linarith only [h1, h2, h3, abs_nonneg (Real.log m)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n q _hq
    exact inversionCircle_source_jointly_gaussian X hX Xc hXc
      (fun i => ((q i).1, (q i).2.2⁻¹, Real.log (1 / (q i).2.1)))
      (fun i ω => Z ω (q i).2.2 (Real.log (1 / (q i).2.1)))
      (fun i => hmem _ _) (fun i => f ((q i).2.2, Real.log (1 / (q i).2.1)))
      (fun i => hf _) (fun i => hlim _)
  · intro K _hK hKU
    refine ⟨C, hC, ?_⟩
    intro ε δ hε hε1 hδ hδe x hx y hy
    rw [hmix hε hδ hδe x y (hKU hy)]
    have ht := inversion_mixed_log_bound_on_annulus hm hR
      (hU y (hKU hy)).1 (hU x (hKU hx)).1
      (hU y (hKU hy)).2 (hU x (hKU hx)).2
      (hlog hδ (hδe.trans he1)) (hlog hε hε1)
      (show Real.exp (-Real.log (1 / δ)) ≤ min m 1 by
        grind)
    simpa only [hexp hδ, hexp hε, norm_sub_rev y x, max_comm δ ε] using ht
  · intro K _hK hKU
    refine ⟨C, hC, ?_⟩
    intro k _hk ε hε hεb x hx
    have hεe := hεb.trans (min_le_left _ _)
    rw [hmix (Real.exp_pos _) hε hεe x x (hKU hx)]
    have hlogk : Real.log (1 / Real.exp (-k)) = k := log_one_div_exp_neg_eq _
    rw [hlogk]
    have ht := inversion_mixed_coarse_center_bound_on_annulus hm hR
      (hU x (hKU hx)).1 (hU x (hKU hx)).2 (Nat.cast_nonneg k)
      (hlog hε (hεe.trans he1))
      (show Real.exp (-Real.log (1 / ε)) ≤ min m 1 by
        grind)
      (by grind)
    simpa only [hexp hε] using ht
  · intro K _hK hKU d hd η hη
    obtain ⟨δ, hδ, hb⟩ := inversion_separated_kernel_uniform hm hR hd hη
    refine ⟨δ, hδ, ?_⟩
    intro ε δ' hε hεb hδ' hδ'b x hx y hy hdist
    have hδ'e : δ' ≤ e := hδ'b.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [hmix hε hδ' hδ'e x y (hKU hy), hsrc, hcov]
    have ht := hb _ _
      (by exact hexp hδ' ▸ hδ'b.trans (min_le_left _ _))
      (by exact hexp hε ▸ hεb.trans (min_le_left _ _))
      y x (hU y (hKU hy)).1 (hU x (hKU hx)).1
      (hU y (hKU hy)).2 (hU x (hKU hx)).2 (by simpa [norm_sub_rev] using hdist)
    rw [hexp hδ'] at ht
    rw [hsym,
      hsym y x (Real.log (1 / δ')) (Real.log (1 / ε))] at ht
    exact ht
  · intro K _hK hKU k _hk η hη
    obtain ⟨δ, hδ, hb⟩ := inversion_mixed_fixed_coarse_uniform k hm hη
    refine ⟨δ, hδ, ?_⟩
    intro ε hε hεb x hx y hy
    have hεe : ε ≤ e := hεb.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [DOZZ.Assembly.gaussianCovariance_comm P (fun ω => Z ω x (Real.log (1 / ε))),
      hmix (Real.exp_pos _) hε hεe y x (hKU hx), hsrc]
    have hlogk : Real.log (1 / Real.exp (-k)) = k := log_one_div_exp_neg_eq _
    rw [hlogk]
    grind

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set
open scoped Distributions _root_.ENNReal Topology

/-! Actual compatible admissible pairs for inversion on bounded annular charts. -/

/-- Admissibility restricts to any open subchart with the same density and cutoff ceiling. -/
theorem isAdmissibleLogRegularization_on_subchart
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U V : Set ℂ}
    {dens : ℂ → ℝ} {ε₀ : ℝ} {Y : Ω → ℝ → ℂ → ℝ}
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (hV : IsOpen V) (hVU : V ⊆ U) :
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

/-! Regularization uniqueness (`DOZZ.admissibleLogRegularization_GMC_unique_ae`) identifies the
inverted chaos on annular charts. -/

/-- The transformed-circle chaos is almost surely the inverted arbitrary GMC measure, restricted to
the bounded annular chart. This applies `DOZZ.admissibleLogRegularization_GMC_unique_ae` to the
actual compatible pair on the original probability space. -/
theorem isGMCOf_inversion_annular_version
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (U : Set ℂ) (hUopen : IsOpen U) {m R : ℝ} (hm : 0 < m) (hR : 0 ≤ R)
    (hU : ∀ x ∈ U, 2 * m ≤ ‖x‖ ∧ ‖x‖ ≤ R) :
    ∃ f : (ℂ × ℝ) → ℕ → TestFn,
    ∃ hf : ∀ p n, tsupport (f p n) ⊆ inversionChart,
    ∃ Z : Ω → ℂ → ℝ → ℝ, ∃ N : Ω → Measure ℂ,
      (∀ p, Tendsto (fun n => circleEnergyGap p.1 p.2 (f p n)) atTop (𝓝 0)) ∧
      (∀ x r, MemLp (Z · x r) 2 P) ∧
      (∀ p, Tendsto (fun n => eLpNorm (fun ω =>
        X ω (inversionTest (f p n) (hf p n)) - Z ω p.1 p.2) 2 P) atTop (𝓝 0)) ∧
      IsAdmissibleLogRegularization P U (fun x => normPlus x ^ (-4 : ℝ)) (min (m / 2) 1)
        (fun ω ε x => Z ω x (Real.log (1 / ε))) ∧
      IsAdmissibleGMCVersion P U (fun x => normPlus x ^ (-4 : ℝ))
        (fun ω ε x => Z ω x (Real.log (1 / ε))) γ N ∧
      ∀ᵐ ω ∂P, N ω = ((M ω).map (fun x : ℂ => x⁻¹)).restrict U := by
  /- On any bounded open annular chart the transformed local field has an actual admissible
regularization compatible with the pulled source-circle regularization. -/
  have exists_equatorGFF_inversion_admissible_pair :
      ∃ f : (ℂ × ℝ) → ℕ → TestFn,
        ∃ hf : ∀ p n, tsupport (f p n) ⊆ inversionChart,
        ∃ Z : Ω → ℂ → ℝ → ℝ,
          (∀ p, Tendsto (fun n => circleEnergyGap p.1 p.2 (f p n)) atTop (𝓝 0)) ∧
          (∀ x r, MemLp (Z · x r) 2 P) ∧
          (∀ p, Tendsto (fun n => eLpNorm (fun ω =>
            X ω (inversionTest (f p n) (hf p n)) - Z ω p.1 p.2) 2 P) atTop (𝓝 0)) ∧
          IsAdmissibleLogRegularization P U (fun x => normPlus x ^ (-4 : ℝ)) 1
            (fun ω ε x => Xc ω x⁻¹ (Real.log (1 / ε))) ∧
          IsAdmissibleLogRegularization P U (fun x => normPlus x ^ (-4 : ℝ)) (min (m / 2) 1)
            (fun ω ε x => Z ω x (Real.log (1 / ε))) ∧
          IsCompatibleAdmissibleRegularizations P U 1 (min (m / 2) 1)
            (fun ω ε x => Xc ω x⁻¹ (Real.log (1 / ε)))
            (fun ω ε x => Z ω x (Real.log (1 / ε))) := by
    obtain ⟨f, hf, Z, hgap, hmeas, hmem, hlim, hproc, hmean, hcov⟩ :=
      exists_equatorGFF_inversion_circle_joint_version X hX
    have hcovZ x y r s : gaussianCovariance P (fun ω => Z ω x r) (fun ω => Z ω y s) =
        circleKernel x r y s := by
      conv_lhs => equals covariance (fun ω => Z ω x r) (fun ω => Z ω y s) P =>
        simp [gaussianCovariance, covariance, hmean (x, r), hmean (y, s), sub_zero]
      rw [covariance_comm]
      exact hcov (y, s) (x, r)
    refine ⟨f, hf, Z, hgap, hmem, hlim,
      isAdmissibleLogRegularization_on_subchart (isAdmissibleLogRegularization_complexInv P
        (fun x => normPlus x ^ (-4 : ℝ)) 1
        (fun ω ε x => Xc ω x (Real.log (1 / ε)))
        (isCircleAverage_admissible P X hX Xc hXc inversionChart isOpen_compl_singleton)) hUopen (by
        intro x hx
        exact norm_pos_iff.mp (by grind)),
      isAdmissibleLogRegularization_smaller_cutoff P U _ 1 (min (m / 2) 1) _ (inversionCircle_admissible_of_geometry X hX Z hmeas hproc hmean hcov U hUopen)
        (lt_min (by positivity) one_pos) (min_le_right _ _), ?_⟩
    exact inversionCircle_compatible_of_coupled_limits X hX Xc hXc f hf Z hgap hmem hlim
      hcovZ U hm hR hU
  obtain ⟨f, hf, Z, hgap, hmem, hlim, hY, hZ, hcompat⟩ :=
    exists_equatorGFF_inversion_admissible_pair
  obtain ⟨A, hA, hAeq⟩ := isGMCOf_inversion_chart_transport P X hX γ hγ hγ2 M hM Xc hXc
  obtain ⟨N, hN⟩ := admissibleLogRegularization_GMC_exists P U
    _ _
    _ hZ γ hγ hγ2
  have heq := admissibleLogRegularization_GMC_unique_ae P U
    (fun x => normPlus x ^ (-4 : ℝ)) 1 (min (m / 2) 1)
    (fun ω ε x => Xc ω x⁻¹ (Real.log (1 / ε)))
    (fun ω ε x => Z ω x (Real.log (1 / ε))) hY hZ hcompat γ hγ hγ2
    (fun ω => (A ω).restrict U) N (admissibleGMCVersion_restrict_of_subset P inversionChart U
      (fun x => normPlus x ^ (-4 : ℝ))
      (fun ω ε x => Xc ω x⁻¹ (Real.log (1 / ε))) γ A hA hUopen.measurableSet (by
        intro x hx
        exact norm_pos_iff.mp (by grind))) hN
  refine ⟨f, hf, Z, N, hgap, hmem, hlim, hZ, hN, ?_⟩
  filter_upwards [heq, hAeq] with ω hω hωA
  exact hω.symm.trans (congrArg _ hωA.symm)

end DOZZ.Proofs

namespace DOZZ.Proofs

open DOZZ.Assembly Filter MeasureTheory _root_.ProbabilityTheory _root_.Set
open scoped Distributions _root_.ENNReal Topology

/-! Finite-cutoff law transport for admissible chaos test integrals. -/

/-- Equal finite-dimensional laws of admissible fields pass to finite vectors of their
limiting chaos test integrals. -/
theorem admissibleLogChaos_limit_vector_law_of_fdd
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ ε₁ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ) (Z : Ω' → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (hZ : IsAdmissibleLogRegularization P' U dens ε₁ Z)
    [IsFiniteMeasure (logRegularizationReference U dens)]
    (γ : ℝ) (M : Ω → Measure ℂ) (N : Ω' → Measure ℂ)
    (hM : IsAdmissibleGMCVersion P U dens Y γ M)
    (hN : IsAdmissibleGMCVersion P' U dens Z γ N)
    (hfdd : ∀ ε, 0 < ε → ε ≤ min ε₀ ε₁ → ∀ n (xs : Fin n → ℂ),
      P.map (fun ω i => Y ω ε (xs i)) = P'.map (fun ω i => Z ω ε (xs i)))
    {m : ℕ} (f : Fin m → BoundedContinuousFunction ℂ ℝ)
    (hfc : ∀ j, HasCompactSupport (f j))
    (hfU : ∀ j, tsupport (f j) ⊆ U) :
    P.map (fun ω j => ∫ x, f j x ∂M ω) = P'.map (fun ω j => ∫ x, f j x ∂N ω) := by
  have hT : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨L, hL⟩ := eventually_atTop.mp ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hT).eventually (gt_mem_nhds (lt_min hY.cutoffPositive hZ.cutoffPositive)))
  let t : ℕ → ℝ := fun n => (L + n : ℕ)
  have ht : Tendsto t atTop atTop := by
    simpa [t, Nat.add_comm, Function.comp_def] using hT.comp (tendsto_add_atTop_nat L)
  have hb n := (hL _ (Nat.le_add_right L n)).le
  have hmY r j : Measurable (fun ω => regularizedLogChaosTestMass P U dens Y γ r ω (f j)) :=
    admissibleCutoffIntegral_measurable P U dens ε₀ Y hY γ r (f j) (f j).continuous.measurable
  have hmZ r j : Measurable (fun ω => regularizedLogChaosTestMass P' U dens Z γ r ω (f j)) :=
    admissibleCutoffIntegral_measurable P' U dens ε₁ Z hZ γ r (f j) (f j).continuous.measurable
  apply gmc_limit_test_vector_law
    (fun n ω j => regularizedLogChaosTestMass P U dens Y γ (t n) ω (f j))
    (fun n ω j => regularizedLogChaosTestMass P' U dens Z γ (t n) ω (f j))
    _ _
  · fun_prop
  · fun_prop
  · apply AEMeasurable.of_eval
    intro j
    exact ((hM.2.2.2 (f j) (hfc j) (hfU j)).aestronglyMeasurable
      (fun r => (hmY r j).aestronglyMeasurable)).aemeasurable
  · apply AEMeasurable.of_eval
    intro j
    exact ((hN.2.2.2 (f j) (hfc j) (hfU j)).aestronglyMeasurable
      (fun r => (hmZ r j).aestronglyMeasurable)).aemeasurable
  · have admissibleLogChaos_cutoff_vector_law_of_fdd (γ r : ℝ) (hrY : Real.exp (-r) ≤ ε₀)
        (hrZ : Real.exp (-r) ≤ ε₁)
        (hfdd : ∀ n (xs : Fin n → ℂ),
          P.map (fun ω i => Y ω (Real.exp (-r)) (xs i)) =
          P'.map (fun ω i => Z ω (Real.exp (-r)) (xs i))) :
        P.map (fun ω j => regularizedLogChaosTestMass P U dens Y γ r ω (f j)) =
          P'.map (fun ω j => regularizedLogChaosTestMass P' U dens Z γ r ω (f j)) := by
      let ε := Real.exp (-r)
      have hv (x : ℂ) : (∫ ω, Y ω ε x ^ 2 ∂P) = ∫ ω, Z ω ε x ^ 2 ∂P' := by
        have hMY : Measurable (fun ω (i : Fin 1) => Y ω ε x) :=
          measurable_pi_iff.mpr (fun i => (hY.measurableAtScale ε).comp
            (measurable_id.prodMk measurable_const))
        have hMZ : Measurable (fun ω (i : Fin 1) => Z ω ε x) :=
          measurable_pi_iff.mpr (fun i => (hZ.measurableAtScale ε).comp
            (measurable_id.prodMk measurable_const))
        have ht := congrArg (fun μ => ∫ v, v 0 ^ 2 ∂μ)
          (hfdd 1 (fun _ => x))
        rw [integral_map hMY.aemeasurable ((measurable_pi_apply 0).pow_const 2).aestronglyMeasurable,
          integral_map hMZ.aemeasurable ((measurable_pi_apply 0).pow_const 2).aestronglyMeasurable] at ht
        exact ht
      let variance : ℂ → ℝ := fun x => ∫ ω, Y ω ε x ^ 2 ∂P
      have hvariance : Measurable variance := by
        have ht := admissibleLogRegularization_variance_measurable P U dens ε₀ Y hY ε
        simpa only [variance, gaussianVariance, gaussianCovariance, pow_two] using ht
      let ν : FiniteMeasure ℂ := ⟨logRegularizationReference U dens, inferInstance⟩
      let z : Fin m → ℂ → ℝ → ℝ := fun j x t => f j x *
        Real.exp (γ * t - γ ^ 2 / 2 * variance x)
      have hz j : Measurable (fun p : ℂ × ℝ => z j p.1 p.2) := ((f j).continuous.measurable.comp measurable_fst).mul
        ((measurable_const.mul measurable_snd).sub
          (measurable_const.mul (hvariance.comp measurable_fst))).exp
      have hiY j := admissibleCutoff_integrand_integrable_ae P U dens ε₀ Y hY
          (tsupport (f j : ℂ → ℝ)) (hfc j) (hfU j) γ r hrY ‖f j‖ (f j)
          (f j).continuous.measurable
          (fun x => (f j).norm_coe_le_norm x)
          (fun x hx => image_eq_zero_of_notMem_tsupport hx)
      have hiZ j : ∀ᵐ ω ∂P', Integrable (fun x => z j x (Z ω ε x)) ν := by
        simpa only [z, variance, hv, ε, ν, FiniteMeasure.toMeasure_mk] using admissibleCutoff_integrand_integrable_ae P' U dens ε₁ Z hZ
          (tsupport (f j : ℂ → ℝ)) (hfc j) (hfU j) γ r hrZ ‖f j‖ (f j)
          (f j).continuous.measurable
          (fun x => (f j).norm_coe_le_norm x)
          (fun x hx => image_eq_zero_of_notMem_tsupport hx)
      simpa [z, variance, ν, ε, FiniteMeasure.toMeasure_mk, regularizedLogChaosTestMass, hv] using spatialIntegral_vector_law_of_fdd_finite ν
        _ _ z
        (hY.measurableAtScale ε) (hZ.measurableAtScale ε) hz hiY hiZ hfdd
    intro n
    exact admissibleLogChaos_cutoff_vector_law_of_fdd γ (t n) ((hb n).trans (min_le_left _ _))
      ((hb n).trans (min_le_right _ _))
      (hfdd _ (Real.exp_pos _) (hb n))
  · intro j
    exact (hM.2.2.2 (f j) (hfc j) (hfU j)).comp ht
  · intro j
    exact (hN.2.2.2 (f j) (hfc j) (hfU j)).comp ht

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set
open scoped Distributions _root_.ENNReal Topology

/-! Inversion invariance of arbitrary GMC test vectors on annular charts. -/

/-- Every finite vector of compact annular test integrals of an arbitrary GMC has the same
law after inversion. No preferred version of the chaos is used. -/
theorem gmc_inversion_annular_test_vector_law
    {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (U : Set ℂ) (hUopen : IsOpen U) {m R : ℝ} (hm : 0 < m) (hR : 0 ≤ R)
    (hU : ∀ x ∈ U, 2 * m ≤ ‖x‖ ∧ ‖x‖ ≤ R)
    (f : Fin k → BoundedContinuousFunction ℂ ℝ)
    (hfc : ∀ j, HasCompactSupport (f j))
    (hfU : ∀ j, tsupport (f j) ⊆ U) :
    P.map (fun ω j => ∫ x, f j x ∂(M ω).map (fun z : ℂ => z⁻¹)) =
      P.map (fun ω j => ∫ x, f j x ∂M ω) := by
  let : IsProbabilityMeasure P := hX.1
  obtain ⟨Xc, hXc, _hconv⟩ := hM.2
  obtain ⟨g, hg, Z, N, hgap, hmem, hlim, hZ, hN, hNae⟩ :=
    isGMCOf_inversion_annular_version P X hX γ hγ hγ2 M hM Xc hXc U hUopen hm hR hU
  obtain ⟨A, hA, _hAfin, hAae⟩ :=
    isGMCOf_restrict_admissible_version P X hX γ hγ hγ2 M hM Xc hXc U hUopen
  let : IsFiniteMeasure gmcReferenceMeasure := ⟨lt_top_iff_ne_top.mpr gmcReferenceMeasure_univ_ne_top⟩
  let : IsFiniteMeasure (logRegularizationReference U (normPlus · ^ (-4 : ℝ))) := by
    conv => rhs; equals gmcReferenceMeasure.restrict U =>
      rw [logRegularizationReference_restrict_of_subset univ U
        (fun x => normPlus x ^ (-4 : ℝ)) hUopen.measurableSet (subset_univ _)]
      simp only [logRegularizationReference, Measure.restrict_univ, gmcReferenceMeasure]
    infer_instance
  have hfdd ε (_hε : 0 < ε) (_hεb : ε ≤ min (min (m / 2) 1) 1) n (xs : Fin n → ℂ) := inversionCircle_fdd_law P X hX P X hX Xc hXc
      (fun i => (xs i, Real.log (1 / ε)))
      (fun i ω => Z ω (xs i) (Real.log (1 / ε))) (fun i => hmem _ _)
      (fun i => g (xs i, Real.log (1 / ε))) (fun i => hg _)
      (fun i => hgap _) (fun i => hlim _)
  have hlaw := admissibleLogChaos_limit_vector_law_of_fdd P P U
    (fun x => normPlus x ^ (-4 : ℝ)) (min (m / 2) 1) 1
    (fun ω ε x => Z ω x (Real.log (1 / ε)))
    (fun ω ε x => Xc ω x (Real.log (1 / ε))) hZ (isCircleAverage_admissible P X hX Xc hXc U hUopen) γ N A hN hA hfdd f hfc hfU
  have heq (μ : Measure ℂ) (j : Fin k) :=
    integral_restrict_eq_integral_of_zero_on_compl μ U hUopen.measurableSet _
      (boundedContinuousFunction_eq_zero_off_tsupport_subset _ U (hfU j))
  exact (Measure.map_congr (by
    filter_upwards [hNae] with ω hω
    funext j
    rw [hω, heq])).symm.trans (hlaw.trans (Measure.map_congr (by
    filter_upwards [hAae] with ω hω
    funext j
    rw [← hω, heq])))

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Metric _root_.Set
open scoped Distributions _root_.ENNReal Topology

/-! Compact annular exhaustion for finite chaos measures with no atom at zero. -/

/-- A compact cutoff vanishing near zero and tending to one at every nonzero point. -/
def gmcInversionCutoff (n : ℕ) : BoundedContinuousFunction ℂ ℝ := by
  let b : ContDiffBump (0 : ℂ) := ⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩
  let c : ContDiffBump (0 : ℂ) := ⟨1 / ((n : ℝ) + 2), 2 / ((n : ℝ) + 2), by positivity,
    by apply div_lt_div_of_pos_right (by norm_num) (by positivity)⟩
  exact BoundedContinuousFunction.ofNormedAddCommGroup (fun x => b x * (1 - c x))
    (b.continuous.mul (continuous_const.sub c.continuous)) 1 (by
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg b.nonneg (sub_nonneg.mpr c.le_one))]
      exact (mul_le_of_le_one_right b.nonneg (sub_le_self _ c.nonneg)).trans b.le_one)

/-- The exhaustion cutoffs are nonnegative and bounded by one. -/
theorem gmcInversionCutoff_bounds (n : ℕ) (x : ℂ) :
    0 ≤ gmcInversionCutoff n x ∧ gmcInversionCutoff n x ≤ 1 := by
  let b : ContDiffBump (0 : ℂ) := ⟨n + 1, n + 2, by positivity, by linarith⟩
  let c : ContDiffBump (0 : ℂ) := ⟨1 / (n + 2), 2 / (n + 2), by positivity,
    by bound⟩
  exact ⟨mul_nonneg b.nonneg (sub_nonneg.mpr c.le_one),
    (mul_le_of_le_one_right b.nonneg (sub_le_self _ c.nonneg)).trans b.le_one⟩

/-- The support stays inside a closed bounded annulus. -/
theorem gmcInversionCutoff_support_bounds (n : ℕ) :
    ∀ x ∈ tsupport (gmcInversionCutoff n),
      1 / (n + 2) ≤ ‖x‖ ∧ ‖x‖ ≤ n + 2 := by
  let b : ContDiffBump (0 : ℂ) := ⟨n + 1, n + 2, by positivity, by linarith⟩
  let c : ContDiffBump (0 : ℂ) := ⟨1 / (n + 2), 2 / (n + 2), by positivity,
    by bound⟩
  have hmask : tsupport (1 - c ·) ⊆
      (ball 0 (1 / (n + 2)))ᶜ := by
    apply closure_minimal _ isOpen_ball.isClosed_compl
    intro x hx hxball
    exact hx (by simp only [c.one_of_mem_closedBall (ball_subset_closedBall hxball)]; simp)
  intro x hx
  have hhi := tsupport_mul_subset_left hx
  rw [b.tsupport_eq] at hhi
  exact ⟨by simpa using hmask (tsupport_mul_subset_right hx),
    by simpa using hhi⟩

/-- At each nonzero point, the annular cutoffs eventually equal one. -/
theorem gmcInversionCutoff_tendsto (x : ℂ) (hx : x ≠ 0) :
    Tendsto (gmcInversionCutoff · x) atTop (𝓝 1) := by
  let b : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    ⟨n + 1, n + 2, by positivity, by linarith⟩
  let c : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    ⟨1 / (n + 2), 2 / (n + 2), by positivity,
      by bound⟩
  have ht : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    convert (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp
      (tendsto_add_atTop_nat 2) using 1
    ext n
    simp [Nat.cast_add]
  have hb : ∀ᶠ n : ℕ in atTop, ‖x‖ ≤ n + 1 := by
    filter_upwards [(tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
        (eventually_ge_atTop _)] with n hn
    exact hn.trans (by linarith)
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [hb, ht.eventually (gt_mem_nhds (norm_pos_iff.mpr hx))] with n hn hm
  have hc0 := image_eq_zero_of_notMem_tsupport (by
    rw [(c n).tsupport_eq]
    simpa using hm)
  change 1 = b n x * (1 - c n x)
  rw [(b n).one_of_mem_closedBall (by
    simpa using hn), hc0]
  norm_num

/-- The cutoff has compact support. -/
theorem gmcInversionCutoff_hasCompactSupport (n : ℕ) :
    HasCompactSupport (gmcInversionCutoff n) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) ((n : ℝ) + 2))
  intro x hx
  simpa only [mem_closedBall, dist_zero_right] using
    (gmcInversionCutoff_support_bounds n x (subset_tsupport _ hx)).2

/-- Annular truncation converges in integral for every bounded continuous test. -/
theorem inversion_cutoff_integral_tendsto (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hzero : μ {0} = 0) (f : BoundedContinuousFunction ℂ ℝ) :
    Tendsto (fun n => ∫ x, f x * gmcInversionCutoff n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hne : ∀ᵐ x ∂μ, x ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, ofPred_eq_eq_singleton] using hzero
  apply tendsto_integral_of_dominated_convergence (bound := fun _ => ‖f‖)
  · fun_prop
  · fun_prop
  · intro n
    exact Filter.Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs (gmcInversionCutoff n x), abs_of_nonneg (gmcInversionCutoff_bounds n x).1]
      exact (mul_le_of_le_one_right (norm_nonneg _) (gmcInversionCutoff_bounds n x).2).trans (BoundedContinuousFunction.norm_coe_le_norm f x)
  · filter_upwards [hne] with x hx
    simpa using tendsto_const_nhds.mul (gmcInversionCutoff_tendsto x hx)

/-- Multiplying a bounded test by the cutoff puts it in an open bounded annulus. -/
theorem gmcInversionCutoff_test_annular (n : ℕ) (f : BoundedContinuousFunction ℂ ℝ) :
    HasCompactSupport (f * gmcInversionCutoff n) ∧
    tsupport (f * gmcInversionCutoff n) ⊆
      {x : ℂ | 1 / (2 * (n + 2)) < ‖x‖ ∧ ‖x‖ < n + 3} := by
  refine ⟨(gmcInversionCutoff_hasCompactSupport n).mul_left, ?_⟩
  intro x hx
  have h := gmcInversionCutoff_support_bounds n x (tsupport_mul_subset_right hx)
  constructor
  · apply lt_of_lt_of_le _ h.1
    apply one_div_lt_one_div_of_lt
    · positivity
    · linarith
  · linarith

/-- Bounded continuous integrals are measurable for measurable finite random measures. -/
theorem finiteMeasure_bcf_integral_measurable
    {Ω : Type*} [MeasurableSpace Ω] (M : Ω → Measure ℂ) (hM : Measurable M)
    (hfin : ∀ ω, IsFiniteMeasure (M ω)) (f : BoundedContinuousFunction ℂ ℝ) :
    Measurable (fun ω => ∫ x, f x ∂M ω) := by
  let : ∀ ω, IsFiniteMeasure (M ω) := hfin
  have h : Measurable (fun ω =>
      (∫⁻ x, f.nnrealPart x ∂M ω).toReal -
      (∫⁻ x, (-f).nnrealPart x ∂M ω).toReal) := by
    fun_prop
  simpa only [BoundedContinuousFunction.integral_eq_integral_nnrealPart_sub,
    BoundedContinuousFunction.toReal_lintegral_coe_eq_integral, Function.comp_def, Pi.sub_apply] using h

/-- Inversion preserves every bounded continuous test vector of a measurable GMC version. -/
theorem gmc_inversion_test_vector_law
    {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (hmeas : Measurable M)
    (f : Fin k → BoundedContinuousFunction ℂ ℝ) :
    P.map (fun ω j => ∫ x, f j x ∂(M ω).map (fun z : ℂ => z⁻¹)) =
      P.map (fun ω j => ∫ x, f j x ∂M ω) := by
  let : IsProbabilityMeasure P := hX.1
  let N := fun ω => (M ω).map (fun z => z⁻¹)
  have hNmeas := (Measure.measurable_map _ measurable_inv).comp hmeas
  have hNfin : ∀ ω, IsFiniteMeasure (N ω) := by
    intro ω
    let := hM.1 ω
    infer_instance
  let q := fun n j => f j * gmcInversionCutoff n
  have hqm n j := finiteMeasure_bcf_integral_measurable M hmeas hM.1 (q n j)
  have hqn n j := finiteMeasure_bcf_integral_measurable N hNmeas hNfin (q n j)
  have hzero := gmc_atomless_at_zero_of_isGMCOf P X hX γ hγ hγ2 M hM
  apply gmc_limit_test_vector_law
    (fun n ω j => ∫ x, q n j x ∂N ω) (fun n ω j => ∫ x, q n j x ∂M ω)
    (fun ω j => ∫ x, f j x ∂N ω) (fun ω j => ∫ x, f j x ∂M ω)
  · intro n; exact (measurable_pi_iff.mpr (hqn n)).aemeasurable
  · intro n; exact (measurable_pi_iff.mpr (hqm n)).aemeasurable
  · exact (measurable_pi_iff.mpr (fun j =>
      finiteMeasure_bcf_integral_measurable N hNmeas hNfin _)).aemeasurable
  · exact (measurable_pi_iff.mpr (fun j =>
      finiteMeasure_bcf_integral_measurable M hmeas hM.1 _)).aemeasurable
  · intro n
    let U := {x : ℂ | 1 / (2 * (n + 2)) < ‖x‖ ∧ ‖x‖ < n + 3}
    apply gmc_inversion_annular_test_vector_law P X hX γ hγ hγ2 M hM U
      (isOpen_lt continuous_const continuous_norm |>.inter
        (isOpen_lt continuous_norm continuous_const))
      (m := 1 / (4 * (n + 2))) (R := n + 3)
      (by positivity) (by positivity)
    · intro x hx
      constructor
      · have he : 2 * (1 / (4 * ((n : ℝ) + 2))) = 1 / (2 * (n + 2)) := by
          field_simp
          norm_num
        exact he ▸ hx.1.le
      · exact hx.2.le
    · exact fun j => (gmcInversionCutoff_test_annular n _).1
    · exact fun j => (gmcInversionCutoff_test_annular n _).2
  · intro j
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hqn n j).aestronglyMeasurable)
    filter_upwards [(by
      filter_upwards [hzero] with ω hω
      change (M ω).map (fun z => z⁻¹) {0} = 0
      rw [Measure.map_apply measurable_inv (measurableSet_singleton 0)]
      simpa only [preimage, mem_singleton_iff, inv_eq_zero, ofPred_eq_eq_singleton] using hω)] with ω hω
    let := hNfin ω
    exact inversion_cutoff_integral_tendsto _ hω _
  · intro j
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hqm n j).aestronglyMeasurable)
    filter_upwards [hzero] with ω hω
    let := hM.1 ω
    exact inversion_cutoff_integral_tendsto _ hω _

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace Topology
open scoped Distributions _root_.ENNReal _root_.NNReal

/-- Inversion preserves finite vectors of open-set masses of a measurable GMC. -/
theorem gmc_inversion_open_mass_fintype_law
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (hmeas : Measurable M)
    (U : ι → Set ℂ) (hU : ∀ j, IsOpen (U j)) :
    P.map (fun ω j => (M ω).map (fun z : ℂ => z⁻¹) (U j)) =
      P.map (fun ω j => M ω (U j)) := by
  classical
  let : IsProbabilityMeasure P := hX.1
  let e := (Fintype.equivFin ι).symm
  let N := fun ω => (M ω).map (fun z : ℂ => z⁻¹)
  have hNmeas := (Measure.measurable_map _ measurable_inv).comp hmeas
  have hNfin : ∀ ω, IsFiniteMeasure (N ω) := by
    intro ω
    let := hM.1 ω
    infer_instance
  let q := fun n j => gmcOpenApprox _ (hU (e j)) n
  let A := fun ω j => (N ω (U (e j))).toReal
  let B := fun ω j => (M ω (U (e j))).toReal
  have hA : Measurable A := measurable_pi_iff.mpr fun j =>
    ((Measure.measurable_coe (hU (e j)).measurableSet).comp hNmeas).ennreal_toReal
  have hB : Measurable B := measurable_pi_iff.mpr fun j =>
    ((Measure.measurable_coe (hU (e j)).measurableSet).comp hmeas).ennreal_toReal
  have hqn n j := finiteMeasure_bcf_integral_measurable N hNmeas hNfin (q n j)
  have hqm n j := finiteMeasure_bcf_integral_measurable M hmeas hM.1 (q n j)
  have hlaw : P.map A = P.map B := by
    apply gmc_limit_test_vector_law
      (fun n ω j => ∫ x, q n j x ∂N ω) (fun n ω j => ∫ x, q n j x ∂M ω) A B
    · intro n; exact (measurable_pi_iff.mpr (hqn n)).aemeasurable
    · intro n; exact (measurable_pi_iff.mpr (hqm n)).aemeasurable
    · exact hA.aemeasurable
    · exact hB.aemeasurable
    · intro n
      exact gmc_inversion_test_vector_law P X hX γ hγ hγ2 M hM hmeas _
    · intro j
      apply tendstoInMeasure_of_tendsto_ae (fun n => (hqn n j).aestronglyMeasurable)
      exact Filter.Eventually.of_forall fun ω => by
        let := hNfin ω
        exact gmcOpenApprox_integral_tendsto _ _ _
    · intro j
      apply tendstoInMeasure_of_tendsto_ae (fun n => (hqm n j).aestronglyMeasurable)
      exact Filter.Eventually.of_forall fun ω => by
        let := hM.1 ω
        exact gmcOpenApprox_integral_tendsto _ _ _
  let post := fun v : Fin (Fintype.card ι) → ℝ =>
    fun j : ι => ENNReal.ofReal (v (e.symm j))
  have hp : Measurable post := by fun_prop
  trans (P.map A).map post
  · conv_lhs => lhs; equals post ∘ A =>
      symm
      funext ω j
      simp only [post, A, Function.comp_apply, Equiv.apply_symm_apply]
      let := hNfin ω
      exact ENNReal.ofReal_toReal (measure_ne_top _ _)
    rw [Measure.map_map hp hA]
  refine Eq.trans (congrArg _ hlaw) ?_
  rw [Measure.map_map hp hB]
  congr 1
  funext ω j
  simp only [post, B, Function.comp_apply, Equiv.apply_symm_apply]
  let := hM.1 ω
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

private abbrev InversionFiniteMeasure := {μ : Measure ℂ // IsFiniteMeasure μ}
private abbrev InversionOpen := {U : Set ℂ // IsOpen U}
private def inversionMeasureCode (μ : InversionFiniteMeasure) : InversionOpen → ℝ≥0∞ :=
  fun U => μ.1 U.1

/-- Finite random measure laws are determined by their finite vectors of open masses. -/
theorem finite_random_measure_law_of_open_fdd
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (M N : Ω → Measure ℂ) (hM : Measurable M) (hN : Measurable N)
    (hMf : ∀ ω, IsFiniteMeasure (M ω)) (hNf : ∀ ω, IsFiniteMeasure (N ω))
    (hfdd : ∀ (ι : Type) [Fintype ι] (U : ι → Set ℂ), (∀ j, IsOpen (U j)) →
      P.map (fun ω j => M ω (U j)) = P.map (fun ω j => N ω (U j)))
    (H : Measure ℂ → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ ω, H (M ω) ∂P = ∫⁻ ω, H (N ω) ∂P := by
  classical
  let C := measurableCylinders (fun _ : InversionOpen => ℝ≥0∞)
  let mOutput : MeasurableSpace InversionFiniteMeasure :=
    MeasurableSpace.pi.comap inversionMeasureCode
  let : MeasurableSpace InversionFiniteMeasure := mOutput
  let outM : Ω → InversionFiniteMeasure := fun ω => ⟨M ω, hMf ω⟩
  let outN : Ω → InversionFiniteMeasure := fun ω => ⟨N ω, hNf ω⟩
  let Cout := Set.preimage inversionMeasureCode '' C
  have hgen : mOutput = MeasurableSpace.generateFrom Cout := by
    simp [mOutput, Cout, C, ← generateFrom_measurableCylinders,
      MeasurableSpace.comap_generateFrom]
  have hpi : IsPiSystem Cout := by
    intro A hA B hB hAB
    rcases hA with ⟨A', hA', rfl⟩
    rcases hB with ⟨B', hB', rfl⟩
    refine ⟨A' ∩ B', isPiSystem_measurableCylinders A' hA' B' hB' ?_, ?_⟩
    · rcases hAB with ⟨q, hq⟩
      exact ⟨inversionMeasureCode q, ⟨hq.1, hq.2⟩⟩
    · simp
  have hcode : Measurable inversionMeasureCode := Measurable.of_comap_le le_rfl
  have hom : Measurable outM := by
    rw [measurable_iff_comap_le]
    unfold this
    rw [MeasurableSpace.comap_comp]
    exact (measurable_pi_iff.mpr fun U => (Measure.measurable_coe U.2.measurableSet).comp hM).comap_le
  have hon : Measurable outN := by
    rw [measurable_iff_comap_le]
    unfold this
    rw [MeasurableSpace.comap_comp]
    exact (measurable_pi_iff.mpr fun U => (Measure.measurable_coe U.2.measurableSet).comp hN).comap_le
  have hforget : Measurable (fun q : InversionFiniteMeasure => q.1) := by
    let : ∀ q : InversionFiniteMeasure, IsFiniteMeasure q.1 := (·.2)
    apply Measurable.measure_of_isPiSystem (by rfl) isPiSystem_isOpen
    · intro s hs
      exact (measurable_pi_iff.mp hcode) ⟨s, hs⟩
    · exact (measurable_pi_iff.mp hcode) ⟨univ, isOpen_univ⟩
  have hLaw : P.map outM = P.map outN := by
    apply MeasureTheory.ext_of_generate_finite Cout hgen hpi
    · intro S hS
      rcases hS with ⟨A, hA, rfl⟩
      rcases (mem_measurableCylinders A).1 hA with ⟨s, As, hAs, rfl⟩
      let vm := fun ω (j : s) => M ω j.1.1
      let vn := fun ω (j : s) => N ω j.1.1
      have hm : Measurable vm := measurable_pi_iff.mpr fun j =>
        (Measure.measurable_coe j.1.2.measurableSet).comp hM
      have hn : Measurable vn := measurable_pi_iff.mpr fun j =>
        (Measure.measurable_coe j.1.2.measurableSet).comp hN
      have hv := hfdd s _ (·.1.2)
      have hs : MeasurableSet (inversionMeasureCode ⁻¹' cylinder s As) := by
        apply hcode
        rw [← generateFrom_measurableCylinders]
        exact MeasurableSpace.measurableSet_generateFrom
          (cylinder_mem_measurableCylinders (α := fun _ => ℝ≥0∞) s As hAs)
      rw [Measure.map_apply hom hs, Measure.map_apply hon hs]
      have h := congrArg (· As) hv
      rw [Measure.map_apply hm hAs, Measure.map_apply hn hAs] at h
      exact h
    · simp only [Measure.map_apply hom MeasurableSet.univ,
        Measure.map_apply hon MeasurableSet.univ, preimage_univ]
  have hh := hH.comp hforget
  refine Eq.trans (lintegral_map hh hom).symm ?_
  exact hLaw ▸ lintegral_map hh hon

/-- Inversion chart law of the equator chaos. -/
theorem equatorGFF_GMC_inversion_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (H : Measure ℂ → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ ω, H ((M ω).map (fun x => x⁻¹)) ∂P = ∫⁻ ω, H (M ω) ∂P := by
  obtain ⟨N, hNmeas, hNfin, hMN⟩ :=
    equatorGFF_GMC_measurable_version P X hX γ hγ hγ2 M hM
  have hN : IsGMCOf P X γ N := by
    obtain ⟨_, Xc, hXc, hconv⟩ := hM
    refine ⟨hNfin, Xc, hXc, fun f => ?_⟩
    exact tendstoInMeasure_integral_after_ae_measure_change
      _ M N f
      (hMN.mono fun _ h => h.symm) (hconv f)
  let : IsProbabilityMeasure P := hX.1
  let A := fun ω => (N ω).map (fun z => z⁻¹)
  have hAmeas := (Measure.measurable_map _ measurable_inv).comp hNmeas
  trans ∫⁻ ω, H (A ω) ∂P
  · apply lintegral_congr_ae
    filter_upwards [hMN] with ω hω
    rw [hω]
  rw [← equatorGFF_GMC_law_transport P X hX P X hX γ hγ hγ2 N hN M hM
    (fun _ μ => H μ) (hH.comp measurable_snd)]
  apply finite_random_measure_law_of_open_fdd P A N hAmeas hNmeas (by
    intro ω
    let := hNfin ω
    infer_instance) hNfin
  · intro ι _ U hU
    exact gmc_inversion_open_mass_fintype_law P X hX γ hγ hγ2 N hN hNmeas U hU
  · exact hH

/-- The real rho density is the product of the three chart factors away from its roots. -/
theorem rho_coulomb_weight (γ α₁ α₂ α₃ : ℝ) (x : ℂ) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    ENNReal.ofReal (normPlus x ^ (γ * (α₁ + α₂ + α₃)) /
      (‖x‖ ^ (γ * α₁) * ‖x - 1‖ ^ (γ * α₂))) =
    ENNReal.rpow (ENNReal.ofReal (normPlus x / ‖x‖)) (γ * α₁) *
      ENNReal.rpow (ENNReal.ofReal (normPlus x / ‖x - 1‖)) (γ * α₂) *
      ENNReal.rpow (ENNReal.ofReal (normPlus x)) (γ * α₃) := by
  have hn : 0 < normPlus x := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have h0 := norm_pos_iff.mpr hx0
  have h1 := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
  simp [ENNReal.rpow_eq_pow, ENNReal.ofReal_rpow_of_pos (div_pos hn h0),
    ENNReal.ofReal_rpow_of_pos (div_pos hn h1), ENNReal.ofReal_rpow_of_pos (p := γ * α₃) hn]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos hn h0).le _),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (div_pos hn h0).le _)
      (Real.rpow_nonneg (div_pos hn h1).le _))]
  congr 1
  rw [Real.div_rpow hn.le h0.le, Real.div_rpow hn.le h1.le, mul_add, mul_add,
    Real.rpow_add hn, Real.rpow_add hn]
  ring

/-- Rho agrees with the two finite roots and one infinity-root Coulomb mass for atomless roots. -/
theorem rho_eq_coulombMass (γ α₁ α₂ α₃ : ℝ) (μ : Measure ℂ)
    (h0 : μ {0} = 0) (h1 : μ {1} = 0) :
    rho γ μ α₁ α₂ α₃ = coulombMass γ μ ![α₁, α₂] ![0, 1] α₃ := by
  have ha0 : ∀ᵐ x ∂μ, x ≠ 0 := by
    rw [ae_iff]; simpa only [not_not, ofPred_eq_eq_singleton] using h0
  have ha1 : ∀ᵐ x ∂μ, x ≠ 1 := by
    rw [ae_iff]; simpa only [not_not, ofPred_eq_eq_singleton] using h1
  apply lintegral_congr_ae
  filter_upwards [ha0, ha1] with x hx0 hx1
  simpa using rho_coulomb_weight γ α₁ α₂ α₃ x hx0 hx1

/-- Every GMC version has the rho/Coulomb identity almost surely. -/
theorem gmc_rho_eq_coulombMass_ae
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (α₁ α₂ α₃ : ℝ) :
    ∀ᵐ ω ∂P, rho γ (M ω) α₁ α₂ α₃ =
      coulombMass γ (M ω) ![α₁, α₂] ![0, 1] α₃ := by
  filter_upwards [gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ2 M hM 0,
    gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ2 M hM 1] with ω h0 h1
  exact rho_eq_coulombMass γ α₁ α₂ α₃ _ h0 h1
/-- The three-charge domain supplies every hypothesis of the global moment theorem. -/
theorem extendedSeiberg3_coulomb_parameters (γ α₁ α₂ α₃ : ℝ)
    (hα : ExtendedSeiberg3 γ α₁ α₂ α₃) :
    Function.Injective (![0, 1] : Fin 2 → ℂ) ∧
    (∀ k : Fin 2, (![α₁, α₂]) k < Q γ) ∧ α₃ < Q γ ∧
    ((2 * Q γ - ((∑ k : Fin 2, (![α₁, α₂]) k) + α₃)) / γ =
      -sExp γ α₁ α₂ α₃) ∧
    ((2 * Q γ - ((∑ k : Fin 2, (![α₁, α₂]) k) + α₃)) / γ < 4 / γ ^ 2) ∧
    (∀ k : Fin 2, (2 * Q γ - ((∑ k : Fin 2, (![α₁, α₂]) k) + α₃)) / γ <
      2 / γ * (Q γ - (![α₁, α₂]) k)) ∧
    ((2 * Q γ - ((∑ k : Fin 2, (![α₁, α₂]) k) + α₃)) / γ <
      2 / γ * (Q γ - α₃)) := by
  obtain ⟨h₁, h₂, h₃, hp⟩ := hα
  have he : (2 * Q γ - ((∑ k : Fin 2, (![α₁, α₂]) k) + α₃)) / γ =
      -sExp γ α₁ α₂ α₃ := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sExp]
    ring
  refine ⟨?_, ?_, h₃, he, ?_, ?_, ?_⟩
  · simp
  · intro k
    fin_cases k
    · exact h₁
    · exact h₂
  · exact he ▸ (lt_min_iff.mp hp).1
  · intro k
    rw [he]
    fin_cases k
    · exact (lt_min_iff.mp (lt_min_iff.mp hp).2).1
    · exact (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hp).2).2).1
  · exact he ▸ (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hp).2).2).2

/-- The target rho moment is exactly the specialized global Coulomb moment. -/
theorem rho_moment_eq_coulomb_moment
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (α₁ α₂ α₃ : ℝ) :
    (∫⁻ ω, ENNReal.rpow (rho γ (M ω) α₁ α₂ α₃) (-sExp γ α₁ α₂ α₃) ∂P) =
    ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) ![α₁, α₂] ![0, 1] α₃)
      ((2 * Q γ - ((∑ k : Fin 2, (![α₁, α₂]) k) + α₃)) / γ) ∂P := by
  rw [show (2 * Q γ - ((∑ k : Fin 2, (![α₁, α₂]) k) + α₃)) / γ =
    -sExp γ α₁ α₂ α₃ by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sExp]
    ring]
  apply lintegral_congr_ae
  filter_upwards [gmc_rho_eq_coulombMass_ae P X hX γ hγ hγ2 M hM α₁ α₂ α₃] with ω hω
  rw [hω]

/-! Exact transport of Wick cutoffs under a measure-preserving involution. -/

/-- Mapping a density through a measure-preserving involution composes the density with that
involution. -/
theorem measurePreserving_involutive_map_withDensity
    {α : Type*} [MeasurableSpace α] (φ : α → α) (μ : Measure α)
    (hφ : MeasurePreserving φ μ μ) (hinv : Function.Involutive φ)
    (g : α → ℝ≥0∞) (hg : Measurable g) :
    (μ.withDensity g).map φ = μ.withDensity (fun x => g (φ x)) := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hφ.measurable hs, withDensity_apply _ (hs.preimage hφ.measurable),
    withDensity_apply _ hs]
  refine Eq.trans ?_ ((hφ.restrict_preimage hs).lintegral_comp (hg.comp hφ.measurable))
  apply setLIntegral_congr_fun (hs.preimage hφ.measurable)
  intro x hx
  exact (congrArg g (hinv x)).symm

/-- The regularized equator chaos is the compactifying reference measure multiplied by its Wick
factor. -/
theorem regularizedGMC_eq_reference_withDensity
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Xc : Ω → ℂ → ℝ → ℝ) (γ r : ℝ) (ω : Ω)
    (hwick : Measurable (fun x => ENNReal.ofReal
      (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P))) ) :
    regularizedGMC P Xc γ r ω = gmcReferenceMeasure.withDensity
      (fun x : ℂ => ENNReal.ofReal
        (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P))) := by
  apply Measure.ext
  intro s hs
  calc
    _ = ∫⁻ x in s, ENNReal.ofReal
        (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P) *
          normPlus x ^ (-4 : ℝ)) ∂volume := withDensity_apply _ hs
    _ = ∫⁻ x in s, ENNReal.ofReal
        (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P))
          ∂gmcReferenceMeasure := by
        have hweight : ∫⁻ x in s, ENNReal.ofReal
            (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P))
              ∂gmcReferenceMeasure =
            ∫⁻ x in s, refWeight x * ENNReal.ofReal
              (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P)) ∂volume := setLIntegral_withDensity_eq_setLIntegral_mul volume
            refWeight_measurable hwick hs
        rw [hweight]
        apply setLIntegral_congr_fun hs
        intro x hx
        refine Eq.trans (ENNReal.ofReal_mul (Real.exp_pos _).le) ?_
        simp [refWeight, mul_comm]
    _ = _ := (withDensity_apply _ hs).symm

end DOZZ.Proofs
