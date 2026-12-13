/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GFF.AnnularEnergyConvergence
public import GaussianFields.LogCorrelated.ABK.TestFunctionAlgebra

/-! # DOZZ.GFF.EquatorField -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace DOZZ

noncomputable def equatorKernelApprox (f : TestFn) (n : ℕ) :
    GaussianFields.ScaleSpaceWhiteNoiseHilbert 2 :=
  let ζ := GaussianFields.abkStandardCutoff 2
  Real.sqrt (2 * Real.pi) • GaussianFields.abkLogKernelLp (GaussianFields.abkNormalization ζ) ζ
    (annularCenteredTestFn f n)
    (GaussianFields.memLp_abkLogKernelProd_canonical (by norm_num) ζ (annularCenteredTestFn f n))

theorem inner_equatorKernelApprox_eq_pairing (f g : TestFn) (n k : ℕ) :
    ⟪equatorKernelApprox f n, equatorKernelApprox g k⟫_ℝ =
      GaussianFields.abkLogCovariancePairing (annularCenteredTestFn f n) (annularCenteredTestFn g k) := by
  let ζ := GaussianFields.abkStandardCutoff 2
  have hcov : ⟪GaussianFields.abkLogKernelLp (GaussianFields.abkNormalization ζ) ζ (annularCenteredTestFn f n)
      (GaussianFields.memLp_abkLogKernelProd_canonical (by norm_num) ζ _),
      GaussianFields.abkLogKernelLp (GaussianFields.abkNormalization ζ) ζ (annularCenteredTestFn g k)
      (GaussianFields.memLp_abkLogKernelProd_canonical (by norm_num) ζ _)⟫_ℝ =
      GaussianFields.abkLGFCovarianceConstant 2 *
        GaussianFields.abkLogCovariancePairing (annularCenteredTestFn f n) (annularCenteredTestFn g k) :=
    (GaussianFields.covariance_scaleSpaceWhiteNoiseL2 _ _).symm.trans
      (GaussianFields.covariance_abkLogCorrelatedFieldL2Canonical_eq_logCovariancePairing (by norm_num) ζ _ _)
  have hscale : (Real.sqrt (2 * Real.pi)) ^ 2 * GaussianFields.abkLGFCovarianceConstant 2 = 1 := by
    rw [abkLGFCovarianceConstant_two_eq_one_div_two_pi, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
    field_simp [ne_of_gt Real.pi_pos]
  rw [equatorKernelApprox, equatorKernelApprox, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hcov]
  calc _ = (Real.sqrt (2 * Real.pi)) ^ 2 * GaussianFields.abkLGFCovarianceConstant 2 *
          GaussianFields.abkLogCovariancePairing (annularCenteredTestFn f n) (annularCenteredTestFn g k) := by ring
    _ = _ := by rw [hscale, one_mul]

theorem equatorKernelApprox_tendsto (f : TestFn) :
    Tendsto (equatorKernelApprox f) atTop (𝓝 (limUnder atTop (equatorKernelApprox f))) := by
  refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  let C : ℝ := 2 * ((|testMass f| * ∫ z : ℂ, |f z|) + (testMass f) ^ 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hδ : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 2)) atTop (𝓝 0) := by
    convert (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2) using 1
    ext j; simp [Nat.cast_add]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hδ.eventually (gt_mem_nhds (div_pos (sq_pos_of_pos hε) (by positivity : 0 < 16 * (C + 1)))))
  refine ⟨N, fun m hm n hn => ?_⟩
  let Q (i j : ℕ) := GaussianFields.abkLogCovariancePairing (annularCenteredTestFn f i) (annularCenteredTestFn f j)
  let G := gffCov f f
  have hnn (i : ℕ) : ‖equatorKernelApprox f i‖ ^ 2 = Q i i :=
    (inner_self_eq_norm_sq_to_K _).symm.trans (inner_equatorKernelApprox_eq_pairing f f i i)
  have hsq : ‖equatorKernelApprox f m - equatorKernelApprox f n‖ ^ 2 ≤ 4 * C * (1 / ((m : ℝ) + 2) + 1 / ((n : ℝ) + 2)) := by
    have herr (i j : ℕ) : |Q i j - G| ≤ C * (1 / ((i : ℝ) + 2) + 1 / ((j : ℝ) + 2)) :=
      abs_annularCenteredPairing_sub_gffCov_le f i j
    rw [norm_sub_sq_real, hnn m, hnn n, inner_equatorKernelApprox_eq_pairing f f m n]
    have h1 := (abs_le.1 (herr m m)).2; have h2 := (abs_le.1 (herr n n)).2; have h3 := (abs_le.1 (herr m n)).1
    dsimp [Q, G] at h1 h2 h3 ⊢; linarith
  have hdm : 1 / ((m : ℝ) + 2) ≤ 1 / ((N : ℝ) + 2) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 2)
  have hdn : 1 / ((n : ℝ) + 2) ≤ 1 / ((N : ℝ) + 2) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 2)
  have hlt : ‖equatorKernelApprox f m - equatorKernelApprox f n‖ ^ 2 < ε ^ 2 := by
    have h1 : ‖equatorKernelApprox f m - equatorKernelApprox f n‖ ^ 2 ≤ 8 * (C + 1) * (1 / ((N : ℝ) + 2)) := by
      have : 0 ≤ 1 / ((N : ℝ) + 2) := by positivity
      nlinarith
    have h2 : 8 * (C + 1) * (1 / ((N : ℝ) + 2)) < 8 * (C + 1) * (ε ^ 2 / (16 * (C + 1))) :=
      mul_lt_mul_of_pos_left (hN N le_rfl) (by positivity)
    have h3 : 8 * (C + 1) * (ε ^ 2 / (16 * (C + 1))) = ε ^ 2 / 2 := by
      have : C + 1 ≠ 0 := by linarith
      field_simp; ring
    nlinarith [sq_pos_of_pos hε]
  rw [dist_eq_norm]; nlinarith [norm_nonneg (equatorKernelApprox f m - equatorKernelApprox f n)]

/-- The finite-energy extension of the annular ABK kernel map to all test functions. -/
noncomputable def equatorKernelLimitMap :
    TestFn →ₗ[ℝ] GaussianFields.ScaleSpaceWhiteNoiseHilbert 2 where
  toFun f := limUnder atTop (equatorKernelApprox f)
  map_add' f g := by
    let ζ := GaussianFields.abkStandardCutoff 2
    have hadd (n : ℕ) : equatorKernelApprox (f + g) n = equatorKernelApprox f n + equatorKernelApprox g n := by
      have hct : annularCenteredTestFn (f + g) n = annularCenteredTestFn f n + annularCenteredTestFn g n :=
        GaussianFields.MeanZeroTestFunction.ext fun x => by
          have hf := testFnVec_eq_annularCenteredTestFn_add f n x
          have hg := testFnVec_eq_annularCenteredTestFn_add g n x
          have hfg := testFnVec_eq_annularCenteredTestFn_add (f + g) n x
          have hmass : testMass (f + g) = testMass f + testMass g :=
            integral_add (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
              (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)
          change annularCenteredTestFn (f + g) n x = annularCenteredTestFn f n x + annularCenteredTestFn g n x
          have hfg0 : (f + g) (complexLinearEquivVecTwo.symm x) = f (complexLinearEquivVecTwo.symm x) + g (complexLinearEquivVecTwo.symm x) := rfl
          simp only [testFnVec, hfg0, hmass] at hf hg hfg; linarith
      have hsum' := GaussianFields.memLp_abkLogKernelProd_canonical (by norm_num : 0 < 2) ζ (annularCenteredTestFn (f + g) n)
      rw [hct] at hsum'
      have hlp := GaussianFields.abkLogKernelLp_add (GaussianFields.abkNormalization ζ) ζ
        (annularCenteredTestFn f n) (annularCenteredTestFn g n)
        (GaussianFields.memLp_abkLogKernelProd_canonical (by norm_num) ζ _)
        (GaussianFields.memLp_abkLogKernelProd_canonical (by norm_num) ζ _) hsum'
      dsimp only [ζ] at hlp
      simp only [equatorKernelApprox, hct, hlp, smul_add]
    exact tendsto_nhds_unique (equatorKernelApprox_tendsto (f + g))
      (((equatorKernelApprox_tendsto f).add (equatorKernelApprox_tendsto g)).congr fun n => (hadd n).symm)
  map_smul' a f := by
    let ζ := GaussianFields.abkStandardCutoff 2
    have hsmul (n : ℕ) : equatorKernelApprox (a • f) n = a • equatorKernelApprox f n := by
      have hct : annularCenteredTestFn (a • f) n = a • annularCenteredTestFn f n :=
        GaussianFields.MeanZeroTestFunction.ext fun x => by
          have hf := testFnVec_eq_annularCenteredTestFn_add f n x
          have haf := testFnVec_eq_annularCenteredTestFn_add (a • f) n x
          have hmass : testMass (a • f) = a * testMass f := integral_const_mul a f
          change annularCenteredTestFn (a • f) n x = a * annularCenteredTestFn f n x
          have haf0 : (a • f) (complexLinearEquivVecTwo.symm x) = a * f (complexLinearEquivVecTwo.symm x) := rfl
          simp only [testFnVec, haf0, hmass] at hf haf; linear_combination a * hf - haf
      have hsm' := GaussianFields.memLp_abkLogKernelProd_canonical (by norm_num : 0 < 2) ζ (annularCenteredTestFn (a • f) n)
      rw [hct] at hsm'
      have hlp := GaussianFields.abkLogKernelLp_smul (GaussianFields.abkNormalization ζ) ζ a
        (annularCenteredTestFn f n) (GaussianFields.memLp_abkLogKernelProd_canonical (by norm_num) ζ _) hsm'
      dsimp only [ζ] at hlp
      simp only [equatorKernelApprox, hct, hlp, smul_smul, mul_comm]
    exact tendsto_nhds_unique (equatorKernelApprox_tendsto (a • f))
      ((((continuous_const_smul a).tendsto _).comp (equatorKernelApprox_tendsto f)).congr fun n => (hsmul n).symm)

/-- The equator-pinned field as an `L²`-valued real-linear map on test functions. -/
noncomputable def equatorFieldL2 :
    TestFn →ₗ[ℝ] Lp ℝ 2 (GaussianFields.scaleSpaceWhiteNoiseMeasure 2) :=
  (GaussianFields.scaleSpaceWhiteNoiseL2 2).toLinearMap.comp equatorKernelLimitMap

theorem inner_equatorKernelLimitMap_eq_gffCov (f g : TestFn) :
    ⟪equatorKernelLimitMap f, equatorKernelLimitMap g⟫_ℝ = gffCov f g :=
  tendsto_nhds_unique
    (((equatorKernelApprox_tendsto f).inner (equatorKernelApprox_tendsto g)).congr
      fun n => inner_equatorKernelApprox_eq_pairing f g n n)
    (tendsto_annularCenteredPairing_gffCov f g)

/-- Every test evaluation is centered Gaussian with variance the diagonal DOZZ covariance. -/
theorem map_equatorFieldL2_eq_gaussianReal (f : TestFn) :
    Measure.map (equatorFieldL2 f) (GaussianFields.scaleSpaceWhiteNoiseMeasure 2) =
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal (gffCov f f)) := by
  change Measure.map (GaussianFields.scalarWhiteNoiseL2 3 (equatorKernelLimitMap f))
      (GaussianFields.scalarWhiteNoiseMeasure 3) = _
  rw [GaussianFields.map_scalarWhiteNoiseL2_eq_gaussianReal,
    ← real_inner_self_eq_norm_sq, inner_equatorKernelLimitMap_eq_gffCov]

end DOZZ
