/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GFF.EnergyPositivity

/-! # Mixed-energy estimates for the smooth annular approximations to the equator law -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DOZZ

/-- The mixed raw-log energy of the `n`th and `k`th annular probability densities. -/
noncomputable def annularMixedEnergy (n k : ℕ) : ℝ :=
  ∫ q : ℂ × ℂ,
    annularProbabilityDensity n q.1 * annularProbabilityDensity k q.2 *
      (-Real.log ‖q.1 - q.2‖)
    ∂((volume : Measure ℂ).prod (volume : Measure ℂ))

theorem integrable_annularMixedEnergyIntegrand (n k : ℕ) :
    Integrable
      (fun q : ℂ × ℂ =>
        annularProbabilityDensity n q.1 * annularProbabilityDensity k q.2 *
          (-Real.log ‖q.1 - q.2‖))
      ((volume : Measure ℂ).prod (volume : Measure ℂ)) :=
  (integral_complexLogKernelPair_eq_vec _ _ (continuous_annularProbabilityDensity n)
    (continuous_annularProbabilityDensity k) (hasCompactSupport_annularProbabilityDensity n)
    (hasCompactSupport_annularProbabilityDensity k)).1

theorem abs_annularMixedEnergy_le (n k : ℕ) :
    |annularMixedEnergy n k| ≤
      1 / ((n : ℝ) + 2) + 2 / ((k : ℝ) + 2) := by
  let ρ := annularProbabilityDensity n
  let V := annularLogPotential k
  let c := 1 / ((n : ℝ) + 2) + 2 / ((k : ℝ) + 2)
  have hPair := integral_logKernel_annular ρ (continuous_annularProbabilityDensity n)
    (hasCompactSupport_annularProbabilityDensity n) k
  calc |annularMixedEnergy n k| = |∫ z : ℂ, ρ z * V z| := by
        rw [show annularMixedEnergy n k = -(∫ z : ℂ, ρ z * V z) from hPair.2, abs_neg]
    _ ≤ ∫ z : ℂ, |ρ z * V z| := abs_integral_le_integral_abs
    _ ≤ ∫ z : ℂ, c * ρ z := integral_mono_ae hPair.1.norm ((integrable_annularProbabilityDensity n).const_mul c)
        (ae_of_all _ fun z => by
          by_cases h0 : ρ z = 0
          · simp [h0]
          · have hnn := annularProbabilityDensity_nonneg n z
            have hV : |V z| ≤ c := by
              have htri := abs_add_le (V z - Real.log (max 1 ‖z‖)) (Real.log (max 1 ‖z‖))
              rw [sub_add_cancel] at htri
              linarith [abs_annularLogPotential_sub_logPlus k z, abs_logPlus_of_annularDensity_ne_zero n z h0]
            dsimp only
            rw [abs_mul, abs_of_nonneg hnn]
            exact (mul_le_mul_of_nonneg_left hV hnn).trans_eq (mul_comm _ _))
    _ = c := by rw [integral_const_mul, integral_annularProbabilityDensity, mul_one]

private lemma abs_annularCenteredPairing_sub_gffCov_le_aux (f g : TestFn) (n k : ℕ) :
    |GaussianFields.abkLogCovariancePairing
        (annularCenteredTestFn f n) (annularCenteredTestFn g k) - gffCov f g| ≤
      |testMass g| * (2 / ((k : ℝ) + 2) * ∫ z : ℂ, |f z|) +
        |testMass f| * (2 / ((n : ℝ) + 2) * ∫ z : ℂ, |g z|) +
        |testMass f * testMass g| * (1 / ((n : ℝ) + 2) + 2 / ((k : ℝ) + 2)) := by
  let m := testMass f; let p := testMass g
  let ρn := annularProbabilityDensity n; let ρk := annularProbabilityDensity k
  let μ : Measure (ℂ × ℂ) := (volume : Measure ℂ).prod (volume : Measure ℂ)
  have hρnc := continuous_annularProbabilityDensity n; have hρkc := continuous_annularProbabilityDensity k
  have hρncs := hasCompactSupport_annularProbabilityDensity n; have hρkcs := hasCompactSupport_annularProbabilityDensity k
  have hA := (integral_complexLogKernelPair_eq_vec f g f.continuous g.continuous f.hasCompactSupport g.hasCompactSupport).1
  have hB := (integral_complexLogKernelPair_eq_vec f ρk f.continuous hρkc f.hasCompactSupport hρkcs).1
  have hC := (integral_complexLogKernelPair_eq_vec ρn g hρnc g.continuous hρncs g.hasCompactSupport).1
  have hD := (integral_complexLogKernelPair_eq_vec ρn ρk hρnc hρkc hρncs hρkcs).1
  have hpair : GaussianFields.abkLogCovariancePairing (annularCenteredTestFn f n) (annularCenteredTestFn g k) =
      ∫ q : ℂ × ℂ, (f q.1 - m * ρn q.1) * (g q.2 - p * ρk q.2) * (-Real.log ‖q.1 - q.2‖) ∂μ := by
    let ψ := annularCenteredTestFn f n; let φ := annularCenteredTestFn g k
    have hψC : Continuous (fun z => ψ (complexLinearEquivVecTwo z)) := ψ.continuous.comp complexLinearEquivVecTwo.continuous
    have hφC : Continuous (fun z => φ (complexLinearEquivVecTwo z)) := φ.continuous.comp complexLinearEquivVecTwo.continuous
    have htr := (integral_complexLogKernelPair_eq_vec _ _ hψC hφC
      (ψ.hasCompactSupport.comp_homeomorph complexLinearEquivVecTwo.toHomeomorph)
      (φ.hasCompactSupport.comp_homeomorph complexLinearEquivVecTwo.toHomeomorph)).2
    unfold GaussianFields.abkLogCovariancePairing GaussianFields.abkKernelPairing
    calc _ = ∫ r : GaussianFields.Vec 2 × GaussianFields.Vec 2,
            ψ (complexLinearEquivVecTwo (complexLinearEquivVecTwo.symm r.1)) *
              φ (complexLinearEquivVecTwo (complexLinearEquivVecTwo.symm r.2)) *
              GaussianFields.abkLogCovarianceKernel r.1 r.2 ∂(volume.prod volume) :=
          integral_congr_ae (ae_of_all _ fun r => by simp only [ψ, φ, ContinuousLinearEquiv.apply_symm_apply])
      _ = ∫ q : ℂ × ℂ, ψ (complexLinearEquivVecTwo q.1) * φ (complexLinearEquivVecTwo q.2) *
            (-Real.log ‖q.1 - q.2‖) ∂μ := htr.symm
      _ = _ := integral_congr_ae (ae_of_all _ fun q => by
            simp only [ψ, φ, complexLinearEquivVecTwo_apply, annularCenteredTestFn_complexValue]; rfl)
  have hswap : (∫ q : ℂ × ℂ, ρn q.1 * g q.2 * (-Real.log ‖q.1 - q.2‖) ∂μ) = annularCrossEnergy g n := by
    calc _ = ∫ q : ℂ × ℂ, g q.swap.1 * ρn q.swap.2 * (-Real.log ‖q.swap.1 - q.swap.2‖) ∂μ :=
          integral_congr_ae (ae_of_all _ fun q => by dsimp; rw [norm_sub_rev]; ring)
      _ = _ := integral_prod_swap (f := fun q : ℂ × ℂ => g q.1 * ρn q.2 * (-Real.log ‖q.1 - q.2‖))
  have hexp : GaussianFields.abkLogCovariancePairing (annularCenteredTestFn f n) (annularCenteredTestFn g k) =
      testFnLogPairing f g - p * annularCrossEnergy f k - m * annularCrossEnergy g n +
        m * p * annularMixedEnergy n k := by
    have h1 := integral_sub (hA.sub (hB.const_mul p)) ((hC.const_mul m).sub (hD.const_mul (m * p)))
    have h2 := integral_sub hA (hB.const_mul p)
    have h3 := integral_sub (hC.const_mul m) (hD.const_mul (m * p))
    simp only [Pi.sub_apply] at h1 h2 h3
    rw [hpair, show (fun q : ℂ × ℂ => (f q.1 - m * ρn q.1) * (g q.2 - p * ρk q.2) * (-Real.log ‖q.1 - q.2‖)) =
      fun q => (f q.1 * g q.2 * (-Real.log ‖q.1 - q.2‖) - p * (f q.1 * ρk q.2 * (-Real.log ‖q.1 - q.2‖))) -
        (m * (ρn q.1 * g q.2 * (-Real.log ‖q.1 - q.2‖)) - m * p * (ρn q.1 * ρk q.2 * (-Real.log ‖q.1 - q.2‖))) from
      funext fun q => by ring,
      h1, h2, h3, integral_const_mul, integral_const_mul, integral_const_mul,
      hswap, ← testFnLogPairing_eq_complex f g]
    change _ - p * annularCrossEnergy f k - (m * annularCrossEnergy g n - m * p * annularMixedEnergy n k) = _
    ring
  rw [hexp, gffCov_eq_equatorLogEnergy, show testFnLogPairing f g - p * annularCrossEnergy f k -
      m * annularCrossEnergy g n + m * p * annularMixedEnergy n k -
      (testFnLogPairing f g + testFnPotential f * p + m * testFnPotential g) =
      -p * (annularCrossEnergy f k + testFnPotential f) +
        -(m * (annularCrossEnergy g n + testFnPotential g)) + m * p * annularMixedEnergy n k by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left (abs_annularCrossEnergy_add_testFnPotential f k) (abs_nonneg _)
  · rw [abs_neg, abs_mul]; exact mul_le_mul_of_nonneg_left (abs_annularCrossEnergy_add_testFnPotential g n) (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_annularMixedEnergy_le n k) (abs_nonneg _)

/-- The mixed annular centered energies converge quantitatively to the pinned covariance. -/
theorem abs_annularCenteredPairing_sub_gffCov_le (f : TestFn) (n k : ℕ) :
    |GaussianFields.abkLogCovariancePairing
        (annularCenteredTestFn f n) (annularCenteredTestFn f k) - gffCov f f| ≤
      (2 * (|testMass f| * (∫ z : ℂ, |f z|) + (testMass f) ^ 2)) *
        (1 / ((n : ℝ) + 2) + 1 / ((k : ℝ) + 2)) := by
  refine (abs_annularCenteredPairing_sub_gffCov_le_aux f f n k).trans ?_
  rw [← sq (testMass f), abs_of_nonneg (sq_nonneg (testMass f))]
  have h1 : 0 ≤ (testMass f) ^ 2 * (1 / ((n : ℝ) + 2)) := by positivity
  simp only [div_eq_mul_inv] at h1 ⊢; linarith

/-- The diagonal sequence of mixed annular pairings converges to the pinned covariance. -/
theorem tendsto_annularCenteredPairing_gffCov (f g : TestFn) :
    Tendsto
      (fun n => GaussianFields.abkLogCovariancePairing
        (annularCenteredTestFn f n) (annularCenteredTestFn g n))
      atTop (𝓝 (gffCov f g)) := by
  set C := 2 * (|testMass g| * (∫ z : ℂ, |f z|) + |testMass f| * (∫ z : ℂ, |g z|) + |testMass f * testMass g|)
  have hδ : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 2)) atTop (𝓝 0) := by
    convert (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2) using 1
    ext j; simp [Nat.cast_add]
  have hB : Tendsto (fun j : ℕ => C * (2 / ((j : ℝ) + 2))) atTop (𝓝 0) := by
    convert hδ.const_mul (2 * C) using 1
    · ext j; ring
    · simp
  have hbd (j : ℕ) : |GaussianFields.abkLogCovariancePairing (annularCenteredTestFn f j)
      (annularCenteredTestFn g j) - gffCov f g| ≤ C * (2 / ((j : ℝ) + 2)) := by
    refine (abs_annularCenteredPairing_sub_gffCov_le_aux f g j j).trans ?_
    have hLf : 0 ≤ ∫ z : ℂ, |f z| := integral_nonneg fun _ => abs_nonneg _
    have hLg : 0 ≤ ∫ z : ℂ, |g z| := integral_nonneg fun _ => abs_nonneg _
    have hinv : 0 ≤ ((j : ℝ) + 2)⁻¹ := by positivity
    have hmp : 0 ≤ |testMass f * testMass g| := abs_nonneg _
    dsimp [C]; simp only [div_eq_mul_inv]; nlinarith [mul_nonneg (abs_nonneg (testMass f)) hLg,
      mul_nonneg (abs_nonneg (testMass g)) hLf]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tendsto_const_nhds.sub hB) (by simpa using tendsto_const_nhds.add hB)
    (fun j => by linarith [(abs_le.mp (hbd j)).1]) (fun j => by linarith [(abs_le.mp (hbd j)).2])

end DOZZ
