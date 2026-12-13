/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GFF.CovarianceAlgebra

@[expose] public noncomputable section

namespace DOZZ

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-!
# DOZZ.GFF.EnergyPositivity

Quantitative radial estimates for the finite-energy approximation to the equator measure.
-/

/-- The radial probability density is nonnegative at positive radii. -/
theorem annularRadiusLaw_nonneg (n : ℕ) {r : ℝ} (hr : 0 < r) :
    0 ≤ annularRadiusLaw n r := by
  exact mul_nonneg (mul_nonneg (by positivity) hr.le)
    (mul_nonneg (inv_nonneg.mpr (annularProfileMass_pos n).le)
      (annularProfile_nonneg n r))

/-- A logarithm of two maxima changes by at most twice the radial displacement from one. -/
theorem abs_log_max_sub_log_max_one (r t δ : ℝ) (hr : 0 < r)
    (hδ : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2) (hnear : |r - 1| ≤ δ) :
    |Real.log (max r t) - Real.log (max 1 t)| ≤ 2 * δ := by
  let a := max r t
  let b := max 1 t
  have ha := lt_of_lt_of_le hr (le_max_left r t)
  have hb := lt_of_lt_of_le zero_lt_one (le_max_left 1 t)
  have hab := (abs_max_sub_max_le_abs r 1 t).trans hnear
  have haHalf : 1 / 2 ≤ a := by
    have hrLower : 1 - δ ≤ r := by
      have := (abs_le.mp hnear).1
      linarith only [this]
    refine (le_trans ?_ hrLower).trans (le_max_left r t)
    linarith
  have hbOne : 1 ≤ b := le_max_left 1 t
  have hratio : |a / b - 1| ≤ δ := by
    field_simp
    rw [abs_div, abs_of_pos hb]
    apply (div_le_iff₀ hb).2
    linarith only [hab, mul_nonneg hδ (sub_nonneg.mpr hbOne)]
  have hratioInv : |b / a - 1| ≤ 2 * δ := by
    conv_lhs => arg 1; equals (b - a) / a => field_simp
    rw [abs_div, abs_of_pos ha]
    apply (div_le_iff₀ ha).2
    have hδa : δ ≤ 2 * δ * a := by
      linarith only [mul_nonneg hδ (sub_nonneg.mpr haHalf)]
    have hba : |b - a| ≤ δ := by simpa [abs_sub_comm] using hab
    linarith only [hba, hδa]
  have hq := div_pos ha hb
  have hlogUpper : Real.log (a / b) ≤ 2 * δ := by
    refine le_trans (Real.log_le_sub_one_of_pos hq) ?_
    trans δ
    · exact le_trans (le_abs_self _) hratio
    linarith
  have hlogLower : -Real.log (a / b) ≤ 2 * δ := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
    rw [Real.log_inv] at h
    calc
      -Real.log (a / b) ≤ (a / b)⁻¹ - 1 := h
      _ = b / a - 1 := by simp
      _ ≤ |b / a - 1| := le_abs_self _
      _ ≤ 2 * δ := hratioInv
  have hlog := (Real.log_div ha.ne' hb.ne').symm
  grind

/-- The annular logarithmic potential integrand is integrable on positive radii. A continuous
extension of the logarithm below radius `1/2` is harmless because the radial density vanishes
there. -/
theorem integrable_annularRadiusLaw_mul_logmax (n : ℕ) (t : ℝ) :
    Integrable (fun r => annularRadiusLaw n r * Real.log (max r t))
      (volume.restrict (Ioi 0)) := by
  let extLog : ℝ → ℝ := fun r => Real.log (max r (max t (1 / 2)))
  have hext : Continuous extLog := by
    apply (continuous_id.max continuous_const).log
    intro r
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right r _))
  have heq :
      (fun r => annularRadiusLaw n r * Real.log (max r t)) =
        (fun r => annularRadiusLaw n r * extLog r) := by
    funext r
    by_cases hrzero : annularRadiusLaw n r = 0
    · simp [hrzero]
    · have hrhalf :=
        (support_annularRadiusLaw_subset n (by assumption)).1
      dsimp [extLog]
      conv_rhs => arg 2; arg 1; equals max r t => grind
  exact ((((continuous_annularRadiusLaw n).mul hext).integrable_of_hasCompactSupport (hasCompactSupport_annularRadiusLaw n).mul_right).restrict).congr
    (Filter.Eventually.of_forall fun r => (congrFun heq r).symm)

/-- The radial logarithmic potential is uniformly close to the unit-circle potential. -/
theorem abs_annularLogPotential_sub_logmax (n : ℕ) (t : ℝ) :
    |(∫ r in Ioi 0,
        annularRadiusLaw n r * Real.log (max r t)) - Real.log (max 1 t)| ≤
      2 / ((n : ℝ) + 2) := by
  let δ := 1 / ((n : ℝ) + 2)
  have hδ : 0 < δ := by
    positivity
  have hpotInt := integrable_annularRadiusLaw_mul_logmax n t
  have hmassInt := integrable_annularRadiusLawOn n
  let c := Real.log (max 1 t)
  have hcInt :=
    hmassInt.const_mul c
  have hdiffInt : Integrable
      (fun r : ℝ => annularRadiusLaw n r * (Real.log (max r t) - c)) ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))) := by
    apply (hpotInt.sub hcInt).congr
    filter_upwards with r
    change annularRadiusLaw n r * Real.log (max r t) -
        c * annularRadiusLaw n r =
      _
    ring
  have hmass :=
    integral_annularRadiusLaw n
  have hbound :
      |(∫ r in Ioi 0, annularRadiusLaw n r * Real.log (max r t)) - c| ≤
        2 * δ := by
    conv_lhs => arg 1; equals (∫ r in Ioi 0,
      annularRadiusLaw n r * (Real.log (max r t) - c)) =>
      symm
      trans ∫ r in Ioi 0,
        annularRadiusLaw n r * Real.log (max r t) -
          c * annularRadiusLaw n r
      · apply integral_congr_ae
        filter_upwards with r
        ring_nf
      refine Eq.trans (integral_sub hpotInt hcInt) ?_
      simp [integral_const_mul, hmass, c]
    refine le_of_le_of_eq (b := ∫ r in Ioi (0 : ℝ), (2 * δ) * annularRadiusLaw n r) ?_ ?_
    · refine le_trans abs_integral_le_integral_abs ?_
      apply integral_mono_ae hdiffInt.norm (hmassInt.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      by_cases hzero : annularRadiusLaw n r = 0
      · simp [hzero]
      · have hradial : annularProbabilityRadial n r ≠ 0 := by
          intro hz
          apply hzero
          simp [annularRadiusLaw, hz]
        have hprofile : annularProfile n r ≠ 0 := by
          intro hz
          apply hradial
          simp [annularProbabilityRadial, hz]
        have hnonneg := annularRadiusLaw_nonneg n hr
        have hlog := abs_log_max_sub_log_max_one r t δ hr hδ.le (by
          apply one_div_le_one_div_of_le (by norm_num)
          exact_mod_cast Nat.le_add_left 2 n) (annularProfile_radius_bound n r hprofile).le
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnonneg]
        nlinarith
    rw [integral_const_mul, hmass]
    ring
  grind

/-- The planar logarithmic potential generated by the annular probability density. -/
def annularLogPotential (n : ℕ) (z : ℂ) : ℝ :=
  ∫ r in Ioi (0 : ℝ),
    annularRadiusLaw n r * Real.log (max r ‖z‖)

theorem abs_annularLogPotential_sub_logPlus (n : ℕ) (z : ℂ) :
    |annularLogPotential n z - Real.log (max 1 ‖z‖)| ≤
      2 / (n + 2) := abs_annularLogPotential_sub_logmax n _

/-- The logarithmic potential of a DOZZ test density is its complex-plane integral against
`log (max 1 ‖z‖)`. -/
theorem testFnPotential_eq_complex_logPlus (f : TestFn) :
    testFnPotential f =
      ∫ z : ℂ, f z * Real.log (max 1 ‖z‖) := by
  let u : GaussianFields.Vec 2 → ℝ := fun x =>
    testFnVec f x * logNormPlusVec x
  refine Eq.trans rfl ?_
  refine Eq.trans (volume_preserving_complexToVecTwo.integral_comp'
    (f := complexToVecTwo) (g := u)).symm ?_
  apply integral_congr_ae
  filter_upwards with z
  simp [u, testFnVec_complexToVecTwo, logNormPlusVec,
    euclideanNorm_complexToVecTwo]

theorem integrable_testFn_mul_logPlus (f : TestFn) :
    Integrable (fun z => f z * Real.log (max 1 ‖z‖))
      volume := by
  exact (f.continuous.mul (by
    apply (continuous_const.max continuous_norm).log
    intro z
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left 1 _)))).integrable_of_hasCompactSupport
    f.hasCompactSupport.mul_right

/-- On the support annulus, the unit-circle potential `log (max 1 ‖z‖)` is small. -/
theorem abs_logPlus_of_annularDensity_ne_zero (n : ℕ) (z : ℂ)
    (hz : annularProbabilityDensity n z ≠ 0) :
    |Real.log (max 1 ‖z‖)| ≤ 1 / ((n : ℝ) + 2) := by
  let δ : ℝ := 1 / (n + 2)
  have hδ : 0 < δ := by
    positivity
  have hnormUpper : ‖z‖ ≤ 1 + δ := by
    have h := (abs_le.mp (annularProbabilityDensity_radius_bound n z hz).le).2
    linarith
  have htLower := le_max_left 1 ‖z‖
  have htUpper : max 1 ‖z‖ ≤ 1 + δ :=
    max_le (by linarith) hnormUpper
  rw [abs_of_nonneg (Real.log_nonneg htLower)]
  refine le_trans (Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one htLower)) ?_
  linarith

def annularCrossEnergy (f : TestFn) (n : ℕ) : ℝ :=
  ∫ q : ℂ × ℂ,
    f q.1 * annularProbabilityDensity n q.2 * (-Real.log ‖q.1 - q.2‖)
    ∂((volume : Measure ℂ).prod (volume : Measure ℂ))

def annularSelfEnergy (n : ℕ) : ℝ :=
  ∫ q : ℂ × ℂ,
    annularProbabilityDensity n q.1 * annularProbabilityDensity n q.2 *
      (-Real.log ‖q.1 - q.2‖)
    ∂((volume : Measure ℂ).prod (volume : Measure ℂ))

/-- The annular cross energy converges to minus the pinned test potential, with an explicit
error controlled by the `L¹` norm of the test density. -/
theorem abs_annularCrossEnergy_add_testFnPotential (f : TestFn) (n : ℕ) :
    |annularCrossEnergy f n + testFnPotential f| ≤
      (2 / (n + 2)) * ∫ z : ℂ, |f z| := by
  let V := annularLogPotential n
  let L : ℂ → ℝ := fun z => Real.log (max 1 ‖z‖)
  let μ : Measure ℂ := volume
  have hV := integral_logKernel_annular f f.continuous f.hasCompactSupport n
  have hVInt := hV.1
  have hLInt := integrable_testFn_mul_logPlus f
  have hDiffInt : Integrable (fun z => f z * (L z - V z)) μ := by
    apply (hLInt.sub hVInt).congr
    filter_upwards with z
    change f z * L z - f z * V z = _
    ring
  have hCross := hV.2
  have hPointwise (z : ℂ) : |f z * (L z - V z)| ≤
      (2 / (n + 2)) * |f z| := by
    rw [abs_mul]
    have hpotential := abs_annularLogPotential_sub_logPlus n z
    have hpotential' : |L z - V z| ≤ 2 / (n + 2) := by
      grind
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hpotential' (abs_nonneg _)) ?_
    ring
  conv_lhs => rhs; equals ∫ z : ℂ, f z * (L z - V z) ∂μ =>
    rw [show annularCrossEnergy f n = -(∫ z : ℂ, f z * V z ∂μ) by
      assumption, testFnPotential_eq_complex_logPlus f]
    calc
      -(∫ z : ℂ, f z * V z ∂μ) + ∫ z : ℂ, f z * L z ∂μ =
          (∫ z : ℂ, f z * L z ∂μ) - ∫ z : ℂ, f z * V z ∂μ := by ring
      _ = ∫ z : ℂ, f z * L z - f z * V z ∂μ :=
        (integral_sub hLInt hVInt).symm
      _ = ∫ z : ℂ, f z * (L z - V z) ∂μ := by
        ring
  refine le_trans abs_integral_le_integral_abs ?_
  rw [← integral_const_mul]
  apply integral_mono_ae hDiffInt.norm (Integrable.const_mul (by
    have hf : Integrable f volume :=
      f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
    simpa [μ, Real.norm_eq_abs] using hf.norm) _)
  filter_upwards with z
  exact hPointwise z

theorem annularProbabilityDensity_nonneg (n : ℕ) (z : ℂ) :
    0 ≤ annularProbabilityDensity n z := by
  exact mul_nonneg (inv_nonneg.mpr (annularProfileMass_pos n).le)
    (annularProfile_nonneg n _)

/-- The annular self-energy tends to the zero self-energy of the unit circle. -/
theorem abs_annularSelfEnergy_le (n : ℕ) :
    |annularSelfEnergy n| ≤ 4 / (n + 2) := by
  let ρ : ℂ → ℝ := annularProbabilityDensity n
  let V : ℂ → ℝ := annularLogPotential n
  let μ : Measure ℂ := volume
  let c : ℝ := 4 / (n + 2)
  have hPair := integral_logKernel_annular ρ
    (continuous_annularProbabilityDensity n)
    (hasCompactSupport_annularProbabilityDensity n) n
  have hVInt : Integrable (fun z => ρ z * V z) μ := by
    exact hPair.1
  have hρInt : Integrable ρ μ := by
    exact integrable_annularProbabilityDensity n
  have hρMass : ∫ z : ℂ, ρ z ∂μ = 1 := by
    exact integral_annularProbabilityDensity n
  have hc : 0 ≤ c := by positivity
  have hUpperInt : Integrable (c * ρ ·) μ := hρInt.const_mul c
  have hPointwise (z : ℂ) : |ρ z * V z| ≤ c * ρ z := by
    by_cases hzero : ρ z = 0
    · simp [hzero]
    · have hρnonneg : 0 ≤ ρ z := by
        exact annularProbabilityDensity_nonneg n z
      have hlog := abs_logPlus_of_annularDensity_ne_zero n z (by assumption)
      have hpotential := abs_annularLogPotential_sub_logPlus n z
      have hV : |V z| ≤ c := by
        have htri : |V z| ≤ |V z - Real.log (max 1 ‖z‖)| +
            |Real.log (max 1 ‖z‖)| := by
          grind
        have hpot : |V z - Real.log (max 1 ‖z‖)| ≤
            2 / (n + 2) := by assumption
        have hbound : |V z| ≤ 3 / (n + 2) := by
          grind
        have hthree : 3 / ((n : ℝ) + 2) ≤ 4 / (n + 2) := by
          bound
        exact hbound.trans (by assumption)
      rw [abs_mul, abs_of_nonneg hρnonneg]
      nlinarith
  calc
    |annularSelfEnergy n| = |∫ z : ℂ, ρ z * V z ∂μ| := by rw [show annularSelfEnergy n = -(∫ z : ℂ, ρ z * V z ∂μ) by
                                                            exact hPair.2, abs_neg]
    _ ≤ ∫ z : ℂ, |ρ z * V z| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ z : ℂ, c * ρ z ∂μ := by
      apply integral_mono_ae hVInt.norm hUpperInt
      filter_upwards with z
      exact hPointwise z
    _ = c := by simp [integral_const_mul, hρMass]
    _ = 4 / ((n : ℝ) + 2) := rfl

/-- The complex logarithmic pairing equals its transported `Vec 2` pairing for compact
continuous densities. -/
theorem integral_complexLogKernelPair_eq_vec (u v : ℂ → ℝ)
    (hu : Continuous u) (hv : Continuous v)
    (huc : HasCompactSupport u) (hvc : HasCompactSupport v) :
    Integrable (fun q =>
      u q.1 * v q.2 * (-Real.log ‖q.1 - q.2‖))
      (volume.prod volume) ∧
    (∫ q : ℂ × ℂ, u q.1 * v q.2 * (-Real.log ‖q.1 - q.2‖)
      ∂volume.prod volume) =
      ∫ p : GaussianFields.Vec 2 × GaussianFields.Vec 2,
        u (complexLinearEquivVecTwo.symm p.1) *
          v (complexLinearEquivVecTwo.symm p.2) *
          GaussianFields.abkLogCovarianceKernel p.1 p.2
        ∂volume.prod
          volume := by
  let uVec : GaussianFields.Vec 2 → ℝ := fun x =>
    u (complexLinearEquivVecTwo.symm x)
  let vVec : GaussianFields.Vec 2 → ℝ := fun x =>
    v (complexLinearEquivVecTwo.symm x)
  let F : ℂ × ℂ → ℝ := fun q =>
    u q.1 * v q.2 * (-Real.log ‖q.1 - q.2‖)
  let FVec : GaussianFields.Vec 2 × GaussianFields.Vec 2 → ℝ := fun p =>
    uVec p.1 * vVec p.2 * GaussianFields.abkLogCovarianceKernel p.1 p.2
  have hFVec := integrable_compactLogKernelPair uVec vVec (hu.comp complexLinearEquivVecTwo.symm.continuous) (hv.comp complexLinearEquivVecTwo.symm.continuous) (huc.comp_homeomorph complexLinearEquivVecTwo.symm.toHomeomorph) (hvc.comp_homeomorph complexLinearEquivVecTwo.symm.toHomeomorph)
  have hkernel (z w : ℂ) :
      GaussianFields.abkLogCovarianceKernel (complexToVecTwo z) (complexToVecTwo w) =
        -Real.log ‖z - w‖ := by
    exact congrArg (fun t => -Real.log t) (by
      rw [← complexToVecTwo_sub]
      exact euclideanNorm_complexToVecTwo _)
  have hback (z : ℂ) : complexLinearEquivVecTwo.symm (complexToVecTwo z) = z := by
    simp [← complexLinearEquivVecTwo_apply]
  have hcomp : F = FVec ∘ complexPairToVecTwo := by
    funext q
    rcases q with ⟨z, w⟩
    change u z * v w * (-Real.log ‖z - w‖) =
      uVec (complexToVecTwo z) * vVec (complexToVecTwo w) *
        GaussianFields.abkLogCovarianceKernel (complexToVecTwo z) (complexToVecTwo w)
    conv_rhs => arg 1; arg 1; simp [uVec, hback]
    conv_rhs => lhs; rhs; simp [vVec, hback]
    rw [hkernel]
  refine ⟨(by
    have hcompInt : Integrable (FVec ∘ complexPairToVecTwo)
        (volume.prod volume) := by
      simpa using
        volume_preserving_complexPairToVecTwo.integrable_comp_of_integrable hFVec
    exact hcompInt.congr (by
      filter_upwards with q
      exact (congrFun hcomp q).symm)), ?_⟩
  refine Eq.trans ?_ (volume_preserving_complexPairToVecTwo.integral_comp'
    (f := complexPairToVecTwo) (g := FVec))
  apply integral_congr_ae
  filter_upwards with q
  exact congrFun hcomp q

/-- The ABK pairing of a mean-zero test function is the same logarithmic energy in complex
coordinates. -/
theorem abkLogCovariancePairing_eq_complex
    (ψ : GaussianFields.MeanZeroTestFunction 2) :
    GaussianFields.abkLogCovariancePairing ψ ψ =
      ∫ q : ℂ × ℂ,
        ψ (complexToVecTwo q.1) * ψ (complexToVecTwo q.2) *
          (-Real.log ‖q.1 - q.2‖)
        ∂volume.prod volume := by
  let ψC : ℂ → ℝ := fun z => ψ (complexLinearEquivVecTwo z)
  have hψC := ψ.continuous.comp complexLinearEquivVecTwo.continuous
  have hψCc :=
    ψ.hasCompactSupport.comp_homeomorph complexLinearEquivVecTwo.toHomeomorph
  unfold GaussianFields.abkLogCovariancePairing GaussianFields.abkKernelPairing
  have hvec :
      (fun p : GaussianFields.Vec 2 × GaussianFields.Vec 2 =>
        ψC (complexLinearEquivVecTwo.symm p.1) *
          ψC (complexLinearEquivVecTwo.symm p.2) *
          GaussianFields.abkLogCovarianceKernel p.1 p.2) =
      (fun p => ψ p.1 * ψ p.2 * GaussianFields.abkLogCovarianceKernel p.1 p.2) := by
    funext p
    simp [ψC]
  refine Eq.trans ?_ (integral_complexLogKernelPair_eq_vec ψC ψC hψC hψC hψCc hψCc).2.symm
  apply integral_congr_ae
  filter_upwards with p
  exact (congrFun hvec p).symm

/-- The DOZZ logarithmic pairing transports to its ordinary complex-plane integral. -/
theorem testFnLogPairing_eq_complex (f g : TestFn) :
    testFnLogPairing f g =
      ∫ q : ℂ × ℂ, f q.1 * g q.2 * (-Real.log ‖q.1 - q.2‖)
        ∂volume.prod volume := by
  simpa [testFnLogPairing, testFnVec] using
    (integral_complexLogKernelPair_eq_vec f g f.continuous g.continuous
      f.hasCompactSupport g.hasCompactSupport).2.symm

/-- The annular mean-zero test agrees in complex coordinates with subtraction of the annular
probability density. -/
theorem annularCenteredTestFn_complexValue (f : TestFn) (n : ℕ) (z : ℂ) :
    annularCenteredTestFn f n (complexToVecTwo z) =
      f z - testMass f * annularProbabilityDensity n z := by
  have h := testFnVec_eq_annularCenteredTestFn_add f n (complexToVecTwo z)
  rw [testFnVec_complexToVecTwo] at h
  conv at h => rhs; rhs; rhs; equals annularProbabilityDensity n z =>
    simp [annularProbabilityDensityVec, annularProbabilityDensity,
      ← complexLinearEquivVecTwo_apply]
  linarith

/-- Pairing the annular centered test with itself is its literal complex logarithmic energy. -/
theorem annularCenteredPairing_eq_complex (f : TestFn) (n : ℕ) :
    GaussianFields.abkLogCovariancePairing
        (annularCenteredTestFn f n) (annularCenteredTestFn f n) =
      ∫ q : ℂ × ℂ,
        (f q.1 - testMass f * annularProbabilityDensity n q.1) *
          (f q.2 - testMass f * annularProbabilityDensity n q.2) *
          (-Real.log ‖q.1 - q.2‖)
        ∂volume.prod volume := by
  rw [abkLogCovariancePairing_eq_complex]
  apply integral_congr_ae
  filter_upwards with q
  rw [annularCenteredTestFn_complexValue,
    annularCenteredTestFn_complexValue f n q.2]

/-- Expanding the annular mean-zero energy gives the test energy, two equal cross terms, and the
annular self-energy. -/
theorem annularCenteredPairing_eq_expansion (f : TestFn) (n : ℕ) :
    GaussianFields.abkLogCovariancePairing
        (annularCenteredTestFn f n) (annularCenteredTestFn f n) =
      testFnLogPairing f f - 2 * testMass f *
          (∫ q : ℂ × ℂ,
            f q.1 * annularProbabilityDensity n q.2 * (-Real.log ‖q.1 - q.2‖)
            ∂volume.prod volume) +
        testMass f ^ 2 *
          (∫ q : ℂ × ℂ,
            annularProbabilityDensity n q.1 * annularProbabilityDensity n q.2 *
              (-Real.log ‖q.1 - q.2‖)
            ∂volume.prod (volume : Measure ℂ)) := by
  let m := testMass f
  let ρ := annularProbabilityDensity n
  let g : ℂ → ℝ := fun z => f z - m * ρ z
  let A : ℂ × ℂ → ℝ := fun q => f q.1 * f q.2 * (-Real.log ‖q.1 - q.2‖)
  let B : ℂ × ℂ → ℝ := fun q => f q.1 * ρ q.2 * (-Real.log ‖q.1 - q.2‖)
  let C : ℂ × ℂ → ℝ := fun q => ρ q.1 * f q.2 * (-Real.log ‖q.1 - q.2‖)
  let D : ℂ × ℂ → ℝ := fun q => ρ q.1 * ρ q.2 * (-Real.log ‖q.1 - q.2‖)
  let μ := (volume : Measure ℂ).prod (volume : Measure ℂ)
  have hρc := continuous_annularProbabilityDensity n
  have hρcs := hasCompactSupport_annularProbabilityDensity n
  have hgc : Continuous g := by
    fun_prop
  have hgcs := f.hasCompactSupport.sub (by
    have heq : (m * ρ ·) = (fun _ : ℂ => m) • ρ := by
      funext z
      simp [smul_eq_mul]
    exact heq ▸ hρcs.smul_left)
  have hAint := (integral_complexLogKernelPair_eq_vec f f f.continuous f.continuous
    f.hasCompactSupport f.hasCompactSupport).1
  have hgPair := integral_complexLogKernelPair_eq_vec g g hgc hgc hgcs hgcs
  have hBm := (integral_complexLogKernelPair_eq_vec f ρ f.continuous hρc
    f.hasCompactSupport hρcs).1.const_mul m
  have hCm := (integral_complexLogKernelPair_eq_vec ρ f hρc f.continuous
    hρcs f.hasCompactSupport).1.const_mul m
  have hDmm := (integral_complexLogKernelPair_eq_vec ρ ρ hρc hρc hρcs hρcs).1.const_mul (m ^ 2)
  have hcomplex := annularCenteredPairing_eq_complex f n
  conv_lhs => equals ∫ q : ℂ × ℂ, g q.1 * g q.2 * (-Real.log ‖q.1 - q.2‖) ∂μ => assumption
  conv_lhs => equals (∫ q : ℂ × ℂ, A q ∂μ) - m * (∫ q : ℂ × ℂ, B q ∂μ) -
    m * (∫ q : ℂ × ℂ, C q ∂μ) + m ^ 2 * (∫ q : ℂ × ℂ, D q ∂μ) =>
    trans ∫ q : ℂ × ℂ, (A q - m * B q) - (m * C q - m ^ 2 * D q) ∂μ
    · apply integral_congr_ae
      filter_upwards with q
      ring
    refine Eq.trans (integral_sub
      (hAint.sub hBm) (hCm.sub hDmm)) ?_
    rw [integral_sub hAint hBm, integral_sub hCm hDmm]
    simp only [integral_const_mul]
    ring
  conv_lhs => lhs; rhs; rhs; equals ∫ q : ℂ × ℂ, B q ∂μ =>
    refine Eq.trans ?_ (integral_prod_swap B)
    apply integral_congr_ae
    filter_upwards with q
    dsimp [B, C]
    rw [norm_sub_rev]
    ring
  have hAtest := testFnLogPairing_eq_complex f f
  grind

/-- The covariance of a test function is nonnegative, by approximation of the equator measure
with the smooth annular probability densities. -/
theorem gffCov_self_nonneg (f : TestFn) : 0 ≤ gffCov f f := by
  let m := testMass f
  let L := ∫ z : ℂ, |f z|
  let Q : ℕ → ℝ := fun n =>
    GaussianFields.abkLogCovariancePairing
      (annularCenteredTestFn f n) (annularCenteredTestFn f n)
  let C := |m| * L + m ^ 2
  have hCovExpansion : gffCov f f =
      testFnLogPairing f f + 2 * m * testFnPotential f := by
    rw [gffCov_eq_equatorLogEnergy]
    ring
  have hError (n : ℕ) :
      |Q n - gffCov f f| ≤ (4 / (n + 2)) * C := by
    have hExpansion := annularCenteredPairing_eq_expansion f n
    have hCross := abs_annularCrossEnergy_add_testFnPotential f n
    have hSelf := abs_annularSelfEnergy_le n
    have hCoeff : |-2 * m| = 2 * |m| := by
      simp
    conv_lhs => rhs; equals -2 * m * (annularCrossEnergy f n + testFnPotential f) +
      m ^ 2 * annularSelfEnergy n =>
      rw [show Q n = testFnLogPairing f f -
        2 * m * annularCrossEnergy f n + m ^ 2 * annularSelfEnergy n by
        assumption,
        hCovExpansion]
      ring
    refine le_trans (abs_add_le _ _) ?_
    simp
    refine le_of_le_of_eq (b := 2 * |m| * ((2 / (n + 2)) * L) +
      m ^ 2 * (4 / (n + 2))) ?_ ?_
    · gcongr
    ring
  have hbase : Tendsto (fun n : ℕ => 4 / ((n : ℝ) + 2))
      atTop (𝓝 0) := by
    convert (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).comp
      (tendsto_add_atTop_nat 2) using 1
    ext n
    simp [Nat.cast_add]
  apply le_of_tendsto_of_tendsto' (by simpa using (hbase.mul_const C).neg) tendsto_const_nhds
  intro n
  have hQnonneg := abkLogCovariancePairing_self_nonneg (annularCenteredTestFn f n)
  have hupper := (abs_le.mp (hError n)).2
  linarith

/-!
# DOZZ.GFF.AnnularEnergyConvergence

Mixed-energy estimates for the smooth annular approximations to the equator law.
-/

/-- The mixed raw-log energy of the `n`th and `k`th annular probability densities. -/
def annularMixedEnergy (n k : ℕ) : ℝ :=
  ∫ q : ℂ × ℂ,
    annularProbabilityDensity n q.1 * annularProbabilityDensity k q.2 *
      (-Real.log ‖q.1 - q.2‖)
    ∂((volume : Measure ℂ).prod (volume : Measure ℂ))

/-- The mean-zero ABK pairing transports to a mixed complex logarithmic energy. -/
theorem abkLogCovariancePairing_eq_complex_pair
    (ψ φ : GaussianFields.MeanZeroTestFunction 2) :
    GaussianFields.abkLogCovariancePairing ψ φ =
      ∫ q : ℂ × ℂ,
        ψ (complexToVecTwo q.1) * φ (complexToVecTwo q.2) *
          (-Real.log ‖q.1 - q.2‖)
        ∂volume.prod volume := by
  let ψC : ℂ → ℝ := fun z => ψ (complexLinearEquivVecTwo z)
  let φC : ℂ → ℝ := fun z => φ (complexLinearEquivVecTwo z)
  unfold GaussianFields.abkLogCovariancePairing GaussianFields.abkKernelPairing
  refine Eq.trans ?_ (integral_complexLogKernelPair_eq_vec ψC φC (ψ.continuous.comp complexLinearEquivVecTwo.continuous) (φ.continuous.comp complexLinearEquivVecTwo.continuous) (ψ.hasCompactSupport.comp_homeomorph complexLinearEquivVecTwo.toHomeomorph) (φ.hasCompactSupport.comp_homeomorph complexLinearEquivVecTwo.toHomeomorph)).2.symm
  apply integral_congr_ae
  filter_upwards with p
  simp [ψC, φC]

/-- The annular centered pairing for two tests and two annulus widths expands into the planar,
two mixed, and annular-annular logarithmic energies. -/
theorem annularCenteredPairing_eq_mixedExpansion (f g : TestFn) (n k : ℕ) :
    GaussianFields.abkLogCovariancePairing
        (annularCenteredTestFn f n) (annularCenteredTestFn g k) =
      testFnLogPairing f g - testMass g * annularCrossEnergy f k -
        testMass f * annularCrossEnergy g n +
          testMass f * testMass g * annularMixedEnergy n k := by
  let m := testMass f
  let p := testMass g
  let ρn := annularProbabilityDensity n
  let ρk := annularProbabilityDensity k
  let μ := (volume : Measure ℂ).prod (volume : Measure ℂ)
  let A : ℂ × ℂ → ℝ := fun q => f q.1 * g q.2 * (-Real.log ‖q.1 - q.2‖)
  let B : ℂ × ℂ → ℝ := fun q => f q.1 * ρk q.2 * (-Real.log ‖q.1 - q.2‖)
  let C : ℂ × ℂ → ℝ := fun q => ρn q.1 * g q.2 * (-Real.log ‖q.1 - q.2‖)
  let Cswap : ℂ × ℂ → ℝ := fun q => g q.1 * ρn q.2 * (-Real.log ‖q.1 - q.2‖)
  let D : ℂ × ℂ → ℝ := fun q => ρn q.1 * ρk q.2 * (-Real.log ‖q.1 - q.2‖)
  let h : ℂ → ℝ := fun z => f z - m * ρn z
  let j : ℂ → ℝ := fun z => g z - p * ρk z
  have hρnc := continuous_annularProbabilityDensity n
  have hρkc := continuous_annularProbabilityDensity k
  have hρncs := hasCompactSupport_annularProbabilityDensity n
  have hρkcs := hasCompactSupport_annularProbabilityDensity k
  have hhcs : HasCompactSupport h := by
    have hmul : HasCompactSupport (m * ρn ·) := by
      have hfun : (m * ρn ·) = (fun _ : ℂ => m) • ρn := by
        funext z
        simp [smul_eq_mul]
      exact hfun ▸ hρncs.smul_left
    exact f.hasCompactSupport.sub hmul
  have hjcs : HasCompactSupport j := by
    exact g.hasCompactSupport.sub (by
      have hfun : (p * ρk ·) = (fun _ : ℂ => p) • ρk := by
        funext z
        simp [smul_eq_mul]
      exact hfun ▸ hρkcs.smul_left)
  have hB0 := integral_complexLogKernelPair_eq_vec f ρk
    f.continuous hρkc f.hasCompactSupport hρkcs
  have hC0 := integral_complexLogKernelPair_eq_vec ρn g
    hρnc g.continuous hρncs g.hasCompactSupport
  have hCswap0 := integral_complexLogKernelPair_eq_vec g ρn
    g.continuous hρnc g.hasCompactSupport hρncs
  have hD0 := integral_complexLogKernelPair_eq_vec ρn ρk
    hρnc hρkc hρncs hρkcs
  have hAint := (integral_complexLogKernelPair_eq_vec f g
    f.continuous g.continuous f.hasCompactSupport g.hasCompactSupport).1
  have hHJ0 := integral_complexLogKernelPair_eq_vec h j (f.continuous.sub (hρnc.const_mul m)) (g.continuous.sub (hρkc.const_mul p)) hhcs hjcs
  have hpB := hB0.1.const_mul p
  have hmC := hC0.1.const_mul m
  have hmpD := hD0.1.const_mul (m * p)
  have hDvalue : annularMixedEnergy n k = ∫ q : ℂ × ℂ, D q ∂μ := by
    rfl
  have hpair := abkLogCovariancePairing_eq_complex_pair
    (annularCenteredTestFn f n) (annularCenteredTestFn g k)
  trans ∫ q : ℂ × ℂ, h q.1 * j q.2 * (-Real.log ‖q.1 - q.2‖) ∂μ
  · trans ∫ q : ℂ × ℂ,
      annularCenteredTestFn f n (complexToVecTwo q.1) *
        annularCenteredTestFn g k (complexToVecTwo q.2) *
          (-Real.log ‖q.1 - q.2‖) ∂μ
    · assumption
    apply integral_congr_ae
    filter_upwards with q
    rw [annularCenteredTestFn_complexValue, annularCenteredTestFn_complexValue]
  conv_lhs => equals (∫ q : ℂ × ℂ, A q ∂μ) - p * (∫ q : ℂ × ℂ, B q ∂μ) -
    m * (∫ q : ℂ × ℂ, C q ∂μ) +
      m * p * (∫ q : ℂ × ℂ, D q ∂μ) =>
    trans ∫ q : ℂ × ℂ, (A q - p * B q) - (m * C q - m * p * D q) ∂μ
    · apply integral_congr_ae
      filter_upwards with q
      ring
    refine Eq.trans (integral_sub (hAint.sub hpB) (hmC.sub hmpD)) ?_
    rw [integral_sub hAint hpB, integral_sub hmC hmpD]
    simp only [integral_const_mul]
    ring
  conv_lhs => lhs; rhs; rhs; equals ∫ q : ℂ × ℂ, Cswap q ∂μ =>
    refine Eq.trans ?_ (integral_prod_swap Cswap)
    apply integral_congr_ae
    filter_upwards with q
    dsimp [C, Cswap]
    rw [norm_sub_rev]
    ring
  rw [← testFnLogPairing_eq_complex]
  conv_lhs => lhs; lhs; rhs; rhs; equals annularCrossEnergy f k =>
    symm
    rfl
  conv_lhs => lhs; rhs; rhs; equals annularCrossEnergy g n =>
    symm
    rfl
  rw [← hDvalue]

theorem integrable_annularMixedEnergyIntegrand (n k : ℕ) :
    Integrable
      (fun q =>
        annularProbabilityDensity n q.1 * annularProbabilityDensity k q.2 *
          (-Real.log ‖q.1 - q.2‖))
      (volume.prod volume) := (integral_complexLogKernelPair_eq_vec
    _ _
    (continuous_annularProbabilityDensity n) (continuous_annularProbabilityDensity k)
    (hasCompactSupport_annularProbabilityDensity n)
    (hasCompactSupport_annularProbabilityDensity k)).1

theorem abs_annularMixedEnergy_le (n k : ℕ) :
    |annularMixedEnergy n k| ≤
      1 / (n + 2) + 2 / (k + 2) := by
  let ρ : ℂ → ℝ := annularProbabilityDensity n
  let V : ℂ → ℝ := annularLogPotential k
  let μ : Measure ℂ := volume
  let c : ℝ := 1 / (n + 2) + 2 / (k + 2)
  have hPair := integral_logKernel_annular ρ
    (continuous_annularProbabilityDensity n)
    (hasCompactSupport_annularProbabilityDensity n) k
  have hVInt : Integrable (fun z => ρ z * V z) μ := by
    exact hPair.1
  have hρInt : Integrable ρ μ := by
    exact integrable_annularProbabilityDensity n
  have hρMass : ∫ z : ℂ, ρ z ∂μ = 1 := by
    exact integral_annularProbabilityDensity n
  have hc : 0 ≤ c := by positivity
  have hUpperInt : Integrable (c * ρ ·) μ := hρInt.const_mul c
  have hPointwise (z : ℂ) : |ρ z * V z| ≤ c * ρ z := by
    by_cases hzero : ρ z = 0
    · simp [hzero]
    · have hρnonneg : 0 ≤ ρ z := annularProbabilityDensity_nonneg n z
      have hlog := abs_logPlus_of_annularDensity_ne_zero n z (by assumption)
      have hpotential := abs_annularLogPotential_sub_logPlus k z
      have hpot : |V z - Real.log (max 1 ‖z‖)| ≤ 2 / (k + 2) := by
        assumption
      have hV : |V z| ≤ c := by
        have htri : |V z| ≤ |V z - Real.log (max 1 ‖z‖)| +
            |Real.log (max 1 ‖z‖)| := by
          grind
        have hbound : |V z| ≤
            2 / (k + 2) + 1 / (n + 2) := by
          bound
        simpa [c, add_comm] using hbound
      rw [abs_mul, abs_of_nonneg hρnonneg]
      nlinarith
  calc
    |annularMixedEnergy n k| = |∫ z : ℂ, ρ z * V z ∂μ| := by rw [show annularMixedEnergy n k = -(∫ z : ℂ, ρ z * V z ∂μ) by
                                                               exact hPair.2, abs_neg]
    _ ≤ ∫ z : ℂ, |ρ z * V z| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ z : ℂ, c * ρ z ∂μ := by
      apply integral_mono_ae hVInt.norm hUpperInt
      filter_upwards with z
      exact hPointwise z
    _ = c := by simp [integral_const_mul, hρMass]
    _ = _ := rfl

/-- The mixed annular centered energies converge quantitatively to the pinned covariance. -/
theorem abs_annularCenteredPairing_sub_gffCov_le (f : TestFn) (n k : ℕ) :
    |GaussianFields.abkLogCovariancePairing
        (annularCenteredTestFn f n) (annularCenteredTestFn f k) - gffCov f f| ≤
      (2 * (|testMass f| * (∫ z : ℂ, |f z|) + testMass f ^ 2)) *
        (1 / (n + 2) + 1 / (k + 2)) := by
  let m : ℝ := testMass f
  let L : ℝ := ∫ z : ℂ, |f z|
  let δ : ℕ → ℝ := fun j => 1 / (j + 2)
  let Q : ℕ → ℕ → ℝ := fun i j =>
    GaussianFields.abkLogCovariancePairing
      (annularCenteredTestFn f i) (annularCenteredTestFn f j)
  let C : ℝ := 2 * (|m| * L + m ^ 2)
  have hCovExpansion : gffCov f f = testFnLogPairing f f + 2 * m * testFnPotential f := by
    rw [gffCov_eq_equatorLogEnergy]
    ring
  have hCrossN := abs_annularCrossEnergy_add_testFnPotential f n
  have hCrossK := abs_annularCrossEnergy_add_testFnPotential f k
  have hMixed := abs_annularMixedEnergy_le n k
  have hCoeff : |-m| = |m| := by simp
  have hCrossN' : |annularCrossEnergy f n + testFnPotential f| ≤
      2 * δ n * L := by
    grind
  have hCrossK' : |annularCrossEnergy f k + testFnPotential f| ≤
      2 * δ k * L := by
    grind
  have hMixed' : |annularMixedEnergy n k| ≤ δ n + 2 * δ k := by
    grind
  rw [show Q n k - gffCov f f =
    -m * (annularCrossEnergy f k + testFnPotential f) -
      m * (annularCrossEnergy f n + testFnPotential f) +
        m ^ 2 * annularMixedEnergy n k by
    conv_lhs => lhs; simp [Q, annularCenteredPairing_eq_mixedExpansion f f n k]; ring
    rw [hCovExpansion]
    ring]
  trans |m| * |annularCrossEnergy f k + testFnPotential f| +
    |m| * |annularCrossEnergy f n + testFnPotential f| +
      m ^ 2 * |annularMixedEnergy n k|
  · calc
      _ ≤ |-m * (annularCrossEnergy f k + testFnPotential f) -
            m * (annularCrossEnergy f n + testFnPotential f)| +
              |m ^ 2 * annularMixedEnergy n k| := by
            simpa only [sub_eq_add_neg] using abs_add_le
              _
              _
      _ ≤ |-m * (annularCrossEnergy f k + testFnPotential f)| +
            |m * (annularCrossEnergy f n + testFnPotential f)| +
              |m ^ 2 * annularMixedEnergy n k| := by
            have hAB :
                |-m * (annularCrossEnergy f k + testFnPotential f) -
                  m * (annularCrossEnergy f n + testFnPotential f)| ≤
                |-m * (annularCrossEnergy f k + testFnPotential f)| +
                  |m * (annularCrossEnergy f n + testFnPotential f)| := by
              calc
                _ = |-m * (annularCrossEnergy f k + testFnPotential f) +
                      -(m * (annularCrossEnergy f n + testFnPotential f))| := by
                        congr 1
                _ ≤ _ := abs_add_le _ _
                _ = _ := by simp
            gcongr
      _ = _ := by simp
  trans |m| * (2 * δ k * L) + |m| * (2 * δ n * L) +
    m ^ 2 * (δ n + 2 * δ k)
  · gcongr
  have hδn : 0 ≤ δ n := by positivity
  have hdouble : m ^ 2 * δ n ≤ 2 * m ^ 2 * δ n := by
    nlinarith
  bound

/-- The mixed annular centered pairing converges quantitatively to the full pinned covariance. -/
theorem abs_annularCenteredPairing_sub_gffCov_le_mixed
    (f g : TestFn) (n k : ℕ) :
    |GaussianFields.abkLogCovariancePairing
        (annularCenteredTestFn f n) (annularCenteredTestFn g k) - gffCov f g| ≤
      (2 * (|testMass g| * (∫ z : ℂ, |f z|) +
        |testMass f| * (∫ z : ℂ, |g z|) +
        |testMass f * testMass g|)) *
        (1 / (n + 2) + 1 / (k + 2)) := by
  let m : ℝ := testMass f
  let p : ℝ := testMass g
  let Lf : ℝ := ∫ z : ℂ, |f z|
  let Lg : ℝ := ∫ z : ℂ, |g z|
  let δ : ℕ → ℝ := fun j => 1 / (j + 2)
  let Q : ℕ → ℕ → ℝ := fun i j =>
    GaussianFields.abkLogCovariancePairing
      (annularCenteredTestFn f i) (annularCenteredTestFn g j)
  let C : ℝ := 2 * (|p| * Lf + |m| * Lg + |m * p|)
  have hCovExpansion :
      gffCov f g = testFnLogPairing f g + testFnPotential f * p +
        m * testFnPotential g := by
    rw [gffCov_eq_equatorLogEnergy]
  have hDiff : Q n k - gffCov f g =
      -p * (annularCrossEnergy f k + testFnPotential f) -
        m * (annularCrossEnergy g n + testFnPotential g) +
          m * p * annularMixedEnergy n k := by
    conv_lhs => lhs; dsimp [Q]; rw [annularCenteredPairing_eq_mixedExpansion f g n k]
    rw [hCovExpansion]
    ring
  have hLf : 0 ≤ Lf := by
    exact integral_nonneg (fun z => abs_nonneg _)
  have hLg : 0 ≤ Lg := by
    exact integral_nonneg (fun z => abs_nonneg _)
  have hCrossf := abs_annularCrossEnergy_add_testFnPotential f k
  have hCrossg := abs_annularCrossEnergy_add_testFnPotential g n
  have hMixed := abs_annularMixedEnergy_le n k
  have hCrossf' : |annularCrossEnergy f k + testFnPotential f| ≤
      2 * δ k * Lf := by
    grind
  have hCrossg' : |annularCrossEnergy g n + testFnPotential g| ≤
      2 * δ n * Lg := by
    grind
  have hMixed' : |annularMixedEnergy n k| ≤ δ n + 2 * δ k := by
    grind
  have hCoeffK : 2 * |p| * Lf + 2 * |m * p| ≤ C := by
    dsimp [C]
    have hnonneg : 0 ≤ |m| * Lg := mul_nonneg (abs_nonneg m) hLg
    linarith
  have hCoeffN : 2 * |m| * Lg + |m * p| ≤ C := by
    dsimp [C]
    have hnonneg : 0 ≤ |p| * Lf := mul_nonneg (abs_nonneg p) hLf
    have hnonneg' : 0 ≤ |m * p| := abs_nonneg _
    linarith
  have hδn : 0 ≤ δ n := by positivity
  have hδk : 0 ≤ δ k := by positivity
  rw [hDiff]
  trans |p| * |annularCrossEnergy f k + testFnPotential f| +
    |m| * |annularCrossEnergy g n + testFnPotential g| +
      |m * p| * |annularMixedEnergy n k|
  · calc
      _ ≤ |-p * (annularCrossEnergy f k + testFnPotential f) -
            m * (annularCrossEnergy g n + testFnPotential g)| +
              |m * p * annularMixedEnergy n k| := by
            grind
      _ ≤ |-p * (annularCrossEnergy f k + testFnPotential f)| +
            |m * (annularCrossEnergy g n + testFnPotential g)| +
              |m * p * annularMixedEnergy n k| := by
            have hab :
                |-p * (annularCrossEnergy f k + testFnPotential f) -
                  m * (annularCrossEnergy g n + testFnPotential g)| ≤
                |-p * (annularCrossEnergy f k + testFnPotential f)| +
                  |m * (annularCrossEnergy g n + testFnPotential g)| := by
              grind
            gcongr
      _ = _ := by
            simp
  trans |p| * (2 * δ k * Lf) + |m| * (2 * δ n * Lg) +
    |m * p| * (δ n + 2 * δ k)
  · gcongr
  calc
    _ = (2 * |m| * Lg + |m * p|) * δ n +
          (2 * |p| * Lf + 2 * |m * p|) * δ k := by ring
    _ ≤ C * δ n + C * δ k := by
          gcongr
    _ = C * (δ n + δ k) := by ring

/-- The diagonal sequence of mixed annular pairings converges to the pinned covariance. -/
theorem tendsto_annularCenteredPairing_gffCov (f g : TestFn) :
    Tendsto
      (fun n => GaussianFields.abkLogCovariancePairing
        (annularCenteredTestFn f n) (annularCenteredTestFn g n))
      atTop (𝓝 (gffCov f g)) := by
  let m := testMass f
  let p := testMass g
  let δ : ℕ → ℝ := fun j => 1 / (j + 2)
  let C := 2 * (|p| * (∫ z : ℂ, |f z|) + |m| * (∫ z : ℂ, |g z|) + |m * p|)
  let B : ℕ → ℝ := fun j => C * (δ j + δ j)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    convert (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
      (tendsto_add_atTop_nat 2) using 1
    ext j
    simp [δ, Nat.cast_add]
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa [B] using
      tendsto_const_nhds.mul (hδ.add hδ)
  have hconst : Tendsto (fun _ : ℕ => gffCov f g) atTop (𝓝 (gffCov f g)) :=
    tendsto_const_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by
    simpa [sub_eq_add_neg, add_comm] using hconst.add hB.neg) (by simpa using hconst.add hB)
  · intro j
    have h := abs_le.mp (abs_annularCenteredPairing_sub_gffCov_le_mixed f g j j)
    linarith
  · intro j
    have h := abs_le.mp (abs_annularCenteredPairing_sub_gffCov_le_mixed f g j j)
    linarith

end DOZZ

namespace DOZZ

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal Topology

/-!
# DOZZ.GFF.EquatorField

The annular finite-energy realization of the equator-pinned Gaussian field.
-/

/-- The mass functional is linear on compactly supported test functions. -/
theorem testMass_add (f g : TestFn) :
    testMass (f + g) = testMass f + testMass g := by
  exact integral_add (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport) (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)

theorem testMass_smul (a : ℝ) (f : TestFn) :
    testMass (a • f) = a * testMass f := by
  exact integral_const_mul a f

/-- The centered annular test as a function on `Vec 2`. -/
theorem annularCenteredTestFn_eq_testFnVec_sub (f : TestFn) (n : ℕ)
    (x : GaussianFields.Vec 2) :
    annularCenteredTestFn f n x =
      testFnVec f x - testMass f * annularProbabilityDensityVec n x := by
  rfl

theorem annularCenteredTestFn_add (f g : TestFn) (n : ℕ) :
    annularCenteredTestFn (f + g) n =
      annularCenteredTestFn f n + annularCenteredTestFn g n := by
  apply GaussianFields.MeanZeroTestFunction.ext
  intro x
  change _ =
    annularCenteredTestFn f n x + annularCenteredTestFn g n x
  simp [annularCenteredTestFn_eq_testFnVec_sub, testFnVec, testMass_add]
  ring

theorem annularCenteredTestFn_smul (a : ℝ) (f : TestFn) (n : ℕ) :
    annularCenteredTestFn (a • f) n = a • annularCenteredTestFn f n := by
  apply GaussianFields.MeanZeroTestFunction.ext
  intro x
  simp [annularCenteredTestFn_eq_testFnVec_sub, testFnVec, testMass_smul]
  ring

/-- The canonical ABK Hilbert kernel of the `n`th centered annular test. -/
def annularABKKernel (f : TestFn) (n : ℕ) :
    GaussianFields.ScaleSpaceWhiteNoiseHilbert 2 :=
  let ζ := GaussianFields.abkStandardCutoff 2
  GaussianFields.abkLogKernelLp (GaussianFields.abkNormalization ζ) ζ
    (annularCenteredTestFn f n)
    (GaussianFields.memLp_abkLogKernelProd_canonical (by norm_num) ζ
      (annularCenteredTestFn f n))

/-- The rescaled annular kernel used to approximate the pinned covariance. -/
def equatorKernelApprox (f : TestFn) (n : ℕ) :
    GaussianFields.ScaleSpaceWhiteNoiseHilbert 2 :=
  Real.sqrt (2 * Real.pi) • annularABKKernel f n

theorem annularABKKernel_add (f g : TestFn) (n : ℕ) :
    annularABKKernel (f + g) n = annularABKKernel f n + annularABKKernel g n := by
  let ζ := GaussianFields.abkStandardCutoff 2
  have hsum := GaussianFields.memLp_abkLogKernelProd_canonical
    (by norm_num : 0 < 2) ζ (annularCenteredTestFn (f + g) n)
  simpa [annularABKKernel, annularCenteredTestFn_add] using
    (GaussianFields.abkLogKernelLp_add _ ζ
      _ _ _ _ (by simpa [← annularCenteredTestFn_add] using hsum))

theorem annularABKKernel_smul (a : ℝ) (f : TestFn) (n : ℕ) :
    annularABKKernel (a • f) n = a • annularABKKernel f n := by
  let ζ := GaussianFields.abkStandardCutoff 2
  have hsmul := GaussianFields.memLp_abkLogKernelProd_canonical
    (by norm_num : 0 < 2) ζ (annularCenteredTestFn (a • f) n)
  simpa [annularABKKernel, annularCenteredTestFn_smul] using
    (GaussianFields.abkLogKernelLp_smul _ ζ a
      _ _ (by simpa [← annularCenteredTestFn_smul] using hsmul))

theorem equatorKernelApprox_add (f g : TestFn) (n : ℕ) :
    equatorKernelApprox (f + g) n =
      equatorKernelApprox f n + equatorKernelApprox g n := by
  simp [equatorKernelApprox, annularABKKernel_add, smul_add]

theorem equatorKernelApprox_smul (a : ℝ) (f : TestFn) (n : ℕ) :
    equatorKernelApprox (a • f) n = a • equatorKernelApprox f n := by
  simp [equatorKernelApprox, annularABKKernel_smul, smul_smul, mul_comm]

theorem inner_annularABKKernel_eq_covarianceConstant_pairing (f g : TestFn)
    (n k : ℕ) :
    ⟪annularABKKernel f n, annularABKKernel g k⟫_ℝ =
      GaussianFields.abkLGFCovarianceConstant 2 *
        GaussianFields.abkLogCovariancePairing
          (annularCenteredTestFn f n) (annularCenteredTestFn g k) := by
  let ζ := GaussianFields.abkStandardCutoff 2
  refine Eq.trans (GaussianFields.covariance_scaleSpaceWhiteNoiseL2
    _ _).symm ?_
  exact GaussianFields.covariance_abkLogCorrelatedFieldL2Canonical_eq_logCovariancePairing
    (by norm_num) ζ _ _

theorem inner_equatorKernelApprox_eq_pairing (f g : TestFn) (n k : ℕ) :
    ⟪equatorKernelApprox f n, equatorKernelApprox g k⟫_ℝ =
      GaussianFields.abkLogCovariancePairing
        (annularCenteredTestFn f n) (annularCenteredTestFn g k) := by
  have hscale : Real.sqrt (2 * Real.pi) ^ 2 *
      GaussianFields.abkLGFCovarianceConstant 2 = 1 := by
    rw [abkLGFCovarianceConstant_two_eq_one_div_two_pi,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
    field_simp [ne_of_gt Real.pi_pos]
  simp only [equatorKernelApprox, inner_smul_left, inner_smul_right, starRingEnd_apply,
    star_trivial]
  rw [inner_annularABKKernel_eq_covarianceConstant_pairing]
  grind

theorem norm_sub_sq_equatorKernelApprox_le (f : TestFn) (n k : ℕ) :
    ‖equatorKernelApprox f n - equatorKernelApprox f k‖ ^ 2 ≤
      4 * (2 * ((|testMass f| * ∫ z : ℂ, |f z|) + testMass f ^ 2)) *
        (1 / (n + 2) + 1 / (k + 2)) := by
  let Q : ℕ → ℕ → ℝ := fun i j =>
    GaussianFields.abkLogCovariancePairing
      (annularCenteredTestFn f i) (annularCenteredTestFn f j)
  let G := gffCov f f
  have hexpand :
      ‖equatorKernelApprox f n - equatorKernelApprox f k‖ ^ 2 =
        (Q n n - G) + (Q k k - G) - 2 * (Q n k - G) := by
    rw [norm_sub_sq_real, show ‖equatorKernelApprox f n‖ ^ 2 = Q n n by
      refine Eq.trans ?_ (inner_equatorKernelApprox_eq_pairing f f n n)
      symm
      exact inner_self_eq_norm_sq_to_K _]
    conv_lhs => rhs; equals Q k k =>
      refine Eq.trans ?_ (inner_equatorKernelApprox_eq_pairing f f k k)
      symm
      exact inner_self_eq_norm_sq_to_K _
    rw [inner_equatorKernelApprox_eq_pairing f f n k]
    ring
  have herror (i j : ℕ) := abs_annularCenteredPairing_sub_gffCov_le f i j
  have htriangle :
      |(Q n n - G) + (Q k k - G) - 2 * (Q n k - G)| ≤
        |Q n n - G| + |Q k k - G| + 2 * |Q n k - G| := by
    trans |(Q n n - G) + (Q k k - G)| + |-2 * (Q n k - G)|
    · refine le_of_eq_of_le ?_ (abs_add_le _ _)
      ring
    apply add_le_add
    · exact abs_add_le _ _
    · norm_num
  refine le_of_eq_of_le hexpand ?_
  refine le_trans (le_abs_self _) ?_
  refine le_trans htriangle ?_
  refine le_of_le_of_eq (b := 2 * ((|testMass f| * ∫ z : ℂ, |f z|) + testMass f ^ 2) *
      (1 / (n + 2) + 1 / (n + 2)) +
    2 * ((|testMass f| * ∫ z : ℂ, |f z|) + testMass f ^ 2) *
      (1 / (k + 2) + 1 / (k + 2)) +
    2 * (2 * ((|testMass f| * ∫ z : ℂ, |f z|) + testMass f ^ 2) *
      (1 / (n + 2) + 1 / (k + 2)))) ?_ ?_
  · bound
  ring

theorem equatorKernelApprox_cauchy (f : TestFn) :
    CauchySeq (equatorKernelApprox f) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let C : ℝ := 2 * ((|testMass f| * ∫ z : ℂ, |f z|) + testMass f ^ 2)
  let δ : ℕ → ℝ := fun j => 1 / (j + 2)
  have hC : 0 ≤ C := by positivity
  have hCplus : 0 < C + 1 := by linarith
  have hδ : Tendsto δ atTop (𝓝 0) := by
    convert (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
      (tendsto_add_atTop_nat 2) using 1
    ext j
    simp [δ, Nat.cast_add]
  let η := ε ^ 2 / (16 * (C + 1))
  have hη : 0 < η := div_pos (sq_pos_of_pos hε) (by positivity)
  obtain ⟨N, hN⟩ := (eventually_atTop.1 (hδ.eventually (gt_mem_nhds hη)))
  refine ⟨N, fun m hm n hn => ?_⟩
  have hδm : δ m ≤ δ N := by
    exact one_div_le_one_div_of_le (by positivity)
      (by gcongr)
  have hδn : δ n ≤ δ N := by
    exact one_div_le_one_div_of_le (by positivity)
      (by gcongr)
  have hδN : δ N < η := hN N le_rfl
  have hnormsq := norm_sub_sq_equatorKernelApprox_le f m n
  have hsum : δ m + δ n ≤ 2 * δ N := by linarith
  have hnormsq' :
      ‖equatorKernelApprox f m - equatorKernelApprox f n‖ ^ 2 ≤
        8 * (C + 1) * δ N := by
    trans 4 * C * (2 * δ N)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity))
      assumption
    refine le_of_le_of_eq (b := 4 * (C + 1) * (2 * δ N)) ?_ ?_
    · bound
    ring
  have hsmall : 8 * (C + 1) * δ N < ε ^ 2 := by
    trans ε ^ 2 / 2
    · refine lt_of_lt_of_eq (mul_lt_mul_of_pos_left hδN (by positivity)) ?_
      dsimp [η]; field_simp; ring
    nlinarith [sq_pos_of_pos hε]
  have hnormlt : ‖equatorKernelApprox f m - equatorKernelApprox f n‖ < ε := by
    nlinarith [norm_nonneg (equatorKernelApprox f m - equatorKernelApprox f n)]
  simpa [dist_eq_norm] using hnormlt

/-- The limit of the rescaled annular kernels in the white-noise Hilbert space. -/
def equatorKernelLimit (f : TestFn) :
    GaussianFields.ScaleSpaceWhiteNoiseHilbert 2 :=
  limUnder atTop (equatorKernelApprox f)

theorem equatorKernelApprox_tendsto (f : TestFn) :
    Tendsto (equatorKernelApprox f) atTop (𝓝 (equatorKernelLimit f)) := (equatorKernelApprox_cauchy f).tendsto_limUnder

/-- The finite-energy extension of the annular ABK kernel map to all test functions. -/
def equatorKernelLimitMap :
    TestFn →ₗ[ℝ] GaussianFields.ScaleSpaceWhiteNoiseHilbert 2 where
  toFun := equatorKernelLimit
  map_add' f g := by
    have hsum := (equatorKernelApprox_tendsto f).add (equatorKernelApprox_tendsto g)
    have hsum' : Tendsto (fun n => equatorKernelApprox (f + g) n) atTop
        (𝓝 (equatorKernelLimit f + equatorKernelLimit g)) := by
      convert hsum using 1
      funext n
      exact equatorKernelApprox_add f g n
    exact tendsto_nhds_unique (equatorKernelApprox_tendsto (f + g)) hsum'
  map_smul' a f := by
    have hsmul := ((continuous_const_smul a).tendsto (equatorKernelLimit f)).comp
      (equatorKernelApprox_tendsto f)
    have hsmul' : Tendsto (fun n => equatorKernelApprox (a • f) n) atTop
        (𝓝 (a • equatorKernelLimit f)) := by
      convert hsmul using 1
      funext n
      exact equatorKernelApprox_smul a f n
    exact tendsto_nhds_unique (equatorKernelApprox_tendsto (a • f)) hsmul'

/-- The equator-pinned field as an `L²`-valued real-linear map on test functions. -/
def equatorFieldL2 :
    TestFn →ₗ[ℝ]
      Lp ℝ 2 (GaussianFields.scaleSpaceWhiteNoiseMeasure 2) :=
  (GaussianFields.scaleSpaceWhiteNoiseL2 2).toLinearMap.comp equatorKernelLimitMap

theorem inner_equatorKernelLimitMap_eq_gffCov (f g : TestFn) :
    ⟪equatorKernelLimitMap f, equatorKernelLimitMap g⟫_ℝ = gffCov f g := by
  refine tendsto_nhds_unique ?_ (tendsto_annularCenteredPairing_gffCov f g)
  simpa [equatorKernelLimitMap] using ((equatorKernelApprox_tendsto f).inner (equatorKernelApprox_tendsto g)).congr' (Filter.Eventually.of_forall fun n => inner_equatorKernelApprox_eq_pairing f g n n)

/-- Every test evaluation is centered Gaussian with variance the diagonal DOZZ covariance. -/
theorem map_equatorFieldL2_eq_gaussianReal (f : TestFn) :
    Measure.map (equatorFieldL2 f) (GaussianFields.scaleSpaceWhiteNoiseMeasure 2) =
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal (gffCov f f)) := by
  have hnorm :
      ‖equatorKernelLimitMap f‖ ^ 2 = gffCov f f := by
    refine Eq.trans ?_ (inner_equatorKernelLimitMap_eq_gffCov f f)
    symm
    exact inner_self_eq_norm_sq_to_K _
  erw [GaussianFields.map_scalarWhiteNoiseL2_eq_gaussianReal, hnorm]

end DOZZ
