module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.SingularGreenCutoffsWeightLimit
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Compact support and continuity of actual spatial generators -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open HypoellipticAleksandrov Parabolic SectionTwo Evolution Occupation Set MeasureTheory

/-- An actual compact C² native spatial test has a continuous compactly supported generator. -/
theorem compact_spatial_generator {lam Lam} (A : SmoothAutonomous lam Lam)
    (F : EvolutionAmbientState 1 → ℝ) (hF : ContDiff ℝ 2 F) (hc : HasCompactSupport F) :
    Continuous (fun x : EvolutionAmbientState 1 =>
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1)
        (fun q => F (q.position, q.velocity)) ⟨0, x.1, x.2⟩) ∧
    HasCompactSupport (fun x : EvolutionAmbientState 1 =>
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1)
        (fun q => F (q.position, q.velocity)) ⟨0, x.1, x.2⟩) := by
  let f := fun q : Point => F (q.position, q.velocity)
  let π := fun x : EvolutionVec 1 => (diffusedCoord 1 x, transportedCoord 1 x)
  let fraw := fun x : EvolutionVec 1 => F (π x)
  have hπ :=
    (diffusedCoord 1).continuous.prodMk (transportedCoord 1).continuous
  have hfraw := hF.comp
    ((diffusedCoord 1).contDiff.prodMk (transportedCoord 1).contDiff)
  have hfeq : f ∘ evolutionHomeomorph 1 = fraw := rfl
  let H := fun x : EvolutionAmbientState 1 =>
    transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) f ⟨0, x.1, x.2⟩
  let x0 := fun x : EvolutionAmbientState 1 => (evolutionProdCLE 1).symm (0, x)
  have hHeq : H = (transportedOperator (evolutionCoefficient A.a) (identityDrift 1) fraw)
      ∘ x0 := by
    funext x
    have hh := transportedOperator_comp (B := evolutionCoefficient A.a)
      (b := identityDrift 1) (u := f) (x := x0 x) (hfraw.contDiffAt)
    rw [hfeq] at hh
    have hx : evolutionHomeomorph 1 (x0 x) = ⟨0, x.1, x.2⟩ := by
      simp [-evolutionProdCLE_symm_apply, x0, evolutionHomeomorph]
      rfl
    rw [hx] at hh
    exact hh.symm
  have hHc : Continuous H := by
    rw [hHeq]
    exact (continuous_transportedOperator_c2 A hfraw).comp
      ((evolutionProdCLE 1).symm.continuous.comp (continuous_const.prodMk continuous_id))
  have hHk : HasCompactSupport H := by
    apply hc.of_isClosed_subset (isClosed_tsupport H)
    apply closure_minimal ?_ (isClosed_tsupport F)
    intro x hx
    by_contra hn
    have hz := transportedOperator_eq_zero_of_notMem_tsupport (by
      intro hh
      have hhit := tsupport_comp_subset_preimage F hπ hh
      apply hn
      change π (x0 x) ∈ tsupport F at hhit
      have hpx : π (x0 x) = x := by
        exact congrArg Prod.snd ((evolutionProdCLE 1).apply_symm_apply (0, x))
      rwa [hpx] at hhit)
      (evolutionCoefficient A.a) (identityDrift 1)
    exact hx (by rw [hHeq]; exact hz)
  exact ⟨hHc, hHk⟩

/-! # Actual physical compact generators and their occupation integrability -/

section
variable {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (f : Z → ℝ) (hf : ContDiff ℝ 2 f)
  (hc : HasCompactSupport f)
include hf hc

/-- A compact physical C² test has a continuous compactly supported physical generator. -/
theorem physicalSpatialOperator_continuous_compact :
    Continuous (physicalSpatialOperator A.a f) ∧
      HasCompactSupport (physicalSpatialOperator A.a f) := by
  let F := physicalCompactDatum f hf.continuous hc
  have hh := compact_spatial_generator A F
    (physicalCompactDatum_contDiff f hf hc) (physicalCompactDatum_hasCompactSupport f _ hc)
  have he : physicalSpatialOperator A.a f =
    (fun x => transportedForwardOperator (evolutionCoefficient
      A.a) (identityDrift 1)
      (fun q => F (q.position, q.velocity)) ⟨0, x.1, x.2⟩) ∘ physicalStateCLE.symm := by
    funext q
    exact (physicalSpatialOperator_eq_native A.a f
      ⟨0, fun _ => q.2, fun _ => q.1⟩).symm
  rw [he]
  exact ⟨hh.1.comp physicalStateCLE.symm.continuous,
    hh.2.comp_homeomorph physicalStateCLE.symm.toHomeomorph⟩

/-- Every compact physical generator is integrable for the finite actual occupation measure. -/
theorem physicalSpatialOperator_occupation_integrable E z T :
    Integrable (physicalSpatialOperator A.a f) (physicalOccupationMeasure E z T) := by
  obtain ⟨hL, hcL⟩ := physicalSpatialOperator_continuous_compact A f hf hc
  obtain ⟨C, hb⟩ := hL.bounded_above_of_compact_support hcL
  apply (integrable_const C).mono' hL.measurable.aestronglyMeasurable
  exact Filter.Eventually.of_forall hb

end

open Filter

/-! # Exact stationary Duhamel integration in physical coordinates -/

/-- An integrable stationary test has the actual occupation measure as its Duhamel integral. -/
theorem duhamelPotential_physical_occupation E z T
    g (hg : Measurable g)
    (hgi : Integrable g (physicalOccupationMeasure E z T)) :
    duhamelPotential E.2 T
      ((evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T).indicator
        (fun q => g (nativeToXV (q.position, q.velocity))))
      ⟨0, fun _ => z.2, fun _ => z.1⟩ =
      ∫ w, g w ∂physicalOccupationMeasure E z T := by
  rw [show duhamelPotential E.2 T ((evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T).indicator (fun q => g (nativeToXV (q.position, q.velocity)))) ⟨0, fun _ => z.2, fun _ => z.1⟩ = ∫ t in Ioc 0 T, ∫ w, g w ∂kernelXV E (Real.toNNReal t) z from by
      apply setIntegral_congr_ae measurableSet_Ioc
      filter_upwards [volume.ae_ne T] with t ht hmem
      rw [duhamelIntegrand, dite_eq_left ⟨hmem.1.le, by simp [movingDomain, autonomousWholeDomain]⟩, duhamelSourceIntegral]
      rw [kernelXV, integral_map nativeToXV_measurable.aemeasurable hg.aestronglyMeasurable]
      have hq : ⟨(0, (t, (fun _ => z.2, fun _ => z.1))),
          hmem.1.le, by simp [movingDomain, autonomousWholeDomain], by trivial⟩ =
          wholeQuery (Real.toNNReal t) z := by
        apply Subtype.ext
        simp [wholeQuery, wholeSpaceQuery, Real.coe_toNNReal t hmem.1.le]
      rw [← hq]
      apply integral_congr_ae
      filter_upwards with w
      rw [indicator_of_mem]
      exact ⟨lt_of_le_of_ne hmem.2 ht, by simp [movingDomain, autonomousWholeDomain]⟩,
    ← show (∫ w, g w ∂physicalOccupationMeasure E z T) = ∫ t in Ioc 0 T, ∫ w, g w ∂kernelXV E (Real.toNNReal t) z from by
        rw [physicalOccupationMeasure, Measure.comp_eq_comp_const_apply] at hgi ⊢
        exact ProbabilityTheory.Kernel.integral_comp hgi]

/-! # Actual rectangular cutoffs for sublinear Bellman barriers -/

/-- A fixed unit inner radius and two-unit outer radius cutoff. -/
def barrierCutoffBump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

/-- The same scalar cutoff is used on the two different kinetic scales. -/
def barrierCutoff : ℝ → ℝ := barrierCutoffBump

/-- The cutoff takes values in the source unit interval. -/
theorem barrierCutoff_bounds x : 0 ≤ barrierCutoff x ∧ barrierCutoff x ≤ 1 :=
  ⟨barrierCutoffBump.nonneg, barrierCutoffBump.le_one⟩

/-- The fixed cutoff is C∞. -/
theorem barrierCutoff_contDiff : ContDiff ℝ (⊤ : ℕ∞) barrierCutoff :=
  barrierCutoffBump.contDiff

/-- The cutoff and both actual derivatives vanish outside its outer interval. -/
theorem barrierCutoff_zero_jets {x} (hx : 2 < |x|) :
    barrierCutoff x = 0 ∧ deriv barrierCutoff x = 0 ∧
      deriv (deriv barrierCutoff) x = 0 := by
  have hn : x ∉ tsupport barrierCutoff := by
    rw [barrierCutoff, barrierCutoffBump.tsupport_eq]
    simpa [barrierCutoffBump] using hx
  exact ⟨image_eq_zero_of_notMem_tsupport hn, deriv_of_notMem_tsupport hn,
    deriv_of_notMem_tsupport (fun h => hn (tsupport_deriv_subset h))⟩

/-- The physical rectangular cutoff, centered at the barrier's position singularity. -/
def barrierRectCutoff (Y R : ℝ) (z : ℝ × ℝ) : ℝ :=
  barrierCutoff ((z.1 - Y) / R ^ 3) * barrierCutoff (z.2 / R)

/-- The rectangular cutoff remains between zero and one. -/
theorem barrierRectCutoff_bounds Y R z :
    0 ≤ barrierRectCutoff Y R z ∧ barrierRectCutoff Y R z ≤ 1 :=
      ⟨mul_nonneg (barrierCutoff_bounds _).1 (barrierCutoff_bounds _).1,
        (mul_le_mul (barrierCutoff_bounds _).2 (barrierCutoff_bounds _).2
          (barrierCutoff_bounds _).1 zero_le_one).trans_eq (one_mul _)⟩

/-! # Quantitative sublinear barrier growth on a kinetic cutoff rectangle -/

/-- The velocity power on a cutoff rectangle is at most twice the radius. -/
theorem barrier_rectangle_velocity_power {alpha R v : ℝ} (ha : 0 ≤ alpha)
    (ha1 : alpha ≤ 1) (hR : 1 ≤ R) (hv : |v| ≤ 2 * R) :
    |v| ^ alpha ≤ 2 * R := (Real.rpow_le_rpow (abs_nonneg v) hv ha).trans
    (Real.rpow_le_self_of_one_le (by linarith only [hR]) ha1)

/-! # Derived compact Green identity for the finite actual physical occupation measure -/

/-- Compact physical C² tests satisfy the actual occupation Green identity.
The source term and terminal kernel use the same explicit native-to-physical exchange. -/
theorem fullspace_physical_green_compact_c2 {lam Lam}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
    E (hE : IsFullSpaceEvolution A E)
    f (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    z (T : NNReal) (hT : 0 < (T : ℝ)) :
    (∫ w, physicalSpatialOperator A.a f w ∂physicalOccupationMeasure E z T) =
      (∫ w, f w ∂kernelXV E T z) - f z := by
  let F := physicalCompactDatum f hf.continuous hc
  have hh := fullspace_green_spatial_compact_c2 hlam hLam A E hE T F
    (physicalCompactDatum_contDiff f hf hc) (physicalCompactDatum_hasCompactSupport f _ hc)
    ⟨0, fun _ => z.2, fun _ => z.1⟩ hT
  have heSource :
      (evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T).indicator
        (fun q => -transportedForwardOperator (evolutionCoefficient A.a)
          (identityDrift 1) (fun q => F (q.position, q.velocity)) q) =
      (evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T).indicator
        (fun q => -physicalSpatialOperator A.a f (nativeToXV (q.position, q.velocity))) := by
    congr 1
    funext q
    exact congrArg Neg.neg (physicalSpatialOperator_eq_native A.a f q)
  rw [heSource, duhamelPotential_physical_occupation E z T
    (-physicalSpatialOperator A.a f ·) (physicalSpatialOperator_continuous_compact A f hf hc).1.measurable.neg
      (physicalSpatialOperator_occupation_integrable A f hf hc E z T).neg,
    integral_neg] at hh
  have heTerminal := integral_map nativeToXV_measurable.aemeasurable
    (hf.continuous.measurable.aestronglyMeasurable (μ := kernelXV E T z))
  change (∫ w, f w ∂kernelXV E T z) =
    _ at heTerminal
  change -(∫ w, physicalSpatialOperator A.a f w ∂physicalOccupationMeasure E z T) =
    f z - ∫ x, f (nativeToXV x) ∂E.2.master (wholeQuery T z) at hh
  linarith

/-! # The actual rectangular cutoff generator errors, without coefficient derivatives -/

/-- Literal position, second velocity and cross velocity errors of the rectangular cutoff. -/
def barrierRectError (a : ℝ → ℝ → ℝ) (f : Z → ℝ) (Y R : ℝ) (z : Z) : ℝ :=
  z.2 * (deriv barrierCutoff ((z.1 - Y) / R ^ 3) / R ^ 3) *
    barrierCutoff (z.2 / R) * f z +
  a z.1 z.2 * barrierCutoff ((z.1 - Y) / R ^ 3) *
    (deriv (deriv barrierCutoff) (z.2 / R) / R ^ 2) * f z +
  2 * a z.1 z.2 * barrierCutoff ((z.1 - Y) / R ^ 3) *
    (deriv barrierCutoff (z.2 / R) / R) * deriv (fun v => f (z.1, v)) z.2

/-- Centering the position cutoff changes no derivative scale. -/
theorem barrier_position_cutoff_deriv Y R x :
    deriv (fun X => barrierCutoff ((X - Y) / R ^ 3)) x =
      deriv barrierCutoff ((x - Y) / R ^ 3) / R ^ 3 := by
  have hx := ((hasDerivAt_id x).sub_const Y).div_const (R ^ 3)
  simpa [one_div, div_eq_mul_inv, Function.comp_def, id_eq, one_mul] using (((barrierCutoff_contDiff.differentiable (by simp) ((x - Y) / R ^ 3)).hasDerivAt).comp x hx).deriv

/-! # Quantitative R⁻¹ removal errors for sublinear regularized barriers -/

/-- The actual cutoff error vanishes outside the same physical rectangle. -/
theorem barrierRectError_zero_outside a f Y R z
    (hz : 2 < |(z.1 - Y) / R ^ 3| ∨ 2 < |z.2 / R|) :
    barrierRectError a f Y R z = 0 := by
  rcases hz with hx | hv
  · obtain ⟨h0, h1, _⟩ := barrierCutoff_zero_jets hx
    simp [barrierRectError, h0, h1]
  · obtain ⟨h0, h1, h2⟩ := barrierCutoff_zero_jets hv
    simp [barrierRectError, h0, h1, h2]

open scoped Topology ENNReal

/-! # Actual expanding cutoff limits and extended Fatou bounds -/

/-- The literal scalar cutoff equals one throughout its inner unit interval. -/
theorem barrierCutoff_eq_one {x} (hx : |x| ≤ 1) : barrierCutoff x = 1 := by
  apply barrierCutoffBump.one_of_mem_closedBall
  simpa [barrierCutoffBump] using hx

/-- At every physical point, the expanding kinetic cutoff is eventually exactly one. -/
theorem barrierRectCutoff_eventually_one Y (z : Z) :
    ∀ᶠ n : ℕ in atTop, barrierRectCutoff Y (n + 1) z = 1 := by
  have hn : ∀ᶠ n : ℕ in atTop, max |z.1 - Y| |z.2| ≤ n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hn] with n hn
  have hR0 : 0 < (n : ℝ) + 1 := by positivity
  have hx' : |(z.1 - Y) / ((n : ℝ) + 1) ^ 3| ≤ 1 := by
    rw [abs_div, abs_of_pos (pow_pos hR0 3), div_le_iff₀ (pow_pos hR0 3), one_mul]
    exact (le_max_left _ _).trans (hn.trans ((by linarith : (n : ℝ) ≤ n + 1).trans (by
      bound)))
  have hv' : |z.2 / ((n : ℝ) + 1)| ≤ 1 := by
    rw [abs_div, abs_of_pos hR0, div_le_iff₀ hR0, one_mul]
    exact (le_max_right _ _).trans (hn.trans (by linarith))
  simp [barrierRectCutoff, barrierCutoff_eq_one hx', barrierCutoff_eq_one hv', one_mul]

/-- Extended Fatou passes quantitative finite bounds without removing singular atoms. -/
theorem singular_fatou_of_real_bounds {W} [MeasurableSpace W]
    (mu : Measure W) (f : ℕ → W → ENNReal) (F : W → ENNReal)
    (hm : ∀ n, Measurable (f n))
    (hp : ∀ w, Tendsto (fun n => f n w) atTop (𝓝 (F w)))
    b B (hb : Tendsto b atTop (𝓝 B))
    (hi : ∀ n, (∫⁻ w, f n w ∂mu) ≤ ENNReal.ofReal (b n)) :
    (∫⁻ w, F w ∂mu) ≤ ENNReal.ofReal B := by
  rw [← funext (fun w => (hp w).liminf_eq)]
  apply (lintegral_liminf_le hm).trans
  apply (liminf_le_liminf (Eventually.of_forall hi)).trans_eq
  exact ((ENNReal.continuous_ofReal.tendsto B).comp hb).liminf_eq

/-! # Quantitative compact Green bounds for the actual regularized-barrier cutoff -/

/-- Derived compact Green bounds have a vanishing, explicit inverse-radius error.
The premises describe the actual test and its generator, and no Green identity is assumed. -/
theorem barrier_cutoff_green_bounds {lam Lam}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
    E (hE : IsFullSpaceEvolution A E)
    f (hf : ContDiff ℝ 2 f) (alpha D Bv : ℝ)
    (ha : 0 ≤ alpha) (ha1 : alpha ≤ 1) (hD : 0 ≤ D) (hBv : 0 ≤ Bv)
    (hm : ∀ z w : Z, |f z - f w| ≤
      D * (|z.1 - w.1| ^ (alpha / 3) + |z.2 - w.2| ^ alpha))
    (hbv : ∀ z : Z, |deriv (fun v => f (z.1, v)) z.2| ≤ Bv)
    c (hc : 0 < c) w (hw : Measurable w) (hwn : ∀ q, 0 ≤ w q)
    (hbound : ∀ q, c * w q ≤ physicalSpatialOperator A.a f q)
    Y z (T : NNReal) (hT : 0 < (T : ℝ)) :
    ∃ C, 0 ≤ C ∧ ∀ R, 1 ≤ R →
      (∫⁻ q, ENNReal.ofReal (c * (barrierRectCutoff Y R q * w q))
        ∂physicalOccupationMeasure E z T) ≤
      ENNReal.ofReal ((∫ q, barrierRectCutoff Y R q * f q ∂kernelXV E T z) -
        barrierRectCutoff Y R z * f z + C * T / R) := by
  obtain ⟨_, D1, D2, _, hD1, hD2, _, hb1, hb2⟩ := barrier_kernel_uniform_bounds
    barrierCutoff (barrierCutoff_contDiff.of_le (by simp)) barrierCutoffBump.hasCompactSupport
  let C := (2 * D1 + Lam * D2) * (|f (Y, 0)| + 4 * D) + 2 * Lam * D1 * Bv
  have hL : 0 ≤ Lam := hlam.le.trans hLam
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, fun R hR => ?_⟩
  have hR0 := zero_lt_one.trans_le hR
  let F := fun q : Z => barrierRectCutoff Y R q * f q
  let G := fun q : Z => c * (barrierRectCutoff Y R q * w q)
  let mu := physicalOccupationMeasure E z T
  have hFc : ContDiff ℝ 2 (fun z => barrierRectCutoff Y R z * f z) := by
    have hc : ContDiff ℝ 2 barrierCutoff := barrierCutoff_contDiff.of_le (by simp)
    exact ((hc.comp ((contDiff_fst.sub contDiff_const).div_const (R ^ 3))).mul
      (hc.comp (contDiff_snd.div_const R))).mul hf
  have hFs : HasCompactSupport (fun z => barrierRectCutoff Y R z * f z) := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := Y - 2 * R ^ 3) (b := Y + 2 * R ^ 3)).prod
        (isCompact_Icc))
    intro z hz
    by_contra hn
    have hlarge : 2 < |(z.1 - Y) / R ^ 3| ∨ 2 < |z.2 / R| := by
      by_contra hh
      push Not at hh
      apply hn
      have hx := (div_le_iff₀ (pow_pos hR0 3)).mp
        (by simpa only [abs_div, abs_of_pos (pow_pos hR0 3)] using hh.1)
      have hxb := abs_le.mp hx
      exact ⟨⟨by linarith only [hxb.1], by linarith only [hxb.2]⟩, (abs_le.mp ((div_le_iff₀ hR0).mp
        (by simpa [abs_div, abs_of_pos hR0] using hh.2)))⟩
    apply hz
    rcases hlarge with hx | hv
    · simp [barrierRectCutoff, (barrierCutoff_zero_jets hx).1, zero_mul]
    · simp [barrierRectCutoff, (barrierCutoff_zero_jets hv).1, mul_zero, zero_mul]
  have hFL := physicalSpatialOperator_continuous_compact A F hFc hFs
  have hFi := physicalSpatialOperator_occupation_integrable A F hFc hFs E z T
  have hcut : Continuous (barrierRectCutoff Y R) := by
    exact (barrierCutoff_contDiff.continuous.comp
      ((continuous_fst.sub continuous_const).div_const _)).mul
        (barrierCutoff_contDiff.continuous.comp (continuous_snd.div_const _))
  have hGm : Measurable G := (hcut.measurable.mul hw).const_mul c
  have hGn q : 0 ≤ G q :=
    mul_nonneg hc.le (mul_nonneg (barrierRectCutoff_bounds _ _ _).1 (hwn q))
  have hGb (q : Z) : G q ≤ physicalSpatialOperator A.a F q + C / R := by
    have herr :
      |barrierRectError A.a f Y R q| ≤
      ((2 * D1 + Lam * D2) * (|f (Y, 0)| + 4 * D) + 2 * Lam * D1 * Bv) / R := by
      have hR0 := lt_of_lt_of_le zero_lt_one hR
      have hC : 0 ≤ (2 * D1 + Lam * D2) * (|f (Y, 0)| + 4 * D) +
          2 * Lam * D1 * Bv := by positivity
      by_cases hx : |(q.1 - Y) / R ^ 3| ≤ 2
      swap
      · rw [barrierRectError_zero_outside A.a f Y R q (Or.inl (lt_of_not_ge hx)), abs_zero]
        exact div_nonneg hC hR0.le
      by_cases hv : |q.2 / R| ≤ 2
      swap
      · rw [barrierRectError_zero_outside A.a f Y R q (Or.inr (lt_of_not_ge hv)), abs_zero]
        exact div_nonneg hC hR0.le
      have hvp := (div_le_iff₀ hR0).mp
        (by simpa [abs_div, abs_of_pos hR0] using hv)
      let B := |f (Y, 0)| + 4 * D
      have hB : 0 ≤ B := by positivity
      have hfg : |f q| ≤ (|f (Y, 0)| + 4 * D) * R := by
        have hx₀ := (div_le_iff₀ (pow_pos hR0 3)).mp
          (by simpa [abs_div, abs_of_pos (pow_pos hR0 3)] using hx)
        have hh := hm q (Y, 0)
        simp only [sub_zero] at hh
        have hbound : |f q - f (Y, 0)| ≤ D * (4 * R) :=
          hh.trans (mul_le_mul_of_nonneg_left (by have barrier_rectangle_position_power : |(q.1 - Y)| ^ (alpha / 3) ≤ 2 * R := by
                                                    have hR0 := zero_le_one.trans hR
                                                    have he : ((2 * R) ^ 3) ^ (alpha / 3) = (2 * R) ^ alpha := by
                                                      rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 2 * R)]
                                                      congr 1
                                                      ring
                                                    exact ((Real.rpow_le_rpow (abs_nonneg (q.1 - Y)) (hx₀.trans (by nlinarith only [hR0, pow_nonneg hR0 3])) (by linarith)).trans_eq he).trans
                                                      (Real.rpow_le_self_of_one_le (by linarith only [hR]) ha1)
                                                  linarith only [(barrier_rectangle_position_power),
            (barrier_rectangle_velocity_power ha ha1 hR hvp)]) hD)
        have hcenter := by
          simpa using mul_le_mul_of_nonneg_left hR (abs_nonneg (f (Y, 0)))
        have htriangle : |f q| ≤ |f q - f (Y, 0)| + |f (Y, 0)| := by
          convert abs_add_le (f q - f (Y, 0)) (f (Y, 0)) using 1; ring
        linarith
      have hχ x : |barrierCutoff x| ≤ 1 := by
        rw [abs_of_nonneg (barrierCutoff_bounds x).1]
        exact (barrierCutoff_bounds x).2
      have hdv : |deriv barrierCutoff (q.2 / R) / R| ≤ D1 / R := by
        rw [abs_div, abs_of_pos hR0]
        exact div_le_div_of_nonneg_right (hb1 _) hR0.le
      have hh := cutoff_error_abs_le (A.a q.1 q.2) Lam q.2
        (barrierCutoff ((q.1 - Y) / R ^ 3)) (barrierCutoff (q.2 / R))
        (deriv barrierCutoff ((q.1 - Y) / R ^ 3) / R ^ 3)
        (deriv barrierCutoff (q.2 / R) / R) (deriv (deriv barrierCutoff) (q.2 / R) / R ^ 2)
        (f q) (deriv (fun v => f (q.1, v)) q.2) (D1 / R ^ 3) (D1 / R) (D2 / R ^ 2)
        (B * R) Bv (hlam.le.trans (A.bounds _ _).1) ((A.bounds _ _).2) (hχ _) (hχ _) (by
          rw [abs_div, abs_of_pos (pow_pos hR0 3)]
          bound) hdv (by
          rw [abs_div, abs_of_pos (pow_pos hR0 2)]
          bound) hfg (hbv q)
      apply hh.trans
      calc
        _ ≤ (2 * R) * (D1 / R ^ 3) * (B * R) + Lam * (D2 / R ^ 2) * (B * R) +
            2 * Lam * (D1 / R) * Bv := by gcongr
        _ = _ := by dsimp [B]; field_simp
    have hlift := mul_le_mul_of_nonneg_left (hbound q) (barrierRectCutoff_bounds Y R q).1
    have heG : G q = barrierRectCutoff Y R q * (c * w q) := by ring
    rw [← heG] at hlift
    have barrierRectError_eq_operator :
      physicalSpatialOperator A.a (fun w => barrierRectCutoff Y R w * f w) q =
      barrierRectCutoff Y R q * physicalSpatialOperator A.a f q + barrierRectError A.a f Y R q := by
      let chi := fun X => barrierCutoff ((X - Y) / R ^ 3)
      let psi := scaledScalarCutoff barrierCutoff R
      let Phi := fun p : Point => f (p.position 0, p.velocity 0)
      let p : Point := ⟨0, fun _ => q.1, fun _ => q.2⟩
      have hc : ContDiff ℝ 2 barrierCutoff := barrierCutoff_contDiff.of_le (by simp)
      have hh := spatialCutoffTest_operator A.a chi psi (hc.comp ((contDiff_id.sub contDiff_const).div_const _)) (hc.comp (contDiff_id.div_const R)) Phi p (by
        change DifferentiableAt ℝ (fun _ : ℝ => f q) 0
        exact differentiableAt_const _) (by
        exact (hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) q.1)
        (hf.comp (contDiff_const.prodMk contDiff_id))
      have he : spatialCutoffTest chi psi Phi =
          fun q : Point => (fun w => barrierRectCutoff Y R w * f w)
            (q.position 0, q.velocity 0) := rfl
      rw [he, ← physicalSpatialOperator_eq_forward A.a
        (fun w => barrierRectCutoff Y R w * f w) p] at hh
      rw [← physicalSpatialOperator_eq_forward A.a f p, kineticVelocityGradient_scalar] at hh
      rw [barrier_position_cutoff_deriv, scaledScalarCutoff_second_deriv _ hc hR0.ne',
        scaledScalarCutoff_deriv _ hc] at hh
      simpa [psi, Phi, p, barrierRectCutoff, barrierRectError, scaledScalarCutoff, Prod.mk.eta,
        add_assoc] using hh
    linarith only [(barrierRectError_eq_operator), hlift, ((neg_le_abs (barrierRectError A.a f Y R q)).trans herr)]
  obtain ⟨K, hbK⟩ := hFL.1.bounded_above_of_compact_support hFL.2
  have hGi : Integrable G mu := by
    apply (integrable_const (K + C / R)).mono' hGm.aestronglyMeasurable
    filter_upwards with q
    rw [Real.norm_eq_abs, abs_of_nonneg (hGn q)]
    have hLb :=
      (le_abs_self _).trans (by simpa using hbK q)
    exact (hGb q).trans (add_le_add hLb le_rfl)
  have hi := integral_mono hGi (hFi.add (integrable_const (C / R))) hGb
  change _ ≤
    ∫ q, physicalSpatialOperator A.a F q + C / R ∂physicalOccupationMeasure E z T at hi
  rw [integral_add hFi (integrable_const (C / R)), integral_const,
    smul_eq_mul, measureReal_def, (show physicalOccupationMeasure E z T univ = ENNReal.ofReal T from by
        rw [physicalOccupationMeasure_apply _ _ _ _ MeasurableSet.univ]
        simp [kernelXV_mass_one hlam A E hE, lintegral_const, one_mul, Measure.restrict_apply_univ,
          Real.volume_Ioc, sub_zero]),
    ENNReal.toReal_ofReal hT.le] at hi
  rw [fullspace_physical_green_compact_c2 hlam hLam A E hE F hFc hFs z T hT] at hi
  rw [← ofReal_integral_eq_lintegral_ofReal hGi (Eventually.of_forall hGn)]
  apply ENNReal.ofReal_le_ofReal
  exact hi.trans_eq (by ring)

/-! # Actual quantitative cutoff removal for regularized singular barriers -/

/-- Compact Green bounds pass to the noncompact sublinear barrier by extended Fatou.
All cutoff generator errors have been proved quantitatively, and the signed endpoint is retained. -/
theorem barrier_green_cutoff_removal {lam Lam}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
    E (hE : IsFullSpaceEvolution A E)
    f (hf : ContDiff ℝ 2 f) (alpha D Bv : ℝ)
    (ha : 0 ≤ alpha) (ha1 : alpha ≤ 1) (hD : 0 ≤ D) (hBv : 0 ≤ Bv)
    (hm : ∀ z w : Z, |f z - f w| ≤
      D * (|z.1 - w.1| ^ (alpha / 3) + |z.2 - w.2| ^ alpha))
    (hbv : ∀ z : Z, |deriv (fun v => f (z.1, v)) z.2| ≤ Bv)
    c (hc : 0 < c) w (hw : Measurable w) (hwn : ∀ q, 0 ≤ w q)
    (hbound : ∀ q, c * w q ≤ physicalSpatialOperator A.a f q)
    (Y : ℝ) z (T : NNReal) (hT : 0 < (T : ℝ))
    (hfi : Integrable f (kernelXV E T z)) :
    ENNReal.ofReal c * (∫⁻ q, ENNReal.ofReal (w q) ∂physicalOccupationMeasure E z T) ≤
      ENNReal.ofReal ((∫ q, f q ∂kernelXV E T z) - f z) := by
  obtain ⟨C, hC, hb⟩ := barrier_cutoff_green_bounds hlam hLam A E hE f hf alpha D Bv
    ha ha1 hD hBv hm hbv c hc w hw hwn hbound Y z T hT
  let F := fun n : ℕ => fun q : Z =>
    ENNReal.ofReal (c * (barrierRectCutoff Y (n + 1) q * w q))
  let b := fun n : ℕ => (∫ q, barrierRectCutoff Y (n + 1) q * f q ∂kernelXV E T z) -
    barrierRectCutoff Y (n + 1) z * f z + C * T / ((n : ℝ) + 1)
  have hmF n : Measurable (F n) :=
    ((((barrierCutoff_contDiff.continuous.comp
      ((continuous_fst.sub continuous_const).div_const _)).mul
        (barrierCutoff_contDiff.continuous.comp (continuous_snd.div_const _))).measurable.mul hw).const_mul c).ennreal_ofReal
  have hpF q : Tendsto (F · q) atTop (𝓝 (ENNReal.ofReal (c * w q))) := by
    apply Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [barrierRectCutoff_eventually_one Y q] with n hn
    simp [F, hn]
  have hcut0 : Tendsto (fun n : ℕ => barrierRectCutoff Y ((n : ℝ) + 1) z * f z)
      atTop (𝓝 (f z)) := by
    apply Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [barrierRectCutoff_eventually_one Y z] with n hn
    simp [hn]
  have herr := by
    simpa only [mul_zero, mul_one_div] using
      (tendsto_const_nhds (x := C * T)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hh := singular_fatou_of_real_bounds (physicalOccupationMeasure E z T) F
    (fun q => ENNReal.ofReal (c * w q)) hmF hpF b _ (by
      simpa using ((show Tendsto (fun n : ℕ => ∫ z, barrierRectCutoff Y (n + 1) z * f z ∂(kernelXV E T z)) atTop (𝓝 (∫ z, f z ∂(kernelXV E T z))) from by
          apply tendsto_integral_of_dominated_convergence (fun z => |f z|)
          · intro n
            exact (((barrierCutoff_contDiff.continuous.comp
              ((continuous_fst.sub continuous_const).div_const _)).mul
                (barrierCutoff_contDiff.continuous.comp (continuous_snd.div_const _))).measurable.mul hf.continuous.measurable).aestronglyMeasurable
          · exact hfi.abs
          · intro n
            filter_upwards with z
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (barrierRectCutoff_bounds _ _ _).1]
            simpa using mul_le_mul_of_nonneg_right
              (barrierRectCutoff_bounds Y (n + 1) z).2 (abs_nonneg (f z))
          · filter_upwards with z
            apply Tendsto.congr' ?_ tendsto_const_nhds
            filter_upwards [barrierRectCutoff_eventually_one Y z] with n hn
            simp [hn]).sub hcut0).add herr) (fun n => hb (n + 1) (by linarith))
  simpa [ENNReal.ofReal_mul hc.le, lintegral_const_mul'] using hh

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
