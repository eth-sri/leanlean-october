module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.StripMassInfinite

/-! # One-dimensional diffused profile calculus for collar barriers -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open HypoellipticAleksandrov Parabolic Evolution

/-- A scalar velocity profile, written in the native diffused coordinate. -/
def reconstructionProfile (f : ℝ → ℝ) (p : Point) : ℝ := f (p.position 0)

section
variable {f : ℝ → ℝ}

/-- A twice smooth scalar profile has the required native slice regularity. -/
theorem reconstructionProfile_regular (hf : ContDiff ℝ 2 f) (p : Point) :
    IsSliceRegularAt (reconstructionProfile f) p := by
  refine ⟨?_, ?_, ?_⟩
  · change DifferentiableAt ℝ (fun _ => f (p.position 0)) p.time
    exact differentiableAt_const _
  · exact (hf.comp (contDiff_apply ℝ ℝ 0)).contDiffAt
  · change ContDiffAt ℝ 2 (fun _ => f (p.position 0)) p.velocity
    exact contDiffAt_const

/-- A continuous scalar profile is continuous on native spacetime. -/
theorem reconstructionProfile_continuous (hf : Continuous f) :
    Continuous (reconstructionProfile f) :=
  hf.comp ((continuous_apply 0).comp continuous_position)

private theorem profile_gradient (hf : Differentiable ℝ f) y :
    PDE.classicalGradient (fun z : PDE.Vec 1 => f (z 0)) y =
      fun _ => deriv f (y 0) := by
  ext i
  have h := (hf (y 0)).hasDerivAt.comp_hasFDerivAt y (hasFDerivAt_apply (𝕜 := ℝ) 0 y)
  change fderiv ℝ (fun z => f (z 0)) y (PDE.basisVec i) = _
  have hd := by
    simpa only [Function.comp_def] using! h.fderiv
  rw [hd]
  fin_cases i
  simp

private theorem profile_hessian (hf : ContDiff ℝ 2 f) y :
    sliceHessian (fun z : PDE.Vec 1 => f (z 0)) y 0 0 = deriv (deriv f) (y 0) := by
  have hp := hasFDerivAt_pi.mpr (fun _ : Fin 1 =>
    (hf.differentiable_deriv_two (y 0)).hasDerivAt.comp_hasFDerivAt y
      (hasFDerivAt_apply (𝕜 := ℝ) 0 y))
  unfold sliceHessian
  rw [funext (profile_gradient (hf.differentiable (by norm_num)))]
  have hd := by
    simpa only [Function.comp_def] using! hp.fderiv
  rw [hd]
  simp

end

/-- The scalar profile operator is exactly the coefficient times its second derivative. -/
theorem reconstructionProfile_operator a {f}
    (hf : ContDiff ℝ 2 f) (p : Point) :
    transportedForwardOperator (evolutionCoefficient a) (SectionTwo.identityDrift 1)
      (reconstructionProfile f) p = a (p.velocity 0) (p.position 0) *
        deriv (deriv f) (p.position 0) := by
  have hg : kineticVelocityGradient (reconstructionProfile f) p = 0 := by
    ext i
    change fderiv ℝ (fun _ => f (p.position 0)) p.velocity (PDE.basisVec i) = 0
    simp
  rw [transportedForwardOperator_apply, hg]
  simp only [kineticTimeDerivative, reconstructionProfile, deriv_const,
    PDE.vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
  rw [diffusedHessian_eq_sliceHessian]
  simp only [fullKineticCoefficientAt, evolutionCoefficient, matrixContraction,
    Fin.sum_univ_one, reconstructionProfile]
  rw [profile_hessian hf]

open Set

/-! # Exponential collar barriers

The barrier has height at most `2 delta^2 / lambda` and absorbs the two
exponential weights at the velocity faces. No coefficient derivatives occur.
-/

/-- Positive exponential weights at the two velocity faces. -/
def reconstructionCollarWeight (H : Interval) (δ v : ℝ) : ℝ :=
  Real.exp ((H.lo - v) / δ) + Real.exp ((v - H.hi) / δ)

/-- Scalar diffused profile of the collar supersolution. -/
def reconstructionCollarProfile (H : Interval) (lam δ v : ℝ) : ℝ :=
  δ ^ 2 / lam * (2 - reconstructionCollarWeight H δ v)

section
variable (H : Interval)

/-- Both exponential weights are strictly positive. -/
theorem reconstructionCollarWeight_nonneg δ v :
    0 ≤ reconstructionCollarWeight H δ v :=
  add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

/-- Inside the closed interval each exponential weight is at most one. -/
theorem reconstructionCollarWeight_le_two {δ v}
    (hδ : 0 < δ) (hv : H.lo ≤ v ∧ v ≤ H.hi) :
    reconstructionCollarWeight H δ v ≤ 2 := (add_le_add (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv.1) hδ.le)) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv.2) hδ.le))).trans_eq (by norm_num)

/-- The collar profile is nonnegative and uniformly small on the closed interval. -/
theorem reconstructionCollarProfile_bounds {lam δ v}
    (hlam : 0 < lam) (hδ : 0 < δ) (hv : H.lo ≤ v ∧ v ≤ H.hi) :
    0 ≤ reconstructionCollarProfile H lam δ v ∧
      reconstructionCollarProfile H lam δ v ≤ 2 * δ ^ 2 / lam := by
  have hc := div_nonneg (sq_nonneg δ) hlam.le
  refine ⟨mul_nonneg hc (sub_nonneg.mpr (reconstructionCollarWeight_le_two H hδ hv)), ?_⟩
  exact (mul_le_mul_of_nonneg_left
    (sub_le_self 2 (reconstructionCollarWeight_nonneg H δ v)) hc).trans_eq (by ring)

/-- The two exponential collar weights are globally smooth. -/
theorem reconstructionCollarWeight_smooth δ :
    ContDiff ℝ (⊤ : ℕ∞) (reconstructionCollarWeight H δ) :=
  ((contDiff_const.sub contDiff_id).div_const δ).exp.add
    ((contDiff_id.sub contDiff_const).div_const δ).exp

/-- The collar profile is smooth on the whole scalar line. -/
theorem reconstructionCollarProfile_smooth lam δ :
    ContDiff ℝ (⊤ : ℕ∞) (reconstructionCollarProfile H lam δ) :=
  contDiff_const.mul (contDiff_const.sub
    (((contDiff_const.sub contDiff_id).div_const δ).exp.add
      ((contDiff_id.sub contDiff_const).div_const δ).exp))

private theorem collar_left_deriv δ v :
    HasDerivAt (fun w => Real.exp ((H.lo - w) / δ))
      (Real.exp ((H.lo - v) / δ) * (-1 / δ)) v := by
  simpa only [zero_sub, Pi.sub_apply, id_eq] using!
    (((hasDerivAt_const v H.lo).sub (hasDerivAt_id v)).div_const δ).exp

private theorem collar_right_deriv δ v :
    HasDerivAt (fun w => Real.exp ((w - H.hi) / δ))
      (Real.exp ((v - H.hi) / δ) * (1 / δ)) v := by
  simpa only [sub_zero, Pi.sub_apply, id_eq] using!
    (((hasDerivAt_id v).sub (hasDerivAt_const v H.hi)).div_const δ).exp

private theorem collar_profile_deriv lam δ v :
    deriv (reconstructionCollarProfile H lam δ) v =
      δ ^ 2 / lam * (Real.exp ((H.lo - v) / δ) - Real.exp ((v - H.hi) / δ)) / δ := by
  have h := ((hasDerivAt_const v (2 : ℝ)).sub
    ((collar_left_deriv H δ v).add (collar_right_deriv H δ v))).const_mul (δ ^ 2 / lam)
  change HasDerivAt (reconstructionCollarProfile H lam δ) _ v at h
  rw [h.deriv]
  ring

/-- The second derivative exactly absorbs the collar weights. -/
theorem reconstructionCollarProfile_secondDeriv lam {δ}
    (hδ : 0 < δ) v :
    deriv (deriv (reconstructionCollarProfile H lam δ)) v =
      -reconstructionCollarWeight H δ v / lam := by
  rw [funext (collar_profile_deriv H lam δ)]
  have h := (((collar_left_deriv H δ v).sub (collar_right_deriv H δ v)).const_mul
    (δ ^ 2 / lam)).div_const δ
  simp only [Pi.sub_apply] at h
  rw [h.deriv]
  unfold reconstructionCollarWeight
  by_cases hl : lam = 0
  · simp [hl]
  · field_simp [hl, ne_of_gt hδ]
    ring

end

/-- The actual native collar barrier dominates its positive forcing weight. -/
theorem reconstructionCollarProfile_operator_le {lam Lam}
    (hlam : 0 < lam) (A : SmoothAutonomous lam Lam) H
    {δ} (hδ : 0 < δ) (p : Point) :
    transportedForwardOperator (evolutionCoefficient A.a) (SectionTwo.identityDrift 1)
      (reconstructionProfile (reconstructionCollarProfile H lam δ)) p ≤
        -reconstructionCollarWeight H δ (p.position 0) := by
  rw [reconstructionProfile_operator A.a
    ((reconstructionCollarProfile_smooth H lam δ).of_le (by simp)),
    reconstructionCollarProfile_secondDeriv H lam hδ]
  have hr : 1 ≤ A.a (p.velocity 0) (p.position 0) / lam :=
    (le_div_iff₀ hlam).mpr (by simpa using (A.bounds (p.velocity 0) (p.position 0)).1)
  calc
    A.a (p.velocity 0) (p.position 0) *
        (-reconstructionCollarWeight H δ (p.position 0) / lam) =
      -(A.a (p.velocity 0) (p.position 0) / lam *
        reconstructionCollarWeight H δ (p.position 0)) := by ring
    _ ≤ -reconstructionCollarWeight H δ (p.position 0) := by
      simpa using neg_le_neg
        (mul_le_mul_of_nonneg_right hr (reconstructionCollarWeight_nonneg H δ (p.position 0)))

open MeasureTheory Filter
open SectionTwo TheoremA
open scoped Topology ENNReal

/-! # Profile comparison for the actual finite-strip Green measure -/

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
  (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ)
include hlam hLam hE

/-- Integrating a smooth nonnegative profile against the actual Green measure is bounded
by any smooth native supersolution profile. -/
theorem reconstruction_green_lintegral_le_barrier e
    (k q : Point → ℝ)
    (hk : ContDiff ℝ (⊤ : ℕ∞) (rawLift k)) (hkn : ∀ p, 0 ≤ k p)
    (hqc : Continuous q) (hqr : ∀ p, IsSliceRegularAt q p)
    (hqn : ∀ p ∈ evolutionPastClosedCylinder (intervalDomain H) (fun _ => 0) T, 0 ≤ q p)
    (hqo : ∀ p ∈ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T,
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1)
      q p ≤ -k p) :
    ∫⁻ p, ENNReal.ofReal (k (sectionTwoPoint p)) ∂stripGreenOfKernel H E.2 T e ≤
      ENNReal.ofReal (q (sectionTwoPoint e.1)) := by
  classical
  let D := evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T
  let U := (KineticPoint.equivProd 1).symm ⁻¹' D
  obtain ⟨χ, hχ, hb, hmono, hcover⟩ := exists_increasing_smooth_interior_cutoffs ((isOpen_duhamelCylinder
    (γ := fun _ => 0) (isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H))
    continuous_const T).preimage (KineticPoint.homeomorphProd 1).symm.continuous)
  let g n p :=
    χ n (KineticPoint.equivProd 1 p) * k p
  have hgc n : HasCompactSupport (g n) :=
    ((hχ n).2.1.comp_homeomorph (KineticPoint.homeomorphProd 1)).mul_right
  have hgs n :=
    (hχ n).1.mul hk
  have hgcont n :=
    ((hχ n).1.continuous.comp (KineticPoint.homeomorphProd 1).continuous).mul
      (hk.continuous.comp
        (KineticPoint.homeomorphProd 1).continuous)
  have hgn n p : 0 ≤ g n p := mul_nonneg (hb n _).1 (hkn _)
  have hgD n : tsupport (g n) ⊆ D := by
    intro p hp
    have hu := (hχ n).2.2 ((tsupport_comp_subset_preimage (χ n)
      (KineticPoint.homeomorphProd 1).continuous) (tsupport_mul_subset_left hp))
    exact hu
  have hgb n : ∃ C, 0 ≤ C ∧ ∀ p, |g n p| ≤ C := by
    obtain ⟨B, hB⟩ := (hgcont n).bounded_above_of_compact_support (hgc n)
    refine ⟨max B 0, le_max_right _ _, fun p => ?_⟩
    exact (hB p).trans (le_max_left _ _)
  let F n : BoundedBorel Point :=
    ⟨g n ∘ sectionTwoPoint,
      (hgcont n).measurable.comp (continuous_sectionTwoPoint 1).measurable, by
        obtain ⟨C, hC, hh⟩ := hgb n
        exact ⟨C, hC, fun p => hh (sectionTwoPoint p)⟩⟩
  have hbound (n : ℕ) : stripPotentialOfKernel H E.2 T (F n) e ≤ q (sectionTwoPoint e.1) := by
    have heT := WithTop.coe_lt_coe.mp e.2.1
    let p := sectionTwoPoint e.1
    have hcmp := reconstruction_duhamel_le_barrier hlam hLam A H E hE T (g n)
      q (hgn n) (hgs n) (hgc n) (hgD n) hqc hqr hqn
      (fun z hz => (hqo z hz).trans (neg_le_neg
        (mul_le_of_le_one_left (hkn _) (hb n _).2))) p ⟨heT, (stripPoleState H T e).2.1⟩
    have hIeq : stripPotentialOfKernel H E.2 T (F n) e = duhamelPotential E.2 T (g n) p := by
      rw [stripPotentialOfKernel, stripGreenOfKernel,
        integral_map (measurable_elapsedPhysicalPoint _ _).aemeasurable
          (F n).measurable.aestronglyMeasurable]
      exact (duhamelPotential_eq_greenMeasure E.2 (intervalDomain_measurable H)
        continuous_const T (g n) (hgn n) (hgcont n) (hgc n)
        e.1.time heT (stripPoleState H T e)).symm
    rw [hIeq]
    exact hcmp
  have hfun : (fun p => ENNReal.ofReal (k (sectionTwoPoint p))) =ᵐ[
      stripGreenOfKernel H E.2 T e] fun p => ⨆ n, ENNReal.ofReal (F n p) := by
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T e] with p hp
    have hnp : sectionTwoPoint p ∈ D := by
      refine ⟨hp.1, ?_⟩
      apply PDE.mem_translateSet_iff_sub_mem.mpr
      simpa [sub_zero, intervalDomain, PDE.mem_oneDimensionalAxisBox_iff, PDE.vecOneCoordinate,
        sectionTwoPoint, Interval.carrier] using hp.2
    have hnU : KineticPoint.equivProd 1 (sectionTwoPoint p) ∈ U := hnp
    obtain ⟨N, hN⟩ := hcover _ hnU
    apply le_antisymm
    · apply le_iSup_of_le N
      grind
    · apply iSup_le
      intro n
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (hkn _) (hb n _).2)
  rw [lintegral_congr_ae hfun, lintegral_iSup]
  · apply iSup_le
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (stripGreen_integrable_boundedBorel H E.2 T e (F n))
      (Eventually.of_forall (fun p => hgn n (sectionTwoPoint p)))]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  · intro n
    exact (F n).measurable.ennreal_ofReal
  · intro i j hij p
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hmono _ hij) (hkn _))

/-- Integrating a smooth nonnegative profile against the actual Green measure is bounded
by any smooth native supersolution profile. -/
theorem reconstruction_green_le_profile e
    k q C (hC : 0 ≤ C)
    (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hkn : ∀ v, 0 ≤ k v)
    (hkb : ∀ v ∈ H.carrier, k v ≤ C)
    (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hqn : ∀ v, H.lo ≤ v → v ≤ H.hi → 0 ≤ q v)
    (hqo : ∀ p, transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1)
      (reconstructionProfile q) p ≤ -k (p.position 0)) :
    ∫ p, k (p.velocity 0) ∂stripGreenOfKernel H E.2 T e ≤ q (e.1.velocity 0) := by
  classical
  let D := evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T
  let U := (KineticPoint.equivProd 1).symm ⁻¹' D
  obtain ⟨χ, hχ, hb, -, hcover⟩ := exists_increasing_smooth_interior_cutoffs ((isOpen_duhamelCylinder
    (γ := fun _ => 0) (isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H))
    continuous_const T).preimage (KineticPoint.homeomorphProd 1).symm.continuous)
  let g n p :=
    χ n (KineticPoint.equivProd 1 p) * k (p.position 0)
  have hgc n : HasCompactSupport (g n) :=
    ((hχ n).2.1.comp_homeomorph (KineticPoint.homeomorphProd 1)).mul_right
  have hgs n :=
    (hχ n).1.mul (hk.comp ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_snd.fst))
  have hgcont n :=
    ((hχ n).1.continuous.comp (KineticPoint.homeomorphProd 1).continuous).mul
      (reconstructionProfile_continuous hk.continuous)
  have hgn n p : 0 ≤ g n p := mul_nonneg (hb n _).1 (hkn _)
  have hgD n : tsupport (g n) ⊆ D := by
    intro p hp
    exact (hχ n).2.2 ((tsupport_comp_subset_preimage (χ n)
      (KineticPoint.homeomorphProd 1).continuous) (tsupport_mul_subset_left hp))
  have hgb n p : |g n p| ≤ C := by
    rw [abs_of_nonneg (hgn n p)]
    by_cases hz : g n p = 0
    · simpa [hz] using hC
    · refine (mul_le_of_le_one_left (hkn _) (hb n _).2).trans (hkb _ ?_)
      simpa [mem_movingDomain_iff, PDE.mem_translateSet_iff_sub_mem, sub_zero, intervalDomain,
        PDE.mem_oneDimensionalAxisBox_iff, PDE.vecOneCoordinate, Interval.carrier] using
          (hgD n (subset_tsupport _ hz)).2
  let F n : BoundedBorel Point :=
    ⟨g n ∘ sectionTwoPoint,
      (hgcont n).measurable.comp (continuous_sectionTwoPoint 1).measurable,
      ⟨C, hC, fun p => hgb n _⟩⟩
  let K : BoundedBorel Point :=
    ⟨fun p => if p.velocity 0 ∈ H.carrier then k (p.velocity 0) else 0,
      (hk.continuous.measurable.comp ((continuous_apply 0).comp
        continuous_velocity).measurable).piecewise
        (isOpen_Ioo.measurableSet.preimage
          ((continuous_apply 0).comp continuous_velocity).measurable) measurable_const,
      ⟨C, hC, fun p => by
        dsimp only
        split_ifs with hp
        · rw [abs_of_nonneg (hkn _)]
          exact hkb _ hp
        · simpa using hC⟩⟩
  have hlim : ∀ᵐ p ∂stripGreenOfKernel H E.2 T e,
      Tendsto (F · p) atTop (𝓝 (K p)) := by
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T e] with p hp
    have hnp : sectionTwoPoint p ∈ D := by
      refine ⟨hp.1, ?_⟩
      apply PDE.mem_translateSet_iff_sub_mem.mpr
      simpa [sub_zero, intervalDomain, PDE.mem_oneDimensionalAxisBox_iff, PDE.vecOneCoordinate,
        sectionTwoPoint, Interval.carrier] using hp.2
    have hnU : KineticPoint.equivProd 1 (sectionTwoPoint p) ∈ U := hnp
    obtain ⟨N, hN⟩ := hcover _ hnU
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    change (if p.velocity 0 ∈ H.carrier then k (p.velocity 0) else 0) =
      χ n (KineticPoint.equivProd 1 (sectionTwoPoint p)) * k (p.velocity 0)
    rw [ite_eq_left hp.2, hN n hn, one_mul]
  have hbound (n : ℕ) : stripPotentialOfKernel H E.2 T (F n) e ≤ q (e.1.velocity 0) := by
    have heT := WithTop.coe_lt_coe.mp e.2.1
    let p := sectionTwoPoint e.1
    have hcmp := reconstruction_duhamel_le_barrier hlam hLam A H E hE T (g n)
      (reconstructionProfile q) (hgn n) (hgs n) (hgc n) (hgD n)
      (reconstructionProfile_continuous hq.continuous)
      (reconstructionProfile_regular (hq.of_le (by simp)))
      (fun z hz => by
        have hv := intervalDomain_closure_bounds H
          (by simpa [mem_closure_movingDomain_iff, sub_zero] using hz.2)
        exact hqn _ hv.1 hv.2)
      (fun z _ => (hqo z).trans (neg_le_neg
        (mul_le_of_le_one_left (hkn _) (hb n _).2))) p ⟨heT, (stripPoleState H T e).2.1⟩
    have hIeq : stripPotentialOfKernel H E.2 T (F n) e = duhamelPotential E.2 T (g n) p := by
      rw [stripPotentialOfKernel, stripGreenOfKernel,
        integral_map (measurable_elapsedPhysicalPoint _ _).aemeasurable
          (F n).measurable.aestronglyMeasurable]
      exact (duhamelPotential_eq_greenMeasure E.2 (intervalDomain_measurable H)
        continuous_const T (g n) (hgn n) (hgcont n) (hgc n)
        e.1.time heT (stripPoleState H T e)).symm
    rw [hIeq]
    exact hcmp
  have hle := le_of_tendsto (stripPotentialOfKernel_tendsto H E.2 T e F K C
    (fun n p => hgb n _) hlim) (Eventually.of_forall hbound)
  have heq : stripPotentialOfKernel H E.2 T K e =
      ∫ p, k (p.velocity 0) ∂stripGreenOfKernel H E.2 T e := by
    apply integral_congr_ae
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T e] with p hp
    exact ite_eq_left hp.2
  rwa [heq] at hle

end

/-! # Spatial exponential supersolutions for source localization -/

/-- A proper scalar spatial weight. -/
def reconstructionSpatialWeight (x : ℝ) : ℝ := Real.exp x + Real.exp (-x)

/-- Native spatial supersolution with a backward exponential time factor. -/
def reconstructionSpatialBarrier (B T : ℝ) (p : Point) : ℝ :=
  Real.exp (B * (T - p.time)) * reconstructionSpatialWeight (p.velocity 0)

/-- The spatial weight is globally smooth. -/
theorem reconstructionSpatialWeight_smooth :
    ContDiff ℝ (⊤ : ℕ∞) reconstructionSpatialWeight :=
  contDiff_id.exp.add contDiff_id.neg.exp

/-- The spatial barrier is globally smooth in native product coordinates. -/
theorem reconstructionSpatialBarrier_smooth B T :
    ContDiff ℝ (⊤ : ℕ∞) (rawLift (reconstructionSpatialBarrier B T)) :=
  (contDiff_const.mul (contDiff_const.sub contDiff_fst)).exp.mul
    (reconstructionSpatialWeight_smooth.comp
      ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_snd.snd))

/-- The spatial barrier has the required slice regularity. -/
theorem reconstructionSpatialBarrier_regular B T (p : Point) :
    IsSliceRegularAt (reconstructionSpatialBarrier B T) p :=
  IsSliceRegularAt.of_contDiffAt
    ((reconstructionSpatialBarrier_smooth B T).of_le (by simp)).contDiffAt

/-- The spatial barrier is continuous. -/
theorem reconstructionSpatialBarrier_continuous B T :
    Continuous (reconstructionSpatialBarrier B T) :=
  (reconstructionSpatialBarrier_smooth B T).continuous.comp
    (KineticPoint.homeomorphProd 1).continuous

private theorem spatial_weight_deriv x :
    HasDerivAt reconstructionSpatialWeight (Real.exp x - Real.exp (-x)) x := by
  simpa [reconstructionSpatialWeight] using!
    (hasDerivAt_id x).exp.add (hasDerivAt_id x).neg.exp

/-- The operator of the spatial barrier uses only bounded transport speed. -/
theorem reconstructionSpatialBarrier_operator a B T (p : Point) :
    transportedForwardOperator (evolutionCoefficient a) (identityDrift 1)
      (reconstructionSpatialBarrier B T) p =
        Real.exp (B * (T - p.time)) *
          (-B * reconstructionSpatialWeight (p.velocity 0) +
            p.position 0 * (Real.exp (p.velocity 0) - Real.exp (-p.velocity 0))) := by
  have ht : kineticTimeDerivative (reconstructionSpatialBarrier B T) p =
      -B * Real.exp (B * (T - p.time)) * reconstructionSpatialWeight (p.velocity 0) := by
    have hh := ((((hasDerivAt_const p.time T).sub (hasDerivAt_id p.time)).const_mul B).exp).mul_const (reconstructionSpatialWeight (p.velocity 0))
    change HasDerivAt (fun t => reconstructionSpatialBarrier B T
      ⟨t, p.position, p.velocity⟩) _ p.time at hh
    rw [kineticTimeDerivative, hh.deriv]
    simp only [Pi.sub_apply, id_eq, zero_sub]
    ring
  have hg : kineticVelocityGradient (reconstructionSpatialBarrier B T) p =
      fun _ => Real.exp (B * (T - p.time)) *
        (Real.exp (p.velocity 0) - Real.exp (-p.velocity 0)) := by
    ext i
    have h := ((spatial_weight_deriv (p.velocity 0)).const_mul
      (Real.exp (B * (T - p.time)))).comp_hasFDerivAt p.velocity
        (hasFDerivAt_apply (𝕜 := ℝ) 0 p.velocity)
    change fderiv ℝ (fun z => reconstructionSpatialBarrier B T
      ⟨p.time, p.position, z⟩) p.velocity (PDE.basisVec i) = _
    have hd : fderiv ℝ (fun z => reconstructionSpatialBarrier B T
        ⟨p.time, p.position, z⟩) p.velocity =
        (Real.exp (B * (T - p.time)) *
          (Real.exp (p.velocity 0) - Real.exp (-p.velocity 0))) •
            ContinuousLinearMap.proj 0 := by
      simpa only [Function.comp_def, reconstructionSpatialBarrier] using! h.fderiv
    rw [hd]
    fin_cases i
    simp
  have hh : diffusedHessian (reconstructionSpatialBarrier B T) p = 0 := by
    rw [diffusedHessian_eq_sliceHessian]
    change sliceHessian (fun _ =>
      Real.exp (B * (T - p.time)) * reconstructionSpatialWeight (p.velocity 0)) p.position = 0
    exact sliceHessian_const _ p.position
  rw [transportedForwardOperator_apply, ht, hg, hh]
  simp only [fullKineticCoefficientAt, matrixContraction,
    Matrix.zero_apply, PDE.vecDot, Fin.sum_univ_one, identityDrift, id_eq, mul_zero, add_zero]
  ring

/-- The spatial supersolution absorbs the proper exponential forcing on the native strip. -/
theorem reconstructionSpatialBarrier_operator_le a H
    T (p : Point)
    (hp : p ∈ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T) :
    transportedForwardOperator (evolutionCoefficient a) (identityDrift 1)
      (reconstructionSpatialBarrier (max |H.lo| |H.hi| + 1) T) p ≤
        -reconstructionSpatialWeight (p.velocity 0) := by
  let V := max |H.lo| |H.hi|
  have hv : H.lo ≤ p.position 0 ∧ p.position 0 ≤ H.hi := by
    refine intervalDomain_closure_bounds H (subset_closure ?_)
    simpa [mem_movingDomain_iff, PDE.mem_translateSet_iff_sub_mem, sub_zero] using hp.2
  have hvb := abs_le.mp (show |p.position 0| ≤ max |H.lo| |H.hi| from by
      grind)
  have htr : p.position 0 * (Real.exp (p.velocity 0) - Real.exp (-p.velocity 0)) ≤
      V * reconstructionSpatialWeight (p.velocity 0) := by
    unfold reconstructionSpatialWeight
    nlinarith only [mul_le_mul_of_nonneg_right hvb.2 (Real.exp_pos (p.velocity 0)).le, mul_le_mul_of_nonneg_right hvb.1 (Real.exp_pos (-p.velocity 0)).le]
  have hw : 0 ≤ reconstructionSpatialWeight (p.velocity 0) :=
    add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  rw [reconstructionSpatialBarrier_operator]
  calc
    _ ≤ Real.exp ((V + 1) * (T - p.time)) *
        (-(V + 1) * reconstructionSpatialWeight (p.velocity 0) +
          V * reconstructionSpatialWeight (p.velocity 0)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right htr _) (Real.exp_pos _).le
    _ = -(Real.exp ((V + 1) * (T - p.time)) *
        reconstructionSpatialWeight (p.velocity 0)) := by ring
    _ ≤ -reconstructionSpatialWeight (p.velocity 0) := by
      simpa using neg_le_neg (mul_le_mul_of_nonneg_right
        (Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (sub_nonneg.mpr hp.1.le))) hw)

/-- Actual Green occupation has a finite proper spatial exponential moment. -/
theorem reconstruction_green_spatial_weight_bound
    {lam Lam} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) H E
    (hE : IsStripEvolution A H E) (T : ℝ) e :
    ∫⁻ p, ENNReal.ofReal (reconstructionSpatialWeight (p.position 0))
        ∂stripGreenOfKernel H E.2 T e ≤
      ENNReal.ofReal (Real.exp ((max |H.lo| |H.hi| + 1) * (T - e.1.time)) *
        reconstructionSpatialWeight (e.1.position 0)) :=
          reconstruction_green_lintegral_le_barrier hlam hLam A H E hE T e
            (fun p => reconstructionSpatialWeight (p.velocity 0))
            (reconstructionSpatialBarrier (max |H.lo| |H.hi| + 1) T)
            (reconstructionSpatialWeight_smooth.comp
              ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_snd.snd))
            (fun p => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
            (reconstructionSpatialBarrier_continuous _ _)
            (reconstructionSpatialBarrier_regular _ _)
            (fun p _ => mul_nonneg (Real.exp_pos _).le
              (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
            (reconstructionSpatialBarrier_operator_le A.a H T)

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
