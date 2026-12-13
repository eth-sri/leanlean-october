module

public import RequestProject.PhysicalDrivenKernelConormal
public import RequestProject.NeumannHerglotzBoundary
public import RequestProject.HerglotzReduction
public import RequestProject.LocalConformalBoundaryGeometry
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open MeasureTheory Set Filter Metric
open scoped Topology ComplexConjugate InnerProductSpace

local instance radialVekuaTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

def radialVekuaInput : L2Z := (Real.sqrt (2 * Real.pi) : ℂ) • stdBasisZ 0

private theorem radialVekuaInput_apply (n : ℤ) :
    radialVekuaInput n = if n = 0 then (Real.sqrt (2 * Real.pi) : ℂ) else 0 := by
  by_cases hn : n = 0 <;> simp [radialVekuaInput, stdBasisZ_apply, lp.single_apply, hn]

theorem radialVekuaInput_nonpositive : IsNonpositiveFourierSupport radialVekuaInput := fun n hn => by
  rw [radialVekuaInput_apply, if_neg (ne_of_gt hn)]

private theorem radialVekuaInput_raw_H1 : IsSobolevSeq 1 (fromL2 (1 / 2 : ℝ) radialVekuaInput) := by
  classical
  refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
  simp [fromL2, radialVekuaInput_apply, show n ≠ 0 by simpa only [Finset.mem_singleton] using hn]

private theorem hardyFourierTrace_radialVekuaInput (θ : ℝ) :
    hardyFourierTrace (normalizedHardyAverage radialVekuaInput) θ = 1 := by
  classical
  have havg (n : ℤ) : normalizedHardyAverage radialVekuaInput n = if n = 0 then 1 else 0 := by
    by_cases hn : n = 0
    · subst n
      have h2 : (Real.sqrt (2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      have hπ : (Real.sqrt (Real.pi) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
      simp only [normalizedHardyAverage, fromL2, radialVekuaInput_apply, sobWeight, Int.cast_zero, abs_zero]
      norm_num; field_simp [h2, hπ]
    · simp [normalizedHardyAverage, fromL2, radialVekuaInput_apply, hn]
  simp [hardyFourierTrace, havg]

private def radialPrimitivePolynomial (p : ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  conj (z - p) ^ j / (j.factorial : ℂ)

private theorem radialPrimitivePolynomial_contDiff (p : ℂ) (j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (radialPrimitivePolynomial p j) :=
  ((Complex.conjCLE.contDiff.comp (contDiff_id.sub contDiff_const)).pow j).div_const _

private theorem radial_volterra_primitive_polynomial
    {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) (j : ℕ) (θ : ℝ) :
    volterraPrimitiveIterate (fun s => conj (deriv γ s)) (fun _ => 1) j θ =
      conj (γ θ - γ 0) ^ j / (j.factorial : ℂ) := by
  induction j generalizing θ with
  | zero => simp [volterraPrimitiveIterate]
  | succ j ih =>
    have hd (s : ℝ) : HasDerivAt (fun t => conj (γ t - γ 0) ^ (j + 1) / ((j + 1).factorial : ℂ))
        (conj (deriv γ s) * (conj (γ s - γ 0) ^ j / (j.factorial : ℂ))) s := by
      have hz : HasDerivAt (fun t => conj (γ t - γ 0)) (conj (deriv γ s)) s := by
        simpa only [Complex.star_def] using ((hγ.differentiable_one s).hasDerivAt.sub_const (γ 0)).star
      convert (hz.pow (j + 1)).div_const ((j + 1).factorial : ℂ) using 1
      have hf : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
      have hj : ((j + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]; field_simp [hf, hj]
    have hc : Continuous (fun s => conj (deriv γ s) * (conj (γ s - γ 0) ^ j / (j.factorial : ℂ))) :=
      (Complex.continuous_conj.comp hγ.continuous_deriv_one).mul
        (((Complex.continuous_conj.comp (hγ.continuous.sub continuous_const)).pow j).div_const _)
    change (∫ s in (0 : ℝ)..θ, conj (deriv γ s) * volterraPrimitiveIterate (fun t => conj (deriv γ t)) (fun _ => 1) j s) = _
    rw [show (fun s => conj (deriv γ s) * volterraPrimitiveIterate (fun t => conj (deriv γ t)) (fun _ => 1) j s) =
        fun s => conj (deriv γ s) * (conj (γ s - γ 0) ^ j / (j.factorial : ℂ)) from funext fun s => by rw [ih s],
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable _ _)]
    simp

private theorem radial_Lp_series_ae {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (u : ℕ → Lp ℂ 2 μ) (v : Lp ℂ 2 μ)
    (f : ℕ → α → ℂ) (g : α → ℂ) (hs : HasSum u v)
    (hf : ∀ j, (u j : α → ℂ) =ᵐ[μ] f j) (hfm : ∀ j, AEStronglyMeasurable (f j) μ)
    (hpt : ∀ x, HasSum (fun j => f j x) (g x)) : (v : α → ℂ) =ᵐ[μ] g := by
  classical
  have heq (s : Finset ℕ) : ((∑ j ∈ s, u j : Lp ℂ 2 μ) : α → ℂ) =ᵐ[μ] fun x => ∑ j ∈ s, f j x := by
    induction s using Finset.induction_on with
    | empty => simpa [Pi.zero_def] using (Lp.coeFn_zero ℂ 2 μ)
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (u a) (∑ j ∈ s, u j), hf a, ih] with x hsum hfa his
      simp only [Pi.add_apply] at hsum; rw [hsum, hfa, his]
  refine tendstoInMeasure_ae_unique ((tendstoInMeasure_of_tendsto_Lp hs.tendsto_sum_nat).congr (fun N => heq _) EventuallyEq.rfl)
    (tendstoInMeasure_of_tendsto_ae (fun N => ?_) (Eventually.of_forall fun x => (hpt x).tendsto_sum_nat))
  rw [show (fun x => ∑ j ∈ Finset.range N, f j x) = ∑ j ∈ Finset.range N, f j from funext fun x => by simp]
  exact Finset.aestronglyMeasurable_sum (Finset.range N) fun j _ => hfm j

def radialVekuaDensity (k : ℝ) (p : ℂ) : ℝ → ℂ := centeredPolyDensity k p {0} (fun _ => 1)

theorem isDirDensity_radialVekuaDensity (k : ℝ) (p : ℂ) : IsDirDensity (radialVekuaDensity k p) :=
  isDirDensity_centeredPolyDensity k p {0} (fun _ => 1)

def localConformalRadialCoordinateLoad (F : ℂ → ℂ) {L : NNReal}
    (hΓLip : LipschitzWith L (physicalCircleTrace F)) (E : ℝ) : BoundaryL2 :=
  (memLp_herglotzConormal (isDirDensity_radialVekuaDensity (Real.sqrt E) (F 1)) (Real.sqrt E) hΓLip).toLp
    (herglotzConormal (Real.sqrt E) (radialVekuaDensity (Real.sqrt E) (F 1)) (physicalCircleTrace F))

theorem localConformalRadialCoordinateLoad_observationAdj (F : ℂ → ℂ) {L : NNReal}
    (hΓLip : LipschitzWith L (physicalCircleTrace F)) {E : ℝ}
    {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : IsTransport (physicalCircleTrace F) E W) :
    observationAdj W (localConformalRadialCoordinateLoad F hΓLip E : ℝ → ℂ) =
      Complex.I • cutC (W (2 * Real.pi)) (basisVec 0) := by
  have hclosed : physicalCircleTrace F (2 * Real.pi) = physicalCircleTrace F 0 := by
    simpa only [zero_add] using physicalCircleTrace_periodic F 0
  have hbase : physicalCircleTrace F 0 = F 1 := by simp [physicalCircleTrace, circleMap_zero]
  have hobs : observationAdj W (herglotzConormal (Real.sqrt E) (radialVekuaDensity (Real.sqrt E) (F 1)) (physicalCircleTrace F)) =
      Complex.I • cutC (W (2 * Real.pi)) (basisVec 0) := by
    rw [(herglotzForm_eq hΓLip hclosed hW (isDirDensity_radialVekuaDensity (Real.sqrt E) (F 1))).1, hbase]
    have hvec : herglotzVec (isDirDensity_radialVekuaDensity (Real.sqrt E) (F 1)) (Real.sqrt E) (F 1) =
        ((1 : ℂ) / (Real.sqrt 2 : ℂ)) • basisVec 0 := by
      simpa only [radialVekuaDensity, antiPoly, Finset.sum_singleton, pow_zero, mul_one] using
        herglotzVec_centeredPolyDensity (Real.sqrt E) (F 1) {0} (fun _ => 1)
    rw [hvec, map_smul, smul_smul]
    have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    congr 1; field_simp [h2]
  rw [← hobs, observationAdj, observationAdj, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  apply integral_congr_ae
  filter_upwards [(memLp_herglotzConormal (isDirDensity_radialVekuaDensity (Real.sqrt E) (F 1)) (Real.sqrt E) hΓLip).coeFn_toLp]
    with θ hθ
  change (MemLp.toLp _ _ : ℝ → ℂ) θ • _ = _
  rw [hθ]

theorem localConformalRadial_normalizedConormal_eq_coordinateLoad
    (D : ConformalChart) {L : NNReal} (hΓLip : LipschitzWith L (physicalCircleTrace D.F))
    {E : ℝ} (hE : 0 < E) :
    normalizedConormal (localConformalVelocityCircle_isWL1_half D.hR D.F D.hFs)
      (localConformalHardyPrimitiveMultiplier_isWL1 D.hR D.F D.hFs)
      (localConformalCenteredCircle_isWL1_half D.hR D.F D.hFs) (E : ℂ) radialVekuaInput =
      sobolevSmoothing (1 / 2 : ℝ) (by norm_num)
        (boundaryFourier (localConformalRadialCoordinateLoad D.F hΓLip E)) := by
  let UF := localConformalHardyH1Extension D
  let JF := localConformalHardyPrimitive D
  let TF := localConformalDiskH1Trace D.hR D.F D.hFs D.hL
  let VF := localConformalVekuaH1AtBoundaryOrigin D
  let AF := localConformalVekuaGradientA D
  let ΓF := physicalCircleTrace D.F
  have hΓF := contDiff_physicalCircleTrace_of_neighborhood D.hR D.F (D.hFs.of_le (by simp))
  have hcl (θ : ℝ) : D.F (circleMap 0 1 θ) ∈ closure D.Ω := by
    rw [← localConformal_closedDisk_image_eq_closure D.hR D.F D.hFs]
    exact mem_image_of_mem D.F (sphere_subset_closedBall (circleMap_mem_sphere (0 : ℂ) (by norm_num : (0 : ℝ) ≤ 1) θ))
  have hprim_val (j : ℕ) : (h1Value D.Ω (UF ((JF ^ j) radialVekuaInput)) : ℂ → ℂ) =ᵐ[volume.restrict D.Ω]
      radialPrimitivePolynomial (D.F 1) j := by
    obtain ⟨f, hf, hnear⟩ := exists_smooth_compact_extension D.hb.isCompact_closure isOpen_univ (subset_univ _)
      (radialPrimitivePolynomial_contDiff (D.F 1) j).contDiffOn
    let ff : smoothTraceTests := ⟨f, hf⟩
    have hcr : h1Gradient D.Ω 0 (smoothTraceH1 D.Ω ff) = Complex.I • h1Gradient D.Ω 1 (smoothTraceH1 D.Ω ff) := by
      apply Lp.ext; rw [h1Gradient_smoothTraceH1, h1Gradient_smoothTraceH1]
      filter_upwards [(smoothTraceTests_memLp_deriv D.Ω ff 0).coeFn_toLp,
        (smoothTraceTests_memLp_deriv D.Ω ff 1).coeFn_toLp,
        Lp.coeFn_smul Complex.I ((smoothTraceTests_memLp_deriv D.Ω ff 1).toLp _),
        ae_restrict_mem D.hL.1.1.measurableSet] with z hx hy hs hz
      have hfderiv : ∀ v, fderiv ℝ (radialPrimitivePolynomial (D.F 1) j) z v =
          ((j : ℂ) * conj (z - D.F 1) ^ (j - 1) * conj v) / (j.factorial : ℂ) := fun v => by
        have hc := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := z - D.F 1)).comp z ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const (D.F 1))
        have h := congrArg (fun A : ℂ →L[ℝ] ℂ => A v) ((hc.pow j).mul_const (j.factorial : ℂ)⁻¹).fderiv
        change fderiv ℝ (fun y : ℂ => conj (y - D.F 1) ^ j / (j.factorial : ℂ)) z v = _
        simpa only [radialPrimitivePolynomial, div_eq_mul_inv, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe,
          Function.comp_apply, id_eq, Complex.conjCLE_apply, nsmul_eq_mul, smul_eq_mul,
          mul_comm, mul_left_comm, mul_assoc] using h
      rw [hx, hs, Pi.smul_apply, smul_eq_mul, hy, (hnear z (subset_closure hz)).fderiv_eq, hfderiv, hfderiv]
      simp only [show coordDir 0 = (1 : ℂ) from rfl, show coordDir 1 = Complex.I from rfl, map_one, Complex.conj_I, mul_one, div_eq_mul_inv]
      linear_combination ((j : ℂ) * conj (z - D.F 1) ^ (j - 1) * (j.factorial : ℂ)⁻¹) * Complex.I_sq
    have heq : UF ((JF ^ j) radialVekuaInput) = smoothTraceH1 D.Ω ff := by
      apply (localConformalH1Equiv D).injective
      change D.pull _ = D.pull _
      apply neumannH1_eq_of_antiholomorphic_same_trace unitDisk_bounded isLipschitzDomain_unitDisk unitCircle_isBoundaryParam
      · rw [localConformalH1Pullback_hardyExtension]; exact diskHardyExtension_cauchyRiemann _
      · exact (localConformalH1Pullback_antiholomorphic_iff D.hR D.F D.hFs D.hb D.hL D.hhol D.hinj D.hC _).mpr hcr
      · change TF (UF ((JF ^ j) radialVekuaInput)) = TF (smoothTraceH1 D.Ω ff)
        apply Lp.ext
        have hu := localConformalHardy_affine_primitive_trace_ae D radialVekuaInput radialVekuaInput_nonpositive radialVekuaInput_raw_H1 0 j
        simp only [pow_zero, ContinuousLinearMap.one_apply, one_mul] at hu
        filter_upwards [hu, localConformalDiskH1Trace_smooth_ae D.hR D.F D.hFs D.hb D.hL D.hhol D.hinj D.hC ff] with θ hu ht
        rw [hu, ht, localConformalHardyPrimitive_pow_volterra_of_H1 D radialVekuaInput radialVekuaInput_nonpositive
          (isSobolevSeq_smul _ radialVekuaInput_raw_H1),
          show hardyFourierTrace (normalizedHardyAverage radialVekuaInput) = fun _ => 1 from funext hardyFourierTrace_radialVekuaInput,
          radial_volterra_primitive_polynomial hΓF]
        have hpt : (ff : ℂ → ℂ) (D.F (circleMap 0 1 θ)) = radialPrimitivePolynomial (D.F 1) j (D.F (circleMap 0 1 θ)) :=
          (hnear _ (hcl θ)).self_of_nhds
        rw [hpt]; simp [radialPrimitivePolynomial, physicalCircleTrace, circleMap_zero]
    rw [heq, h1Value_smoothTraceH1]
    filter_upwards [(smoothTraceTests_memLp D.Ω ff).coeFn_toLp, ae_restrict_mem D.hL.1.1.measurableSet] with z hz hmem
    exact hz.trans (hnear z (subset_closure hmem)).self_of_nhds
  let ρ := radialVekuaDensity (Real.sqrt E) (D.F 1)
  have hρ := isDirDensity_radialVekuaDensity (Real.sqrt E) (D.F 1)
  have hrad_H1 : VF (E : ℂ) radialVekuaInput = herglotzWaveH1 D.hb hρ (Real.sqrt E) := by
    have : IsFiniteMeasure (volume.restrict D.Ω) := isFiniteMeasure_restrict.mpr D.hb.measure_lt_top.ne
    let term : ℕ → L2 D.Ω := fun j => physicalVekuaCoeff (E : ℂ) j •
      h1Value D.Ω ((neumannH1AffineMultiplier D.hb (D.F 1) ^ j) (UF ((JF ^ j) radialVekuaInput)))
    have hs : HasSum term (h1Value D.Ω (VF (E : ℂ) radialVekuaInput)) := by
      simpa only [term, map_smul, VF, UF, JF, localConformalVekuaH1AtBoundaryOrigin] using
        (h1Value D.Ω).hasSum (localConformalVekuaH1_hasSum D (D.F 1) (E : ℂ) radialVekuaInput)
    have haff : ∀ (j : ℕ) (u : NeumannH1 D.Ω) (f : ℂ → ℂ), (h1Value D.Ω u : ℂ → ℂ) =ᵐ[volume.restrict D.Ω] f →
        (h1Value D.Ω ((neumannH1AffineMultiplier D.hb (D.F 1) ^ j) u) : ℂ → ℂ) =ᵐ[volume.restrict D.Ω] fun z => (z - D.F 1) ^ j * f z := by
      intro j; induction j with
      | zero => intro u f hf; simpa only [pow_zero, ContinuousLinearMap.one_apply, one_mul] using hf
      | succ j ih =>
        intro u f hf; rw [pow_succ', ContinuousLinearMap.mul_apply, h1Value_neumannH1AffineMultiplier]
        filter_upwards [neumannAffineL2Multiplier_ae (D.F 1) (neumannH1AffineBound_spec D.hb (D.F 1)) _, ih u f hf] with z hm hi
        rw [hm, hi, pow_succ']; ring
    have ht (j : ℕ) : (term j : ℂ → ℂ) =ᵐ[volume.restrict D.Ω]
        fun z => physicalVekuaCoeff (E : ℂ) j * (z - D.F 1) ^ j * radialPrimitivePolynomial (D.F 1) j z := by
      filter_upwards [Lp.coeFn_smul (physicalVekuaCoeff (E : ℂ) j)
        (h1Value D.Ω ((neumannH1AffineMultiplier D.hb (D.F 1) ^ j) (UF ((JF ^ j) radialVekuaInput)))),
        haff j _ _ (hprim_val j)] with z hs' hm
      change (physicalVekuaCoeff (E : ℂ) j •
        h1Value D.Ω ((neumannH1AffineMultiplier D.hb (D.F 1) ^ j) (UF ((JF ^ j) radialVekuaInput)))) z = _
      rw [hs', Pi.smul_apply, smul_eq_mul, hm]; ring
    have hpt (z : ℂ) : HasSum (fun j : ℕ => physicalVekuaCoeff (E : ℂ) j * (z - D.F 1) ^ j * radialPrimitivePolynomial (D.F 1) j z)
        (herglotzWave (Real.sqrt E) ρ z) := by
      have hs' := hasSum_vekuaMonoTerm (Real.sqrt_pos.mpr hE).ne' 0 (z - D.F 1)
      rw [Real.sq_sqrt hE.le] at hs'
      simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, inv_one, one_mul] at hs'
      have hwave : herglotzWave (Real.sqrt E) ρ z = herglotzWave (Real.sqrt E) (monoDensity 0) (z - D.F 1) := by
        rw [herglotzWave_eq, herglotzWave_eq]
        simp only [ρ, radialVekuaDensity, centeredPolyDensity, show polyDensity (Real.sqrt E) {0} (fun _ => (1 : ℂ)) = monoDensity 0 from
          funext fun _ => by simp [polyDensity], herglotzCoeff]
        congr 2; funext φ
        rw [mul_assoc (monoDensity 0 φ), mul_comm (planeWave (Real.sqrt E) (-D.F 1) φ), ← planeWave_add, sub_eq_add_neg]
      rw [hwave]; convert hs' using 1; funext j
      simp only [physicalVekuaCoeff, radialPrimitivePolynomial, vekuaMonoTerm, Nat.factorial_zero,
        Nat.cast_one, zero_add, mul_one, div_eq_mul_inv, mul_inv_rev]; ring
    have hval := radial_Lp_series_ae term (h1Value D.Ω (VF (E : ℂ) radialVekuaInput)) _ _ hs ht
      (fun j => ((continuous_const.mul ((continuous_id.sub continuous_const).pow j)).mul
        (radialPrimitivePolynomial_contDiff (D.F 1) j).continuous).aestronglyMeasurable) hpt
    apply h1Value_injective D.hL.1.1; apply Lp.ext; rw [h1Value_herglotzWaveH1]
    filter_upwards [hval, (herglotzCoeff_memLp_domain D.hb hρ (Real.sqrt E) 0).coeFn_toLp] with z hv hh
    exact hv.trans ((herglotzWave_eq _ _ z).trans hh.symm)
  let c : ℂ := -(Complex.I * (Real.sqrt E : ℂ) / 2)
  let f : ℝ → ℂ := fun θ => herglotzCoeff (Real.sqrt E) ρ 0 (ΓF θ)
  let df : ℝ → ℂ := fun θ => c * (deriv ΓF θ * herglotzCoeff (Real.sqrt E) ρ 1 (ΓF θ) +
    conj (deriv ΓF θ) * herglotzCoeff (Real.sqrt E) ρ (-1) (ΓF θ))
  have ht : (TF (VF (E : ℂ) radialVekuaInput) : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))] f := by
    rw [hrad_H1]
    obtain ⟨g, hg, hgn⟩ := exists_smooth_compact_extension D.hb.isCompact_closure isOpen_univ (subset_univ _)
      (contDiff_herglotzCoeff_infty hρ.intervalIntegrable (Real.sqrt E) 0).contDiffOn
    let gg : smoothTraceTests := ⟨g, hg⟩
    have hgu : smoothTraceH1 D.Ω gg = herglotzWaveH1 D.hb hρ (Real.sqrt E) := by
      apply h1Value_injective D.hL.1.1; rw [h1Value_smoothTraceH1, h1Value_herglotzWaveH1]
      apply MemLp.toLp_congr
      filter_upwards [ae_restrict_mem D.hL.1.1.measurableSet] with z hz
      exact (hgn z (subset_closure hz)).self_of_nhds
    rw [← hgu]
    filter_upwards [localConformalDiskH1Trace_smooth_ae D.hR D.F D.hFs D.hb D.hL D.hhol D.hinj D.hC gg] with θ hθ
    exact hθ.trans (hgn _ (hcl θ)).self_of_nhds
  have hgradA : (TF (AF (D.F 1) (E : ℂ) radialVekuaInput) : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))]
      fun θ => c * herglotzCoeff (Real.sqrt E) ρ 1 (ΓF θ) := by
    obtain ⟨g, hg, hgn⟩ := exists_smooth_compact_extension D.hb.isCompact_closure isOpen_univ (subset_univ _)
      (contDiff_herglotzCoeff_infty hρ.intervalIntegrable (Real.sqrt E) 1).contDiffOn
    let gg : smoothTraceTests := ⟨g, hg⟩
    have hD : h1Value D.Ω (AF (D.F 1) (E : ℂ) radialVekuaInput) = h1WirtingerD D.Ω (herglotzWaveH1 D.hb hρ (Real.sqrt E)) := by
      rw [← hrad_H1, localConformalVekuaGradientA_apply, map_smul]
      exact (localConformalVekuaH1_wirtingerD D (D.F 1) (E : ℂ) radialVekuaInput).symm
    have hA : AF (D.F 1) (E : ℂ) radialVekuaInput = c • smoothTraceH1 D.Ω gg := by
      apply h1Value_injective D.hL.1.1; rw [hD, map_smul, h1Value_smoothTraceH1, h1WirtingerD_apply,
        h1Gradient_herglotzWaveH1, h1Gradient_herglotzWaveH1]
      let x := (herglotzCoeff_memLp_deriv_domain D.hb hρ (Real.sqrt E) 0 0).toLp _
      let y := (herglotzCoeff_memLp_deriv_domain D.hb hρ (Real.sqrt E) 0 1).toLp _
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul (1 / 2 : ℂ) (x - Complex.I • y), Lp.coeFn_sub x (Complex.I • y),
        Lp.coeFn_smul Complex.I y, (herglotzCoeff_memLp_deriv_domain D.hb hρ (Real.sqrt E) 0 0).coeFn_toLp,
        (herglotzCoeff_memLp_deriv_domain D.hb hρ (Real.sqrt E) 0 1).coeFn_toLp,
        Lp.coeFn_smul c ((smoothTraceTests_memLp D.Ω gg).toLp _), (smoothTraceTests_memLp D.Ω gg).coeFn_toLp,
        ae_restrict_mem D.hL.1.1.measurableSet] with z hs hsub hi hx hy hcs hgv hz
      have hgz : (gg : ℂ → ℂ) z = herglotzCoeff (Real.sqrt E) ρ 1 z := (hgn z (subset_closure hz)).self_of_nhds
      rw [hs, Pi.smul_apply, hsub, Pi.sub_apply, hi, Pi.smul_apply, hx, hy, hcs, Pi.smul_apply, hgv, hgz]
      simp only [smul_eq_mul, fderiv_herglotzCoeff_apply hρ.intervalIntegrable, show coordDir 0 = (1 : ℂ) from rfl,
        show coordDir 1 = Complex.I from rfl, zero_add, zero_sub, map_one, Complex.conj_I, one_mul, c]
      linear_combination ((Complex.I * (Real.sqrt E : ℂ) / 4) * herglotzCoeff (Real.sqrt E) ρ 1 z -
        (Complex.I * (Real.sqrt E : ℂ) / 4) * herglotzCoeff (Real.sqrt E) ρ (-1) z) * Complex.I_sq
    rw [hA, map_smul]
    filter_upwards [Lp.coeFn_smul c (TF (smoothTraceH1 D.Ω gg)),
      localConformalDiskH1Trace_smooth_ae D.hR D.F D.hFs D.hb D.hL D.hhol D.hinj D.hC gg] with θ hs' hθ
    have hgθ : (gg : ℂ → ℂ) (D.F (circleMap 0 1 θ)) = herglotzCoeff (Real.sqrt E) ρ 1 (ΓF θ) := (hgn _ (hcl θ)).self_of_nhds
    rw [hs', Pi.smul_apply, smul_eq_mul, hθ, hgθ]
  let A : BoundaryL2 := boundaryContinuousMultiplier (localConformalVelocityCircle D.F) (TF (AF (D.F 1) (E : ℂ) radialVekuaInput))
  let r : BoundaryL2 := localConformalRadialCoordinateLoad D.F hΓLip E
  let d : BoundaryL2 := (2 : ℂ) • A - Complex.I • r
  have hd : (d : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))] df := by
    filter_upwards [Lp.coeFn_sub ((2 : ℂ) • A) (Complex.I • r), Lp.coeFn_smul (2 : ℂ) A,
      Lp.coeFn_smul Complex.I r, boundaryContinuousMultiplier_ae (localConformalVelocityCircle D.F) _,
      hgradA, (memLp_herglotzConormal hρ (Real.sqrt E) hΓLip).coeFn_toLp] with θ hs h2 hi hm ha hr
    have hre : (r : ℝ → ℂ) θ = herglotzConormal (Real.sqrt E) ρ ΓF θ := by
      dsimp only [r, localConformalRadialCoordinateLoad]; exact hr
    rw [hs, Pi.sub_apply, h2, hi, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hm, ha, hre,
      localConformalVelocityCircle_apply D.hR D.F D.hFs, herglotzConormal_eq hρ.intervalIntegrable]
    simp only [df, c, ρ]; ring
  have hdf (θ : ℝ) : HasDerivAt f (df θ) θ := by
    simpa only [f, df, c, ρ, Function.comp_def, fderiv_herglotzCoeff_apply hρ.intervalIntegrable, zero_add, zero_sub] using
      (differentiable_herglotzCoeff hρ.intervalIntegrable (Real.sqrt E) 0 (ΓF θ)).hasFDerivAt.comp_hasDerivAt θ
        (hΓF.differentiable_one θ).hasDerivAt
  have hdc : Continuous df := continuous_const.mul
    ((hΓF.continuous_deriv_one.mul ((continuous_herglotzCoeff hρ.intervalIntegrable (Real.sqrt E) 1).comp hΓF.continuous)).add
      ((Complex.continuous_conj.comp hΓF.continuous_deriv_one).mul
        ((continuous_herglotzCoeff hρ.intervalIntegrable (Real.sqrt E) (-1)).comp hΓF.continuous)))
  have hp : f 0 = f (2 * Real.pi) := by
    have hclosed : ΓF (2 * Real.pi) = ΓF 0 := by simpa only [zero_add] using physicalCircleTrace_periodic D.F 0
    dsimp only [f]; rw [hclosed]
  apply lp.ext; funext n
  have hn : boundaryFourier d n = (Complex.I * (n : ℂ)) * boundaryFourier (TF (VF (E : ℂ) radialVekuaInput)) n := by
    rw [boundaryFourier_apply, fourierCoeffOn_congr_ae Real.two_pi_pos hd,
      boundaryFourier_apply, fourierCoeffOn_congr_ae Real.two_pi_pos ht, fourierCoeffOn_deriv hdf hdc hp n]; ring
  simp only [d, map_sub, map_smul, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hn
  have hi := congrArg (fun z : ℂ => Complex.I * z) hn
  simp only [mul_sub, ← mul_assoc, Complex.I_mul_I, neg_one_mul] at hi
  rw [localConformalVekua_normalizedConormal_fourier D (E : ℂ) radialVekuaInput radialVekuaInput_nonpositive radialVekuaInput_raw_H1 n]
  change ((sobWeight n ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (-(n : ℂ) * boundaryFourier (TF (VF (E : ℂ) radialVekuaInput)) n - 2 * Complex.I * boundaryFourier A n) =
    ((sobWeight n ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * boundaryFourier r n
  linear_combination -((sobWeight n ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * hi

end PolyaNeumann

end
