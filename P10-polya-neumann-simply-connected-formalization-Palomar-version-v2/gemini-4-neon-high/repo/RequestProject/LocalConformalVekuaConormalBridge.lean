module

public import RequestProject.LocalConformalVekuaConormal
public import RequestProject.LocalConformalVekuaTrace
public import RequestProject.DiskWeakModes

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace ComplexConjugate

local instance conormalBridgeTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private theorem bridge_summable_coeff {s : ℝ} (hs : 0 ≤ s) {a : ℤ → ℂ} (ha : IsWL1 s a) :
    Summable a :=
  .of_norm <| ha.of_nonneg_of_le (fun _ => norm_nonneg _) fun n =>
    le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow (one_le_sobWeight n) hs)

private theorem bridge_circle_coeff (A : C(AddCircle (2 * Real.pi), ℂ)) :
    fourierCoeff A = fourierCoeffOn Real.two_pi_pos (fun θ : ℝ => A (θ : AddCircle (2 * Real.pi))) := by
  funext n
  have he : AddCircle.liftIoc (2 * Real.pi) 0 (fun θ : ℝ => A (θ : AddCircle (2 * Real.pi))) = A := by
    funext q; exact congrArg A ((AddCircle.equivIoc (2 * Real.pi) 0).symm_apply_apply q)
  simpa only [he, zero_add] using
    fourierCoeff_liftIoc_eq (T := 2 * Real.pi) (a := 0) (fun θ : ℝ => A (θ : AddCircle (2 * Real.pi))) n

def localConformalVelocityCircle (F : ℂ → ℂ) : C(AddCircle (2 * Real.pi), ℂ) :=
  ⟨fun q => conj (localConformalPrimitiveCircle F q),
    Complex.continuous_conj.comp (localConformalPrimitiveCircle F).continuous⟩

theorem localConformalVelocityCircle_apply {R : ℝ} (hR : 1 < R) (F : ℂ → ℂ)
    (hFs : ContDiffOn ℝ (⊤ : ℕ∞) F (ball (0 : ℂ) R)) (θ : ℝ) :
    localConformalVelocityCircle F (θ : AddCircle (2 * Real.pi)) = deriv (physicalCircleTrace F) θ := by
  change conj (localConformalPrimitiveCircle F (θ : AddCircle (2 * Real.pi))) = _
  rw [localConformalPrimitiveCircle_apply hR F hFs, Complex.conj_conj]

theorem localConformalVelocityCircle_isWL1_half {R : ℝ} (hR : 1 < R)
    (F : ℂ → ℂ) (hFs : ContDiffOn ℝ (⊤ : ℕ∞) F (ball (0 : ℂ) R)) :
    IsWL1 (1 / 2 : ℝ) (fourierCoeff (localConformalVelocityCircle F)) := by
  rw [bridge_circle_coeff, show (fun θ : ℝ => localConformalVelocityCircle F (θ : AddCircle (2 * Real.pi))) =
      deriv (physicalCircleTrace F) from funext (localConformalVelocityCircle_apply hR F hFs)]
  exact (periodic_contDiff_four_fourier_weights
    (contDiff_physicalCircleTrace_four_of_neighborhood hR F (hFs.of_le (WithTop.coe_le_coe.mpr le_top)))
    (physicalCircleTrace_periodic F)).1.of_nonneg_of_le
      (fun n => mul_nonneg (Real.rpow_nonneg (sobWeight_pos n).le _) (norm_nonneg _))
      (fun n => mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (one_le_sobWeight n) (by norm_num)) (norm_nonneg _))

private def bridge_physicalVelocity {Ω : Set ℂ} {γ : ℝ → ℂ}
    (hγ : IsBoundaryParam Ω γ) (conjugated : Bool) : BoundaryL2 →L[ℂ] BoundaryL2 :=
  lpBoundedMultiplier (fun θ => if conjugated then conj (deriv γ θ) else deriv γ θ)
    (by cases conjugated
        · simpa using (measurable_deriv γ).aestronglyMeasurable.restrict
        · simpa using (Complex.continuous_conj.comp_aestronglyMeasurable
            (measurable_deriv γ).aestronglyMeasurable).restrict)
    (Eventually.of_forall fun θ => by
      cases conjugated <;> simpa using (norm_deriv_le_of_lipschitz (Classical.choose_spec hγ.lipschitz) : ‖deriv γ θ‖ ≤ _))

private theorem bridge_physicalVelocity_ae {Ω : Set ℂ} {γ : ℝ → ℂ}
    (hγ : IsBoundaryParam Ω γ) (conjugated : Bool) (g : BoundaryL2) :
    (bridge_physicalVelocity hγ conjugated g : ℝ → ℂ) =ᵐ[volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))]
      fun θ => (if conjugated then conj (deriv γ θ) else deriv γ θ) * g θ :=
  lpBoundedMultiplier_ae _ _ _ g

private theorem bridge_velocity_pairing (D : ConformalChart)
    {γ : ℝ → ℂ} (hγ : IsBoundaryParam D.Ω γ) {τ : ℝ → ℝ} {c : ℝ}
    (hτ : IsC1TraceReparam τ c) (hcoord : ∀ θ, D.F (circleMap 0 1 θ) = γ (τ θ))
    (conjugated : Bool) (w u : NeumannH1 D.Ω) :
    ⟪h1BoundaryTrace D.hb D.hL hγ w, bridge_physicalVelocity hγ conjugated (h1BoundaryTrace D.hb D.hL hγ u)⟫_ℂ =
      ⟪localConformalDiskH1Trace D.hR D.F D.hFs D.hL w,
        boundaryContinuousMultiplier (if conjugated then localConformalPrimitiveCircle D.F else localConformalVelocityCircle D.F)
          (localConformalDiskH1Trace D.hR D.F D.hFs D.hL u)⟫_ℂ := by
  let TF := localConformalDiskH1Trace D.hR D.F D.hFs D.hL
  let TP := h1BoundaryTrace D.hb D.hL hγ
  let A := if conjugated then localConformalPrimitiveCircle D.F else localConformalVelocityCircle D.F
  let V := bridge_physicalVelocity hγ conjugated
  refine (denseRange_smoothTraceH1Lin D.hb D.hL).induction_on
    (p := fun v => ⟪TP v, V (TP u)⟫_ℂ = ⟪TF v, boundaryContinuousMultiplier A (TF u)⟫_ℂ) w
    (isClosed_eq (TP.continuous.inner continuous_const) (TF.continuous.inner continuous_const)) fun f => ?_
  refine (denseRange_smoothTraceH1Lin D.hb D.hL).induction_on
    (p := fun v => ⟪TP (smoothTraceH1 D.Ω f), V (TP v)⟫_ℂ =
      ⟪TF (smoothTraceH1 D.Ω f), boundaryContinuousMultiplier A (TF v)⟫_ℂ) u
    (isClosed_eq (continuous_const.inner (V.continuous.comp TP.continuous))
      (continuous_const.inner ((boundaryContinuousMultiplier A).continuous.comp TF.continuous))) fun g => ?_
  simp only [smoothTraceH1Lin_apply]; rw [L2.inner_def, L2.inner_def]
  obtain ⟨B, hB⟩ := hγ.lipschitz; obtain ⟨E, hE⟩ := hτ.lipschitz
  have hchain := (ae_deriv_comp hB hτ.monotone hE).filter_mono
    (ae_restrict_le : ae (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) ≤ ae volume)
  rw [show γ ∘ τ = physicalCircleTrace D.F from funext fun θ => (hcoord θ).symm] at hchain
  calc _ = ∫ s in Ioc (0 : ℝ) (2 * Real.pi), conj (f (γ s)) *
          ((if conjugated then conj (deriv γ s) else deriv γ s) * g (γ s)) := by
        apply integral_congr_ae
        filter_upwards [h1BoundaryTrace_smooth_ae D.hb D.hL hγ f, h1BoundaryTrace_smooth_ae D.hb D.hL hγ g,
          bridge_physicalVelocity_ae hγ conjugated (TP (smoothTraceH1 D.Ω g))] with s hf hg hp
        simp only [TP, V, RCLike.inner_apply', hf, hp, hg]
    _ = ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), deriv τ θ • (conj (f (γ (τ θ))) *
          ((if conjugated then conj (deriv γ (τ θ)) else deriv γ (τ θ)) * g (γ (τ θ)))) :=
        (integral_traceReparam_conormal hτ _).symm
    _ = _ := by
        apply integral_congr_ae
        filter_upwards [localConformalDiskH1Trace_smooth_ae D.hR D.F D.hFs D.hb D.hL D.hhol D.hinj D.hC f,
          localConformalDiskH1Trace_smooth_ae D.hR D.F D.hFs D.hb D.hL D.hhol D.hinj D.hC g,
          boundaryContinuousMultiplier_ae A (TF (smoothTraceH1 D.Ω g)), hchain] with θ hf hg hm hθ
        simp only [TF, A] at hm ⊢
        cases conjugated <;>
          simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢ <;>
          simp only [RCLike.inner_apply', hf, hm, hg, hcoord,
            localConformalPrimitiveCircle_apply D.hR D.F D.hFs,
            localConformalVelocityCircle_apply D.hR D.F D.hFs] <;>
          rw [hθ] <;> simp only [Complex.real_smul, map_mul, Complex.conj_ofReal] <;> ring

section VekuaCoordinates

variable (D : ConformalChart)

local notation "TF" => localConformalDiskH1Trace D.hR D.F D.hFs D.hL
local notation "QF" => localConformalDiskHalfTrace D.hR D.F D.hFs D.hL
local notation "βF" => fourierCoeff (localConformalVelocityCircle D.F)
local notation "aF" => localConformalHardyPrimitiveMultiplier D.F
local notation "gF" => fourierCoeff (localConformalCenteredCircle D.hR D.F D.hFs)
local notation "hβF" => localConformalVelocityCircle_isWL1_half D.hR D.F D.hFs
local notation "haF" => localConformalHardyPrimitiveMultiplier_isWL1 D.hR D.F D.hFs
local notation "hgF" => localConformalCenteredCircle_isWL1_half D.hR D.F D.hFs

def localConformalVekuaCoordinateConormalRemainder (E : ℂ) : L2Z →L[ℂ] BoundaryL2 :=
  (-Complex.I) • ((boundaryContinuousMultiplier (localConformalVelocityCircle D.F)).comp
      ((TF).comp (localConformalVekuaGradientA D (D.F 1) E))) +
    Complex.I • ((boundaryContinuousMultiplier (localConformalPrimitiveCircle D.F)).comp
      ((TF).comp (localConformalVekuaGradientB D (D.F 1) E)))

private theorem bridge_separates (x y : L2Z) (hxy : ∀ w : NeumannH1 D.Ω, ⟪QF w, x⟫_ℂ = ⟪QF w, y⟫_ℂ) :
    x = y := by
  have step : ∀ (n : ℤ) (v : NeumannH1 (ball (0 : ℂ) 1)),
      diskHalfTrace v = ((Real.sqrt (sobWeight n) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ)) • stdBasisZ n →
      x n = y n := fun n v hv => by
    have h := hxy (localConformalH1Pushforward D v)
    change ⟪diskHalfTrace (D.pull (localConformalH1Pushforward D v)), x⟫_ℂ =
      ⟪diskHalfTrace (D.pull (localConformalH1Pushforward D v)), y⟫_ℂ at h
    have hbas (z : L2Z) : ⟪stdBasisZ n, z⟫_ℂ = z n := by rw [stdBasisZ_apply, lp.inner_single_left]; simp
    rw [localConformalH1Pullback_pushforward, hv, inner_smul_left, inner_smul_left, hbas, hbas] at h
    refine mul_left_cancel₀ ?_ h
    simp only [map_mul, Complex.conj_ofReal, ne_eq, mul_eq_zero, Complex.ofReal_eq_zero, not_or]
    exact ⟨(Real.sqrt_pos.mpr (sobWeight_pos n)).ne', (Real.sqrt_pos.mpr Real.two_pi_pos).ne'⟩
  apply lp.ext; funext n
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact step m (diskHolomorphicH1Test m) (diskHalfTrace_holomorphicTest m)
  · exact step (-(m : ℤ)) (diskAntiholomorphicH1Test m) (diskHalfTrace_antiholomorphicTest m)

theorem localConformalVekuaCoordinateConormalRemainder_eq_conormalRemOp
    (E : ℂ) (b : L2Z) (hbn : IsNonpositiveFourierSupport b) :
    sobolevSmoothing (1 / 2 : ℝ) (by norm_num)
        (boundaryFourier (localConformalVekuaCoordinateConormalRemainder D E b)) =
      sobolevSmoothing 1 zero_le_one (conormalRemOp (by norm_num) hβF haF hgF E b) := by
  let P := (boundaryContinuousMultiplier (localConformalVelocityCircle D.F)).comp TF
  let Q := (boundaryContinuousMultiplier (localConformalPrimitiveCircle D.F)).comp TF
  let N : BoundaryL2 →L[ℂ] L2Z := (sobolevSmoothing (1 / 2 : ℝ) (by norm_num)).comp
    boundaryFourier.toLinearIsometry.toContinuousLinearMap
  have hβ : Summable βF := bridge_summable_coeff (by norm_num) hβF
  have ha : Summable (fourierCoeff (localConformalPrimitiveCircle D.F)) := by
    rw [localConformalPrimitiveCircle_coeff D.hR D.F D.hFs]
    exact bridge_summable_coeff (by norm_num) haF
  have htrace (j k : ℕ) : (boundaryFourier (TF ((neumannH1AffineMultiplier D.hb (D.F 1) ^ j)
      (localConformalHardyH1Extension D ((localConformalHardyPrimitive D ^ k) b)))) : ℤ → ℂ) =
      seqConv (seqConvPow gF j) (antiPrimIter aF k (fromL2 (1 / 2 : ℝ) b)) := by
    rw [← fromL2_half_localConformalDiskHalfTrace, localConformalDiskHalfTrace_affineMultiplier_pow]
    funext n
    rw [fromL2, normalizedHardyMultiplier_apply, ← mul_assoc, ← Complex.ofReal_mul,
      mul_comm (sobWeight n ^ (-(1 / 2 : ℝ))), sobWeight_rpow_mul_neg, Complex.ofReal_one, one_mul,
      localConformalDiskHalfTrace_hardyExtension_eq_of_nonpositive D _
        (localConformalHardyPrimitive_pow_nonpositive D b hbn k),
      fromL2_localConformalHardyPrimitive_pow]
  have hA := (P.hasSum (localConformalVekuaGradientA_hasSum D (D.F 1) E b)).const_smul (-Complex.I)
  have hB := (Q.hasSum (localConformalVekuaGradientB_hasSum D (D.F 1) E b)).const_smul Complex.I
  have hN : ∀ (g : BoundaryL2) (n : ℤ), N g n = ((sobWeight n ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * boundaryFourier g n :=
    fun _ _ => rfl
  have hl : HasSum (fun j : ℕ => conormalCoeff E j • sobolevSmoothing 1 zero_le_one
      (conormalTermOp (by norm_num) hβF haF hgF j b))
      (sobolevSmoothing (1 / 2 : ℝ) (by norm_num)
        (boundaryFourier (localConformalVekuaCoordinateConormalRemainder D E b))) := by
    have h0 := (N.hasSum (hA.add hB)).congr_fun (g := fun j : ℕ => conormalCoeff E j •
      sobolevSmoothing 1 zero_le_one (conormalTermOp (by norm_num) hβF haF hgF j b)) fun j => by
      symm; apply lp.ext; funext n
      simp only [P, Q, map_add, map_smul, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, ContinuousLinearMap.comp_apply, hN]
      rw [boundaryFourier_continuousMultiplier _ hβ, boundaryFourier_continuousMultiplier _ ha,
        localConformalPrimitiveCircle_coeff D.hR D.F D.hFs, htrace, htrace]
      have hterm : sobolevSmoothing 1 zero_le_one (conormalTermOp (by norm_num) hβF haF hgF j b) n =
          ((sobWeight n ^ (-(1 : ℝ)) : ℝ) : ℂ) * (((sobWeight n ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
            conormalTermMap βF aF gF j (fromL2 (1 / 2 : ℝ) b) n) := rfl
      rw [hterm, ← mul_assoc ((sobWeight n ^ (-(1 : ℝ)) : ℝ) : ℂ), ← Complex.ofReal_mul,
        ← Real.rpow_add (sobWeight_pos n), show -(1 : ℝ) + 1 / 2 = -(1 / 2 : ℝ) by ring]
      simp only [conormalTermMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, conormalCoeff, physicalVekuaCoeff]
      ring
    simpa only [N, P, Q, localConformalVekuaCoordinateConormalRemainder, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry] using h0
  have hr := (sobolevSmoothing 1 zero_le_one).hasSum
    ((ContinuousLinearMap.apply ℂ L2Z b).hasSum
      (summable_conormalSeries (by norm_num) hβF haF hgF E).hasSum)
  exact hl.unique (by simpa only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply,
    map_smul, conormalRemOp] using hr)

theorem localConformalVekuaH1_normalizedConormal_weak_form
    {γ : ℝ → ℂ} (hγ : IsBoundaryParam D.Ω γ) {τ : ℝ → ℝ} {c : ℝ}
    (hτ : IsC1TraceReparam τ c) (hcoord : ∀ θ, D.F (circleMap 0 1 θ) = γ (τ θ))
    (E : ℂ) (b : L2Z) (hbn : IsNonpositiveFourierSupport b) (w : NeumannH1 D.Ω) :
    (∑ i : Fin 2, ⟪h1Gradient D.Ω i w, h1Gradient D.Ω i (localConformalVekuaH1 D (D.F 1) E b)⟫_ℂ) -
        E * ⟪h1Value D.Ω w, h1Value D.Ω (localConformalVekuaH1 D (D.F 1) E b)⟫_ℂ =
      ⟪QF w, normalizedConormal hβF haF hgF E b⟫_ℂ := by
  have hrem : localConformalVekuaNormalizedConormalRemainder D hγ hτ (D.F 1) E b =
      sobolevSmoothing (1 / 2 : ℝ) (by norm_num)
        (boundaryFourier (localConformalVekuaCoordinateConormalRemainder D E b)) := by
    apply bridge_separates D; intro v
    have hsplit : localConformalVekuaConormalRemainder D hγ (D.F 1) E b =
        (-Complex.I) • bridge_physicalVelocity hγ false (h1BoundaryTrace D.hb D.hL hγ (localConformalVekuaGradientA D (D.F 1) E b)) +
          Complex.I • bridge_physicalVelocity hγ true (h1BoundaryTrace D.hb D.hL hγ (localConformalVekuaGradientB D (D.F 1) E b)) := by
      let vA := bridge_physicalVelocity hγ false (h1BoundaryTrace D.hb D.hL hγ (localConformalVekuaGradientA D (D.F 1) E b))
      let vB := bridge_physicalVelocity hγ true (h1BoundaryTrace D.hb D.hL hγ (localConformalVekuaGradientB D (D.F 1) E b))
      apply Lp.ext
      filter_upwards [localConformalVekuaConormalRemainder_ae D hγ (D.F 1) E b,
        Lp.coeFn_add ((-Complex.I) • vA) (Complex.I • vB),
        Lp.coeFn_smul (-Complex.I) vA, Lp.coeFn_smul Complex.I vB,
        bridge_physicalVelocity_ae hγ false (h1BoundaryTrace D.hb D.hL hγ (localConformalVekuaGradientA D (D.F 1) E b)),
        bridge_physicalVelocity_ae hγ true (h1BoundaryTrace D.hb D.hL hγ (localConformalVekuaGradientB D (D.F 1) E b))]
        with θ hc ha hA hB hv hvc
      rw [hc, ha]; simp only [vA, vB, Pi.add_apply, hA, hB, Pi.smul_apply, smul_eq_mul, hv, hvc, Bool.false_eq_true, ↓reduceIte]; ring
    rw [localConformalVekuaNormalizedConormalRemainder,
      localConformalBoundaryLoad_inner D.hR D.F D.hFs D.hb D.hL D.hhol D.hinj D.hC hγ hτ hcoord,
      hsplit, inner_add_right, inner_smul_right, inner_smul_right]
    have hh : ⟪QF v, sobolevSmoothing (1 / 2 : ℝ) (by norm_num)
        (boundaryFourier (localConformalVekuaCoordinateConormalRemainder D E b))⟫_ℂ =
        ⟪boundaryFourier (TF v), boundaryFourier (localConformalVekuaCoordinateConormalRemainder D E b)⟫_ℂ := by
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun n => ?_
      have hqn : QF v n = (Real.sqrt (sobWeight n) : ℂ) * boundaryFourier (TF v) n := by
        simpa only [sobWeight] using localConformalDiskHalfTrace_apply D.hR D.F D.hFs D.hL v n
      simp only [RCLike.inner_apply', hqn, sobolevSmoothing, diagOp_apply, map_mul, Complex.conj_ofReal]
      have hw : (Real.sqrt (sobWeight n) : ℂ) * ((sobWeight n ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = 1 := by
        rw [Real.sqrt_eq_rpow, ← Complex.ofReal_mul, sobWeight_rpow_mul_neg, Complex.ofReal_one]
      calc _ = ((Real.sqrt (sobWeight n) : ℂ) * ((sobWeight n ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
            (conj (boundaryFourier (TF v) n) * boundaryFourier (localConformalVekuaCoordinateConormalRemainder D E b) n) := by ring
        _ = _ := by rw [hw, one_mul]
    rw [hh, boundaryFourier.inner_map_map]
    simp only [localConformalVekuaCoordinateConormalRemainder, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      inner_add_right, inner_smul_right]
    have hA := bridge_velocity_pairing D hγ hτ hcoord false v (localConformalVekuaGradientA D (D.F 1) E b)
    have hB := bridge_velocity_pairing D hγ hτ hcoord true v (localConformalVekuaGradientB D (D.F 1) E b)
    simp only [Bool.false_eq_true, ↓reduceIte] at hA hB
    rw [hA, hB]
  have h := localConformalVekuaH1_normalized_weak_form D hγ hτ hcoord (D.F 1) E b hbn w
  rw [hrem, localConformalVekuaCoordinateConormalRemainder_eq_conormalRemOp D E b hbn] at h
  have hbproj : (1 - posProj) b = b := by
    ext n; simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      lp.coeFn_sub, Pi.sub_apply, posProj, diagOp_apply]
    by_cases hn : 0 < n <;> simp [hn, hbn n]
  simpa only [hbproj, normalizedConormal, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply] using h

end VekuaCoordinates

end PolyaNeumann

end
