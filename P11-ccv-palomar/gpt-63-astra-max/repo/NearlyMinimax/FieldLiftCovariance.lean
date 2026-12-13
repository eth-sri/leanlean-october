module

public import NearlyMinimax.LiftL2
public import NearlyMinimax.PilotFields
public import NearlyMinimax.AnchoredFeatures

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false

section

namespace NearlyMinimax.FieldLiftCovariance

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Measure W}

abbrev KernelMap (p k : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin p → ℝ) ℝ

section
variable {n p k : ℕ} (e : Fin k ↪ Fin n) {X : Fin n → Ω → Fin p → ℝ}
  (hind : iIndepFun X μ) (hmeas : ∀ j, Measurable (X j))
  (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ) {H : KernelMap p k}

/-- The actual raw kernel is a continuous linear function of its
multilinear coefficient map, with values in the observation L² space.
The finite coordinate expansion proves this even for unbounded features. -/
def rawKernelOperator : KernelMap p k →L[ℝ] Lp ℝ 2 μ :=
  ∑ σ : Fin k → Fin p,
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Fin p → ℝ) ℝ
      (fun i => Pi.single (σ i) 1)).smulRight
      ((LiftL2.coordinate_monomial_memLp_two e σ hind hmeas hL2).toLp
        (fun ω => ∏ i, X (e i) ω (σ i)))

/-- This operator is precisely the real raw kernel, modulo almost-everywhere equality. -/
theorem raw_kernel_operator_eq_toLp :
    rawKernelOperator e hind hmeas hL2 H =
      (LiftL2.multilinear_kernel_memLp_two H.toMultilinearMap e hind hmeas hL2).toLp
        (fun ω => H (fun i => X (e i) ω)) := by
  classical
  simp [rawKernelOperator]
  apply Lp.ext
  have hterms : ∀ᵐ ω ∂μ, ∀ σ : Fin k → Fin p,
      (H (fun i => Pi.single (σ i) 1) •
        ((LiftL2.coordinate_monomial_memLp_two e σ hind hmeas hL2).toLp
          (fun ω => ∏ i, X (e i) ω (σ i)))) ω =
        H (fun i => Pi.single (σ i) 1) * ∏ i, X (e i) ω (σ i) := by
    apply Filter.eventually_all.mpr
    intro σ
    filter_upwards [Lp.coeFn_smul (H (fun i => Pi.single (σ i) 1))
      ((LiftL2.coordinate_monomial_memLp_two e σ hind hmeas hL2).toLp
        (fun ω => ∏ i, X (e i) ω (σ i))),
      (LiftL2.coordinate_monomial_memLp_two e σ hind hmeas hL2).coeFn_toLp] with ω hs hp
    simp [*]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun σ : Fin k → Fin p => H (fun i => Pi.single (σ i) 1) •
        ((LiftL2.coordinate_monomial_memLp_two e σ hind hmeas hL2).toLp
          (fun ω => ∏ i, X (e i) ω (σ i)))), hterms,
    (LiftL2.multilinear_kernel_memLp_two H.toMultilinearMap e hind hmeas hL2).coeFn_toLp]
    with ω hs ht hH
  change ((LiftL2.multilinear_kernel_memLp_two H.toMultilinearMap e hind hmeas hL2).toLp
    (fun ω => H (fun i => X (e i) ω))) ω = H (fun i => X (e i) ω) at hH
  rw [hs, hH]
  exact Eq.trans (Finset.sum_congr rfl (fun σ _ => ht σ)) (LiftL2.multilinear_coordinate_expansion
    H.toMultilinearMap _).symm

/-- The genuine raw-kernel energy equals the operator's squared Hilbert norm. -/
theorem raw_kernel_operator_norm_sq :
    ‖rawKernelOperator e hind hmeas hL2 H‖ ^ 2 =
      ∫ ω, H (fun i => X (e i) ω) ^ 2 ∂μ := by
  rw [raw_kernel_operator_eq_toLp]
  exact LocalizationL2.toLp_norm_sq_eq_integral_sq

end

section
variable {n p R k : ℕ} {X : Fin n → Ω → Fin p → ℝ} {ν : W → ℝ} {H : W → KernelMap p k}
  (hH : Integrable (fun w => ν w • H w) M) (ω : Ω)
include hH

/-- A weighted factorial-lift term is integrable in its coefficient field. -/
theorem weighted_kernel_statistic_integrable :
    Integrable (fun w => ν w * LiftL2.kernelStatistic (H w) X ω) M := by
  classical
  let d := (((k.factorial : ℝ) * (n.descFactorial k : ℝ))⁻¹)
  have hi (e : Fin k ↪ Fin n) : Integrable (fun w => ν w * H w (fun i => X (e i) ω)) M := by
    simpa only [ContinuousMultilinearMap.apply_apply, ContinuousMultilinearMap.smul_apply, smul_eq_mul] using
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Fin p → ℝ) ℝ
        (fun i => X (e i) ω)).integrable_comp hH
  convert integrable_finsetSum Finset.univ (fun e _ => (hi e).const_mul d) using 1
  funext w
  simp only [LiftL2.kernelStatistic, LiftL2.kernelSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  dsimp [d]
  ring

/-- Actual spatial integration commutes with finite factorial averaging. -/
theorem kernel_statistic_integral_commute :
    (∫ w, ν w * LiftL2.kernelStatistic (H w) X ω ∂M) =
      LiftL2.kernelStatistic (∫ w, ν w • H w ∂M) X ω := by
  classical
  let d := (((k.factorial : ℝ) * (n.descFactorial k : ℝ))⁻¹)
  have heval (v : Fin k → Fin p → ℝ) :
      (∫ w, ν w • H w ∂M) v = ∫ w, ν w * H w v ∂M := by
    rw [ContinuousMultilinearMap.integral_apply hH]
    rfl
  have halg : (fun w => ν w * LiftL2.kernelStatistic (H w) X ω) =
      (fun w => d * ∑ e : Fin k ↪ Fin n, ν w * H w (fun i => X (e i) ω)) := by
    funext w
    simp only [LiftL2.kernelStatistic, LiftL2.kernelSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    dsimp [d]
    ring
  rw [halg, integral_const_mul, integral_finsetSum _ (fun e _ => by
      simpa only [ContinuousMultilinearMap.apply_apply, ContinuousMultilinearMap.smul_apply, smul_eq_mul] using
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Fin p → ℝ) ℝ
          (fun i => X (e i) ω)).integrable_comp hH)]
  change d * ∑ e : Fin k ↪ Fin n, (∫ w, ν w * H w (fun i => X (e i) ω) ∂M) =
    d * ∑ e : Fin k ↪ Fin n, (∫ w, ν w • H w ∂M) (fun i => X (e i) ω)
  simp_rw [heval]

omit hH in
/-- Spatial integration commutes with the entire centered Taylor lift. -/
theorem centered_expansion_integral_commute
    {H : W → (r : Fin R) → KernelMap p (r.val + 1)}
    (hH : ∀ r, Integrable (fun w => ν w • H w r) M) {ω : Ω} :
    (∫ w, ν w * LiftL2.centeredKernelExpansion 0 (H w) X ω ∂M) =
      LiftL2.centeredKernelExpansion 0 (fun r => ∫ w, ν w • H w r ∂M) X ω := by
  simp only [LiftL2.centeredKernelExpansion, zero_add, Finset.mul_sum]
  rw [integral_finsetSum _ (fun r _ => weighted_kernel_statistic_integrable (hH r) ω)]
  exact Finset.sum_congr rfl (fun r _ => kernel_statistic_integral_commute (hH r) ω)

/-- Symmetry of the genuine multilinear fields is preserved by integration. -/
theorem integrated_kernel_symmetric
    (hsym : ∀ w (σ : Equiv.Perm (Fin k)) v,
      H w (fun i => v (σ i)) = H w v)
    (σ : Equiv.Perm (Fin k)) (v : Fin k → Fin p → ℝ) :
    (∫ w, ν w • H w ∂M) (fun i => v (σ i)) = (∫ w, ν w • H w ∂M) v := by
  rw [ContinuousMultilinearMap.integral_apply hH,
    ContinuousMultilinearMap.integral_apply hH]
  simp [*]

end

section
variable {n p R : ℕ} {H : W → (r : Fin R) → KernelMap p (r.val + 1)} {ν : W → ℝ}
  (hH : ∀ r, Integrable (fun w => ν w • H w r) M)
  (hsym : ∀ w r (σ : Equiv.Perm (Fin (r.val + 1))) v,
      H w r (fun i => v (σ i)) = H w r v) (X : Fin n → Ω → Fin p → ℝ) {m : Fin p → ℝ}
  (hR : R ≤ n) (hind : iIndepFun X μ) (hmeas : ∀ j, Measurable (X j))
  (hid : ∀ i j, IdentDistrib (X i) (X j) μ μ) (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ)
  (hmean : ∀ j a, ∫ ω, X j ω a ∂μ = m a)
include hH hind hmeas hid hL2 hmean in
/-- Actual coefficient integration yields a square-integrable centered
random variable; centering and integrability are proved from the input L²
observations, rather than required as covariance hypotheses. -/
theorem integrated_centered_lift_moment_facts :
    MemLp (fun ω => ∫ w, ν w * LiftL2.centeredKernelExpansion 0 (H w)
        (fun j ω => X j ω - m) ω ∂M) 2 μ ∧
      (∫ ω, ∫ w, ν w * LiftL2.centeredKernelExpansion 0 (H w)
        (fun j ω => X j ω - m) ω ∂M ∂μ) = 0 := by
  have heq : (fun ω => ∫ w,
      ν w * LiftL2.centeredKernelExpansion 0 (H w) (fun j ω => X j ω - m) ω ∂M) =
      LiftL2.centeredKernelExpansion 0 (fun r => ∫ w, ν w • H w r ∂M)
        (fun j ω => X j ω - m) := by
    funext ω
    exact centered_expansion_integral_commute hH
  rw [heq]
  obtain ⟨hi, hm, _, hlp, hzero⟩ := LiftL2.centerObservations_l2
    hind hmeas hid hL2 hmean
  exact ⟨LiftL2.centeredKernelExpansion_memLp_two hi hm hlp,
    LiftL2.centeredKernelExpansion_expectation hi hm hlp hzero⟩

/-- The factorial variance series and the centering contraction apply to an
arbitrary symmetric Taylor coefficient collection, including one obtained by
spatial integration. The right side consists of actual uncentered kernels. -/
theorem centered_expansion_variance_le_raw_power
    {H : (r : Fin R) → KernelMap p (r.val + 1)}
    (hsym : ∀ r (σ : Equiv.Perm (Fin (r.val + 1))) v,
      H r (fun i => v (σ i)) = H r v)
    {X : Fin n → Ω → Fin p → ℝ} {m : Fin p → ℝ} (hR : R ≤ n)
    (hind : iIndepFun X μ) (hmeas : ∀ j, Measurable (X j))
    (hid : ∀ i j, IdentDistrib (X i) (X j) μ μ)
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ)
    (hmean : ∀ j a, ∫ ω, X j ω a ∂μ = m a)
    {Λ : ℝ} (hΛ : 0 < Λ) (hΛn : Λ ≤ (n : ℝ) - R + 1) :
    variance (LiftL2.centeredKernelExpansion 0 H (fun j ω => X j ω - m)) μ ≤
      ∑ r : Fin R, (((r.val + 1).factorial : ℝ) * Λ ^ (r.val + 1))⁻¹ *
        ∫ ω, H r (fun i => X
          (Fin.castLEEmb ((Nat.succ_le_of_lt r.isLt).trans hR) i) ω) ^ 2 ∂μ := by
  obtain ⟨hi, hm, hid', hlp, hzero⟩ := LiftL2.centerObservations_l2
    hind hmeas hid hL2 hmean
  rw [LiftL2.centeredKernelExpansion_variance (H := H) hsym hR hi hm hid' hlp hzero]
  apply Finset.sum_le_sum
  intro r _
  let e := Fin.castLEEmb ((Nat.succ_le_of_lt r.isLt).trans hR)
  have hc := LiftL2.independent_centering_square_le_l2 (H r) (fun i => hmeas (e i)) (hind.precomp e.injective)
    (fun i j => hid (e i) (e j)) (fun i a => hL2 (e i) a)
    (fun i a => hmean (e i) a)
  have hb := LiftL2.descFactorial_lower_bound hR (Nat.succ_le_of_lt r.isLt) hΛ.le hΛn
  gcongr

include hH hsym hind hmeas hid hL2 hmean

end

/-- U6's second spatial inequality for actual raw kernels. Distinct spatial
blocks are checked before centering; their L² orthogonality is proved from
disjoint raw support. This gains the block mass, without bounding responses. -/
theorem integrated_centered_lift_variance_localized [IsFiniteMeasure M] {n p R q : ℕ}
    (H : W → (r : Fin R) → KernelMap p (r.val + 1))
    (ν : W → ℝ) (hν : MemLp ν 2 M)
    (hH : ∀ r, Integrable (fun w => ν w • H w r) M)
    (hHmeas : ∀ r, AEStronglyMeasurable (fun w => H w r) M)
    (hsym : ∀ w r (σ : Equiv.Perm (Fin (r.val + 1))) v,
      H w r (fun i => v (σ i)) = H w r v)
    (X : Fin n → Ω → Fin p → ℝ) (m : Fin p → ℝ) (hR : R ≤ n)
    (hind : iIndepFun X μ) (hmeas : ∀ j, Measurable (X j))
    (hid : ∀ i j, IdentDistrib (X i) (X j) μ μ)
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ)
    (hmean : ∀ j a, ∫ ω, X j ω a ∂μ = m a)
    (Λ : ℝ) (hΛ : 0 < Λ) (hΛn : Λ ≤ (n : ℝ) - R + 1)
    (b : W → Fin q) (hb : Measurable b)
    (C : Fin R → ℝ) (hC : ∀ r, 0 ≤ C r)
    (hbound : ∀ r, ∀ᵐ w ∂M,
      ‖rawKernelOperator (Fin.castLEEmb ((Nat.succ_le_of_lt r.isLt).trans hR)) hind hmeas hL2 (H w r)‖ ≤ C r)
    (hdisjoint : ∀ r w v, b w ≠ b v → ∀ᵐ ω ∂μ,
      H w r (fun i => X (Fin.castLEEmb ((Nat.succ_le_of_lt r.isLt).trans hR) i) ω) *
      H v r (fun i => X (Fin.castLEEmb ((Nat.succ_le_of_lt r.isLt).trans hR) i) ω) = 0)
    (L : ℝ) (hL : ∀ c, M.real {w | b w = c} ≤ L) :
    variance (fun ω => ∫ w,
      ν w * LiftL2.centeredKernelExpansion 0 (H w) (fun j ω => X j ω - m) ω ∂M) μ ≤
      L * ∫ w, ν w ^ 2 * ∑ r : Fin R,
        (((r.val + 1).factorial : ℝ) * Λ ^ (r.val + 1))⁻¹ *
          ∫ ω, H w r (fun i => X
            (Fin.castLEEmb ((Nat.succ_le_of_lt r.isLt).trans hR) i) ω) ^ 2 ∂μ ∂M := by
  let e (r : Fin R) := Fin.castLEEmb ((Nat.succ_le_of_lt r.isLt).trans hR)
  let K (r : Fin R) (w : W) := rawKernelOperator (e r) hind hmeas hL2 (H w r)
  let δ (r : Fin R) := (((r.val + 1).factorial : ℝ) * Λ ^ (r.val + 1))⁻¹
  have hKmeas (r : Fin R) :=
    (rawKernelOperator (e r) hind hmeas hL2).continuous.comp_aestronglyMeasurable (hHmeas r)
  have horth (r : Fin R) (w v : W) (h : b w ≠ b v) :
      ⟪rawKernelOperator (e r) hind hmeas hL2 (H w r),
        rawKernelOperator (e r) hind hmeas hL2 (H v r)⟫ = 0 := by
    rw [raw_kernel_operator_eq_toLp, raw_kernel_operator_eq_toLp]
    exact LocalizationL2.toLp_inner_eq_zero_of_disjoint (hdisjoint r w v h)
  have hfirst :
      variance (fun ω => ∫ w,
        ν w * LiftL2.centeredKernelExpansion 0 (H w) (fun j ω => X j ω - m) ω ∂M) μ ≤
        ∑ r : Fin R, (((r.val + 1).factorial : ℝ) * Λ ^ (r.val + 1))⁻¹ *
          ∫ ω, (∫ w, ν w • H w r ∂M)
            (fun i => X (Fin.castLEEmb ((Nat.succ_le_of_lt r.isLt).trans hR) i) ω) ^ 2 ∂μ := by
    have heq : (fun ω => ∫ w,
        ν w * LiftL2.centeredKernelExpansion 0 (H w) (fun j ω => X j ω - m) ω ∂M) =
        LiftL2.centeredKernelExpansion 0 (fun r => ∫ w, ν w • H w r ∂M)
          (fun j ω => X j ω - m) := by
      funext ω
      exact centered_expansion_integral_commute hH
    rw [heq]
    exact centered_expansion_variance_le_raw_power
      (fun r => integrated_kernel_symmetric (hH r)
        (fun w => hsym w r)) hR hind hmeas hid hL2 hmean hΛ hΛn
  have heq (r : Fin R) :
      (∫ ω, (∫ w, ν w • H w r ∂M) (fun i => X (e r i) ω) ^ 2 ∂μ) =
        ‖∫ w, ν w • K r w ∂M‖ ^ 2 := by
    rw [← raw_kernel_operator_norm_sq (e r) hind hmeas hL2,
      (show rawKernelOperator (e r) hind hmeas hL2 (∫ w, ν w • (fun w => H w r) w ∂M) =
        ∫ w, ν w • rawKernelOperator (e r) hind hmeas hL2 ((fun w => H w r) w) ∂M by
        rw [← (rawKernelOperator (e r) hind hmeas hL2).integral_comp_comm (hH r)]
        simp)]
  have hfirst' : variance (fun ω => ∫ w,
      ν w * LiftL2.centeredKernelExpansion 0 (H w) (fun j ω => X j ω - m) ω ∂M) μ ≤
      ∑ r : Fin R, δ r * ‖∫ w, ν w • K r w ∂M‖ ^ 2 := by
    apply hfirst.trans
    apply le_of_eq
    apply Finset.sum_congr rfl
    solve_by_elim
  apply hfirst'.trans
  convert LocalizationL2.weighted_kernel_series_localization_bound hb hν hKmeas hC hbound horth δ (fun r => by positivity) hL using 1
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun w => by
    change ν w ^ 2 * ∑ r : Fin R,
      δ r * (∫ ω, H w r (fun i => X (e r i) ω) ^ 2 ∂μ) =
        ν w ^ 2 * ∑ r : Fin R, δ r * ‖K r w‖ ^ 2
    apply congrArg (fun t => ν w ^ 2 * t)
    apply Finset.sum_congr rfl
    intro r _
    exact congrArg (fun t => δ r * t)
      (raw_kernel_operator_norm_sq (e r) hind hmeas hL2).symm)

end NearlyMinimax.FieldLiftCovariance
end

section
/-! Actual finite global coordinates for local polynomial pilots. These are
functions of the original observation, with no bounded-response model. -/

namespace NearlyMinimax

abbrev PilotBasisIndex (q d ℓ : ℕ) := (Fin q × PolynomialBox d ℓ) × Bool

section
variable {q d ℓ : ℕ} (cell : Covariate d → Fin q) (hc : Measurable cell)
  (a : PilotBasisIndex q d ℓ) (z : Observation d) (γ : PolynomialBox d ℓ)
  (x : Covariate d)

def pilotGlobalMonomial : ℝ :=
  ∏ i, (x i) ^ (γ i).val

theorem pilotGlobalMonomial_abs_le_one
    (hx : x ∈ unitCube d) : |pilotGlobalMonomial γ x| ≤ 1 := by
  unfold pilotGlobalMonomial
  rw [Finset.abs_prod]
  simp only [abs_pow]
  have hcoord (i : Fin d) : |x i| ≤ 1 := by
    rw [abs_of_nonneg (hx i).1]
    exact (hx i).2
  apply LE.le.trans_eq (Finset.prod_le_prod₀ (fun i _ => pow_nonneg (abs_nonneg _) _)
    (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hcoord i) _))
  simp

/-- A fixed global coordinate: a cell indicator times a monomial, optionally
multiplied by the observed response. Local anchored features are linear
combinations of this finite basis. -/
def pilotBasisFeature : ℝ :=
  if cell z.1 = a.1.1 then pilotGlobalMonomial a.1.2 z.1 * (if a.2 then z.2 else 1) else 0

include hc in
theorem pilotBasisFeature_measurable :
    Measurable (pilotBasisFeature cell a) := by
  unfold pilotBasisFeature
  apply Measurable.ite
  · exact measurableSet_eq_fun (hc.comp measurable_fst) measurable_const
  · exact ((show Continuous (pilotGlobalMonomial a.1.2) from continuous_finset_prod Finset.univ (fun i _ =>
  (continuous_apply i).pow _)).measurable.comp measurable_fst).mul
      (by cases a.2 <;> first | exact measurable_const | exact measurable_snd)
  fun_prop

end

variable {q d ℓ : ℕ} {C : ModelConstants d} {θ : RegressionParameter d}
  (hθ : Admissible C θ) (cell : Covariate d → Fin q)
include hθ

/-- The actual covariate marginal proves cube membership for observations. -/
theorem observationLaw_cube_ae :
    ∀ᵐ z ∂observationLaw θ, z.1 ∈ unitCube d :=
  (observationLaw_fst_measurePreserving hθ).quasiMeasurePreserving.ae
    (designLaw_cube_ae θ)

/-- Every global pilot coordinate is genuinely L² under the original model. -/
theorem pilotBasisFeature_memLp_two
    (hc : Measurable cell) {a : PilotBasisIndex q d ℓ} :
    MemLp (pilotBasisFeature cell a) 2 (observationLaw θ) := by
  let := observationLaw_isProbability C θ hθ
  have hbase :=
    (memLp_const (1 : ℝ)).add (by
        simpa only [Real.norm_eq_abs] using (observationLaw_response_memLp_two hθ).norm)
  apply hbase.mono' (pilotBasisFeature_measurable cell hc a).aestronglyMeasurable
  filter_upwards [observationLaw_cube_ae hθ] with z hz
  rw [Real.norm_eq_abs]
  have pilotBasisFeature_abs_bound :
      |pilotBasisFeature cell a z| ≤
        (Prod.fst ⁻¹' {x | cell x = a.1.1}).indicator
          (fun z : Observation d => 1 + |z.2|) z := by
    have hmono := pilotGlobalMonomial_abs_le_one a.1.2 z.1 hz
    by_cases h : cell z.1 = a.1.1
    · rw [pilotBasisFeature, if_pos h, abs_mul]
      simp only [mem_preimage, mem_setOf_eq, h, indicator_of_mem]
      cases a.2
      · simpa using hmono.trans (le_add_of_nonneg_right (abs_nonneg z.2))
      · simp only [Bool.true_eq_false, ↓reduceIte]
        exact (mul_le_mul_of_nonneg_right hmono (abs_nonneg z.2)).trans (by linarith)
    · simp [pilotBasisFeature, h]
  apply pilotBasisFeature_abs_bound.trans
  by_cases h : cell z.1 = a.1.1 <;> simp [h] <;> positivity

/-- Coordinate indexing compatible with the paper's finite-dimensional
polynomial lift; this is an exact reindexing of the global basis. -/
def pilotRawVector (z : Observation d) :
    Fin (Fintype.card (PilotBasisIndex q d ℓ)) → ℝ :=
  fun a => pilotBasisFeature cell ((Fintype.equivFin (PilotBasisIndex q d ℓ)).symm a) z

end NearlyMinimax
end

section
/-! The manuscript's actual raw current-cell pilot coordinates and their
original-law second-moment budget, allowing unbounded responses. -/

namespace NearlyMinimax

section
variable (d j : ℕ)

abbrev LocalPilotIndex (ℓ : ℕ) :=
  Sum (AnchoredIndex d ℓ × AnchoredIndex d ℓ) (Sum (AnchoredIndex d ℓ) (AnchoredIndex d ℓ))

def dyadicPilotScale : ℝ := ((2 : ℝ) ^ j) ^ d

theorem dyadicPilotScale_pos : 0 < dyadicPilotScale d j := by
  unfold dyadicPilotScale
  positivity

end

section
variable {d ℓ : ℕ} (j : ℕ) (x : Covariate d)

def dyadicPilotCell : Set (Covariate d) :=
  {z | regularGridCell (by positivity) z =
    regularGridCell (k := (2 : ℕ) ^ j) (by positivity) x}

theorem dyadicPilotCell_measurable :
    MeasurableSet (dyadicPilotCell j x) :=
  measurableSet_eq_fun (regular_grid_cell_measurable _) measurable_const

theorem dyadicAnchoredFeature_measurable
    (γ : AnchoredIndex d ℓ) : Measurable (fun z => dyadicAnchoredFeature j x z γ) := ((anchoredMonomial_continuous γ).comp (continuous_pi (fun i =>
    continuous_const.mul ((continuous_apply i).sub continuous_const)))).measurable

/-- Current-cell normalization bounds the exact anchored monomials, including
the assigned right cube boundary. -/
theorem dyadicAnchoredFeature_abs_le_one {z : Covariate d}
    (hx : x ∈ unitCube d) (hz : z ∈ unitCube d) (hc : z ∈ dyadicPilotCell j x)
    (γ : AnchoredIndex d ℓ) : |dyadicAnchoredFeature j x z γ| ≤ 1 := by
  apply anchoredMonomial_abs_le_one
  intro i
  have hr := regular_grid_same_cell_radius hz hx hc i
  have hk : 0 < (2 : ℝ) ^ j := by positivity
  have he : (((2 : ℕ) ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by simp
  rw [he] at hr
  rw [abs_mul, abs_of_pos hk]
  exact (mul_le_mul_of_nonneg_left hr hk.le).trans_eq (by field_simp)

end

variable {d ℓ : ℕ} (C : ModelConstants d) {θ : RegressionParameter d}
  (hθ : Admissible C θ) (j : ℕ) (x : Covariate d) (a : LocalPilotIndex d ℓ)
  (z : Observation d) (hx : x ∈ unitCube d) (hz : z.1 ∈ unitCube d)

def dyadicPilotScalar : ℝ :=
  match a with
  | Sum.inl (γ, δ) => dyadicAnchoredFeature j x z.1 γ * dyadicAnchoredFeature j x z.1 δ
  | Sum.inr (Sum.inl γ) => z.2 * dyadicAnchoredFeature j x z.1 γ
  | Sum.inr (Sum.inr γ) => dyadicAnchoredFeature j x z.1 γ

/-- The actual raw coordinates: normalized Gram, response vector, and
constant-response vector. Their mean is taken under the original law. -/
def dyadicPilotFeature : ℝ :=
  dyadicPilotScale d j * (Prod.fst ⁻¹' dyadicPilotCell j x).indicator
    (dyadicPilotScalar j x a) z

theorem dyadicPilotScalar_measurable : Measurable (dyadicPilotScalar j x a) := by
  cases a with
  | inl a =>
    exact ((dyadicAnchoredFeature_measurable j x a.1).comp measurable_fst).mul
      ((dyadicAnchoredFeature_measurable j x a.2).comp measurable_fst)
  | inr a =>
    cases a with
    | inl γ =>
      exact measurable_snd.mul
        ((dyadicAnchoredFeature_measurable j x γ).comp measurable_fst)
    | inr γ => exact (dyadicAnchoredFeature_measurable j x γ).comp measurable_fst

theorem dyadicPilotFeature_measurable : Measurable (dyadicPilotFeature j x a) :=
  measurable_const.mul ((dyadicPilotScalar_measurable j x a).indicator
    (measurable_fst (dyadicPilotCell_measurable j x)))

include hx hz

/-- Exact geometric support and the paper's raw feature envelope. -/
theorem dyadicPilotFeature_abs_bound :
    |dyadicPilotFeature j x a z| ≤ dyadicPilotScale d j *
      (Prod.fst ⁻¹' dyadicPilotCell j x).indicator
        (fun z : Observation d => 1 + |z.2|) z := by
  by_cases hc : z.1 ∈ dyadicPilotCell j x
  · have hc' : z ∈ Prod.fst ⁻¹' dyadicPilotCell j x := hc
    simp only [dyadicPilotFeature, indicator_of_mem hc', abs_mul,
      abs_of_pos (dyadicPilotScale_pos d j)]
    refine mul_le_mul_of_nonneg_left ?_
      (dyadicPilotScale_pos d j).le
    have hb := dyadicAnchoredFeature_abs_le_one (ℓ := ℓ) j x hx hz hc
    cases a with
    | inl a =>
      change |dyadicAnchoredFeature j x z.1 a.1 * dyadicAnchoredFeature j x z.1 a.2| ≤ _
      rw [abs_mul]
      apply (mul_le_mul (hb a.1) (hb a.2) (abs_nonneg _) (by norm_num)).trans
      simp
    | inr a =>
      cases a with
      | inl γ =>
        change |z.2 * dyadicAnchoredFeature j x z.1 γ| ≤ _
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (hb γ) (abs_nonneg z.2)).trans (by linarith)
      | inr γ => exact (hb γ).trans (le_add_of_nonneg_right (abs_nonneg z.2))
  · simp [dyadicPilotFeature, hc]

omit hz
include hθ

theorem dyadicPilotFeature_memLp_two
    (a : LocalPilotIndex d ℓ) :
    MemLp (dyadicPilotFeature j x a) 2 (observationLaw θ) := by
  let := observationLaw_isProbability C θ hθ
  have hd : MemLp (fun z : Observation d => dyadicPilotScale d j * (1 + |z.2|))
      2 (observationLaw θ) := ((memLp_const (1 : ℝ)).add (by
          simpa only [Real.norm_eq_abs] using (observationLaw_response_memLp_two hθ).norm)).const_mul _
  apply hd.mono' (dyadicPilotFeature_measurable j x a).aestronglyMeasurable
  filter_upwards [observationLaw_cube_ae hθ] with z hz
  rw [Real.norm_eq_abs]
  apply (dyadicPilotFeature_abs_bound j x a z hx hz).trans
  by_cases hc : z.1 ∈ dyadicPilotCell j x <;> simp [hc]
  exact mul_nonneg (dyadicPilotScale_pos d j).le (by positivity)

def dyadicPilotMomentConstant : ℝ :=
  (2 * (1 + responseSecondBound C)) * C.densityUpper

omit hθ hx in
theorem dyadicPilotMomentConstant_pos :
    0 < dyadicPilotMomentConstant C := by
  have hden := C.one_lt_densityUpper
  have hresp := responseSecondBound_pos C
  unfold dyadicPilotMomentConstant
  positivity

/-- The order-independent raw coordinate budget `C_g K_j` follows from
the actual cell volume, design density cap, and conditional error moment. -/
theorem dyadicPilotFeature_second_le
    {a : LocalPilotIndex d ℓ} :
    (∫ z, dyadicPilotFeature j x a z ^ 2 ∂observationLaw θ) ≤
      dyadicPilotMomentConstant C * dyadicPilotScale d j := by
  let := observationLaw_isProbability C θ hθ
  have hy : MemLp (fun z : Observation d => |z.2|) 2 (observationLaw θ) := by
    simpa only [Real.norm_eq_abs] using (observationLaw_response_memLp_two hθ).norm
  have hfirst : (∫ z, dyadicPilotFeature j x a z ^ 2 ∂observationLaw θ) ≤
      dyadicPilotScale d j ^ 2 *
        ((2 * (1 + responseSecondBound C)) * (designLaw θ).real (dyadicPilotCell j x)) := by
    apply (integral_mono_ae (dyadicPilotFeature_memLp_two C hθ j x hx a).integrable_sq
      ((((memLp_const (1 : ℝ)).add hy).integrable_sq.indicator
        (measurable_fst (dyadicPilotCell_measurable j x))).const_mul _) ?_).trans
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (observationLaw_localized_response_energy_le hθ
        (dyadicPilotCell_measurable j x)) (sq_nonneg _)
    · filter_upwards [observationLaw_cube_ae hθ] with z hz
      have hb := dyadicPilotFeature_abs_bound j x a z hx hz
      by_cases hc : z.1 ∈ dyadicPilotCell j x
      · have hc' : z ∈ Prod.fst ⁻¹' dyadicPilotCell j x := hc
        simp only [indicator_of_mem hc'] at hb ⊢
        change dyadicPilotFeature j x a z ^ 2 ≤ dyadicPilotScale d j ^ 2 * (1 + |z.2|) ^ 2
        simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hb 2
      · simp [dyadicPilotFeature, hc]
  have hmass : (designLaw θ).real (dyadicPilotCell j x) ≤ C.densityUpper / dyadicPilotScale d j := by
    convert regularGridProbability_cap hθ (by positivity)
      (regularGridCell (k := (2 : ℕ) ^ j) (by positivity) x) using 1 <;>
      simp only [dyadicPilotCell, regularGridProbability, Set.preimage, Set.mem_singleton_iff,
        dyadicPilotScale, Nat.cast_pow, Nat.cast_ofNat]
  apply hfirst.trans
  have hfactor : 0 ≤ dyadicPilotScale d j ^ 2 * (2 * (1 + responseSecondBound C)) := by
    have := responseSecondBound_pos C
    positivity
  have hm := mul_le_mul_of_nonneg_left hmass hfactor
  have heq : dyadicPilotScale d j ^ 2 * (2 * (1 + responseSecondBound C)) *
      (C.densityUpper / dyadicPilotScale d j) =
      dyadicPilotMomentConstant C * dyadicPilotScale d j := by
    unfold dyadicPilotMomentConstant
    field_simp [ne_of_gt (dyadicPilotScale_pos d j)] <;> ring
  linarith

variable (θ)

def dyadicPilotPopulation :
    LocalPilotIndex d ℓ → ℝ := fun a => ∫ z, dyadicPilotFeature j x a z ∂observationLaw θ

end NearlyMinimax
end

section
/-! Exact linear-coordinate representation of the actual local raw pilot
using one fixed finite global feature vector for all anchors at a level. -/

open MvPolynomial

namespace NearlyMinimax

section
variable {q d ℓ : ℕ} {cell : Covariate d → Fin q} (c : Fin q) (P : MvPolynomial (Fin d) ℝ)
  (hP : P.totalDegree ≤ ℓ) (response : Bool)

def pilotPolynomialLinear : (Fin (Fintype.card (PilotBasisIndex q d ℓ)) → ℝ) →L[ℝ] ℝ :=
  ∑ β : PolynomialBox d ℓ, P.coeff (polynomialBoxExponent β) •
    ContinuousLinearMap.proj ((Fintype.equivFin (PilotBasisIndex q d ℓ)) ((c, β), response))

include hP

/-- A polynomial with a design-cell indicator and an optional response factor
is exactly a continuous linear function of the finite global coordinates. -/
theorem pilotPolynomialLinear_raw_apply
    (z : Observation d) :
    pilotPolynomialLinear (ℓ := ℓ) c P response (pilotRawVector cell z) =
      if cell z.1 = c then eval z.1 P * (if response then z.2 else 1) else 0 := by
  classical
  simp only [pilotPolynomialLinear, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, pilotRawVector, Equiv.symm_apply_apply, smul_eq_mul,
    pilotBasisFeature]
  by_cases h : cell z.1 = c
  · simp only [h, ite_true, ← mul_assoc, ← Finset.sum_mul]
    rw [polynomial_box_evaluation hP]
    rfl
  simp [*]

end

abbrev DyadicPilotLabelIndex (d j : ℕ) := Fin d → Fin ((2 : ℕ) ^ j)

variable {d ℓ : ℕ} (j : ℕ) (x : Covariate d) (a : LocalPilotIndex d ℓ)

def dyadicPilotLabel :
    Fin (Fintype.card (DyadicPilotLabelIndex d j)) :=
  Fintype.equivFin (DyadicPilotLabelIndex d j)
    (regularGridCell (by positivity) x)

theorem dyadicPilotLabel_measurable :
    Measurable (dyadicPilotLabel (d := d) j) :=
  (measurable_of_countable _).comp (regular_grid_cell_measurable _)

theorem dyadicPilotLabel_eq_iff (z : Covariate d) :
    dyadicPilotLabel j z = dyadicPilotLabel j x ↔ z ∈ dyadicPilotCell j x :=
  (Fintype.equivFin (DyadicPilotLabelIndex d j)).injective.eq_iff

def dyadicPilotPolynomial : MvPolynomial (Fin d) ℝ :=
  match a with
  | Sum.inl (γ, δ) => dyadicFeaturePolynomial j x γ * dyadicFeaturePolynomial j x δ
  | Sum.inr (Sum.inl γ) => dyadicFeaturePolynomial j x γ
  | Sum.inr (Sum.inr γ) => dyadicFeaturePolynomial j x γ

def dyadicPilotResponse : Bool :=
  match a with
  | Sum.inl _ => false
  | Sum.inr (Sum.inl _) => true
  | Sum.inr (Sum.inr _) => false

def dyadicPilotCoordinate :
    (Fin (Fintype.card (PilotBasisIndex (Fintype.card (DyadicPilotLabelIndex d j)) d (2 * ℓ))) → ℝ) →L[ℝ] ℝ :=
  dyadicPilotScale d j • pilotPolynomialLinear (dyadicPilotLabel j x)
    (dyadicPilotPolynomial j x a) (dyadicPilotResponse a)

/-- The exact raw current-cell feature is represented for every anchor and
observation by the same global feature vector. No moment equality is assumed. -/
theorem dyadicPilotCoordinate_raw_apply
    (z : Observation d) :
    dyadicPilotCoordinate j x a (pilotRawVector (dyadicPilotLabel j) z) =
      dyadicPilotFeature j x a z := by
  rw [dyadicPilotCoordinate, ContinuousLinearMap.smul_apply,
    pilotPolynomialLinear_raw_apply _ _ (by
        cases a with
        | inl a =>
          exact (MvPolynomial.totalDegree_mul _ _).trans
            ((Nat.add_le_add (dyadicFeaturePolynomial_degree j x a.1)
              (dyadicFeaturePolynomial_degree j x a.2)).trans_eq (by omega))
        | inr a =>
          cases a <;> exact (dyadicFeaturePolynomial_degree j x _).trans (by omega))]
  have dyadicPilotPolynomial_scalar :
      eval z.1 (dyadicPilotPolynomial j x a) * (if dyadicPilotResponse a then z.2 else 1) =
        dyadicPilotScalar j x a z := by
    cases a with
    | inl a => simp [dyadicPilotPolynomial, dyadicPilotResponse, dyadicPilotScalar,
        dyadicFeaturePolynomial_eval]
    | inr a =>
      cases a <;> simp [dyadicPilotPolynomial, dyadicPilotResponse, dyadicPilotScalar,
        dyadicFeaturePolynomial_eval, mul_comm]
  simp only [smul_eq_mul, dyadicPilotLabel_eq_iff, dyadicPilotPolynomial_scalar,
    dyadicPilotFeature]
  by_cases h : z.1 ∈ dyadicPilotCell j x
  · have he := (dyadicPilotLabel_eq_iff j x z.1).mpr h
    simp [*]
  · have he : dyadicPilotLabel j z.1 ≠ dyadicPilotLabel j x :=
      fun he => h ((dyadicPilotLabel_eq_iff j x z.1).mp he)
    simp [*]

end NearlyMinimax
end
