module

public import RequestProject.PhysicalDrivenRowsReconstruction
public import RequestProject.LocalConformalVekuaConormalBridge
public import RequestProject.NeumannResonanceDimension
public import RequestProject.LocalConformalHardySubspace
public import RequestProject.PhysicalDrivenHardyRegularity
public import RequestProject.PhysicalDrivenKernelConormal
public import RequestProject.PeriodicFourierDerivative
public import RequestProject.LocalConformalBoundaryLipschitz
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate

local instance vekuaTransportTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private def volterraVekuaTraceRowTerm (γ : ℝ → ℂ) (E : ℂ) (h : ℝ → ℂ) (n j : ℕ) (θ : ℝ) : ℂ :=
  physicalVekuaCoeff E j * (γ θ - γ 0) ^ j * volterraPrimitiveIterate (fun s => conj (deriv γ s)) h (j + n) θ

private def volterraVekuaTraceRow (γ : ℝ → ℂ) (E : ℂ) (h : ℝ → ℂ) (n : ℕ) (θ : ℝ) : ℂ :=
  ∑' j : ℕ, volterraVekuaTraceRowTerm γ E h n j θ

private theorem exists_volterraVekuaTraceRowTerm_majorant
    {γ h : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) (hh : Continuous h) (E : ℂ) :
    ∃ A B r : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ r ∧ ∀ n j θ, θ ∈ Icc 0 (2 * Real.pi) →
      ‖volterraVekuaTraceRowTerm γ E h n j θ‖ ≤ (A * B ^ n / (n.factorial : ℝ)) * (r ^ j / (j.factorial : ℝ)) := by
  have hzero : (0 : ℝ) ∈ Icc 0 (2 * Real.pi) := ⟨le_rfl, Real.two_pi_pos.le⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (Complex.continuous_conj.comp hγ.continuous_deriv_one).continuousOn
  obtain ⟨H, hH⟩ := isCompact_Icc.exists_bound_of_continuousOn hh.continuousOn
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (hγ.continuous.sub continuous_const).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 hzero)
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH 0 hzero)
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 hzero)
  refine ⟨H, M * (2 * Real.pi), ‖E‖ / 4 * R * (M * (2 * Real.pi)), hH0, by positivity, by positivity, fun n j θ hθ => ?_⟩
  have hJ := volterraPrimitiveIterate_bound_uniform (Complex.continuous_conj.comp hγ.continuous_deriv_one) hh
    Real.two_pi_pos.le hM0 hH0 hM hH (j + n) θ hθ
  have hfact : (n.factorial : ℝ) ≤ ((j + n).factorial : ℝ) := by exact_mod_cast Nat.factorial_le (by omega : n ≤ j + n)
  have hcoeff : ‖physicalVekuaCoeff E j‖ = (‖E‖ / 4) ^ j / (j.factorial : ℝ) := by
    simp only [physicalVekuaCoeff, norm_div, norm_pow, norm_neg, Complex.norm_natCast]; norm_num
  simp only [volterraVekuaTraceRowTerm, norm_mul, norm_pow, hcoeff]
  calc _ ≤ ((‖E‖ / 4) ^ j / (j.factorial : ℝ)) * R ^ j * (H * (M * (2 * Real.pi)) ^ (j + n) / ((j + n).factorial : ℝ)) := by
        gcongr
        · exact hR θ hθ
        · exact hJ
    _ ≤ ((‖E‖ / 4) ^ j / (j.factorial : ℝ)) * R ^ j * (H * (M * (2 * Real.pi)) ^ (j + n) / (n.factorial : ℝ)) := by gcongr
    _ = _ := by simp only [pow_add, mul_pow]; ring

private theorem exists_volterraVekuaTraceRow_factorial_bound
    {γ h : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) (hh : Continuous h) (E : ℂ) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧
      (∀ n θ, θ ∈ Icc 0 (2 * Real.pi) → ‖volterraVekuaTraceRow γ E h n θ‖ ≤ C * B ^ n / (n.factorial : ℝ)) ∧
      (∀ n, ContinuousOn (volterraVekuaTraceRow γ E h n) (Icc 0 (2 * Real.pi))) := by
  obtain ⟨H, B, r, hH0, hB, hr, hbd⟩ := exists_volterraVekuaTraceRowTerm_majorant hγ hh E
  let S : ℝ := ∑' j : ℕ, r ^ j / (j.factorial : ℝ)
  have hs : Summable (fun j : ℕ => r ^ j / (j.factorial : ℝ)) := Real.summable_pow_div_factorial r
  have hmaj (n : ℕ) := hs.mul_left (H * B ^ n / (n.factorial : ℝ))
  refine ⟨H * S, B, mul_nonneg hH0 (tsum_nonneg fun _ => by positivity), hB, fun n θ hθ => ?_, fun n => ?_⟩
  · have hn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hbd n j θ hθ) (hmaj n)
    calc _ ≤ ∑' j : ℕ, ‖volterraVekuaTraceRowTerm γ E h n j θ‖ := norm_tsum_le_tsum_norm hn
      _ ≤ ∑' j : ℕ, (H * B ^ n / (n.factorial : ℝ)) * (r ^ j / (j.factorial : ℝ)) :=
          Summable.tsum_le_tsum (fun j => hbd n j θ hθ) hn (hmaj n)
      _ = _ := by rw [tsum_mul_left]; dsimp only [S]; ring
  · refine (HasSumUniformlyOn.of_norm_le_summable (hmaj n) (hbd n)).tendstoUniformlyOn.continuousOn ?_
    refine (Eventually.of_forall fun s : Finset ℕ => continuousOn_finset_sum s fun j _ => ?_).frequently
    exact ((continuous_const.mul ((hγ.continuous.sub continuous_const).pow j)).mul
      (continuous_volterraPrimitiveIterate (Complex.continuous_conj.comp hγ.continuous_deriv_one) hh (j + n))).continuousOn

private theorem volterraVekuaTraceRow_hasDerivAt_succ
    {γ h : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) (hh : Continuous h)
    (E : ℂ) (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    HasDerivAt (volterraVekuaTraceRow γ E h (n + 1))
      ((-E / 4) * deriv γ θ * volterraVekuaTraceRow γ E h (n + 2) θ +
        conj (deriv γ θ) * volterraVekuaTraceRow γ E h n θ) θ := by
  obtain ⟨A, B, r, hA, hB, hr, hbd⟩ := exists_volterraVekuaTraceRowTerm_majorant hγ hh E
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ.continuous_deriv_one.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, Real.two_pi_pos.le⟩)
  let k (l : ℕ) : ℝ := A * B ^ l / (l.factorial : ℝ)
  have hs (l : ℕ) {x : ℝ} (hx : x ∈ Icc 0 (2 * Real.pi)) : Summable (volterraVekuaTraceRowTerm γ E h l · x) :=
    .of_norm <| .of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hbd l j x hx) ((Real.summable_pow_div_factorial r).mul_left (k l))
  let d (j : ℕ) (x : ℝ) : ℂ :=
    conj (deriv γ x) * volterraVekuaTraceRowTerm γ E h n (j + 1) x +
      (-E / 4) * deriv γ x * volterraVekuaTraceRowTerm γ E h (n + 2) j x
  let u (j : ℕ) : ℝ := (M * k n * r + ‖-E / 4‖ * M * k (n + 2)) * (r ^ j / (j.factorial : ℝ))
  have ha : Continuous (fun s => conj (deriv γ s)) := Complex.continuous_conj.comp hγ.continuous_deriv_one
  have hd (j : ℕ) (x : ℝ) (_ : x ∈ Ioo 0 (2 * Real.pi)) :
      HasDerivAt (volterraVekuaTraceRowTerm γ E h (n + 1) (j + 1)) (d j x) x := by
    have hJ := hasDerivAt_volterraPrimitiveIterate_succ ha hh ((j + 1) + n) x
    rw [show ((j + 1) + n) + 1 = (j + 1) + (n + 1) by omega] at hJ
    convert ((((hγ.differentiable_one x).hasDerivAt.sub_const (γ 0)).pow (j + 1)).mul hJ).const_mul (physicalVekuaCoeff E (j + 1)) using 1
    · funext t; simp only [volterraVekuaTraceRowTerm, Pi.pow_apply, Pi.mul_apply]; ring
    · have hidx : (j + 1) + (n + 1) = j + (n + 2) := by omega
      simp only [d, volterraVekuaTraceRowTerm, Nat.add_sub_cancel, Pi.pow_apply, hidx]
      symm
      calc _ = (physicalVekuaCoeff E (j + 1) * ((j + 1 : ℕ) : ℂ)) * deriv γ x * (γ x - γ 0) ^ j *
            volterraPrimitiveIterate (fun s => conj (deriv γ s)) h (j + (n + 2)) x +
            conj (deriv γ x) * (physicalVekuaCoeff E (j + 1) * (γ x - γ 0) ^ (j + 1) *
            volterraPrimitiveIterate (fun s => conj (deriv γ s)) h ((j + 1) + n) x) := by ring
        _ = _ := by rw [physicalVekuaCoeff_succ]; ring
  have hdb (j : ℕ) (x : ℝ) (hx : x ∈ Ioo 0 (2 * Real.pi)) : ‖d j x‖ ≤ u j := by
    have hxcc := Ioo_subset_Icc_self hx
    have hfact : (j.factorial : ℝ) ≤ ((j + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_le (by omega : j ≤ j + 1)
    have h1 : ‖conj (deriv γ x)‖ ≤ M := by simpa only [Complex.norm_conj] using hM x hxcc
    have h2 := hbd n (j + 1) x hxcc
    have h3 := hbd (n + 2) j x hxcc
    have h4 := hM x hxcc
    calc ‖d j x‖ ≤ ‖conj (deriv γ x) * volterraVekuaTraceRowTerm γ E h n (j + 1) x‖ +
          ‖(-E / 4) * deriv γ x * volterraVekuaTraceRowTerm γ E h (n + 2) j x‖ := norm_add_le _ _
      _ = ‖conj (deriv γ x)‖ * ‖volterraVekuaTraceRowTerm γ E h n (j + 1) x‖ +
          ‖-E / 4‖ * ‖deriv γ x‖ * ‖volterraVekuaTraceRowTerm γ E h (n + 2) j x‖ := by simp only [norm_mul]
      _ ≤ M * (k n * (r ^ (j + 1) / ((j + 1).factorial : ℝ))) +
          ‖-E / 4‖ * M * (k (n + 2) * (r ^ j / (j.factorial : ℝ))) := by gcongr
      _ ≤ M * (k n * (r ^ (j + 1) / (j.factorial : ℝ))) +
          ‖-E / 4‖ * M * (k (n + 2) * (r ^ j / (j.factorial : ℝ))) := by gcongr
      _ = u j := by dsimp only [u]; rw [pow_succ]; ring
  have hxcc := Ioo_subset_Icc_self hθ
  have hds := hasDerivAt_tsum_of_isPreconnected ((Real.summable_pow_div_factorial r).mul_left _)
    isOpen_Ioo (convex_Ioo _ _).isPreconnected hd hdb hθ ((summable_nat_add_iff 1).2 (hs (n + 1) hxcc)) hθ
  have hd0 : HasDerivAt (volterraVekuaTraceRowTerm γ E h (n + 1) 0)
      (conj (deriv γ θ) * volterraVekuaTraceRowTerm γ E h n 0 θ) θ := by
    convert hasDerivAt_volterraPrimitiveIterate_succ ha hh n θ using 1
    · funext x; simp [volterraVekuaTraceRowTerm, physicalVekuaCoeff]
    · simp [volterraVekuaTraceRowTerm, physicalVekuaCoeff]
  have heq : volterraVekuaTraceRow γ E h (n + 1) =ᶠ[𝓝 θ] fun x =>
      volterraVekuaTraceRowTerm γ E h (n + 1) 0 x + ∑' j : ℕ, volterraVekuaTraceRowTerm γ E h (n + 1) (j + 1) x := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with x hx
    exact (hs (n + 1) (Ioo_subset_Icc_self hx)).tsum_eq_zero_add
  refine ((hd0.add hds).congr_of_eventuallyEq heq).congr_deriv ?_
  have hdSum : (∑' j : ℕ, d j θ) =
      conj (deriv γ θ) * (∑' j : ℕ, volterraVekuaTraceRowTerm γ E h n (j + 1) θ) +
        (-E / 4) * deriv γ θ * volterraVekuaTraceRow γ E h (n + 2) θ := by
    dsimp only [d, volterraVekuaTraceRow]
    rw [Summable.tsum_add (((summable_nat_add_iff 1).2 (hs n hxcc)).mul_left _)
      ((hs (n + 2) hxcc).mul_left _), tsum_mul_left, tsum_mul_left]
  have hn : volterraVekuaTraceRow γ E h n θ = volterraVekuaTraceRowTerm γ E h n 0 θ +
      ∑' j : ℕ, volterraVekuaTraceRowTerm γ E h n (j + 1) θ := (hs n hxcc).tsum_eq_zero_add
  rw [hdSum, hn]; ring

section PhysicalCoordinates

variable (D : ConformalChart)

local notation "JF" => localConformalHardyPrimitive D
local notation "VB" => localConformalVekuaBoundary D
local notation "hβF" => localConformalVelocityCircle_isWL1_half D.hR D.F D.hFs
local notation "haF" => localConformalHardyPrimitiveMultiplier_isWL1 D.hR D.F D.hFs
local notation "hgF" => localConformalCenteredCircle_isWL1_half D.hR D.F D.hFs

def localConformalVekuaTraceRow (E : ℂ) (b : L2Z) (n : ℕ) (θ : ℝ) : ℂ :=
  hardyFourierTrace (normalizedHardyAverage (VB E ((JF ^ n) b))) θ

theorem localConformalHardyPrimitive_pow_raw_H1 (b : L2Z)
    (hb1 : IsSobolevSeq 1 (fromL2 (1 / 2 : ℝ) b)) (n : ℕ) :
    IsSobolevSeq 1 (fromL2 (1 / 2 : ℝ) ((JF ^ n) b)) := by
  rw [fromL2_localConformalHardyPrimitive_pow D]
  exact (antiPrimIter_bound (by norm_num : (0 : ℝ) ≤ 1)
    (physicalCircleTrace_fourier_weights_of_smooth_neighborhood D.hR D.F D.hFs).1 hb1 n).1

private theorem traceRow_eq_volterra (E : ℂ) (b : L2Z)
    (hbn : IsNonpositiveFourierSupport b) (hb1 : IsSobolevSeq 1 (fromL2 (1 / 2 : ℝ) b)) (n : ℕ) (θ : ℝ) :
    localConformalVekuaTraceRow D E b n θ =
      volterraVekuaTraceRow (physicalCircleTrace D.F) E (hardyFourierTrace (normalizedHardyAverage b)) n θ := by
  have hs := localConformalVekuaBoundary_average_volterra_hasSum_of_H1 D E ((JF ^ n) b)
    (localConformalHardyPrimitive_pow_nonpositive D b hbn n)
    (localConformalHardyPrimitive_pow_raw_H1 D b hb1 n) θ
  rw [show hardyFourierTrace (normalizedHardyAverage ((JF ^ n) b)) =
      volterraPrimitiveIterate (fun s => conj (deriv (physicalCircleTrace D.F) s))
        (hardyFourierTrace (normalizedHardyAverage b)) n from funext fun s =>
      localConformalHardyPrimitive_pow_volterra_of_H1 D b hbn (isSobolevSeq_smul _ hb1) n s] at hs
  simp only [starRingEnd_apply] at hs
  simpa only [localConformalVekuaTraceRow, volterraVekuaTraceRow, volterraVekuaTraceRowTerm,
    physicalCircleTrace, circleMap_zero, starRingEnd_apply, Complex.exp_zero, Complex.ofReal_zero,
    Complex.ofReal_one, zero_add, zero_mul, one_mul, mul_one, volterraPrimitiveIterate_iterate] using hs.tsum_eq.symm

theorem localConformalVekuaTraceRow_periodic (E : ℂ) (b : L2Z) (n : ℕ) :
    Function.Periodic (localConformalVekuaTraceRow D E b n) (2 * Real.pi) :=
  hardyFourierTrace_periodic _

private theorem continuous_hardyAvg {b : L2Z} (hb1 : IsSobolevSeq 1 (fromL2 (1 / 2 : ℝ) b)) :
    Continuous (hardyFourierTrace (normalizedHardyAverage b)) := by
  have havg : IsSobolevSeq (0 + 1 : ℝ) (normalizedHardyAverage b) := by
    rw [zero_add]; exact isSobolevSeq_smul _ hb1
  exact continuous_hardyFourierTrace (sq_tsum_norm_le (s := 0) (by norm_num) havg).1

private theorem exists_traceRow_factorial_bound (E : ℂ) (b : L2Z)
    (hbn : IsNonpositiveFourierSupport b) (hb1 : IsSobolevSeq 1 (fromL2 (1 / 2 : ℝ) b)) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      (∀ n θ, θ ∈ Icc 0 (2 * Real.pi) → ‖localConformalVekuaTraceRow D E b n θ‖ ≤ A * B ^ n / (n.factorial : ℝ)) ∧
      (∀ n, ContinuousOn (localConformalVekuaTraceRow D E b n) (Icc 0 (2 * Real.pi))) := by
  obtain ⟨A, B, hA, hB, hbd, hc⟩ := exists_volterraVekuaTraceRow_factorial_bound
    (contDiff_physicalCircleTrace_of_neighborhood D.hR D.F (D.hFs.of_le (WithTop.coe_le_coe.mpr le_top)))
    (continuous_hardyAvg hb1) E
  refine ⟨A, B, hA, hB, fun n θ hθ => ?_, fun n => ?_⟩
  · rw [traceRow_eq_volterra D E b hbn hb1]; exact hbd n θ hθ
  · rw [show localConformalVekuaTraceRow D E b n = volterraVekuaTraceRow (physicalCircleTrace D.F) E
      (hardyFourierTrace (normalizedHardyAverage b)) n from funext (traceRow_eq_volterra D E b hbn hb1 n)]
    exact hc n

def localConformalVekuaTransportCoordinate (E : ℝ) (b : L2Z) (n : ℕ) (θ : ℝ) : ℂ :=
  if n = 0 then localConformalVekuaTraceRow D (E : ℂ) b 0 θ / (Real.sqrt 2 : ℂ)
  else physicalDrivenQ E ^ n * localConformalVekuaTraceRow D (E : ℂ) b n θ

private theorem exists_transportCoord_factorial_bound (E : ℝ) (b : L2Z)
    (hbn : IsNonpositiveFourierSupport b) (hb1 : IsSobolevSeq 1 (fromL2 (1 / 2 : ℝ) b)) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      (∀ n θ, θ ∈ Icc 0 (2 * Real.pi) → ‖localConformalVekuaTransportCoordinate D E b n θ‖ ≤ A * B ^ n / (n.factorial : ℝ)) ∧
      (∀ n, ContinuousOn (localConformalVekuaTransportCoordinate D E b n) (Icc 0 (2 * Real.pi))) := by
  obtain ⟨A, B, hA, hB, hbd, hc⟩ := exists_traceRow_factorial_bound D (E : ℂ) b hbn hb1
  refine ⟨A, ‖physicalDrivenQ E‖ * B, hA, mul_nonneg (norm_nonneg _) hB, fun n θ hθ => ?_, fun n => ?_⟩
  · by_cases hn : n = 0
    · subst n; simp only [localConformalVekuaTransportCoordinate, if_true, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
      have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, div_le_iff₀ hs]
      exact (by simpa using hbd 0 θ hθ : ‖localConformalVekuaTraceRow D (E : ℂ) b 0 θ‖ ≤ A).trans (le_mul_of_one_le_right hA hs1)
    · rw [localConformalVekuaTransportCoordinate, if_neg hn, norm_mul, norm_pow]
      calc _ ≤ ‖physicalDrivenQ E‖ ^ n * (A * B ^ n / (n.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (hbd n θ hθ) (by positivity)
        _ = _ := by rw [mul_pow]; ring
  · unfold localConformalVekuaTransportCoordinate
    by_cases hn : n = 0
    · simp only [hn, if_true]; exact (hc 0).div_const _
    · simp only [hn, if_false]; exact continuousOn_const.mul (hc n)

def localConformalVekuaTransportVector (E : ℝ) (b : L2Z) (θ : ℝ) : Ell2 :=
  ∑' n : ℕ, localConformalVekuaTransportCoordinate D E b n θ • basisVec n

private theorem norm_basisVec (n : ℕ) : ‖basisVec n‖ = 1 := by
  rw [basisVec, lp.norm_single (by norm_num)]; simp

private theorem transportVector_summable (E : ℝ) (b : L2Z)
    (hbn : IsNonpositiveFourierSupport b) (hb1 : IsSobolevSeq 1 (fromL2 (1 / 2 : ℝ) b))
    {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) :
    Summable (fun n : ℕ => localConformalVekuaTransportCoordinate D E b n θ • basisVec n) := by
  obtain ⟨A, B, _, _, hbd, _⟩ := exists_transportCoord_factorial_bound D E b hbn hb1
  exact .of_norm <| .of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => by simpa only [norm_smul, norm_basisVec, mul_one] using hbd n θ hθ)
    (summable_volterraPrimitive_majorant A B)

theorem localConformalVekuaTransportVector_coord (E : ℝ) (b : L2Z)
    (hbn : IsNonpositiveFourierSupport b) (hb1 : IsSobolevSeq 1 (fromL2 (1 / 2 : ℝ) b))
    {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) (n : ℕ) :
    (localConformalVekuaTransportVector D E b θ : ℕ → ℂ) n =
      localConformalVekuaTransportCoordinate D E b n θ := by
  have hm := (innerSL ℂ (basisVec n)).map_tsum (transportVector_summable D E b hbn hb1 hθ)
  simp only [innerSL_apply_apply, inner_smul_right, inner_basisVec, basisVec_coord, mul_ite, mul_one, mul_zero] at hm
  rw [localConformalVekuaTransportVector, hm]
  simpa only [eq_comm (a := n)] using tsum_ite_eq n (fun z => localConformalVekuaTransportCoordinate D E b z θ)

theorem localConformalVekuaTransportVector_continuousOn (E : ℝ) (b : L2Z)
    (hbn : IsNonpositiveFourierSupport b) (hb1 : IsSobolevSeq 1 (fromL2 (1 / 2 : ℝ) b)) :
    ContinuousOn (localConformalVekuaTransportVector D E b) (Icc 0 (2 * Real.pi)) := by
  obtain ⟨A, B, _, _, hbd, hc⟩ := exists_transportCoord_factorial_bound D E b hbn hb1
  have hu : HasSumUniformlyOn (fun n θ => localConformalVekuaTransportCoordinate D E b n θ • basisVec n)
      (localConformalVekuaTransportVector D E b) (Icc 0 (2 * Real.pi)) :=
    HasSumUniformlyOn.of_norm_le_summable (summable_volterraPrimitive_majorant A B)
      (fun n θ hθ => by simpa only [norm_smul, norm_basisVec, mul_one] using hbd n θ hθ)
  apply hu.tendstoUniformlyOn.continuousOn
  refine (Eventually.of_forall fun s : Finset ℕ => ?_).frequently
  exact continuousOn_finset_sum s fun n _ => (hc n).smul continuousOn_const

theorem localConformalVekuaTransportVector_periodic (E : ℝ) (b : L2Z) :
    Function.Periodic (localConformalVekuaTransportVector D E b) (2 * Real.pi) := fun θ =>
  tsum_congr fun n => by
    unfold localConformalVekuaTransportCoordinate
    rw [localConformalVekuaTraceRow_periodic D (E : ℂ) b 0 θ, localConformalVekuaTraceRow_periodic D (E : ℂ) b n θ]

theorem localConformalVekuaTransportVector_origin (E : ℝ) (b : L2Z)
    (hbn : IsNonpositiveFourierSupport b) (hb1 : IsSobolevSeq 1 (fromL2 (1 / 2 : ℝ) b)) :
    localConformalVekuaTransportVector D E b 0 =
      (hardyFourierTrace (normalizedHardyAverage b) 0 / (Real.sqrt 2 : ℂ)) • basisVec 0 := by
  apply lp.ext; funext n
  rw [localConformalVekuaTransportVector_coord D E b hbn hb1 ⟨le_rfl, Real.two_pi_pos.le⟩]
  cases n with
  | zero =>
    have h0 : localConformalVekuaTraceRow D (E : ℂ) b 0 0 = hardyFourierTrace (normalizedHardyAverage b) 0 := by
      rw [traceRow_eq_volterra D (E : ℂ) b hbn hb1, volterraVekuaTraceRow, tsum_eq_single 0]
      · simp [volterraVekuaTraceRowTerm, physicalVekuaCoeff, volterraPrimitiveIterate]
      · intro j hj; simp [volterraVekuaTraceRowTerm, hj]
    simp only [localConformalVekuaTransportCoordinate, if_true, h0, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, basisVec_coord, mul_one]
  | succ n =>
    have hs : localConformalVekuaTraceRow D (E : ℂ) b (n + 1) 0 = 0 := by
      rw [traceRow_eq_volterra D (E : ℂ) b hbn hb1, volterraVekuaTraceRow]
      exact (tsum_congr fun j => by by_cases hj : j = 0 <;> simp [volterraVekuaTraceRowTerm, volterraPrimitiveIterate, hj]).trans tsum_zero
    simp only [localConformalVekuaTransportCoordinate, Nat.succ_ne_zero, if_false, hs, mul_zero,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basisVec_coord]

def localConformalVekuaPositiveTransportDerivative (E : ℝ) (b : L2Z) (n : ℕ) (θ : ℝ) : ℂ :=
  physicalDrivenQ E ^ (n + 1) *
    ((-(E : ℂ) / 4) * deriv (physicalCircleTrace D.F) θ * localConformalVekuaTraceRow D (E : ℂ) b (n + 2) θ +
      conj (deriv (physicalCircleTrace D.F) θ) * localConformalVekuaTraceRow D (E : ℂ) b n θ)

private theorem exists_posDeriv_majorant (E : ℝ) (b : L2Z)
    (hbn : IsNonpositiveFourierSupport b) (hb1 : IsSobolevSeq 1 (fromL2 (1 / 2 : ℝ) b)) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n θ, θ ∈ Icc 0 (2 * Real.pi) →
      ‖localConformalVekuaPositiveTransportDerivative D E b n θ‖ ≤ u n := by
  obtain ⟨A, B, hA, hB, hbd, _⟩ := exists_traceRow_factorial_bound D (E : ℂ) b hbn hb1
  have hΓ := contDiff_physicalCircleTrace_of_neighborhood D.hR D.F (D.hFs.of_le (WithTop.coe_le_coe.mpr le_top))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hΓ.continuous_deriv_one.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, Real.two_pi_pos.le⟩)
  let C := ‖physicalDrivenQ E‖ * A * M * (‖-(E : ℂ) / 4‖ * B ^ 2 + 1)
  let r := ‖physicalDrivenQ E‖ * B
  refine ⟨fun n => C * r ^ n / (n.factorial : ℝ), summable_volterraPrimitive_majorant C r, fun n θ hθ => ?_⟩
  have hfact : (n.factorial : ℝ) ≤ ((n + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_le (by omega : n ≤ n + 2)
  have h1 := hM θ hθ; have h2 := hbd (n + 2) θ hθ; have h3 := hbd n θ hθ
  simp only [localConformalVekuaPositiveTransportDerivative, norm_mul, norm_pow]
  calc _ ≤ ‖physicalDrivenQ E‖ ^ (n + 1) *
          (‖(-(E : ℂ) / 4) * deriv (physicalCircleTrace D.F) θ * localConformalVekuaTraceRow D (E : ℂ) b (n + 2) θ‖ +
            ‖conj (deriv (physicalCircleTrace D.F) θ) * localConformalVekuaTraceRow D (E : ℂ) b n θ‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ = ‖physicalDrivenQ E‖ ^ (n + 1) *
          (‖-(E : ℂ) / 4‖ * ‖deriv (physicalCircleTrace D.F) θ‖ * ‖localConformalVekuaTraceRow D (E : ℂ) b (n + 2) θ‖ +
            ‖deriv (physicalCircleTrace D.F) θ‖ * ‖localConformalVekuaTraceRow D (E : ℂ) b n θ‖) := by
        simp only [norm_mul, Complex.norm_conj]
    _ ≤ ‖physicalDrivenQ E‖ ^ (n + 1) *
          (‖-(E : ℂ) / 4‖ * M * (A * B ^ (n + 2) / ((n + 2).factorial : ℝ)) + M * (A * B ^ n / (n.factorial : ℝ))) := by gcongr
    _ ≤ ‖physicalDrivenQ E‖ ^ (n + 1) *
          (‖-(E : ℂ) / 4‖ * M * (A * B ^ (n + 2) / (n.factorial : ℝ)) + M * (A * B ^ n / (n.factorial : ℝ))) := by gcongr
    _ = C * r ^ n / (n.factorial : ℝ) := by dsimp only [C, r]; rw [pow_succ, pow_add, mul_pow]; ring

def localConformalVekuaPositiveTransportVector (E : ℝ) (b : L2Z) (θ : ℝ) : Ell2 :=
  ∑' n : ℕ, localConformalVekuaTransportCoordinate D E b (n + 1) θ • basisVec (n + 1)

theorem localConformalVekuaTransportVector_zero_add_positive (E : ℝ) (b : L2Z)
    (hbn : IsNonpositiveFourierSupport b) (hb1 : IsSobolevSeq 1 (fromL2 (1 / 2 : ℝ) b))
    {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) :
    localConformalVekuaTransportVector D E b θ =
      localConformalVekuaTransportCoordinate D E b 0 θ • basisVec 0 +
        localConformalVekuaPositiveTransportVector D E b θ :=
  (transportVector_summable D E b hbn hb1 hθ).tsum_eq_zero_add

theorem localConformalVekuaPositiveTransportVector_hasDerivAt (E : ℝ) (b : L2Z)
    (hbn : IsNonpositiveFourierSupport b) (hb1 : IsSobolevSeq 1 (fromL2 (1 / 2 : ℝ) b))
    {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    HasDerivAt (localConformalVekuaPositiveTransportVector D E b)
      (∑' n : ℕ, localConformalVekuaPositiveTransportDerivative D E b n θ • basisVec (n + 1)) θ := by
  obtain ⟨u, hu, hbd⟩ := exists_posDeriv_majorant D E b hbn hb1
  have hΓ := contDiff_physicalCircleTrace_of_neighborhood D.hR D.F (D.hFs.of_le (WithTop.coe_le_coe.mpr le_top))
  have hg (n : ℕ) (x : ℝ) (hx : x ∈ Ioo 0 (2 * Real.pi)) :
      HasDerivAt (fun t => localConformalVekuaTransportCoordinate D E b (n + 1) t • basisVec (n + 1))
        (localConformalVekuaPositiveTransportDerivative D E b n x • basisVec (n + 1)) x := by
    have hfun (k : ℕ) : localConformalVekuaTraceRow D (E : ℂ) b k =
        volterraVekuaTraceRow (physicalCircleTrace D.F) (E : ℂ) (hardyFourierTrace (normalizedHardyAverage b)) k :=
      funext (traceRow_eq_volterra D (E : ℂ) b hbn hb1 k)
    have hrow : HasDerivAt (localConformalVekuaTraceRow D (E : ℂ) b (n + 1))
        ((-(E : ℂ) / 4) * deriv (physicalCircleTrace D.F) x * localConformalVekuaTraceRow D (E : ℂ) b (n + 2) x +
          conj (deriv (physicalCircleTrace D.F) x) * localConformalVekuaTraceRow D (E : ℂ) b n x) x := by
      rw [hfun (n + 1), hfun (n + 2), hfun n]
      exact volterraVekuaTraceRow_hasDerivAt_succ hΓ (continuous_hardyAvg hb1) (E : ℂ) n hx
    have hc : HasDerivAt (localConformalVekuaTransportCoordinate D E b (n + 1))
        (localConformalVekuaPositiveTransportDerivative D E b n x) x := by
      unfold localConformalVekuaTransportCoordinate localConformalVekuaPositiveTransportDerivative
      simpa only [Nat.succ_ne_zero, Nat.add_one_ne_zero, if_false, ↓reduceIte] using
        hrow.const_mul (physicalDrivenQ E ^ (n + 1))
    exact hc.smul_const _
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo _ _).isPreconnected hg
    (fun n x hx => by simpa only [norm_smul, norm_basisVec, mul_one] using hbd n x (Ioo_subset_Icc_self hx))
    hθ ((summable_nat_add_iff 1).2 (transportVector_summable D E b hbn hb1 (Ioo_subset_Icc_self hθ))) hθ

theorem localConformalVekuaPositiveTransportDerivative_tsum_eq
    (E : ℝ) (hE : 0 ≤ E) (b : L2Z) (hbn : IsNonpositiveFourierSupport b)
    (hb1 : IsSobolevSeq 1 (fromL2 (1 / 2 : ℝ) b)) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) :
    (∑' n : ℕ, localConformalVekuaPositiveTransportDerivative D E b n θ • basisVec (n + 1)) =
      transportCoeff (physicalCircleTrace D.F) E θ (localConformalVekuaTransportVector D E b θ) -
        ((transportCoeff (physicalCircleTrace D.F) E θ (localConformalVekuaTransportVector D E b θ) : ℕ → ℂ) 0) • basisVec 0 := by
  obtain ⟨u, hu, hbd⟩ := exists_posDeriv_majorant D E b hbn hb1
  have hs : Summable (fun n : ℕ => localConformalVekuaPositiveTransportDerivative D E b n θ • basisVec (n + 1)) :=
    .of_norm <| .of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => by simpa only [norm_smul, norm_basisVec, mul_one] using hbd n θ hθ) hu
  apply lp.ext; funext n
  have hm := (innerSL ℂ (basisVec n)).map_tsum hs
  simp only [innerSL_apply_apply, inner_smul_right, inner_basisVec, basisVec_coord, mul_ite, mul_one, mul_zero] at hm
  rw [hm]
  cases n with
  | zero =>
    simp only [Nat.succ_ne_zero, Nat.zero_ne_add_one, if_false, tsum_zero, lp.coeFn_sub, Pi.sub_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basisVec_coord, if_true, mul_one, sub_self]
  | succ n =>
    simp only [Nat.succ_inj, Nat.add_right_cancel_iff, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, basisVec_coord, Nat.succ_ne_zero, if_false, mul_zero, sub_zero]
    rw [show (∑' z : ℕ, if n = z then localConformalVekuaPositiveTransportDerivative D E b z θ else 0) =
        localConformalVekuaPositiveTransportDerivative D E b n θ by
      simpa only [eq_comm (a := n)] using tsum_ite_eq n (fun z => localConformalVekuaPositiveTransportDerivative D E b z θ)]
    rw [transportCoeff_apply_coord, shiftN_apply_succ,
      localConformalVekuaTransportVector_coord D E b hbn hb1 hθ (n + 2),
      localConformalVekuaTransportVector_coord D E b hbn hb1 hθ n]
    change _ = physicalDrivenQ E * _
    unfold localConformalVekuaPositiveTransportDerivative
    rw [← physicalDrivenQ_sq hE]
    cases n with
    | zero =>
      have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      simp only [localConformalVekuaTransportCoordinate, shiftWeight, if_true, Nat.succ_ne_zero, if_false, one_mul, pow_one]
      field_simp [hs0]; ring
    | succ n =>
      simp only [localConformalVekuaTransportCoordinate, shiftWeight, Nat.succ_ne_zero, if_false, one_mul, pow_succ, pow_zero, mul_one]; ring

theorem localConformalVekuaTraceRow_continuous (E : ℂ) (b : L2Z)
    (hbn : IsNonpositiveFourierSupport b) (hb1 : IsSobolevSeq 1 (fromL2 (1 / 2 : ℝ) b)) (n : ℕ) :
    Continuous (localConformalVekuaTraceRow D E b n) :=
  continuous_hardyAvg (localConformalVekuaBoundary_raw_H1 D E ((JF ^ n) b)
    (localConformalHardyPrimitive_pow_nonpositive D b hbn n)
    (localConformalHardyPrimitive_pow_raw_H1 D b hb1 n))

private theorem kernel_raw_H1 (E : ℂ) (b : L2Z) (hker : normalizedConormal hβF haF hgF E b = 0) :
    IsSobolevSeq 1 (fromL2 (1 / 2 : ℝ) b) := by
  have he := congrArg (fun A : L2Z →L[ℂ] L2Z => -A b) (normalizedConormal_sub_one_eq hβF haF hgF E)
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.comp_apply,
    hker, zero_sub, neg_neg, ← map_neg, neg_sub] at he
  rw [he, fromL2_half_smoothing_one]
  exact (sobNormSq_mono (by norm_num : (1 : ℝ) ≤ (1 / 2 : ℝ) + 1) (isSobolevSeq_fromL2 _ _)).1

private theorem kernel_hasDerivAt_zero (E : ℂ) (b : L2Z)
    (hbn : IsNonpositiveFourierSupport b) (hker : normalizedConormal hβF haF hgF E b = 0) (θ : ℝ) :
    HasDerivAt (localConformalVekuaTraceRow D E b 0)
      (2 * (-E / 4) * deriv (physicalCircleTrace D.F) θ * localConformalVekuaTraceRow D E b 1 θ) θ := by
  have hb1 := kernel_raw_H1 D E b hker
  let v := localConformalVekuaTraceRow D E b 0
  let d := fun t => 2 * (-E / 4) * deriv (physicalCircleTrace D.F) t * localConformalVekuaTraceRow D E b 1 t
  have hΓ := contDiff_physicalCircleTrace_of_neighborhood D.hR D.F (D.hFs.of_le (WithTop.coe_le_coe.mpr le_top))
  let TF := localConformalDiskH1Trace D.hR D.F D.hFs D.hL
  let VF := localConformalVekuaH1 D
  let G : BoundaryL2 := boundaryContinuousMultiplier (localConformalVelocityCircle D.F) (TF (VF (D.F 1) E (JF b)))
  let L : BoundaryL2 := (2 * (-E / 4)) • G
  have ht0 : (TF (VF (D.F 1) E b) : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))] v := by
    simp only [v, TF, VF, localConformalVekuaTraceRow, pow_zero, ContinuousLinearMap.one_apply]
    exact localConformalVekua_coordinate_trace_reconstruction_ae D E b hbn hb1
  have hLae : (L : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))] d := by
    filter_upwards [Lp.coeFn_smul (2 * (-E / 4)) G,
      boundaryContinuousMultiplier_ae (localConformalVelocityCircle D.F) (TF (VF (D.F 1) E (JF b))),
      localConformalVekua_coordinate_trace_reconstruction_ae D E (JF b)
        (localConformalHardyPrimitive_nonpositive D b hbn)
        (by simpa only [pow_one] using localConformalHardyPrimitive_pow_raw_H1 D b hb1 1)] with t hL hG ht
    rw [hL]; simp only [Pi.smul_apply, smul_eq_mul, G, TF, VF, hG, ht,
      localConformalVelocityCircle_apply D.hR D.F D.hFs, d, localConformalVekuaTraceRow, pow_one]; ring
  have hc (n : ℤ) : fourierCoeffOn Real.two_pi_pos d n = (Complex.I * (n : ℂ)) * fourierCoeffOn Real.two_pi_pos v n := by
    have hNC := localConformalVekua_normalizedConormal_fourier D E b hbn hb1 n
    simp only [hker, lp.coeFn_zero, Pi.zero_apply, localConformalVekuaGradientA_apply,
      map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hNC
    have hw : (((sobWeight n ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos (sobWeight_pos n) (-(1 / 2 : ℝ))).ne'
    have hn : -(n : ℂ) * boundaryFourier (TF (VF (D.F 1) E b)) n - 2 * Complex.I * ((-E / 4) * boundaryFourier G n) = 0 :=
      (mul_eq_zero.mp hNC.symm).resolve_left hw
    have hs0 : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
    apply mul_left_cancel₀ hs0
    have hL' : (Real.sqrt (2 * Real.pi) : ℂ) * fourierCoeffOn Real.two_pi_pos d n = boundaryFourier L n := by
      rw [boundaryFourier_apply, fourierCoeffOn_congr_ae Real.two_pi_pos hLae]
    have hv' : (Real.sqrt (2 * Real.pi) : ℂ) * fourierCoeffOn Real.two_pi_pos v n = boundaryFourier (TF (VF (D.F 1) E b)) n := by
      rw [boundaryFourier_apply, fourierCoeffOn_congr_ae Real.two_pi_pos ht0]
    rw [hL', show (Real.sqrt (2 * Real.pi) : ℂ) * (Complex.I * (n : ℂ) * fourierCoeffOn Real.two_pi_pos v n) =
        Complex.I * (n : ℂ) * ((Real.sqrt (2 * Real.pi) : ℂ) * fourierCoeffOn Real.two_pi_pos v n) by ring, hv']
    simp only [L, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    linear_combination Complex.I * hn + (2 * (-E / 4) * boundaryFourier G n) * Complex.I_sq
  exact hasDerivAt_of_periodic_fourier_derivative
    (localConformalVekuaTraceRow_continuous D E b hbn hb1 0)
    ((continuous_const.mul hΓ.continuous_deriv_one).mul (localConformalVekuaTraceRow_continuous D E b hbn hb1 1))
    (localConformalVekuaTraceRow_periodic D E b 0)
    (fun t => by simp only [Pi.mul_apply]; rw [deriv_periodic (physicalCircleTrace_periodic D.F), localConformalVekuaTraceRow_periodic D E b 1])
    hc θ

private theorem kernel_transport_eq (E : ℝ) (hE : 0 ≤ E) (b : L2Z)
    (hbn : IsNonpositiveFourierSupport b) (hker : normalizedConormal hβF haF hgF (E : ℂ) b = 0)
    {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : IsTransport (physicalCircleTrace D.F) E W)
    {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) :
    localConformalVekuaTransportVector D E b θ = W θ (localConformalVekuaTransportVector D E b 0) := by
  have hb1 := kernel_raw_H1 D (E : ℂ) b hker
  have hΓ := contDiff_physicalCircleTrace_of_neighborhood D.hR D.F (D.hFs.of_le (WithTop.coe_le_coe.mpr le_top))
  have hderiv : ∀ {t : ℝ}, t ∈ Ioo 0 (2 * Real.pi) →
      HasDerivAt (localConformalVekuaTransportVector D E b)
        (transportCoeff (physicalCircleTrace D.F) E t (localConformalVekuaTransportVector D E b t)) t := fun {t} ht => by
    have htcc := Ioo_subset_Icc_self ht
    have hd0 : HasDerivAt (localConformalVekuaTransportCoordinate D E b 0)
        ((2 * (-(E : ℂ) / 4) * deriv (physicalCircleTrace D.F) t * localConformalVekuaTraceRow D (E : ℂ) b 1 t) / (Real.sqrt 2 : ℂ)) t := by
      unfold localConformalVekuaTransportCoordinate
      simpa only [↓reduceIte] using (kernel_hasDerivAt_zero D (E : ℂ) b hbn hker t).div_const (Real.sqrt 2 : ℂ)
    have he0 : ((2 * (-(E : ℂ) / 4) * deriv (physicalCircleTrace D.F) t * localConformalVekuaTraceRow D (E : ℂ) b 1 t) / (Real.sqrt 2 : ℂ)) =
        (transportCoeff (physicalCircleTrace D.F) E t (localConformalVekuaTransportVector D E b t) : ℕ → ℂ) 0 := by
      rw [transportCoeff_coord_zero, localConformalVekuaTransportVector_coord D E b hbn hb1 htcc 1]
      simp only [localConformalVekuaTransportCoordinate, if_false, Nat.one_ne_zero, pow_one]
      change _ = physicalDrivenQ E * _; rw [← physicalDrivenQ_sq hE]
      have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      field_simp [hs0]
      linear_combination -(physicalDrivenQ E ^ 2 * deriv (physicalCircleTrace D.F) t * localConformalVekuaTraceRow D (E : ℂ) b 1 t) * hs
    have hdp := (localConformalVekuaPositiveTransportVector_hasDerivAt D E b hbn hb1 ht).congr_deriv
      (localConformalVekuaPositiveTransportDerivative_tsum_eq D E hE b hbn hb1 htcc)
    have heq : localConformalVekuaTransportVector D E b =ᶠ[𝓝 t] fun x =>
        localConformalVekuaTransportCoordinate D E b 0 x • basisVec 0 + localConformalVekuaPositiveTransportVector D E b x := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
      exact localConformalVekuaTransportVector_zero_add_positive D E b hbn hb1 (Ioo_subset_Icc_self hx)
    exact ((((hd0.congr_deriv he0).smul_const (basisVec 0)).add hdp).congr_of_eventuallyEq heq).congr_deriv (by abel)
  have hy := localConformalVekuaTransportVector_continuousOn D E b hbn hb1
  have hΓd := hΓ.continuous_deriv_one
  have hc : Continuous (transportCoeff (physicalCircleTrace D.F) E) := by unfold transportCoeff; fun_prop
  obtain ⟨M, hM⟩ := exists_periodic_C1_density_lipschitz (physicalCircleTrace D.F) hΓ (physicalCircleTrace_periodic D.F)
  have hd := driven_eq_transport hM hW
    (continuous_const.aestronglyMeasurable : AEStronglyMeasurable (fun _ : ℝ => (0 : Ell2)) volume)
    (B := 0) (fun _ => by simp) hy (fun t ht => by
      have hsub : Icc 0 t ⊆ Icc 0 (2 * Real.pi) := Icc_subset_Icc le_rfl ht.2
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hy.mono hsub)
        (fun s hs => hderiv ⟨hs.1, hs.2.trans_le ht.2⟩)
        (by rw [← uIcc_of_le ht.1] at hsub; exact ((hc.continuousOn.clm_apply hy).mono hsub).intervalIntegrable)
      simpa only [zero_add, add_comm] using sub_eq_iff_eq_add.mp hi.symm) θ hθ
  simpa only [map_zero, intervalIntegral.integral_zero, add_zero] using hd

theorem localConformalVekuaConormal_injective_on_nonpositive_of_cutC_ne_zero
    (E : ℝ) (hE : 0 ≤ E) {W : ℝ → Ell2 →L[ℂ] Ell2}
    (hW : IsTransport (physicalCircleTrace D.F) E W)
    (hcut : cutC (W (2 * Real.pi)) (basisVec 0) ≠ 0) :
    InjOn (normalizedConormal hβF haF hgF (E : ℂ)) {b : L2Z | IsNonpositiveFourierSupport b} := by
  intro b hb' d hd' hbd
  suffices h0 : b - d = 0 from sub_eq_zero.mp h0
  have hbn : IsNonpositiveFourierSupport (b - d) := fun n hn => by simp [hb' n hn, hd' n hn]
  have hker : normalizedConormal hβF haF hgF (E : ℂ) (b - d) = 0 := by rw [map_sub, hbd, sub_self]
  set x := b - d
  have hb1 := kernel_raw_H1 D (E : ℂ) x hker
  let s : ℂ := hardyFourierTrace (normalizedHardyAverage x) 0 / (Real.sqrt 2 : ℂ)
  let y := localConformalVekuaTransportVector D E x
  have hinit : y 0 = s • basisVec 0 := localConformalVekuaTransportVector_origin D E x hbn hb1
  have hper : y (2 * Real.pi) = y 0 := by simpa only [zero_add] using localConformalVekuaTransportVector_periodic D E x 0
  have hT : (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) := ⟨Real.two_pi_pos.le, le_rfl⟩
  have hform : y (2 * Real.pi) = W (2 * Real.pi) (y 0) := kernel_transport_eq D E hE x hbn hker hW hT
  rw [hper, hinit] at hform
  obtain ⟨M, hM⟩ := exists_periodic_C1_density_lipschitz (physicalCircleTrace D.F)
    (contDiff_physicalCircleTrace_of_neighborhood D.hR D.F (D.hFs.of_le (WithTop.coe_le_coe.mpr le_top)))
    (physicalCircleTrace_periodic D.F)
  have hu : ContinuousLinearMap.adjoint (W (2 * Real.pi)) * W (2 * Real.pi) = 1 := by
    have hm := transport_mem_unitary hM hW hT
    rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint] at hm; exact hm.1
  have hadj := congrArg (fun z : Ell2 => ContinuousLinearMap.adjoint (W (2 * Real.pi)) z) hform
  change ContinuousLinearMap.adjoint (W (2 * Real.pi)) (s • basisVec 0) =
    ContinuousLinearMap.adjoint (W (2 * Real.pi)) (W (2 * Real.pi) (s • basisVec 0)) at hadj
  rw [map_smul, ← ContinuousLinearMap.mul_apply, hu, ContinuousLinearMap.one_apply] at hadj
  have hs : s = 0 := (smul_eq_zero.mp (by simpa only [cutC, smul_sub, sub_eq_zero] using hadj)).resolve_right hcut
  have hinit0 : y 0 = 0 := by rw [hinit, hs, zero_smul]
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  apply localConformalVekuaH1_eq_zero_input_of_coordinate_trace_zero D (E : ℂ) x hbn
  apply Lp.ext
  filter_upwards [localConformalVekua_coordinate_trace_reconstruction_ae D (E : ℂ) x hbn hb1,
    ae_restrict_mem measurableSet_Ioc,
    Lp.coeFn_zero ℂ 2 (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))] with t ht hmem hzero
  simp only [localConformalVekuaH1AtBoundaryOrigin]; rw [ht]
  have hyt : y t = 0 := by
    have he : y t = W t (y 0) := kernel_transport_eq D E hE x hbn hker hW (Ioc_subset_Icc_self hmem)
    simpa only [hinit0, map_zero] using he
  have hcoord := localConformalVekuaTransportVector_coord D E x hbn hb1 (Ioc_subset_Icc_self hmem) 0
  change (y t : ℕ → ℂ) 0 = _ at hcoord
  rw [hyt] at hcoord
  simp only [lp.coeFn_zero, Pi.zero_apply, localConformalVekuaTransportCoordinate, if_true] at hcoord
  have hrow0 : localConformalVekuaTraceRow D (E : ℂ) x 0 t = 0 := by
    simpa only [div_mul_cancel₀ _ hsqrt, zero_mul] using congrArg (fun z : ℂ => z * (Real.sqrt 2 : ℂ)) hcoord.symm
  have hz : hardyFourierTrace (normalizedHardyAverage (VB (E : ℂ) x)) t = 0 := by
    simpa only [localConformalVekuaTraceRow, pow_zero, ContinuousLinearMap.one_apply] using hrow0
  exact hz.trans hzero.symm

end PhysicalCoordinates

end PolyaNeumann

end
