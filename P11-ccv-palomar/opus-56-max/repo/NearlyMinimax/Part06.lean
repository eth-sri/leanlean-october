module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part02
public import NearlyMinimax.Part03
public import NearlyMinimax.Part05

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax
section
attribute [local instance] Classical.propDecidable
section
open Function
open scoped ContDiff
def highWindowBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 3 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def highWindowSeed : ℝ → ℝ := highWindowBump

theorem highWindowSeed_contDiff : ContDiff ℝ ∞ highWindowSeed :=
  highWindowBump.contDiff

theorem highWindowSeed_nonneg (x) : 0 ≤ highWindowSeed x :=
  highWindowBump.nonneg

theorem highWindowSeed_eq_one (x) (hx : |x| ≤ 1 / 2) : highWindowSeed x = 1 := by
  apply highWindowBump.one_of_mem_closedBall
  simpa [highWindowBump] using hx

theorem highWindowSeed_eq_zero (x) (hx : 3 / 4 ≤ |x|) : highWindowSeed x = 0 := by
  apply highWindowBump.zero_of_le_dist
  simpa [highWindowBump] using hx

/-- Any family of unit-radius integer translates is locally finite. -/
theorem integerTranslate_locallyFinite (g : ℝ → ℝ)
    (hg : ∀ x, 1 ≤ |x| → g x = 0) :
    LocallyFinite fun j : ℤ => support fun x => g (x - j) := by
  intro x
  refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  apply (finite_Icc (⌊x⌋ - 3) (⌊x⌋ + 3)).subset
  intro j hj
  obtain ⟨y, hy, hnear⟩ := hj
  have hdist : |y - j| < 1 := by
    by_contra h
    simp_all
  have hfloor := Int.floor_le x
  have hceil := Int.lt_floor_add_one x
  constructor
  · apply Int.cast_le (R := ℝ).mp
    grind
  · apply Int.cast_le (R := ℝ).mp
    grind

def highWindowEnergy (x) := ∑ᶠ j : ℤ, highWindowSeed (x - j) ^ 2

theorem highWindowEnergy_locallyFinite :
    LocallyFinite fun j : ℤ => support fun x => highWindowSeed (x - j) ^ 2 := by
  apply integerTranslate_locallyFinite fun x => highWindowSeed x ^ 2
  grind [highWindowSeed_eq_zero]

theorem highWindowEnergy_contDiff : ContDiff ℝ ∞ highWindowEnergy := by
  apply ContMDiff.contDiff
  apply contMDiff_finsum _ highWindowEnergy_locallyFinite
  intro j
  apply ContDiff.contMDiff
  exact (highWindowSeed_contDiff.comp (contDiff_id.sub contDiff_const)).pow 2

theorem highWindowEnergy_lower (x) : 1 ≤ highWindowEnergy x := by
  let j := ⌊x + 1 / 2⌋
  have hj0 := Int.floor_le (x + 1 / 2)
  have hj1 := Int.lt_floor_add_one (x + 1 / 2)
  have hclose : |x - j| ≤ 1 / 2 := by grind
  simpa [highWindowEnergy, highWindowSeed_eq_one _ hclose] using single_le_finsum j (highWindowEnergy_locallyFinite.point_finite x)
    fun z => by positivity

theorem highWindowEnergy_pos (x) : 0 < highWindowEnergy x :=
  lt_of_lt_of_le (by norm_num) (highWindowEnergy_lower x)

theorem highWindowEnergy_integer_periodic (x) (k : ℤ) :
    highWindowEnergy (x + k) = highWindowEnergy x := by
  unfold highWindowEnergy
  calc
    _ =
      _ := by
        grind
    _ = _ := finsum_comp
      (fun j => j - k) (by
      constructor
      · intro i j h
        grind
      · intro j
        exact ⟨j + k, by simp⟩)

def highWindowProfile (x) := highWindowSeed x / Real.sqrt (highWindowEnergy x)

theorem highWindowProfile_contDiff : ContDiff ℝ ∞ highWindowProfile := highWindowSeed_contDiff.div
    (highWindowEnergy_contDiff.sqrt (by grind [highWindowEnergy_pos]))
    (by grind [highWindowEnergy_pos])

theorem highWindowProfile_nonneg (x) : 0 ≤ highWindowProfile x :=
  div_nonneg (highWindowSeed_nonneg x) (Real.sqrt_nonneg _)

theorem highWindowProfile_eq_zero (x) (hx : 3 / 4 ≤ |x|) :
    highWindowProfile x = 0 := by
  simp [highWindowProfile, highWindowSeed_eq_zero x hx]

theorem highWindowProfile_sq_partition (x) :
    ∑ᶠ j : ℤ, highWindowProfile (x - j) ^ 2 = 1 := by
  calc
    _ =
      _ := by
        apply finsum_congr
        intro j
        have hp : highWindowEnergy (x - j) = highWindowEnergy x := by
          simpa [sub_eq_add_neg] using highWindowEnergy_integer_periodic x (-j)
        grind [highWindowProfile, highWindowEnergy_pos]
    _ = highWindowEnergy x * (highWindowEnergy x)⁻¹ :=
      (finsum_mul _ _).symm
    _ = 1 := mul_inv_cancel₀ (highWindowEnergy_pos x).ne'

theorem highWindowProfile_locallyFinite :
    LocallyFinite fun j : ℤ => support fun x => highWindowProfile (x - j) := by
  apply integerTranslate_locallyFinite highWindowProfile
  grind [highWindowProfile_eq_zero]

/-- Tensor profile supported strictly inside the manuscript's chart Q. -/
def highWindowTensor (d) (x : Covariate d) :=
  ∏ i, highWindowProfile (x i)

theorem highWindowTensor_contDiff (d) : ContDiff ℝ ∞ (highWindowTensor d) := by
  apply contDiff_prod
  intro i hi
  exact highWindowProfile_contDiff.comp (by fun_prop)

theorem highWindowTensor_support_bound
    (hx : highWindowTensor d x ≠ 0) : ∀ i, |x i| < 3 / 4 := by
  intro i
  by_contra hi
  apply hx
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (highWindowProfile_eq_zero _ (not_lt.mp hi))

theorem highWindowTensor_hasCompactSupport (d) : HasCompactSupport (highWindowTensor d) := by
  apply (isCompact_closedBall 0 (3 / 4)).of_isClosed_subset
    (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  exact (highWindowTensor_support_bound hx i).le

theorem highWindowTensor_derivative_bound (d m) :
    ∃ C, 0 ≤ C ∧ ∀ i ≤ m, ∀ x,
      ‖iteratedFDeriv ℝ i (highWindowTensor d) x‖ ≤ C :=
  (highWindowTensor_hasCompactSupport d).exists_bound_iteratedFDeriv
    (highWindowTensor_contDiff d) m

/-- A finite-period window is the actual sum over its integer residue class. -/
def highPeriodicWindow (k) (j : ZMod k) (x) :=
  ∑ᶠ z : ℤ, if z = j then highWindowProfile (k * x - z) else 0

theorem highPeriodicWindow_locallyFinite (k j) :
    LocallyFinite fun z : ℤ => support fun x =>
      if (z : ZMod k) = j then highWindowProfile (k * x - z) else 0 := by
  apply (highWindowProfile_locallyFinite.preimage_continuous
    (continuous_const.mul continuous_id)).subset
  intro z x hx
  by_cases hz : z = j
  · simpa [hz] using hx
  simp_all

theorem highPeriodicWindow_contDiff (k j) :
    ContDiff ℝ ∞ (highPeriodicWindow k j) := by
  apply ContMDiff.contDiff
  apply contMDiff_finsum _ (highPeriodicWindow_locallyFinite k j)
  intro z
  apply ContDiff.contMDiff
  by_cases hz : z = j
  · simp [if_pos hz]
    exact highWindowProfile_contDiff.comp
      (by fun_prop)
  · simp [if_neg hz]
    fun_prop

theorem highPeriodicWindow_nonneg (k j x) :
    0 ≤ highPeriodicWindow k j x := by
  apply finsum_nonneg
  grind [highWindowProfile_nonneg]

theorem highPeriodicWindow_support_subsingleton (k) (hk : 2 ≤ k)
    (j x) :
    (support fun z : ℤ => if (z : ZMod k) = j then
      highWindowProfile (k * x - z) else 0).Subsingleton := by
  intro z hz q hq
  have hzj : z = j := by
    simp_all
  have hqj : q = j := by
    simp_all
  have hzd : |k * x - z| < 3 / 4 := by
    by_contra h
    exact hz (by grind [highWindowProfile_eq_zero])
  have hqd : |k * x - q| < 3 / 4 := by
    by_contra h
    exact hq (by grind [highWindowProfile_eq_zero])
  obtain ⟨l, hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub z q k).mp
    (hzj.trans hqj.symm)
  have hdiff : |(q : ℝ) - z| < 3 / 2 := by
    grind
  have hdiffZ : |q - z| < 2 := by
    apply Int.cast_lt (R := ℝ).mp
    push_cast
    linarith
  have hl0 : l = 0 := by
    by_contra h
    have habsl : 1 ≤ |l| := by
      grind
    have hm : 2 ≤ |k * l| := by
      rw [abs_mul, abs_of_nonneg (by simp)]
      nlinarith
    grind
  grind

theorem finsum_sq_of_subsingleton_support (f : ℤ → ℝ) (hs : (support f).Subsingleton) :
    (∑ᶠ z, f z) ^ 2 = ∑ᶠ z, f z ^ 2 := by
  by_cases hn : ∃ z, f z ≠ 0
  · obtain ⟨z, hz⟩ := hn
    have hzero : ∀ q, q ≠ z → f q = 0 := by
      intro q hq
      by_contra h
      tauto
    rw [finsum_eq_single f z hzero, finsum_eq_single _ z
      (by grind)]
  simp_all

theorem highPeriodicWindow_sq_partition (k) [NeZero k] (hk : 2 ≤ k) (x) :
    ∑ j : ZMod k, highPeriodicWindow k j x ^ 2 = 1 := by
  have hs j : highPeriodicWindow k j x ^ 2 =
      ∑ᶠ z : ℤ, if z = j then highWindowProfile (k * x - z) ^ 2 else 0 := by
    rw [highPeriodicWindow, finsum_sq_of_subsingleton_support _
      (highPeriodicWindow_support_subsingleton k hk j x)]
    simp
  simp [hs]
  rw [sum_finsum_comm]
  · simp [highWindowProfile_sq_partition]
  · intro j hj
    apply (highPeriodicWindow_locallyFinite k j).point_finite x |>.subset
    simp

theorem highPeriodicWindow_le_one (k) [NeZero k] (hk : 2 ≤ k)
    (j x) : highPeriodicWindow k j x ≤ 1 := by
  have hsq : highPeriodicWindow k j x ^ 2 ≤ 1 := by
    rw [← highPeriodicWindow_sq_partition k hk x]
    exact Finset.single_le_sum (fun z _ => sq_nonneg (highPeriodicWindow k z x))
      (Finset.mem_univ j)
  nlinarith

theorem highPeriodicWindow_support_lift (k j x)
    (hx : highPeriodicWindow k j x ≠ 0) :
    ∃ z : ℤ, z = j ∧ |k * x - z| < 3 / 4 := by
  have hterm : ∃ z : ℤ, (if z = j then
      highWindowProfile (k * x - z) else 0) ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx (by simp [highPeriodicWindow, h])
  grind [highWindowProfile_eq_zero]

abbrev HighWindowLabels (d k) := Fin d → ZMod k

/-- The actual finite periodic squared partition in d dimensions. -/
def highPeriodicTensor (d k) (j : HighWindowLabels d k) (x : Covariate d) :=
  ∏ i, highPeriodicWindow k (j i) (x i)

theorem highPeriodicTensor_contDiff (d k j) :
    ContDiff ℝ ∞ (highPeriodicTensor d k j) := by
  apply contDiff_prod
  intro i hi
  exact (highPeriodicWindow_contDiff k _).comp (by fun_prop)

theorem highPeriodicTensor_nonneg (d k j x) :
    0 ≤ highPeriodicTensor d k j x :=
  Finset.prod_nonneg (by simp [highPeriodicWindow_nonneg])

theorem highPeriodicTensor_le_one (d k) [NeZero k] (hk : 2 ≤ k)
    (j x) : highPeriodicTensor d k j x ≤ 1 := by
  apply Finset.prod_le_one₀
  all_goals grind [highPeriodicWindow_nonneg, highPeriodicWindow_le_one]

theorem highPeriodicTensor_support_lift (d k j x) (hx : highPeriodicTensor d k j x ≠ 0) :
    ∃ z : Fin d → ℤ, (∀ i, z i = j i) ∧
      ∀ i, |k * x i - z i| < 3 / 4 := by
  have hcoordinate i : highPeriodicWindow k (j i) (x i) ≠ 0 := by
    intro h
    exact hx (Finset.prod_eq_zero (Finset.mem_univ i) h)
  choose z hz using fun i => highPeriodicWindow_support_lift k _ _ (hcoordinate i)
  exact ⟨z, by grind, fun i => (hz i).2⟩

theorem smooth_affine_iteratedFDeriv_bound [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : E → ℝ) (hF : ContDiff ℝ ∞ F) (k z x n B) (hB : ∀ y, ‖iteratedFDeriv ℝ n F y‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun y => F (k • y - z)) x‖ ≤ B * |k| ^ n := by
  let g := k • ContinuousLinearMap.id ℝ E
  let G := fun y => F (y - z)
  have hG : ContDiff ℝ n G := (hF.of_le (by simp)).comp
    (contDiff_id.sub contDiff_const)
  have hid := g.iteratedFDerivWithin_comp_right hG.contDiffOn uniqueDiffOn_univ
    (by simp)
    (x := x) (mem_univ _) le_rfl
  simp [iteratedFDerivWithin_univ] at hid
  change ‖iteratedFDeriv ℝ n (G ∘ g) x‖ ≤ _
  rw [hid]
  have hg : ‖g‖ ≤ |k| := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg k)).trans_eq
      (mul_one _)
  have hGF : ‖iteratedFDeriv ℝ n G (g x)‖ ≤ B := by
    simpa [G, iteratedFDeriv_comp_sub] using hB _
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp
  exact mul_le_mul hGF (by gcongr)
    (by simp) ((norm_nonneg _).trans hGF)

theorem highWindowTensor_tsupport_bound
    (hx : x ∈ tsupport (highWindowTensor d)) : ∀ i, |x i| ≤ 3 / 4 := by
  have hsub : tsupport (highWindowTensor d) ⊆ Metric.closedBall 0 (3 / 4) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    exact (highWindowTensor_support_bound hy i).le
  have hnorm := hsub hx
  rw [Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (by positivity)] at hnorm
  simp_all

theorem integer_close_three_quarters (t : ℝ) (z : ℤ) (hz : |t - z| ≤ 3 / 4) :
    z = ⌊t⌋ ∨ z = ⌊t⌋ + 1 := by
  have hf := Int.floor_le t
  have hc := Int.lt_floor_add_one t
  have hclose := abs_le.mp hz
  have hlo : ⌊t⌋ ≤ z := by
    by_contra h
    have hcast : (z : ℝ) + 1 ≤ ⌊t⌋ := by exact_mod_cast by omega
    linarith
  have hhi : z ≤ ⌊t⌋ + 1 := by
    by_contra h
    have hcast : (⌊t⌋ : ℝ) + 2 ≤ z := by exact_mod_cast by omega
    linarith
  omega

def highActiveLabelBox (d k) (x : Covariate d) : Finset (HighWindowLabels d k) :=
  Fintype.piFinset fun r => {(⌊k * x r⌋ : ZMod k),
    ((⌊k * x r⌋ + 1 : ℤ) : ZMod k)}

end

end

section
open Matrix
/-- Squared Euclidean length, independent of the sup norm on function spaces. -/
def projectionEnergy [Fintype ι] (x : ι → ℝ) := x ⬝ᵥ x

/-- The residual quadratic numerator. -/
def projectionQuadratic [Fintype ι] (A) (x : ι → ℝ) :=
  x ⬝ᵥ A *ᵥ x

/-- The residual variance estimator before clipping. -/
def projectionEstimator [Fintype ι] (A) (x : ι → ℝ) :=
  projectionQuadratic A x / A.trace

theorem projectionEnergy_nonneg [Fintype ι] (x : ι → ℝ) :
    0 ≤ projectionEnergy x := Finset.sum_nonneg fun i _ => by nlinarith

/-- The Frobenius square of a symmetric projection equals its trace. -/
theorem projection_sum_squares_eq_trace [Fintype ι]
    (A : Matrix ι ι ℝ) (hsym : Aᵀ = A) (hidem : A * A = A) :
    ∑ i, ∑ j, A i j ^ 2 = A.trace := by
  calc
    _ = (A * A).trace := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      have hs : A j i = A i j := congrArg (fun M => M i j) hsym
      grind
    _ = A.trace := by grind

/-- For a symmetric idempotent matrix, the quadratic form is precisely
the residual's squared Euclidean length. -/
theorem projection_quadratic_eq_energy [Fintype ι]
    (A) (hsym : Aᵀ = A) (hidem : A * A = A) (f : ι → ℝ) :
    projectionQuadratic A f = projectionEnergy (A *ᵥ f) := by
  unfold projectionQuadratic projectionEnergy
  symm
  rw [dotProduct_mulVec, ← mulVec_transpose, hsym, mulVec_mulVec, hidem, dotProduct_comm]

/-- The residual and fitted components are orthogonal. -/
theorem projection_orthogonal [Fintype ι]
    (A) (hsym : Aᵀ = A) (hidem : A * A = A) (f : ι → ℝ) :
    A *ᵥ f ⬝ᵥ (f - A *ᵥ f) = 0 := by
  rw [dotProduct_sub]
  have h := projection_quadratic_eq_energy A hsym hidem f
  unfold projectionQuadratic projectionEnergy at h
  rw [dotProduct_comm _ f, h, sub_self]

/-- A symmetric projection cannot increase Euclidean length. -/
theorem projection_energy_le [Fintype ι]
    (A) (hsym : Aᵀ = A) (hidem : A * A = A) (f : ι → ℝ) :
    projectionEnergy (A *ᵥ f) ≤ projectionEnergy f := by
  have horth := projection_orthogonal A hsym hidem f
  have hpos := projectionEnergy_nonneg (f - A *ᵥ f)
  have hdecomp : projectionEnergy f = projectionEnergy (A *ᵥ f) +
      projectionEnergy (f - A *ᵥ f) := by
    have hid : f = A *ᵥ f + (f - A *ᵥ f) := by abel
    conv_lhs => rw [hid]
    unfold projectionEnergy
    rw [dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm (f - A *ᵥ f) (A *ᵥ f), horth]
    ring
  linarith

/-- Any candidate fitted vector killed by the residual projection gives
an upper bound for the residual approximation error. -/
theorem projection_residual_minimality [Fintype ι]
    (A) (hsym : Aᵀ = A) (hidem : A * A = A)
    (f q : ι → ℝ) (hq : A *ᵥ q = 0) :
    projectionEnergy (A *ᵥ f) ≤ projectionEnergy (f - q) := by
  have hAq : A *ᵥ (f - q) = A *ᵥ f := by rw [mulVec_sub, hq, sub_zero]
  grind [projection_energy_le]

/-- A pointwise polynomial approximation of size `b` bounds the total
residual squared error by the sample size multiplied by `b²`. -/
theorem projection_approximation_bound [Fintype ι]
    (A) (hsym : Aᵀ = A) (hidem : A * A = A)
    (f q : ι → ℝ) (hq : A *ᵥ q = 0) (b) (hb : 0 ≤ b)
    (happrox : ∀ i, |f i - q i| ≤ b) :
    projectionEnergy (A *ᵥ f) ≤ Fintype.card ι * b ^ 2 := by
  apply (projection_residual_minimality A hsym hidem f q hq).trans
  calc
    _ ≤ ∑ _i : ι, b ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      simpa [pow_two] using (sq_le_sq₀ (abs_nonneg _) hb).mpr (happrox i)
    _ = _ := by simp

/-- Quadratic expansion separates approximation bias, the linear noise
term, and the centered noise quadratic form. -/
theorem projection_quadratic_add [Fintype ι]
    (A) (hsym : Aᵀ = A) (f ε : ι → ℝ) :
    projectionQuadratic A (f + ε) = projectionQuadratic A f +
      2 * A *ᵥ f ⬝ᵥ ε + projectionQuadratic A ε := by
  unfold projectionQuadratic
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
  have hcross : f ⬝ᵥ A *ᵥ ε = A *ᵥ f ⬝ᵥ ε := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym]
  rw [hcross, dotProduct_comm ε _]
  ring

/-- Entrywise expansion of the actual quadratic form. -/
theorem projection_quadratic_sum [Fintype ι]
    (A) (x : ι → ℝ) :
    projectionQuadratic A x = ∑ i, ∑ j, A i j * x i * x j := by
  unfold projectionQuadratic mulVec dotProduct
  simp_rw [Finset.mul_sum]
  grind

/-- Finite quadratic noise forms are integrable under coordinate `L²` bounds. -/
theorem projection_quadratic_integrable [Fintype ι]
    [MeasurableSpace Ω] (μ : Measure Ω) (A) (ε : Ω → ι → ℝ)
    (hε : ∀ i, MemLp (fun ω => ε ω i) 2 μ) :
    Integrable (fun ω => projectionQuadratic A (ε ω)) μ := by
  simp_rw [projection_quadratic_sum]
  apply integrable_finset_sum
  intro i hi
  apply integrable_finset_sum
  intro j hj
  convert ((hε i).integrable_mul (hε j)).const_mul (A i j) using 1
  simp [mul_assoc]

/-- The expected noise quadratic form is variance times trace. The
hypothesis gives ordinary coordinate second moments, not a conclusion
about the quadratic form. -/
theorem projection_noise_expectation [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ : Measure Ω) (A) (ε : Ω → ι → ℝ)
    (V) (hε : ∀ i, MemLp (fun ω => ε ω i) 2 μ)
    (hcov : ∀ i j, ∫ ω, ε ω i * ε ω j ∂μ = if i = j then V else 0) :
    ∫ ω, projectionQuadratic A (ε ω) ∂μ = V * A.trace := by
  have hij i j : Integrable (fun ω => A i j * ε ω i * ε ω j) μ := by
    convert ((hε i).integrable_mul (hε j)).const_mul (A i j) using 1
    simp [mul_assoc]
  simp_rw [projection_quadratic_sum]
  rw [integral_finset_sum Finset.univ fun i _ => integrable_finset_sum _ fun j _ => hij i j]
  simp_rw [integral_finset_sum Finset.univ fun j _ => hij _ j, mul_assoc,
    integral_const_mul, hcov, mul_ite, mul_zero]
  simp
  unfold trace diag
  rw [Finset.mul_sum]
  grind

/-- Centered coordinate noise has zero expectation in every linear form. -/
theorem projection_linear_noise_expectation [Fintype ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x) (ε : Ω → ι → ℝ)
    (hε : ∀ i, MemLp (fun ω => ε ω i) 2 μ)
    (hmean : ∀ i, ∫ ω, ε ω i ∂μ = 0) :
    ∫ ω, x ⬝ᵥ ε ω ∂μ = 0 := by
  unfold dotProduct
  rw [integral_finset_sum Finset.univ fun i _ =>
    ((hε i).integrable (by norm_num)).const_mul _]
  simp_rw [integral_const_mul, hmean]
  simp

/-- The residual estimator's conditional expectation is variance plus
squared approximation residual divided by the degrees of freedom. -/
theorem projection_estimator_expectation [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A) (hsym : Aᵀ = A) (hidem : A * A = A)
    (hd : A.trace ≠ 0) (f) (ε : Ω → ι → ℝ) (V)
    (hε : ∀ i, MemLp (fun ω => ε ω i) 2 μ)
    (hmean : ∀ i, ∫ ω, ε ω i ∂μ = 0)
    (hcov : ∀ i j, ∫ ω, ε ω i * ε ω j ∂μ = if i = j then V else 0) :
    ∫ ω, projectionEstimator A (f + ε ω) ∂μ =
      V + projectionEnergy (A *ᵥ f) / A.trace := by
  have hlin : Integrable (fun ω => A *ᵥ f ⬝ᵥ ε ω) μ := by
    apply integrable_finset_sum
    intro i hi
    exact ((hε i).integrable (by norm_num)).const_mul _
  simp_rw [projectionEstimator, projection_quadratic_add A hsym f]
  rw [integral_div, integral_add (by fun_prop) (projection_quadratic_integrable μ A ε hε),
    integral_add (by fun_prop) (hlin.const_mul 2), integral_const,
    probReal_univ, one_smul, integral_const_mul,
    projection_linear_noise_expectation μ _ ε hε hmean,
    mul_zero, add_zero, projection_noise_expectation μ A ε V hε hcov,
    projection_quadratic_eq_energy A hsym hidem f]
  grind

/-- Independence and centered errors imply the coordinate covariance
identities used by the quadratic expectation theorem. -/
theorem projection_coordinate_covariance [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ε : Ω → ι → ℝ) (V)
    (hε : ∀ i, MemLp (fun ω => ε ω i) 2 μ)
    (hind : iIndepFun (fun i ω => ε ω i) μ)
    (hmean : ∀ i, ∫ ω, ε ω i ∂μ = 0)
    (hsecond : ∀ i, ∫ ω, ε ω i ^ 2 ∂μ = V) :
    ∀ i j, ∫ ω, ε ω i * ε ω j ∂μ = if i = j then V else 0 := by
  intro i j
  by_cases hij : i = j
  · subst j
    simp only [← pow_two]
    simp_all
  · have hi := (hind.indepFun hij).integral_mul_eq_mul_integral
      (hε i).aestronglyMeasurable (hε j).aestronglyMeasurable
    simp_all

/-- A linear noise form has second moment variance multiplied by the
squared Euclidean length of its coefficient vector. -/
theorem projection_linear_noise_second_moment [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ : Measure Ω) (x) (ε : Ω → ι → ℝ)
    (V) (hε : ∀ i, MemLp (fun ω => ε ω i) 2 μ)
    (hcov : ∀ i j, ∫ ω, ε ω i * ε ω j ∂μ = if i = j then V else 0) :
    ∫ ω, (x ⬝ᵥ ε ω) ^ 2 ∂μ = V * projectionEnergy x := by
  have hid v : projectionQuadratic (vecMulVec x x) v = (x ⬝ᵥ v) ^ 2 := by
    unfold projectionQuadratic
    rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, dotProduct_comm v x]
    ring
  have he := projection_noise_expectation μ (vecMulVec x x) ε V hε hcov
  simp_rw [hid] at he
  exact he

/-- Bias–variance decomposition for an estimator under a probability law. -/
theorem projection_mse_decomposition [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X V)
    (hX : MemLp X 2 μ) :
    ∫ ω, (X ω - V) ^ 2 ∂μ = variance X μ + (∫ ω, X ω ∂μ - V) ^ 2 := by
  have hvar := variance_eq_sub (hX.sub (memLp_const V))
  change variance (fun ω => X ω - V) μ =
    ∫ ω, (X ω - V) ^ 2 ∂μ - (∫ ω, X ω - V ∂μ) ^ 2 at hvar
  have hmean : ∫ ω, X ω - V ∂μ = ∫ ω, X ω ∂μ - V := by
    rw [integral_sub (hX.integrable (by norm_num)) (integrable_const V)]
    simp
  rw [variance_sub_const hX.aestronglyMeasurable V, hmean] at hvar
  linarith

/-- An idempotent real matrix has trace equal to the dimension of its
range, including all rank deficient cases. -/
theorem projection_trace_eq_rank [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hidem : A * A = A) : A.trace = A.rank := by
  have hi : IsIdempotentElem A.mulVecLin := by
    change A.mulVecLin ∘ₗ A.mulVecLin = A.mulVecLin
    rw [← mulVecLin_mul, hidem]
  have ht := ((LinearMap.isProj_range_iff_isIdempotentElem A.mulVecLin).mpr hi).trace
  rwa [← Matrix.toLin'_apply', Matrix.trace_toLin'_eq] at ht

/-- A fit whose range is contained in the design-column range consumes
at most one degree of freedom per design column. -/
theorem projection_degrees_of_freedom_bound [Fintype ι]
    [DecidableEq ι] [Fintype κ] (P : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (hidem : P * P = P)
    (hrange : LinearMap.range P.mulVecLin ≤ LinearMap.range B.mulVecLin) :
    Fintype.card ι - Fintype.card κ ≤ (1 - P).trace := by
  have hr :=
    (Submodule.finrank_mono hrange).trans B.rank_le_card_width
  have hrreal : (P.rank : ℝ) ≤ Fintype.card κ := by exact_mod_cast hr
  rw [trace_sub, trace_one, projection_trace_eq_rank P hidem]
  linarith

/-- The complementary residual of a symmetric idempotent fit is itself
symmetric and idempotent. -/
theorem projection_complement {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (hsym : Pᵀ = P) (hidem : P * P = P) :
    (1 - P)ᵀ = 1 - P ∧ (1 - P) * (1 - P) = 1 - P := by
  constructor
  · simp_all
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hidem]
    abel

/-- Expanding a quadratic-form variance against the coordinate product
covariances gives the usual diagonal-plus-off-diagonal formula. The
covariance hypotheses are the primitive four-coordinate moment rules
that independent centered errors satisfy. -/
theorem projection_quadratic_variance_from_product_covariances
     [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A)
    (hsym : Aᵀ = A) (ε : Ω → ι → ℝ) (V) (c : ι → ℝ)
    (hproducts : ∀ i j, MemLp (fun ω => ε ω i * ε ω j) 2 μ)
    (hcov : ∀ i j k l,
      covariance (fun ω => ε ω i * ε ω j) (fun ω => ε ω k * ε ω l) μ =
        (if i = k ∧ j = l then if i = j then c i else V ^ 2 else 0) +
        if i = l ∧ j = k ∧ i ≠ j then V ^ 2 else 0) :
    variance (fun ω => projectionQuadratic A (ε ω)) μ =
      ∑ i, ∑ j, A i j ^ 2 * if i = j then c i else 2 * V ^ 2 := by
  have hexp : (fun ω => projectionQuadratic A (ε ω)) =
      fun ω => ∑ p : ι × ι, A p.1 p.2 * (ε ω p.1 * ε ω p.2) := by
    funext ω
    rw [Fintype.sum_prod_type, projection_quadratic_sum]
    ring
  rw [hexp, variance_fun_sum fun (p : ι × ι) => (hproducts p.1 p.2).const_mul _]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, hcov]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [Fintype.sum_prod_type]
  have hs : A j i = A i j := congrArg (fun M => M i j) hsym
  simp [ite_and, mul_add, Finset.sum_add_distrib]
  rw [hs]
  by_cases hij : i = j
  · simp [hij]
    ring
  · simp [hij]
    ring

/-- The diagonal-plus-off-diagonal variance is bounded by a constant
multiplied by the trace of a residual projection. -/
theorem projection_quadratic_variance_bound
     [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A)
    (hsym : Aᵀ = A) (hidem : A * A = A) (ε : Ω → ι → ℝ)
    (V C) (c : ι → ℝ)
    (hproducts : ∀ i j, MemLp (fun ω => ε ω i * ε ω j) 2 μ)
    (hcov : ∀ i j k l,
      covariance (fun ω => ε ω i * ε ω j) (fun ω => ε ω k * ε ω l) μ =
        (if i = k ∧ j = l then if i = j then c i else V ^ 2 else 0) +
        if i = l ∧ j = k ∧ i ≠ j then V ^ 2 else 0)
    (hc : ∀ i, c i ≤ C) (hV : 2 * V ^ 2 ≤ C) :
    variance (fun ω => projectionQuadratic A (ε ω)) μ ≤ C * A.trace := by
  rw [projection_quadratic_variance_from_product_covariances μ A hsym ε V c hproducts hcov,
    ← projection_sum_squares_eq_trace A hsym hidem, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hb : (if i = j then c i else 2 * V ^ 2) ≤ C := by
    grind
  nlinarith

/-- The elementary variance-of-a-sum estimate follows from nonnegativity
of the variance of the difference; no independence between the two
quadratic-estimator terms is needed. -/
theorem projection_variance_add_le [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    variance (fun ω => X ω + Y ω) μ ≤ 2 * variance X μ + 2 * variance Y μ := by
  have hn := variance_nonneg (fun ω => X ω - Y ω) μ
  rw [variance_fun_sub hX hY] at hn
  rw [variance_fun_add hX hY]
  linarith

/-- Square integrability of every coordinate product suffices for
square integrability of the noise quadratic form. -/
theorem projection_quadratic_memLp_two_of_products [Fintype ι]
    [MeasurableSpace Ω] (μ : Measure Ω) (A) (ε : Ω → ι → ℝ)
    (hproducts : ∀ i j, MemLp (fun ω => ε ω i * ε ω j) 2 μ) :
    MemLp (fun ω => projectionQuadratic A (ε ω)) 2 μ := by
  simp_rw [projection_quadratic_sum]
  apply memLp_finset_sum
  intro i hi
  apply memLp_finset_sum
  intro j hj
  simpa [mul_assoc] using (hproducts i j).const_mul _

/-- Combining the quadratic and linear noise terms proves the variance
bound for the actual residual estimator from coordinate second moments
and product covariance identities. -/
theorem projection_estimator_variance_bound
     [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A)
    (hsym : Aᵀ = A) (hidem : A * A = A) (hd : 0 < A.trace)
    (f) (ε : Ω → ι → ℝ) (V C) (c : ι → ℝ)
    (hε : ∀ i, MemLp (fun ω => ε ω i) 2 μ)
    (hmean : ∀ i, ∫ ω, ε ω i ∂μ = 0)
    (hsecond : ∀ i j, ∫ ω, ε ω i * ε ω j ∂μ = if i = j then V else 0)
    (hproducts : ∀ i j, MemLp (fun ω => ε ω i * ε ω j) 2 μ)
    (hcov : ∀ i j k l,
      covariance (fun ω => ε ω i * ε ω j) (fun ω => ε ω k * ε ω l) μ =
        (if i = k ∧ j = l then if i = j then c i else V ^ 2 else 0) +
        if i = l ∧ j = k ∧ i ≠ j then V ^ 2 else 0)
    (hc : ∀ i, c i ≤ C) (hV : 2 * V ^ 2 ≤ C) :
    variance (fun ω => projectionEstimator A (f + ε ω)) μ ≤
      (2 * C * A.trace + 8 * V * projectionEnergy (A *ᵥ f)) / A.trace ^ 2 := by
  have hlin : MemLp (fun ω => A *ᵥ f ⬝ᵥ ε ω) 2 μ := by
    exact memLp_finset_sum Finset.univ fun i _ => (hε i).const_mul _
  have hquad := projection_quadratic_memLp_two_of_products μ A ε hproducts
  have hlinvar : variance (fun ω => A *ᵥ f ⬝ᵥ ε ω) μ =
      V * projectionEnergy (A *ᵥ f) := by
    rw [variance_of_integral_eq_zero hlin.aemeasurable
      (projection_linear_noise_expectation μ _ ε hε hmean)]
    exact projection_linear_noise_second_moment μ _ ε V hε hsecond
  have hnum := projection_variance_add_le μ
    _ _
    (hlin.const_mul 2) hquad
  rw [variance_const_mul] at hnum
  have hqbound := projection_quadratic_variance_bound μ A hsym hidem ε V C c
    hproducts hcov hc hV
  have hsum : MemLp (fun ω => 2 * A *ᵥ f ⬝ᵥ ε ω + projectionQuadratic A _) 2 μ :=
    (hlin.const_mul 2).add hquad
  have hvar : variance (fun ω => projectionEstimator A (f + ε ω)) μ =
      A.trace⁻¹ ^ 2 * variance
        (fun ω => 2 * A *ᵥ f ⬝ᵥ ε ω + projectionQuadratic A (ε ω)) μ := by
    simp_rw [projectionEstimator, projection_quadratic_add A hsym f, add_assoc,
      div_eq_mul_inv, mul_comm _ A.trace⁻¹]
    rw [variance_const_mul, variance_const_add hsum.aestronglyMeasurable]
  rw [hvar]
  have hcomb : variance (fun ω => 2 * A *ᵥ f ⬝ᵥ ε ω + projectionQuadratic A (ε ω)) μ ≤
      2 * C * A.trace + 8 * V * projectionEnergy (A *ᵥ f) := by
    linarith
  calc
    _ ≤ A.trace⁻¹ ^ 2 * (2 * C * A.trace + 8 * V * projectionEnergy _) :=
      by gcongr
    _ = _ := by ring

/-- The response residual quadratic estimator is square integrable under
coordinate and coordinate-product `L²` assumptions. -/
theorem projection_estimator_memLp_two [Fintype ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A) (hsym : Aᵀ = A) (f) (ε : Ω → ι → ℝ)
    (hε : ∀ i, MemLp (fun ω => ε ω i) 2 μ)
    (hproducts : ∀ i j, MemLp (fun ω => ε ω i * ε ω j) 2 μ) :
    MemLp (fun ω => projectionEstimator A (f + ε ω)) 2 μ := by
  have hlin : MemLp (fun ω => A *ᵥ f ⬝ᵥ ε ω) 2 μ := by
    exact memLp_finset_sum Finset.univ fun i _ => (hε i).const_mul _
  have hquad := projection_quadratic_memLp_two_of_products μ A ε hproducts
  simpa [projectionEstimator, projection_quadratic_add A hsym f,
    div_eq_mul_inv, mul_comm] using (((memLp_const (projectionQuadratic A f)).add (hlin.const_mul 2)).add hquad).const_mul _

/-- The conditional residual-projection risk bound, proved from
coordinate moments, product covariance rules, and the actual estimator.
The deterministic approximation theorem can now bound the displayed
residual energy uniformly over irregular designs. -/
theorem projection_estimator_mse_bound
     [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A)
    (hsym : Aᵀ = A) (hidem : A * A = A) (hd : 0 < A.trace)
    (f) (ε : Ω → ι → ℝ) (V C) (c : ι → ℝ)
    (hε : ∀ i, MemLp (fun ω => ε ω i) 2 μ)
    (hmean : ∀ i, ∫ ω, ε ω i ∂μ = 0)
    (hsecond : ∀ i j, ∫ ω, ε ω i * ε ω j ∂μ = if i = j then V else 0)
    (hproducts : ∀ i j, MemLp (fun ω => ε ω i * ε ω j) 2 μ)
    (hcov : ∀ i j k l,
      covariance (fun ω => ε ω i * ε ω j) (fun ω => ε ω k * ε ω l) μ =
        (if i = k ∧ j = l then if i = j then c i else V ^ 2 else 0) +
        if i = l ∧ j = k ∧ i ≠ j then V ^ 2 else 0)
    (hc : ∀ i, c i ≤ C) (hV : 2 * V ^ 2 ≤ C) :
    ∫ ω, (projectionEstimator A (f + ε ω) - V) ^ 2 ∂μ ≤
      (2 * C * A.trace + 8 * V * projectionEnergy (A *ᵥ f)) / A.trace ^ 2 +
        (projectionEnergy (A *ᵥ f) / A.trace) ^ 2 := by
  rw [projection_mse_decomposition μ _ V
    (projection_estimator_memLp_two μ A hsym f ε hε hproducts),
    projection_estimator_expectation μ A hsym hidem hd.ne' f ε V hε hmean hsecond,
    add_sub_cancel_left]
  exact add_le_add
    (projection_estimator_variance_bound μ A hsym hidem hd f ε V C c hε hmean hsecond
      hproducts hcov hc hV) le_rfl
end

section
open Matrix
theorem multiPartial_zero_index (F : Covariate d → ℝ) :
    multiPartial F (fun _ => 0) = F := by
  have hflat : (List.finRange d).flatMap (fun _ => ([] : List (Fin d))) = [] :=
    by simp
  simp [multiPartial, hflat]

theorem euclideanNorm_eq_sqrt_energy (x : Covariate d) :
    euclideanNorm x = Real.sqrt (projectionEnergy x) := by
  grind [euclideanNorm, projectionEnergy, dotProduct]

theorem euclideanNorm_eq_zero_iff (x : Covariate d) :
    euclideanNorm x = 0 ↔ x = 0 := by
  rw [euclideanNorm_eq_sqrt_energy, Real.sqrt_eq_zero (projectionEnergy_nonneg x)]
  exact dotProduct_self_eq_zero

theorem euclideanNorm_pos_of_ne_zero (x : Covariate d) (hx : x ≠ 0) :
    0 < euclideanNorm x := by
  have hnonneg : 0 ≤ euclideanNorm x := by unfold euclideanNorm; positivity
  grind [euclideanNorm_eq_zero_iff]

/-- The model's actual Hölder seminorm gives its pointwise modulus,
using precisely the Euclidean distance in the manuscript. -/
theorem holderSeminorm_pointwise_bound (U G α H) (hH : 0 ≤ H)
    (hseminorm : holderSeminorm U G α ≤ ENNReal.ofReal H)
    (x y : Covariate d) (hx : x ∈ U) (hy : y ∈ U) :
    |G x - G y| ≤ H * euclideanNorm (x - y) ^ α := by
  by_cases hxy : x = y
  · subst y
    simp
    exact mul_nonneg hH (Real.rpow_nonneg (Real.sqrt_nonneg _) α)
  · have hraw : ENNReal.ofReal
        (|G x - G y| / euclideanNorm (x - y) ^ α) ≤ holderSeminorm U G α := by
      apply le_iSup_of_le ⟨x, hx⟩
      apply le_iSup_of_le ⟨y, hy⟩
      grind
    have hdist :=
      euclideanNorm_pos_of_ne_zero _ (sub_ne_zero.mpr hxy)
    exact (div_le_iff₀ (by positivity)).mp ((ENNReal.ofReal_le_ofReal_iff hH).mp (hraw.trans hseminorm))

/-- Every mixed partial counted in the model norm has the stated
uniform pointwise bound on the extension domain. -/
theorem holderNorm_derivative_bound (U F ℓ α H) (hH : 0 ≤ H)
    (hNorm : holderNorm U F ℓ α ≤ ENNReal.ofReal H)
    (γ : Fin d → Fin (ℓ + 1)) (hγ : ∑ i, (γ i).val ≤ ℓ)
    (x) (hx : x ∈ U) :
    |multiPartial F (fun i => (γ i).val) x| ≤ H := by
  have hpoint : ENNReal.ofReal |multiPartial F (fun i => (γ i).val) x| ≤
      derivativeSup U (multiPartial F fun i => (γ i).val) := by
    exact le_iSup (fun z : U => ENNReal.ofReal |multiPartial F _ z|) ⟨x, hx⟩
  have hterm : derivativeSup U (multiPartial F fun i => (γ i).val) ≤
      holderNorm U F ℓ α := by
    apply le_trans _ (le_add_right le_rfl)
    have ht := Finset.single_le_sum
      (fun δ _ => (bot_le : 0 ≤
        if ∑ i, (δ i).val ≤ ℓ then derivativeSup U (multiPartial F fun i => (δ i).val) else 0))
      (Finset.mem_univ γ)
    grind
  exact (ENNReal.ofReal_le_ofReal_iff hH).mp (by grind)

/-- The highest-order mixed partials counted by the model norm inherit
the actual Hölder modulus, without replacing the paper's norm. -/
theorem holderNorm_top_derivative_modulus (U F ℓ α H) (hH : 0 ≤ H)
    (hNorm : holderNorm U F ℓ α ≤ ENNReal.ofReal H)
    (γ : Fin d → Fin (ℓ + 1)) (hγ : ∑ i, (γ i).val = ℓ)
    (x y) (hx : x ∈ U) (hy : y ∈ U) :
    |multiPartial F (fun i => (γ i).val) x - multiPartial F (fun i => (γ i).val) y| ≤
      H * euclideanNorm (x - y) ^ α := by
  apply holderSeminorm_pointwise_bound U _ α H hH _ x y hx hy
  apply le_trans _ hNorm
  apply le_trans _ (le_add_left le_rfl)
  apply le_iSup_of_le γ
  grind

/-- The paper's actual admissibility norm bounds the regression values
uniformly on the design cube for every smoothness order. -/
theorem admissible_regression_value_bound (C θ) (hθ : Admissible C θ)
    (x) (hx : x ∈ unitCube d) : |θ.regression x| ≤ C.holderBound := by
  rcases hθ with ⟨_, _, _, _, ⟨F, hcube, _, hNorm⟩, _, _, _⟩
  simpa [multiPartial_zero_index, hcube x hx] using holderNorm_derivative_bound C.domain F C.order C.alpha C.holderBound
    C.holderBound_pos.le hNorm (fun _ => 0) (by simp) x (C.cube_subset hx)

/-- A cube of side length `h` has Euclidean diameter at most `sqrt(d) h`. -/
theorem euclideanNorm_le_coordinate_radius (x : Covariate d)
    (h) (hh : 0 ≤ h) (hx : ∀ i, |x i| ≤ h) :
    euclideanNorm x ≤ Real.sqrt d * h := by
  rw [euclideanNorm, Real.sqrt_le_iff]
  use by positivity
  rw [mul_pow]
  exact LE.le.trans_eq (by
      apply Finset.sum_le_sum
      intro i hi
      simpa using (sq_le_sq₀ (abs_nonneg _) hh).mpr (hx i)) (by simp)
end

section
open scoped ContDiff
namespace CoordinatePartialBridge

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Finite continuous differentiability suffices for interchange of the
first two true Fréchet derivative directions. -/
lemma iteratedFDeriv_swap_head {f : E → F}
    (hf : ContDiffAt ℝ (n+2 : ℕ) f x) (a b w) :
    iteratedFDeriv ℝ (n+2) f x (Fin.cons a (Fin.cons b w)) =
      iteratedFDeriv ℝ (n+2) f x (Fin.cons b (Fin.cons a w)) := by
  let g := fun y => iteratedFDeriv ℝ n f y w
  have hg : ContDiffAt ℝ 2 g x :=
    (ContinuousMultilinearMap.apply ℝ _ F w).contDiff.contDiffAt.comp x
      (hf.iteratedFDeriv_right (by simp [add_comm]))
  have hid a b : iteratedFDeriv ℝ _ f x (Fin.cons a (Fin.cons b w)) =
      fderiv ℝ (fderiv ℝ g) x a b := by
    rw [(hf.differentiableAt_iteratedFDeriv (by exact_mod_cast by simp)).iteratedFDeriv_succ_apply_left']
    simp
    have heq : (fun y => iteratedFDeriv ℝ _ f y (Fin.cons b w)) =ᶠ[𝓝 x]
        fun y => fderiv ℝ g y b := by
      filter_upwards [hf.eventually (by exact Ne.symm (ne_of_beq_false rfl))] with y hy
      exact (hy.differentiableAt_iteratedFDeriv (by exact_mod_cast by simp)).iteratedFDeriv_succ_apply_left'
    rw [heq.fderiv_eq]
    rw [fderiv_clm_apply (by fun_prop) (differentiableAt_const b)]
    simp
  rw [hid a b,hid b a]
  exact hg.isSymmSndFDerivAt (by simp) a b

lemma iteratedFDeriv_adjacent_swap (n) {f : E → F}
    (hf : ContDiffAt ℝ (n+1 : ℕ) f x) (i : Fin n) (v) :
    iteratedFDeriv ℝ _ f x (v ∘ Equiv.swap i.castSucc i.succ) =
      iteratedFDeriv ℝ _ f x v := by
  induction n generalizing x with
  | zero => grind
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · have heq : v ∘ Equiv.swap 0 1 =
          Fin.cons (v 1) (Fin.cons (v 0) (Fin.tail (Fin.tail v))) := by
        ext j
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
        all_goals rfl
      have hdecomp : Fin.cons (v 0) (Fin.cons (v 1) (Fin.tail (Fin.tail v))) = v := by
        rw [show v 1 = Fin.tail v 0 from rfl,Fin.cons_self_tail,Fin.cons_self_tail]
      simpa [heq, hdecomp] using
        iteratedFDeriv_swap_head hf (v 1) (v 0) (Fin.tail (Fin.tail v))
    · have hzero : (v ∘ Equiv.swap i.succ.castSucc i.succ.succ) 0 = v 0 := by
        rfl
      have htail : Fin.tail (v ∘ Equiv.swap i.succ.castSucc i.succ.succ) =
          Fin.tail v ∘ Equiv.swap i.castSucc i.succ := by
        funext j
        simp [Fin.tail]
        rw [← (Fin.succ_injective _).map_swap]
      have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ (n+1) f) x :=
        hf.differentiableAt_iteratedFDeriv (by exact_mod_cast by simp)
      rw [hd.iteratedFDeriv_succ_apply_left',hd.iteratedFDeriv_succ_apply_left',hzero,htail]
      have he : (fun y => iteratedFDeriv ℝ _ f y (Fin.tail v ∘ Equiv.swap i.castSucc i.succ)) =ᶠ[𝓝 x]
          fun y => iteratedFDeriv ℝ _ f y (Fin.tail v) := by
        filter_upwards [hf.eventually (by simp)] with y hy
        exact ih (hy.of_le (by simp)) i _
      rw [he.fderiv_eq]

/-- The actual q-th Fréchet derivative of a real C^q function is symmetric.
This uses finite differentiability and genuine adjacent transpositions,
rather than analytic regularity. -/
theorem iteratedFDeriv_comp_perm_finite {q : ℕ} {f : E → F}
    (hf : ContDiffAt ℝ q f x) (v) (σ : Equiv.Perm _) :
    iteratedFDeriv ℝ q f x (v ∘ σ) = iteratedFDeriv ℝ q f x v := by
  cases q with
  | zero => rfl
  | succ n =>
    let S : Submonoid (Equiv.Perm _) := {
      carrier := {p | ∀ v : Fin _ → E,
        iteratedFDeriv ℝ _ f x (v ∘ p) = iteratedFDeriv ℝ (n+1) f x v}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb v
        exact (hb _).trans (ha v) }
    have hgen : Set.range (fun i : Fin n => Equiv.swap i.castSucc i.succ) ⊆ S := by
      rintro p ⟨i,rfl⟩
      exact iteratedFDeriv_adjacent_swap n hf i
    exact Submonoid.closure_le.mpr hgen (by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      trivial) v

end CoordinatePartialBridge

/-- The sorted coordinate word used in the paper's mixed partial definition. -/
def coordinateWord (γ : Fin d → ℕ) :=
  (List.finRange d).flatMap fun i => List.replicate (γ i) i

/-- Coordinate directions of a finite word, with the word's actual length. -/
def wordBasis (w : List (Fin d)) : Fin w.length → Covariate d :=
  fun j => Pi.single (w.get j) 1

/-- Successive coordinate differentiation in the supplied order. -/
def partialWord (F : Covariate d → ℝ) (w : List _) :=
  w.foldl (fun G i => coordinatePartial i G) F

theorem wordBasis_cons (i) (w : List (Fin d)) :
    wordBasis (i :: w) = Fin.cons (Pi.single i 1) (wordBasis w) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  all_goals rfl

/-- Left folds add their latest differentiation direction at the head of
the true iterated derivative, hence the reversed word on the right. -/
theorem partialWord_eq_iteratedFDeriv (U)
    (hU : IsOpen U) (F) (ℓ : ℕ)
    (hf : ContDiffOn ℝ ℓ F U) (w) (hw : w.length ≤ ℓ)
    (x : Covariate d) (hx : x ∈ U) :
    partialWord F w x =
      iteratedFDeriv ℝ w.reverse.length F x (wordBasis w.reverse) := by
  induction w using List.reverseRecOn generalizing x with
  | nil => rfl
  | append_singleton w i ih =>
    have he : partialWord F w =ᶠ[𝓝 x]
        fun y => iteratedFDeriv ℝ w.reverse.length F y (wordBasis w.reverse) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      grind
    simp [partialWord]
    change fderiv ℝ (partialWord F w) x _ = _
    rw [he.fderiv_eq, List.reverse_append, List.reverse_singleton, List.singleton_append, wordBasis_cons]
    exact ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
        (by simp_all)).iteratedFDeriv_succ_apply_left' (m := Fin.cons _ (wordBasis w.reverse)).symm

theorem coordinateWord_length (γ : Fin d → ℕ) :
    (coordinateWord γ).length = ∑ i, γ i := by
  simp [coordinateWord]
  rfl

theorem coordinateWord_count (γ) (i : Fin d) :
    (coordinateWord γ).count i = γ i := by
  simp [coordinateWord, List.count_flatMap]
  rw [← List.sum_toFinset _ (List.nodup_finRange d)]
  simp [List.count_replicate]

theorem coordinate_counts_sum (w : List (Fin d)) :
    ∑ i, w.count i = w.length := by
  simpa using Multiset.sum_count_eq_card
    (m := (w : Multiset (Fin d))) (by simp)

theorem coordinate_fiber_card (σ) (i : Fin d) :
    Fintype.card {j : Fin q // σ j = i} = (List.ofFn σ).count i := by
  rw [Fintype.card_subtype, List.ofFn_eq_map]
  rw [List.count, List.countP_map, List.countP_eq_length_filter]
  rfl

theorem coordinate_tuple_perm_of_counts (σ τ : Fin q → Fin d)
    (hcount : ∀ i, (List.ofFn σ).count i = (List.ofFn τ).count i) :
    ∃ p : Equiv.Perm _, τ ∘ p = σ := by
  let e i : {j : Fin q // σ j = i} ≃ {j : Fin q // τ j = i} :=
    Fintype.equivOfCardEq (by rw [coordinate_fiber_card, coordinate_fiber_card, hcount i])
  exact ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩

theorem iteratedFDeriv_cast_order (h)
    (F : Covariate d → ℝ) (x v) :
    iteratedFDeriv ℝ a F x (fun j => v (Fin.cast h j)) =
      iteratedFDeriv ℝ b F x v := by
  cases h
  rfl

theorem fin_cast_inverse (h) (k : b = a) (j) :
    Fin.cast k (Fin.cast h j) = j := rfl

/-- Directions corresponding to a mixed partial, in the reverse order
required by its left-fold definition. -/
def multiIndexBasis (γ : Fin d → ℕ) : Fin (∑ i, γ i) → Covariate d :=
  fun j => wordBasis (coordinateWord γ).reverse
    (Fin.cast (by rw [List.length_reverse, coordinateWord_length]) j)

theorem multiPartial_eq_iteratedFDeriv (U)
    (hU : IsOpen U) (F) (ℓ : ℕ)
    (hf : ContDiffOn ℝ ℓ F U) (γ) (hγ : ∑ i, γ i ≤ ℓ)
    (x : Covariate d) (hx : x ∈ U) :
    multiPartial F γ x =
      iteratedFDeriv ℝ _ F x (multiIndexBasis γ) := by
  have hlen : (coordinateWord γ).reverse.length = ∑ i, γ i := by
    rw [List.length_reverse, coordinateWord_length]
  exact (partialWord_eq_iteratedFDeriv U hU F ℓ hf (coordinateWord γ)
    (by grind [coordinateWord_length]) x hx).trans (iteratedFDeriv_cast_order hlen F x (multiIndexBasis γ))

/-- Every ordering of coordinate directions represents the model's mixed
partial with the same multiplicities. -/
theorem iteratedFDeriv_coordinates_eq_multiPartial (U)
    (hU : IsOpen U) (F) (ℓ q : ℕ)
    (hf : ContDiffOn ℝ ℓ F U) (hq : q ≤ ℓ) (σ)
    (x : Covariate d) (hx : x ∈ U) :
    iteratedFDeriv ℝ q F x (fun j => Pi.single (σ j) 1) =
      multiPartial F (List.ofFn σ).count x := by
  let w := coordinateWord (List.ofFn σ).count
  have hlen : w.reverse.length = q := by
    simp [w, coordinateWord_length]
    rw [coordinate_counts_sum, List.length_ofFn]
  let τ := fun j => w.reverse.get (Fin.cast hlen.symm j)
  have hlist : List.ofFn τ = w.reverse := by
    rw [← List.ofFn_congr hlen w.reverse.get, List.ofFn_get]
  have hcount i : (List.ofFn σ).count i = (List.ofFn τ).count i := by
    rw [hlist, List.count_reverse, coordinateWord_count]
  obtain ⟨p, hp⟩ := coordinate_tuple_perm_of_counts σ τ hcount
  have hsym := CoordinatePartialBridge.iteratedFDeriv_comp_perm_finite
    ((hf.contDiffAt (hU.mem_nhds hx)).of_le (by gcongr))
    (fun j => Pi.single (τ j) 1) p
  have hvec : (fun j => Pi.single (τ j) 1) ∘ p =
      fun j => (Pi.single (σ j) 1 : Covariate d) := by
    funext j
    exact congrArg (fun i => Pi.single i _) (congrFun hp j)
  rw [hvec] at hsym
  have hpart := partialWord_eq_iteratedFDeriv U hU F ℓ hf w
    (by grind) x hx
  have hder : iteratedFDeriv ℝ w.reverse.length F x (wordBasis w.reverse) =
      iteratedFDeriv ℝ q F x fun j => Pi.single (τ j) 1 := by
    exact iteratedFDeriv_cast_order hlen F x fun j => Pi.single (τ j) 1
  rw [hder] at hpart
  exact hsym.trans hpart.symm

/-- The top ordered Fréchet contractions inherit the exact Euclidean
Hölder modulus in the model norm. -/
theorem ordered_coordinate_modulus (U)
    (hU : IsOpen U) (F) (ℓ : ℕ) (α H)
    (hH : 0 ≤ H) (hf : ContDiffOn ℝ ℓ F U)
    (hNorm : holderNorm U F ℓ α ≤ ENNReal.ofReal H)
    (σ : Fin ℓ → Fin d) (x y) (hx : x ∈ U) (hy : y ∈ U) :
    |iteratedFDeriv ℝ ℓ F x (fun j => Pi.single (σ j) 1) -
      iteratedFDeriv ℝ ℓ F y fun j => Pi.single (σ j) 1| ≤
      H * euclideanNorm (x - y) ^ α := by
  let γ : Fin d → Fin _ := fun i =>
    ⟨(List.ofFn σ).count i,
      lt_of_le_of_lt (by simpa using List.count_le_length (l := List.ofFn σ))
        (Nat.lt_succ_self ℓ)⟩
  rw [iteratedFDeriv_coordinates_eq_multiPartial U hU F ℓ ℓ hf le_rfl σ x hx,
    iteratedFDeriv_coordinates_eq_multiPartial U hU F ℓ ℓ hf le_rfl σ y hy]
  exact holderNorm_top_derivative_modulus U F ℓ α H hH hNorm γ
    (by simp [γ, coordinate_counts_sum]) x y hx hy
end

section
attribute [local instance] Classical.propDecidable
/-- The cell with precisely the observation indices in `s` inside the patch. -/
def designMembershipCell (n) (A : Set α) (s : Finset (Fin n)) :=
  Set.pi Set.univ fun i => if i ∈ s then A else Aᶜ

theorem design_membership_cell_iff (n A s) (x : Fin n → α) :
    x ∈ designMembershipCell n A s ↔ ∀ i, x i ∈ A ↔ i ∈ s := by
  grind [designMembershipCell]

theorem design_membership_cell_measurable [MeasurableSpace α]
    (n) (A : Set α) (hA : MeasurableSet A) (s) :
    MeasurableSet (designMembershipCell n A s) := by
  apply MeasurableSet.pi Set.countable_univ
  measurability

private theorem overlap_matrix_sum_bound [Fintype ι] (A : ι → ι → Prop)
    (hsym : ∀ i j, A i j ↔ A j i) (D) (e : ι → ℝ) (c : ι → ι → ℝ)
    (he : ∀ i, 0 ≤ e i) (hdegree : ∀ i, (Finset.univ.filter (A i)).card ≤ D)
    (hzero : ∀ i j, ¬A i j → c i j = 0)
    (hpair : ∀ i j, c i j ≤ 1 / 2 * (e i + e j)) :
    ∑ i, ∑ j, c i j ≤ D * ∑ i, e i := by
  have htranspose : (∑ i, ∑ j, if A i j then e j else 0) =
      ∑ i, ∑ j, if A i j then e i else 0 := by
    rw [Finset.sum_comm]
    grind
  have hrow : (∑ i, ∑ j, if A i j then e i else 0) ≤ D * ∑ i, e i := by
    rw [Finset.mul_sum]
    gcongr with i
    rw [← Finset.sum_filter]
    simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast hdegree i) (he i)
  calc
    _ ≤ ∑ i, ∑ j, (1 / 2 * (if A i j then e i else 0) +
        1 / 2 * if A i j then e j else 0) := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_le_sum (by grind)
    _ = 1 / 2 * (∑ i, ∑ j, if A i j then e i else 0) +
        1 / 2 * ∑ i, ∑ j, if A i j then e j else 0 := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := by linarith

/-- Bounded-degree covariance aggregation for actual finite-measure expectations. -/
theorem finite_overlap_variance_bound [Fintype Ω] [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (r : ι → Ω → ℝ) (A : ι → ι → Prop) (D)
    (hsym : ∀ i j, A i j ↔ A j i) (hdegree : ∀ i, (Finset.univ.filter (A i)).card ≤ D)
    (hzero : ∀ i j, ¬A i j → ∫ x, r i x * r j x ∂μ = 0) :
    ∫ x, (∑ i, r i x) ^ 2 ∂μ ≤ D * ∑ i, ∫ x, r i x ^ 2 ∂μ := by
  have hpair i j := by
    have h := integral_mono (μ := μ) (f := fun x => r i x * r j x)
      (g := fun x => 1 / 2 * (r i x ^ 2 + r j x ^ 2))
      Integrable.of_finite Integrable.of_finite fun x => by nlinarith [sq_nonneg (r i x - r j x)]
    rwa [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite] at h
  calc
    _ = ∫ x, ∑ i, ∑ j, r i x * r j x ∂μ := by
      congr 1
      funext x
      rw [pow_two, Fintype.sum_mul_sum]
    _ = _ := by
      rw [integral_finset_sum _ (by simp)]
      congr! with i
      rw [integral_finset_sum _ (by simp)]
    _ ≤ _ := overlap_matrix_sum_bound A hsym D _
      _ fun i => by positivity
      hdegree hzero hpair

/-- Local observables on disjoint response supports are independent under the
actual conditional product probability measure. -/
theorem finite_product_local_observables_independent (n μ) [∀ i, IsProbabilityMeasure (μ i)]
    (S T : Finset (Fin n)) (hST : Disjoint S T)
    (R : (S → Fin 3) → ℝ) (Q : (T → Fin 3) → ℝ) :
    IndepFun (fun y => R fun i => y i)
      (fun y : Fin n → Fin 3 => Q fun i => y i) (Measure.pi μ) := by
  have hi : iIndepFun _ (Measure.pi μ) :=
    iIndepFun_pi fun _ => measurable_id.aemeasurable
  exact (hi.indepFun_finset S T hST (by fun_prop)).comp (measurable_of_countable R) (measurable_of_countable Q)

/-- Centered local scores on disjoint supports are conditionally orthogonal.
Their independence is derived from the product response measure. -/
theorem finite_product_local_scores_orthogonal (n μ) [∀ i, IsProbabilityMeasure (μ i)]
    (S T : Finset (Fin n)) (hST : Disjoint S T)
    (R : (S → Fin 3) → ℝ) (Q : (T → Fin 3) → ℝ)
    (hR : ∫ y : Fin n → Fin 3, R fun i => y i ∂Measure.pi μ = 0) :
    ∫ y : Fin n → Fin 3, R (fun i => y i) * Q fun i => y i ∂Measure.pi μ = 0 := by
  rw [(finite_product_local_observables_independent n μ S T hST R Q).integral_fun_mul_eq_mul_integral
    (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aestronglyMeasurable, hR, zero_mul]

/-- The ternary response masses as an actual probability mass function on indices. -/
def ternaryIndexPMF (a f V ha) (hp : ∀ y, 0 ≤ ternaryMass a f V y) :=
  PMF.ofFintype (fun y => ENNReal.ofReal (ternaryMass a f V y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (by grind), ternary_normalized a f V ha]
    norm_num)

/-- The corresponding genuine conditional response probability measure. -/
def ternaryIndexMeasure (a f V ha hp) :=
  (ternaryIndexPMF a f V ha hp).toMeasure

instance ternaryIndexMeasure_isProbability (a f V : ℝ) (ha : a ≠ 0)
    (hp : ∀ y, 0 ≤ ternaryMass a f V y) : IsProbabilityMeasure (ternaryIndexMeasure a f V ha hp) :=
  PMF.toMeasure.isProbabilityMeasure _

theorem ternary_index_measure_singleton (a f V ha hp y) :
    (ternaryIndexMeasure a f V ha hp).real {y} = ternaryMass a f V y := by
  rw [measureReal_def, ternaryIndexMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
  exact ENNReal.toReal_ofReal (hp y)

/-- The conditional product measure has exactly the finite likelihood masses
used in the score construction. -/
theorem ternary_index_product_singleton (n a V) (f : Fin n → ℝ) (ha)
    (hp : ∀ i y, 0 ≤ ternaryMass a _ V y) (y) :
    (Measure.pi fun i => ternaryIndexMeasure a (f i) V ha (hp i)).real {y} =
      ∏ i, ternaryMass a (f i) V (y i) := by
  have heq : {y} = Set.pi Set.univ fun i => {y i} := by
    grind
  rw [measureReal_def, heq, Measure.pi_pi, ENNReal.toReal_prod]
  congr! with i
  exact ternary_index_measure_singleton a _ V ha _ _

/-- Finite score expectations agree exactly with integrals under the actual
conditional response product measure. -/
theorem ternary_index_product_integral (n a V) (f : Fin n → ℝ) (ha)
    (hp : ∀ i y, 0 ≤ ternaryMass a _ V y) (F : (Fin n → Fin 3) → ℝ) :
    ∫ y, F y ∂Measure.pi (fun i => ternaryIndexMeasure a (f i) V ha (hp i)) =
      ∑ y, (∏ i, ternaryMass a (f i) V (y i)) * F y := by
  rw [integral_fintype Integrable.of_finite]
  simp_rw [ternary_index_product_singleton, smul_eq_mul]

/-- Extend a local response tuple by the zero response index outside its support. -/
def extendPatchResponses (n) (S : Finset (Fin n)) (y : S → Fin 3) : Fin n → Fin 3 :=
  fun i => if hi : i ∈ S then y ⟨i, hi⟩ else 1

end

/-- Uniform numerical guards for the one-dimensional ternary variance path. -/
structure ParametricTernaryConstants {d : ℕ} (C : ModelConstants d) where
  a : ℝ
  l : ℝ
  r : ℝ
  cf : ℝ
  Cf : ℝ
  delta : ℝ
  a_pos : 0 < a
  l_pos : 0 < l
  lower_le : C.varianceLower ≤ l
  interval : l < r
  upper_le : r ≤ C.varianceUpper
  variance_lt_square : r < a ^ 2
  fourth_le : a ^ 2 * r ≤ C.fourthBound
  cf_pos : 0 < cf
  Cf_pos : 0 < Cf
  mass_lower : ∀ V ∈ Icc l r, ∀ y : Fin 3, cf ≤ ternaryMass a 0 V y
  derivative_bound : ∀ y : Fin 3, |3 * ternaryVarianceDerivative a y| ≤ Cf
  delta_pos : 0 < delta
  delta_interval : delta ≤ (r - l) / 4
  delta_score : Cf ^ 2 * delta ^ 2 / cf ≤ 1 / 4

namespace ParametricTernaryConstants

variable {d : ℕ} {C : ModelConstants d} (P : ParametricTernaryConstants C)

def varianceMinus (n : ℕ) := (P.l + P.r) / 2 - P.delta / Real.sqrt n

def variancePlus (n : ℕ) := (P.l + P.r) / 2 + P.delta / Real.sqrt n

theorem separation (n) :
    P.variancePlus n - P.varianceMinus n = 2 * P.delta / Real.sqrt n := by
  unfold varianceMinus variancePlus
  ring

end ParametricTernaryConstants

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A centered square-integrable error has variance equal to its second moment. -/
theorem centered_variance_eq_second_moment [IsProbabilityMeasure μ]
     (hε : MemLp ε 2 μ) (hmean : ∫ ω, ε ω ∂μ = 0) :
    variance ε μ = ∫ ω, ε ω ^ 2 ∂μ := by
  simpa [hmean] using variance_eq_sub hε

/-- The conditional second-moment identity, on a fixed conditional probability
space: an error of mean zero and second moment `V` gives `E Y² = f² + V`. -/
theorem response_second_moment_of_centered_error [IsProbabilityMeasure μ]
     (hε : MemLp ε 2 μ) (hmean : ∫ ω, ε ω ∂μ = 0)
     (hsecond : ∫ ω, ε ω ^ 2 ∂μ = V) (f : ℝ) :
    ∫ ω, (f + ε ω) ^ 2 ∂μ = f ^ 2 + V := by
  have hY : MemLp (fun ω => f + ε ω) 2 μ := (memLp_const f).add hε
  have hmY : ∫ ω, f + ε ω ∂μ = f := by
    rw [integral_add (integrable_const f) (hε.integrable (by norm_num)), hmean]
    simp
  have hvε : variance ε μ = V := by
    rw [centered_variance_eq_second_moment hε hmean, hsecond]
  have hvY : variance (fun ω => f + ε ω) μ = V := by
    rw [variance_const_add hε.aestronglyMeasurable f, hvε]
  have heq := variance_eq_sub hY
  change variance _ μ =
    ∫ ω, (f + ε ω) ^ 2 ∂μ - (∫ ω, f + ε ω ∂μ) ^ 2 at heq
  grind

/-- The fourth-moment Jensen inequality. The `MemLp` hypothesis on the square
is exactly square integrability of the second-moment random variable. -/
theorem second_moment_sq_le_fourth_moment [IsProbabilityMeasure μ]
    {ε : Ω → ℝ} (hεsq : MemLp (fun ω => ε ω ^ 2) 2 μ) :
    (∫ ω, ε ω ^ 2 ∂μ) ^ 2 ≤ ∫ ω, ε ω ^ 4 ∂μ := by
  have hn := variance_nonneg (fun ω => ε ω ^ 2) μ
  rw [variance_eq_sub hεsq] at hn
  have heq : (fun ω => (ε ω ^ 2) ^ 2) = (fun ω => ε ω ^ 4) := by
    ring
  simp_all
end

def ternaryMeasure (a f V) :=
  ∑ y : Fin 3, ENNReal.ofReal (ternaryMass a f V y) •
    Measure.dirac (ternaryValue a y)

theorem ternaryMeasure_integrable (a f V) (g : ℝ → ℝ) :
    Integrable g (ternaryMeasure a f V) := by
  apply integrable_finset_sum_measure.mpr
  intro y hy
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem ternaryMeasure_isProbability (a f V) (ha : a ≠ 0)
    (hp : ∀ y, 0 ≤ ternaryMass a f V y) :
    IsProbabilityMeasure (ternaryMeasure a f V) := by
  constructor
  simp [ternaryMeasure]
  rw [← ENNReal.ofReal_sum_of_nonneg (by grind), ternary_normalized a f V ha]
  simp

theorem ternaryMeasure_integral (a f V)
    (hp : ∀ y, 0 ≤ ternaryMass a f V y) (g) :
    ∫ y, g y ∂ternaryMeasure a f V = ternaryExpectation a f V g := by
  unfold ternaryMeasure
  rw [integral_finset_sum_measure]
  · simp [ENNReal.toReal_ofReal (hp _), ternaryExpectation]
  · intro y hy
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem ternaryMeasure_mean (a f V) (ha : a ≠ 0)
    (hp : ∀ y, 0 ≤ ternaryMass a f V y) :
    ∫ y, y ∂ternaryMeasure a f V = f := by
  rw [ternaryMeasure_integral a f V hp]
  exact ternary_mean a f V ha

theorem ternaryMeasure_variance (a f V) (ha : a ≠ 0)
    (hp : ∀ y, 0 ≤ ternaryMass a f V y) :
    ∫ y, (y - f) ^ 2 ∂ternaryMeasure a f V = V := by
  rw [ternaryMeasure_integral a f V hp]
  exact ternary_variance a f V ha

theorem ternaryMeasure_fourthMoment (a f V) (ha : a ≠ 0)
    (hp : ∀ y, 0 ≤ ternaryMass a f V y) :
    ∫ y, (y - f) ^ 4 ∂ternaryMeasure a f V =
      a ^ 2 * V + (6 * V - 3 * a ^ 2) * f ^ 2 + 3 * f ^ 4 := by
  rw [ternaryMeasure_integral a f V hp]
  exact ternary_fourth_central_moment a f V ha

theorem unitCube_eq_pi (d) :
    unitCube d = Set.univ.pi fun _ => Set.Icc 0 1 := by
  grind [unitCube]

theorem cubeVolume_univ (d) : cubeVolume d Set.univ = 1 := by
  rw [cubeVolume, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, unitCube_eq_pi,
    volume_pi, Measure.pi_pi]
  simp

theorem cubeVolume_isProbability (d) : IsProbabilityMeasure (cubeVolume d) :=
  ⟨cubeVolume_univ d⟩

theorem multiPartial_zero (γ) :
    multiPartial (fun _ : Covariate d => 0) γ = 0 := by
  have hc i : coordinatePartial i (fun _ : Covariate d => 0) = 0 := by
    funext x
    simp [coordinatePartial]
  unfold multiPartial
  generalize (List.finRange d).flatMap _ = xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
      rw [List.foldl_cons, hc]
      convert ih using 1

theorem holderNorm_zero (U ℓ α) :
    holderNorm U (fun _ : Covariate d => 0) ℓ α = 0 := by
  simp [holderNorm, multiPartial_zero, derivativeSup, holderSeminorm]

def uniformZeroParameter (d a V) (ha : a ≠ 0)
    (hp : ∀ y, 0 ≤ ternaryMass a 0 V y) : RegressionParameter d := by
  letI := ternaryMeasure_isProbability a 0 V ha hp
  exact {
    density := fun _ => 1
    regression := fun _ => 0
    variance := V
    errors := Kernel.const _ (ternaryMeasure a 0 V)
    errors_markov := inferInstance }

theorem uniformZeroParameter_admissible (C a V) (ha : 0 < a) (hV : C.varianceLower ≤ V)
    (hVupper : V ≤ C.varianceUpper) (hVa : V < a ^ 2)
    (hfourth : a ^ 2 * V ≤ C.fourthBound) :
    ∃ θ : RegressionParameter d, Admissible C θ ∧ θ.variance = V := by
  have hVp := C.varianceLower_pos.trans_le hV
  have hp : ∀ y, 0 ≤ ternaryMass a 0 V y := by
    apply fun y => (ternary_mass_positive a 0 V ha (by linarith)
      (by simp_all) y).le
  let θ := uniformZeroParameter d a V ha.ne' hp
  refine ⟨θ, ?_, rfl⟩
  refine ⟨measurable_const, measurable_const, ?_, ?_, ?_, hV, hVupper, ?_⟩
  · exact Filter.Eventually.of_forall fun x =>
      ⟨C.densityLower_lt_one.le, C.one_lt_densityUpper.le⟩
  · simp only [θ, uniformZeroParameter, ENNReal.ofReal_one, lintegral_const, one_mul]
    exact cubeVolume_univ d
  · use fun _ => 0, fun _ _ => rfl, contDiffOn_const
    rw [holderNorm_zero]
    simp
  · apply Filter.Eventually.of_forall
    simp [θ, uniformZeroParameter]
    refine ⟨ternaryMeasure_integrable a 0 V _, ternaryMeasure_integrable a 0 V _,
      ternaryMeasure_integrable a 0 V _, ternaryMeasure_mean a 0 V ha.ne' hp, ?_, ?_⟩
    all_goals grind [ternaryMeasure_variance, ternaryMeasure_fourthMoment]

/-- The conditional fourth-moment constraint gives the effective variance bound. -/
theorem admissible_variance_sq_le_fourth (C)
    (θ : RegressionParameter d) (hθ : Admissible C θ) :
    θ.variance ^ 2 ≤ C.fourthBound := by
  letI := designLaw_isProbability C θ hθ
  obtain ⟨x, hx⟩ := hθ.2.2.2.2.2.2.2.exists
  have hi4' : Integrable (fun u => (u ^ 2) ^ 2) (θ.errors x) := by
    grind
  have hj := second_moment_sq_le_fourth_moment ((memLp_two_iff_integrable_sq (by fun_prop)).mpr hi4')
  grind

theorem admissible_variance_effective_interval (C)
    (θ : RegressionParameter d) (hθ : Admissible C θ) :
    θ.variance ∈ Icc C.varianceLower (min C.varianceUpper (Real.sqrt C.fourthBound)) := ⟨hθ.2.2.2.2.2.1, le_min hθ.2.2.2.2.2.2.1
    (Real.le_sqrt_of_sq_le (admissible_variance_sq_le_fourth C θ hθ))⟩

theorem effective_variance_interval_nondegenerate (C : ModelConstants d) :
    C.varianceLower < min C.varianceUpper (Real.sqrt C.fourthBound) := by
  apply lt_min C.variance_interval
  have he := Real.sq_sqrt ((sq_nonneg _).trans_lt C.fourth_margin).le
  nlinarith [Real.sqrt_nonneg C.fourthBound, C.fourth_margin]

end NearlyMinimax
