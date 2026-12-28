/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
-/
module

public import BergmanWeakType.Domain
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Polynomial.Fourier
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # Weak type constants of Bergman projections -/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Real Filter Topology
open scoped ENNReal
namespace BergmanWeakType
variable {α e r s t x y M R : ℝ} {a b c p w z ζ : ℂ} {C l : ENNReal} {Ω : Set ℂ} {K : ℂ → ℂ → ℂ} {f h : ℂ → ℂ} {μ ν : Measure ℂ} {X : Type*} [MeasurableSpace X] {ρ : Measure X} {g : X → ℂ}

/-! ## The potential of the circle -/

instance : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- normalized arc length on the circle -/
abbrev σ : Measure (AddCircle (2 * π)) := AddCircle.haarAddCircle

/-- Parseval's identity for absolutely convergent series -/
lemma parseval {a : ℕ → ℂ} (ha : Summable (‖a ·‖)) :
    HasSum (‖a ·‖ ^ 2) (∫ t, ‖∑' n, a n * (t.toCircle : ℂ) ^ n‖ ^ 2 ∂σ) := by
  have h (N : ℕ) : ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 = ∫ t, ‖∑ n ∈ Finset.range N, a n * (t.toCircle : ℂ) ^ n‖ ^ 2 ∂σ := by
    have := (orthonormal_fourier (T := 2 * π).comp _ Nat.cast_injective).inner_sum a a (.range N)
    simp_rw [Function.comp_apply, ← map_smul, ← map_sum, ContinuousMap.inner_toLp] at this
    simpa [AddCircle.toCircle_nsmul, ← Complex.ofReal_inj, ← integral_complex_ofReal, ← Complex.mul_conj', mul_comm] using! this.symm
  rw [hasSum_iff_tendsto_nat_of_nonneg fun _ ↦ by positivity]
  simp_all
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (∑' n, ‖a n‖) ^ 2) (by fun_prop) (by simp) (fun N ↦ .of_forall fun t ↦ ?_)
    (.of_forall fun t ↦ (Summable.of_norm (by simpa)).hasSum.tendsto_sum_nat.norm.pow 2)
  simp
  gcongr
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ by simp).trans (ha.sum_le_tsum _ fun _ _ ↦ by positivity))

/-- coefficients of `(1 - x) ^ (-a)` -/
def co (a : ℝ) (n : ℕ) : ℝ := (∏ j ∈ Finset.range n, (a + j)) / n.factorial

lemma co_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < co a n :=
  div_pos (by positivity) (by positivity)

lemma co_lim (hα : -1 < α) : Tendsto (fun n ↦ co (1 + α / 2) n ^ 2 / co (α + 1) n) atTop (𝓝 (gammaConstant α)) := by
  have hs : 0 < 1 + α / 2 := by linarith
  rw [← tendsto_add_atTop_iff_nat 1]
  have := (tendsto_natCast_div_add_atTop (1 : ℝ)).mul ((GammaSeq_tendsto_Gamma (α + 1)).div ((GammaSeq_tendsto_Gamma (1 + α / 2)).pow 2) (by positivity))
  simp_all
  refine this.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  have hn : (0 : ℝ) < n := by positivity
  have h3 : (n : ℝ) ^ (α + 1) * n = (n ^ (1 + α / 2)) ^ 2 := by
    rw [← rpow_add_one hn.ne', ← rpow_mul_natCast hn.le]
    ring_nf
  simp [co, GammaSeq, Nat.factorial_succ, div_pow, mul_pow, ← h3]
  field_simp

lemma co_le (hα : -1 < α) (n : ℕ) : co (1 + α / 2) n ^ 2 ≤ gammaConstant α * co (α + 1) n := by
  have hb : 0 < α + 1 := by linarith
  have h n := co_pos hb n
  rw [← div_le_iff₀ (h n)]
  refine (monotone_nat_of_le_succ fun n ↦ ?_).ge_of_tendsto (co_lim hα) n
  have h5 (a : ℝ) : co a (n + 1) = co a n * (a + n) / (n + 1) := by
    simp [co, Nat.factorial_succ, Finset.prod_range_succ]
    grind
  have := h n
  rw [h5, h5]
  field_simp
  nlinarith [mul_nonneg (sq_nonneg α) (by linarith)]

@[fun_prop] lemma star_meas : Measurable (star : ℂ → ℂ) := continuous_star.measurable

@[fun_prop] lemma circle_meas : Measurable (AddCircle.toCircle : AddCircle (2 * π) → Circle) := AddCircle.continuous_toCircle.measurable

@[fun_prop] lemma kernel_meas : Measurable fun p : ℂ × ℂ ↦ weightedKernel α p.1 p.2 := by
  unfold weightedKernel
  fun_prop

lemma norm_kernel (z w : ℂ) : ‖weightedKernel α z w‖ = ‖1 - z * star w‖ ^ (-(α + 2)) := by
  rw [weightedKernel, ← Complex.norm_cpow_real]
  simp

/-- potential of the measure `ρ` at the points `g i` -/
def pot (α : ℝ) (ρ : Measure X) (g : X → ℂ) (z : ℂ) : ENNReal := ∫⁻ i, ‖weightedKernel α z (g i)‖ₑ ∂ρ

@[fun_prop] lemma pot_meas [SFinite ρ] (hg : Measurable g) : Measurable (pot α ρ g) := by unfold pot; fun_prop

/-- circular mean of the kernel -/
abbrev phi (α : ℝ) : ℂ → ENNReal := pot α σ fun t ↦ t.toCircle

section
variable (hz : ‖z‖ < 1)
include hz

lemma co_sum (a : ℝ) : HasSum (fun n ↦ (co a n : ℂ) * z ^ n) ((1 - z) ^ (-a : ℂ)) := by
  have h (n : ℕ) : co a n = Ring.choose (a + n - 1) n := by
    rw [co, div_eq_iff (by positivity), mul_comm, ← Ring.multichoose_eq, ← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer, Polynomial.ascPochhammer_smeval_eq_eval]
    induction n <;> simp_all [ascPochhammer_succ_eval, Finset.prod_range_succ]
  simpa [h, Complex.cpow_neg, FormalMultilinearSeries.ofScalars, Complex.ofReal_choose] using
    (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero a).hasSum (by simpa [enorm_eq_nnnorm])

lemma real_sum (a : ℝ) : HasSum (fun n ↦ co a n * (‖z‖ ^ 2) ^ n) ((1 - ‖z‖ ^ 2) ^ (-a)) := by
  have h : ‖z‖ ^ 2 < 1 := by simpa
  rw [← Complex.hasSum_ofReal, Complex.ofReal_cpow (by linarith)]
  simpa using co_sum (by simpa) a

lemma phi_sum : HasSum (fun n ↦ co (1 + α / 2) n ^ 2 * (‖z‖ ^ 2) ^ n) (∫ t, ‖weightedKernel α z t.toCircle‖ ∂σ) := by
  have h (t : AddCircle (2 * π)) := co_sum (z := star z * t.toCircle) (by simpa) (1 + α / 2)
  have h1 (t : AddCircle (2 * π)) : ‖weightedKernel α z t.toCircle‖ = ‖∑' n, co (1 + α / 2) n * star z ^ n * (t.toCircle : ℂ) ^ n‖ ^ 2 := by
    simp_rw [mul_assoc, ← mul_pow, (h t).tsum_eq]
    rw [norm_kernel, ← norm_star, ← Complex.ofReal_neg, Complex.norm_cpow_real, ← rpow_mul_natCast (norm_nonneg _)]
    simp
    ring_nf
  simp_all
  simpa [mul_pow, ← pow_mul, mul_comm] using parseval (a := fun n ↦ co (1 + α / 2) n * star z ^ n) (by simpa using (h 0).summable.norm)

lemma slit (hw : ‖w‖ ≤ 1) : 1 - z * star w ∈ Complex.slitPlane := by
  rw [sub_eq_add_neg]
  exact Complex.mem_slitPlane_of_norm_lt_one (by simp; nlinarith [norm_nonneg z])

lemma phi_eq : phi α z = ENNReal.ofReal (∫ t, ‖weightedKernel α z t.toCircle‖ ∂σ) :=
  (ofReal_integral_norm_eq_lintegral_enorm (Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.2 fun t ↦ by
    unfold weightedKernel
    fun_prop (disch := exact slit hz (by simp))) (.of_compactSpace _))).symm

lemma phi_ne_top : phi α z ≠ ⊤ := by simp [phi_eq hz]

lemma one_le_phi : 1 ≤ phi α z := by
  rw [phi_eq hz, ENNReal.one_le_ofReal]
  simpa [co] using le_hasSum (phi_sum (α := α) hz) 0 fun _ _ ↦ by positivity

lemma phi_ne_zero : phi α z ≠ 0 := (one_pos.trans_le (one_le_phi hz)).ne'

lemma phi_mono (h : ‖w‖ ≤ ‖z‖) : phi α w ≤ phi α z := by
  rw [phi_eq hz, phi_eq (h.trans_lt hz)]
  exact ENNReal.ofReal_le_ofReal (hasSum_le (fun n ↦ by gcongr) (phi_sum (h.trans_lt hz)) (phi_sum hz))

lemma phi_rad (h : ‖w‖ = ‖z‖) : phi α w = phi α z := (phi_mono hz h.le).antisymm (phi_mono (h.trans_lt hz) h.ge)

lemma phi_lt (hα : -1 < α) (h : ‖w‖ < ‖z‖) : phi α w < phi α z := by
  have := co_pos (a := 1 + α / 2) (by linarith) 1
  rw [phi_eq hz, phi_eq (h.trans hz), ENNReal.ofReal_lt_ofReal_iff (by simpa [phi_eq hz] using one_pos.trans_le (one_le_phi hz))]
  exact hasSum_lt (fun n ↦ by gcongr) (by gcongr) (phi_sum (h.trans hz)) (phi_sum hz)

lemma phi_cont : ContinuousAt (phi α) z := by
  obtain ⟨s, h, h1⟩ := exists_between hz
  have hs : ‖(s : ℂ)‖ = s := by simpa using (norm_nonneg z).trans h.le
  have hb {w : ℂ} (hw : w ∈ closedBall 0 s) := (mem_closedBall_zero_iff.1 hw).trans_lt h1
  refine ((ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_tsum (fun n ↦ ?_) (phi_sum (α := α) (hs.trans_lt h1)).summable fun n w hw ↦ ?_)).congr fun w hw ↦
    (phi_eq (hb hw)).trans (congrArg _ (phi_sum (hb hw)).tsum_eq.symm)).continuousAt (closedBall_mem_nhds_of_mem (by simpa))
  · fun_prop
  · simp_all
    gcongr

lemma phi_le (hα : -1 < α) : phi α z ≤ ENNReal.ofReal (gammaConstant α * (1 - ‖z‖ ^ 2) ^ (-(α + 1))) := by
  rw [phi_eq hz]
  exact ENNReal.ofReal_le_ofReal (hasSum_le (fun n ↦ by rw [← mul_assoc]; gcongr; exact co_le hα n) (phi_sum hz) ((real_sum hz _).mul_left _))

end

/-- sharpness near the boundary -/
lemma le_phi (hα : -1 < α) (hx : x < gammaConstant α) : ∃ M : NNReal, ∀ z : ℂ, ‖z‖ < 1 → ENNReal.ofReal (x * (1 - ‖z‖ ^ 2) ^ (-(α + 1))) ≤ phi α z + M := by
  have hd : Summable fun n ↦ max 0 (x * co (α + 1) n - co (1 + α / 2) n ^ 2) := summable_zero.of_norm_bounded_eventually_nat (((co_lim hα).eventually_const_lt hx).mono fun n hn ↦ by
    rw [lt_div_iff₀ (co_pos (by linarith) n)] at hn
    simp [hn.le])
  refine ⟨_, fun z hz ↦ ((ENNReal.ofReal_le_ofReal (hasSum_le (fun n ↦ ?_) ((real_sum hz _).mul_left x) ((phi_sum hz).add hd.hasSum))).trans ENNReal.ofReal_add_le).trans_eq (by rw [phi_eq hz]; rfl)⟩
  nlinarith [mul_le_mul (le_max_right 0 (x * co (α + 1) n - co (1 + α / 2) n ^ 2)) (pow_le_one₀ (n := n) (sq_nonneg ‖z‖) (pow_le_one₀ (norm_nonneg z) hz.le)) (by positivity) (by simp)]

/-! ## The minimum principle -/

/-- circular mean of the truncated potential -/
def cap (α : ℝ) (ν : Measure ℂ) (l : ENNReal) (z : ℂ) : ENNReal := ∫⁻ t, min (l * phi α z) (pot α ν id (t.toCircle * z)) ∂σ

@[fun_prop] lemma cap_meas [SFinite ν] : Measurable (cap α ν l) := by unfold cap; fun_prop

lemma rot (g : ℂ → ENNReal) (z : ℂ) : ∫⁻ t, g (t.toCircle * z) ∂σ = ∫⁻ t, g (t.toCircle * ‖z‖) ∂σ := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [← lintegral_add_right_eq_self (fun t : AddCircle _ ↦ g (t.toCircle * ‖z‖)) (z.arg : AddCircle _)]
  simp [AddCircle.toCircle_add, AddCircle.toCircle_apply_mk, mul_assoc, mul_comm, mul_left_comm]

/-- Fatou's lemma as lower semicontinuity -/
lemma lsc {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y] {F : Y → X → ENNReal} (hF : ∀ y, AEMeasurable (F y) ρ) {S : Set Y} {y : Y}
    (h : ∀ᵐ i ∂ρ, LowerSemicontinuousWithinAt (F · i) S y) : LowerSemicontinuousWithinAt (fun y ↦ ∫⁻ i, F y i ∂ρ) S y := fun _ hb ↦
  eventually_lt_of_lt_liminf (hb.trans_le ((lintegral_mono_ae (h.mono fun _ hi ↦ hi.le_liminf)).trans (lintegral_liminf_le' hF)))

/-- disc automorphism -/
def mob (z ζ : ℂ) : ℂ := (z + ζ) / (1 + star z * ζ)

@[fun_prop] lemma mob_meas : Measurable (mob z) := by unfold mob; fun_prop

/-- weighted arc length on the hyperbolic circle with centre `p` -/
def hyp (α : ℝ) (p a : ℂ) : Measure ℂ := (σ.withDensity fun t ↦ ‖weightedKernel α (-star p * a) t.toCircle‖ₑ).map fun t ↦ mob p (a * star (t.toCircle : ℂ))

instance : SFinite (hyp α p a) := by unfold hyp; infer_instance

section
variable (hz : ‖z‖ < 1)
include hz

lemma mob_ne (hζ : ‖ζ‖ ≤ 1) : 1 + star z * ζ ≠ 0 := by
  simpa using Complex.slitPlane_ne_zero (slit (z := -star z) (w := star ζ) (by simpa) (by simpa))

lemma mob_sq (hζ : ‖ζ‖ ≤ 1) : ‖mob z ζ‖ ^ 2 = 1 - (1 - ‖z‖ ^ 2) * (1 - ‖ζ‖ ^ 2) / ‖1 + star z * ζ‖ ^ 2 := by
  have := pow_ne_zero 2 (norm_ne_zero_iff.2 (mob_ne hz hζ))
  rw [mob, norm_div, div_pow, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq this]
  simp [Complex.sq_norm, Complex.normSq_apply]
  ring

lemma mob_eq (hζ : ‖ζ‖ = 1) : ‖mob z ζ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) one_pos.le, mob_sq hz hζ.le, hζ]
  simp

lemma mob_le (hζ : ‖ζ‖ ≤ 1) : ‖mob z ζ‖ ≤ 1 := by
  have h {z : ℂ} (hz : ‖z‖ ≤ 1) := sub_nonneg.2 (pow_le_one₀ (n := 2) (norm_nonneg z) hz)
  rw [← sq_le_one_iff₀ (norm_nonneg _), mob_sq hz hζ]
  exact sub_le_self 1 (div_nonneg (mul_nonneg (h hz.le) (h hζ)) (by positivity))

lemma cap_rad (h : ‖w‖ = ‖z‖) : cap α ν l w = cap α ν l z := by
  rw [cap, cap, phi_rad hz h, rot fun ζ ↦ min _ _, h, ← rot fun ζ ↦ min _ _]

lemma quot_lsc [SFinite ν] (hν : ∀ᵐ w ∂ν, ‖w‖ ≤ 1) (hl : l ≠ ⊤) {S : Set ℂ} : LowerSemicontinuousWithinAt (fun ζ ↦ (cap α ν l ζ + C) / phi α ζ) S z := by
  have h1 w (hw : ‖w‖ ≤ 1) (t : AddCircle (2 * π)) : ContinuousAt (fun z ↦ weightedKernel α (t.toCircle * z) w) z := by
    unfold weightedKernel
    fun_prop (disch := exact slit (by simpa) hw)
  have h2 := phi_cont (α := α) hz
  have h3 : LowerSemicontinuousWithinAt (cap α ν l) S z := lsc (fun _ ↦ by fun_prop) (.of_forall fun t ↦ .inf ((ENNReal.continuous_const_mul hl).continuousAt.comp h2).continuousWithinAt.lowerSemicontinuousWithinAt
    (lsc (fun _ ↦ by fun_prop) (hν.mono fun w hw ↦ (h1 w hw t).enorm.continuousWithinAt.lowerSemicontinuousWithinAt)))
  exact lowerSemicontinuousWithinAt_iff_le_liminf.2 ((mul_le_mul' (h3.add lowerSemicontinuousWithinAt_const).le_liminf h2.inv.continuousWithinAt.lowerSemicontinuousWithinAt.le_liminf).trans ENNReal.le_liminf_mul)

/-- Möbius covariance -/
lemma avg [SFinite ρ] (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) (hg : Measurable g) (h : ∀ᵐ i ∂ρ, ‖g i‖ ≤ 1) :
    ∫⁻ ζ, pot α ρ g (c * ζ) ∂hyp α z a = ∫⁻ i, ‖weightedKernel α (c * z) (g i)‖ₑ * phi α (a * mob (-star z) (c * star (g i))) ∂ρ := by
  rw [hyp, lintegral_map (by fun_prop) (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  simp_rw [Pi.mul_apply, pot, ← lintegral_const_mul' _ _ enorm_ne_top]
  rw [lintegral_lintegral_swap (by fun_prop)]
  refine lintegral_congr_ae (h.mono fun i hi ↦ lintegral_congr fun t ↦ ?_)
  have h1 := mob_ne hz (ζ := a * star (t.toCircle : ℂ))
  have h2 := mob_ne (z := -star z) (by simpa) (ζ := c * star _) (by simpa [hc])
  rw [← enorm_mul, ← enorm_mul, enorm_eq_iff_norm_eq, norm_mul, norm_mul]
  simp only [norm_kernel, ← mul_rpow (norm_nonneg _) (norm_nonneg _), ← norm_mul]
  ring_nf
  simp [mob] at *
  grind

/-- Minimum principle: the circular means of the truncated quotients decrease with the radius. -/
lemma cap_anti (hα : -1 < α) [IsFiniteMeasure ν] (hν : ∀ᵐ w ∂ν, ‖w‖ ≤ 1) (hl : l ≠ ⊤) (h : ‖w‖ ≤ ‖z‖) :
    cap α ν l z / phi α z ≤ cap α ν l w / phi α w := by
  have hb {ζ : ℂ} (hζ : ζ ∈ closedBall 0 ‖z‖) : ‖ζ‖ < 1 := (mem_closedBall_zero_iff.1 hζ).trans_lt hz
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨y, hy, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨z, by simp⟩ (isCompact_closedBall _ _) fun ζ hζ ↦ quot_lsc (hb hζ) hν hl
  simp only [isMinOn_iff] at hmin
  have hy1 := hb hy
  obtain hyz | hyz := (mem_closedBall_zero_iff.1 hy).eq_or_lt
  · rw [← phi_rad hz hyz, ← cap_rad hz hyz]
    refine (ENNReal.div_le_div_right le_self_add _).trans ((hmin w (by simpa)).trans ?_)
    rw [ENNReal.add_div]
    exact add_le_add_right (ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' (one_le_phi (h.trans_lt hz)))) _
  exfalso
  obtain ⟨δ, hδ, hZ⟩ := eventually_nhds_iff_ball.1 ((ContinuousAt.norm (by unfold mob; fun_prop (disch := simp)) : ContinuousAt (‖mob y ·‖) 0).eventually_lt continuousAt_const (by simpa [mob]))
  obtain ⟨a, ha0, ha⟩ := NormedField.exists_norm_lt ℂ (lt_min hδ one_pos)
  obtain ⟨ha, ha1⟩ := lt_min_iff.1 ha
  replace hZ : ∀ᵐ ζ ∂hyp α y a, ζ ∈ closedBall 0 ‖z‖ := (ae_map_iff (by fun_prop) measurableSet_closedBall).2 (.of_forall fun t ↦ by simpa using (hZ _ (by simpa)).le)
  have hf := phi_ne_top (α := α) ha1
  have h1 : ∫⁻ ζ, phi α ζ ∂hyp α y a = phi α y * phi α a := by
    have h (i : AddCircle (2 * π)) : phi α (a * mob (-star y) (star (i.toCircle : ℂ))) = phi α a := phi_rad ha1 (by rw [norm_mul, mob_eq (by simpa) (by simp), mul_one])
    have := avg (α := α) hy1 (ρ := σ) (g := fun t ↦ t.toCircle) (c := 1) ha1 (by simp) (by fun_prop) (by simp)
    simp only [one_mul, h] at this
    rwa [lintegral_mul_const' _ _ hf] at this
  have h2 : ∫⁻ ζ, cap α ν l ζ ∂hyp α y a ≤ cap α ν l y * phi α a := by
    simp_rw [cap, ← lintegral_mul_const' _ _ hf]
    rw [lintegral_lintegral_swap (by fun_prop)]
    refine lintegral_mono fun s ↦ ?_
    simp only
    rw [min_mul]
    refine le_min ((lintegral_mono fun t ↦ min_le_left _ _).trans_eq ?_) ((lintegral_mono fun t ↦ min_le_right _ _).trans ((avg hy1 ha1 (by simp) measurable_id hν).trans_le ?_))
    · rw [lintegral_const_mul' _ _ hl, h1, mul_assoc]
    · rw [pot, ← lintegral_mul_const' _ _ hf]
      exact lintegral_mono_ae (hν.mono fun w hw ↦ mul_le_mul_right (phi_mono ha1 (by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg a) (mob_le (by simpa) (by simpa)))) _)
  have hc : cap α ν l y ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top hl (phi_ne_top (α := α) hy1)) ((lintegral_mono fun _ ↦ min_le_left _ _).trans (by simp))
  have hm : hyp α y a univ = phi α (-star y * a) := by
    rw [hyp, Measure.map_apply (by fun_prop) .univ, withDensity_apply _ (by simp)]
    simp [pot]
  have h3 : _ * phi α a ≤ cap α ν l y * phi α a + ε * phi α _ := calc
    _ = (cap α ν l y + ε) / phi α y * _ := by rw [← mul_assoc, ENNReal.div_mul_cancel (phi_ne_zero hy1) (phi_ne_top hy1)]
    _ = ∫⁻ ζ, _ / phi α y * phi α ζ ∂hyp α y a := by rw [← h1, ← lintegral_const_mul _ (by fun_prop)]
    _ ≤ ∫⁻ ζ, _ ∂hyp α y a := lintegral_mono_ae (hZ.mono fun ζ hζ ↦ (ENNReal.le_div_iff_mul_le (.inl (phi_ne_zero (hb hζ))) (.inl (phi_ne_top (hb hζ)))).1 (hmin ζ hζ))
    _ ≤ _ := by
      simp_all
      gcongr
  rw [add_mul] at h3
  refine ((ENNReal.mul_le_mul_iff_right (by positivity) (by simp)).1 (ENNReal.le_of_add_le_add_left (by finiteness) h3)).not_gt (phi_lt ha1 hα ?_)
  simp_all

end

/-! ## Polar coordinates and the moving cap -/

instance : area.IsAddHaarMeasure := .smul _ (by simp [pi_pos]) ENNReal.ofReal_ne_top

lemma area_ball (c : ℂ) (r : ℝ) : area (ball c r) = ENNReal.ofReal r ^ 2 := by
  have : ENNReal.ofReal π⁻¹ * NNReal.pi = 1 := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ pi_ne_zero, ENNReal.ofReal_one]
  rw [area, Measure.smul_apply, Complex.volume_ball, smul_eq_mul, mul_left_comm, this, mul_one]

instance : IsProbabilityMeasure diskArea := ⟨by simp [diskArea, disk, area_ball]⟩

/-- `1 - ‖z‖ ^ 2` is uniformly distributed. -/
lemma unif : diskArea.map (1 - ‖·‖ ^ 2) = volume.restrict (Ioo 0 1) := by
  refine ext_of_generate_finite _ (borel_eq_generateFrom_Ioi ℝ) isPiSystem_Ioi ?_ ?_
  · rintro _ ⟨a, rfl⟩
    have h1 : (1 - ‖·‖ ^ 2) ⁻¹' Ioi a ∩ disk = ball 0 √(1 - max 0 a) := by
      ext z
      simp [disk, lt_sqrt]
      grind [sq_lt_one_iff₀]
    rw [Measure.map_apply (by fun_prop) measurableSet_Ioi, diskArea, Measure.restrict_apply (measurableSet_Ioi.preimage (by fun_prop)), h1, area_ball]
    simp [← ENNReal.ofReal_pow, sq_sqrt', inter_comm (Ioi a), Ioo_inter_Ioi]
  simp

/-- the point with `1 - ‖z‖ ^ 2 = u` on the positive radius -/
def rad (u : ℝ) : ℂ := √(1 - u)

@[fun_prop] lemma rad_meas : Measurable rad := by unfold rad; fun_prop

lemma rad_sq (hx : x ≤ 1) : ‖rad x‖ ^ 2 = 1 - x := by simp [rad, sq_sqrt, hx]

lemma rad_lt (hx : 0 < x) : ‖rad x‖ < 1 := by
  simpa [rad, abs_of_nonneg, sqrt_lt' one_pos]

/-- polar coordinates -/
lemma polar₀ : diskArea = ((volume.restrict (Ioo 0 1)).prod σ).map fun p ↦ p.2.toCircle * rad p.1 := by
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  have h (t : AddCircle (2 * π)) : ∫⁻ z, g (t.toCircle * z) ∂diskArea = ∫⁻ z, g z ∂diskArea := by
    have h : rotation t.toCircle ⁻¹' disk = disk := by ext; simp [disk, -LinearIsometryEquiv.preimage_ball]
    have := ((rotation t.toCircle).measurePreserving.smul_measure (ENNReal.ofReal π⁻¹)).restrict_preimage (s := disk) measurableSet_ball
    rw [h] at this
    exact this.lintegral_comp hg
  rw [lintegral_map hg (by fun_prop), lintegral_prod _ (by fun_prop), ← unif, lintegral_map (by fun_prop) (by fun_prop)]
  simp only [rad, sub_sub_cancel, sqrt_sq (norm_nonneg _), ← rot g]
  rw [lintegral_lintegral_swap (by fun_prop)]
  simp [h]

/-- density of the weighted area in the coordinate `u = 1 - ‖z‖ ^ 2` -/
abbrev dens (α u : ℝ) := ENNReal.ofReal ((α + 1) * u ^ α)

/-- polar coordinates for the weighted area -/
lemma polar {g : ℂ → ENNReal} (hg : Measurable g) : ∫⁻ z, g z ∂weightedArea α = ∫⁻ u in Ioo 0 1, dens α u * ∫⁻ t, g (t.toCircle * rad u) ∂σ := by
  rw [weightedArea, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg, polar₀, lintegral_map (by fun_prop) (by fun_prop), lintegral_prod _ (by fun_prop)]
  exact setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by simp [rad_sq hu.2.le, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- comparison of the integral of `G` over `(0, 1)` with that of a translate -/
lemma slide {G m : ℝ → ENNReal} (hG : Measurable G) (hG1 : G 1 ≠ ⊤) (hm : ∀ y, m y ≤ 1)
    (h : ∀ x y, 0 < x → x ≤ y → y ≤ 1 → G x + ENNReal.ofReal (y - x) * m y ≤ G y) : ∫⁻ y in Ioo 0 1, m y ≤ G 1 := by
  refine ENNReal.le_of_forall_pos_le_add fun e he _ ↦ ?_
  have h1 y (hy : 0 < y) (hy1 : y ≤ 1) := le_self_add.trans (h y 1 hy hy1 le_rfl)
  have h2 := lintegral_mono (μ := volume) fun y : ℝ ↦ (?_ : (Ioo 0 1).indicator G (y - e) + (Ioo 0 1).indicator (fun y ↦ e * m y) y ≤ (Ioo 0 1).indicator G y + ((Ico 1 (1 + e : ℝ)).indicator (fun _ ↦ G 1) y + (Ioc 0 (e : ℝ)).indicator (fun _ ↦ (e : ENNReal)) y))
  · rw [lintegral_add_left (by measurability), lintegral_add_left (by measurability), lintegral_add_left (by measurability), lintegral_sub_right_eq_self (μ := volume) ((Ioo 0 1).indicator G) (e : ℝ)] at h2
    have h4 := ENNReal.le_of_add_le_add_left ?_ h2
    · simp [lintegral_indicator, lintegral_const_mul'] at h4
      rwa [mul_comm (G 1), ← mul_add, ENNReal.mul_le_mul_iff_right (by positivity) (by simp)] at h4
    · rw [lintegral_indicator measurableSet_Ioo]
      exact ne_top_of_le_ne_top (by simpa) (setLIntegral_mono' measurableSet_Ioo fun y hy ↦ h1 y hy.1 hy.2.le)
  · have h4 : e * m y ≤ G y + e := le_add_left (mul_le_of_le_one_right' (hm y))
    have h5 h0 := h (y - e) y h0 (sub_le_self y e.2)
    simp only [indicator_apply, mem_Ioo, mem_Ico, mem_Ioc, sub_sub_cancel, ENNReal.ofReal_coe_nnreal] at h5 ⊢
    have := e.coe_nonneg
    split_ifs <;> simp <;> grind

lemma ae_disk : ∀ᵐ z ∂weightedArea α, ‖z‖ < 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le ((ae_restrict_mem measurableSet_ball).mono fun _ ↦ mem_ball_zero_iff.1)

section
variable (hα : -1 < α)
include hα

lemma gamma_pos : 0 < gammaConstant α :=
  div_pos (Gamma_pos_of_pos (by linarith)) (pow_pos (Gamma_pos_of_pos (by linarith)) 2)

/-- the moving cap -/
lemma moving [IsFiniteMeasure ν] (hν : ∀ᵐ w ∂ν, ‖w‖ ≤ 1) : weightedArea α {z | ENNReal.ofReal (gammaConstant α) < pot α ν id z} ≤ ν univ := by
  have hb : 0 < α + 1 := by linarith
  let E := {z | ENNReal.ofReal (gammaConstant α) < pot α ν id z}
  have hE : MeasurableSet E := measurableSet_lt (by fun_prop) (by fun_prop)
  let m (y : ℝ) := ∫⁻ t, E.indicator 1 (t.toCircle * rad (y ^ (α + 1)⁻¹)) ∂σ
  let G (y : ℝ) := cap α ν (ENNReal.ofReal y) (rad (y ^ (α + 1)⁻¹)) / phi α (rad (y ^ (α + 1)⁻¹))
  have h0 : G 1 ≤ ν univ := (ENNReal.div_le_div_right (lintegral_mono fun _ ↦ min_le_right _ _) _).trans (by simp [rad, pot, weightedKernel])
  refine .trans ?_ ((slide (m := m) (G := G) (by unfold G cap; fun_prop) (ne_top_of_le_ne_top (measure_ne_top ν _) h0) (fun y ↦ ?_) fun x y hx h hy1 ↦ ?_).trans h0)
  · -- substitute `y = u ^ (α + 1)`
    have hu : (· ^ (α + 1)) '' Ioo 0 1 ⊆ Ioo (0 : ℝ) 1 := image_subset_iff.2 fun u hu ↦ ⟨rpow_pos_of_pos hu.1 _, rpow_lt_one hu.1.le hu.2 hb⟩
    refine .trans ?_ (lintegral_mono_set hu)
    rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo (fun u hu ↦ (hasDerivAt_rpow_const (.inl hu.1.ne')).hasDerivWithinAt) ((rpow_left_injOn hb.ne').mono fun u hu ↦ hu.1.le), ← lintegral_indicator_one hE, polar (measurable_one.indicator hE)]
    refine (setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_).le
    have := rpow_pos_of_pos hu.1 α
    simp [m, rpow_rpow_inv hu.1.le hb.ne', abs_of_pos, this, hb]
  · exact (lintegral_mono fun _ ↦ indicator_le_self' (by simp) _).trans (by simp)
  have hy0 := hx.trans_le h
  have hb := inv_pos.2 hb
  have hy := rad_lt (rpow_pos_of_pos hy0 (α + 1)⁻¹)
  have h1 := phi_le hy hα
  rw [rad_sq (rpow_le_one hy0.le hy1 hb.le), sub_sub_cancel, rpow_neg (by positivity), rpow_inv_rpow hy0.le (inv_pos.1 hb).ne'] at h1
  have h2 : ENNReal.ofReal y * phi α (rad (y ^ (α + 1)⁻¹)) ≤ ENNReal.ofReal (gammaConstant α) := (mul_le_mul_right h1 _).trans_eq (by
    rw [← ENNReal.ofReal_mul (by positivity)]
    field_simp)
  refine (add_le_add_left (cap_anti (rad_lt (rpow_pos_of_pos hx _)) hα hν ENNReal.ofReal_ne_top (w := rad (y ^ (α + 1)⁻¹)) (by
    simpa [rad, abs_of_nonneg] using sqrt_le_sqrt (sub_le_sub_left (rpow_le_rpow hx.le h hb.le) _))) _).trans ?_
  rw [ENNReal.le_div_iff_mul_le (.inl (phi_ne_zero hy)) (.inl (phi_ne_top hy)), add_mul, ENNReal.div_mul_cancel (phi_ne_zero hy) (phi_ne_top hy), mul_right_comm, ← lintegral_const_mul' _ _ (by finiteness [phi_ne_top (α := α) hy]), cap, ← lintegral_add_left (by fun_prop)]
  refine lintegral_mono fun s ↦ ?_
  by_cases hs : s.toCircle * rad (y ^ (α + 1)⁻¹) ∈ E
  · rw [indicator_of_mem hs, min_eq_left (h2.trans (le_of_lt hs))]
    refine (add_le_add_left (min_le_left _ _) _).trans_eq ?_
    rw [Pi.one_apply, mul_one, ← add_mul, ← ENNReal.ofReal_add hx.le (sub_nonneg.2 h), add_sub_cancel]
  · rw [indicator_of_notMem hs, mul_zero, add_zero]
    gcongr

end

/-! ## The reproducing kernel of a ball -/

/-- the reproducing property of the kernel of the disk -/
lemma szego (ha : ‖a‖ < 1) (hd : DifferentiableOn ℂ h (ball 0 1)) (hi : Integrable (fun ζ ↦ kernel a ζ * h ζ) diskArea) :
    ∫ ζ, kernel a ζ * h ζ ∂diskArea = h a := by
  rw [polar₀] at hi ⊢
  have hF : DifferentiableOn ℂ (fun ζ ↦ ζ * h ζ) (ball 0 1) := by fun_prop
  have ha' : a ∈ ball 0 1 := mem_ball_zero_iff.2 ha
  have h2 (y : ℝ) (hy : y ∈ Icc 0 1) : 0 + y • a ∈ ball 0 1 := by
    simpa using (convex_ball (0 : ℂ) 1).smul_mem_of_zero_mem (mem_ball_self one_pos) ha' hy
  refine (integral_map (by fun_prop) hi.1).trans ((integral_prod _ (hi.comp_measurable (by fun_prop))).trans ((setIntegral_congr_fun measurableSet_Ioo (g := fun u ↦ deriv (fun ζ ↦ ζ * h ζ) (0 + (1 - u) • a)) fun u hu ↦ ?_).trans ?_))
  · obtain ⟨r, h3, h5, rfl⟩ : ∃ r, 0 < r ∧ r < 1 ∧ u = 1 - r ^ 2 := ⟨√(1 - u), by simpa using hu.2, by simpa [sqrt_lt' one_pos] using hu.1, by simp [sq_sqrt, hu.2.le]⟩
    simp only [Function.comp_apply, sub_sub_cancel]
    rw [← Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable isOpen_ball (closedBall_subset_ball h5) hF (by
      rw [zero_add, mem_ball_zero_iff, norm_smul, norm_of_nonneg (sq_nonneg _)]
      nlinarith [mul_pos h3 (sub_pos.2 ha)])]
    trans circleAverage (fun ζ ↦ kernel a ζ * h ζ) 0 r
    · rw [circleAverage, AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage _ 0]
      simp [circleMap, AddCircle.toCircle, rad, mul_comm, sqrt_sq h3.le]
    · rw [circleAverage_eq_circleIntegral h3.ne']
      congr 1
      refine circleIntegral.integral_congr h3.le fun ζ hζ ↦ ?_
      have h6 := Complex.mul_conj' ζ
      rw [mem_sphere_zero_iff_norm.1 hζ] at h6
      have h7 := ne_of_mem_sphere hζ h3.ne'
      have h8 : ζ - r ^ 2 * a = ζ * (1 - a * star ζ) := by
        rw [← h6]
        simp
        ring
      simp [h8, kernel]
      field_simp
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_sub_left (fun y ↦ deriv (fun ζ ↦ ζ * h ζ) (0 + y • a)) 1, sub_self, sub_zero]
    obtain rfl | h0 := eq_or_ne a 0
    · simpa using! ((hasDerivAt_id 0).mul (hd.differentiableAt (isOpen_ball.mem_nhds ha')).hasDerivAt).deriv
    · refine mul_left_cancel₀ h0 ((intervalIntegral.integral_unitInterval_deriv_eq_sub (f := fun ζ ↦ ζ * h ζ) (z₀ := 0) (z₁ := a) ((hF.deriv isOpen_ball).continuousOn.comp (by fun_prop) h2) fun y hy ↦ (hF.differentiableAt (isOpen_ball.mem_nhds (h2 y hy))).hasDerivAt).trans (by simp))

lemma area_map (c : ℂ) (hR : 0 < R) : area.restrict (ball c R) = ENNReal.ofReal (R ^ 2) • diskArea.map fun ζ ↦ c + R * ζ := by
  ext s hs
  have h : (fun ζ : ℂ ↦ c + R * ζ) ⁻¹' s ∩ disk = (R • ·) ⁻¹' ((c + ·) ⁻¹' (s ∩ ball c R)) := by
    ext
    simp [disk, abs_of_pos hR, hR]
  rw [Measure.restrict_apply hs, Measure.smul_apply, Measure.map_apply (by fun_prop) hs, diskArea, Measure.restrict_apply (hs.preimage (by fun_prop)), h, Measure.addHaar_preimage_smul _ hR.ne', measure_preimage_add, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  simp [hR.ne']

lemma mem_ball_map (hR : 0 < R) : c + R * ζ ∈ ball c R ↔ ‖ζ‖ < 1 := by simp [abs_of_pos hR, hR]

instance (c : ℂ) (R : ℝ) : IsFiniteMeasure (area.restrict (ball c R)) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne

lemma emb (c : ℂ) (hR : 0 < R) : MeasurableEmbedding fun ζ : ℂ ↦ c + R * ζ :=
  ((Homeomorph.mulLeft₀ (R : ℂ) (mod_cast hR.ne')).trans (Homeomorph.addLeft c)).measurableEmbedding

lemma integral_ball (c : ℂ) (hR : 0 < R) : ∫ u in ball c R, h u ∂area = R ^ 2 * ∫ ζ, h (c + R * ζ) ∂diskArea := by
  rw [area_map c hR, integral_smul_measure, (emb c hR).integral_map]
  simp [ENNReal.toReal_ofReal (sq_nonneg R)]

/-- the kernel of a ball -/
lemma ball_kernel (hR : 0 < R) (hK : IsBergmanKernel (ball c R) K) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    K (c + R * a) (c + R * b) = kernel a b / R ^ 2 := by
  have hR' : (R : ℂ) ^ 2 ≠ 0 := by simpa using hR.ne'
  have hz := (mem_ball_map (c := c) hR).2 hb
  have hk : DifferentiableOn ℂ (fun u ↦ kernel ((u - c) / R) a) (closedBall c R) := by
    unfold kernel
    exact .pow (.inv (by fun_prop) fun u hu ↦ by
      simpa [mul_comm] using Complex.slitPlane_ne_zero (slit (z := star a) (w := star ((u - c) / R)) (by simpa) (by simpa [abs_of_pos hR, div_le_one hR, ← dist_eq_norm] using hu))) 2
  have h := hK.reproduces _ (hk.mono ball_subset_closedBall) ((memLp_two_iff_integrable_sq_norm (hk.continuousOn.mono ball_subset_closedBall |>.aestronglyMeasurable measurableSet_ball)).2
    ((hk.continuousOn.norm.pow 2 |>.integrableOn_compact (isCompact_closedBall c R)).mono_set ball_subset_closedBall)) _ hz
  rw [integral_ball c hR] at h
  have h2 : ∫ ζ, kernel a ζ * K (c + R * ζ) (c + R * b) ∂diskArea = kernel a b / R ^ 2 := by
    rw [eq_div_iff hR', mul_comm]
    convert congr(star $h) using 1
    · rw [star_mul', ← starRingEnd_apply (∫ _, _ ∂_), ← integral_conj]
      simp only [star_pow, Complex.star_def, Complex.conj_ofReal]
      congr 1
      refine setIntegral_congr_fun measurableSet_ball fun ζ hζ ↦ ?_
      rw [hK.hermitian _ ((mem_ball_map hR).2 (mem_ball_zero_iff.1 hζ)) _ hz]
      simp [hR.ne', mul_comm, kernel]
    · simp [hR.ne', kernel, mul_comm]
  rw [← h2]
  exact (szego ha ((hK.holomorphic _ hz).comp (by fun_prop) fun ζ hζ ↦ (mem_ball_map hR).2 (mem_ball_zero_iff.1 hζ)) (.of_integral_ne_zero (h2 ▸ div_ne_zero (pow_ne_zero 2 (inv_ne_zero (Complex.slitPlane_ne_zero (slit ha hb.le)))) hR'))).symm

/-! ## The positive operator -/

/-- lower bounds from a single test function -/
lemma test {T : (ℂ → ℂ) → ℂ → ENNReal} (hf : Integrable f μ) {A : Set ℂ} (h : ∀ᵐ z ∂μ, z ∈ A → l ≤ T f z) : l * μ A / ∫⁻ z, ‖f z‖ₑ ∂μ ≤ weakTypeConstant μ T := by
  refine le_sInf fun C hC ↦ ENNReal.div_le_of_le_mul (ENNReal.mul_le_of_forall_lt fun a ha b hb ↦ ?_)
  obtain rfl | h0 := eq_or_ne a 0
  · simp
  have h1 := hC f hf a.toReal (ENNReal.toReal_pos h0 ha.ne_top)
  rw [ENNReal.ofReal_toReal ha.ne_top] at h1
  exact (mul_le_mul_right (hb.le.trans (measure_mono_ae (h.mono fun z hz hA ↦ ha.trans_le (hz hA)))) _).trans h1

lemma at_zero : weightedArea 0 = diskArea ∧ weightedPositiveProjection 0 = positiveProjection ∧ weightedProjection 0 = projection ∧ gammaConstant 0 = 1 := by
  have h1 : weightedArea 0 = diskArea := by simp [weightedArea]
  have h2 : weightedKernel 0 = kernel := by
    ext z w
    simp [weightedKernel, kernel, Complex.cpow_neg]
  exact ⟨h1, by ext; simp [weightedPositiveProjection, positiveProjection, h1, h2], by ext; simp [weightedProjection, projection, h1, h2], by simp [gammaConstant]⟩

section
variable (hα : -1 < α)
include hα

/-- The positive operator satisfies the weak type bound with constant `γ`. -/
theorem weak : IsWeakTypeBound (weightedArea α) (weightedPositiveProjection α) (ENNReal.ofReal (gammaConstant α)) := fun f hf t ht ↦ by
  have hγ := div_pos (gamma_pos hα) ht
  have h1 : ENNReal.ofReal (gammaConstant α) = ENNReal.ofReal (gammaConstant α / t) * ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_mul hγ.le, div_mul_cancel₀ _ ht.ne']
  have := isFiniteMeasure_withDensity hf.2.ne
  have := (weightedArea α |>.withDensity (‖f ·‖ₑ)).smul_finite (ENNReal.ofReal_ne_top (r := gammaConstant α / t))
  have h := moving hα (Measure.ae_smul_measure ((withDensity_absolutelyContinuous (weightedArea α) (‖f ·‖ₑ)).ae_le (ae_disk.mono fun _ ↦ le_of_lt)) (ENNReal.ofReal (gammaConstant α / t)))
  have h2 (z : ℂ) := lintegral_withDensity_eq_lintegral_mul₀ hf.1.enorm (g := fun w ↦ ‖weightedKernel α z w‖ₑ) (by fun_prop)
  simp only [pot, lintegral_smul_measure, id, h2, smul_eq_mul, h1, ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 hγ).ne' ENNReal.ofReal_ne_top] at h
  rw [h1, mul_comm _ (ENNReal.ofReal t), mul_assoc]
  simpa [weightedPositiveProjection, mul_comm] using mul_le_mul_right h (ENNReal.ofReal t)

end

lemma ball_bound (hR : 0 < R) (hK : IsBergmanKernel (ball c R) K) : IsWeakTypeBound (area.restrict (ball c R)) (domainPositiveProjection (ball c R) K) 1 := fun f hf t ht ↦ by
  have hS := emb c hR
  rw [area_map c hR, integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top, hS.integrable_map_iff] at hf
  have h1 := weak (α := 0) (by simp) _ (by simpa [at_zero] using hf) t ht
  have h2 {ζ : ℂ} (hζ : ‖ζ‖ < 1) : domainPositiveProjection (ball c R) K f (c + R * ζ) = positiveProjection (f ∘ fun ζ ↦ c + R * ζ) ζ := by
    rw [domainPositiveProjection, area_map c hR, lintegral_smul_measure, hS.lintegral_map, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_ball fun η hη ↦ ?_
    simp only [Function.comp_apply]
    rw [ball_kernel hR hK hζ (mem_ball_zero_iff.1 hη), norm_div, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg R)]
    congr 2
    simp
    field_simp
  simp only [at_zero, ENNReal.ofReal_one] at h1
  rw [area_map c hR, Measure.smul_apply, hS.map_apply, lintegral_smul_measure, hS.lintegral_map, smul_eq_mul, smul_eq_mul, mul_left_comm, mul_left_comm 1]
  exact mul_le_mul_right ((mul_le_mul_right (measure_mono_ae ((ae_restrict_mem measurableSet_ball).mono fun ζ hζ h ↦ by
    simpa [h2 (mem_ball_zero_iff.1 hζ)] using! h)) _).trans h1) _

/-! ## A logarithmic average -/

lemma lint {g : ℝ → ℝ} (h : x ≤ y) (hg : IntervalIntegrable g volume x y) (h0 : ∀ u ∈ Ioo x y, 0 ≤ g u) :
    ∫⁻ u in Ioo x y, ENNReal.ofReal (g u) = ENNReal.ofReal (∫ u in x..y, g u) := by
  rw [intervalIntegral.integral_of_le h, integral_Ioc_eq_integral_Ioo, ofReal_integral_eq_lintegral_ofReal (hg.1.mono_set Ioo_subset_Ioc_self) ((ae_restrict_mem measurableSet_Ioo).mono h0)]

lemma lint_inv (hx : 0 < x) (h : x ≤ y) : ∫⁻ u in Ioo x y, ENNReal.ofReal u⁻¹ = ENNReal.ofReal (log (y / x)) := by
  rw [lint h _ fun u hu ↦ inv_nonneg.2 (hx.trans hu.1).le, integral_inv_of_pos hx (hx.trans_le h)]
  exact intervalIntegral.intervalIntegrable_inv (fun u hu ↦ by rw [uIcc_of_le h] at hu; exact (hx.trans_le hu.1).ne') continuousOn_id

/-- truncated integrals of functions that satisfy a weak type bound -/
lemma layer [IsProbabilityMeasure μ] (hC : C ≠ ⊤) (hM : 1 ≤ M) (hf : Measurable f) (h : ∀ t > 0, ENNReal.ofReal t * μ {z | t < ‖f z‖} ≤ C) :
    ∫⁻ z, ENNReal.ofReal (min ‖f z‖ M) ∂μ ≤ 1 + C * ENNReal.ofReal (log M) := calc
  _ = ∫⁻ t in Ioi 0, μ {z | t < min ‖f z‖ M} := lintegral_eq_lintegral_meas_lt _ (.of_forall fun z ↦ by positivity) (by fun_prop)
  _ ≤ ∫⁻ t in Ioi 0, ((Ioc 0 1).indicator 1 t + (Ioo 1 M).indicator (fun t ↦ C * ENNReal.ofReal t⁻¹) t) := setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦ by
    obtain h1 | h1 := le_or_gt t 1
    · exact prob_le_one.trans (by simp [ht, h1])
    obtain h2 | h2 := le_or_gt M t
    · simp [h2.not_gt]
    · refine .trans ((ENNReal.mul_le_iff_le_inv (by simpa) ENNReal.ofReal_ne_top).1 ((mul_le_mul_right (measure_mono fun z hz ↦ by simp_all) _).trans (h t ht))) ?_
      simp [h1, h2, h1.not_ge, mul_comm, ENNReal.ofReal_inv_of_pos ht]
  _ ≤ _ := by
    refine (setLIntegral_le_lintegral _ _).trans_eq ?_
    rw [lintegral_add_left (by measurability), lintegral_indicator_one measurableSet_Ioc, lintegral_indicator measurableSet_Ioo, lintegral_const_mul' _ _ hC, lint_inv one_pos hM, div_one]
    simp

section
variable (hα : -1 < α)
include hα

lemma dens_one : ∫⁻ u in Ioo 0 1, dens α u = 1 := by
  have hb : 0 < α + 1 := by linarith
  rw [lint zero_le_one ((intervalIntegral.intervalIntegrable_rpow' hα).const_mul _) fun u hu ↦ mul_nonneg hb.le (rpow_nonneg hu.1.le _), intervalIntegral.integral_const_mul, integral_rpow (.inl hα)]
  simp [zero_rpow hb.ne', mul_inv_cancel₀ hb.ne']

lemma prob : IsProbabilityMeasure (weightedArea α) := ⟨by simpa [dens_one hα] using polar (α := α) measurable_one⟩

/-- lower bounds for functions `F s` with circular means `phi (s * z)` and at most polynomial growth, by a logarithmic average over the levels -/
lemma bound {p B : ℝ} (hp : 0 < p) (hB : 0 ≤ B) {F : ℝ → ℂ → ℂ} (hF : ∀ s, Measurable (F s))
    (h1 : ∀ s ∈ Ioo 0 1, ∀ t > 0, ENNReal.ofReal t * weightedArea α {z | t < ‖F s z‖} ≤ C)
    (h2 : ∀ s ∈ Ioo 0 1, ∀ u ∈ Ioo 0 1, ∫⁻ t, ‖F s (t.toCircle * rad u)‖ₑ ∂σ = phi α (s * rad u) ∧ ∀ t : AddCircle (2 * π), ‖F s (t.toCircle * rad u)‖ ≤ B * u ^ (-p)) :
    ENNReal.ofReal ((α + 1) / p * gammaConstant α) ≤ C := by
  have hb : 0 < α + 1 := by linarith
  have := prob hα
  by_contra! h
  have hC := h.ne_top
  rw [ENNReal.lt_ofReal_iff_toReal_lt hC, ← div_lt_iff₀' (by positivity)] at h
  obtain ⟨x, hx, hx1⟩ := exists_between h
  obtain ⟨M, hM⟩ := le_phi hα hx1
  rw [div_div_eq_mul_div, div_lt_iff₀ hb, ← sub_pos] at hx
  have hl : 0 ≤ log (1 + B) := log_nonneg (by linarith)
  obtain ⟨L, hL⟩ := exists_gt ((1 + C.toReal * log (1 + B) + M) / (x * (α + 1) - C.toReal * p))
  have hL0 : 0 < L := .trans (by positivity) hL
  have hT : 1 ≤ (1 + B) * exp (p * L) := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_exp (by positivity))
  have h0 {u : ℝ} (hu : u ∈ Ioo (exp (-L)) 1) := (exp_pos _).trans hu.1
  have key := calc
    ENNReal.ofReal (x * (α + 1)) * ENNReal.ofReal L = ∫⁻ u in Ioo (exp (-L)) 1, ENNReal.ofReal (x * (α + 1)) * ENNReal.ofReal u⁻¹ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lint_inv (exp_pos _) (by simpa using hL0.le)]
      simp
    _ ≤ ∫⁻ u in Ioo (exp (-L)) 1, (dens α u * phi α (rad u) + dens α u * M) := setLIntegral_mono' measurableSet_Ioo fun u hu ↦ by
      have hu0 := h0 hu
      rw [← mul_add]
      refine .trans (le_of_eq ?_) (mul_le_mul_right (hM _ (rad_lt hu0)) _)
      rw [rad_sq hu.2.le, ← ENNReal.ofReal_mul' (by positivity), ← ENNReal.ofReal_mul (by positivity), sub_sub_cancel, rpow_neg hu0.le, rpow_add_one hu0.ne']
      field_simp
    _ ≤ 1 + C * ENNReal.ofReal (log (1 + B) + p * L) + M := by
      rw [lintegral_add_left (by fun_prop), lintegral_mul_const' _ _ (by simp)]
      refine add_le_add ?_ (mul_le_of_le_one_left' ((lintegral_mono_set (Ioo_subset_Ioo_left (exp_pos _).le)).trans_eq (dens_one hα)))
      -- let the parameter `s` tend to one
      have h4 := (lsc (ρ := volume.restrict (Ioo (exp (-L)) 1)) (F := fun (s : ℝ) u ↦ dens α u * phi α (s * rad u)) (S := Iio 1) (y := 1) (fun _ ↦ by fun_prop) ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦
        ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.comp ((phi_cont (by simpa using rad_lt (h0 hu))).comp (f := fun s : ℝ ↦ (s * rad u : ℂ)) (by fun_prop))).continuousWithinAt.lowerSemicontinuousWithinAt)).le_liminf
      simp only [Complex.ofReal_one, one_mul] at h4
      refine h4.trans (liminf_le_of_frequently_le (Eventually.frequently (mem_of_superset (Ioo_mem_nhdsLT one_pos) fun s hs ↦ ?_)))
      refine .trans ?_ ((layer hC hT (hF s) (h1 s hs)).trans_eq (by rw [log_mul (by positivity) (exp_ne_zero _), log_exp]))
      rw [polar (by fun_prop)]
      refine (setLIntegral_mono' measurableSet_Ioo fun u hu ↦ mul_le_mul_right ?_ _).trans (lintegral_mono_set (Ioo_subset_Ioo_left (exp_pos _).le))
      obtain ⟨h6, h7⟩ := h2 s hs u ⟨h0 hu, hu.2⟩
      rw [← h6]
      refine lintegral_mono fun t ↦ ?_
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal (le_min le_rfl ((h7 t).trans ?_))
      rw [show p * L = -L * -p by ring, exp_mul]
      exact mul_le_mul (by linarith) (rpow_le_rpow_of_nonpos (exp_pos _) hu.1.le (by linarith)) (rpow_nonneg (h0 hu).le _) (by positivity)
  rw [← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul' hL0.le, ← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  rw [div_lt_iff₀ hx] at hL
  linarith

end

/-! ## Lower bounds -/

@[simp] lemma mean (z : ℂ) (u : ℝ) : ∫⁻ t, ‖weightedKernel α z (t.toCircle * rad u)‖ₑ ∂σ = phi α (z * rad u) := by
  simp [pot, weightedKernel, rad, mul_assoc, mul_comm (√(1 - u) : ℂ)]

section
variable (hα : -1 < α)
include hα

lemma ac : diskArea ≪ weightedArea α := withDensity_absolutelyContinuous' (by fun_prop) ((ae_restrict_mem measurableSet_ball).mono fun z hz ↦ (ENNReal.ofReal_pos.2 (mul_pos (by linarith) (rpow_pos_of_pos (by
  have := mem_ball_zero_iff.1 hz
  nlinarith [norm_nonneg z]) _))).ne')

/-- sharpness of the weak bound for the positive operator -/
lemma lower : ENNReal.ofReal (gammaConstant α) ≤ weakTypeConstant (weightedArea α) (weightedPositiveProjection α) := by
  have hb : 0 < α + 1 := by linarith
  have hγ := gamma_pos hα
  have := prob hα
  have h0 {s u : ℝ} (hs : s ∈ Ioo 0 1) (t : AddCircle (2 * π)) : ‖(s * (t.toCircle * rad u) : ℂ)‖ ≤ ‖rad u‖ := by
    simp [abs_of_pos hs.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2.le
  have := bound hα (p := α + 1) (B := gammaConstant α) hb hγ.le (F := fun s z ↦ (phi α (s * z)).toReal) (fun s ↦ by fun_prop) (fun s hs t ht ↦ by
    have hE := (measurableSet_ball (x := (0 : ℂ)) (ε := s)).compl
    have hE0 : weightedArea α (ball 0 s)ᶜ ≠ 0 := fun h ↦ by
      have h1 := ac hα h
      rw [prob_compl_eq_zero_iff measurableSet_ball, diskArea, Measure.restrict_apply measurableSet_ball, disk, inter_eq_left.2 (ball_subset_ball hs.2.le), area_ball] at h1
      exact (pow_lt_one₀ zero_le (ENNReal.ofReal_lt_one.2 hs.2) two_ne_zero).ne h1
    have h1 := test (μ := weightedArea α) (T := weightedPositiveProjection α) (l := ENNReal.ofReal t * weightedArea α (ball 0 s)ᶜ) ((integrable_const (1 : ℂ)).indicator hE) (A := {z | t < ‖((phi α (s * z)).toReal : ℂ)‖}) (ae_disk.mono fun z hz hz1 ↦ by
      rw [weightedPositiveProjection, ← setLIntegral_const, ← lintegral_indicator hE, polar (measurable_const.indicator hE), polar (by measurability)]
      refine setLIntegral_mono' measurableSet_Ioo fun u hu ↦ mul_le_mul_right ?_ _
      by_cases h3 : ‖rad u‖ < s
      · simp [indicator, h3]
      · simp at hz1
        simp [indicator, h3]
        refine ((ENNReal.ofReal_le_ofReal hz1.le).trans ENNReal.ofReal_toReal_le).trans (phi_mono ?_ ?_)
        · rw [norm_mul]
          nlinarith [norm_nonneg z, norm_nonneg (rad u), rad_lt hu.1]
        · rw [norm_mul, norm_mul, mul_comm]
          simp [abs_of_pos hs.1]
          gcongr
          linarith)
    simp [enorm_indicator_eq_indicator_enorm, lintegral_indicator hE] at h1 ⊢
    rwa [mul_right_comm, ENNReal.mul_div_cancel_right hE0 (measure_ne_top _ _)] at h1) fun s hs u hu ↦ ⟨by
      have h4 (t : AddCircle (2 * π)) : phi α (s * (t.toCircle * rad u)) = phi α (s * rad u) := phi_rad (by simpa using (h0 hs 0).trans_lt (rad_lt hu.1)) (by simp)
      simp [h4, ← ofReal_norm, ENNReal.ofReal_toReal (phi_ne_top (α := α) (show ‖s * rad u‖ < 1 by simpa using (h0 hs 0).trans_lt (rad_lt hu.1)))], fun t ↦ by
      have h4 := (phi_mono (rad_lt hu.1) (h0 hs t)).trans (phi_le (rad_lt hu.1) hα)
      rw [rad_sq hu.2.le, sub_sub_cancel] at h4
      have := rpow_pos_of_pos hu.1 (-(α + 1))
      simpa using (ENNReal.toReal_le_of_le_ofReal (by positivity) h4)⟩
  simpa [hb.ne'] using this

end

lemma mean_ball (hR : 0 < R) (hd : DifferentiableOn ℂ h (ball c R)) (hi : IntegrableOn h (ball c R) area) : ∫ u in ball c R, h u ∂area = R ^ 2 * h c := by
  have := szego (a := 0) (h := fun ζ ↦ h (c + R * ζ)) (by simp) (hd.comp (by fun_prop) fun ζ hζ ↦ (mem_ball_map hR).2 (mem_ball_zero_iff.1 hζ)) (by
    rw [IntegrableOn, area_map c hR, integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top, (emb c hR).integrable_map_iff] at hi
    simpa [kernel] using! hi)
  simp [kernel] at this
  rw [integral_ball c hR, this]

lemma kernel_star (hz : ‖z‖ < 1) (hw : ‖w‖ ≤ 1) : starRingEnd ℂ (weightedKernel α z w) = weightedKernel α w z := by
  have := Complex.conj_cpow _ (-(α + 2) : ℂ) (Complex.slitPlane_arg_ne_pi (slit hz hw))
  simp [weightedKernel, mul_comm, map_ofNat] at this ⊢
  exact this.symm

/-- test functions that concentrate at a point -/
lemma cpx (hα : -1 < α) (hw : ‖w‖ < 1) {A : Set ℂ} (h : ∀ z ∈ A, l ≤ ‖weightedKernel α w z‖ₑ) :
    l * weightedArea α A ≤ weakTypeConstant (weightedArea α) fun f z ↦ ‖weightedProjection α f z‖ₑ := by
  obtain ⟨ε, hε, hB⟩ := nhds_basis_closedBall.mem_iff.1 (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw))
  have := prob hα
  let g := (area.restrict (ball w ε)).rnDeriv (weightedArea α)
  have hμ : area.restrict (ball w ε) ≪ weightedArea α := (Measure.restrict_mono_set _ (ball_subset_closedBall.trans hB)).absolutelyContinuous.trans (ac hα)
  have h1 : ∫⁻ u, ‖((g u).toReal : ℂ)‖ₑ ∂weightedArea α = ENNReal.ofReal ε ^ 2 := by
    rw [← area_ball w, ← Measure.restrict_apply_univ, ← Measure.lintegral_rnDeriv hμ]
    exact lintegral_congr_ae ((Measure.rnDeriv_lt_top _ _ : ∀ᵐ u ∂weightedArea α, g u < ⊤).mono fun u hu ↦ by simp [g, ← ofReal_norm, ENNReal.ofReal_toReal hu.ne])
  have h3 := test (μ := weightedArea α) (T := fun f z ↦ ‖weightedProjection α f z‖ₑ) (f := fun u ↦ (g u).toReal) Measure.integrable_toReal_rnDeriv.ofReal (A := A) (l := ENNReal.ofReal ε ^ 2 * l) (ae_disk.mono fun z hz hz1 ↦ by
    have h4 : DifferentiableOn ℂ (weightedKernel α · z) (closedBall w ε) := by
      unfold weightedKernel
      exact .cpow_const (by fun_prop) fun u hu ↦ slit (mem_ball_zero_iff.1 (hB hu)) hz.le
    have h5 := congr(star $(mean_ball hε (h4.mono ball_subset_closedBall) ((h4.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)))
    rw [← starRingEnd_apply (∫ _, _ ∂_), ← integral_conj, setIntegral_congr_fun measurableSet_ball fun u hu ↦ kernel_star (mem_ball_zero_iff.1 (hB (ball_subset_closedBall hu))) hz.le, ← integral_rnDeriv_smul hμ] at h5
    simp only [weightedProjection, mul_comm (weightedKernel α z _), ← Complex.real_smul, g, h5]
    rw [star_mul', enorm_mul]
    gcongr
    · simp [← ofReal_norm, abs_of_pos hε, ENNReal.ofReal_pow hε.le]
    · simpa using h z hz1)
  rwa [h1, mul_assoc, mul_comm, ENNReal.mul_div_cancel_right (by positivity) (by finiteness)] at h3

theorem one_le_weightedProjection_constant (α : ℝ) (hα : -1 < α) :
    1 ≤ weakTypeConstant (weightedArea α) (fun f z ↦ ‖weightedProjection α f z‖ₑ) := by
  have := prob hα
  simpa using cpx hα (w := 0) (A := univ) (l := 1) (by simp) (by simp [weightedKernel])

theorem boundaryConstant_le_weightedProjection_constant (α : ℝ) (hα : 0 ≤ α) :
    ENNReal.ofReal (boundaryConstant α) ≤ weakTypeConstant (weightedArea α) (fun f z ↦ ‖weightedProjection α f z‖ₑ) := by
  replace hα : -1 < α := by linarith
  have hp : 0 < α + 2 := by linarith
  refine bound hα (B := 2 ^ (α + 2)) hp (by positivity) (F := fun s ↦ weightedKernel α s) (fun s ↦ by fun_prop) (fun s hs t ht ↦ cpx hα (w := s) (by simpa [abs_of_pos hs.1] using hs.2) fun z hz ↦ ?_) fun s hs u hu ↦ ⟨mean _ _, fun t ↦ ?_⟩
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (le_of_lt hz)
  · have h1 := norm_sub_norm_le 1 (s * star (t.toCircle * rad u))
    simp only [norm_one, norm_mul, norm_star, Complex.norm_real, norm_of_nonneg hs.1.le, Circle.norm_coe, one_mul] at h1
    rw [norm_kernel]
    refine (rpow_le_rpow_of_nonpos (half_pos hu.1) (by nlinarith [rad_sq hu.2.le, sq_nonneg (1 - ‖rad u‖), hs.2, norm_nonneg (rad u)]) (by linarith)).trans_eq ?_
    rw [div_rpow hu.1.le zero_le_two, rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]

/-! ## Rigidity -/

lemma pw (he : -2 < e) (p : ℂ) (M : ℝ) : IntegrableOn (fun z ↦ ‖z - p‖ ^ e) (ball p M) area := by
  have := (measurePreserving_sub_right area p).integrableOn_comp_preimage (measurableEmbedding_subRight p) |>.2
    (integrableOn_ball_of_norm_le_rpow (f := fun z : ℂ ↦ ‖z‖ ^ e) (C := 1) (α := -e) (r := M) (by simp) (by simp; linarith) (.of_forall fun z ↦ by simp [abs_of_nonneg, rpow_nonneg]) (Measurable.aestronglyMeasurable (by fun_prop)))
  convert this using 1
  all_goals
    ext
    simp [dist_eq_norm]

section
variable (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : IsSimplyConnected Ω) (hK : IsBergmanKernel Ω K)

include ho hc in
/-- small powers of `(w - p) / M` -/
lemma branch (hp : p ∉ Ω) (hM : 0 < M) : ∃ L, DifferentiableOn ℂ L Ω ∧ ∀ s : ℝ, ∀ w ∈ Ω, ‖Complex.exp (s * L w)‖ = (‖w - p‖ / M) ^ s := by
  have h0 z (hz : z ∈ Ω) : _ / (M : ℂ) ≠ 0 := div_ne_zero (sub_ne_zero.2 (ne_of_mem_of_not_mem hz hp)) (mod_cast hM.ne')
  obtain ⟨L, hL, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hc ho (by fun_prop) fun ⟨z, hz, h⟩ ↦ h0 z hz h
  refine ⟨L, fun z hz ↦ (HasDerivAt.of_comp_left (hL.continuousAt (ho.mem_nhds hz)) (Complex.hasDerivAt_exp _) (((hasDerivAt_id z).sub_const p).div_const _)
    (Complex.exp_ne_zero _) (he.eventuallyEq_of_mem (ho.mem_nhds hz))).differentiableAt.differentiableWithinAt, fun s w hw ↦ ?_⟩
  rw [Complex.norm_exp, Complex.re_ofReal_mul, mul_comm, exp_mul, ← Complex.norm_exp, show Complex.exp _ = _ from he hw, norm_div, Complex.norm_of_nonneg hM.le]

include ho hK

/-- domination of holomorphic functions by the positive operator -/
lemma dom (hf : MemLp f 2 (area.restrict Ω)) (hh : DifferentiableOn ℂ h Ω) (H : ∀ w ∈ Ω, ‖h w‖ ≤ ‖f w‖) (hz : z ∈ Ω) : ‖h z‖ₑ ≤ domainPositiveProjection Ω K f z := by
  rw [← hK.reproduces h hh (hf.of_le (hh.continuousOn.aestronglyMeasurable ho.measurableSet) ((ae_restrict_mem ho.measurableSet).mono H)) z hz]
  refine (enorm_integral_le_lintegral_enorm _).trans (setLIntegral_mono' ho.measurableSet fun w hw ↦ ?_)
  rw [enorm_mul, ofReal_norm]
  gcongr
  exact enorm_le_iff_norm_le.2 (H w hw)

variable [IsFiniteMeasure (area.restrict Ω)]

include hc

lemma real_const (hz : z ∈ Ω) (h : ∫⁻ w in Ω, ‖K z w‖ₑ ∂area ≤ 1) : ∃ c, ∀ w ∈ Ω, K z w = c := by
  have hi : IntegrableOn (K z) Ω area := (hK.squareIntegrable z hz).integrable one_le_two
  have h1 := hK.reproduces 1 (differentiableOn_const _) (memLp_const _) z hz
  simp at h1
  have h2 : ∫ w in Ω, (K z w).re ∂area = 1 := (integral_re hi).trans (by simp [h1])
  have h3 : ∫ w in Ω, ‖K z w‖ ∂area ≤ 1 := by simpa [integral_norm_eq_lintegral_enorm hi.1] using ENNReal.toReal_mono ENNReal.one_ne_top h
  have h4 := (integral_eq_iff_of_ae_le hi.re hi.norm (.of_forall fun w ↦ Complex.re_le_norm _)).1 (le_antisymm (integral_mono hi.re hi.norm fun w ↦ Complex.re_le_norm _) (h3.trans_eq h2.symm))
  obtain ⟨c, hc⟩ := ((hK.holomorphic z hz).analyticOnNhd ho).eq_const_of_im_eq_const (c₀ := 0) (Measure.eqOn_open_of_ae_eq (μ := area) (by
    filter_upwards [h4, ae_restrict_mem ho.measurableSet] with w hw hwΩ
    rw [hK.hermitian w hwΩ z hz]
    simpa using Complex.abs_re_eq_norm.1 ((congrArg _ hw).trans (abs_norm _))) ho (Complex.continuous_im.comp_continuousOn (hK.holomorphic z hz).continuousOn) continuousOn_const) ho hc.isPathConnected.isConnected
  exact ⟨star c, fun w hw ↦ by rw [hK.hermitian z hz w hw, hc w hw]⟩

include hb

/-- If the weak type constant is one, then some kernel function is almost positive in the mean. -/
lemma center (h : weakTypeConstant (area.restrict Ω) (domainPositiveProjection Ω K) ≤ 1) : ∃ x ∈ Ω, ∫⁻ w in Ω, ‖K x w‖ₑ ∂area ≤ 1 := by
  have ha : area Ω ≠ ⊤ := by simpa using measure_ne_top (area.restrict Ω) univ
  obtain ⟨Q, hQ, hQc, hm⟩ := ho.measurableSet.exists_isCompact_sdiff_lt ha (ε := area Ω / 8) (by simp [(ho.measure_pos area hc.nonempty).ne'])
  have hQm := hQc.measurableSet.compl
  let g (δ : NNReal) (w : ℂ) : NNReal := 1 + δ + Qᶜ.indicator (fun _ ↦ 8 * δ) w
  have hn δ w : ‖(g δ w : ℂ)‖ = g δ w := by simp
  have hg δ : MemLp (fun w ↦ (g δ w : ℂ)) 2 (area.restrict Ω) := .of_bound (by fun_prop (disch := assumption)) (1 + δ + 8 * δ) (.of_forall fun w ↦ by
    rw [hn]
    by_cases h : w ∈ Q <;> simp [g, h])
  by_contra! H
  have key : ∀ᶠ δ in 𝓝 0, ∀ z ∈ closure Ω, z ∈ Ω → 1 + 2 * δ ≤ domainPositiveProjection Ω K (fun w ↦ g δ w) z :=
    hb.isCompact_closure.eventually_forall_of_forall_eventually fun x _ ↦ ?_
  · obtain ⟨δ, h1, hδ⟩ := ((key.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
    have h2 := (test ((hg δ).integrable one_le_two) (A := univ) ((ae_restrict_mem ho.measurableSet).mono fun z hz _ ↦ h1 z (subset_closure hz) hz)).trans h
    simp only [← ofReal_norm, hn, ENNReal.ofReal_coe_nnreal, g, ENNReal.coe_add, ENNReal.coe_indicator] at h2
    rw [lintegral_add_left (by fun_prop), lintegral_indicator_const hQm, Measure.restrict_apply hQm, inter_comm, ← sdiff_eq] at h2
    simp at h2
    rw [ENNReal.div_le_iff_le_mul (.inr (by simp)) (.inr (by simp)), one_mul, show (1 + 2 * δ : ENNReal) * area Ω = (1 + δ) * area Ω + δ * area Ω by ring, mul_comm 8, mul_assoc] at h2
    exact (ENNReal.mul_lt_of_lt_div' hm).not_ge ((ENNReal.mul_le_mul_iff_right (ENNReal.coe_ne_zero.2 (ne_of_gt hδ)) ENNReal.coe_ne_top).1 (ENNReal.le_of_add_le_add_left (by finiteness) h2))
  · by_cases hx : x ∈ Ω
    · obtain ⟨c, hc1, hcI⟩ := exists_between (H x hx)
      have h1 : ∀ᶠ z in 𝓝 x, c < ∫⁻ w in Ω, ‖K z w‖ₑ ∂area := by
        rw [← ho.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x, hx⟩, eventually_map, ← nhdsWithin_univ]
        exact lsc (F := fun (z : Ω) w ↦ ‖K z w‖ₑ) (fun z ↦ (hK.squareIntegrable z z.2).aestronglyMeasurable.enorm) ((ae_restrict_mem ho.measurableSet).mono fun w hw ↦
          (ContinuousAt.comp (f := Subtype.val) (g := fun z ↦ ‖K z w‖ₑ) ((hK.holomorphic w hw).differentiableAt (ho.mem_nhds hx)).continuousAt.enorm continuous_subtype_val.continuousAt).continuousWithinAt.lowerSemicontinuousWithinAt) c hcI
      have h2 : ∀ᶠ δ : NNReal in 𝓝 0, (1 + 2 * δ : ENNReal) < c := ((by fun_prop (disch := simp) : Continuous fun δ : NNReal ↦ (1 + 2 * δ : ENNReal)).tendsto' 0 1 (by simp)).eventually_lt_const hc1
      rw [nhds_prod_eq]
      filter_upwards [h2.prod_mk h1] with ⟨δ, z⟩ ⟨h3, h4⟩ hz
      refine (h3.trans h4).le.trans (lintegral_mono fun w ↦ ?_)
      rw [ofReal_norm, ← ofReal_norm (g δ w : ℂ), hn]
      exact le_mul_of_one_le_right' (by rw [ENNReal.ofReal_coe_nnreal]; exact ENNReal.one_le_coe_iff.2 (le_add_right le_self_add))
    · obtain ⟨M, hM, hΩ⟩ := hb.subset_ball_lt 0 x
      obtain ⟨L, hL, hE⟩ := branch ho hc hx hM
      obtain ⟨s, hEQ, hs⟩ := (((hQc.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ)) (P := fun s w ↦ ‖1 - Complex.exp (s * L w)‖ < 4⁻¹) fun w hw ↦ by
        have := (hL.differentiableAt (ho.mem_nhds (hQ hw))).continuousAt
        exact ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp)).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
      have h1 : ∀ᶠ z in 𝓝 x, (‖z - x‖ / M) ^ s < 2⁻¹ := (((by fun_prop : Continuous fun z ↦ ‖z - x‖ / M).rpow_const fun _ ↦ .inr (le_of_lt hs)).tendsto' x 0 (by simp [zero_rpow (ne_of_gt hs)])).eventually_lt_const (by simp)
      rw [nhds_prod_eq]
      filter_upwards [h1.prod_inr _] with ⟨δ, z⟩ hz hzΩ
      have h2 := dom ho hK (hg δ) (h := fun w ↦ 1 + 4 * δ * (1 - Complex.exp (s * L w))) (by fun_prop) (fun w hw ↦ ?_) hzΩ
      · refine .trans ?_ h2
        rw [← hE s z hzΩ] at hz
        rw [← ofReal_norm]
        refine .trans (by simp [ENNReal.ofReal_add, ENNReal.ofReal_mul]) (ENNReal.ofReal_le_ofReal ((?_ : (1 + 2 * δ : ℝ) ≤ _).trans (Complex.re_le_norm _)))
        simp
        nlinarith [mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans hz.le) δ.coe_nonneg]
      · rw [hn]
        refine (norm_add_le 1 (4 * δ * (1 - Complex.exp (s * L w)))).trans ?_
        by_cases h : w ∈ Q
        · have := hEQ w h
          simp [g, h]
          nlinarith [mul_le_mul_of_nonneg_left this.le δ.coe_nonneg]
        · have := hE s w hw ▸ rpow_le_one (by positivity) ((div_le_one hM).2 (mem_ball_iff_norm.1 (hΩ hw)).le) (le_of_lt hs)
          have := (norm_sub_le 1 (Complex.exp (s * L w))).trans (add_le_add_right this _)
          simp [g, h] at this ⊢
          nlinarith [mul_le_mul_of_nonneg_left this δ.coe_nonneg, δ.coe_nonneg]

omit hK in
/-- **Kuran's theorem**: the mean value property for square-integrable functions characterizes discs. -/
lemma kuran (hz : z ∈ Ω) (h : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f Ω → MemLp f 2 (area.restrict Ω) → f z = 0 → ∫ w in Ω, f w ∂area = 0) :
    ∃ R : ℝ, 0 < R ∧ Ω = ball z R := by
  have hne : Ωᶜ.Nonempty := nonempty_compl.2 (by rintro rfl; exact NormedSpace.unbounded_univ ℝ ℂ hb)
  obtain ⟨p, hp, hzp⟩ := ho.isClosed_compl.exists_infDist_eq_dist hne z
  have hr : 0 < infDist z Ωᶜ := (ho.isClosed_compl.notMem_iff_infDist_pos hne).1 (by simpa)
  have hB : ball z (infDist z Ωᶜ) ⊆ Ω := by simpa using ball_infDist_compl_subset (s := Ω) (x := z)
  generalize infDist z Ωᶜ = r at *
  refine ⟨r, hr, ?_⟩
  obtain ⟨M, hM, hΩ⟩ := hb.subset_ball_lt 0 p
  obtain ⟨L, hL, hE⟩ := branch ho hc hp hM
  have hn {w : ℂ} (hw : w ∈ Ω) : w - p ≠ 0 := sub_ne_zero.2 (ne_of_mem_of_not_mem hw hp)
  let F (s : ℝ) (w : ℂ) := Complex.exp (s * L w) * ((w - z) / (w - p))
  have hd (s : ℝ) : DifferentiableOn ℂ (F s) Ω := (hL.const_mul _).cexp.mul (.div (by fun_prop) (by fun_prop) fun w hw ↦ hn hw)
  have hm (s : ℝ) := (hd s).continuousOn.aestronglyMeasurable (μ := area) ho.measurableSet
  have hF (s : ℝ) : ∀ᵐ w ∂area.restrict Ω, ‖F s w‖ ≤ 2 * M / M ^ s * ‖‖w - p‖ ^ (s - 1)‖ := (ae_restrict_mem ho.measurableSet).mono fun w hw ↦ by
    have h3 := norm_pos_iff.2 (hn hw)
    have h4 : ‖w - z‖ ≤ 2 * M := by linarith [norm_sub_le_norm_sub_add_norm_sub w p z, norm_sub_rev z p, mem_ball_iff_norm.1 (hΩ hw), mem_ball_iff_norm.1 (hΩ hz)]
    rw [norm_of_nonneg (by positivity), norm_mul, hE s w hw, div_rpow h3.le hM.le, norm_div, rpow_sub_one h3.ne']
    calc _ ≤ ‖w - p‖ ^ s / M ^ s * (2 * M / ‖w - p‖) := by gcongr
      _ = _ := by field_simp
  have hi : IntegrableOn (F 0) Ω area := (((pw (e := 0 - 1) (by norm_num) p M).mono_set hΩ).norm.const_mul _).mono' (hm 0) (hF 0)
  -- the functions `F s` are square-integrable for positive `s`
  have h1 {s : ℝ} (hs : 0 < s) : ∫ w in Ω, F s w ∂area = 0 := by
    refine h _ (hd s) (.of_le_mul ((memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable (by fun_prop))).2 (((pw (e := 2 * s - 2) (by linarith) p M).mono_set hΩ).congr ((ae_restrict_mem ho.measurableSet).mono fun w hw ↦ ?_))) (hm s) (hF s)) (by simp [F])
    have h3 := norm_pos_iff.2 (hn hw)
    simp only
    rw [← rpow_mul_natCast h3.le]
    ring_nf
  have h2 : ∫ w in Ω, F 0 w ∂area = 0 := by
    refine (continuousWithinAt_of_dominated (s := Ioi 0) (.of_forall hm) ?_ hi.norm (.of_forall fun w ↦ by fun_prop)).eq_const_of_mem_closure (by simp) fun s hs ↦ h1 hs
    filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [ae_restrict_mem ho.measurableSet] with w hw
    rw [norm_mul, norm_mul, hE s w hw, hE 0 w hw, rpow_zero]
    gcongr
    exact rpow_le_one (by positivity) ((div_le_one hM).2 (mem_ball_iff_norm.1 (hΩ hw)).le) (le_of_lt hs)
  have hS := ho.measurableSet.diff (measurableSet_ball (x := z) (ε := r))
  have h4 : ∫ w in Ω \ ball z r, (F 0 w).re ∂area = 0 := by
    refine (integral_re (hi.mono_set sdiff_subset)).trans ?_
    rw [setIntegral_sdiff measurableSet_ball hi hB, h2, mean_ball hr ((hd 0).mono hB) (hi.mono_set hB)]
    simp [F]
  have h5 {w : ℂ} (hw : w ∈ Ω \ ball z r) : 0 < (F 0 w).re := by
    have h6 := Complex.normSq_pos.2 (hn hw.1)
    have h7 : ‖z - p‖ ^ 2 ≤ ‖w - z‖ ^ 2 := by
      gcongr
      simpa [← dist_eq_norm, ← hzp] using hw.2
    simp only [F, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, Complex.div_re, ← add_div]
    refine div_pos ?_ h6
    simp [Complex.sq_norm, Complex.normSq_apply] at h6 h7 ⊢
    linarith
  rw [setIntegral_eq_zero_iff_of_nonneg_ae ((ae_restrict_mem hS).mono fun w hw ↦ (h5 hw).le) (hi.mono_set sdiff_subset).re, EventuallyEq, ae_restrict_iff' hS] at h4
  have h3 : area (Ω \ ball z r) = 0 := measure_eq_zero_iff_ae_notMem.2 (h4.mono fun w hw hw1 ↦ (h5 hw1).ne' (hw hw1))
  refine (hB.antisymm ?_).symm
  rw [← interior_closedBall z hr.ne', ho.subset_interior_iff, ← sdiff_eq_empty, ← (ho.sdiff isClosed_closedBall).measure_eq_zero_iff area]
  exact measure_mono_null (sdiff_subset_sdiff_right ball_subset_closedBall) h3

end

/-! ## Main results -/

theorem positive_constant_eq_one_iff_disk (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbounded : Bornology.IsBounded Ω) (hconnected : IsSimplyConnected Ω)
    (K : ℂ → ℂ → ℂ) (hK : IsBergmanKernel Ω K) :
    weakTypeConstant (area.restrict Ω) (domainPositiveProjection Ω K) = 1 ↔
      ∃ c : ℂ, ∃ R : ℝ, 0 < R ∧ Ω = Metric.ball c R := by
  have : IsFiniteMeasure (area.restrict Ω) := isFiniteMeasure_restrict.2 hbounded.measure_lt_top.ne
  constructor
  · intro h
    obtain ⟨x, hx, h1⟩ := center hopen hbounded hconnected hK h.le
    obtain ⟨c, hc⟩ := real_const hopen hconnected hK hx h1
    have h2 (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f Ω) (hf2 : MemLp f 2 (area.restrict Ω)) : c * ∫ w in Ω, f w ∂area = f x := by
      rw [← hK.reproduces f hf hf2 x hx, ← integral_const_mul]
      exact setIntegral_congr_fun hopen.measurableSet fun w hw ↦ by simp [hc w hw]
    refine ⟨x, kuran hopen hbounded hconnected hx fun f hf hf2 h0 ↦ ?_⟩
    have h3 := h2 1 (differentiableOn_const _) (memLp_const _)
    have h4 := h2 f hf hf2
    rw [h0] at h4
    exact (mul_eq_zero.1 h4).resolve_left (by rintro rfl; simp at h3)
  · rintro ⟨c, R, hR, rfl⟩
    refine le_antisymm (sInf_le (ball_bound hR hK)) (.trans ?_ (test (l := 1) (A := univ) (f := 1) (integrable_const 1) ((ae_restrict_mem measurableSet_ball).mono fun z hz _ ↦ by
      simpa using dom hopen hK (f := 1) (h := 1) (memLp_const 1) (differentiableOn_const 1) (by simp) hz)))
    simp [ENNReal.div_self (hopen.measure_pos area hconnected.nonempty).ne' (measure_ball_lt_top (μ := area)).ne]

theorem weightedPositiveProjection_constant_eq (α : ℝ) (hα : -1 < α) :
    weakTypeConstant (weightedArea α) (weightedPositiveProjection α) = ENNReal.ofReal (gammaConstant α) :=
  (sInf_le (weak hα)).antisymm (lower hα)

theorem weightedProjection_constant_le (α : ℝ) (hα : -1 < α) :
    weakTypeConstant (weightedArea α) (fun f z ↦ ‖weightedProjection α f z‖ₑ) ≤ ENNReal.ofReal (gammaConstant α) := by
  refine sInf_le fun f hf t ht ↦ (weak hα f hf t ht).trans' ?_
  gcongr
  simpa [weightedProjection, weightedPositiveProjection] using enorm_integral_le_lintegral_enorm fun w ↦ weightedKernel α z w * f w

theorem positiveProjection_constant_eq_one : weakTypeConstant diskArea positiveProjection = 1 := by
  simpa [at_zero] using weightedPositiveProjection_constant_eq 0 (by simp)

theorem projection_constant_eq_one : weakTypeConstant diskArea (fun f z ↦ ‖projection f z‖ₑ) = 1 :=
  le_antisymm (by simpa [at_zero] using weightedProjection_constant_le 0 (by simp)) (by simpa [at_zero] using one_le_weightedProjection_constant 0 (by simp))

end BergmanWeakType
