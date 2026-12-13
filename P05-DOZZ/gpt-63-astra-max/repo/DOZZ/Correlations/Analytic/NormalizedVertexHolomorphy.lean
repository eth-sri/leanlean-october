/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Complex.Charge
public import DOZZ.GMC.SharpMoments.WeightedLocalRange
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Order.LeftRightNhds

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped _root_.ENNReal

/-! The equator correction in the vertex increment argument. -/

/-- Circle mean of the regular equator pin. -/
def equatorCircleMean (z : ℂ) (r : ℝ) : ℝ :=
  ∫ w, Real.log (normPlus w) ∂circleMeasure z r

/-- The concentric covariance retains both equator circle means. -/
theorem circle_covariance_concentric
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (z : ℂ) (r s : ℝ) :
    covariance (Xc · z r) (Xc · z s) P =
      min r s + equatorCircleMean z r + equatorCircleMean z s := by
  simp [circleAverage_covariance P X Xc hX hc, sub_self, nnnorm_zero,
    circleLogPotential_concentric, neg_neg, equatorCircleMean,
    integral_log_normPlus_circleMeasure_eq_closed]

/-! Exponential decay and exact charge degree of the equator correction. -/

/-- The regular circle pin differs from its center value by at most the circle radius. -/
theorem equator_circle_mean_abs_le (z : ℂ) (r : ℝ) :
    |equatorCircleMean z r - Real.log (normPlus z)| ≤ Real.exp (-r) := by
  unfold equatorCircleMean
  rw [CirclePotential.integral_circleMeasure_eq_circleAverage
    CirclePotential.continuous_log_normPlus.measurable]
  exact CirclePotential.abs_circleAverage_log_normPlus_sub_le z (Real.exp_pos _)

/-! Exact averaged insertion kernels outside the retained-region holes. -/

/-- Outside an insertion circle, averaging changes only the regular equator pin. -/
theorem retained_vertex_potential (x z : ℂ) (r : ℝ)
    (hx : Real.exp (-r) ≤ ‖x - z‖) :
    (∫ v, gffKernel x v ∂circleMeasure z r) =
      Real.log (normPlus x / ‖x - z‖) + equatorCircleMean z r := by
  have hn : 0 < normPlus x := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [CirclePotential.integral_gffKernel_circleMeasure]
  simp [CirclePotential.innerPot, max_eq_left hx,
    Real.log_div hn.ne' (lt_of_lt_of_le (Real.exp_pos _) hx).ne']
  have hmean : CirclePotential.regAvg z r = equatorCircleMean z r := (CirclePotential.integral_circleMeasure_eq_circleAverage
      CirclePotential.continuous_log_normPlus.measurable z r).symm
  rw [hmean]
  ring

/-! Bounded retained regions exhausting the plane away from the fixed insertion points. -/

/-- The retained region uses inward holes and an outward boundary at the same scale. -/
def retainedRegion {N : ℕ} (z : Fin N → ℂ) (r : ℝ) : Set ℂ :=
  {x | ‖x‖ < Real.exp r ∧ ∀ i, Real.exp (-r) < ‖x - z i‖}

theorem retainedRegion_isOpen {N : ℕ} (z : Fin N → ℂ) (r : ℝ) :
    IsOpen (retainedRegion z r) := by
  have he : retainedRegion z r =
      {x | ‖x‖ < Real.exp r} ∩ ⋂ i, {x | Real.exp (-r) < ‖x - z i‖} := by
    ext x
    simp only [retainedRegion, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  exact he ▸ (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const
      (continuous_id.sub continuous_const).norm))

theorem retainedRegion_isBounded {N : ℕ} (z : Fin N → ℂ) (r : ℝ) :
    Bornology.IsBounded (retainedRegion z r) := by
  have hb : Bornology.IsBounded (Metric.ball (0 : ℂ) (Real.exp r)) := Metric.isBounded_ball
  apply hb.subset
  intro x hx
  exact Metric.mem_ball.mpr (by simpa using hx.1)

theorem retainedRegion_mono {N : ℕ} (z : Fin N → ℂ) :
    Monotone (retainedRegion z) := by
  intro r s hrs x hx
  exact ⟨hx.1.trans_le (Real.exp_le_exp.mpr hrs), fun i =>
    lt_of_le_of_lt (Real.exp_le_exp.mpr (neg_le_neg hrs)) (hx.2 i)⟩

/-- Every point other than an insertion eventually belongs to every retained region. -/
theorem eventually_mem_retainedRegion {N : ℕ} (z : Fin N → ℂ) (x : ℂ)
    (hx : ∀ i, x ≠ z i) : ∀ᶠ n : ℕ in atTop, x ∈ retainedRegion z n := by
  have hin : ∀ᶠ n : ℕ in atTop, ∀ i, Real.exp (-n) < ‖x - z i‖ := by
    rw [eventually_all]
    intro i
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr (hx i))))
  filter_upwards [((Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _), hin] with n ho hi
  exact ⟨ho, hi⟩

/-- Restricting any measurable weight to the retained regions converges to its full mass when
the original measure has no insertion atoms. The weight may be singular at those atoms. -/
theorem retained_weighted_mass_tendsto {N : ℕ} (μ : Measure ℂ)
    (z : Fin N → ℂ) (hatom : ∀ i, μ {z i} = 0)
    (w : ℂ → ℝ≥0∞) :
    Tendsto (fun n : ℕ => ∫⁻ x in retainedRegion z n, w x ∂μ) atTop
      (𝓝 (∫⁻ x, w x ∂μ)) := by
  let ν := μ.withDensity w
  have hne : ∀ᵐ x ∂ν, ∀ i, x ≠ z i := by
    rw [ae_all_iff]
    intro i
    exact measure_eq_zero_iff_ae_notMem.mp
      ((withDensity_absolutelyContinuous μ w) (hatom i))
  have ht := tendsto_measure_iUnion_atTop (μ := ν)
    ((retainedRegion_mono z).comp (fun n m => Nat.cast_le.mpr))
  simp only [Function.comp_def] at ht
  rw [show ν (⋃ n : ℕ, retainedRegion z n) = ν Set.univ by
    apply measure_congr
    filter_upwards [hne] with x hx
    exact propext ⟨fun _ => Set.mem_univ x, fun _ => Set.mem_iUnion.mpr (eventually_mem_retainedRegion z x hx).exists⟩] at ht
  have he (n : ℕ) : ν (retainedRegion z n) =
      ∫⁻ x in retainedRegion z n, w x ∂μ :=
    withDensity_apply w (retainedRegion_isOpen z n).measurableSet
  have he0 : ν Set.univ = ∫⁻ x, w x ∂μ := by
    rw [withDensity_apply w MeasurableSet.univ, Measure.restrict_univ]
  simpa [he, he0] using ht

/-! The exact outward vertex used in the canonical and mixed infinity frames. -/

/-- The outward origin circle mean of the equator pin is its nonnegative logarithmic radius. -/
theorem outward_equator_mean (r : ℝ) (hr : 0 ≤ r) :
    equatorCircleMean 0 (-r) = r := by
  unfold equatorCircleMean
  rw [integral_log_normPlus_circleMeasure_origin_eq_max]
  grind

/-! Gaussian closure for inward and outward vertices at different circle radii. -/

/-- Addition preserves the Gaussian closure of the same distribution field. -/
theorem gaussianL2Limit_add {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (L K : Ω → ℝ)
    (hL : IsGaussianL2Limit P X L) (hK : IsGaussianL2Limit P X K) :
    IsGaussianL2Limit P X (fun ω => L ω + K ω) := by
  obtain ⟨hmL, f, hf⟩ := hL
  obtain ⟨hmK, g, hg⟩ := hK
  refine ⟨hmL.add hmK, (fun n => f n + g n), ?_⟩
  have he n : (fun ω => L ω + K ω - X ω (f n + g n)) =
      (fun ω => L ω - X ω (f n)) + (fun ω => K ω - X ω (g n)) := by
    funext ω
    simp
    ring
  have hb n := eLpNorm_add_le (μ := P) (p := (2 : ℝ≥0∞))
    (f := fun ω => L ω - X ω (f n)) (g := fun ω => K ω - X ω (g n)) (by norm_num)
  have ht := hf.add hg
  simp only [zero_add] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le)
  intro n
  change eLpNorm (fun ω => L ω + K ω - X ω (f n + g n)) 2 P ≤ _
  rw [he]
  exact hb n

/-- Any finite sum of Gaussian closure variables remains in that closure. -/
theorem isGaussianL2Limit_finset_sum {Ω I : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (L : I → Ω → ℝ) (S : Finset I)
    (hL : ∀ i ∈ S, IsGaussianL2Limit P X (L i)) :
    IsGaussianL2Limit P X (fun ω => ∑ i ∈ S, L i ω) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by simp, (fun _ => 0), ?_⟩
    simp
  | @insert i S hi ih =>
    simpa only [Finset.sum_insert hi] using
      gaussianL2Limit_add P X _ _ (hL i (Finset.mem_insert_self _ _)) (ih (fun j hj => hL j (Finset.mem_insert_of_mem hj)))

/-- Mixed inward/outward circle vertices supply the literal Gaussian closure premise of GMC tilt. -/
theorem circle_vertices_gaussianL2Limit
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (α : Fin N → ℝ) (z : Fin N → ℂ) (r : Fin N → ℝ) :
    IsGaussianL2Limit P X (fun ω => ∑ i, α i * Xc ω (z i) (r i)) := by
  apply isGaussianL2Limit_finset_sum P X _ Finset.univ
  intro i _
  simpa using circleAverage_sum_isGaussianL2Limit P X hX Xc hXc
    (fun _ : Fin 1 => α i) (fun _ : Fin 1 => z i) (r i)

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory Topology
open scoped BoundedContinuousFunction _root_.ENNReal

/-! Uniform covariance potentials for mixed inward and outward circle vertices. -/

/-- Finite sums commute with the uncentered second moment for square-integrable coordinates. -/
theorem gaussianCovariance_finset_sum_right
    {Ω I : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℝ) (L : I → Ω → ℝ) (S : Finset I)
    (hY : MemLp Y 2 P) (hL : ∀ i ∈ S, MemLp (L i) 2 P) :
    gaussianCovariance P Y (fun ω => ∑ i ∈ S, L i ω) =
      ∑ i ∈ S, gaussianCovariance P Y (L i) := by
  unfold gaussianCovariance
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum]
  intro i hi
  exact hY.integrable_mul (hL i hi)

/-- Mixed-radius vertices supply the global bounded continuous covariance potential required by
GMC tilt, with the exact averaged Green kernel as its value. -/
theorem mixed_circle_covariance_uniform
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (α : Fin N → ℝ) (z : Fin N → ℂ) (r : Fin N → ℝ) :
    ∃ c : BoundedContinuousFunction ℂ ℝ,
      (∀ x, c x = ∑ i, α i * ∫ v, gffKernel x v ∂circleMeasure (z i) (r i)) ∧
      TendstoUniformly (fun s x => gaussianCovariance P (fun ω => Xc ω x s)
        (fun ω => ∑ i, α i * Xc ω (z i) (r i))) c atTop := by
  classical
  have hsingle (i : Fin N) : ∃ c : BoundedContinuousFunction ℂ ℝ,
      (∀ x, c x = α i * ∫ v, gffKernel x v ∂circleMeasure (z i) (r i)) ∧
      TendstoUniformly (fun s x => gaussianCovariance P (fun ω => Xc ω x s)
        (fun ω => α i * Xc ω (z i) (r i))) c atTop := by
    simpa using circleAverage_sum_covariance_uniform P X hX Xc hXc
      (fun _ : Fin 1 => α i) (fun _ : Fin 1 => z i) (r i)
  choose c hc hconv using hsingle
  let C := ∑ i, c i
  have hC (x : ℂ) : C x = ∑ i, c i x := by simp [C]
  have hcov (s : ℝ) (x : ℂ) :=
    gaussianCovariance_finset_sum_right P _ _ Finset.univ (hXc.2.1 x s)
      (fun i _ => (hXc.2.1 (z i) (r i)).const_mul (α i))
  refine ⟨C, fun x => ?_, ?_⟩
  · simp [hC, hc]
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hd : 0 < ε / (N + 1) := div_pos hε (by positivity)
    filter_upwards [(eventually_all.mpr fun i => (Metric.tendstoUniformly_iff.mp (hconv i)) _ hd)] with s hs x
    rw [hC, hcov, Real.dist_eq, ← Finset.sum_sub_distrib]
    have hN : N * (ε / (N + 1)) < ε := by
      have hp : (0 : ℝ) < N + 1 := by positivity
      rw [← mul_div_assoc, div_lt_iff₀ hp]
      nlinarith
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_ |>.trans_lt hN
    refine le_of_le_of_eq (Finset.sum_le_sum fun i _ => by exact (hs i x).le) ?_
    simp

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal

/-! Finite-dimensional Gaussian laws for the vertex coordinates. -/

/-! Strict parameter neighborhoods for the finite-insertion extended Seiberg domain. -/

/-- The background charge varies continuously away from zero. -/
theorem continuousAt_Q {γ : ℝ} (hγ : γ ≠ 0) : ContinuousAt Q γ := by
  unfold Q
  fun_prop

/-- All strict admissibility inequalities persist on a joint parameter neighborhood. -/
theorem extendedSeibergN_mem_nhds {N : ℕ} (q : ℝ × (Fin N → ℝ))
    (hq : 0 < q.1) (hq2 : q.1 < 2) (ha : ExtendedSeibergN q.1 q.2) :
    {p : ℝ × (Fin N → ℝ) | 0 < p.1 ∧ p.1 < 2 ∧ ExtendedSeibergN p.1 p.2} ∈ 𝓝 q := by
  /- The finite-insertion zero-mode exponent varies jointly continuously away from zero. -/
  have continuousAt_nPointSExp : ContinuousAt (fun p => nPointSExp p.1 p.2) q := by
    unfold nPointSExp
    refine (ContinuousAt.sub ?_ (continuousAt_const.mul
      ((continuousAt_Q hq.ne').comp continuousAt_fst))).div continuousAt_fst hq.ne'
    fun_prop
  have hQ := (continuousAt_Q hq.ne').comp continuousAt_fst
  have hs := (continuousAt_nPointSExp).neg
  have hc : ∀ i, ContinuousAt (·.2 i) q :=
    fun i => (continuous_apply i).continuousAt.comp continuousAt_snd
  have hroot : ∀ᶠ p in 𝓝 q, ∀ i, p.2 i < Q p.1 := by
    simpa using fun i => (hc i).eventually_lt hQ (ha.1 i)
  have hinsert : ∀ᶠ p in 𝓝 q, ∀ i, -nPointSExp p.1 p.2 <
      2 / p.1 * (Q p.1 - p.2 i) := by
    simpa using fun i => hs.eventually_lt ((fun i => (continuousAt_const.div continuousAt_fst hq.ne').mul (hQ.sub (hc i))) i) (ha.2.2 i)
  filter_upwards [continuousAt_const.eventually_lt continuousAt_fst hq,
    continuousAt_fst.eventually_lt continuousAt_const hq2,
    hroot, hs.eventually_lt (continuousAt_const.div (continuousAt_fst.pow 2) (pow_ne_zero _ hq.ne')) ha.2.1, hinsert] with p hp hp2 hr hbulk hins
  exact ⟨hp, hp2, hr, hbulk, hins⟩

/-! Strict real charge inequalities supply every margin used by the analytic estimates. -/

/-- Around each strictly admissible real charge vector one can choose a common upper charge,
a small positive annular moment, and a higher positive endpoint moment with strict slack.
The lower endpoint leaves room for the derivative power. -/
theorem real_charge_moment_budget {I : Type*} [Fintype I]
    (γ : ℝ) (hγ : 0 < γ) (α : I → ℝ) (p : ℝ)
    (ha : ∀ i, α i < Q γ) (hp : p < 4 / γ ^ 2)
    (hpi : ∀ i, p < 2 / γ * (Q γ - α i)) :
    ∃ A a gap m g lo hi q b : ℝ,
      (∀ i, |α i| < A) ∧ (∀ i, α i < a) ∧ 0 < gap ∧ a + gap < Q γ ∧
      0 < m ∧ m ≤ 1 ∧ m < min (4 / γ ^ 2) (2 / γ * (Q γ - (a + gap))) ∧
      0 < g ∧ lo ≤ 0 ∧ lo < p - 1 ∧ 0 ≤ hi ∧ p < hi ∧ 1 < q ∧ |p| < b ∧
      hi * q + g ≤ 4 / γ ^ 2 ∧ hi * q + g ≤ 2 / γ * (Q γ - a) := by
  classical
  have hb0 : 0 < 4 / γ ^ 2 := by positivity
  have hi0 (i : I) : 0 < 2 / γ * (Q γ - α i) :=
    mul_pos (by positivity) (sub_pos.mpr (ha i))
  have eb : ∀ᶠ t in 𝓝[>] (max p 0), t ∈ Ioo (max p 0) (4 / γ ^ 2) :=
    Ioo_mem_nhdsGT (max_lt hp hb0)
  obtain ⟨t, ht, hti⟩ := (eb.and (eventually_all.mpr (fun i => Ioo_mem_nhdsGT (max_lt (hpi i) (hi0 i))))).exists
  have ht0 : 0 < t := (le_max_right p 0).trans_lt ht.1
  have hpt : p < t := (le_max_left p 0).trans_lt ht.1
  let u := Q γ - γ * t / 2
  have hau (i : I) : α i < u := by
    have hi := mul_lt_mul_of_pos_right (hti i).2 hγ
    have he : (2 / γ * (Q γ - α i)) * γ = 2 * (Q γ - α i) := by field_simp
    rw [he] at hi
    dsimp only [u]
    nlinarith
  obtain ⟨a, hαa, ha0⟩ := ((eventually_all.mpr (fun i => by
    filter_upwards [Ioo_mem_nhdsLT (hau i)] with a ha
    exact ha.1)).and (Ioo_mem_nhdsLT (by linarith : u - 1 < u))).exists
  have hau' : a < u := ha0.2
  have haQ : a < Q γ := by dsimp only [u] at hau'; nlinarith
  have htroot : t < 2 / γ * (Q γ - a) := by
    apply (mul_lt_mul_iff_of_pos_right hγ).mp
    have he : (2 / γ * (Q γ - a)) * γ = 2 * (Q γ - a) := by field_simp
    rw [he]
    dsimp only [u] at hau'
    nlinarith
  let gap := (Q γ - a) / 2
  have hgap : 0 < gap := by dsimp only [gap]; linarith
  have hgapQ : a + gap < Q γ := by dsimp only [gap]; linarith
  let T := min (4 / γ ^ 2) (2 / γ * (Q γ - (a + gap)))
  have hT : 0 < T := lt_min hb0 (mul_pos (by positivity) (by linarith))
  let m := min 1 T / 2
  have hm : 0 < m := half_pos (lt_min zero_lt_one hT)
  have hmT : m < T := by
    have := min_le_right 1 T
    dsimp only [m]
    linarith
  have hm1 : m ≤ 1 := by
    have := min_le_left 1 T
    dsimp only [m]
    linarith
  let hi := (max p 0 + t) / 2
  have hhi : 0 < hi := by dsimp only [hi]; nlinarith [le_max_right p 0]
  have hphi : p < hi := by dsimp only [hi]; linarith [le_max_left p 0]
  have hhit : hi < t := by dsimp only [hi]; linarith [ht.1]
  let q := 1 + (t - hi) / (2 * hi)
  have hq : 1 < q := by linarith [div_pos (sub_pos.mpr hhit) (by positivity : 0 < 2 * hi)]
  have hhiq : hi * q = (hi + t) / 2 := by dsimp only [q]; field_simp; ring
  let g := (t - hi * q) / 2
  have hg : 0 < g := by dsimp only [g]; linarith
  have hgt : hi * q + g < t := by dsimp only [g]; linarith
  let A := 1 + ∑ i, |α i|
  have hA (i : I) : |α i| < A := by
    have he := Finset.single_le_sum (f := fun j => |α j|)
      (fun j _ => abs_nonneg (α j)) (Finset.mem_univ i)
    linarith
  let lo := min (-1) (p - 2)
  exact ⟨A, a, gap, m, g, lo, hi, q, |p| + 1, hA, hαa, hgap, hgapQ, hm, hm1,
    hmT, hg, (min_le_left _ _).trans (by norm_num), (min_le_right _ _).trans_lt (by linarith), hhi.le, hphi, hq, by linarith, hgt.le.trans ht.2.le, hgt.le.trans htroot.le⟩

/-! Fixed separated insertion geometry for the local analytic construction. -/

/-- Distinct finitely many insertions admit one positive disk separation, bounded by `1/8`. -/
theorem separated_geometry {N : ℕ} (z : Fin N → ℂ) (hz : Function.Injective z) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ ∀ j k, j ≠ k → 2 * δ ≤ ‖z j - z k‖ := by
  have esep : ∀ᶠ δ in 𝓝[>] 0, ∀ j k, j ≠ k → 2 * δ ≤ ‖z j - z k‖ := by
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro k
    by_cases h : j = k
    · exact Filter.Eventually.of_forall (fun _ hne => (hne h).elim)
    · have hn := norm_pos_iff.mpr
        (sub_ne_zero.mpr (fun he => h (hz he)))
      filter_upwards [Ioo_mem_nhdsGT (half_pos hn)] with δ hδ
      intro _
      linarith [hδ.2]
  have eδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 (1 / 8) :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨δ, hδ, hs⟩ := (eδ.and esep).exists
  grind

/-! The small-annulus derivative estimate for complex mass powers. -/

/-- Adding a nonnegative annular mass changes a complex power by at most its size times a
sum of endpoint derivative powers. Both signs of the real exponent are covered. -/
theorem cpow_mass_increment_le (Z Y : ℝ) (hZ : 0 < Z) (hY : 0 ≤ Y) (p : ℂ) :
    ‖((Z + Y : ℝ) : ℂ) ^ p - Z ^ p‖ ≤
      ‖p‖ * (Z ^ (p.re - 1) + (Z + Y) ^ (p.re - 1)) * Y := by
  let F : ℝ → ℂ := fun x => x ^ p
  let D : ℝ → ℂ := fun x => p * x ^ (p - 1)
  have hd (x : ℝ) (hx : x ∈ Icc Z (Z + Y)) : HasDerivAt F (D x) x := by
    have hp : 0 < x := hZ.trans_le hx.1
    exact (Complex.hasStrictDerivAt_cpow_const
      (Complex.ofReal_mem_slitPlane.mpr hp)).hasDerivAt.comp_ofReal
  have hb (x : ℝ) (hx : x ∈ Ico Z (Z + Y)) :
      ‖D x‖ ≤ ‖p‖ * (Z ^ (p.re - 1) + (Z + Y) ^ (p.re - 1)) := by
    have hp : 0 < x := hZ.trans_le hx.1
    rw [norm_mul, norm_cpow_positive x hp, Complex.sub_re, Complex.one_re]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg p)
    rcases le_or_gt 0 (p.re - 1) with he | he
    · have h := Real.rpow_le_rpow hp.le hx.2.le he
      exact h.trans (le_add_of_nonneg_left (Real.rpow_nonneg hZ.le _))
    · have h := Real.rpow_le_rpow_of_nonpos hZ hx.1 he.le
      exact h.trans (le_add_of_nonneg_right (Real.rpow_nonneg (by linarith) _))
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x hx => (hd x hx).hasDerivWithinAt) hb _
    (show Z + Y ∈ Icc Z (Z + Y) from ⟨by linarith, le_rfl⟩)
  linarith

/-! Common lower- and upper-mass envelopes for varying complex powers. -/

/-- On a positive mass interval, every exponent between a nonpositive lower endpoint and a
nonnegative upper endpoint is controlled by the corresponding endpoint masses. -/
theorem rpow_between_mass_envelope (L x U lo p hi : ℝ)
    (hL : 0 < L) (hLx : L ≤ x) (hxU : x ≤ U)
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi) (hlop : lo ≤ p) (hphi : p ≤ hi) :
    x ^ p ≤ L ^ lo + U ^ hi := by
  have hx := hL.trans_le hLx
  rcases le_total x 1 with hx1 | hx1
  · have hm := Real.rpow_le_rpow_of_nonpos hL hLx hlo
    exact ((Real.rpow_le_rpow_of_exponent_ge hx hx1 hlop).trans hm).trans (le_add_of_nonneg_right (Real.rpow_nonneg (hx.trans_le hxU).le _))
  · exact ((Real.rpow_le_rpow_of_exponent_le hx1 hphi).trans (Real.rpow_le_rpow hx.le hxU hhi)).trans (le_add_of_nonneg_left (Real.rpow_nonneg hL.le _))

/-- A single mass envelope controls both the derivative and the absolute value bounds of a
complex-power increment, uniformly over the given exponent range. -/
theorem cpow_common_envelope (L Z Y U lo hi : ℝ) (p : ℂ)
    (hL : 0 < L) (hLZ : L ≤ Z) (hY : 0 ≤ Y) (hZU : Z + Y ≤ U)
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi) (hlop : lo ≤ p.re - 1) (hphi : p.re ≤ hi) :
    ‖((Z + Y : ℝ) : ℂ) ^ p - Z ^ p‖ ≤
      (2 * ‖p‖ * (L ^ lo + U ^ hi)) * Y ∧
    ‖((Z + Y : ℝ) : ℂ) ^ p - Z ^ p‖ ≤ 2 * (L ^ lo + U ^ hi) := by
  have hZ := hL.trans_le hLZ
  have hZU' := (le_add_of_nonneg_right hY).trans hZU
  have hLZY := hLZ.trans (le_add_of_nonneg_right hY)
  have hz := rpow_between_mass_envelope L Z U lo p.re hi
    hL hLZ hZU' hlo hhi (by linarith) hphi
  have hzy := rpow_between_mass_envelope L _ U lo p.re hi
    hL hLZY hZU hlo hhi (by linarith) hphi
  constructor
  · apply (cpow_mass_increment_le Z Y hZ hY p).trans
    apply mul_le_mul_of_nonneg_right _ hY
    have := mul_le_mul_of_nonneg_left (add_le_add (rpow_between_mass_envelope L Z U lo _ hi
      hL hLZ hZU' hlo hhi hlop (by linarith)) (rpow_between_mass_envelope L _ U lo _ hi
      hL hLZY hZU hlo hhi hlop (by linarith))) (norm_nonneg p)
    nlinarith
  · refine le_trans (norm_sub_le _ _) ?_
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (add_pos_of_pos_of_nonneg hZ hY), Complex.norm_cpow_eq_rpow_re_of_pos hZ]
    linarith

/-! A common canonical limit for an eventually holomorphic geometric Cauchy family. -/

/-- Uniform summable increments on an open set produce the canonical holomorphic limit even
when finitely many initial cutoff functions are not holomorphic. -/
theorem holomorphic_limit_of_eventual_geometric {N : ℕ}
    (U : Set (Fin N → ℂ)) (hU : IsOpen U) (F : ℕ → (Fin N → ℂ) → ℂ)
    (K κ : ℝ) (hK : 0 ≤ K) (hκ : 0 < κ)
    (hF : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ (F n) U ∧
      ∀ x ∈ U, ‖F (n + 1) x - F n x‖ ≤ K * Real.exp (-κ * n)) :
    DifferentiableOn ℂ (fun x => limUnder atTop (F · x)) U ∧
      TendstoUniformlyOn F (fun x => limUnder atTop (F · x)) atTop U := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hF
  let G (n : ℕ) := F (n + n₀)
  let r := Real.exp (-κ)
  have hr := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hκ)
  have hstep : ∀ x ∈ U, ∀ n : ℕ, dist (G n x) (G (n + 1) x) ≤ K * r ^ n := by
    intro x hx n
    have hn := (hn₀ _ (Nat.le_add_left n₀ n)).2 x hx
    have he : ((n + n₀ : ℕ) : ℝ) ≥ n := by norm_num
    calc
      _ = ‖F ((n + n₀) + 1) x - F (n + n₀) x‖ := by
        rw [dist_comm, dist_eq_norm]
        grind
      _ ≤ K * Real.exp (-κ * (n + n₀ : ℕ)) := hn
      _ ≤ K * Real.exp (-κ * n) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith)) hK
    rw [show -κ * n = n * (-κ) by ring, Real.exp_nat_mul]
  have hconv : ∀ x ∈ U, ∃ L, Tendsto (F · x) atTop (𝓝 L) := by
    intro x hx
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric _ _ hr (hstep x hx))
    exact ⟨L, (tendsto_add_atTop_iff_nat n₀).mp hL⟩
  let f := fun x => limUnder atTop (F · x)
  have hbound : Tendsto (K * r ^ · / (1 - r)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hr).const_mul K).div_const (1 - r)
  have hUG : TendstoUniformlyOn G f atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hbound.eventually (gt_mem_nhds hε)] with n hn x hx
    rw [dist_comm]
    exact ((fun x hx => dist_le_of_le_geometric_of_tendsto _ _ hr (hstep x hx) ((fun x hx => (tendsto_add_atTop_iff_nat n₀).mpr ((fun x hx => tendsto_nhds_limUnder (hconv x hx)) x hx)) x hx)) x hx n).trans_lt hn
  refine ⟨(differentiableOn_of_tendstoLocallyUniformlyOn_fin U hU G f (fun n => (hn₀ _ (Nat.le_add_left n₀ n)).1)
    hUG.tendstoLocallyUniformlyOn).1, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hUG ε hε)
  filter_upwards [eventually_ge_atTop _] with n hn x hx
  have hn₀ := (Nat.le_add_left n₀ k).trans hn
  have he := hk _ ((Nat.le_sub_iff_add_le hn₀).mpr hn) x hx
  simpa only [G, Nat.sub_add_cancel hn₀] using he

/-! Real vertex tilting with mixed inward and outward circle radii. -/

/-! Full covariance expansion of the real joint Wick polynomial. -/

/-- Joint variance is the quadratic form of the full raw covariance matrix. -/
theorem vertex_variance_expansion
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) (L : I → Ω → ℝ) (hL : ∀ i, MemLp (L i) 2 P) (a : I → ℝ) :
    gaussianVariance P (fun ω => ∑ i, a i * L i ω) =
      ∑ i, ∑ j, a i * a j * gaussianCovariance P (L i) (L j) := by
  classical
  let Z (i : I) (ω : Ω) := a i * L i ω
  have hm (i : I) := (hL i).const_mul (a i)
  change gaussianCovariance P (fun ω => ∑ i, Z i ω) (fun ω => ∑ i, Z i ω) = _
  rw [gaussianCovariance_finset_sum_right P _ Z Finset.univ (memLp_finsetSum Finset.univ (fun i _ => hm i)) (fun i _ => hm i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [DOZZ.Assembly.gaussianCovariance_comm,
    gaussianCovariance_finset_sum_right P (Z i) Z Finset.univ (hm i) (fun j _ => hm j)]
  apply Finset.sum_congr rfl
  intro j _
  unfold gaussianCovariance
  conv_lhs => arg 2; equals fun ω => (a i * a j) * (L i ω * L j ω) =>
    funext ω
    dsimp only [Z]
    ring
  rw [integral_const_mul]

/-! The real-limit passage for increasing retained regions. -/

/-- Increasing retained masses converge in every fixed real moment for which the appropriate
endpoint envelope is finite: the full mass for positive powers and the first retained mass for
negative powers. -/
theorem retained_mass_moment_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℕ → Ω → ℝ≥0∞) (g : Ω → ℝ≥0∞) (p : ℝ)
    (hf : ∀ n, AEMeasurable (f n) P)
    (horder : ∀ᵐ ω ∂P, ∀ n, f 0 ω ≤ f n ω ∧ f n ω ≤ g ω)
    (hlim : ∀ᵐ ω ∂P, Tendsto (f · ω) atTop (𝓝 (g ω)))
    (hpos : 0 ≤ p → (∫⁻ ω, g ω ^ p ∂P) < ⊤)
    (hneg : p < 0 → (∫⁻ ω, f 0 ω ^ p ∂P) < ⊤) :
    Tendsto (fun n => ∫⁻ ω, f n ω ^ p ∂P) atTop (𝓝 (∫⁻ ω, g ω ^ p ∂P)) := by
  let bound : Ω → ℝ≥0∞ := fun ω => if 0 ≤ p then g ω ^ p else f 0 ω ^ p
  apply tendsto_lintegral_of_dominated_convergence'
    bound
  · exact fun n => (hf n).pow_const p
  · intro n
    filter_upwards [horder] with ω hω
    dsimp [bound]
    split_ifs with hp
    · exact ENNReal.rpow_le_rpow (hω n).2 hp
    · exact ennreal_rpow_antitone_of_nonpos (hω n).1 (lt_of_not_ge hp).le
  · grind
  · filter_upwards [hlim] with ω hω
    exact ENNReal.continuous_rpow_const.continuousAt.tendsto.comp hω

/-! Real moment envelopes for the charge-independent mass in finite-radius vertex observables. -/

/-- On bounded nonempty open sets, the unweighted chaos mass is positive and finite almost surely. -/
theorem open_mass_pos_finite_ae
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (O : Set ℂ) (ho : IsOpen O) (hb : Bornology.IsBounded O) (hn : O.Nonempty) :
    ∀ᵐ ω ∂P, M ω O ≠ 0 ∧ M ω O ≠ ⊤ := by
  have hm := gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM O ho.measurableSet
  have hp : 1 < 4 / γ ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hγ)]
    nlinarith
  filter_upwards [ae_lt_top' (hm.pow_const (1 : ℝ)) ((equatorGFF_GMC_moment_range P X hX γ hγ hγ2 M hM O ho hb hn 1).mpr hp).ne,
    ae_lt_top' (hm.pow_const (-1 : ℝ)) ((equatorGFF_GMC_moment_range P X hX γ hγ hγ2 M hM O ho hb hn (-1)).mpr
      (show (-1 : ℝ) < 4 / γ ^ 2 by linarith)).ne] with ω h1 h2
  constructor
  · intro hz
    rw [hz, ENNReal.zero_rpow_of_neg (by norm_num : (-1 : ℝ) < 0)] at h2
    exact lt_irrefl _ h2
  · simpa using h1.ne

/-- Every real power below the bulk threshold is integrable for the real retained mass. -/
theorem open_mass_real_power_integrable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (O : Set ℂ) (ho : IsOpen O) (hb : Bornology.IsBounded O) (hn : O.Nonempty)
    (p : ℝ) (hp : p < 4 / γ ^ 2) :
    Integrable (fun ω => (M ω O).toReal ^ p) P := by
  have hm := gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM O ho.measurableSet
  have hmeas : AEMeasurable (fun ω => (M ω O).toReal ^ p) P := by
    fun_prop
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  calc
    _ = ∫⁻ ω, M ω O ^ p ∂P := by
      apply lintegral_congr_ae
      filter_upwards [(open_mass_pos_finite_ae P X hX γ hγ hγ2 M hM O ho hb hn)] with ω hω
      rw [Real.enorm_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _),
        ← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hω.1 hω.2), ENNReal.ofReal_toReal hω.2]
    _ < ⊤ := (equatorGFF_GMC_moment_range P X hX γ hγ hγ2 M hM O ho hb hn p).mpr hp

/-! A fixed exterior disk supplies all negative moments of retained Coulomb masses. -/

/-- A sufficiently large retained region contains the fixed exterior disk used for negative
moments. This inclusion is uniform in the charge vector. -/
theorem exterior_ball_subset_retainedRegion
    {N : ℕ} (z : Fin N → ℂ) (R : ℝ) (hR : 1 ≤ R)
    (hz : ∀ i, 2 * ‖z i‖ ≤ R) (r : ℝ) (hr : 0 ≤ r) (hout : R + 2 ≤ Real.exp r) :
    Metric.ball (((R + 1 : ℝ)) : ℂ) (1 / 8) ⊆ retainedRegion z r := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hc : ‖(((R + 1 : ℝ)) : ℂ)‖ = R + 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hupper := norm_sub_norm_le x (((R + 1 : ℝ)) : ℂ)
  have hlower := norm_sub_norm_le (((R + 1 : ℝ)) : ℂ) x
  rw [norm_sub_rev, hc] at hlower
  rw [hc] at hupper
  refine ⟨by linarith, fun i => ?_⟩
  have hi := norm_sub_norm_le x (z i)
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)
  linarith [hz i]

/-- The fixed-disk lower bound persists after restricting to a retained region containing that
disk. This applies to every charge vector, without a first-moment condition. -/
theorem retained_coulomb_mass_ge_exterior_ball
    {N : ℕ} (μ : Measure ℂ) (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf : ℝ)
    (O : Set ℂ) (R : ℝ) (hR : 1 ≤ R) (hz : ∀ i, 2 * ‖z i‖ ≤ R)
    (hO : Metric.ball (((R + 1 : ℝ)) : ℂ) (1 / 8) ⊆ O) :
    ENNReal.ofReal (2 ^ (-∑ j, |γ * α j|)) *
        ENNReal.ofReal ((R + 2) ^ (-|γ * αinf|)) *
        μ (Metric.ball ((R + 1 : ℝ)) (1 / 8)) ≤
      ∫⁻ x in O, coulombWeight γ α z αinf x ∂μ := by
  have hl := coulombMass_ge_exterior_ball (μ.restrict O) γ α z αinf hR hz
  rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
    Set.inter_eq_left.mpr hO, coulombMass_eq_lintegral_coulombWeight] at hl
  exact hl

/-- All nonpositive real moments of a retained weighted mass are finite as soon as one fixed
exterior disk is retained. -/
theorem retained_coulomb_mass_nonpos_moment_finite
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf : ℝ) (O : Set ℂ)
    (R : ℝ) (hR : 1 ≤ R) (hz : ∀ i, 2 * ‖z i‖ ≤ R)
    (hO : Metric.ball (((R + 1 : ℝ)) : ℂ) (1 / 8) ⊆ O) (p : ℝ) (hp : p ≤ 0) :
    (∫⁻ ω, (∫⁻ x in O, coulombWeight γ α z αinf x ∂M ω) ^ p ∂P) < ⊤ := by
  let c := ENNReal.ofReal (2 ^ (-∑ j, |γ * α j|)) *
    ENNReal.ofReal ((R + 2) ^ (-|γ * αinf|))
  let B := Metric.ball (((R + 1 : ℝ)) : ℂ) (1 / 8)
  have hc0 : c ≠ 0 := mul_ne_zero
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)).ne'
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by linarith) _)).ne'
  have hct : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  calc
    _ ≤ ∫⁻ ω, (c * M ω B) ^ p ∂P := lintegral_mono (fun ω =>
      ennreal_rpow_antitone_of_nonpos
        (retained_coulomb_mass_ge_exterior_ball (M ω) γ α z αinf O R hR hz hO) hp)
    _ = c ^ p * (∫⁻ ω, M ω B ^ p ∂P) := by
      simp_rw [ennreal_mul_rpow_of_ne_zero_ne_top _ _ hc0 hct p]
      exact lintegral_const_mul'' _ ((gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM B
        Metric.isOpen_ball.measurableSet).pow_const p)
  exact ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_ne_zero hc0 hct).lt_top (gmc_ball_moment_lt_top_any_center P X hX γ hγ hγ2 M hM _ _
    (by norm_num) le_rfl p (lt_of_le_of_lt hp (by positivity)))

/-! A charge-independent lower random mass for all retained Coulomb integrals. -/

/-- A bounded charge box admits one deterministic positive multiplier of a fixed disk mass as
a lower bound, uniformly over every retained set containing that disk. -/
theorem retained_uniform_disk_lower {N : ℕ} (μ : Measure ℂ)
    (γ : ℝ) (hγ : 0 < γ) (A : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf : ℝ)
    (hα : ∀ i, |α i| ≤ A) (hinf : |αinf| ≤ A)
    (O : Set ℂ) (R : ℝ) (hR : 1 ≤ R) (hz : ∀ i, 2 * ‖z i‖ ≤ R)
    (hO : Metric.ball (((R + 1 : ℝ)) : ℂ) (1 / 8) ⊆ O) :
    (ENNReal.ofReal (2 ^ (-(N * (γ * A)))) *
      ENNReal.ofReal ((R + 2) ^ (-(γ * A)))) *
        μ (Metric.ball (R + 1 : ℝ) (1 / 8)) ≤
      ∫⁻ x in O, coulombWeight γ α z αinf x ∂μ := by
  have hsum : ∑ j, |γ * α j| ≤ N * (γ * A) := by
    calc
      _ ≤ ∑ _j : Fin N, γ * A := Finset.sum_le_sum (fun j _ => by
        rw [abs_mul, abs_of_pos hγ]
        bound)
      _ = _ := by simp
  have hi : |γ * αinf| ≤ γ * A := by
    rw [abs_mul, abs_of_pos hγ]
    exact mul_le_mul_of_nonneg_left hinf hγ.le
  have hc : ENNReal.ofReal (2 ^ (-(N * (γ * A)))) *
      ENNReal.ofReal ((R + 2) ^ (-(γ * A))) ≤
      ENNReal.ofReal (2 ^ (-∑ j, |γ * α j|)) *
        ENNReal.ofReal ((R + 2) ^ (-|γ * αinf|)) := by
    apply mul_le_mul'
    · exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    · bound
  exact (mul_le_mul' hc le_rfl).trans
    (retained_coulomb_mass_ge_exterior_ball μ γ α z αinf O R hR hz hO)

/-! Real moment identification of the retained Coulomb cutoff. -/

/-- Every strictly admissible fixed moment of the retained Coulomb cutoff converges to the
literal full Coulomb moment. Positive and negative powers use their respective proved envelopes. -/
theorem retained_coulomb_moment_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α : Fin N → ℝ) (z : Fin N → ℂ) (hz : Function.Injective z) (αinf p : ℝ)
    (hpbulk : p < 4 / γ ^ 2) (hproot : ∀ i, p < 2 / γ * (Q γ - α i))
    (hpinf : p < 2 / γ * (Q γ - αinf)) :
    Tendsto (fun n : ℕ => ∫⁻ ω,
      (∫⁻ x in retainedRegion z n, coulombWeight γ α z αinf x ∂M ω) ^ p ∂P)
      atTop (𝓝 (∫⁻ ω, coulombMass γ (M ω) α z αinf ^ p ∂P)) := by
  let : IsProbabilityMeasure P := hX.1
  let R := 1 + 2 * ∑ j, ‖z j‖
  obtain ⟨hR, hzR⟩ := coulomb_exterior_radius_bounds z
  obtain ⟨n0, hn0⟩ := ((Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (R + 2)).exists
  let f (n : ℕ) (ω : Ω) := ∫⁻ x in retainedRegion z (n + n0 : ℕ),
    coulombWeight γ α z αinf x ∂M ω
  let g (ω : Ω) := coulombMass γ (M ω) α z αinf
  have hf (n : ℕ) :=
    gmc_setLIntegral_aemeasurable P X hX γ hγ hγ2 M hM _
      (measurable_coulombWeight γ α z αinf) _
      (retainedRegion_isOpen z ((n + n0 : ℕ) : ℝ)).measurableSet
  have hpos (hp : 0 ≤ p) : (∫⁻ ω, g ω ^ p ∂P) < ⊤ := by
    rcases eq_or_lt_of_le hp with hp0 | hp0
    · simp only [← hp0, ENNReal.rpow_zero, lintegral_const, measure_univ, mul_one]
      exact ENNReal.one_lt_top
    · exact coulombMass_moment_lt_top_of_pos P X hX γ hγ hγ2 M hM z hz α αinf p hp0
        hpbulk hproot hpinf
  have hneg (hp : p < 0) : (∫⁻ ω, f 0 ω ^ p ∂P) < ⊤ := by
    simpa only [f, zero_add] using
      retained_coulomb_mass_nonpos_moment_finite P X hX γ hγ hγ2 M hM α z αinf
        _ R hR hzR (exterior_ball_subset_retainedRegion z R hR hzR n0
          (Nat.cast_nonneg _) hn0) p hp.le
  have ht := retained_mass_moment_limit P f g p hf (by
    filter_upwards [] with ω n
    constructor
    · apply lintegral_mono_set
      exact retainedRegion_mono z (Nat.cast_le.mpr
        (by simp))
    · exact setLIntegral_le_lintegral _ _) (by
    filter_upwards [(ae_all_iff.mpr
      (fun i => gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM (z i)))] with ω hω
    simpa only [f, g, Function.comp_def, coulombMass_eq_lintegral_coulombWeight] using
      (retained_weighted_mass_tendsto _ z hω
        _).comp (tendsto_add_atTop_nat n0)) hpos hneg
  dsimp only [f, g] at ht
  exact (tendsto_add_atTop_iff_nat n0).mp ht

/-! Holomorphy of finite-radius Wick vertices with a retained, charge-independent GMC mass. -/

/-- Sum of the complex charges as a continuous linear functional. -/
def chargeSumCLM (N : ℕ) : (Fin N → ℂ) →L[ℂ] ℂ :=
  ∑ i : Fin N, ContinuousLinearMap.proj i

/-- The continuous linear charge sum has the expected coordinate formula. -/
theorem chargeSumCLM_apply {N : ℕ} (α : Fin N → ℂ) :
    chargeSumCLM N α = ∑ i, α i := by
  simp [chargeSumCLM]

/-! Joint Wick normalization and the exact equator pin correction for mixed frames. -/

/-- The final coordinate is the outward vertex at the origin. -/
def mixedVertexCenters {N : ℕ} (z : Fin N → ℂ) : Fin (N + 1) → ℂ := Fin.snoc z 0

/-- Finite vertices shrink inward while the last circle expands outward. -/
def mixedVertexTimes (N : ℕ) (r : ℝ) : Fin (N + 1) → ℝ :=
  Fin.snoc (fun _ => r) (-r)

/-- The complex continuation of the negative zero-mode exponent. -/
def complexMomentPower {N : ℕ} (γ : ℝ) (β : Fin N → ℂ) : ℂ :=
  - (((-2 * Q γ / γ : ℝ) : ℂ) + (γ : ℂ)⁻¹ * ∑ i, β i)

/-- Joint Wick normalization uses the full covariance matrix of the actual vertex coordinates. -/
def jointVertexPolynomial
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω)
    (Xc : Ω → ℂ → ℝ → ℝ) (z : Fin N → ℂ) (r : Fin N → ℝ) (β : Fin N → ℂ) : ℂ :=
  -(∑ i, ∑ j, β i * β j *
    (gaussianCovariance P (fun ω => Xc ω (z i) (r i))
      (fun ω => Xc ω (z j) (r j)) : ℂ)) / 2

/-- The pin factor cancels the constant equator contribution to the tilted retained mass.
Joint rather than coordinatewise Wick normalization removes the deterministic pair factor;
the finite-position Coulomb prefactor can then be multiplied after taking the limit. -/
def normalizedVertexPolynomial
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω)
    (Xc : Ω → ℂ → ℝ → ℝ) (γ : ℝ) (z : Fin N → ℂ) (r : ℝ)
    (β : Fin (N + 1) → ℂ) : ℂ :=
  jointVertexPolynomial P Xc (mixedVertexCenters z) (mixedVertexTimes N r) β -
    complexMomentPower γ β * (γ : ℂ) *
      ∑ i, β i.castSucc * (equatorCircleMean (z i) r : ℂ)

/-- The normalized cutoff observable retains a charge-independent unweighted mass. -/
def normalizedVertexMoment
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω)
    (Xc : Ω → ℂ → ℝ → ℝ) (M : Ω → Measure ℂ) (O : Set ℂ)
    (γ : ℝ) (z : Fin N → ℂ) (r : ℝ) (β : Fin (N + 1) → ℂ) : ℂ :=
  ∫ ω, Complex.exp (normalizedVertexPolynomial P Xc γ z r β +
    ∑ i, β i * (Xc ω (mixedVertexCenters z i) (mixedVertexTimes N r i) : ℂ)) *
    ((M ω O).toReal : ℂ) ^ complexMomentPower γ β ∂P

/-- The exact joint Wick and equator-normalized cutoff family is integrable and holomorphic
throughout the finite-radius bulk moment half-space. -/
theorem normalized_vertex_moment_holomorphic
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (O : Set ℂ) (ho : IsOpen O) (hb : Bornology.IsBounded O) (hn : O.Nonempty)
    (z : Fin N → ℂ) (r : ℝ) :
    (∀ β : Fin (N + 1) → ℂ, (complexMomentPower γ β).re < 4 / γ ^ 2 →
      Integrable (fun ω => Complex.exp (normalizedVertexPolynomial P Xc γ z r β +
        ∑ i, β i * (Xc ω (mixedVertexCenters z i) (mixedVertexTimes N r i) : ℂ)) *
        ((M ω O).toReal : ℂ) ^ complexMomentPower γ β) P) ∧
    DifferentiableOn ℂ (normalizedVertexMoment P Xc M O γ z r)
      {β | (complexMomentPower γ β).re < 4 / γ ^ 2} := by
  /- A finite collection of circle-average vertex coordinates has a Gaussian vector law. -/
  have circle_vertex_hasGaussianLaw :
      HasGaussianLaw (fun ω i => Xc ω ((mixedVertexCenters z) i) ((mixedVertexTimes N r) i)) P := by
    have hparam := (circleAverage_isGaussianProcess P X Xc hX hXc).1.comp_right (fun i => ((mixedVertexCenters z) i, (mixedVertexTimes N r) i))
    apply hasGaussianLaw_pi_of_linearCombinations _
    · exact hparam.aemeasurable
    · intro a
      exact (hparam.smul a).hasGaussianLaw_fun_sum
  let := hX.1
  let A : Ω → ℝ := fun ω => (M ω O).toReal
  have hinv (q : ℝ) (hq : 0 < q) : Integrable (A · ^ (-q)) P := by
    apply open_mass_real_power_integrable P X hX γ hγ hγ2 M hM O ho hb hn
    linarith [show 0 < 4 / γ ^ 2 by positivity]
  have hmoment (p : ℝ) (_ : 0 ≤ p) (hp : p < 4 / γ ^ 2) :=
    open_mass_real_power_integrable P X hX γ hγ hγ2 M hM O ho hb hn p hp
  have hd := differentiableOn_gaussian_charge_moment P univ isOpen_univ
    (fun ω i => Xc ω (mixedVertexCenters z i) (mixedVertexTimes N r i))
    (circle_vertex_hasGaussianLaw) A (ENNReal.measurable_toReal.comp_aemeasurable (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM O ho.measurableSet)) (by
        filter_upwards [open_mass_pos_finite_ae P X hX γ hγ hγ2 M hM O ho hb hn] with ω hω
        exact ENNReal.toReal_pos hω.1 hω.2)
    (4 / γ ^ 2) (by positivity) hinv hmoment
    (normalizedVertexPolynomial P Xc γ z r) (by
      unfold normalizedVertexPolynomial jointVertexPolynomial complexMomentPower
      fun_prop)
    ((-2 * Q γ / γ : ℝ) : ℂ) ((γ : ℂ)⁻¹ • chargeSumCLM (N + 1))
  constructor
  · intro β hβ
    simpa only [complexMomentPower, A, smul_apply, smul_eq_mul,
      chargeSumCLM_apply] using hd.1 β ⟨mem_univ β, (by
        simpa only [complexMomentPower, smul_apply, smul_eq_mul,
          chargeSumCLM_apply, Complex.neg_re] using hβ)⟩
  · unfold normalizedVertexMoment
    simpa only [normalizedVertexMoment, complexMomentPower, A,
      smul_apply, smul_eq_mul, chargeSumCLM_apply, mem_univ, true_and,
      Complex.neg_re] using hd.2

/-! Exact retained Coulomb kernels for the mixed finite and infinity frame. -/

/-- The Coulomb weight including the infinity charge is the exponential of its logarithmic
potential away from the finite roots. -/
theorem coulomb_weight_exp_log_infinity {N : ℕ} (γ : ℝ) (α : Fin N → ℝ)
    (z : Fin N → ℂ) (αinf : ℝ) (x : ℂ) (hx : ∀ i, x ≠ z i) :
    coulombWeight γ α z αinf x = ENNReal.ofReal
      (Real.exp ((∑ i, γ * α i * Real.log (normPlus x / ‖x - z i‖)) +
        γ * αinf * Real.log (normPlus x))) := by
  /- Away from all roots, the all-finite Coulomb weight is an exponential of logarithms. -/
  have coulomb_weight_exp_log :
      coulombWeight γ α z 0 x = ENNReal.ofReal
        (Real.exp (∑ i, γ * α i * Real.log (normPlus x / ‖x - z i‖))) := by
    have hn : 0 < normPlus x := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hd (i : Fin N) := norm_pos_iff.mpr (sub_ne_zero.mpr (hx i))
    simp [coulombWeight, mul_zero, ENNReal.rpow_eq_pow, ENNReal.rpow_zero, mul_one]
    simp_rw [ENNReal.ofReal_rpow_of_pos (div_pos hn (hd _)),
      Real.rpow_def_of_pos (div_pos hn (hd _))]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _), ← Real.exp_sum]
    grind
  have hn : 0 < normPlus x := lt_of_lt_of_le one_pos (le_max_left _ _)
  conv_lhs => equals coulombWeight γ α z 0 x *
    ENNReal.ofReal (normPlus x) ^ (γ * αinf) =>
    unfold coulombWeight
    simp only [mul_zero, ENNReal.rpow_eq_pow, ENNReal.rpow_zero, mul_one]
  rw [coulomb_weight_exp_log, ENNReal.ofReal_rpow_of_pos hn, Real.rpow_def_of_pos hn,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  ring_nf

/-- The mixed tilted measure on a retained region is exactly the singular Coulomb mass,
including the charge at infinity and its deterministic equator factor. -/
theorem mixed_tilted_retained_measure_eq {N : ℕ}
    (μ : Measure ℂ) (γ : ℝ) (β : Fin (N + 1) → ℝ) (z : Fin N → ℂ) (r : ℝ) (hr : 0 ≤ r)
    (O : Set ℂ) (ho : MeasurableSet O) (hO : O ⊆ retainedRegion z r) :
    μ.withDensity (fun x => ENNReal.ofReal (Real.exp (γ * ∑ i, β i *
      ∫ v, gffKernel x v ∂circleMeasure (mixedVertexCenters z i)
        (mixedVertexTimes N r i)))) O =
      ENNReal.ofReal (Real.exp (γ * ∑ i, β i.castSucc * equatorCircleMean (z i) r)) *
        ∫⁻ x in O, coulombWeight γ (β ·.castSucc) z (β (Fin.last N)) x ∂μ := by
  rw [withDensity_apply _ ho,
    ← lintegral_const_mul _ (measurable_coulombWeight γ (fun i => β i.castSucc) z (β (Fin.last N)))]
  apply setLIntegral_congr_fun ho
  intro x hx
  /- On the retained region, mixed circle averaging produces precisely the finite Coulomb
weight with the final charge at infinity, times the finite equator pin factor. -/
  change ENNReal.ofReal (Real.exp (γ * ∑ i, β i *
    ∫ v, gffKernel x v ∂circleMeasure (mixedVertexCenters z i)
      (mixedVertexTimes N r i))) =
    _ *
      _
  have hx : x ∈ retainedRegion z r := hO hx
  have hne (i : Fin N) : x ≠ z i := by
    intro he
    have hh := hx.2 i
    simp only [he, sub_self, norm_zero] at hh
    exact (not_lt_of_ge (Real.exp_pos _).le) hh
  rw [coulomb_weight_exp_log_infinity γ _ z _ x hne,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  rw [Fin.sum_univ_castSucc]
  simp [mixedVertexCenters, mixedVertexTimes, Fin.snoc_castSucc, Fin.snoc_last,
    show (∫ v, gffKernel x v ∂circleMeasure 0 (-r)) = Real.log (normPlus x) by
        rw [CirclePotential.integral_gffKernel_circleMeasure]
        simp [CirclePotential.innerPot, sub_zero, neg_neg, max_eq_right hx.1.le, Real.log_exp]
        conv_lhs => rhs; equals r =>
          unfold CirclePotential.regAvg
          rw [← CirclePotential.integral_circleMeasure_eq_circleAverage
            CirclePotential.continuous_log_normPlus.measurable]
          exact outward_equator_mean r hr
        ring]
  simp_rw [retained_vertex_potential x _ r (hx.2 _).le, mul_add]
  simp [Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  ring_nf

/-! Exact real values of the jointly normalized mixed-frame retained observable. -/

/-- The equator normalization cancels the tilted mass constant exactly. The formula is valid
for every real power; finiteness is supplied separately by the proved moment bounds. -/
theorem normalized_real_vertex_tilt
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (β : Fin (N + 1) → ℝ) (z : Fin N → ℂ) (r : ℝ) (hr : 0 ≤ r)
    (O : Set ℂ) (ho : MeasurableSet O) (hO : O ⊆ retainedRegion z r) (p : ℝ) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp
      ((∑ i, β i * Xc ω (mixedVertexCenters z i) (mixedVertexTimes N r i)) -
        gaussianVariance P (fun ω' => ∑ i, β i *
          Xc ω' (mixedVertexCenters z i) (mixedVertexTimes N r i)) / 2 -
        p * γ * ∑ i, β i.castSucc * equatorCircleMean (z i) r)) * M ω O ^ p ∂P) =
      ∫⁻ ω, (∫⁻ x in O,
        coulombWeight γ (β ·.castSucc) z (β (Fin.last N)) x ∂M ω) ^ p ∂P := by
  /- Inward and outward vertices at different radii tilt the same retained mass by the sum of their
exact averaged Green kernels. This applies the general GMC tilt `DOZZ.equatorGFF_GMC_tilt` with
proved premises. -/
  have mixed_vertex_tilt_retained_mass (z : Fin (N + 1) → ℂ) (r : Fin (N + 1) → ℝ) (O : Set ℂ)
      (ho : MeasurableSet O) (p : ℝ) :
      (∫⁻ ω, ENNReal.ofReal (Real.exp ((∑ i, β i * Xc ω (z i) (r i)) -
          gaussianVariance P (fun ω' => ∑ i, β i * Xc ω' (z i) (r i)) / 2)) * M ω O ^ p ∂P) =
        ∫⁻ ω, (M ω).withDensity (fun x => ENNReal.ofReal (Real.exp
          (γ * ∑ i, β i * ∫ v, gffKernel x v ∂circleMeasure (z i) (r i)))) O ^ p ∂P := by
    let L : Ω → ℝ := fun ω => ∑ i, β i * Xc ω (z i) (r i)
    obtain ⟨c, hc, hcov⟩ := mixed_circle_covariance_uniform P X hX Xc hXc β z r
    let H : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞ := fun _ μ => μ O ^ p
    simpa only [L, H, hc] using equatorGFF_GMC_tilt P X hX γ hγ hγ2 M hM Xc hXc L (circle_vertices_gaussianL2Limit P X hX Xc hXc β z r) c hcov H (((Measure.measurable_coe ho).comp measurable_snd).pow_const p)
  let A := γ * ∑ i, β i.castSucc * equatorCircleMean (z i) r
  let C := ENNReal.ofReal (Real.exp A)
  let K := ENNReal.ofReal (Real.exp (-p * A))
  have hc0 : C ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hct : C ≠ ⊤ := ENNReal.ofReal_ne_top
  let L (ω : Ω) := ∑ i, β i * Xc ω (mixedVertexCenters z i) (mixedVertexTimes N r i)
  have he (ω : Ω) : ENNReal.ofReal (Real.exp
      (L ω - gaussianVariance P L / 2 - p * γ *
        ∑ i, β i.castSucc * equatorCircleMean (z i) r)) =
      K * ENNReal.ofReal (Real.exp (L ω - gaussianVariance P L / 2)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  change (∫⁻ ω, ENNReal.ofReal (Real.exp (L ω - gaussianVariance P L / 2 -
    p * γ * ∑ i, β i.castSucc * equatorCircleMean (z i) r)) * M ω O ^ p ∂P) = _
  simp_rw [he, mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    mixed_vertex_tilt_retained_mass
      (mixedVertexCenters z) (mixedVertexTimes N r) O ho p]
  simp_rw [mixed_tilted_retained_measure_eq _ γ β z r hr O ho hO]
  change K * (∫⁻ ω, (C * ∫⁻ x in O,
    coulombWeight γ (fun i => β i.castSucc) z (β (Fin.last N)) x ∂M ω) ^ p ∂P) = _
  simp_rw [ennreal_mul_rpow_of_ne_zero_ne_top C _ hc0 hct p]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_ne_zero hc0 hct), ← mul_assoc]
  conv_lhs => lhs; equals 1 =>
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    conv_lhs => arg 1; arg 1; equals 0 => ring
    rw [Real.exp_zero, ENNReal.ofReal_one]
  rw [one_mul]

/-! Real restriction of the complex joint Wick and equator normalization. -/

/-- The complex affine mass power restricts to the literal real zero-mode power. -/
theorem complexMomentPower_ofReal {N : ℕ} (γ : ℝ) (β : Fin N → ℝ) :
    complexMomentPower γ (fun i => β i) =
      ((2 * Q γ - ∑ i, β i) / γ : ℝ) := by
  unfold complexMomentPower
  push_cast
  ring

/-! Real restriction of the holomorphic normalized cutoff is the retained Coulomb moment. -/

/-- The actual complex cutoff observable, on real charges, equals the literal retained Coulomb
moment with the final charge at infinity. No additional analytic identity is assumed. -/
theorem normalized_vertex_moment_ofReal
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (β : Fin (N + 1) → ℝ) (z : Fin N → ℂ) (r : ℝ) (hr : 0 ≤ r)
    (O : Set ℂ) (ho : IsOpen O) (hb : Bornology.IsBounded O) (hn : O.Nonempty)
    (hO : O ⊆ retainedRegion z r) :
    normalizedVertexMoment P Xc M O γ z r (fun i => (β i : ℂ)) =
      ((∫⁻ ω, (∫⁻ x in O,
        coulombWeight γ (β ·.castSucc) z (β (Fin.last N)) x ∂M ω) ^
          ((2 * Q γ - ∑ i, β i) / γ) ∂P).toReal : ℂ) := by
  let p := (2 * Q γ - ∑ i, β i) / γ
  let L (ω : Ω) := ∑ i, β i * Xc ω (mixedVertexCenters z i) (mixedVertexTimes N r i)
  let F (ω : Ω) := Real.exp (L ω - gaussianVariance P L / 2 -
    p * γ * ∑ i, β i.castSucc * equatorCircleMean (z i) r) * (M ω O).toReal ^ p
  have he (ω : Ω) :
      Complex.exp (normalizedVertexPolynomial P Xc γ z r (fun i => (β i : ℂ)) +
        ∑ i, (β i : ℂ) * (Xc ω (mixedVertexCenters z i) (mixedVertexTimes N r i) : ℂ)) *
        ((M ω O).toReal : ℂ) ^ complexMomentPower γ (fun i => (β i : ℂ)) =
      (F ω : ℂ) := by
    /- The full complex normalization restricts to the real jointly Wick-normalized tilt density
with the exact deterministic pin cancellation. -/
    have normalizedVertexPolynomial_ofReal (γ : ℝ) (z : Fin N → ℂ) (r : ℝ) (β : Fin (N + 1) → ℝ) :
        normalizedVertexPolynomial P Xc γ z r (fun i => (β i : ℂ)) =
          ((-gaussianVariance P (fun ω => ∑ i, β i * Xc ω (mixedVertexCenters z i)
              (mixedVertexTimes N r i)) / 2 -
            ((2 * Q γ - ∑ i, β i) / γ) * γ *
              ∑ i, β i.castSucc * equatorCircleMean (z i) r : ℝ) : ℂ) := by
      have jointVertexPolynomial_ofReal (z : Fin (N + 1) → ℂ) (r : Fin (N + 1) → ℝ)
          (hm : ∀ i, MemLp (Xc · (z i) (r i)) 2 P) (β : Fin (N + 1) → ℝ) :
          jointVertexPolynomial P Xc z r (fun i => (β i : ℂ)) =
            ((-gaussianVariance P (fun ω => ∑ i, β i * Xc ω (z i) (r i)) / 2 : ℝ) : ℂ) := by
        rw [vertex_variance_expansion P _ hm β]
        unfold jointVertexPolynomial
        push_cast
        rfl
      unfold normalizedVertexPolynomial
      rw [jointVertexPolynomial_ofReal _ _ (fun i => hXc.2.1 _ _) β,
        complexMomentPower_ofReal]
      push_cast
      rfl
    simp only [normalizedVertexPolynomial_ofReal, complexMomentPower_ofReal,
      ← Complex.ofReal_cpow ENNReal.toReal_nonneg, F, L, p]
    push_cast
    congr 2
    ring
  have hm := gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM O ho.measurableSet
  have hE : (∫⁻ ω, ENNReal.ofReal (F ω) ∂P) =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (L ω - gaussianVariance P L / 2 -
        p * γ * ∑ i, β i.castSucc * equatorCircleMean (z i) r)) * M ω O ^ p ∂P := by
    apply lintegral_congr_ae
    filter_upwards [(open_mass_pos_finite_ae P X hX γ hγ hγ2 M hM O ho hb hn)] with ω hω
    simp [F, ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hω.1 hω.2), ENNReal.ofReal_toReal hω.2]
  unfold normalizedVertexMoment
  simp_rw [he]
  rw [integral_complex_ofReal, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun ω =>
    mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg ENNReal.toReal_nonneg _))) (((Real.measurable_exp.comp ((Measurable.sub_const (by
      apply Finset.measurable_sum
      intro i _
      exact (circleAverage_measurable_eval X Xc hXc _ _).const_mul _) _).sub_const _)).aemeasurable).mul
    (hm.ennreal_toReal.pow_const p)).aestronglyMeasurable, hE,
    normalized_real_vertex_tilt P X hX γ hγ hγ2 M hM Xc hXc β z r hr O
      ho.measurableSet hO p]

end DOZZ.Proofs
