module

public import HypoellipticAleksandrov.KineticAleksandrov.EvolutionProblem
public import Mathlib.Analysis.Convolution
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ComparisonRadial
public import HypoellipticAleksandrov.Parabolic.ScalarMaximum
public import HypoellipticAleksandrov.Parabolic.AffineScalarCalculus
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierFinite
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open PDE
open Set

variable {n : ℕ}

/-- The Euclidean triangle inequality in the form `‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖`. -/
theorem vecEuclideanNorm_sub_le_add (x y z : Vec n) :
    vecEuclideanNorm (x - z) ≤
      vecEuclideanNorm (x - y) + vecEuclideanNorm (y - z) := by
  have h : x - z = (x - y) + (y - z) := by abel
  rw [h]
  exact vecEuclideanNorm_add_le _ _

/-- The Euclidean-norm Lipschitz property of a curve on an interval. -/
def CurveLipschitzOn {n : ℕ} (γ : ℝ → Vec n) (L : ℝ) (S : Set ℝ) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, vecEuclideanNorm (γ s - γ t) ≤ L * |s - t|

/-- Lipschitz bounds on two adjacent intervals glue to the union interval. -/
theorem CurveLipschitzOn.glue {n : ℕ} {γ : ℝ → Vec n} {L a c b : ℝ} (hac : a ≤ c)
    (hcb : c ≤ b) (h₁ : CurveLipschitzOn γ L (Icc a c)) (h₂ : CurveLipschitzOn γ L (Icc c b)) :
    CurveLipschitzOn γ L (Icc a b) := by
  have key : ∀ s t, s ∈ Icc a c → t ∈ Icc c b →
      vecEuclideanNorm (γ s - γ t) ≤ L * |s - t| := by
    intro s t hs ht
    have h1 := h₁ s hs c ⟨hac, le_rfl⟩
    have h2 := h₂ c ⟨le_rfl, hcb⟩ t ht
    have e1 : |s - c| = c - s := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith [hs.2])
    have e2 : |c - t| = t - c := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith [ht.1])
    have e3 : |s - t| = t - s := by
      rw [abs_sub_comm]; exact abs_of_nonneg (by linarith [hs.2, ht.1])
    rw [e1] at h1
    rw [e2] at h2
    rw [e3]
    have := vecEuclideanNorm_sub_le_add (γ s) (γ c) (γ t)
    nlinarith
  intro s hs t ht
  by_cases hsc : s ≤ c
  · by_cases htc : t ≤ c
    · exact h₁ s ⟨hs.1, hsc⟩ t ⟨ht.1, htc⟩
    · exact key s t ⟨hs.1, hsc⟩ ⟨(not_le.mp htc).le, ht.2⟩
  · by_cases htc : t ≤ c
    · rw [vecEuclideanNorm_sub_comm, abs_sub_comm]
      exact key t s ⟨ht.1, htc⟩ ⟨(not_le.mp hsc).le, hs.2⟩
    · exact h₂ s ⟨(not_le.mp hsc).le, hs.2⟩ t ⟨(not_le.mp htc).le, ht.2⟩

/-- Weakening the constant. -/
theorem CurveLipschitzOn.mono_const {n : ℕ} {γ : ℝ → Vec n} {L L' : ℝ} {S : Set ℝ}
    (h : CurveLipschitzOn γ L S) (hL : L ≤ L') : CurveLipschitzOn γ L' S := fun s hs t ht =>
  (h s hs t ht).trans (mul_le_mul_of_nonneg_right hL (abs_nonneg _))

section
variable {n : ℕ}

/-- A `C¹` curve on a compact interval is Lipschitz for the Euclidean norm there. -/
theorem exists_curveLipschitzOn_of_contDiffOn {γ : ℝ → Vec n} {u v : ℝ}
    (h : ContDiffOn ℝ 1 γ (Icc u v)) :
    ∃ L : ℝ, 0 ≤ L ∧ CurveLipschitzOn γ L (Icc u v) := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith one_ne_zero (convex_Icc u v) isCompact_Icc
  refine ⟨Real.sqrt n * K, by positivity, fun s hs t ht => ?_⟩
  have h1 := hK.dist_le_mul s hs t ht
  rw [dist_eq_norm, Real.dist_eq] at h1
  calc vecEuclideanNorm (γ s - γ t) ≤ Real.sqrt n * ‖γ s - γ t‖ :=
        vecEuclideanNorm_le_sqrt_natCast_mul_norm _
    _ ≤ Real.sqrt n * (K * |s - t|) := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ = Real.sqrt n * K * |s - t| := by ring

/-- (companion paper, 2.1).  A continuous piecewise `C¹` curve is Lipschitz, for the Euclidean
norm, on every finite interval `[a, τ]`. -/
theorem exists_evolution_curve_lipschitzOn {γ : ℝ → Vec n} (hγ : IsContinuousPiecewiseC1 γ)
    (a τ : ℝ) (haτ : a < τ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc a τ, ∀ t ∈ Icc a τ,
      vecEuclideanNorm (γ s - γ t) ≤ L * |s - t| := by
  obtain ⟨N, t, ht, h0, hl, hpiece⟩ := hγ.2 a τ haτ
  choose Lp hLp0 hLp using fun i : Fin (N + 1) => exists_curveLipschitzOn_of_contDiffOn (hpiece i)
  set L : ℝ := ∑ i, Lp i with hL
  have hLge : ∀ i, Lp i ≤ L := fun i =>
    Finset.single_le_sum (f := Lp) (fun j _ => hLp0 j) (Finset.mem_univ i)
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun j _ => hLp0 j
  have hind : ∀ j : Fin (N + 2), CurveLipschitzOn γ L (Icc a (t j)) := by
    refine Fin.induction ?_ ?_
    · intro s hs u hu
      have hs' : s = a := le_antisymm (by simpa [h0] using hs.2) hs.1
      have hu' : u = a := le_antisymm (by simpa [h0] using hu.2) hu.1
      have h00 : vecEuclideanNorm (0 : Vec n) = 0 :=
        vecEuclideanNorm_eq_zero_iff.mpr rfl
      simp [hs', hu', h00]
    · intro i hi
      have hle : t i.castSucc ≤ t i.succ := (ht (Fin.castSucc_lt_succ)).le
      have hat : a ≤ t i.castSucc := by
        rw [← h0]; exact ht.monotone (Fin.zero_le _)
      exact CurveLipschitzOn.glue hat hle hi ((hLp i).mono_const (hLge i))
  have := hind (Fin.last (N + 1))
  rw [hl] at this
  exact ⟨L, hL0, this⟩

/-- The constant extension of the finite-slab curve past the endpoints of `[a, τ]`. -/
def slabExtension (γ : ℝ → Vec n) (a τ : ℝ) (s : ℝ) : Vec n :=
  γ (max a (min τ s))

end

/-- The clamp `s ↦ max a (min τ s)` lands in `[a, τ]` when `a ≤ τ`. -/
theorem clamp_mem_Icc {a τ : ℝ} (h : a ≤ τ) (s : ℝ) : max a (min τ s) ∈ Icc a τ :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

/-- The clamp is `1`-Lipschitz. -/
theorem abs_clamp_sub_clamp_le (a τ s t : ℝ) :
    |max a (min τ s) - max a (min τ t)| ≤ |s - t| :=
  calc |max a (min τ s) - max a (min τ t)| ≤ |min τ s - min τ t| := by
        rw [max_comm a, max_comm a]; exact abs_max_sub_max_le_abs _ _ _
    _ ≤ max |τ - τ| |s - t| := abs_min_sub_min_le_max _ _ _ _
    _ = |s - t| := by simp

/-- The slab extension agrees with the curve on `[a, τ]`. -/
theorem slabExtension_eq {n : ℕ} (γ : ℝ → Vec n) {a τ s : ℝ} (hs : s ∈ Icc a τ) :
    slabExtension γ a τ s = γ s := by
  unfold slabExtension
  rw [min_eq_right hs.2, max_eq_right hs.1]

/-- The slab extension of a continuous curve is continuous. -/
theorem continuous_slabExtension {n : ℕ} {γ : ℝ → Vec n} (hγ : Continuous γ) (a τ : ℝ) :
    Continuous (slabExtension γ a τ) :=
  hγ.comp (continuous_const.max (continuous_const.min continuous_id))

/-- The slab extension of a curve that is `L`-Lipschitz on `[a, τ]` is globally `L`-Lipschitz. -/
theorem slabExtension_lipschitz {n : ℕ} {γ : ℝ → Vec n} {a τ L : ℝ} (haτ : a ≤ τ)
    (hL : 0 ≤ L) (h : CurveLipschitzOn γ L (Icc a τ)) (s t : ℝ) :
    vecEuclideanNorm (slabExtension γ a τ s - slabExtension γ a τ t) ≤ L * |s - t| :=
  (h _ (clamp_mem_Icc haτ s) _ (clamp_mem_Icc haτ t)).trans
    (mul_le_mul_of_nonneg_left (abs_clamp_sub_clamp_le a τ s t) hL)

section
open MeasureTheory
open scoped Convolution
/-- The mollification `∫ ρ(t) γ(s - t) dt` of a curve by a weight `ρ`. -/
def curveMollify (ρ : ℝ → ℝ) (γ : ℝ → Vec n) (s : ℝ) : Vec n :=
  ∫ t, ρ t • γ (s - t)

section Weighted

variable {ρ : ℝ → ℝ} (hρ0 : ∀ t, 0 ≤ ρ t) (hρc : Continuous ρ) (hρs : HasCompactSupport ρ)
  (hρ1 : ∫ t, ρ t = 1)

include hρc hρs in
theorem integrable_weight_smul {n : ℕ} {f : ℝ → Vec n} (hf : Continuous f) :
    Integrable (fun t => ρ t • f t) :=
  (hρc.smul hf).integrable_of_hasCompactSupport (hρs.smul_right)

include hρc hρs in
theorem integrable_weight_mul {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun t => ρ t * g t) :=
  (hρc.mul hg).integrable_of_hasCompactSupport (hρs.mul_right)

include hρ0 hρc hρs hρ1 in
/-- A weighted average (weight a continuous compactly supported probability density) of a
continuous curve has Euclidean norm at most the bound `c` of the integrand on the support. -/
theorem vecEuclideanNorm_weighted_integral_le {n : ℕ} {f : ℝ → Vec n}
    (hf : Continuous f) {c : ℝ} (hc : 0 ≤ c)
    (hbd : ∀ t, ρ t ≠ 0 → vecEuclideanNorm (f t) ≤ c) :
    vecEuclideanNorm (∫ t, ρ t • f t) ≤ c := by
  set v : Vec n := ∫ t, ρ t • f t with hv
  have hcoord : ∀ i, v i = ∫ t, ρ t * f t i := by
    intro i
    have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).integral_comp_comm
      (integrable_weight_smul hρc hρs hf)
    simpa using this.symm
  have hint : ∀ i, Integrable (fun t => ρ t * f t i) := fun i =>
    integrable_weight_mul hρc hρs (continuous_apply i |>.comp hf)
  have hsq : vecNormSq v = ∫ t, ρ t * vecDot v (f t) := by
    unfold vecNormSq vecDot
    have : ∀ i, v i * v i = ∫ t, ρ t * (v i * f t i) := by
      intro i
      calc v i * v i = v i * ∫ t, ρ t * f t i := by rw [← hcoord i]
        _ = ∫ t, ρ t * (v i * f t i) := by
          rw [← integral_const_mul]
          congr 1; funext t; ring
    simp_rw [this]
    rw [← integral_finsetSum]
    · congr 1; funext t
      rw [Finset.mul_sum]
    · intro i _
      have := (hint i).const_mul (v i)
      refine this.congr (Filter.Eventually.of_forall fun t => ?_)
      simp only; ring
  have hle : vecNormSq v ≤ vecEuclideanNorm v * c := by
    rw [hsq]
    have h1 : ∫ t, ρ t * vecDot v (f t) ≤ ∫ t, ρ t * (vecEuclideanNorm v * c) := by
      refine integral_mono ?_ ?_ fun t => ?_
      · have : Continuous fun t => vecDot v (f t) := by
          unfold vecDot; fun_prop
        exact integrable_weight_mul hρc hρs this
      · exact integrable_weight_mul hρc hρs continuous_const
      · by_cases h : ρ t = 0
        · simp [h]
        · refine mul_le_mul_of_nonneg_left ?_ (hρ0 t)
          exact (le_abs_self _).trans
            ((abs_vecDot_le_vecEuclideanNorm_mul _ _).trans
              (mul_le_mul_of_nonneg_left (hbd t h) (vecEuclideanNorm_nonneg _)))
    have h2 : ∫ t, ρ t * (vecEuclideanNorm v * c) = vecEuclideanNorm v * c := by
      rw [integral_mul_const, hρ1, one_mul]
    linarith
  by_contra hcon
  push Not at hcon
  have hpos := hc.trans_lt hcon
  have : vecEuclideanNorm v ^ 2 ≤ vecEuclideanNorm v * c := by
    rwa [vecEuclideanNorm_sq]
  nlinarith

include hρc hρs in
/-- Difference of two mollifications. -/
theorem curveMollify_sub {n : ℕ} {γ : ℝ → Vec n} (hγ : Continuous γ) (s s' : ℝ) :
    curveMollify ρ γ s - curveMollify ρ γ s' = ∫ t, ρ t • (γ (s - t) - γ (s' - t)) := by
  unfold curveMollify
  rw [← integral_sub]
  · congr 1; funext t; rw [smul_sub]
  · exact integrable_weight_smul hρc hρs (hγ.comp (continuous_const.sub continuous_id))
  · exact integrable_weight_smul hρc hρs (hγ.comp (continuous_const.sub continuous_id))

include hρc hρs hρ1 in
/-- Difference between the mollification and the curve itself. -/
theorem curveMollify_sub_self {n : ℕ} {γ : ℝ → Vec n} (hγ : Continuous γ) (s : ℝ) :
    curveMollify ρ γ s - γ s = ∫ t, ρ t • (γ (s - t) - γ s) := by
  unfold curveMollify
  simp_rw [smul_sub]
  rw [integral_sub, integral_smul_const, hρ1, one_smul]
  · exact integrable_weight_smul hρc hρs (hγ.comp (continuous_const.sub continuous_id))
  · exact (hρc.integrable_of_hasCompactSupport hρs).smul_const _

end Weighted

/-- The mollification is the convolution with the weight, for the scalar action. -/
theorem curveMollify_eq_convolution (ρ : ℝ → ℝ) (γ : ℝ → Vec n) :
    curveMollify ρ γ = ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] γ := by
  funext s
  simp [curveMollify, convolution_def]

/-- **Analytic core of the curve approximation.**  A globally `L`-Lipschitz curve is uniformly
`ε`-approximated by a smooth curve which is globally `L`-Lipschitz for the Euclidean norm. -/
theorem exists_smooth_lipschitz_approx {γ : ℝ → Vec n} (hγ : Continuous γ)
    {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ s t, vecEuclideanNorm (γ s - γ t) ≤ L * |s - t|) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → Vec n, ContDiff ℝ (⊤ : ℕ∞) g ∧
      (∀ s t, vecEuclideanNorm (g s - g t) ≤ L * |s - t|) ∧
      ∀ s, vecEuclideanNorm (g s - γ s) ≤ ε := by
  set δ : ℝ := ε / (L + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  let φ : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, half_pos hδ0, half_lt_self hδ0⟩
  have hρ0 : ∀ t, 0 ≤ φ.normed volume t := fun t => φ.nonneg_normed t
  have hρc : Continuous (φ.normed volume) := φ.continuous_normed
  have hρs : HasCompactSupport (φ.normed volume) := φ.hasCompactSupport_normed
  have hρ1 : ∫ t, φ.normed volume t = 1 := φ.integral_normed
  have hsupp : ∀ t, φ.normed volume t ≠ 0 → |t| < δ := by
    intro t ht
    have : t ∈ Function.support (φ.normed volume) := ht
    rw [φ.support_normed_eq] at this
    simpa [Metric.mem_ball, Real.dist_eq] using this
  refine ⟨curveMollify (φ.normed volume) γ, ?_, ?_, ?_⟩
  · rw [curveMollify_eq_convolution]
    exact hρs.contDiff_convolution_left _ φ.contDiff_normed (hγ.locallyIntegrable (μ := volume))
  · intro s s'
    rw [curveMollify_sub hρc hρs hγ]
    refine vecEuclideanNorm_weighted_integral_le hρ0 hρc hρs hρ1 ?_ (by positivity) fun t _ => ?_
    · exact (hγ.comp (continuous_const.sub continuous_id)).sub
        (hγ.comp (continuous_const.sub continuous_id))
    · refine (hLip _ _).trans (le_of_eq ?_)
      congr 2; ring
  · intro s
    rw [curveMollify_sub_self hρc hρs hρ1 hγ]
    refine vecEuclideanNorm_weighted_integral_le hρ0 hρc hρs hρ1 ?_ hε.le fun t ht => ?_
    · exact (hγ.comp (continuous_const.sub continuous_id)).sub continuous_const
    · refine (hLip _ _).trans ?_
      have h1 : |s - t - s| < δ := by rw [show s - t - s = -t by ring, abs_neg]; exact hsupp t ht
      calc L * |s - t - s| ≤ L * δ := mul_le_mul_of_nonneg_left h1.le hL
        _ = ε * (L / (L + 1)) := by rw [hδ]; ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (by rw [div_le_one (by positivity)]; linarith)
            hε.le
        _ = ε := mul_one ε
end

section
open Filter
open scoped Topology
section
variable {n : ℕ} {c : Vec n}

/-- Membership in the moving ball `γ(σ) + B_R(c)`. -/
theorem mem_movingDomain_euclideanBall_iff_norm_lt {R : ℝ}
    (hR : 0 < R) {γ : ℝ → Vec n} {σ : ℝ} {y : Vec n} :
    y ∈ movingDomain (euclideanBall c R) γ σ ↔
      vecEuclideanNorm (y - (γ σ + c)) < R := by
  rw [mem_movingDomain_iff, mem_euclideanBall_iff_vecEuclideanNorm_lt hR, sub_sub]

/-- Perturbing the centre curve by at most `ε` moves the distance to the centre by at most `ε`. -/
theorem vecEuclideanNorm_sub_add_le {γ γ' : ℝ → Vec n} {σ ε : ℝ}
    (h : vecEuclideanNorm (γ' σ - γ σ) ≤ ε) (y : Vec n) :
    vecEuclideanNorm (y - (γ' σ + c)) ≤ vecEuclideanNorm (y - (γ σ + c)) + ε := by
  have h1 : y - (γ' σ + c) = (y - (γ σ + c)) + (γ σ - γ' σ) := by abel
  have h2 : vecEuclideanNorm (γ σ - γ' σ) ≤ ε := by
    rwa [vecEuclideanNorm_sub_comm]
  rw [h1]
  exact (vecEuclideanNorm_add_le _ _).trans (by linarith)

/-- A ball around a curve uniformly `ε`-close to `γ` lies in the larger ball of radius
`r + ε` around `γ`. -/
theorem movingDomain_euclideanBall_subset_of_close {r r' ε : ℝ}
    (hr : 0 < r) (hrr : r + ε ≤ r') {γ γ' : ℝ → Vec n}
    (hγ : ∀ σ, vecEuclideanNorm (γ' σ - γ σ) ≤ ε) (σ : ℝ) :
    movingDomain (euclideanBall c r) γ' σ ⊆ movingDomain (euclideanBall c r') γ σ := by
  intro y hy
  have hε : 0 ≤ ε := (vecEuclideanNorm_nonneg _).trans (hγ σ)
  rw [mem_movingDomain_euclideanBall_iff_norm_lt hr] at hy
  rw [mem_movingDomain_euclideanBall_iff_norm_lt (by linarith)]
  have h := vecEuclideanNorm_sub_add_le (c := c) (hγ σ) y
  have h' : vecEuclideanNorm (y - (γ σ + c)) ≤ vecEuclideanNorm (y - (γ' σ + c)) + ε := by
    have h1 : y - (γ σ + c) = (y - (γ' σ + c)) + (γ' σ - γ σ) := by abel
    rw [h1]
    exact (vecEuclideanNorm_add_le _ _).trans (by linarith [hγ σ])
  linarith

/-- The approximating moving ball `γ_k + B_{r₀ - α_k}(c)` lies inside `Ω_σ = γ + B_{r₀}(c)`
when `‖γ_k - γ‖ ≤ α_k / 2`. -/
theorem movingDomain_approx_subset {r₀ α : ℝ} (hα : α < r₀)
    {γ γ' : ℝ → Vec n} (hγ : ∀ σ, vecEuclideanNorm (γ' σ - γ σ) ≤ α / 2)
    (hα0 : 0 ≤ α) (σ : ℝ) :
    movingDomain (euclideanBall c (r₀ - α)) γ' σ ⊆
      movingDomain (euclideanBall c r₀) γ σ :=
  movingDomain_euclideanBall_subset_of_close (by linarith) (by linarith) hγ σ

/-- Consecutive approximating balls are nested: if `‖γ_k - γ‖ ≤ α_k / 2`,
`‖γ_{k+1} - γ‖ ≤ α_{k+1} / 2` and `α_{k+1} ≤ α_k / 4`, then
`γ_k + B_{r₀ - α_k}(c) ⊆ γ_{k+1} + B_{r₀ - α_{k+1}}(c)`. -/
theorem movingDomain_approx_mono {r₀ α α' : ℝ} (hα : α < r₀)
    (hα'0 : 0 ≤ α') (hαα : α' ≤ α / 4) {γ γ₁ γ₂ : ℝ → Vec n}
    (h₁ : ∀ σ, vecEuclideanNorm (γ₁ σ - γ σ) ≤ α / 2)
    (h₂ : ∀ σ, vecEuclideanNorm (γ₂ σ - γ σ) ≤ α' / 2) (σ : ℝ) :
    movingDomain (euclideanBall c (r₀ - α)) γ₁ σ ⊆
      movingDomain (euclideanBall c (r₀ - α')) γ₂ σ := by
  have hd : ∀ s, vecEuclideanNorm (γ₁ s - γ₂ s) ≤ α / 2 + α' / 2 := by
    intro s
    have h1 : γ₁ s - γ₂ s = (γ₁ s - γ s) + (γ s - γ₂ s) := by abel
    have h2 : vecEuclideanNorm (γ s - γ₂ s) ≤ α' / 2 := by
      rw [vecEuclideanNorm_sub_comm]
      exact h₂ s
    rw [h1]
    exact (vecEuclideanNorm_add_le _ _).trans (add_le_add (h₁ s) h2)
  have hα0 : 0 ≤ α := by
    have := (vecEuclideanNorm_nonneg (γ₁ σ - γ σ)).trans (h₁ σ)
    linarith
  exact movingDomain_euclideanBall_subset_of_close (by linarith) (by linarith) hd σ

/-- Every point of `Ω_σ = γ + B_{r₀}(c)` lies in all the approximating balls
`γ_k + B_{r₀ - α_k}(c)` from some index on, when `α_k → 0` and
`‖γ_k - γ‖ ≤ α_k / 2`. -/
theorem eventually_mem_movingDomain_approx {r₀ : ℝ}
    (hr₀ : 0 < r₀) {α : ℕ → ℝ} (hαlim : Tendsto α atTop (𝓝 0))
    {γ : ℝ → Vec n} {γs : ℕ → ℝ → Vec n}
    (hγ : ∀ k σ, vecEuclideanNorm (γs k σ - γ σ) ≤ α k / 2) {σ : ℝ} {y : Vec n}
    (hy : y ∈ movingDomain (euclideanBall c r₀) γ σ) :
    ∀ᶠ k in atTop, y ∈ movingDomain (euclideanBall c (r₀ - α k)) (γs k) σ := by
  rw [mem_movingDomain_euclideanBall_iff_norm_lt hr₀] at hy
  have hδ : 0 < (r₀ - vecEuclideanNorm (y - (γ σ + c))) / 2 := by linarith
  have hsmall := (hαlim.eventually (gt_mem_nhds hδ))
  filter_upwards [hsmall] with k hk
  have hrk : 0 < r₀ - α k := by
    have := vecEuclideanNorm_nonneg (y - (γ σ + c))
    linarith
  rw [mem_movingDomain_euclideanBall_iff_norm_lt hrk]
  have h := vecEuclideanNorm_sub_add_le (c := c) (hγ k σ) y
  linarith

/-- The approximating moving balls exhaust `Ω_σ`. -/
theorem iUnion_movingDomain_approx {r₀ : ℝ}
    {α : ℕ → ℝ} (hαpos : ∀ k, 0 < α k) (hαr : ∀ k, α k < r₀)
    (hαlim : Tendsto α atTop (𝓝 0)) {γ : ℝ → Vec n} {γs : ℕ → ℝ → Vec n}
    (hγ : ∀ k σ, vecEuclideanNorm (γs k σ - γ σ) ≤ α k / 2) (σ : ℝ) :
    (⋃ k, movingDomain (euclideanBall c (r₀ - α k)) (γs k) σ) =
      movingDomain (euclideanBall c r₀) γ σ := by
  refine Subset.antisymm (iUnion_subset fun k => ?_) fun y hy => ?_
  · exact movingDomain_approx_subset (hαr k) (hγ k) (hαpos k).le σ
  · have hr₀ : 0 < r₀ := lt_trans (hαpos 0) (hαr 0)
    obtain ⟨k, hk⟩ := (eventually_mem_movingDomain_approx hr₀ hαlim hγ hy).exists
    exact mem_iUnion.mpr ⟨k, hk⟩
end

end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open scoped MatrixOrder
/-- Zero-source, zero-lateral classical Dirichlet solutions inherit the terminal absolute
bound on their entire closed finite cylinder, independently of the cylinder size. -/
theorem abs_le_of_classicalBackwardDirichlet_zero
    {d : ℕ} {Ω : Set (Vec d)} {a τ : ℝ}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (haτ : a < τ)
    (A : CoefficientField d) (β : ℝ → Vec d → Vec d)
    (hA : IsContinuousCoefficient A)
    (hβ : Continuous (fun q : TimeVelocity d => β q.1 q.2))
    (hAp : ∀ s x, (A s x).PosSemidef)
    (φ : Vec d → ℝ) (u : TimeVelocity d → ℝ)
    (hu : IsClassicalBackwardDirichletSolution a τ Ω A β
      (fun _ _ => 0) (fun _ _ => 0) φ (fun _ => 0) u)
    {C : ℝ} (hC : 0 ≤ C) (hφ : ∀ x ∈ closure Ω, |φ x| ≤ C) :
    ∀ q ∈ scalarParabolicClosedCylinder a τ Ω, |u q| ≤ C := by
  have side (s : ℝ) (hs : s = 1 ∨ s = -1) :
      ∀ q ∈ scalarParabolicClosedCylinder a τ Ω, s * u q + 0 ≤ C := by
    apply scalar_le_on_closedCylinder_of_terminal_lateral_le hΩ hΩb haτ A β hA hβ hAp
      (fun q => s * u q + 0)
    · exact (hu.1.const_smul s).add continuousOn_const
    · exact hu.2.1.const_mul_add_const s 0
    · intro q hq
      have heq := hu.2.2.1 q hq
      have hid := scalarParabolicZeroOrderOperator_const_mul_add_const
        A β (fun _ _ => 0) s 0 u q
      simp only [scalarParabolicZeroOrderOperator, zero_mul, add_zero] at heq hid
      simpa only [add_zero, hid, heq, mul_zero] using (le_refl (0 : ℝ))
    · rintro ⟨t, x⟩ ⟨ht, hx⟩
      simp only [mem_singleton_iff] at ht
      subst t
      rw [hu.2.2.2.1 x hx]
      rcases hs with rfl | rfl
      · simpa only [one_mul, add_zero] using (abs_le.mp (hφ x hx)).2
      · have := (abs_le.mp (hφ x hx)).1
        linarith
    · intro q hq
      rwa [hu.2.2.2.2 q hq, mul_zero, zero_add]
  intro q hq
  have hp := side 1 (Or.inl rfl) q hq
  have hn := side (-1) (Or.inr rfl) q hq
  exact abs_le.mpr ⟨by linarith, by linarith⟩
end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Filter
open scoped Topology MatrixOrder
/-- Terminal barrier core on a finite slab: if the terminal datum vanishes on the lateral
frontier of the slab `[a, τ]` and `|L_ε F| ≤ M` on the slab, then `|u - F| ≤ (τ - σ) M` there. -/
theorem classical_sub_terminalDatum_le_core_of_slab {Ω : Set (Vec n)}
    (hΩ : IsOpen Ω) {γ : ℝ → Vec n} (hγ : Continuous γ) {lam Lam : ℝ} (hlam : 0 < lam)
    {B : FullKineticCoefficient n} (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb : ℝ}
    {b : Vec n → Vec n} (hb : HasEuclideanLipschitzDrift Lb b) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) {τ : ℝ} {F : BoundedBorel (EvolutionAmbientState n)}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) {FB M : ℝ} (hFB : ∀ q, |F q| ≤ FB) {a : ℝ}
    (hM : ∀ p ∈ movingClosedSlab Ω γ a τ,
      |viscousTransportedOperator B b ε (fun q => F (q.position, q.velocity)) p| ≤ M)
    {u : KineticPoint n → ℝ} (hu : IsClassicalViscousTerminalSolution Ω γ B b ε τ F u)
    (hlatF : ∀ p ∈ movingClosedSlab Ω γ a τ,
      p.position ∈ frontier (movingDomain Ω γ p.time) → F (p.position, p.velocity) = 0) :
    ∀ p ∈ movingClosedSlab Ω γ a τ, |u p - F (p.position, p.velocity)| ≤ (τ - p.time) * M := by
  obtain ⟨C₁, -, hC₁⟩ := hu.1
  have hFcont :=
    hF.continuous.comp (continuous_position.prodMk continuous_velocity)
  have hslab : ∀ a, movingClosedSlab Ω γ a τ ⊆ evolutionPastClosedCylinder Ω γ τ :=
    fun a p hp => ⟨hp.2.1, hp.2.2⟩
  have hact : ∀ a, movingActiveSlab Ω γ a τ ⊆ evolutionPastOpenCylinder Ω γ τ :=
    fun a p hp => ⟨hp.2.1, hp.2.2⟩
  intro p₀ hp₀
  have hM0 := le_trans (abs_nonneg _) (hM p₀ hp₀)
  have side : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      s * (u p₀ - F (p₀.position, p₀.velocity)) + M * (p₀.time - τ) ≤ 0 := by
    intro s hs
    have hres := growth_comparison (a := a) (T := τ)
      (u := fun q => s * (u q - F (q.position, q.velocity)) + M * (q.time - τ))
      hΩ hγ hlam hB hb hε0 hε1 ?_ ?_ ?_ ?_ ?_ ?_ p₀ hp₀
    · exact hres
    · refine ⟨C₁ + FB, fun p hp => ?_⟩
      have h1 := hC₁ p (hslab _ hp)
      have h2 := hFB (p.position, p.velocity)
      have h3 : M * (p.time - τ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hM0 (by linarith [hp.2.1])
      have h4 := abs_le.mp h1
      have h5 := abs_le.mp h2
      show s * (u p - F (p.position, p.velocity)) + M * (p.time - τ) ≤ C₁ + FB
      rcases hs with rfl | rfl <;> nlinarith [h4.1, h4.2, h5.1, h5.2]
    · exact (((hu.2.1.mono (hslab _)).sub hFcont.continuousOn).const_smul s).add
        ((continuous_const.mul (continuous_time.sub continuous_const)).continuousOn)
    · intro p hp
      have hr := hu.isSliceRegularAt hΩ hγ (hact _ hp)
      exact (((hr.sub (isSliceRegularAt_terminalDatum hF p)).const_mul s).add
        ((isSliceRegularAt_time_sub τ p).const_mul M))
    · intro p hp
      have hr := hu.isSliceRegularAt hΩ hγ (hact _ hp)
      have hF' := isSliceRegularAt_terminalDatum hF p
      have hT := isSliceRegularAt_time_sub (n := n) τ p
      have e1 : viscousTransportedOperator B b ε
          (fun q => s * (u q - F (q.position, q.velocity)) + M * (q.time - τ)) p =
          viscousTransportedOperator B b ε (fun q => s * (u q - F (q.position, q.velocity))) p +
          viscousTransportedOperator B b ε (fun q => M * (q.time - τ)) p :=
        viscousTransportedOperator_add (u := fun q => s * (u q - F (q.position, q.velocity)))
          (v := fun q => M * (q.time - τ)) ((hr.sub hF').const_mul s) (hT.const_mul M)
      have e2 : viscousTransportedOperator B b ε
          (fun q => s * (u q - F (q.position, q.velocity))) p =
          s * viscousTransportedOperator B b ε (fun q => u q - F (q.position, q.velocity)) p :=
        viscousTransportedOperator_const_mul s (hr.sub hF')
      have e3 := viscousTransportedOperator_sub (B := B) (b := b) (ε := ε) hr hF'
      have e4 : viscousTransportedOperator B b ε (fun q => M * (q.time - τ)) p = M := by
        rw [viscousTransportedOperator_const_mul M hT, viscousTransportedOperator_time_sub]
        ring
      have hop := hu.2.2.2.1 p (hact _ hp)
      have hMp := abs_le.mp (hM p ⟨hp.1, hp.2.1.le, subset_closure hp.2.2⟩)
      rw [e1, e2, e3, e4, hop]
      rcases hs with rfl | rfl <;> nlinarith [hMp.1, hMp.2]
    · intro p hp hpT
      have hterm : p ∈ evolutionTerminalClosure Ω γ τ := ⟨hpT, hpT ▸ hp.2.2⟩
      have e1 := hu.2.2.2.2.1 p hterm
      show s * (u p - F (p.position, p.velocity)) + M * (p.time - τ) ≤ 0
      rw [e1, hpT]
      simp
    · intro p hp hfr
      have hlat : p ∈ evolutionLateralFrontier Ω γ τ := ⟨hp.2.1, hfr⟩
      show s * (u p - F (p.position, p.velocity)) + M * (p.time - τ) ≤ 0
      rw [hu.2.2.2.2.2 p hlat, hlatF p hp hfr]
      have : M * (p.time - τ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hM0 (by linarith [hp.2.1])
      simpa using this
  have h1 := side 1 (Or.inl rfl)
  have h2 := side (-1) (Or.inr rfl)
  rw [abs_le]
  constructor <;> nlinarith [h1, h2]

/-- (companion paper, A.1).  For a smooth compactly supported terminal datum, the operator
`L_ε F` is bounded uniformly in `p`, in the time, and in `ε ∈ [0, 1]`.  This uses only the
everywhere Loewner bound on `B` and the Lipschitz drift, no derivative bound on `B`. -/
theorem exists_uniform_terminalDatum_operator_bound {Ω : Set (Vec n)}
    {γ : ℝ → Vec n} {lam Lam : ℝ} (hlam : 0 < lam) {B : FullKineticCoefficient n}
    (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb : ℝ} {b : Vec n → Vec n}
    (hb : HasEuclideanLipschitzDrift Lb b) (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ p : KineticPoint n,
      |viscousTransportedOperator B b ε (fun q => F (q.position, q.velocity)) p| ≤ M := by
  obtain ⟨M, hM⟩ := exists_terminalGenerator_bound hF.1 hF.2.1 hlam hB hb
  refine ⟨max M 0, le_max_right _ _, fun ε hε0 hε1 p => ?_⟩
  exact (hM ε hε0 hε1 p).trans (le_max_left _ _)
end

end HypoellipticAleksandrov.KineticAleksandrov
