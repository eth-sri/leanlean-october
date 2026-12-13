module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionCauchyComparison
public import Mathlib.Analysis.Convolution
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Finite-slab Lipschitz bounds for continuous piecewise `C¹` curves

Used in the proof of the companion paper, Proposition 2.1.  A continuous piecewise `C¹`
curve `γ : ℝ → Vec n` need not be globally Lipschitz, but it is Lipschitz (for the Euclidean
norm) on every compact interval `[a, τ]`.  We prove this by bounding the derivative on each
closed piece of the partition and gluing the pieces, and then extend the finite-slab curve
constantly past the endpoints, which gives a globally Lipschitz curve with the same constant.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov

open Set

section
variable {n : ℕ}

/-- The Euclidean triangle inequality in the form `‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖`. -/
theorem vecEuclideanNorm_sub_le_add (x y z : PDE.Vec n) :
    PDE.vecEuclideanNorm (x - z) ≤
      PDE.vecEuclideanNorm (x - y) + PDE.vecEuclideanNorm (y - z) := by
  have h : x - z = x - y + (y - z) := by abel
  rw [h]
  exact PDE.vecEuclideanNorm_add_le _ _

/-- The Euclidean-norm Lipschitz property of a curve on an interval. -/
def CurveLipschitzOn (γ : ℝ → PDE.Vec n) (L : ℝ) (S : Set ℝ) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, PDE.vecEuclideanNorm (γ s - γ t) ≤ L * |s - t|

section
variable {γ : ℝ → PDE.Vec n}

/-- Lipschitz bounds on two adjacent intervals glue to the union interval. -/
theorem CurveLipschitzOn.glue {L a c b} (hac : a ≤ c)
    (hcb : c ≤ b) (h₁ : CurveLipschitzOn γ L (Icc a c)) (h₂ : CurveLipschitzOn γ L (Icc c b)) :
    CurveLipschitzOn γ L (Icc a b) := by
  have key : ∀ s t, s ∈ Icc a c → t ∈ Icc c b →
      PDE.vecEuclideanNorm (γ s - γ t) ≤ L * |s - t| := by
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
    · grind
  · by_cases htc : t ≤ c
    · rw [PDE.vecEuclideanNorm_sub_comm, abs_sub_comm]
      grind
    · exact h₂ s ⟨(not_le.mp hsc).le, hs.2⟩ t ⟨(not_le.mp htc).le, ht.2⟩

/-- A `C¹` curve on a compact interval is Lipschitz for the Euclidean norm there. -/
theorem exists_curveLipschitzOn_of_contDiffOn {u v}
    (h : ContDiffOn ℝ 1 γ (Icc u v)) :
    ∃ L, 0 ≤ L ∧ CurveLipschitzOn γ L (Icc u v) := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith one_ne_zero (convex_Icc u v) isCompact_Icc
  refine ⟨Real.sqrt n * K, by positivity, fun s hs t ht => ?_⟩
  have h1 := hK.dist_le_mul s hs t ht
  rw [dist_eq_norm, Real.dist_eq] at h1
  calc PDE.vecEuclideanNorm (γ s - γ t) ≤ Real.sqrt n * ‖γ s - γ t‖ :=
        PDE.vecEuclideanNorm_le_sqrt_natCast_mul_norm _
    _ ≤ Real.sqrt n * (K * |s - t|) := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ = Real.sqrt n * K * |s - t| := by ring

/-- (companion paper, 2.1).  A continuous piecewise `C¹` curve is Lipschitz, for the Euclidean
norm, on every finite interval `[a, τ]`. -/
theorem exists_evolution_curve_lipschitzOn (hγ : IsContinuousPiecewiseC1 γ)
    a τ (haτ : a < τ) :
    ∃ L, 0 ≤ L ∧ ∀ s ∈ Icc a τ, ∀ t ∈ Icc a τ,
      PDE.vecEuclideanNorm (γ s - γ t) ≤ L * |s - t| := by
  obtain ⟨N, t, ht, h0, hl, hpiece⟩ := hγ.2 a τ haτ
  choose Lp hLp0 hLp using fun i => exists_curveLipschitzOn_of_contDiffOn (hpiece i)
  set L : ℝ := ∑ i, Lp i with hL
  have hind : ∀ j, CurveLipschitzOn γ L (Icc a (t j)) := by
    refine Fin.induction ?_ ?_
    · intro s hs u hu
      simp [le_antisymm (by simpa [h0] using hs.2) hs.1, le_antisymm (by simpa [h0] using hu.2) hu.1, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
    · intro i hi
      refine CurveLipschitzOn.glue ?_ (ht Fin.castSucc_lt_succ).le hi (fun s hs t ht =>
          ((hLp i) s hs t ht).trans (mul_le_mul_of_nonneg_right ((fun i =>
            Finset.single_le_sum (fun j _ => hLp0 j) (Finset.mem_univ i)) i) (abs_nonneg _)))
      rw [← h0]; exact ht.monotone (Fin.zero_le _)
  have := hind (Fin.last (N + 1))
  rw [hl] at this
  exact ⟨L, Finset.sum_nonneg fun j _ => hLp0 j, this⟩

end

/-- The constant extension of the finite-slab curve past the endpoints of `[a, τ]`. -/
def slabExtension (γ : ℝ → PDE.Vec n) (a τ : ℝ) (s : ℝ) : PDE.Vec n :=
  γ (max a (min τ s))

end

/-- The clamp `s ↦ max a (min τ s)` lands in `[a, τ]` when `a ≤ τ`. -/
theorem clamp_mem_Icc {a τ} (h : a ≤ τ) (s : ℝ) : max a (min τ s) ∈ Icc a τ :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

/-- The clamp is `1`-Lipschitz. -/
theorem abs_clamp_sub_clamp_le (a τ s t : ℝ) :
    |max a (min τ s) - max a (min τ t)| ≤ |s - t| :=
  calc |max a (min τ s) - max a (min τ t)| ≤ |min τ s - min τ t| := by
        rw [max_comm, max_comm a]; exact abs_max_sub_max_le_abs _ _ _
    _ ≤ max |τ - τ| |s - t| := abs_min_sub_min_le_max _ _ _ _
    _ = |s - t| := by simp

/-- The slab extension agrees with the curve on `[a, τ]`. -/
theorem slabExtension_eq {n} (γ : ℝ → PDE.Vec n) {a τ s} (hs : s ∈ Icc a τ) :
    slabExtension γ a τ s = γ s := by
  unfold slabExtension
  rw [min_eq_right hs.2, max_eq_right hs.1]

section
variable {n : ℕ} {γ : ℝ → PDE.Vec n}

/-- The slab extension of a continuous curve is continuous. -/
theorem continuous_slabExtension (hγ : Continuous γ) a τ :
    Continuous (slabExtension γ a τ) :=
  hγ.comp (continuous_const.max (continuous_const.min continuous_id))

/-- The slab extension of a curve that is `L`-Lipschitz on `[a, τ]` is globally `L`-Lipschitz. -/
theorem slabExtension_lipschitz {a τ L} (haτ : a ≤ τ)
    (hL : 0 ≤ L) (h : CurveLipschitzOn γ L (Icc a τ)) s t :
    PDE.vecEuclideanNorm (slabExtension γ a τ s - slabExtension γ a τ t) ≤ L * |s - t| :=
  (h _ (clamp_mem_Icc haτ s) _ (clamp_mem_Icc haτ t)).trans
    (mul_le_mul_of_nonneg_left (abs_clamp_sub_clamp_le a τ s t) hL)

end

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# Mollification of Lipschitz curves

Used in the proof of Proposition 2.1: a globally `L`-Lipschitz continuous curve
`γ : ℝ → Vec n` (for instance the slab extension of a continuous piecewise `C¹` curve) is
uniformly approximated, within any prescribed `ε > 0`, by smooth curves `g` that are *still*
`L`-Lipschitz for the Euclidean norm.  The approximant is the convolution with a normalised
smooth bump `ρ` supported in `[-δ, δ]`, where `L δ ≤ ε`.

The Euclidean norm of a weighted integral is estimated by the duality argument
`‖v‖² = ∫ ρ ⟨v, f⟩ ≤ ‖v‖ c`.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov

open Set MeasureTheory
open scoped Convolution

/-- The mollification `∫ ρ(t) γ(s - t) dt` of a curve by a weight `ρ`. -/
def curveMollify {n : ℕ} (ρ : ℝ → ℝ) (γ : ℝ → PDE.Vec n) (s : ℝ) : PDE.Vec n :=
  ∫ t, ρ t • γ (s - t)

section Weighted

variable {ρ : ℝ → ℝ} (hρ0 : ∀ t, 0 ≤ ρ t) (hρc : Continuous ρ) (hρs : HasCompactSupport ρ)
  (hρ1 : ∫ t, ρ t = 1)

include hρc hρs in
theorem integrable_weight_smul {n : ℕ} {f : ℝ → PDE.Vec n} (hf : Continuous f) :
    Integrable (fun t => ρ t • f t) :=
  (hρc.smul hf).integrable_of_hasCompactSupport (hρs.smul_right)

include hρc hρs in
theorem integrable_weight_mul {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun t => ρ t * g t) :=
  (hρc.mul hg).integrable_of_hasCompactSupport (hρs.mul_right)

include hρ0 hρc hρs hρ1 in
/-- A weighted average (weight a continuous compactly supported probability density) of a
continuous curve has Euclidean norm at most the bound `c` of the integrand on the support. -/
theorem vecEuclideanNorm_weighted_integral_le {n : ℕ} {f : ℝ → PDE.Vec n}
    (hf : Continuous f) {c : ℝ} (hc : 0 ≤ c)
    (hbd : ∀ t, ρ t ≠ 0 → PDE.vecEuclideanNorm (f t) ≤ c) :
    PDE.vecEuclideanNorm (∫ t, ρ t • f t) ≤ c := by
  set v : PDE.Vec n := ∫ t, ρ t • f t with hv
  have hcoord : ∀ i, v i = ∫ t, ρ t * f t i := by
    intro i
    have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).integral_comp_comm
      (integrable_weight_smul hρc hρs hf)
    simpa using this.symm
  have hint : ∀ i, Integrable (fun t => ρ t * f t i) := fun i =>
    integrable_weight_mul hρc hρs (continuous_apply i |>.comp hf)
  have hsq : PDE.vecNormSq v = ∫ t, ρ t * PDE.vecDot v (f t) := by
    unfold PDE.vecNormSq PDE.vecDot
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
  have hle : PDE.vecNormSq v ≤ PDE.vecEuclideanNorm v * c := by
    rw [hsq]
    have h1 : ∫ t, ρ t * PDE.vecDot v (f t) ≤ ∫ t, ρ t * (PDE.vecEuclideanNorm v * c) := by
      refine integral_mono ?_ ?_ fun t => ?_
      · have : Continuous fun t => PDE.vecDot v (f t) := by
          unfold PDE.vecDot; fun_prop
        exact integrable_weight_mul hρc hρs this
      · exact integrable_weight_mul hρc hρs continuous_const
      · by_cases h : ρ t = 0
        · simp [h]
        · refine mul_le_mul_of_nonneg_left ?_ (hρ0 t)
          exact (le_abs_self _).trans
            ((PDE.abs_vecDot_le_vecEuclideanNorm_mul _ _).trans
              (mul_le_mul_of_nonneg_left (hbd t h) (PDE.vecEuclideanNorm_nonneg _)))
    have h2 : ∫ t, ρ t * (PDE.vecEuclideanNorm v * c) = PDE.vecEuclideanNorm v * c := by
      rw [integral_mul_const, hρ1, one_mul]
    linarith
  by_contra hcon
  push Not at hcon
  have hpos : 0 < PDE.vecEuclideanNorm v := hc.trans_lt hcon
  have : PDE.vecEuclideanNorm v ^ 2 ≤ PDE.vecEuclideanNorm v * c := by
    rwa [PDE.vecEuclideanNorm_sq]
  nlinarith

include hρc hρs in
/-- Difference of two mollifications. -/
theorem curveMollify_sub {n : ℕ} {γ : ℝ → PDE.Vec n} (hγ : Continuous γ) (s s' : ℝ) :
    curveMollify ρ γ s - curveMollify ρ γ s' = ∫ t, ρ t • (γ (s - t) - γ (s' - t)) := by
  unfold curveMollify
  rw [← integral_sub]
  · congr 1; funext t; rw [smul_sub]
  · exact integrable_weight_smul hρc hρs (hγ.comp (continuous_const.sub continuous_id))
  · exact integrable_weight_smul hρc hρs (hγ.comp (continuous_const.sub continuous_id))

include hρc hρs hρ1 in
/-- Difference between the mollification and the curve itself. -/
theorem curveMollify_sub_self {n : ℕ} {γ : ℝ → PDE.Vec n} (hγ : Continuous γ) (s : ℝ) :
    curveMollify ρ γ s - γ s = ∫ t, ρ t • (γ (s - t) - γ s) := by
  unfold curveMollify
  simp_rw [smul_sub]
  rw [integral_sub, integral_smul_const, hρ1, one_smul]
  · exact integrable_weight_smul hρc hρs (hγ.comp (continuous_const.sub continuous_id))
  · exact (hρc.integrable_of_hasCompactSupport hρs).smul_const _

end Weighted

/-- The mollification is the convolution with the weight, for the scalar action. -/
theorem curveMollify_eq_convolution {n} ρ (γ : ℝ → PDE.Vec n) :
    curveMollify ρ γ = ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] γ := rfl

/-- **Analytic core of the curve approximation.**  A globally `L`-Lipschitz curve is uniformly
`ε`-approximated by a smooth curve which is globally `L`-Lipschitz for the Euclidean norm. -/
theorem exists_smooth_lipschitz_approx {n} {γ} (hγ : Continuous γ)
    {L} (hL : 0 ≤ L)
    (hLip : ∀ s t, PDE.vecEuclideanNorm (γ s - γ t) ≤ L * |s - t|) {ε} (hε : 0 < ε) :
    ∃ g : ℝ → PDE.Vec n, ContDiff ℝ (⊤ : ℕ∞) g ∧
      (∀ s t, PDE.vecEuclideanNorm (g s - g t) ≤ L * |s - t|) ∧
      ∀ s, PDE.vecEuclideanNorm (g s - γ s) ≤ ε := by
  set δ : ℝ := ε / (L + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  let φ : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, half_pos hδ0, half_lt_self hδ0⟩
  have hρ0 : ∀ t, 0 ≤ φ.normed volume t := φ.nonneg_normed
  have hρc : Continuous (φ.normed volume) := φ.continuous_normed
  have hρs : HasCompactSupport (φ.normed volume) := φ.hasCompactSupport_normed
  have hρ1 : ∫ t, φ.normed volume t = 1 := φ.integral_normed
  have hsupp : ∀ t, φ.normed volume t ≠ 0 → |t| < δ := by
    intro t ht
    have : t ∈ Function.support (φ.normed volume) := ht
    rw [φ.support_normed_eq] at this
    simpa using this
  refine ⟨curveMollify (φ.normed volume) γ, ?_, ?_, ?_⟩
  · rw [curveMollify_eq_convolution]
    exact hρs.contDiff_convolution_left _ φ.contDiff_normed (hγ.locallyIntegrable)
  · intro s s'
    rw [curveMollify_sub hρc hρs hγ]
    refine vecEuclideanNorm_weighted_integral_le hρ0 hρc hρs hρ1 ?_ (by positivity) fun t _ => ?_
    · fun_prop
    · grind
  · intro s
    rw [curveMollify_sub_self hρc hρs hρ1 hγ]
    refine vecEuclideanNorm_weighted_integral_le hρ0 hρc hρs hρ1 ?_ hε.le fun t ht => ?_
    · fun_prop
    · refine (hLip _ _).trans ?_
      have h1 := hsupp t ht
      rw [← abs_neg, ← show s - t - s = -t by ring] at h1
      calc L * |s - t - s| ≤ L * δ := mul_le_mul_of_nonneg_left h1.le hL
        _ = ε * (L / (L + 1)) := by ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (by bound)
            hε.le
        _ = ε := mul_one ε

end HypoellipticAleksandrov.KineticAleksandrov

namespace HypoellipticAleksandrov.KineticAleksandrov

open Set Filter
open scoped Topology

/-!
# Nested smooth inner balls

Nested curve approximation for the regularized truncations in the proof of the companion
paper, Proposition 2.1.  For a continuous piecewise `C¹` curve `γ` and a finite window `[a, τ]` we
construct smooth curves `g k`, all globally `L`-Lipschitz, with radii `α k = r / 2 · 4⁻ᵏ`, such
that `‖g k - γ‖ ≤ α k / 2` on the window, the balls `B(g k s, r - α k)` are nested and exhaust
`B(γ s, r)`.  The ball geometry reuses `CurveRegularityExhaustion`, applied to constant curves.
-/

/-- A Euclidean ball is the moving ball of the constant curve with that centre. -/
theorem euclideanBall_eq_movingDomain_const {n} x {R} (hR : 0 < R) :
    PDE.euclideanBall x R =
      movingDomain (PDE.euclideanBall (0 : PDE.Vec n) R) (fun _ => x) 0 := by
  ext y
  rw [mem_movingDomain_euclideanBall_iff_norm_lt hR,
    PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hR, add_zero]

/-- The geometric radii `α k = r / 2 · (1/4)ᵏ`. -/
def innerBallRadius (r : ℝ) (k : ℕ) : ℝ := r / 2 * (1 / 4) ^ k

section
variable {r : ℝ} (hr : 0 < r)
include hr

theorem innerBallRadius_pos k : 0 < innerBallRadius r k := by
  unfold innerBallRadius; positivity

theorem innerBallRadius_lt k : innerBallRadius r k < r := by
  unfold innerBallRadius
  have : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

end

theorem innerBallRadius_succ r k :
    innerBallRadius r (k + 1) = innerBallRadius r k / 4 := by
  unfold innerBallRadius; ring

theorem tendsto_innerBallRadius r : Tendsto (innerBallRadius r) atTop (𝓝 0) := by
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
    (by norm_num)).const_mul (r / 2)
  rw [mul_zero] at this
  exact this

/-- Nested curve approximation for the regularized truncations. -/
theorem exists_nested_smooth_inner_balls
    {n} {γ} (hγ : IsContinuousPiecewiseC1 γ)
    a τ r (haτ : a < τ) (hr : 0 < r) :
    ∃ (α : ℕ → ℝ) (g : ℕ → ℝ → PDE.Vec n) (L : ℝ),
      0 ≤ L ∧ (∀ k, 0 < α k ∧ α k < r) ∧
      (∀ k, α (k + 1) ≤ α k / 4) ∧ Tendsto α atTop (nhds 0) ∧
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (g k)) ∧
      (∀ k s, s ∈ Icc a τ →
        PDE.vecEuclideanNorm (g k s - γ s) ≤ α k / 2) ∧
      (∀ k s t, PDE.vecEuclideanNorm (g k s - g k t) ≤ L * |s - t|) ∧
      (∀ k s, s ∈ Icc a τ →
        PDE.euclideanBall (g k s) (r - α k) ⊆
          PDE.euclideanBall (g (k + 1) s) (r - α (k + 1))) ∧
      (∀ s ∈ Icc a τ,
        (⋃ k, PDE.euclideanBall (g k s) (r - α k)) =
          PDE.euclideanBall (γ s) r) := by
  obtain ⟨L, hL0, hL⟩ := exists_evolution_curve_lipschitzOn hγ a τ haτ
  have hα := innerBallRadius_pos hr
  have hex :=
    fun k => exists_smooth_lipschitz_approx (continuous_slabExtension hγ.1 a τ) hL0 (slabExtension_lipschitz haτ.le hL0 hL) (half_pos (hα k))
  choose g hg hgL hgε using hex
  have hclose : ∀ k s, s ∈ Icc a τ →
      PDE.vecEuclideanNorm (g k s - γ s) ≤ innerBallRadius r k / 2 := by
    intro k s hs
    simpa [slabExtension_eq γ hs] using hgε k s
  refine ⟨innerBallRadius r, g, L, hL0, fun k => ⟨hα k, innerBallRadius_lt hr k⟩,
    fun k => (innerBallRadius_succ r k).le, tendsto_innerBallRadius r, hg, hclose, hgL,
    fun k s hs => ?_, fun s hs => ?_⟩
  · have hk : 0 < r - innerBallRadius r k := by linarith [innerBallRadius_lt hr k]
    have hk' : 0 < r - innerBallRadius r (k + 1) := by
      linarith [innerBallRadius_lt hr (k + 1)]
    rw [euclideanBall_eq_movingDomain_const _ hk, euclideanBall_eq_movingDomain_const _ hk']
    exact movingDomain_approx_mono (innerBallRadius_lt hr k) (hα (k + 1)).le
      (innerBallRadius_succ r k).le (fun _ => hclose k s hs) (fun _ => hclose (k + 1) s hs) 0
  · have hk : ∀ k, 0 < r - innerBallRadius r k := fun k => by
      linarith [innerBallRadius_lt hr k]
    have := iUnion_movingDomain_approx (c := (0 : PDE.Vec n)) hα (innerBallRadius_lt hr)
      (tendsto_innerBallRadius r)
      (fun k _ => hclose k s hs) 0
    rw [euclideanBall_eq_movingDomain_const (γ s) hr]
    rw [← this]
    refine iUnion_congr fun k => ?_
    exact euclideanBall_eq_movingDomain_const _ (hk k)

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open scoped MatrixOrder

/-!
# Terminal barrier on a finite slab, and the uniform operator bound

The two barriers in the proof of the companion paper, Proposition 2.1.

* `classical_sub_terminalDatum_le_core_of_slab` is the
  `classical_sub_terminalDatum_le_core` with the bound `|L_ε F| ≤ M` required only on the closed
  moving slab `[a, τ]` (the maximum principle is applied only there), not on all of `σ ≤ τ`.
* `exists_uniform_terminalDatum_operator_bound` shows that the bound `M` exists, uniformly
  in `σ` and `ε ∈ [0, 1]`, for every smooth compactly supported terminal datum, from the
  everywhere Loewner bound on `B` and the Lipschitz drift alone.
-/

/-- Terminal barrier core on a finite slab: if the terminal datum vanishes on the lateral
frontier of the slab `[a, τ]` and `|L_ε F| ≤ M` on the slab, then `|u - F| ≤ (τ - σ) M` there. -/
theorem classical_sub_terminalDatum_le_core_of_slab {n} {Ω}
    (hΩ : IsOpen Ω) {γ} (hγ : Continuous γ) {lam Lam} (hlam : 0 < lam)
    {B} (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb}
    {b} (hb : HasEuclideanLipschitzDrift Lb b) {ε} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) {τ} {F : BoundedBorel (EvolutionAmbientState n)}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) {FB M} (hFB : ∀ q, |F q| ≤ FB) {a}
    (hM : ∀ p ∈ movingClosedSlab Ω γ a τ,
      |viscousTransportedOperator B b ε (fun q => F (q.position, q.velocity)) p| ≤ M)
    {u} (hu : IsClassicalViscousTerminalSolution Ω γ B b ε τ F u)
    (hlatF : ∀ p ∈ movingClosedSlab Ω γ a τ,
      p.position ∈ frontier (movingDomain Ω γ p.time) → F (p.position, p.velocity) = 0) :
    ∀ p ∈ movingClosedSlab Ω γ a τ, |u p - F (p.position, p.velocity)| ≤ (τ - p.time) * M := by
  obtain ⟨C₁, -, hC₁⟩ := hu.1
  have hslab : ∀ a, movingClosedSlab Ω γ a τ ⊆ evolutionPastClosedCylinder Ω γ τ :=
    fun a p hp => ⟨hp.2.1, hp.2.2⟩
  have hact : ∀ a, movingActiveSlab Ω γ a τ ⊆ evolutionPastOpenCylinder Ω γ τ :=
    fun a p hp => ⟨hp.2.1, hp.2.2⟩
  intro p₀ hp₀
  have hM0 := le_trans (abs_nonneg _) (hM p₀ hp₀)
  have side : ∀ s : ℝ, s = 1 ∨ s = -1 →
      s * (u p₀ - F (p₀.position, p₀.velocity)) + M * (p₀.time - τ) ≤ 0 := by
    intro s hs
    have hres := growth_comparison (a := a) (T := τ)
      (u := fun q => s * (u q - F (q.position, q.velocity)) + M * (q.time - τ))
      hΩ hγ hlam hB hb hε0 hε1 ?_ ?_ ?_ ?_ ?_ ?_ p₀ hp₀
    · exact hres
    · refine ⟨C₁ + FB, fun p hp => ?_⟩
      have h3 : M * (p.time - τ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hM0 (by linarith [hp.2.1])
      have h4 := abs_le.mp (hC₁ p (hslab _ hp))
      have h5 := abs_le.mp (hFB (p.position, p.velocity))
      show s * (u p - F (p.position, p.velocity)) + M * (p.time - τ) ≤ C₁ + FB
      rcases hs with rfl | rfl <;> nlinarith [h4.1, h4.2, h5.1, h5.2]
    · exact (((hu.2.1.mono (hslab _)).sub
        (hF.continuous.comp (continuous_position.prodMk continuous_velocity)).continuousOn).const_smul s).add
        (continuous_const.mul (continuous_time.sub continuous_const)).continuousOn
    · intro p hp
      exact (((hu.isSliceRegularAt hΩ hγ (hact _ hp)).sub (isSliceRegularAt_terminalDatum hF p)).const_mul s).add
        ((isSliceRegularAt_time_sub τ p).const_mul M)
    · intro p hp
      have hr := hu.isSliceRegularAt hΩ hγ (hact _ hp)
      have hF' := isSliceRegularAt_terminalDatum hF p
      have hT := isSliceRegularAt_time_sub τ p
      have e4 : viscousTransportedOperator B b ε (fun q => M * (q.time - τ)) p = M := by
        rw [viscousTransportedOperator_const_mul M hT, viscousTransportedOperator_time_sub]
        ring
      have hMp := abs_le.mp (hM p ⟨hp.1, hp.2.1.le, subset_closure hp.2.2⟩)
      rw [viscousTransportedOperator_add (u := fun q => s * (u q - F (q.position, q.velocity)))
        (v := fun q => M * (q.time - τ)) ((hr.sub hF').const_mul s) (hT.const_mul M), viscousTransportedOperator_const_mul s (hr.sub hF'), viscousTransportedOperator_sub (B := B) (b := b) (ε := ε) hr hF', e4, hu.2.2.2.1 p (hact _ hp)]
      rcases hs with rfl | rfl <;> nlinarith [hMp.1, hMp.2]
    · intro p hp hpT
      show s * (u p - F (p.position, p.velocity)) + M * (p.time - τ) ≤ 0
      rw [hu.2.2.2.2.1 p ⟨hpT, hpT ▸ hp.2.2⟩, hpT]
      simp
    · intro p hp hfr
      show s * (u p - F (p.position, p.velocity)) + M * (p.time - τ) ≤ 0
      rw [hu.2.2.2.2.2 p ⟨hp.2.1, hfr⟩, hlatF p hp hfr]
      have : M * (p.time - τ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hM0 (by linarith [hp.2.1])
      simpa using this
  have h1 := side 1 (Or.inl rfl)
  have h2 := side (-1) (Or.inr rfl)
  rw [abs_le]
  constructor <;> nlinarith [h1, h2]

/-- (companion paper, A.1).  For a smooth compactly supported terminal datum, the operator
`L_ε F` is bounded uniformly in `p`, in the time, and in `ε ∈ [0, 1]`.  This uses only the
everywhere Loewner bound on `B` and the Lipschitz drift, no derivative bound on `B`. -/
theorem exists_uniform_terminalDatum_operator_bound {n} {Ω}
    {γ} {lam Lam} (hlam : 0 < lam) {B}
    (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb} {b}
    (hb : HasEuclideanLipschitzDrift Lb b) τ F
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    ∃ M, 0 ≤ M ∧ ∀ ε, 0 ≤ ε → ε ≤ 1 → ∀ p : KineticPoint n,
      |viscousTransportedOperator B b ε (fun q => F (q.position, q.velocity)) p| ≤ M := by
  obtain ⟨M, hM⟩ := exists_terminalGenerator_bound hF.1 hF.2.1 hlam hB hb
  refine ⟨max M 0, le_max_right _ _, fun ε hε0 hε1 p => ?_⟩
  grind

/-!
# Finite-slab transport for the collar comparison

The collar comparison `collar_piece` assumes that the boundary curve is globally
Lipschitz.  A continuous piecewise `C¹` curve is only Lipschitz on compact intervals, so for
the two barriers (companion paper, (A.1), on a finite slab) we use the constant extension
`slabExtension γ t₁ t₂` of the curve past a smooth piece `[t₁, t₂]`: it agrees with `γ` on the
piece, hence has the same moving slabs, collar regions and supersolution values there, but is
globally Lipschitz.

This file proves the transport lemmas and `collar_piece_of_lipschitzOn`,
`collar_chain_of_lipschitzOn`, the finite-slab versions of `collar_piece` and `collar_chain`
whose only change is that the Lipschitz hypothesis is required on the time interval of the slab.
-/

section
variable {n : ℕ}

section
variable {Ω : Set (PDE.Vec n)} {γ γ' : ℝ → PDE.Vec n}

/-- The moving domain only depends on the value of the curve at the given time. -/
theorem movingDomain_congr_of_eq {σ}
    (h : γ' σ = γ σ) : movingDomain Ω γ' σ = movingDomain Ω γ σ := by
  unfold movingDomain
  rw [h]

section
variable {a b : ℝ} (h : ∀ σ ∈ Icc a b, γ' σ = γ σ)
include h

/-- Curves agreeing on `[a, b]` have the same closed moving slab. -/
theorem movingClosedSlab_congr :
    movingClosedSlab Ω γ' a b = movingClosedSlab Ω γ a b := by
  ext p
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rwa [movingDomain_congr_of_eq (h _ ⟨h1, h2⟩)] at h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rwa [movingDomain_congr_of_eq (h _ ⟨h1, h2⟩)]

/-- Curves agreeing on `[a, b]` have the same active moving slab. -/
theorem movingActiveSlab_congr :
    movingActiveSlab Ω γ' a b = movingActiveSlab Ω γ a b := by
  ext p
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rwa [movingDomain_congr_of_eq (h _ ⟨h1, h2.le⟩)] at h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rwa [movingDomain_congr_of_eq (h _ ⟨h1, h2.le⟩)]

end

end

section
variable {c : PDE.Vec n}

/-- The squared distance to the moving centre only depends on the curve at the given time. -/
theorem centreSq_congr_of_eq {γ γ'} {p : KineticPoint n}
    (h : γ' p.time = γ p.time) : centreSq c γ' p = centreSq c γ p := by
  unfold centreSq
  rw [h]

/-- The collar supersolution only depends on the curve at the time of the point. -/
theorem collarSupersolution_congr_of_eq {r₀ dstar Lγ lam FB}
    {γ γ'} {p : KineticPoint n} (h : γ' p.time = γ p.time) :
    collarSupersolution c r₀ dstar Lγ lam FB γ' p =
      collarSupersolution c r₀ dstar Lγ lam FB γ p := by
  unfold collarSupersolution collarBarrier
  simp [h]

section
variable {r₀ dstar : ℝ} (hd : 0 < dstar) (hdr : dstar < r₀)
include hd hdr

/-- Collar comparison on one smooth piece `[t₁, t₂]`, with the Lipschitz bound of the curve only
on `[t₁, t₂]`. -/
theorem collar_piece_of_lipschitzOn {γ} (hγ : Continuous γ) {Lγ} (hLγ : 0 ≤ Lγ)
    {t₁ t₂} (hγL : CurveLipschitzOn γ Lγ (Icc t₁ t₂)) (ht : t₁ < t₂)
    (hdiff : ∀ σ ∈ Ioo t₁ t₂, DifferentiableAt ℝ γ σ)
    {lam Lam} (hlam : 0 < lam) {B : FullKineticCoefficient n}
    (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb} {b}
    (hb : HasEuclideanLipschitzDrift Lb b) {ε} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {FB} (hFB : 0 ≤ FB) {v}
    (hbdd : ∃ M, ∀ p ∈ movingClosedSlab (PDE.euclideanBall c r₀) γ t₁ t₂, v p ≤ M)
    (hcont : ContinuousOn v (movingClosedSlab (PDE.euclideanBall c r₀) γ t₁ t₂))
    (hreg : ∀ p ∈ movingActiveSlab (PDE.euclideanBall c r₀) γ t₁ t₂, IsSliceRegularAt v p)
    (hop : ∀ p ∈ movingActiveSlab (PDE.euclideanBall c r₀) γ t₁ t₂,
      0 ≤ viscousTransportedOperator B b ε v p)
    (hlat : ∀ p ∈ movingClosedSlab (PDE.euclideanBall c r₀) γ t₁ t₂,
      p.position ∈ frontier (movingDomain (PDE.euclideanBall c r₀) γ p.time) → v p ≤ 0)
    (hFBle : ∀ p ∈ movingClosedSlab (PDE.euclideanBall c r₀) γ t₁ t₂, v p ≤ FB)
    (htop : ∀ p ∈ collarClosed c r₀ dstar γ t₁ t₂, p.time = t₂ →
      v p ≤ collarSupersolution c r₀ dstar Lγ lam FB γ p) :
    ∀ p ∈ collarClosed c r₀ dstar γ t₁ t₂, v p ≤ collarSupersolution c r₀ dstar Lγ lam FB γ p := by
  have hext : ∀ σ ∈ Icc t₁ t₂, slabExtension γ t₁ t₂ σ = γ σ := fun σ hσ =>
    slabExtension_eq γ hσ
  have hS := movingClosedSlab_congr (Ω := PDE.euclideanBall c r₀) hext
  have hA := movingActiveSlab_congr (Ω := PDE.euclideanBall c r₀) hext
  have hK :
    collarClosed c r₀ dstar (slabExtension γ t₁ t₂) t₁ t₂ = collarClosed c r₀ dstar γ t₁ t₂ := by
    ext p
    unfold collarClosed
    rw [movingClosedSlab_congr hext]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rwa [Set.mem_ofPred_eq, centreSq_congr_of_eq (hext _ ⟨h1.1, h1.2.1⟩)] at h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rwa [Set.mem_ofPred_eq, centreSq_congr_of_eq (hext _ ⟨h1.1, h1.2.1⟩)]
  have key := collar_piece hd hdr (continuous_slabExtension hγ t₁ t₂) hLγ
    (slabExtension_lipschitz ht.le hLγ hγL) ht (fun σ hσ =>
      (hdiff σ hσ).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Icc_mem_nhds hσ.1 hσ.2) hext)) hlam hB hb hε0 hε1 hFB
    (by rw [hS]; exact hbdd) (by rw [hS]; exact hcont) (by rw [hA]; exact hreg)
    (by rw [hA]; exact hop)
    (fun p hp hfr => by
      rw [hS] at hp
      rw [movingDomain_congr_of_eq (hext _ ⟨hp.1, hp.2.1⟩)] at hfr
      exact hlat p hp hfr)
    (by rw [hS]; exact hFBle)
    (fun p hp hpt => by
      rw [hK] at hp
      rw [collarSupersolution_congr_of_eq (hext _ ⟨hp.1.1, hp.1.2.1⟩)]
      exact htop p hp hpt)
  intro p hp
  have := key p (by rw [hK]; exact hp)
  rwa [collarSupersolution_congr_of_eq (hext _ ⟨hp.1.1, hp.1.2.1⟩)] at this

/-- Collar comparison across the pieces of a piecewise `C¹` curve that is Lipschitz on the
finite slab `[a, τ]` only. -/
theorem collar_chain_of_lipschitzOn {γ} (hγpw : IsContinuousPiecewiseC1 γ) {Lγ}
    (hLγ : 0 ≤ Lγ) {a τ} (hγL : CurveLipschitzOn γ Lγ (Icc a τ)) (haτ : a < τ)
    {lam Lam} (hlam : 0 < lam) {B : FullKineticCoefficient n}
    (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb} {b}
    (hb : HasEuclideanLipschitzDrift Lb b) {ε} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {FB} (hFB : 0 ≤ FB) {v}
    (hbdd : ∃ M, ∀ p ∈ movingClosedSlab (PDE.euclideanBall c r₀) γ a τ, v p ≤ M)
    (hcont : ContinuousOn v (movingClosedSlab (PDE.euclideanBall c r₀) γ a τ))
    (hreg : ∀ p ∈ movingActiveSlab (PDE.euclideanBall c r₀) γ a τ, IsSliceRegularAt v p)
    (hop : ∀ p ∈ movingActiveSlab (PDE.euclideanBall c r₀) γ a τ,
      0 ≤ viscousTransportedOperator B b ε v p)
    (hlat : ∀ p ∈ movingClosedSlab (PDE.euclideanBall c r₀) γ a τ,
      p.position ∈ frontier (movingDomain (PDE.euclideanBall c r₀) γ p.time) → v p ≤ 0)
    (hFBle : ∀ p ∈ movingClosedSlab (PDE.euclideanBall c r₀) γ a τ, v p ≤ FB)
    (htop : ∀ p ∈ collarClosed c r₀ dstar γ a τ, p.time = τ →
      v p ≤ collarSupersolution c r₀ dstar Lγ lam FB γ p) :
    ∀ p ∈ collarClosed c r₀ dstar γ a τ, v p ≤ collarSupersolution c r₀ dstar Lγ lam FB γ p := by
  obtain ⟨N, t, ht, h0, hl, hdiff⟩ :
    ∃ N, ∃ t, StrictMono t ∧ t 0 = a ∧ t (Fin.last (N + 1)) = τ ∧
    ∀ i : Fin (N + 1), ∀ σ ∈ Ioo (t i.castSucc) (t i.succ), DifferentiableAt ℝ γ σ := by
    obtain ⟨N, t, ht, h0, hl, hpiece⟩ := hγpw.2 a τ haτ
    refine ⟨N, t, ht, h0, hl, fun i σ hσ => ?_⟩
    exact ((hpiece i).differentiableOn (by norm_num)).differentiableAt (Icc_mem_nhds hσ.1 hσ.2)
  have hmain : ∀ i, (fun i =>
    ∀ p ∈ collarClosed c r₀ dstar γ (t i) τ, v p ≤ collarSupersolution c r₀ dstar Lγ lam FB γ p) i := by
    intro i
    refine Fin.reverseInduction ?_ ?_ i
    · intro p hp
      have hpτ := by
        have h1 := hp.1.1
        rw [hl] at h1
        exact le_antisymm hp.1.2.1 h1
      exact htop p ⟨⟨by rw [hpτ]; exact haτ.le, hp.1.2.1, hp.1.2.2⟩, hp.2⟩ hpτ
    · intro i hprev p hp
      have ha : a ≤ t i.castSucc := by
        rw [← h0]
        exact ht.monotone (Fin.zero_le _)
      have hτ : t i.succ ≤ τ := by
        rw [← hl]
        exact ht.monotone (Fin.le_last _)
      by_cases hge : t i.succ ≤ p.time
      · exact hprev p ⟨⟨hge, hp.1.2.1, hp.1.2.2⟩, hp.2⟩
      · have hres := collar_piece_of_lipschitzOn hd hdr hγpw.1 hLγ
          (fun s hs s' hs' => hγL s ⟨ha.trans hs.1, hs.2.trans hτ⟩ s'
            ⟨ha.trans hs'.1, hs'.2.trans hτ⟩) (ht Fin.castSucc_lt_succ) (hdiff i) hlam hB hb hε0 hε1 hFB
          (by
            obtain ⟨M, hM⟩ := hbdd
            exact ⟨M, fun q hq => hM q (movingClosedSlab_mono ha hτ hq)⟩)
          (hcont.mono (movingClosedSlab_mono ha hτ))
          (fun q hq => hreg q (movingActiveSlab_mono ha hτ hq))
          (fun q hq => hop q (movingActiveSlab_mono ha hτ hq))
          (fun q hq => hlat q (movingClosedSlab_mono ha hτ hq))
          (fun q hq => hFBle q (movingClosedSlab_mono ha hτ hq))
          (fun q hq hqt => hprev q ⟨⟨hqt.ge, by rw [hqt]; exact hτ, hq.1.2.2⟩, hq.2⟩)
        exact hres p ⟨⟨hp.1.1, (not_le.mp hge).le, hp.1.2.2⟩, hp.2⟩
  have h := hmain 0
  have h' : ∀ p ∈ collarClosed c r₀ dstar γ (t 0) τ,
      v p ≤ collarSupersolution c r₀ dstar Lγ lam FB γ p := h
  rw [h0] at h'
  exact h'

end

end

end

/-!
# (A.1) on a finite slab

The `two_barriers` requires the boundary curve `γ` to be globally Lipschitz and the
operator bound `|L_ε F| ≤ M` for all `σ ≤ τ`.  Neither global premise follows from the standing
hypotheses (a continuous piecewise `C¹` curve is only Lipschitz on compact intervals).
`two_barriers_on_finite_slab` is the same barrier statement on the finite moving slab `[a, τ]`,
requiring the Lipschitz bound of `γ` and the operator bound only on `[a, τ]`.  The solution `u`
is still the solution on the whole past cylinder; the maximum principle is only applied on the
slab.  `M` can be discharged globally by `exists_uniform_terminalDatum_operator_bound`.
-/

/-- Lateral barrier for a viscous classical solution, in the collar, on a finite slab. -/
theorem classical_le_collarSupersolution_of_lipschitzOn {n} {c}
    {r₀ dstar} (hd : 0 < dstar) (hdr : dstar < r₀) {γ}
    (hγpw : IsContinuousPiecewiseC1 γ) {Lγ} (hLγ : 0 ≤ Lγ) {a τ} (haτ : a < τ)
    (hγL : CurveLipschitzOn γ Lγ (Icc a τ)) {lam Lam} (hlam : 0 < lam)
    {B : FullKineticCoefficient n} (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb}
    {b} (hb : HasEuclideanLipschitzDrift Lb b) {ε} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) {F} {u}
    (hu : IsClassicalViscousTerminalSolution (PDE.euclideanBall c r₀) γ B b ε τ F u)
    {FB} (hFB : 0 ≤ FB)
    (hle : ∀ p ∈ movingClosedSlab (PDE.euclideanBall c r₀) γ a τ, u p ≤ FB)
    (hterm0 : ∀ p ∈ evolutionTerminalClosure (PDE.euclideanBall c r₀) γ τ,
      (r₀ - dstar) ^ 2 ≤ centreSq c γ p → u p ≤ 0) :
    ∀ p ∈ movingClosedSlab (PDE.euclideanBall c r₀) γ a τ,
      (r₀ - dstar) ^ 2 ≤ centreSq c γ p → u p ≤ collarSupersolution c r₀ dstar Lγ lam FB γ p := by
  have hκ : 0 < collarKappa Lγ lam := div_pos (by linarith) hlam
  have hGnn : ∀ p ∈ movingClosedSlab (PDE.euclideanBall c r₀) γ a τ,
      0 ≤ collarSupersolution c r₀ dstar Lγ lam FB γ p := by
    intro p hp
    exact mul_nonneg (div_nonneg hFB (barrierW_pos hκ hd).le) (collarBarrier_nonneg hκ (by linarith)
      (vecNormSq_le_of_mem_closure_movingDomain hp.2.2))
  have hslab : movingClosedSlab (PDE.euclideanBall c r₀) γ a τ ⊆
      evolutionPastClosedCylinder (PDE.euclideanBall c r₀) γ τ :=
    fun p hp => ⟨hp.2.1, hp.2.2⟩
  have hact : movingActiveSlab (PDE.euclideanBall c r₀) γ a τ ⊆
      evolutionPastOpenCylinder (PDE.euclideanBall c r₀) γ τ :=
    fun p hp => ⟨hp.2.1, hp.2.2⟩
  obtain ⟨C₁, -, hC₁⟩ := hu.1
  have hchain := collar_chain_of_lipschitzOn hd hdr hγpw hLγ hγL haτ hlam hB hb hε0
    hε1 hFB
    ⟨C₁, fun p hp => (le_abs_self _).trans (hC₁ p (hslab hp))⟩
    (hu.2.1.mono hslab)
    (fun p hp => hu.isSliceRegularAt (PDE.isOpen_euclideanBall c r₀) hγpw.1 (hact hp))
    (fun p hp => by rw [hu.2.2.2.1 p (hact hp)])
    (fun p hp hfr => by
      rw [hu.2.2.2.2.2 p ⟨hp.2.1, hfr⟩])
    hle
    (fun p hp hpt => by
      have h1 := hterm0 p ⟨hpt, hpt ▸ hp.1.2.2⟩ hp.2
      have h2 := hGnn p hp.1
      linarith)
  exact fun p hp hS => hchain p ⟨hp, hS⟩

/-- (companion paper, A.1)., finite-slab form.  The two barriers for a viscous classical
terminal solution on the moving ball, with the Lipschitz bound of `γ` and the operator bound `M`
required only on the finite slab `[a, τ]`. -/
theorem two_barriers_on_finite_slab
    {n} {c} {r} (hr : 0 < r)
    {γ} (hγ : IsContinuousPiecewiseC1 γ)
    a τ (haτ : a < τ) L (hL : 0 ≤ L)
    (hγL : ∀ s ∈ Icc a τ, ∀ t ∈ Icc a τ,
      PDE.vecEuclideanNorm (γ s - γ t) ≤ L * |s - t|)
    {lam Lam} (hlam : 0 < lam)
    {B} (hB : HasEverywhereLoewnerBounds lam Lam B)
    {L_b} {b}
    (hb : HasEuclideanLipschitzDrift L_b b)
    {ε} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    {F}
    (hF : IsSmoothCompactTerminalDatum (PDE.euclideanBall c r) γ τ F)
    d (hd : 0 < d) (hdr : d < r / 4)
    (hsupp : ∀ q ∈ tsupport (F : EvolutionAmbientState n → ℝ),
      2 * d ≤ r - PDE.vecEuclideanNorm (q.1 - (γ τ + c)))
    C M (hC : ∀ q, |F q| ≤ C)
    (hM : ∀ p ∈ movingClosedSlab (PDE.euclideanBall c r) γ a τ,
      |viscousTransportedOperator B b ε
        (fun q => F (q.position, q.velocity)) p| ≤ M)
    {u}
    (hu : IsClassicalViscousTerminalSolution (PDE.euclideanBall c r) γ B b ε τ F u) :
    (∀ p ∈ movingClosedSlab (PDE.euclideanBall c r) γ a τ,
      |u p| ≤ C * min 1
        (barrierW (collarKappa L lam)
          (r - PDE.vecEuclideanNorm (p.position - (γ p.time + c))) /
          barrierW (collarKappa L lam) d)) ∧
    (∀ p ∈ movingClosedSlab (PDE.euclideanBall c r) γ a τ,
      τ - d / (1 + L) ≤ p.time →
        |u p - F (p.position, p.velocity)| ≤ (τ - p.time) * M) := by
  have hΩo := PDE.isOpen_euclideanBall c r
  have hdr' : d < r := by linarith
  have hκ : 0 < collarKappa L lam := div_pos (by linarith) hlam
  have hC0 := le_trans (abs_nonneg _) (hC 0)
  have hWpos := barrierW_pos hκ hd
  have hγL' := hγL
  have hslab : movingClosedSlab (PDE.euclideanBall c r) γ a τ ⊆
      evolutionPastClosedCylinder (PDE.euclideanBall c r) γ τ :=
    fun p hp => ⟨hp.2.1, hp.2.2⟩
  refine ⟨?_, ?_⟩
  · intro p hp
    have hAbs := classical_abs_le_const hΩo hγ.1 hlam hB hb hε hε1 hu hC
    have hnu := hu.neg hΩo hγ.1
    rcases le_total 1 (barrierW (collarKappa L lam)
        (r - PDE.vecEuclideanNorm (p.position - (γ p.time + c))) /
          barrierW (collarKappa L lam) d) with h1 | h1
    · rw [min_eq_left h1]
      have := hAbs p (hslab hp)
      linarith
    · rw [min_eq_right h1]
      have hle : barrierW (collarKappa L lam)
          (r - PDE.vecEuclideanNorm (p.position - (γ p.time + c))) ≤
            barrierW (collarKappa L lam) d := by
        rwa [div_le_one] at h1
      have hd' := le_of_barrierW_le hκ hle
      have hnorm : r - d ≤ PDE.vecEuclideanNorm (p.position - (γ p.time + c)) := by
        linarith
      have hS := by
        have h2 :=
          pow_le_pow_left₀ (by linarith) hnorm 2
        rw [PDE.vecEuclideanNorm_sq] at h2
        exact h2
      have hup := classical_le_collarSupersolution_of_lipschitzOn hd hdr' hγ hL haτ
        hγL' hlam hB hb hε hε1 hu hC0 (fun q hq => (le_abs_self _).trans (hAbs q (hslab hq)))
        (fun q hq hqS => by
          rw [hu.2.2.2.2.1 q hq, terminalDatum_eq_zero_of_collar hd hdr' hsupp hq.1 hqS])
        p hp hS
      have hdown := classical_le_collarSupersolution_of_lipschitzOn hd hdr' hγ hL haτ
        hγL' hlam hB hb hε hε1 hnu hC0
        (fun q hq => (neg_le_abs _).trans (hAbs q (hslab hq)))
        (fun q hq hqS => by
          have h := hnu.2.2.2.2.1 q hq
          simp only [BoundedBorel.neg_apply] at h
          show -u q ≤ 0
          rw [h, terminalDatum_eq_zero_of_collar hd hdr' hsupp hq.1 hqS]
          simp)
        p hp hS
      have hG : collarSupersolution c r d L lam C γ p =
          C * (barrierW (collarKappa L lam)
              (r - PDE.vecEuclideanNorm (p.position - (γ p.time + c))) /
            barrierW (collarKappa L lam) d) := by
        have : collarBarrier (collarKappa L lam) r (γ · + c) p =
            barrierW (collarKappa L lam)
              (r - PDE.vecEuclideanNorm (p.position - (γ p.time + c))) := rfl
        unfold collarSupersolution
        rw [this]
        ring
      rw [← hG]
      have hdown' := hdown
      exact abs_le.mpr ⟨by linarith, hup⟩
  · intro p₀ hp₀ hδ
    have hL1 : 0 < 1 + L := by linarith
    refine classical_sub_terminalDatum_le_core_of_slab hΩo hγ.1 hlam hB hb hε hε1 hF.1 hC
      (fun p hp => hM p ⟨(le_max_left _ _).trans hp.1, hp.2.1, hp.2.2⟩) hu ?_ p₀
      ⟨max_le hp₀.1 hδ, hp₀.2.1, hp₀.2.2⟩
    intro p hp hfr
    have hp1 := (le_max_right _ _).trans hp.1
    by_contra hne
    have h3 := hsupp _ (subset_tsupport _ (Function.mem_support.mpr hne))
    simp only at h3
    have hnorm : PDE.vecEuclideanNorm (p.position - (γ p.time + c)) = r := by
      unfold PDE.vecEuclideanNorm
      rw [vecNormSq_eq_of_mem_frontier_movingDomain hfr, Real.sqrt_sq hr.le]
    have htri : p.position - (γ p.time + c) =
        p.position - (γ τ + c) + (γ τ - γ p.time) := by abel
    have h4 := PDE.vecEuclideanNorm_add_le (p.position - (γ τ + c)) (γ τ - γ p.time)
    rw [← htri, hnorm] at h4
    have h5 := hγL τ ⟨haτ.le, le_rfl⟩ p.time ⟨(le_max_left _ _).trans hp.1, hp.2.1⟩
    rw [abs_of_nonneg (by linarith [hp.2.1])] at h5
    have h7 : L * (τ - p.time) ≤ L * (d / (1 + L)) :=
      mul_le_mul_of_nonneg_left (by linarith) hL
    have h8 : L * (d / (1 + L)) < d := by
      rw [← mul_div_assoc, div_lt_iff₀ hL1]
      nlinarith
    linarith

end HypoellipticAleksandrov.KineticAleksandrov
