module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.DenseEmbedding
public import RequestProject.NeumannTraceInjective

/-!
# The genuine Herglotz wave as Neumann boundary data

The H¹ lift below is built from the actual Herglotz coefficient and its
actual classical derivatives. Complex Green's formula gives its prescribed
conormal load with ordinary parameter measure `dθ`. The continuous trace is
identified with its actual boundary values by a smooth cutoff which is one
near the closure of the domain.
-/

@[expose] public section

noncomputable section

namespace PolyaNeumann

open MeasureTheory Set Filter Topology Metric
open scoped Real InnerProductSpace ComplexConjugate

/-- Closing the derivative formula under differentiation proves genuine
smoothness of every Herglotz coefficient. -/
theorem contDiff_herglotzCoeff_infty {a : ℝ → ℂ}
    (ha : IntervalIntegrable a volume 0 (2 * π)) (k : ℝ) (m : ℤ) :
    ContDiff ℝ (⊤ : ℕ∞) (herglotzCoeff k a m) := by
  have hn : ∀ n : ℕ, ∀ m : ℤ, ContDiff ℝ n (herglotzCoeff k a m) := by
    intro n
    induction n with
    | zero =>
        intro m
        exact contDiff_zero.2 (continuous_herglotzCoeff ha k m)
    | succ n ih =>
        intro m
        rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by simp,
          contDiff_succ_iff_fderiv]
        refine ⟨differentiable_herglotzCoeff ha k m, by simp, ?_⟩
        have hfd : fderiv ℝ (herglotzCoeff k a m) = fun z =>
            (-(Complex.I * k / 2) * herglotzCoeff k a (m + 1) z) • ContinuousLinearMap.id ℝ ℂ +
            (-(Complex.I * k / 2) * herglotzCoeff k a (m - 1) z) •
              Complex.conjCLE.toContinuousLinearMap := by
          funext z
          ext1 w
          rw [fderiv_herglotzCoeff_apply ha]
          simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
            ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe,
            Complex.conjCLE_apply, smul_eq_mul]
          ring
        rw [hfd]
        exact ((contDiff_const.mul (ih (m + 1))).smul_const _).add
          ((contDiff_const.mul (ih (m - 1))).smul_const _)
  exact contDiff_infty.2 (fun n => hn n m)

lemma herglotzConormal_memLp_boundary {Ω : Set ℂ} {γ : ℝ → ℂ}
    (hγ : IsBoundaryParam Ω γ) {a : ℝ → ℂ} (ha : IsDirDensity a) (k : ℝ) :
    MemLp (herglotzConormal k a γ) 2 (volume.restrict (Ioc (0 : ℝ) (2 * π))) := by
  obtain ⟨K, hK⟩ := hγ.lipschitz
  refine MemLp.of_bound ?_ _ (Eventually.of_forall (norm_herglotzConormal ha k hK))
  have hm := ((contDiff_herglotzCoeff_infty ha.intervalIntegrable k 0).continuous_fderiv (by simp)).comp
    hK.continuous
  rw [show herglotzConormal k a γ = fun t => fderiv ℝ (herglotzCoeff k a 0) (γ t)
    (-(Complex.I * deriv γ t)) from funext fun t => by rw [herglotzConormal, funext (herglotzWave_eq k a)]]
  exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    (hm.aestronglyMeasurable.prodMk ((measurable_deriv γ).const_mul _).neg.aestronglyMeasurable)

/-- The actual density `D u(γ θ)(-i γ'(θ))`, not the unweighted unit-normal
derivative. Its boundary measure is ordinary `dθ`. -/
def herglotzConormalL2 {Ω : Set ℂ} {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ)
    {a : ℝ → ℂ} (ha : IsDirDensity a) (k : ℝ) : BoundaryL2 :=
  (herglotzConormal_memLp_boundary hγ ha k).toLp (herglotzConormal k a γ)

theorem herglotzConormalL2_ae {Ω : Set ℂ} {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ)
    {a : ℝ → ℂ} (ha : IsDirDensity a) (k : ℝ) :
    (herglotzConormalL2 hγ ha k : ℝ → ℂ)
      =ᵐ[volume.restrict (Ioc (0 : ℝ) (2 * π))] herglotzConormal k a γ :=
  (herglotzConormal_memLp_boundary hγ ha k).coeFn_toLp

variable {Ω : Set ℂ} {γ : ℝ → ℂ} (hb : Bornology.IsBounded Ω) {a : ℝ → ℂ} (ha : IsDirDensity a)

def waveTest (k : ℝ) : smoothTraceTests :=
  (smooth_cut hb (contDiff_herglotzCoeff_infty ha.intervalIntegrable k 0)).choose

lemma waveTest_eq (k : ℝ) {z} (hz : z ∈ closure Ω) :
    (waveTest hb ha k : ℂ → ℂ) =ᶠ[𝓝 z] herglotzCoeff k a 0 :=
  (smooth_cut hb (contDiff_herglotzCoeff_infty ha.intervalIntegrable k 0)).choose_spec z hz

def herglotzWaveH1 (k : ℝ) := smoothTraceH1 Ω (waveTest hb ha k)

include ha in
private lemma lap_wave (k : ℝ) (z : ℂ) : lap (herglotzCoeff k a 0) z + ↑(k^2) * herglotzCoeff k a 0 z = 0 := by
  have hd := fderiv_herglotzCoeff_apply ha.intervalIntegrable k
  let F := herglotzCoeff k a
  have d (v) : dirD (F 0) v = fun z => -(Complex.I*k/2)*(v*F 1 z + conj v*F (-1) z) := by
    ext1 x; simpa [F,dirD] using hd 0 x v
  have H (m) := differentiable_herglotzCoeff ha.intervalIntegrable k m z
  have h (v) : dirD (dirD (F 0) v) v z =
      -(Complex.I*k/2)*(v * dirD (F 1) v z + conj v * dirD (F (-1)) v z) := by
    rw [d]
    unfold dirD
    have he := (((((H 1).hasFDerivAt.const_mul v).add
      ((H (-1)).hasFDerivAt.const_mul (conj v)))).const_mul (-(Complex.I*k/2)))
    exact congrArg (· v) he.fderiv
  change lap (F 0) z + _ = _
  rw [lap,h,h]
  norm_num [F,dirD,hd]
  ring_nf
  simp [Complex.I_sq]
  <;> ring

lemma lap_conj {φ : ℂ → ℂ} (hφ : TestFunction univ φ) (z : ℂ) :
    lap (fun x => conj (φ x)) z = conj (lap φ z) := by
  have h (v) : dirD (fun x => conj (φ x)) v = fun x => conj (dirD φ v x) :=
    funext (dirD_conj (hφ.1.of_le (by simp)) v)
  unfold lap
  rw [h,h,dirD_conj ((hφ.dirD _).1.of_le (by simp)),dirD_conj ((hφ.dirD _).1.of_le (by simp)),map_add]

theorem wave_green (hL : IsLipschitzDomain Ω) (hγ : IsBoundaryParam Ω γ) {E} (hE : 0 ≤ E)
    (u : NeumannH1 Ω) :
    ⟪herglotzWaveH1 hb ha (Real.sqrt E),h1HelmholtzForm Ω E u⟫_ℂ =
      ⟪herglotzConormalL2 hγ ha (Real.sqrt E), h1BoundaryTrace hb hL hγ u⟫_ℂ := by
  let f := waveTest hb ha (Real.sqrt E)
  have hf {z} (hz : z ∈ closure Ω) := waveTest_eq hb ha (Real.sqrt E) hz
  have h := green_test hb hL hγ E u f.property.conj
  rw [show (⟨_,f.property.conj.conj⟩ : smoothTraceTests) = f by ext x; exact Complex.conj_conj _] at h
  refine h.trans ?_
  rw [integral_eq_zero_of_ae,sub_zero,doubleLayer,intervalIntegral.integral_of_le Real.two_pi_pos.le,
    L2.inner_def]
  · refine integral_congr_ae ?_
    filter_upwards [herglotzConormalL2_ae hγ ha (Real.sqrt E)] with t ht
    have hx := (hf (frontier_subset_closure (hγ.mem_frontier t))).fderiv_eq (𝕜 := ℝ)
    rw [RCLike.inner_apply,ht,herglotzConormal,show herglotzWave (Real.sqrt E) a = _ from
      funext (herglotzWave_eq _ _), ← hx]
    exact congrArg (_ * ·) (dirD_conj (f.property.1.of_le (by simp)) _ _)
  · filter_upwards [ae_restrict_mem hL.1.1.measurableSet] with z hz
    have he := hf (subset_closure hz)
    have hw := congrArg (starRingEnd ℂ) (lap_wave ha (Real.sqrt E) z)
    rw [Real.sq_sqrt hE, map_add, map_mul, Complex.conj_ofReal, map_zero] at hw
    rw [lap_conj f.property,lap_congr he, he.eq_of_nhds, hw, mul_zero]; rfl

end PolyaNeumann
end
