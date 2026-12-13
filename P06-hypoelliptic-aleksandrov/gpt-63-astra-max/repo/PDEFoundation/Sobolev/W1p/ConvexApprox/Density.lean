module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import PDEFoundation.Measure.FiniteVectorConvergence
public import PDEFoundation.Measure.LpTendsto
public import PDEFoundation.Sobolev.W1p.ConvexApprox.WeakDerivSmoothing.Integral

/-!
# Continuity of convex-domain smoothing

This file closes the weak-derivative smoothing chain by identifying the
classical coordinate derivatives of the smooth representative almost
everywhere. It also records the elementary continuity, support, and
integrability facts used by pointwise bounds and `L^p` convergence.

The separate classical-input differentiation-under-the-integral theory is not
part of this foundational module.
-/

@[expose] public noncomputable section

namespace PDE

open scoped Pointwise Convolution

section
variable {d : ℕ}

theorem continuous_convexApproxSample_right x0 r ε x :
    Continuous
      (fun z : Vec d =>
        convexApproxSample x0 z r ε x) := by
  unfold convexApproxSample
  fun_prop

theorem integrable_convexApproxKernelMulConst {ρ : Vec d → ℝ}
    (hρ : Continuous ρ)
    (hρCompact : HasCompactSupport ρ)
    c :
    MeasureTheory.Integrable
      (fun z => ρ z * c) := by
  refine     (hρ.mul continuous_const).integrable_of_hasCompactSupport ?_
  simpa only using!
    hρCompact.mul_right

end

/-!
# Pointwise bounds for convex-domain smoothing

This file proves constant and zero-scale identities for convex approximation,
the weighted-difference representation of its error, and pointwise bounds in
terms of oscillation and a modulus of continuity. It then upgrades the bounds
to uniform-on-domain convergence along arbitrary admissible scale sequences
and the canonical unit sequence.

## Main results

* `PDE.abs_convexApproxSmoothing_sub_le_of_modulus` controls the error by a
  supplied modulus on the bounded convex domain.
* `PDE.eventually_forall_abs_convexApproxSmoothing_sub_le_of_continuous`
  gives uniform-on-domain convergence along any admissible scale sequence.
* `PDE.eventually_forall_abs_unitConvexApproxSequence_sub_le_of_continuous`
  specializes the uniform bound to the canonical unit sequence.
* `PDE.tendsto_unitConvexApproxSequence_of_continuous` gives pointwise
  convergence at every point of the domain.
-/

/-- Membership in the closed unit ball centered at zero gives the expected
norm bound. -/
theorem norm_le_one_of_mem_closedBall_zero_one {d : ℕ} {z}
    (hz : z ∈ Metric.closedBall (0 : Vec d) 1) :
    ‖z‖ ≤ 1 := by
  simpa using hz

/-- The absolute smoothing error is bounded by the weighted average of the
pointwise oscillation. -/
theorem
    abs_convexApproxSmoothing_sub_le_setIntegral_weightedOscillation
    {d} {ρ u}
    (hρ : IsConvexApproxKernel ρ) (hu : Continuous u)
    x0 r ε (x : Vec d) :
    |convexApproxSmoothing ρ u x0 r ε x - u x| ≤
      ∫ z in tsupport ρ,
        ρ z *
          |u (convexApproxSample x0 z r ε x) - u x| := by
  have step :
    convexApproxSmoothing ρ u x0 r ε x - u x =
    ∫ z in tsupport ρ,
      ρ z *
        (u (convexApproxSample x0 z r ε x) - u x) := by
    have hconst :
        (∫ z in tsupport ρ, ρ z * u x) = u x := by
      rw [MeasureTheory.integral_mul_const,
        hρ.setIntegral_one, one_mul]
    calc
      convexApproxSmoothing ρ u x0 r ε x - u x =
          (∫ z in tsupport ρ,
              convexApproxIntegrand ρ u x0 r ε x z) -
            ∫ z in tsupport ρ, ρ z * u x := by
        rw [convexApproxSmoothing]
        conv_lhs => rw [← hconst]
      _ = ∫ z in tsupport ρ,
            convexApproxIntegrand ρ u x0 r ε x z -
              ρ z * u x := by
        rw [MeasureTheory.integral_sub ((show Continuous (convexApproxIntegrand ρ u x0 r ε x) from by
              simpa only [convexApproxIntegrand] using!
                hρ.continuous.mul
                  (hu.comp
                    (continuous_convexApproxSample_right x0 r ε x))).integrable_of_hasCompactSupport
            (by
              simpa only [convexApproxIntegrand] using!
                hρ.compactSupport.mul_right)).integrableOn (integrable_convexApproxKernelMulConst
          hρ.continuous hρ.compactSupport (u x)).integrableOn]
      _ = ∫ z in tsupport ρ,
            ρ z *
              (u (convexApproxSample x0 z r ε x) - u x) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with z
        simp [convexApproxIntegrand]
        ring
  rw [
    step]
  calc
    |∫ z in tsupport ρ,
        ρ z *
          (u (convexApproxSample x0 z r ε x) - u x)| ≤
        ∫ z in tsupport ρ,
          |ρ z *
            (u (convexApproxSample x0 z r ε x) - u x)| := MeasureTheory.abs_integral_le_integral_abs
    _ = ∫ z in tsupport ρ,
          ρ z *
            |u (convexApproxSample x0 z r ε x) - u x| := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with z
      rw [abs_mul, abs_of_nonneg (hρ.nonneg z)]

/-- Along any nonnegative scale sequence tending to zero and eventually at
most one, convex approximation converges uniformly on the domain. -/
theorem
    eventually_forall_abs_convexApproxSmoothing_sub_le_of_continuous
    {d} {U}
    {ρ u}
    (hU : IsOpenBoundedConvexDomain U)
    (hρ : IsConvexApproxKernel ρ) (hu : Continuous u)
    {x0} {r}
    (hball : Metric.closedBall x0 r ⊆ U)
    (hr : 0 ≤ r)
    {ε}
    (hε :
      Filter.Tendsto ε Filter.atTop (nhds 0))
    (hεNonneg :
      ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ ε n)
    (hεLeOne :
      ∀ᶠ n : ℕ in Filter.atTop, ε n ≤ 1)
    {δ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ ⦃x : Vec d⦄, x ∈ U →
        |convexApproxSmoothing
            ρ u x0 r (ε n) x - u x| ≤
          δ := by
  obtain ⟨η, hηpos, hη⟩ :
    ∃ η > 0,
    ∀ ⦃x : Vec d⦄, x ∈ U →
      ∀ ⦃ε : ℝ⦄,
        0 ≤ ε →
          ε ≤ 1 →
            ε *
                (2 *
                  Classical.choose hU.isBoundedDomain) ≤
              η →
              |convexApproxSmoothing
                  ρ u x0 r ε x - u x| ≤
                δ := by
    rcases
        (Metric.uniformContinuousOn_iff_le.mp
          ((hU.isBoundedDomain.isBounded.isCompact_closure).uniformContinuousOn_of_continuous
            hu.continuousOn)) δ hδ with
      ⟨η, hηpos, hη⟩
    refine ⟨η, hηpos, ?_⟩
    intro x hx ε hε0 hε1 hεη
    suffices hmod : ∀ y ∈ U, ‖y - x‖ ≤ ε * (2 * Classical.choose hU.isBoundedDomain) → |u y - u x| ≤ δ by
      suffices hosc : ∀ z ∈ tsupport ρ, |u (convexApproxSample x0 z r ε x) - u x| ≤ δ by
        calc
          |convexApproxSmoothing ρ u x0 r ε x - u x| ≤
              ∫ z in tsupport ρ,
                ρ z *
                  |u (convexApproxSample x0 z r ε x) - u x| :=
            abs_convexApproxSmoothing_sub_le_setIntegral_weightedOscillation
              hρ hu x0 r ε x
          _ ≤ ∫ z in tsupport ρ, ρ z * δ := by
            refine MeasureTheory.setIntegral_mono_on
              ((hρ.continuous.mul
                ((hu.comp
                  (continuous_convexApproxSample_right
                    x0 r ε x)).sub continuous_const).abs).integrable_of_hasCompactSupport
                (by
                  simpa only using!
                    hρ.compactSupport.mul_right)).integrableOn (integrable_convexApproxKernelMulConst
                hρ.continuous hρ.compactSupport δ).integrableOn
              (isClosed_tsupport ρ).measurableSet ?_
            intro z hz
            exact
              mul_le_mul_of_nonneg_left
                (hosc z hz) (hρ.nonneg z)
          _ = δ := by
            rw [MeasureTheory.integral_mul_const,
              hρ.setIntegral_one, one_mul]
      intro z hz
      exact hmod _ (convexApproxSample_mem_of_isOpenBoundedConvexDomain
          hU hx hball hr
          (norm_le_one_of_mem_closedBall_zero_one (hρ.support_subset_closedBall hz))
          hε0 hε1) (norm_convexApproxSample_sub_le_two_mul_choose_of_isOpenBoundedConvexDomain
        hU hx hball hr
        (norm_le_one_of_mem_closedBall_zero_one
          (hρ.support_subset_closedBall hz))
        hε0)
    intro y hy hyx
    have hdist := by
      apply hη y (subset_closure hy) x (subset_closure hx)
      calc
        dist y x = ‖y - x‖ := dist_eq_norm y x
        _ ≤ ε *
            (2 *
              Classical.choose hU.isBoundedDomain) :=
          hyx
        _ ≤ η :=
          hεη
    exact hdist
  let C :=
    2 * Classical.choose hU.isBoundedDomain
  have hCnonneg : 0 ≤ C := by
    have hchooseNonneg :=
      (Classical.choose_spec hU.isBoundedDomain).1.le
    positivity
  filter_upwards
      [Metric.tendsto_nhds.mp (hε.mul_const C) η hηpos,
        hεNonneg, hεLeOne] with
    n hn hε0 hε1 x hx
  have hlt := by
    simpa [abs_of_nonneg hε0, abs_of_nonneg hCnonneg] using hn
  exact hη hx hε0 hε1 hlt.le

open scoped ENNReal Topology
open Filter MeasureTheory

/-!
# `L^p` convergence of convex-domain smoothing

This file proves value convergence for convex approximation. Continuous input
is handled first by uniform convergence on the bounded domain. Density of
bounded continuous functions then gives convergence for arbitrary
`MemLpOn U p` input when `1 ≤ p < ∞`.

The final weighted statements show that
`(1 - ε) * convexApproxSmoothing ...` has the same `L^p` limit. This is the
form consumed by the weak-gradient approximation layer.

The classical-input derivative route is deliberately absent: weak derivatives
are handled separately without making that route a dependency of value
convergence.
-/

/-- Convex approximation of continuous input converges in `L^p` on the
bounded domain for every finite exponent. -/
theorem
    tendsto_eLpNorm_sub_zero_convexApproxSmoothing_of_continuous
    {d} {U}
    {ρ u} {p}
    (hU : IsOpenBoundedConvexDomain U)
    (hρ : IsConvexApproxKernel ρ) (hp : p ≠ ∞)
    (hu : Continuous u)
    {x0 : Vec d} {r}
    (hball : Metric.closedBall x0 r ⊆ U)
    (hr : 0 ≤ r)
    {ε}
    (hε : Tendsto ε atTop (𝓝 0))
    (hεNonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ ε n)
    (hεOne : ∀ᶠ n : ℕ in atTop, ε n ≤ 1) :
    Tendsto
      (fun n =>
        eLpNorm
          (fun x =>
            convexApproxSmoothing ρ u x0 r (ε n) x - u x)
          p (volumeOn U))
      atTop (𝓝 0) := by
  let f :=
    fun n x =>
      convexApproxSmoothing ρ u x0 r (ε n) x - u x
  let μ :=
    volumeOn U
  let : IsFiniteMeasure μ :=
    hU.isFiniteMeasure_volumeOn
  have hUMeas :=
    hU.isOpen.measurableSet
  let cμ :=
    (μ Set.univ ^ (1 / p.toReal)).toReal
  have hcμNonneg : 0 ≤ cμ :=
    ENNReal.toReal_nonneg
  have hpow :
      ENNReal.ofReal cμ =
        μ Set.univ ^ (1 / p.toReal) := by
    refine ENNReal.ofReal_toReal ?_
    refine
      (ENNReal.rpow_lt_top_of_nonneg
        (by positivity) ?_).ne
    exact (measure_lt_top μ Set.univ).ne
  apply ENNReal.tendsto_nhds_zero.2
  intro η hη
  by_cases hηTop : η = ∞
  · exact
      Eventually.of_forall fun n => by
        simp [hηTop]
  let δ :=
    η.toReal / (cμ + 1)
  have hηReal :=
    ENNReal.toReal_pos hη.ne' hηTop
  have hδ : 0 < δ := by positivity
  filter_upwards
    [eventually_forall_abs_convexApproxSmoothing_sub_le_of_continuous
      hU hρ hu hball hr hε hεNonneg hεOne hδ] with n hn
  have hdist :
      ∀ x,
        dist (Set.indicator U (f n) x) 0 ≤ δ := by
    intro x
    by_cases hx : x ∈ U
    · simpa [f, hx] using hn hx
    · simp [hx, δ, hδ.le]
  let g :=
    Set.indicator U (f n)
  have hsubZero :
      (g - fun _ : Vec d => (0 : ℝ)) = g := by
    ext x
    simp
  have hnormIndicator :
      eLpNorm g p volume ≤
        ENNReal.ofReal δ *
          volume U ^ (1 / p.toReal) := by
    rw [← hsubZero]
    exact eLpNorm_sub_le_of_dist_bdd
        (μ := volume) (p := p) (s := U)
        hp hUMeas.nullMeasurableSet hδ.le
        (((((show Continuous (convexApproxSmoothing ρ u x0 r (ε n)) from by
            have hIntegrand := by
              simpa only [Function.uncurry] using!
                (by
                  have hρProd :
                      Continuous
                        (fun xz : Vec d × Vec d => ρ xz.2) :=
                    hρ.continuous.comp continuous_snd
                  have huProd :=
                    hu.comp
                      (show Continuous (fun xz : Vec d × Vec d => convexApproxSample x0 xz.2 r (ε n) xz.1) from by
                          unfold convexApproxSample
                          fun_prop)
                  simpa only [convexApproxIntegrand] using!
                    hρProd.mul huProd)
            simpa only [convexApproxSmoothing] using!
              (continuous_parametric_integral_of_continuous
                (μ := MeasureTheory.volume)
                (f := convexApproxIntegrand ρ u x0 r (ε n))
                hIntegrand hρ.compactSupport.isCompact)).sub hu).measurable.indicator
            hUMeas).sub measurable_const).aestronglyMeasurable)
        hdist (by
          simp [g])
        (fun x hx => (hx rfl).elim)
  have hnorm := by
    calc
      eLpNorm (f n) p μ =
          eLpNorm g p volume := by
        symm
        exact eLpNorm_indicator_eq_eLpNorm_restrict hUMeas
      _ ≤
          ENNReal.ofReal δ *
            volume U ^ (1 / p.toReal) :=
        hnormIndicator
      _ =
          ENNReal.ofReal δ *
            μ Set.univ ^ (1 / p.toReal) := by
        simp [μ, volumeOn]
  calc
    eLpNorm (f n) p μ ≤
        ENNReal.ofReal δ *
          μ Set.univ ^ (1 / p.toReal) :=
      hnorm
    _ = ENNReal.ofReal (δ * cμ) := by
      rw [← hpow, ← ENNReal.ofReal_mul]
      exact hδ.le
    _ ≤ η := by
      rw [← ENNReal.ofReal_toReal hηTop]
      refine ENNReal.ofReal_le_ofReal ?_
      have hfrac := by
        have hcμ : cμ ≤ cμ + 1 := by
          linarith
        exact div_le_one_of_le₀ hcμ (by
          linarith)
      calc
        δ * cμ =
            η.toReal * (cμ / (cμ + 1)) := by
          ring
        _ ≤ η.toReal * 1 :=
          mul_le_mul_of_nonneg_left hfrac hηReal.le
        _ = η.toReal := by
          ring

/-- Convex approximation converges in `L^p` for every finite exponent
`p ≥ 1` and every `MemLpOn` input. -/
theorem
    tendsto_eLpNorm_sub_zero_convexApproxSmoothing_of_memLpOn
    {d} {U}
    {ρ u} {p}
    (hU : IsOpenBoundedConvexDomain U)
    (hρ : IsConvexApproxKernel ρ)
    (hpOne : 1 ≤ p) (hpTop : p ≠ ∞)
    (hu : MemLpOn U p u)
    {x0 : Vec d} {r}
    (hball : Metric.closedBall x0 r ⊆ U)
    (hr : 0 < r)
    {ε}
    (hε : Tendsto ε atTop (𝓝 0))
    (hεPos : ∀ᶠ n : ℕ in atTop, 0 < ε n)
    (hεOne : ∀ᶠ n : ℕ in atTop, ε n < 1) :
    Tendsto
      (fun n =>
        eLpNorm
          (fun x =>
            convexApproxSmoothing ρ u x0 r (ε n) x - u x)
          p (volumeOn U))
      atTop (𝓝 0) := by
  let μ :=
    volumeOn U
  apply ENNReal.tendsto_nhds_zero.2
  intro η hη
  by_cases hηTop : η = ∞
  · exact
      Eventually.of_forall fun n => by
        simp [hηTop]
  obtain ⟨η₁, hη₁Pos, hη₁⟩ :=
    exists_Lp_half
      (μ := μ) (ε := ℝ) (p := p) hη.ne'
  obtain ⟨η₂, hη₂Pos, hη₂⟩ :=
    exists_Lp_half
      (μ := μ) (ε := ℝ) (p := p) hη₁Pos.ne'
  have hεHalf :
      ∀ᶠ n : ℕ in atTop, ε n < (1 / 2 : ℝ) :=
    (tendsto_order.1 hε).2 _ (by positivity)
  let C :=
    ENNReal.ofReal (((1 / 2 : ℝ) ^ d)⁻¹) ^
      (1 / p).toReal
  have hCPos : 0 < C := by positivity
  have hCTop : C ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg
        (by positivity) ENNReal.ofReal_ne_top).ne
  let δ :=
    min η₂ (η₁ / C)
  have huMem := hu
  obtain ⟨g, happrox, hgMem⟩ :=
    huMem.exists_boundedContinuous_eLpNorm_sub_le
      hpTop (ε := δ) (lt_min hη₂Pos (ENNReal.div_pos hη₁Pos.ne' hCTop)).ne'
  have hcomboEventually :
      ∀ᶠ n : ℕ in atTop,
        eLpNorm
            (fun x =>
              (convexApproxSmoothing ρ
                    (g : Vec d → ℝ) x0 r (ε n) x -
                  g x) +
                ((g : Vec d → ℝ) x - u x))
            p μ <
          η₁ := by
    filter_upwards [(ENNReal.tendsto_nhds_zero.1
      (tendsto_eLpNorm_sub_zero_convexApproxSmoothing_of_continuous
        hU hρ hpTop g.continuous hball hr.le
        hε (hεPos.mono fun _ hn => hn.le) (hεOne.mono fun _ hn => hn.le)) η₂ hη₂Pos)] with n hmiddle
    refine       hη₂ _ _ hmiddle ?_
    calc
      eLpNorm
          (fun x => (g : Vec d → ℝ) x - u x)
          p μ =
        eLpNorm
          (fun x => u x - (g : Vec d → ℝ) x)
          p μ := eLpNorm_sub_comm
            (g : Vec d → ℝ) u p μ
      _ ≤ δ :=
        happrox
      _ ≤ η₂ :=
        min_le_left _ _
  have hfirstEventually :
      ∀ᶠ n : ℕ in atTop,
        eLpNorm
            (fun x =>
              convexApproxSmoothing ρ u x0 r (ε n) x -
                convexApproxSmoothing ρ
                  (g : Vec d → ℝ) x0 r (ε n) x)
            p μ ≤
          η₁ := by
    filter_upwards [hεPos, hεHalf] with
      n hεnPos hεnHalf
    have hfactor :
        ENNReal.ofReal (((1 - ε n) ^ d)⁻¹) ^
            (1 / p).toReal ≤
          C := by
      have hpowPos : 0 < (1 / 2 : ℝ) ^ d := by
        positivity
      exact
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by
          simpa using
            one_div_le_one_div_of_le hpowPos (pow_le_pow_left₀ (by positivity) (by
              linarith) d))) (by positivity)
    have hεnOne : ε n < 1 := by
      linarith
    have happrox' :
        eLpNorm
            (fun x => u x - (g : Vec d → ℝ) x)
            p μ ≤
          δ :=
      happrox
    calc
      eLpNorm
          (fun x =>
            convexApproxSmoothing ρ u x0 r (ε n) x -
              convexApproxSmoothing ρ
                (g : Vec d → ℝ) x0 r (ε n) x)
          p μ ≤
        ENNReal.ofReal (((1 - ε n) ^ d)⁻¹) ^
            (1 / p).toReal *
          eLpNorm
            (fun x => u x - (g : Vec d → ℝ) x)
            p μ := (by
                let ε₀ := ε n
                have huv :=
                  hu.sub hgMem
                calc
                  eLpNorm
                      (fun x =>
                        convexApproxSmoothing ρ u x0 r ε₀ x -
                          convexApproxSmoothing ρ (⇑g) x0 r ε₀ x)
                      p (volume.restrict U) =
                    eLpNorm
                      (convexApproxSmoothing ρ
                        (fun y => u y - (⇑g) y) x0 r ε₀)
                      p (volume.restrict U) := eLpNorm_congr_ae
                        (convexApproxSmoothing_sub_ae_eq
                          hU hρ hpOne hu hgMem
                          hball hr hεnPos hεnOne).symm
                  _ ≤
                      ENNReal.ofReal (((1 - ε₀) ^ d)⁻¹) ^
                          (1 / p).toReal *
                        eLpNorm (fun x => u x - (⇑g) x)
                          p (volume.restrict U) :=
                    eLpNorm_convexApproxSmoothing_le
                      hU hρ hpOne hpTop huv hball hr hεnPos hεnOne)
      _ ≤
          ENNReal.ofReal (((1 - ε n) ^ d)⁻¹) ^
              (1 / p).toReal *
            δ := by
        gcongr
      _ ≤ C * δ := by
        gcongr
      _ ≤ C * (η₁ / C) := by
        gcongr
        exact min_le_right _ _
      _ = η₁ := by
        rw [ENNReal.mul_div_cancel hCPos.ne' hCTop]
  filter_upwards
    [hεPos, hεHalf, hfirstEventually,
      hcomboEventually] with
    n hεnPos hεnHalf hfirst hcombo
  let F : Vec d → ℝ :=
    fun x =>
      convexApproxSmoothing ρ u x0 r (ε n) x -
        convexApproxSmoothing ρ
          (g : Vec d → ℝ) x0 r (ε n) x
  let G : Vec d → ℝ :=
    fun x =>
      (convexApproxSmoothing ρ
            (g : Vec d → ℝ) x0 r (ε n) x -
          g x) +
        (g x - u x)
  have hsum :=
    hη₁ _ _ hfirst hcombo.le
  have hdecomposition :
      eLpNorm
          (fun x =>
            convexApproxSmoothing ρ u x0 r (ε n) x - u x)
          p μ =
        eLpNorm (F + G) p μ := by
    apply eLpNorm_congr_ae
    filter_upwards with x
    dsimp
    ring
  calc
    eLpNorm
        (fun x =>
          convexApproxSmoothing ρ u x0 r (ε n) x - u x)
        p μ =
      eLpNorm (F + G) p μ :=
        hdecomposition
    _ ≤ η :=
      hsum.le

/-- The affine-weighted unit convex-approximation sequence converges in
`L^p`; this is the form used for smoothed weak gradients. -/
theorem
    tendsto_eLpNorm_sub_zero_one_sub_mul_unitConvexApproxSequence_of_memLpOn
    {d} {U}
    {u} {p}
    (hU : IsOpenBoundedConvexDomain U)
    (hpOne : 1 ≤ p) (hpTop : p ≠ ∞)
    (hu : MemLpOn U p u)
    {x0 : Vec d} {r}
    (hball : Metric.closedBall x0 r ⊆ U)
    (hr : 0 < r) :
    Tendsto
      (fun n =>
        eLpNorm
          (fun x =>
            (1 - unitConvexApproxScale n) *
                unitConvexApproxSequence u x0 r n x -
              u x)
          p (volumeOn U))
      atTop (𝓝 0) := by
        have hρ := isConvexApproxKernel_unitConvexApproxKernel (d := d)
        have hεPos : ∀ᶠ n : ℕ in atTop, 0 < unitConvexApproxScale n := Eventually.of_forall unitConvexApproxScale_pos
        let μ :=
          volumeOn U
        apply ENNReal.tendsto_nhds_zero.2
        intro η hη
        by_cases hηTop : η = ∞
        · exact
            Eventually.of_forall fun n => by
              simp [hηTop]
        obtain ⟨η₁, hη₁Pos, hη₁⟩ :=
          exists_Lp_half
            (μ := μ) (ε := ℝ) (p := p) hη.ne'
        have hεHalf :
            ∀ᶠ n : ℕ in atTop, unitConvexApproxScale n < (1 / 2) :=
          (tendsto_order.1 tendsto_unitConvexApproxScale_zero).2 _ (by positivity)
        let C :=
          ENNReal.ofReal (((1 / 2) ^ d)⁻¹) ^
            (1 / p).toReal
        let B :=
          C * eLpNorm u p μ
        let M :=
          B.toReal
        have hM :
            ENNReal.ofReal M = B := by
          refine ENNReal.ofReal_toReal ?_
          refine       ENNReal.mul_ne_top ?_ hu.eLpNorm_ne_top
          exact
            (ENNReal.rpow_lt_top_of_nonneg
              (by positivity) ENNReal.ofReal_ne_top).ne
        have hscaledTendsto := by
          simpa using
            tendsto_unitConvexApproxScale_zero.norm.mul_const M
        have hconvBoundEventually :
            ∀ᶠ n : ℕ in atTop,
              eLpNorm
                  (convexApproxSmoothing unitConvexApproxKernel u x0 r (unitConvexApproxScale n))
                  p μ ≤
                B := by
          filter_upwards [hεPos, hεHalf] with
            n hεnPos hεnHalf
          have hfactor :
              ENNReal.ofReal (((1 - unitConvexApproxScale n) ^ d)⁻¹) ^
                  (1 / p).toReal ≤
                C := by
            have hpowPos : 0 < (1 / 2 : ℝ) ^ d := by
              positivity
            exact
              ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by
                simpa using
                  one_div_le_one_div_of_le hpowPos (pow_le_pow_left₀ (by positivity) (by
                    linarith) d))) (by positivity)
          have hεnOne : unitConvexApproxScale n < 1 := by
            linarith
          calc
            eLpNorm
                (convexApproxSmoothing unitConvexApproxKernel u x0 r (unitConvexApproxScale n))
                p μ ≤
              ENNReal.ofReal (((1 - unitConvexApproxScale n) ^ d)⁻¹) ^
                  (1 / p).toReal *
                eLpNorm u p μ :=
              eLpNorm_convexApproxSmoothing_le
                hU hρ hpOne hpTop hu hball
                hr hεnPos hεnOne
            _ ≤ C * eLpNorm u p μ := by
              gcongr
            _ = B :=
              rfl
        filter_upwards
          [ENNReal.tendsto_nhds_zero.1
            (tendsto_eLpNorm_sub_zero_convexApproxSmoothing_of_memLpOn
              hU hρ hpOne hpTop hu hball hr
              tendsto_unitConvexApproxScale_zero hεPos (((tendsto_order.1 tendsto_unitConvexApproxScale_zero).2 1 zero_lt_one).mono fun _ hn => hn)) η₁ hη₁Pos, hconvBoundEventually,
            ENNReal.tendsto_nhds_zero.1
              (by
                simpa only [ENNReal.ofReal_zero] using
                  ENNReal.tendsto_ofReal hscaledTendsto) η₁ hη₁Pos, hεPos, hεHalf] with
          n hvalue hconvBound hsmall hεnPos hεnHalf
        let F :=
          fun x =>
            convexApproxSmoothing unitConvexApproxKernel u x0 r (unitConvexApproxScale n) x - u x
        let G :=
          fun x =>
            (-unitConvexApproxScale n) *
              convexApproxSmoothing unitConvexApproxKernel u x0 r (unitConvexApproxScale n) x
        have hGNorm :
            eLpNorm G p μ ≤ η₁ := by
          calc
            eLpNorm G p μ =
                ENNReal.ofReal |unitConvexApproxScale n| *
                  eLpNorm
                    (convexApproxSmoothing unitConvexApproxKernel u x0 r (unitConvexApproxScale n))
                    p μ := by
              change
                eLpNorm
                    ((-unitConvexApproxScale n) •
                      convexApproxSmoothing unitConvexApproxKernel u x0 r (unitConvexApproxScale n))
                    p μ =
                  ENNReal.ofReal |unitConvexApproxScale n| *
                    eLpNorm
                      (convexApproxSmoothing unitConvexApproxKernel u x0 r (unitConvexApproxScale n))
                      p μ
              simpa only [Real.enorm_eq_ofReal_abs, abs_neg] using
                eLpNorm_const_smul
                  (-unitConvexApproxScale n)
                  (convexApproxSmoothing unitConvexApproxKernel u x0 r (unitConvexApproxScale n))
                  p μ
            _ ≤ ENNReal.ofReal |unitConvexApproxScale n| * B := by
              gcongr
            _ = ENNReal.ofReal (|unitConvexApproxScale n| * M) := by
              rw [← hM, ← ENNReal.ofReal_mul]
              exact abs_nonneg _
            _ ≤ η₁ :=
              hsmall
        have hsum :=
          hη₁ _ _ hvalue hGNorm
        have hdecomposition :
            eLpNorm
                (fun x =>
                  (1 - unitConvexApproxScale n) *
                      convexApproxSmoothing unitConvexApproxKernel u x0 r (unitConvexApproxScale n) x -
                    u x)
                p μ =
              eLpNorm (F + G) p μ := by
          apply eLpNorm_congr_ae
          filter_upwards with x
          dsimp only [F, G, Pi.add_apply]
          ring
        calc
          eLpNorm
              (fun x =>
                (1 - unitConvexApproxScale n) *
                    convexApproxSmoothing unitConvexApproxKernel u x0 r (unitConvexApproxScale n) x -
                  u x)
              p μ =
            eLpNorm (F + G) p μ :=
              hdecomposition
          _ ≤ η :=
            hsum.le

end PDE

/-!
# Smooth density on bounded open convex domains

This file packages convex approximation as a sequence of smooth
`W1pFunction`s and records its exact convergence properties for every finite
exponent `p ≥ 1`.

The native gradient remains `Vec d`-valued. Coordinatewise convergence is
exported for compatibility, while the public gradient norm is the exact
Euclidean norm obtained through the internal Hilbert lift. Finite coordinate
sums occur only inside the convergence majorant supplied by
`PDEFoundation.Measure.FiniteVectorConvergence`.

Centering is performed against `normalizedVolumeOn U`, so convergence of
arithmetic means and centered values includes the endpoint `p = 1`.
-/

open scoped ENNReal Topology

namespace PDE

open Filter MeasureTheory

namespace W1pFunction

variable {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞}

/-- The smooth `W^{1,p}` representative obtained from the standard convex
approximation kernel and scale. -/
def convexApproxSmoothW1p
    (hU : IsOpenBoundedConvexDomain U)
    (hp : 1 ≤ p) (u : W1pFunction U p)
    (x0 : Vec d) {r : ℝ} (hr : 0 < r)
    (n : ℕ) : W1pFunction U p :=
  W1pFunction.ofContDiffOnIsOpenBoundedConvexDomain hU
    ((contDiff_convexApproxSmoothRepresentative
      (U := U)
      (ρ := unitConvexApproxKernel (d := d))
      (u := u.toFun) (p := p)
      (x0 := x0) (r := r)
      (ε := unitConvexApproxScale n)
      hU.measurableSet
      (isConvexApproxKernel_unitConvexApproxKernel
        (d := d))
      hp u.memLp hr
      (unitConvexApproxScale_pos n)).of_le (by simp))

section
variable (hU : IsOpenBoundedConvexDomain U) (hp : 1 ≤ p) (u : W1pFunction U p) (x0 : Vec d)
  {r : ℝ} (hr : 0 < r)

@[simp]
theorem convexApproxSmoothW1p_toFun
    n :
    (convexApproxSmoothW1p hU hp u x0 hr n).toFun =
      convexApproxSmoothRepresentative U
        (unitConvexApproxKernel)
        u.toFun x0 r (unitConvexApproxScale n) :=
  rfl

@[simp]
theorem convexApproxSmoothW1p_grad
    n :
    (convexApproxSmoothW1p hU hp u x0 hr n).grad =
      classicalGradient
        (convexApproxSmoothRepresentative U
          (unitConvexApproxKernel)
          u.toFun x0 r (unitConvexApproxScale n)) :=
  rfl

@[simp]
theorem convexApproxSmoothW1p_grad_apply
    n x i :
    (convexApproxSmoothW1p hU hp u x0 hr n).grad x i =
      (fderiv ℝ
        (convexApproxSmoothRepresentative U
          (unitConvexApproxKernel)
          u.toFun x0 r (unitConvexApproxScale n)) x)
        (basisVec i) := rfl

/-- Every member of the convex approximation sequence has a globally smooth
value representative. -/
theorem contDiff_convexApproxSmoothW1p_toFun
    n :
    ContDiff ℝ (⊤ : ℕ∞)
      (convexApproxSmoothW1p hU hp u x0 hr n).toFun := contDiff_convexApproxSmoothRepresentative
      hU.measurableSet
      (isConvexApproxKernel_unitConvexApproxKernel)
      hp u.memLp hr (unitConvexApproxScale_pos n)

end

section
variable (hU : IsOpenBoundedConvexDomain U) (hp : 1 ≤ p) (hpTop : p ≠ ∞) (u : W1pFunction U p)
  {x0 : Vec d} {r : ℝ} (hball : Metric.closedBall x0 r ⊆ U) (hr : 0 < r)
include hpTop hball

/-- The values of the smooth convex approximants converge in
`L^p(U)` for every finite `p ≥ 1`. -/
theorem tendsto_convexApproxSmoothW1p_toFun_eLpNorm_sub :
    Tendsto
      (fun n =>
        eLpNorm
          (fun x =>
            (convexApproxSmoothW1p hU hp u x0 hr n).toFun x -
              u.toFun x)
          p (volumeOn U))
      atTop (𝓝 0) := by
  have hRepresentative :
      Tendsto
        (fun n =>
          eLpNorm
            (fun x =>
              convexApproxSmoothRepresentative U (unitConvexApproxKernel (d := d)) u.toFun
                  x0 r (unitConvexApproxScale n) x -
                u.toFun x)
            p (volumeOn U))
        atTop (𝓝 0) := by
    refine (tendsto_eLpNorm_sub_zero_convexApproxSmoothing_of_memLpOn
      hU
      (isConvexApproxKernel_unitConvexApproxKernel)
      hp hpTop u.memLp hball hr
      tendsto_unitConvexApproxScale_zero
      (Eventually.of_forall unitConvexApproxScale_pos)
      (((tendsto_order.1
        tendsto_unitConvexApproxScale_zero).2
          1 zero_lt_one).mono fun _ hn => hn)).congr' ?_
    filter_upwards [((tendsto_order.1
      tendsto_unitConvexApproxScale_zero).2
        1 zero_lt_one).mono fun _ hn => hn] with n hScale
    apply eLpNorm_congr_ae
    filter_upwards
      [ae_restrict_mem hU.measurableSet] with x hx
    rw [
      convexApproxSmoothRepresentative_eq_convexApproxSmoothing_of_mem
        (u := u.toFun) hU (isConvexApproxKernel_unitConvexApproxKernel) hx hball hr
        (unitConvexApproxScale_pos n) hScale]
  simpa using
    hRepresentative

/-- Every coordinate of the weak gradient of the smooth convex approximants
converges in `L^p(U)`. -/
theorem tendsto_convexApproxSmoothW1p_grad_coord_eLpNorm_sub i :
    Tendsto
      (fun n =>
        eLpNorm
          (fun x =>
            (convexApproxSmoothW1p hU hp u x0 hr n).grad x i -
              u.grad x i)
          p (volumeOn U))
      atTop (𝓝 0) := by
  let ρ :=
    unitConvexApproxKernel (d := d)
  have hρ := isConvexApproxKernel_unitConvexApproxKernel
        (d := d)
  have hRaw := by
    simpa [ρ, unitConvexApproxSequence] using
      tendsto_eLpNorm_sub_zero_one_sub_mul_unitConvexApproxSequence_of_memLpOn
        hU hp hpTop (u.grad_memLp i) hball hr
  have hRepresentative :
      Tendsto
        (fun n =>
          eLpNorm
            (fun x =>
              (fderiv ℝ
                (convexApproxSmoothRepresentative U ρ u.toFun
                  x0 r (unitConvexApproxScale n)) x)
                  (basisVec i) -
                u.grad x i)
            p (volumeOn U))
        atTop (𝓝 0) := by
    refine hRaw.congr' ?_
    filter_upwards [((tendsto_order.1
      tendsto_unitConvexApproxScale_zero).2
        1 zero_lt_one).mono fun _ hn => hn] with n hScale
    apply eLpNorm_congr_ae
    have hBridge := by
      let gi := fun y => u.grad y i
      let ε := unitConvexApproxScale n
      have huSmooth :
          ContDiff ℝ (⊤ : ℕ∞)
            (convexApproxSmoothRepresentative U ρ u.toFun x0 r ε) :=
        contDiff_convexApproxSmoothRepresentative
          hU.measurableSet hρ hp u.memLp hr (unitConvexApproxScale_pos n)
      have hgiSmooth :
          ContDiff ℝ (⊤ : ℕ∞)
            (convexApproxSmoothRepresentative U ρ gi x0 r ε) :=
        contDiff_convexApproxSmoothRepresentative
          hU.measurableSet hρ hp (u.grad_memLp i) hr (unitConvexApproxScale_pos n)
      have hSmoothedContinuous :
          Continuous
            (fun x =>
              (1 - ε) *
                convexApproxSmoothRepresentative U ρ gi x0 r ε x) := by
        simpa only using!
          continuous_const.mul hgiSmooth.continuous
      exact
        HasWeakPartialDerivOn.ae_eq
          hU.isOpen (((huSmooth.continuous_fderiv (by simp)).clm_apply
            continuous_const).continuousOn.locallyIntegrableOn
            hU.measurableSet) (hSmoothedContinuous.continuousOn.locallyIntegrableOn
            hU.measurableSet)
          (HasWeakPartialDerivOn.of_contDiff
            (huSmooth.of_le (by simp))) (HasWeakPartialDerivOn.convexApproxSmoothRepresentative hU (MeasureTheory.locallyIntegrableOn_of_locallyIntegrable_restrict
              (u.memLp.locallyIntegrable hp)) (MeasureTheory.locallyIntegrableOn_of_locallyIntegrable_restrict
              ((u.grad_memLp i).locallyIntegrable hp)) (u.hasWeakPartialDerivOn i) hρ
            hball hr (unitConvexApproxScale_pos n) hScale)
    filter_upwards
      [hBridge, ae_restrict_mem hU.measurableSet] with
      x hxBridge hxU
    rw [hxBridge]
    rw [
      convexApproxSmoothRepresentative_eq_convexApproxSmoothing_of_mem
        (u := fun y => u.grad y i)
        hU hρ hxU hball hr
        (unitConvexApproxScale_pos n) hScale]
  simpa using
    hRepresentative

end

end W1pFunction

end PDE
