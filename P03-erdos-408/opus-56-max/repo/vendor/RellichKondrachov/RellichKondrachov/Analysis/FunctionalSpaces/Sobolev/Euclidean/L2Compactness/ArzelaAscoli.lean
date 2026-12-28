/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/

module

public import RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.L2Compactness.Compactness
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

namespace RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.L2Compactness

open MeasureTheory Set

open scoped ENNReal

noncomputable section

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Borel σ-algebra on the model space `E`. -/
local instance instMeasurableSpaceEL2CompactnessArzelaAscoli : MeasurableSpace E := borel E

local instance instBorelSpaceEL2CompactnessArzelaAscoli : BorelSpace E := ⟨rfl⟩

local instance instOpensMeasurableSpaceEL2CompactnessArzelaAscoli : OpensMeasurableSpace E := by
  infer_instance

variable {K : Set E} {ψ : E → ℝ}

private lemma smoothFun_eq_integral_restrict (hKm : MeasurableSet K)
    (u : MeasureTheory.Lp ℝ (2 : ℝ≥0∞) (volume.restrict K)) (x : E) :
    smoothFun (E := E) (K := K) ψ u x =
      ∫ t, u t * ψ (x - t) ∂ volume.restrict K := by
  classical
  -- Unfold convolution, then restrict the integral using the indicator defining `extendByZeroFun`.
  have :
      smoothFun (E := E) (K := K) ψ u x =
        ∫ t, extendByZeroFun (E := E) (K := K) u t • ψ (x - t) ∂volume := by
    simp [smoothFun, MeasureTheory.convolution_lsmul]
  simp [this, show (fun t => extendByZeroFun (E := E) (K := K) u t * ψ (x - t)) = K.indicator (fun t => u t * ψ (x - t)) by
      funext t
      by_cases ht : t ∈ K <;> simp [extendByZeroFun, ht], MeasureTheory.integral_indicator hKm]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma isCompact_diffSet (hK : IsCompact K) (hψcs : HasCompactSupport ψ) :
    IsCompact
      ((fun p => p.1 - p.2) '' Kψ (K := K) (ψ := ψ) ×ˢ K) := by
  refine ((isCompact_Kψ (K := K) (ψ := ψ) hK hψcs).prod hK).image ?_
  fun_prop

private lemma smoothFun_image_mem_closedBall (hK : IsCompact K)
    (hKm : MeasurableSet K) (hψc : Continuous ψ) (hψcs : HasCompactSupport ψ) {R : ℝ}
    (hRpos : 0 < R) (Cψ : ℝ) (hCψ_nonneg : 0 ≤ Cψ)
    (hψ_bound : ∀ x : ↥(Kψ (K := K) (ψ := ψ)), ∀ t : E, t ∈ K → ‖ψ ((x : E) - t)‖ ≤ Cψ) :
    let mK : ℝ :=
      MeasureTheory.measureUnivNNReal (volume.restrict K) ^ (2 : ℝ≥0∞).toReal⁻¹
    ∀ (f : BoundedContinuousFunction (↥(Kψ (K := K) (ψ := ψ))) ℝ) (x : ↥(Kψ (K := K) (ψ := ψ))),
      f ∈ smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs ''
            Metric.closedBall (0 : _) R →
        f x ∈ Metric.closedBall (0 : ℝ) (R * (mK * Cψ)) := by
  intro mK
  classical
  have : Fact (volume K < ⊤) := ⟨hK.measure_lt_top (μ := volume)⟩
  have : IsFiniteMeasure (volume.restrict K) := by infer_instance
  let μ : Measure E := volume.restrict K
  intro f x hfA
  rcases hfA with ⟨u, hu_ball, rfl⟩
  have hu_norm : ‖u‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hu_ball
  -- Build the `L²(K)` kernel element.
  have hker :
      MemLp (fun t => ψ (x - t)) 2 (volume.restrict K) := by
    refine MemLp.of_bound (μ := (volume.restrict K))
      (hf := (hψc.aestronglyMeasurable.comp_measurable
        (measurable_const.sub measurable_id))) Cψ ?_
    filter_upwards
      [MeasureTheory.ae_restrict_mem
        (μ := volume) hKm] with t ht
    exact hψ_bound x t ht
  let kx : MeasureTheory.Lp ℝ 2 μ :=
    hker.toLp (fun t => ψ _)
  have hkx_norm : ‖kx‖ ≤ mK * Cψ := by
    have := (MeasureTheory.Lp.norm_le_of_ae_bound
      (μ := (volume.restrict K)) (p := 2)
      (f := kx) (hC := hCψ_nonneg) (by
        -- transport the bound through the `toLp` representative
        filter_upwards [show ∀ᵐ t ∂ volume.restrict K, ‖(fun t : E => ψ ((x : E) - t)) t‖ ≤ Cψ by
            filter_upwards [MeasureTheory.ae_restrict_mem (μ := (volume : Measure E)) hKm] with t ht
            exact hψ_bound x t ht,
          MeasureTheory.MemLp.coeFn_toLp
            (μ := (volume.restrict K)) (p := (2 : ℝ≥0∞))
            (f := fun t : E => ψ ((x : E) - t))
            hker] with t ht hrep
        simpa [kx, hrep] using ht))
    omega
  -- Express the smoothing value as an `L²` inner product, then apply Cauchy–Schwarz.
  have hsmooth' :
      smoothFun (E := E) (K := K) ψ u x =
        ∫ t, kx t * u t ∂ volume.restrict K := by
    simp [show smoothFun (E := E) (K := K) ψ u x = ∫ t, u t * kx t ∂ volume.restrict K by
        rw [smoothFun_eq_integral_restrict
             (hKm := hKm) u _]
        exact MeasureTheory.integral_congr_ae (show (fun t : E => u t * kx t) =ᵐ[volume.restrict K] fun t : E => u t * ψ ((x : E) - t) by
            filter_upwards [MeasureTheory.MemLp.coeFn_toLp
              (μ := (volume.restrict K)) (p := (2 : ℝ≥0∞))
              (f := fun t : E => ψ ((x : E) - t))
              hker] with t ht
            simp [kx, ht]).symm, mul_comm]
  have : dist (smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs u x) 0 ≤ R * (mK * Cψ) := by
    simpa [smoothBCF_apply (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs u x,
      dist_eq_norm, Real.norm_eq_abs] using by
          calc
            _
                ≤ _ := show |smoothFun (E := E) (K := K) ψ u (x : E)| ≤ ‖u‖ * ‖kx‖ by
                    simpa [show smoothFun (E := E) (K := K) ψ u (x : E) = inner ℝ u kx by omega] using
                      abs_real_inner_le_norm u kx
            _ ≤ _ := by
              gcongr
  simpa [Metric.mem_closedBall, dist_eq_norm] using this

/-- Arzelà--Ascoli: smoothing maps `L²(K)` bounded sets into a precompact set
in `BCF(K + tsupport ψ)`. -/
private lemma uniformEquicontinuous_smoothBCF_closedBall (hK : IsCompact K)
    (hKm : MeasurableSet K) (hψc : Continuous ψ) (hψcs : HasCompactSupport ψ) {R : ℝ}
    (hRpos : 0 < R) (Cψ : ℝ) (hCψ_nonneg : 0 ≤ Cψ)
    (hψ_bound : ∀ x : ↥(Kψ (K := K) (ψ := ψ)), ∀ t : E, t ∈ K → ‖ψ ((x : E) - t)‖ ≤ Cψ) :
    let A : Set (BoundedContinuousFunction (↥(Kψ (K := K) (ψ := ψ))) ℝ) :=
      smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs '' Metric.closedBall (0 : _) R
    UniformEquicontinuous ((↑) : A → ↥(Kψ (K := K) (ψ := ψ)) → ℝ) := by
  intro A
  classical
  have hR : 0 ≤ R := hRpos.le
  have : Fact ((volume : Measure E) K < ⊤) := ⟨hK.measure_lt_top (μ := (volume : Measure E))⟩
  have : IsFiniteMeasure ((volume : Measure E).restrict K) := by infer_instance
  let μ : Measure E := (volume : Measure E).restrict K
  let mK : ℝ :=
    MeasureTheory.measureUnivNNReal (volume.restrict K) ^ (2 : ℝ≥0∞).toReal⁻¹
  have hmK : 0 ≤ mK := by positivity
  let s : Set ℝ := Metric.closedBall (0 : ℝ) (R * (mK * Cψ))
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  -- Handle the zero-measure case separately (then `mK = 0` and everything is constant).
  by_cases hmK0 : mK = 0
  · refine ⟨1, by norm_num, ?_⟩
    intro x y _ f
    -- With `mK = 0`, the range bound forces all values to be `0`.
    set F : BoundedContinuousFunction (↥(Kψ (K := K) (ψ := ψ))) ℝ :=
      (f : BoundedContinuousFunction (↥(Kψ (K := K) (ψ := ψ))) ℝ) with hF
    have hzero : ∀ z, F z = 0 := by
      intro z
      exact dist_eq_zero.1 (le_antisymm (by
          have : dist (F z) 0 ≤ R * (mK * Cψ) := by simpa [s, Metric.mem_closedBall] using show F z ∈ s from (smoothFun_image_mem_closedBall (K := K) (ψ := ψ) hK hKm hψc hψcs
                    (R := R) hRpos Cψ hCψ_nonneg hψ_bound) (f := F) z f.property
          simpa [hmK0] using this) dist_nonneg)
    simpa [hzero x, hzero y] using hε
  · let ε2 : ℝ := ε / 2
    have hε2pos : 0 < ε2 := by
      positivity
    let ε' : ℝ := ε2 / (R * mK)
    have hε'pos : 0 < ε' :=
      by positivity
    have hε'lt : R * mK * ε' = ε2 := by
      dsimp [ε']
      field_simp [mul_ne_zero (ne_of_gt hRpos) hmK0, mul_assoc, mul_left_comm, mul_comm]
    -- Use uniform continuity of `ψ` to get `deltaLoss`.
    rcases (Metric.uniformContinuous_iff.1 (by
        classical
        -- `HasCompactSupport` implies `ψ = 0` outside a compact set, hence `ψ → 0` along `cocompact`.
        refine
          Continuous.uniformContinuous_of_tendsto_cocompact (f := ψ) (x := 0) hψc ?_
        -- Show `ψ → 0` along `cocompact` using the `ε`-ball characterization.
        refine Metric.tendsto_nhds.2 ?_
        intro ε hε
        refine Filter.mem_cocompact'.mpr ⟨tsupport ψ, hψcs, ?_⟩
        intro x hx
        -- If `ψ x` is `ε`-far from `0`, then `ψ x ≠ 0`, hence `x` belongs to the support and therefore
        -- to the topological support.
        have hx' : ¬ dist (ψ x) 0 < ε := by
          grind
        have : x ∈ closure (Function.support ψ) := subset_closure (by
            simpa [Function.support] using by
                intro hψ0
                have : dist (ψ x) 0 = 0 := by simp [hψ0]
                grind)
        simpa [tsupport] using this)) ε' hε'pos with ⟨deltaLoss, hδpos, hδ⟩
    refine ⟨deltaLoss, hδpos, ?_⟩
    intro x y hxy f
    -- Work with the `smoothBCF` representative of `f`.
    rcases f.property with ⟨u, hu_ball, hu_eq⟩
    have hu_norm : ‖u‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hu_ball
    -- Kernel elements at `x` and `y`.
    have hkerx :
        MemLp (fun t => ψ (x - t)) (2 : ℝ≥0∞) (volume.restrict K) := by
      refine MemLp.of_bound (μ := (volume.restrict K))
        (hf := (hψc.aestronglyMeasurable.comp_measurable
          (measurable_const.sub measurable_id))) Cψ ?_
      filter_upwards
        [MeasureTheory.ae_restrict_mem
          (μ := (volume : Measure E)) hKm] with t ht
      exact hψ_bound x t ht
    have hkery :
        MemLp (fun t => ψ (y - t)) (2 : ℝ≥0∞) (volume.restrict K) := by
      refine MemLp.of_bound (μ := (volume.restrict K))
        (hf := (hψc.aestronglyMeasurable.comp_measurable
          (measurable_const.sub measurable_id))) Cψ ?_
      filter_upwards [MeasureTheory.ae_restrict_mem (μ := (volume : Measure E)) hKm] with t ht
      exact hψ_bound y t ht
    let kx : MeasureTheory.Lp ℝ (2 : ℝ≥0∞) μ :=
      hkerx.toLp (fun t => ψ _)
    let ky : MeasureTheory.Lp ℝ (2 : ℝ≥0∞) μ :=
      hkery.toLp (fun t => ψ _)
    -- AE bound on `‖kx - ky‖` by `ε'`.
    have hkdiff : ‖kx - ky‖ ≤ mK * ε' := by
      have := (MeasureTheory.Lp.norm_le_of_ae_bound (μ := (volume.restrict K)) (p := (2 : ℝ≥0∞))
        (f := (kx - ky)) (hC := le_of_lt hε'pos) (by
            filter_upwards [MeasureTheory.ae_restrict_mem (μ := (volume : Measure E)) hKm,
              MeasureTheory.MemLp.coeFn_toLp (μ := (volume.restrict K)) (p := (2 : ℝ≥0∞))
                (f := fun t => ψ (x - t)) hkerx,
              MeasureTheory.MemLp.coeFn_toLp (μ := (volume.restrict K)) (p := (2 : ℝ≥0∞))
                (f := fun t => ψ (y - t)) hkery,
              MeasureTheory.Lp.coeFn_sub (μ := (volume.restrict K)) (p := (2 : ℝ≥0∞)) kx ky] with
              t ht hx_t hy_t hsub
            have : ‖ψ (x - t) - ψ (y - t)‖ ≤ ε' := by
              simpa [dist_eq_norm, sub_eq_add_neg] using le_of_lt (hδ   (show dist (x - t) (y - t) < deltaLoss by rwa [dist_sub_right]))
            simpa [(show (kx - ky) t = kx t - ky t by omega).symm] using show ‖kx t - ky t‖ ≤ ε' by simpa [show kx t = ψ (x - t) by omega, show ky t = ψ (y - t) by omega] using this))
      omega
    -- Bound the difference of values using Cauchy–Schwarz.
    have hle :
        dist (smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs u x)
            (smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs u y)
          ≤ R * (mK * ε') := by
      calc
        _
            ≤ _ := by
                have :
                    ‖smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs u x -
                        smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs u y‖ ≤
                      ‖u‖ * ‖kx - ky‖ := by
                  have :
                      smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs u x -
                          smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs u y =
                        inner ℝ (u : MeasureTheory.Lp ℝ (2 : ℝ≥0∞) μ) (kx - ky) := by
                    simp [show smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs u x = inner ℝ (u : MeasureTheory.Lp ℝ (2 : ℝ≥0∞) μ) kx by
                        erw [smoothBCF_apply (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs u x,
                          MeasureTheory.L2.inner_def]
                        simp [show smoothFun (E := E) (K := K) ψ u x = ∫ t, u t * kx t ∂ volume.restrict K by
                            rw [smoothFun_eq_integral_restrict
                               (K := K) (ψ := ψ) (hKm := hKm)
                              u _]
                            exact MeasureTheory.integral_congr_ae (show (fun t : E => u t * kx t) =ᵐ[volume.restrict K] fun t : E => u t * ψ ((x : E) - t) by
                                filter_upwards [MeasureTheory.MemLp.coeFn_toLp
                                  (μ := (volume.restrict K)) (p := (2 : ℝ≥0∞))
                                  (f := fun t : E => ψ ((x : E) - t))
                                  hkerx] with t ht
                                simp [kx, ht]).symm, mul_comm], show smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs u y = inner ℝ (u : MeasureTheory.Lp ℝ (2 : ℝ≥0∞) μ) ky by
                        erw [smoothBCF_apply (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs u y,
                          MeasureTheory.L2.inner_def]
                        simp [show smoothFun (E := E) (K := K) ψ u y = ∫ t, u t * ky t ∂ volume.restrict K by
                            rw [smoothFun_eq_integral_restrict
                               (K := K) (ψ := ψ) (hKm := hKm)
                              u _]
                            exact MeasureTheory.integral_congr_ae (show (fun t : E => u t * ky t) =ᵐ[volume.restrict K] fun t : E => u t * ψ ((y : E) - t) by
                                filter_upwards [MeasureTheory.MemLp.coeFn_toLp
                                  (μ := (volume.restrict K)) (p := (2 : ℝ≥0∞))
                                  (f := fun t : E => ψ ((y : E) - t))
                                  hkery] with t ht
                                simp [ky, ht]).symm, mul_comm], inner_sub_right]
                  simpa [by simpa [smoothBCF_apply (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs] using this, dist_eq_norm, Real.norm_eq_abs] using abs_real_inner_le_norm u (kx - ky)
                omega
        _ ≤ ‖u‖ * (mK * ε') := by
          gcongr
        _ ≤ R * (mK * ε') := by
          nlinarith
    have :
        dist (smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs u x)
            (smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs u y) < ε :=
      lt_of_le_of_lt (by linarith) (show ε2 < ε by simpa [ε2] using half_lt_self hε)
    simpa [by simpa using hu_eq.symm] using this

theorem smoothBCF_image_closedBall_isCompact (hK : IsCompact K) (hKm : MeasurableSet K)
    (hψc : Continuous ψ) (hψcs : HasCompactSupport ψ) {R : ℝ} (hR : 0 ≤ R) :
    IsCompact
        (closure
          (smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs '' Metric.closedBall (0 : _)
            R)) := by
  classical
  -- Radius `0`: the image is a singleton, hence compact.
  by_cases hR0 : R = 0
  · subst hR0
    simp
  · let : CompactSpace ↥(Kψ (K := K) (ψ := ψ)) :=
      isCompact_iff_compactSpace.1 (isCompact_Kψ (K := K) (ψ := ψ) hK hψcs)
    let A :
        Set (BoundedContinuousFunction (↥(Kψ (K := K) (ψ := ψ))) ℝ) :=
      smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs '' Metric.closedBall 0 R
    -- `volume.restrict K` is finite since `K` is compact.
    let : Fact (volume K < ⊤) := ⟨hK.measure_lt_top (μ := volume)⟩
    have : IsFiniteMeasure (volume.restrict K) := by
      infer_instance
    let μ : Measure E := volume.restrict K
    let mK : ℝ :=
      MeasureTheory.measureUnivNNReal (volume.restrict K) ^ (2 : ℝ≥0∞).toReal⁻¹
    obtain ⟨Cψ, hCψ_nonneg, hψ_bound⟩ :=
      show ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ↥(Kψ (K := K) (ψ := ψ)), ∀ t : E, t ∈ K → ‖ψ ((x : E) - t)‖ ≤ C by
          classical
          let diffSet : Set E :=
            (fun p => p.1 - p.2) '' Kψ (K := K) (ψ := ψ) ×ˢ K
          by_cases hne : diffSet.Nonempty
          · -- Use the extreme value theorem on the continuous function `z ↦ ‖ψ z‖`.
            rcases (show IsCompact diffSet by grind [isCompact_diffSet]).exists_isMaxOn hne hψc.norm.continuousOn with ⟨z0, hz0, hzmax⟩
            refine ⟨‖ψ z0‖, norm_nonneg _, ?_⟩
            intro x t ht
            exact (isMaxOn_iff.1 hzmax) _ (by
                refine ⟨(x, t), ?_, rfl⟩
                grind)
          · -- `diffSet = ∅`: take the trivial bound.
            refine ⟨0, le_rfl, ?_⟩
            intro x t ht
            exfalso
            have : x - t ∈ diffSet := by
              refine ⟨(x, t), ?_, rfl⟩
              grind
            exact hne ⟨x - t, this⟩
    -- A compact ball controlling all values.
    let s : Set ℝ := Metric.closedBall 0 (R * (mK * Cψ))
    simpa [A, s] using
      BoundedContinuousFunction.arzela_ascoli (α := ↥(Kψ (K := K) (ψ := ψ))) (β := ℝ)
        (s := s) (by simpa [s] using isCompact_closedBall 0 (R * (mK * Cψ))) A (fun f x hf => (show ∀ (f : BoundedContinuousFunction (↥(Kψ (K := K) (ψ := ψ))) ℝ) (x : ↥(Kψ (K := K) (ψ := ψ))), f ∈ A → f x ∈ s by
            intro f x hfA
            rcases hfA with ⟨u, hu_ball, rfl⟩
            have hu_norm : ‖u‖ ≤ R := by
              simpa [Metric.mem_closedBall, dist_eq_norm] using hu_ball
            have hker :
                MemLp (fun t : E => ψ ((x : E) - t)) (2 : ℝ≥0∞) (volume.restrict K) := by
              refine MemLp.of_bound (μ := (volume.restrict K))
                (hf := (hψc.aestronglyMeasurable.comp_measurable
                  (measurable_const.sub measurable_id))) Cψ ?_
              filter_upwards
                [MeasureTheory.ae_restrict_mem
                  (μ := volume) hKm] with t ht
              exact hψ_bound x t ht
            let kx : MeasureTheory.Lp ℝ (2 : ℝ≥0∞) μ :=
              hker.toLp (fun t => ψ _)
            have hkx_norm : ‖kx‖ ≤ mK * Cψ := by
              have := (MeasureTheory.Lp.norm_le_of_ae_bound
                (μ := (volume.restrict K)) (p := (2 : ℝ≥0∞))
                (f := kx) (hC := hCψ_nonneg) (by
                  -- transport the bound through the `toLp` representative
                  filter_upwards [show ∀ᵐ t ∂ volume.restrict K, ‖(fun t : E => ψ ((x : E) - t)) t‖ ≤ Cψ by
                      filter_upwards [MeasureTheory.ae_restrict_mem (μ := (volume : Measure E)) hKm] with t ht
                      exact hψ_bound x t ht,
                    MeasureTheory.MemLp.coeFn_toLp
                      (μ := (volume.restrict K)) (p := (2 : ℝ≥0∞))
                      (f := fun t : E => ψ ((x : E) - t))
                      hker] with t ht hrep
                  simpa [kx, hrep] using ht))
              omega
            have hsmooth :
                smoothFun (E := E) (K := K) ψ u x =
                  ∫ t, u t * kx t ∂ volume.restrict K := by
              rw [smoothFun_eq_integral_restrict
                   (hKm := hKm) u _]
              exact MeasureTheory.integral_congr_ae (show (fun t : E => u t * kx t) =ᵐ[volume.restrict K] fun t : E => u t * ψ ((x : E) - t) by
                  filter_upwards [MeasureTheory.MemLp.coeFn_toLp
                    (μ := (volume.restrict K)) (p := (2 : ℝ≥0∞))
                    (f := fun t : E => ψ ((x : E) - t))
                    hker] with t ht
                  simp [kx, ht]).symm
            have hsmooth' :
                smoothFun (E := E) (K := K) ψ u x =
                  ∫ t, kx t * u t ∂ volume.restrict K := by
              simp [hsmooth, mul_comm]
            have habs :
                |smoothFun (E := E) (K := K) ψ u (x : E)| ≤ ‖u‖ * ‖kx‖ := by
              simpa [show smoothFun (E := E) (K := K) ψ u (x : E) = inner ℝ (u : MeasureTheory.Lp ℝ (2 : ℝ≥0∞) μ) kx by omega] using
                abs_real_inner_le_norm u kx
            have : dist (smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs u x) 0 ≤ R * (mK * Cψ) := by
              simpa [smoothBCF_apply (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs u x,
                dist_eq_norm, Real.norm_eq_abs] using by
                    calc
                      |smoothFun (E := E) (K := K) ψ u (x : E)|
                          ≤ ‖u‖ * ‖kx‖ := habs
                      _ ≤ R * (mK * Cψ) := by
                        gcongr
            simpa [s, Metric.mem_closedBall, dist_eq_norm] using this) f x hf) (uniformEquicontinuous_smoothBCF_closedBall   hK hKm hψc hψcs
                   (by positivity) Cψ hCψ_nonneg hψ_bound).equicontinuous
