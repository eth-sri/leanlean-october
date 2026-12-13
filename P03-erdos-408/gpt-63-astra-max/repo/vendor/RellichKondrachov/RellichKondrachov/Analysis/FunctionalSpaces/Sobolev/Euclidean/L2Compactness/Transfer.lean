/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/

module

public import RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.L2Compactness.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# `L²` compactness criterion: transfer from `BCF` compactness to `L²` (Euclidean)

This file transfers the Arzelà–Ascoli compactness of the `BoundedContinuousFunction` packaging of
`smoothFun` on the compact set `K + tsupport ψ` to a compactness statement in `L²(volume)`.

## Main results

- `smoothL2_image_closedBall_isCompact`:
  For a compact set `K` and a continuous compactly supported kernel `ψ`, the family
  `{ smoothL2 ψ u | ‖u‖ ≤ R }` has compact closure in `L²(volume)`.

Tracking: Beads `lean-103.5.2.26.5.3.2.2.1.2`.
-/

@[expose] public noncomputable section

namespace RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.L2Compactness
open scoped ENNReal Topology Convolution Pointwise
open MeasureTheory Set

section Volume
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Borel σ-algebra on the model space `E`. -/
local instance instMeasurableSpaceEL2CompactnessTransfer : MeasurableSpace E := borel E

local instance instBorelSpaceEL2CompactnessTransfer : BorelSpace E := ⟨rfl⟩

local instance instOpensMeasurableSpaceEL2CompactnessTransfer : OpensMeasurableSpace E := by
  infer_instance

variable {K : Set E} {ψ : E → ℝ}

variable (hK : IsCompact K) (hKm : MeasurableSet K) (hψc : Continuous ψ)
  (hψcs : HasCompactSupport ψ)

private lemma dist_smoothL2_le_mul_dist_smoothBCF :
    ∀ u v : MeasureTheory.Lp ℝ (2 : ℝ≥0∞) <| volume.restrict K,
      dist (smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs u)
          (smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs v) ≤
        (MeasureTheory.measureUnivNNReal <| (volume : Measure E).restrict <| Kψ (K := K) (ψ := ψ)) ^
            ((2 : ℝ≥0∞).toReal⁻¹) *
          dist (smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs u)
              (smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs v) := by
  classical
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let s := Kψ (K := K) (ψ := ψ)
  have hs_compact := isCompact_Kψ (K := K) (ψ := ψ) hK hψcs
  have hs := hs_compact.measurableSet
  have hs_lt_top :=
    hs_compact.measure_lt_top (μ := (volume : Measure E))
  let μs := (volume : Measure E).restrict s
  have : Fact ((volume : Measure E) s < (⊤ : ℝ≥0∞)) := ⟨hs_lt_top⟩
  have : IsFiniteMeasure μs := by
    infer_instance
  let mS : ℝ := (MeasureTheory.measureUnivNNReal μs) ^ ((2 : ℝ≥0∞).toReal⁻¹)
  intro u v
  set Su :=
    smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs u
  set Sv :=
    smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs v
  set Bu :=
    smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs u
  set Bv :=
    smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs v
  have hBuBv : 0 ≤ ‖Bu - Bv‖ := norm_nonneg _
  -- Work on `F := Su - Sv` and restrict to the finite-measure set `s`.
  let F := Su - Sv
  let g := (F : E → ℝ)
  have hg_restrict := (MeasureTheory.Lp.memLp F).restrict s
  let Fs := hg_restrict.toLp g
  -- Show `Fs` is pointwise bounded by `‖Bu - Bv‖` on `μs`.
  have hF_ae :
      (g =ᵐ[μs] fun x : E =>
        smoothFun (E := E) (K := K) ψ u x -
          smoothFun (E := E) (K := K) ψ v x) := by
    have hsub :
        (F : E → ℝ) =ᵐ[(volume : Measure E)] (Su : E → ℝ) - (Sv : E → ℝ) := by
      simpa [F, g, Su, Sv] using
        (MeasureTheory.Lp.coeFn_sub (μ := (volume : Measure E)) Su Sv)
    have hu :=
      smoothL2_ae_eq (E := E) (K := K) (ψ := ψ) (hK := hK) (hKm := hKm) hψc hψcs u
    have hv :=
      smoothL2_ae_eq (E := E) (K := K) (ψ := ψ) (hK := hK) (hKm := hKm) hψc hψcs v
    exact MeasureTheory.ae_restrict_of_ae (μ := (volume : Measure E)) (s := s) <| by
      have h := hsub.trans <| hu.sub hv
      filter_upwards [h] with x hx
      simpa [Pi.sub_apply] using hx
  have hFs_ae : ((Fs : E → ℝ) =ᵐ[μs] g) := by
    simpa [Fs, g] using
      (MeasureTheory.MemLp.coeFn_toLp (μ := μs) (p := (2 : ℝ≥0∞)) (f := g) hg_restrict)
  have hbound :
      ∀ᵐ x ∂μs, ‖Fs x‖ ≤ ‖Bu - Bv‖ := by
    have hpoint :
        ∀ x : E, x ∈ s → ‖smoothFun (E := E) (K := K) ψ u x - smoothFun (E := E) (K := K) ψ v x‖ ≤
          ‖Bu - Bv‖ := by
      intro x hx
      let x' : ↥(Kψ (K := K) (ψ := ψ)) := ⟨x, hx⟩
      have hBu : Bu x' = smoothFun (E := E) (K := K) ψ u x := by
        simp [Bu, x']
      have hBv : Bv x' = smoothFun (E := E) (K := K) ψ v x := by
        simp [Bv, x']
      simpa [hBu, hBv] using ((Bu - Bv).norm_coe_le_norm x')
    filter_upwards
      [MeasureTheory.ae_restrict_mem (μ := (volume : Measure E)) hs,
        hFs_ae, hF_ae] with x hx hFs hF
    -- rewrite through the AE equalities
    simpa [hFs, hF] using (hpoint x hx)
  have hnorm_Fs : ‖Fs‖ ≤ mS * ‖Bu - Bv‖ := by
    simpa [mS] using (MeasureTheory.Lp.norm_le_of_ae_bound (μ := μs) (p := (2 : ℝ≥0∞))
      (f := Fs) (hC := hBuBv) hbound)
  -- Relate the `L²` norm on `volume` to the restricted norm on `μs` using extension-by-zero.
  have hsupport :
      ∀ x : E, x ∉ s →
        smoothFun (E := E) (K := K) ψ u x -
          smoothFun (E := E) (K := K) ψ v x = 0 := by
    intro x hx
    have hu_supp : Function.support (smoothFun (E := E) (K := K) ψ u) ⊆ s := (support_smoothFun_subset_add_tsupport (E := E) (K := K) (ψ := ψ) u)
    have hv_supp : Function.support (smoothFun (E := E) (K := K) ψ v) ⊆ s := (support_smoothFun_subset_add_tsupport (E := E) (K := K) (ψ := ψ) v)
    have hu0 : smoothFun (E := E) (K := K) ψ u x = 0 := by
      simpa [Function.support] using (fun hx' => hx <| hu_supp hx')
    have hv0 : smoothFun (E := E) (K := K) ψ v x = 0 := by
      simpa [Function.support] using (fun hx' => hx <| hv_supp hx')
    simp [hu0, hv0]
  have hF0 :
      ∀ᵐ x ∂(volume : Measure E), x ∉ s → g x = 0 := by
    have hF_ae_full :
        (g =ᵐ[(volume : Measure E)]
          fun x : E =>
            smoothFun (E := E) (K := K) ψ u x -
              smoothFun (E := E) (K := K) ψ v x) := by
      have hsub :
          (F : E → ℝ) =ᵐ[(volume : Measure E)] (Su : E → ℝ) - (Sv : E → ℝ) := by
        simpa [F, g, Su, Sv] using
          (MeasureTheory.Lp.coeFn_sub (μ := (volume : Measure E)) Su Sv)
      have hu :=
        smoothL2_ae_eq (E := E) (K := K) (ψ := ψ) (hK := hK) (hKm := hKm) hψc hψcs u
      have hF :
          (F : E → ℝ) =ᵐ[(volume : Measure E)]
            fun x : E =>
              smoothFun (E := E) (K := K) ψ u x - smoothFun (E := E) (K := K) ψ v x := by
        have h := hsub.trans <| hu.sub <| smoothL2_ae_eq (E := E) (K := K) (ψ := ψ) (hK := hK) (hKm := hKm) hψc hψcs v
        filter_upwards [h] with x hx
        simpa [Pi.sub_apply] using hx
      simpa [g] using hF
    filter_upwards [hF_ae_full] with x hx
    intro hxnot
    simpa [hx] using (hsupport x hxnot)
  have hF_ind :
      (s.indicator g =ᵐ[(volume : Measure E)] g) := by
    filter_upwards [hF0] with x hx
    by_cases hxmem : x ∈ s
    · simp [g, hxmem]
    · simp [*]
  -- Conclude `‖F‖ = ‖Fs‖` using `extendByZeroₗᵢ` and the indicator identity.
  let Fext :=
    (MeasureTheory.Lp.extendByZeroₗᵢ (μ := (volume : Measure E)) (E := ℝ) (p := (2 : ℝ≥0∞))
      (s := s) hs) Fs
  have hFext_ae :
      ((Fext : MeasureTheory.Lp ℝ (2 : ℝ≥0∞) (volume : Measure E)) :
          E → ℝ) =ᵐ[(volume : Measure E)]
        s.indicator (Fs : E → ℝ) := by
    simpa [Fext] using
      (MeasureTheory.Lp.extendByZeroₗᵢ_ae_eq
        (μ := (volume : Measure E)) (p := (2 : ℝ≥0∞))
        (s := s) hs Fs)
  have hFs_on :
      ∀ᵐ x ∂(volume : Measure E), x ∈ s → (Fs : E → ℝ) x = g x := by
    -- rewrite the AE equality `Fs = g` on the restricted measure as an implication on `volume`
    simpa [g] using ((MeasureTheory.ae_restrict_iff' (μ := (volume : Measure E)) (s := s) hs).1 hFs_ae)
  have hindicator :
      (s.indicator (Fs : E → ℝ) =ᵐ[(volume : Measure E)] s.indicator g) := by
    filter_upwards [hFs_on] with x hx
    by_cases hxmem : x ∈ s
    · simp [hxmem, hx hxmem]
    · simp [hxmem]
  have hFext_ae' := hFext_ae.trans <| hindicator.trans hF_ind
  have hnorm_F : ‖F‖ ≤ mS * ‖Bu - Bv‖ := by
    -- use `‖F‖ = ‖Fs‖` via the isometry.
    -- `Fext = F` and `Fs` is bounded.
    have : ‖Fext‖ ≤ mS * ‖Bu - Bv‖ := by
      simpa [show ‖Fext‖ = ‖Fs‖ by
        simp [Fext]] using hnorm_Fs
    simpa [show Fext = F by
      refine MeasureTheory.Lp.ext ?_
      simpa [g, F] using hFext_ae'] using this
  -- Convert to the `dist` statement.
  simpa [Su, Sv, Bu, Bv, F, dist_eq_norm, mS, mul_assoc] using hnorm_F

theorem smoothL2_image_closedBall_isCompact {R : ℝ} (hR : 0 ≤ R) :
    IsCompact
        <| closure
          (smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs '' Metric.closedBall (0 : _) R) := by
  classical
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let s := Kψ (K := K) (ψ := ψ)
  have hs_compact := isCompact_Kψ (K := K) (ψ := ψ) hK hψcs
  have hs_lt_top :=
    hs_compact.measure_lt_top (μ := (volume : Measure E))
  let μs := (volume : Measure E).restrict s
  have : Fact ((volume : Measure E) s < (⊤ : ℝ≥0∞)) := ⟨hs_lt_top⟩
  have : IsFiniteMeasure μs := by
    infer_instance
  let mS : ℝ := MeasureTheory.measureUnivNNReal μs ^ ((2 : ℝ≥0∞).toReal⁻¹)
  have hmS : 0 ≤ mS := by
    exact Real.rpow_nonneg (by simp) _
  let U : Set <| MeasureTheory.Lp ℝ (2 : ℝ≥0∞) <| volume.restrict K :=
    Metric.closedBall (0 : _) R
  let A :=
    smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs '' U
  let B :=
    smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs '' U
  have hA_compact :=
    smoothBCF_image_closedBall_isCompact (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs (R := R) hR
  have hdist_smoothL2_le :=
    dist_smoothL2_le_mul_dist_smoothBCF (K := K) (ψ := ψ) hK hKm hψc hψcs
  have hTB_B : TotallyBounded B := by
    -- Use a finite `BCF` ε-net for `A` with centers in the image, then transfer to `L²`.
    rw [Metric.totallyBounded_iff]
    intro ε hε
    by_cases hmS0 : mS = 0
    · let c :=
        smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs (0 : _)
      refine ⟨{c}, by simp, ?_⟩
      intro w hw
      rcases hw with ⟨u, huU, rfl⟩
      have hdist0 :
          dist (smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs u)
              c = 0 := by
        have hmS0' :
            (MeasureTheory.measureUnivNNReal <| (volume : Measure E).restrict s : ℝ) ^
              ((2 : ℝ≥0∞).toReal⁻¹) = 0 := hmS0
        have :
            dist (smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs u) c ≤ 0 := by
          have hle' := hdist_smoothL2_le u (0 : MeasureTheory.Lp ℝ (2 : ℝ≥0∞) (volume.restrict K))
          simp only [s] at hmS0'
          rw [hmS0', zero_mul] at hle'
          simpa [c] using hle'
        exact le_antisymm this dist_nonneg
      refine mem_iUnion.2 ?_
      refine ⟨c, mem_iUnion.2 ?_⟩
      simp [*]
    · have hmSpos := lt_of_le_of_ne hmS <| Ne.symm hmS0
      let deltaLoss := ε / mS
      obtain ⟨t, htAsub, htFin, htCover⟩ :=
        exists_finite_cover_balls_of_isCompact_closure (s := A) (ε := deltaLoss) hA_compact <| div_pos hε hmSpos
      let tFin :=
        htFin.toFinset
      have htFin_mem :
          ∀ {f : BoundedContinuousFunction (↥(Kψ (K := K) (ψ := ψ))) ℝ}, f ∈ tFin ↔ f ∈ t := by
        intro f
        simp [tFin, htFin.mem_toFinset (a := f)]
      let ι := { f // f ∈ tFin }
      have hrep :
          ∀ f : ι,
            ∃ u : MeasureTheory.Lp ℝ (2 : ℝ≥0∞) (volume.restrict K),
              u ∈ U ∧
                smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs u = f.1 := by
        intro f
        have hfA : f.1 ∈ A := htAsub <| htFin_mem (f := f.1) |>.1 f.2
        rcases hfA with ⟨u, huU, huEq⟩
        exact ⟨u, huU, huEq⟩
      choose uOf huOfU huOfEq using hrep
      let tL2 :=
        Set.range fun f : ι => smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs <| uOf f
      refine ⟨tL2, (Set.finite_range _), ?_⟩
      intro w hw
      rcases hw with ⟨u, huU, rfl⟩
      have :=
        htCover <| by
          exact ⟨u, huU, rfl⟩
      rcases mem_iUnion.1 this with ⟨f, hf⟩
      rcases mem_iUnion.1 hf with ⟨hf_t, hf_ball⟩
      let f' : ι := ⟨f, (htFin_mem (f := f) |>.2 hf_t)⟩
      have hf_ball' := hf_ball
      have hdist :
          dist (smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs u)
              (smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs <| uOf f') < ε := by
        have hle := hdist_smoothL2_le u <| uOf f'
        have hf_eq :
            smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs (uOf f') = f := by
          simpa [f'] using huOfEq f'
        have : mS * dist (smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs u)
                (smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs <| uOf f') < ε := by
          have : mS * dist (smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs u)
                  (smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs <| uOf f') < mS * deltaLoss := mul_lt_mul_of_pos_left (by
              simpa [hf_eq] using hf_ball') hmSpos
          have hmul : mS * deltaLoss = ε := by
            have hmS_ne : mS ≠ 0 := ne_of_gt hmSpos
            exact Eq.trans
              rfl
              <| Eq.trans (mul_div_assoc mS ε mS).symm (mul_div_cancel_left₀ ε hmS_ne)
          simpa [hmul] using this
        exact lt_of_le_of_lt hle this
      refine mem_iUnion.2 ?_
      refine ⟨smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs <| uOf f', ?_⟩
      refine mem_iUnion.2 ?_
      refine ⟨?_, hdist⟩
      -- show the chosen center lies in `tL2`
      exact ⟨f', rfl⟩
  -- Compactness follows from total boundedness + completeness of `L²`.
  have hcompact_closure :=
    isCompact_iff_totallyBounded_isComplete.2 ⟨hTB_B.closure, isClosed_closure.isComplete⟩
  exact hcompact_closure

end Volume

end RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.L2Compactness
