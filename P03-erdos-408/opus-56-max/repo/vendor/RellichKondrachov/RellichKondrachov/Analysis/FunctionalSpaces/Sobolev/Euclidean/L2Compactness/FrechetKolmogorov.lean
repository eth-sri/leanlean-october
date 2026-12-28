/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/

module

public import RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.L2Compactness.Approximation
public import RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.L2Compactness.Transfer
public import Mathlib.Topology.UniformSpace.Cauchy

@[expose] public section

namespace RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.L2Compactness

open MeasureTheory Set

open scoped ENNReal

noncomputable section

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Borel σ-algebra on the model space `E`. -/
local instance instMeasurableSpaceEL2CompactnessFrechetKolmogorov : MeasurableSpace E := borel E

local instance instBorelSpaceEL2CompactnessFrechetKolmogorov : BorelSpace E := ⟨rfl⟩

variable {K : Set E} {ψ : E → ℝ}

theorem isCompact_closure_extendByZeroL2_image_of_forall_exists_translationIntegral_small
    (hK : IsCompact K) (hKm : MeasurableSet K) {R : ℝ} (hR : 0 ≤ R)
    {A : Set (MeasureTheory.Lp ℝ (2 : ℝ≥0∞) (volume.restrict K))}
    (hA : A ⊆ Metric.closedBall (0 : MeasureTheory.Lp ℝ (2 : ℝ≥0∞) (volume.restrict K)) R)
    (hApprox :
      ∀ ε : ℝ, 0 < ε →
        ∃ ψ : E → ℝ, Continuous ψ ∧ HasCompactSupport ψ ∧ (∀ x, 0 ≤ ψ x) ∧
          ∫ x, ψ x ∂(volume : Measure E) = 1 ∧
          ∀ u ∈ A,
            ∫ t,
                ‖(translateL2 (μ := (volume : Measure E)) (-t))
                      (extendByZeroL2 (E := E) (K := K) hKm u)
                    - extendByZeroL2 (E := E) (K := K) hKm u‖ ^ 2
              ∂kernelMeasure (E := E) ψ ≤ (ε / 2) ^ 2) :
    IsCompact (closure (extendByZeroL2 (E := E) (K := K) hKm '' A)) := ((show TotallyBounded (extendByZeroL2 (E := E) (K := K) hKm '' A) by
        classical
        -- Use the finite `ε`-net characterization of total boundedness.
        refine (Metric.totallyBounded_iff).2 ?_
        intro ε hε
        have hε2 : 0 < ε / 2 := by linarith
        rcases hApprox ε hε with ⟨ψ, hψc, hψcs, hψ0, hψint, htrans⟩
        let B : Set (E →₂[volume] ℝ) :=
          smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs '' Metric.closedBall 0 R
        rcases Metric.finite_approx_of_totallyBounded ((totallyBounded_closure).1 (show IsCompact (closure (smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs '' Metric.closedBall (0 : _) R)) by
            classical
            let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
            let s : Set E := Kψ (K := K) (ψ := ψ)
            let μs : Measure E := volume.restrict s
            have : Fact (volume s < ⊤) := ⟨(isCompact_Kψ (K := K) (ψ := ψ) hK hψcs).measure_lt_top (μ := volume)⟩
            have : IsFiniteMeasure μs := by
              infer_instance
            let mS : ℝ := MeasureTheory.measureUnivNNReal μs ^ (2 : ℝ≥0∞).toReal⁻¹
            let U : Set (MeasureTheory.Lp ℝ 2 (volume.restrict K)) :=
              Metric.closedBall 0 R
            let A :
                Set (BoundedContinuousFunction (↥(Kψ (K := K) (ψ := ψ))) ℝ) :=
              smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs '' U
            let B : Set (E →₂[volume] ℝ) :=
              smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs '' U
            have hdist_smoothL2_le :=
              show ∀ u v : MeasureTheory.Lp ℝ (2 : ℝ≥0∞) (volume.restrict K), dist (smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs u) (smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs v) ≤ MeasureTheory.measureUnivNNReal ((volume : Measure E).restrict (Kψ (K := K) (ψ := ψ))) ^ (2 : ℝ≥0∞).toReal⁻¹ * dist (smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs u) (smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs v) by
                  classical
                  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
                  let s : Set E := Kψ (K := K) (ψ := ψ)
                  have hs_compact := isCompact_Kψ (K := K) (ψ := ψ) hK hψcs
                  have hs := hs_compact.measurableSet
                  let μs : Measure E := volume.restrict s
                  have : Fact (volume s < ⊤) := ⟨hs_compact.measure_lt_top (μ := volume)⟩
                  have : IsFiniteMeasure μs := by
                    infer_instance
                  let mS : ℝ := MeasureTheory.measureUnivNNReal μs ^ (2 : ℝ≥0∞).toReal⁻¹
                  intro u v
                  set Su :=
                    smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs u
                  set Sv :=
                    smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs v
                  set Bu :=
                    smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs u
                  set Bv :=
                    smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs v
                  let F : (E →₂[volume] ℝ) := Su - Sv
                  let g : E → ℝ := F
                  have hg_restrict := (MeasureTheory.Lp.memLp F).restrict s
                  let Fs : MeasureTheory.Lp ℝ 2 μs := hg_restrict.toLp g
                  -- Show `Fs` is pointwise bounded by `‖Bu - Bv‖` on `μs`.
                  have hFs_ae : (Fs =ᵐ[μs] g) := by
                    simpa [Fs, g] using
                      MeasureTheory.MemLp.coeFn_toLp (μ := μs) (p := 2) (f := g) hg_restrict
                  have hbound :
                      ∀ᵐ x ∂μs, ‖Fs x‖ ≤ ‖Bu - Bv‖ := by
                    filter_upwards
                      [MeasureTheory.ae_restrict_mem (μ := volume) hs,
                        hFs_ae, show g =ᵐ[μs] fun x => smoothFun (E := E) (K := K) ψ u x - smoothFun (E := E) (K := K) ψ v x by
                            exact MeasureTheory.ae_restrict_of_ae (μ := volume) (s := s) (by
                                have h := (show F =ᵐ[volume] Su - Sv by
                                    simpa [F, g, Su, Sv] using
                                      MeasureTheory.Lp.coeFn_sub (μ := volume) Su Sv).trans ((smoothL2_ae_eq (E := E) (K := K) (ψ := ψ) (hK := hK) (hKm := hKm) hψc hψcs u).sub (show Sv =ᵐ[volume] smoothFun (E := E) (K := K) ψ v from smoothL2_ae_eq (E := E) (K := K) (ψ := ψ) (hK := hK) (hKm := hKm) hψc hψcs v))
                                filter_upwards [h] with x hx
                                omega)] with x hx hFs hF
                    have := (show ∀ x : E, x ∈ s → ‖smoothFun (E := E) (K := K) ψ u x - smoothFun (E := E) (K := K) ψ v x‖ ≤ ‖Bu - Bv‖ by
                        intro x hx
                        let x' : ↥(Kψ (K := K) (ψ := ψ)) := ⟨x, hx⟩
                        have hBu : Bu x' = smoothFun (E := E) (K := K) ψ u x := by
                          simp [Bu, x']
                        have hBv : Bv x' = smoothFun (E := E) (K := K) ψ v x := by
                          simp [Bv, x']
                        have : ‖(Bu - Bv) x'‖ ≤ ‖Bu - Bv‖ :=
                          (Bu - Bv).norm_coe_le_norm x'
                        simpa [hBu, hBv] using this) x hx
                    -- rewrite through the AE equalities
                    simpa [hFs, hF] using this
                  have hnorm_Fs : ‖Fs‖ ≤ mS * ‖Bu - Bv‖ := by
                    have := (MeasureTheory.Lp.norm_le_of_ae_bound (μ := μs) (p := 2)
                      (f := Fs) (hC := (norm_nonneg _)) hbound)
                    omega
                  -- Relate the `L²` norm on `volume` to the restricted norm on `μs` using extension-by-zero.
                  have hF0 :
                      ∀ᵐ x ∂volume, x ∉ s → g x = 0 := by
                    filter_upwards [show g =ᵐ[volume] fun x => smoothFun (E := E) (K := K) ψ u x - smoothFun (E := E) (K := K) ψ v x by
                        simpa [g] using by
                            have h := (show F =ᵐ[volume] Su - Sv by
                                simpa [F, g, Su, Sv] using
                                  MeasureTheory.Lp.coeFn_sub (μ := volume) Su Sv).trans ((smoothL2_ae_eq (E := E) (K := K) (ψ := ψ) (hK := hK) (hKm := hKm) hψc hψcs u).sub (smoothL2_ae_eq (E := E) (K := K) (ψ := ψ) (hK := hK) (hKm := hKm) hψc hψcs v))
                            filter_upwards [h] with x hx
                            omega] with x hx
                    intro hxnot
                    have : smoothFun (E := E) (K := K) ψ u x - smoothFun (E := E) (K := K) ψ v x = 0 :=
                      (show ∀ x : E, x ∉ s → smoothFun (E := E) (K := K) ψ u x - smoothFun (E := E) (K := K) ψ v x = 0 by
                          intro x hx
                          simp [by
                              have : x ∉ Function.support (smoothFun (E := E) (K := K) ψ u) := fun hx' => hx ((show Function.support (smoothFun (E := E) (K := K) ψ u) ⊆ s by
                                  exact
                                    support_smoothFun_subset_add_tsupport (E := E) (K := K) (ψ := ψ) u) hx')
                              simpa [Function.support] using this, by
                              have : x ∉ Function.support (smoothFun (E := E) (K := K) ψ v) := fun hx' => hx ((show Function.support (smoothFun (E := E) (K := K) ψ v) ⊆ s by
                                  exact
                                    support_smoothFun_subset_add_tsupport (E := E) (K := K) (ψ := ψ) v) hx')
                              simpa [Function.support] using this]) x hxnot
                    simpa [hx] using this
                  let Fext :
                      MeasureTheory.Lp ℝ 2 volume :=
                    (MeasureTheory.Lp.extendByZeroₗᵢ (μ := volume) (E := ℝ) (p := 2)
                      (s := s) hs) Fs
                  simpa [Su, Sv, Bu, Bv, F, dist_eq_norm, mS, mul_assoc] using show ‖F‖ ≤ mS * ‖Bu - Bv‖ by
                      have hnorm_ext : ‖Fext‖ = ‖Fs‖ := by
                        simp [Fext]
                      have : ‖Fext‖ ≤ mS * ‖Bu - Bv‖ := by
                        linarith
                      simpa [show Fext = F by
                          refine MeasureTheory.Lp.ext ?_
                          simpa [g, F] using show Fext =ᵐ[volume] g from (show Fext =ᵐ[volume] s.indicator Fs by
                                simpa [Fext] using
                                  MeasureTheory.Lp.extendByZeroₗᵢ_ae_eq
                                    (μ := volume) (p := (2 : ℝ≥0∞))
                                    (s := s) hs Fs).trans ((show s.indicator Fs =ᵐ[volume] s.indicator g by
                                filter_upwards [show ∀ᵐ x ∂volume, x ∈ s → Fs x = g x by
                                    have := (MeasureTheory.ae_restrict_iff' (μ := volume) (s := s) hs).1 hFs_ae
                                    simpa [g] using this] with x hx
                                by_cases hxmem : x ∈ s
                                · simp [hxmem, hx hxmem]
                                · simp [hxmem]).trans (by
                                filter_upwards [hF0] with x hx
                                by_cases hxmem : x ∈ s
                                · simp [g, hxmem]
                                · have : g x = 0 := hx hxmem
                                  simp [g, hxmem, this]))] using this
            have hTB_B : TotallyBounded B := by
              -- Use a finite `BCF` ε-net for `A` with centers in the image, then transfer to `L²`.
              rw [Metric.totallyBounded_iff]
              intro ε hε
              by_cases hmS0 : mS = 0
              · let c : (E →₂[volume] ℝ) :=
                  smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs 0
                refine ⟨{c}, by simp, ?_⟩
                intro w hw
                rcases hw with ⟨u, huU, rfl⟩
                have hle :=
                  hdist_smoothL2_le u 0
                refine mem_iUnion.2 ?_
                refine ⟨c, mem_iUnion.2 ?_⟩
                refine ⟨by simp, ?_⟩
                -- membership in the open ball follows from `dist = 0` and `ε > 0`
                simpa [Metric.mem_ball, by
                    have hmS0' :
                        (MeasureTheory.measureUnivNNReal (volume.restrict s) : ℝ) ^
                          (2 : ℝ≥0∞).toReal⁻¹ = 0 := hmS0
                    have :
                        dist (smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs u) c ≤ 0 := by
                      simp only [s] at hmS0'
                      rw [hmS0', zero_mul] at hle
                      omega
                    exact le_antisymm this dist_nonneg] using hε
              · have hmSpos : 0 < mS := by positivity
                let deltaLoss : ℝ := ε / mS
                obtain ⟨t, htAsub, htFin, htCover⟩ :=
                  exists_finite_cover_balls_of_isCompact_closure (s := A) (ε := deltaLoss) (smoothBCF_image_closedBall_isCompact (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs (R := R) hR) (div_pos hε hmSpos)
                let tFin : Finset (BoundedContinuousFunction (↥(Kψ (K := K) (ψ := ψ))) ℝ) :=
                  htFin.toFinset
                have htFin_mem :
                    ∀ {f : BoundedContinuousFunction (↥(Kψ (K := K) (ψ := ψ))) ℝ}, f ∈ tFin ↔ f ∈ t := by
                  intro f
                  simp [tFin, htFin.mem_toFinset (a := f)]
                let ι : Type _ := { f // f ∈ tFin }
                choose uOf huOfU huOfEq using show ∀ f : ι, ∃ u : MeasureTheory.Lp ℝ (2 : ℝ≥0∞) (volume.restrict K), u ∈ U ∧ smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs u = f.1 by
                    intro f
                    rcases htAsub ((htFin_mem ).1 f.2) with ⟨u, huU, huEq⟩
                    exact ⟨u, huU, huEq⟩
                let tL2 : Set (E →₂[volume] ℝ) :=
                  Set.range fun f => smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs (uOf f)
                refine ⟨tL2, Set.finite_range _, ?_⟩
                intro w hw
                rcases hw with ⟨u, huU, rfl⟩
                have  := htCover (by exact ⟨u, huU, rfl⟩)
                rcases mem_iUnion.1 this with ⟨f, hf⟩
                rcases mem_iUnion.1 hf with ⟨hf_t, hf_ball⟩
                let f' : ι := ⟨f, (htFin_mem ).2 hf_t⟩
                refine mem_iUnion.2 ?_
                refine ⟨smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs (uOf f'), ?_⟩
                refine mem_iUnion.2 ?_
                refine ⟨?_, show dist (smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs u) (smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs (uOf f')) < ε by
                    have hdist' :
                        dist (smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs u)
                            (smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs (uOf f')) < deltaLoss := by
                      simpa [by simpa [f'] using huOfEq f'] using hf_ball
                    have : mS * dist (smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs u)
                            (smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs (uOf f')) < ε := by
                      have : mS * dist (smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs u)
                              (smoothBCF (E := E) (K := K) (ψ := ψ) hK hKm hψc hψcs (uOf f')) < mS * deltaLoss := by
                        gcongr
                      have hmul : mS * deltaLoss = ε := by
                        calc
                          _ = _ := by ring
                          _ = _ := (mul_div_assoc mS ε mS).symm
                          _ = ε := by simpa using mul_div_cancel_left₀ ε (ne_of_gt hmSpos)
                      linarith
                    linarith [hdist_smoothL2_le u (uOf f')]⟩
                -- show the chosen center lies in `tL2`
                exact ⟨f', rfl⟩
            -- Compactness follows from total boundedness + completeness of `L²`.
            simpa [B, U] using isCompact_iff_totallyBounded_isComplete.2 ⟨hTB_B.closure, isClosed_closure.isComplete⟩).totallyBounded) (ε / 2) hε2 with ⟨t, htB, htfin, hBcover⟩
        refine ⟨t, htfin, ?_⟩
        intro x hx
        rcases hx with ⟨u, huA, rfl⟩
        rcases Set.mem_iUnion.1 (hBcover ⟨u, hA huA, rfl⟩) with ⟨y, hy⟩
        rcases Set.mem_iUnion.1 hy with ⟨hyT, hyBall⟩
        have hyDist : dist (smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs u) y < ε / 2 := by
          simpa [Metric.ball, Set.mem_ofPred_eq] using hyBall
        have hdist_smooth_ext :
            dist (extendByZeroL2 (E := E) (K := K) hKm u)
                (smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs u) ≤ ε / 2 := by
          simpa [dist_comm] using show dist (smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs u) (extendByZeroL2 (E := E) (K := K) hKm u) ≤ ε / 2 by simpa [dist_eq_norm] using (by
              have hsq :
                  ‖smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs u
                        - extendByZeroL2 (E := E) (K := K) hKm u‖ ^ 2 ≤ (ε / 2) ^ 2 := by
                refine le_trans ?_ (htrans u huA)
                simpa using
                  norm_sq_smoothL2_sub_extendByZeroL2_le_integral_norm_sq_translateL2_sub_extendByZeroL2
                    (E := E) (K := K) (ψ := ψ) (hK := hK) (hKm := hKm) hψc hψcs hψ0 hψint u
              nlinarith)
        exact Set.mem_iUnion.2 ⟨y, Set.mem_iUnion.2 ⟨hyT, by
            simpa [Metric.ball, Set.mem_ofPred_eq] using by
                linarith [dist_triangle (extendByZeroL2 (E := E) (K := K) hKm u) (smoothL2 (E := E) (K := K) ψ hK hKm hψc hψcs u) y]⟩⟩).closure).isCompact_of_isClosed isClosed_closure
