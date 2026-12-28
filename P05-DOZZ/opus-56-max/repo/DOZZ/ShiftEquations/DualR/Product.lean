module

public import DOZZ.ShiftEquations.DualR.SwitchPoint
import DOZZ.Correlations.Analytic.StructureConstantHolomorphic
import DOZZ.ShiftEquations.Strip.Representative
import DOZZ.Brownian.Reflection.RtheorIdentification
public import DOZZ.ShiftEquations.DualR.DualL
public import DOZZ.ShiftEquations.DualR.SegFactors
public import DOZZ.ShiftEquations.DualR.Segment
public import DOZZ.ShiftEquations.DualR.ShiftGood
public import DOZZ.ShiftEquations.Gluing.BandLine
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.DualCrossingL
public import DOZZ.ShiftEquations.DualR.ReflectedShiftFull
public import DOZZ.ShiftEquations.Strip.CoulombBounds
public import DOZZ.GMC.SharpMoments.CoulombCutoffDefs
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.ShiftEquations.Strip.SmallPower
public import DOZZ.GMC.SharpMoments.SeibergMoment
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import DOZZ.GMC.SharpMoments.CutoffConvergence
public import DOZZ.Correlations.Symmetry.ReflectionMomentSwap
public import DOZZ.Correlations.Tails.WilliamsAuxiliaryLaw
public import DOZZ.GMC.Moments.WeightedCutoffSubunit
public import DOZZ.GMC.SharpMoments.ArbitraryCenter
public import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency
public import DOZZ.ShiftEquations.Strip.OriginLimit
public import DOZZ.ShiftEquations.DualR.Limits
import DOZZ.ShiftEquations.Residual.Calibration
import DOZZ.ShiftEquations.Shift.Reflection

@[expose] public section

open MeasureTheory Filter Topology Set ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ}
  {γ μ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {hR : ℝ} (hhR : 0 < hR) (hμ : 0 < μ) (ε : ℝ) {R : ℂ → ℂ}
  (hRm : MeromorphicOn R (horizontalStrip hR)) (hX : IsEquatorGFF P X)
  {BR : ℝ → Ω → BrownianPath × BrownianPath} {ZR : Ω → Measure ℝ} (hM : IsGMCOf P X γ M)
  (hBR : ∀ α : ℝ, γ / 2 < α → α < Q γ → IsReflectionData P γ α (BR α) ZR)
  (hRv : ∀ α : ℝ, γ / 2 < α → α < Q γ → R (α : ℂ) = (reflectionR P γ μ α (BR α) ZR : ℂ))

include hγ hγ2 hhR hμ hRm hX hM hBR hRv

/-- **Segment continuation of the shifted second dual seed.** -/
theorem starG_segment (hSeed : ∀ α ε α' , α < Q γ → ε < Q γ → α' < Q γ → 2 * Q γ + 2 / γ < α + ε + α' →
      ∃ Bε Bα , ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧ IsReflectionData P γ ε Bε Z ∧
          IsReflectionData P γ α Bα Z ∧
          reflectionR P γ μ ε Bε Z * structureConstant P M γ μ (2 * Q γ - ε - 2 / γ) α α' =
            dualCrossingL γ ε α α' * reflectionR P γ μ α Bα Z *
              structureConstant P M γ μ ε (2 * Q γ - α - 2 / γ) α') (hShiftGluing : ∀ η ,  0 < η ∧ Q γ - 2 * η > γ  → ∀ α₂ α₃ ,
       Q γ - η < α₂ ∧ α₂ < Q γ  →  Q γ - η < α₃ ∧ α₃ < Q γ  →
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α , γ / 2 < α → α < Q γ → IsReflectionData P γ α (B α) Z) ∧
            ∃ h , 0 < h ∧ ∃ C R ,
              MeromorphicOn C {z | |z.im| < h} ∧
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α , 2 * η < α → α < Q γ →
                C (α : ℂ) = (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
              (∀ α , γ / 2 < α → α < Q γ →
                R (α : ℂ) = (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              (∀ᶠ z in codiscrete ℂ, C z = R z * C (2 * Q γ - z)) ∧
               ∀ᶠ z in codiscrete ℂ,
                R (z + γ / 2) * C (2 * Q γ - z - γ / 2) =
                  -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ *
                    C (z - γ / 2) ) {es as a's ef af a'f : ℝ} (hS1 : ExtendedSeiberg3 γ (2 * Q γ - es - 2 / γ) as a's) (hS2 : ExtendedSeiberg3 γ es (2 * Q γ - as - 2 / γ) a's) (hS3 : ExtendedSeiberg3 γ (2 * Q γ - es - 2 / γ - γ) as a's) (hRes : AnalyticAt ℂ R es) (hRas : AnalyticAt ℂ R as) (hsS1 : AnalyticAt ℂ Complex.Gamma (sExp γ (2 * Q γ - es - 2 / γ) as a's)) (hsS2 : AnalyticAt ℂ Complex.Gamma (sExp γ es (2 * Q γ - as - 2 / γ) a's)) (hsS3 : AnalyticAt ℂ Complex.Gamma (sExp γ (2 * Q γ - es - 2 / γ - γ) as a's)) (hgS1 : AnalyticAt ℂ Complex.Gamma (dualArg₁ γ es)) (hgS2 : AnalyticAt ℂ Complex.Gamma (dualArg₂ γ as)) (hgS3 : AnalyticAt ℂ Complex.Gamma (1 - dualArg₃ γ es as a's)) (hgS4 : AnalyticAt ℂ Complex.Gamma (1 - dualArg₄ γ es as a's)) (hAS : ShiftCoeffGood γ ((2 * Q γ - es - 2 / γ : ℝ) - γ / 2) as a's) (hP1 : ExtendedSeiberg3 γ (2 * Q γ - ef - 2 / γ - γ) af a'f) (hP2 : ExtendedSeiberg3 γ ef (2 * Q γ - af - 2 / γ) a'f) (hRef : AnalyticAt ℂ R ef) (hRaf : AnalyticAt ℂ R af) (hsP1 : AnalyticAt ℂ Complex.Gamma (sExp γ (2 * Q γ - ef - 2 / γ - γ) af a'f)) (hsP2 : AnalyticAt ℂ Complex.Gamma (sExp γ ef (2 * Q γ - af - 2 / γ) a'f)) (hgP1 : AnalyticAt ℂ Complex.Gamma (dualArg₁ γ ef)) (hgP2 : AnalyticAt ℂ Complex.Gamma (dualArg₂ γ af)) (hgP3 : AnalyticAt ℂ Complex.Gamma (1 - dualArg₃ γ ef af a'f)) (hgP4 : AnalyticAt ℂ Complex.Gamma (1 - dualArg₄ γ ef af a'f)) (hAP : ShiftCoeffGood γ ((2 * Q γ - ef - 2 / γ : ℝ) - γ / 2) af a'f) :
    R ef * (-(1 / (Real.pi * μ)) *
        shiftCoeffA γ (γ / 2) ((2 * Q γ - ef - 2 / γ : ℝ) - γ / 2) af a'f *
           structureConstant P M γ μ (2 * Q γ - ef - 2 / γ - γ) af a'f ) =
      dualLC γ ef af a'f * R af *  structureConstant P M γ μ ef (2 * Q γ - af - 2 / γ) a'f  := by
  obtain ⟨V₃, hV₃, hV₃mem, f₃, hf₃, hf₃eq⟩ :=
    unitVolumeStructureConstant_holomorphic_near_extended_domain hX hγ hγ2 hM
  -- the shifted seed near the start point
  set U : Set ℂ :=  segC es ef ⁻¹' horizontalStrip hR ∩ segC as af ⁻¹' horizontalStrip hR  ∩
    (segT (2 * Q γ - es - 2 / γ - γ) (2 * Q γ - ef - 2 / γ - γ) as af a's a'f ⁻¹' V₃ ∩
      segT es ef (2 * Q γ - as - 2 / γ) (2 * Q γ - af - 2 / γ) a's a'f ⁻¹' V₃) with hU
  set F : ℂ → ℂ := fun t => R (segC es ef t) * (-(1 / (Real.pi * μ)) *
    shiftCoeffA γ (γ / 2) (segC (2 * Q γ - es - 2 / γ) (2 * Q γ - ef - 2 / γ) t - γ / 2)
      (segC as af t) (segC a's a'f t) *
      structureConstantH f₃ γ μ
        (segT (2 * Q γ - es - 2 / γ - γ) (2 * Q γ - ef - 2 / γ - γ) as af a's a'f t)) with hF
  set G : ℂ → ℂ := fun t => dualLC γ (segC es ef t) (segC as af t) (segC a's a'f t) *
    R (segC as af t) *
      structureConstantH f₃ γ μ
        (segT es ef (2 * Q γ - as - 2 / γ) (2 * Q γ - af - 2 / γ) a's a'f t) with hG
  have hGm : MeromorphicOn G U := fun t ht =>
    ((meromorphicAt_dualLC_comp (analyticAt_segC es ef t) (analyticAt_segC as af t)
      (analyticAt_segC a's a'f t)).fun_mul (segR_meromorphicOn   hRm t ht.1.2)).fun_mul
      (segH_meromorphicOn     hV₃ hf₃ hμ t ht.2.2)
  have hstart : ∀ᶠ t : ℝ in 𝓝[>] 0, F t = G t := by
    filter_upwards [nhdsWithin_le_nhds (starG_eventually (f₁ := fun t => es + t * (ef - es)) (f₂ := fun t => as + t * (af - as)) (f₃ := fun t => a's + t * (a'f - a's)) (t₀ := 0) hγ hγ2 hμ hX hM hhR hRm hSeed hShiftGluing hBR hRv (by fun_prop) (by fun_prop) (by fun_prop) (by grind) (by grind) (by grind) (by simp; assumption) (by simp; assumption) (by simp; assumption) (by simp; assumption) (by simp; assumption) (by simp; assumption) (by simp; assumption) (by simp; assumption) (by simp; assumption) (by grind)), Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
      with t ht hI
    simp only [hF, hG]
    rw [segH_ofReal hμ hf₃eq (extendedSeiberg3_segment hγ hS3 hP1 hI.1.le hI.2.le), segH_ofReal hμ hf₃eq (extendedSeiberg3_segment hγ hS2 hP2 hI.1.le hI.2.le), segC_ofReal, segC_ofReal,
      segC_ofReal, segC_ofReal,
      show 2 * Q γ - es - 2 / γ + t * (2 * Q γ - ef - 2 / γ - (2 * Q γ - es - 2 / γ)) =
        2 * Q γ - (es + t * (ef - es)) - 2 / γ by ring,
      show 2 * Q γ - es - 2 / γ - γ + t * (2 * Q γ - ef - 2 / γ - γ - (2 * Q γ - es - 2 / γ - γ)) =
        2 * Q γ - (es + t * (ef - es)) - 2 / γ - γ by ring,
      show 2 * Q γ - as - 2 / γ + t * (2 * Q γ - af - 2 / γ - (2 * Q γ - as - 2 / γ)) =
        2 * Q γ - (as + t * (af - as)) - 2 / γ by ring]
    assumption
  have key := eq_at_one_of_segment (fun t h0 h1 =>
⟨⟨segC_mem_horizontalStrip    hhR, segC_mem_horizontalStrip    hhR⟩,
segT_mem hγ hV₃mem hS3 hP1 h0 h1, segT_mem hγ hV₃mem hS2 hP2 h0 h1⟩ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t : ℂ) ∈ U) (fun t ht =>
           (segR_meromorphicOn   hRm t ht.1.1).fun_mul
             ((MeromorphicAt.const .. |>.fun_mul (meromorphicAt_shiftCoeffA_comp
        
               ((analyticAt_segC ..).sub analyticAt_const)
               (analyticAt_segC ..) (analyticAt_segC ..))).fun_mul
               (segH_meromorphicOn     hV₃ hf₃ hμ t ht.2.1)) : MeromorphicOn F U) hGm hstart (by
      refine (segR_analyticAt_one hRef).mul ((analyticAt_const.mul (analyticAt_shiftCoeffA_comp
        (f₁ := fun t => segC _ _ t - γ / 2)
        ((analyticAt_segC _ _ 1).sub analyticAt_const) (analyticAt_segC as af 1)
        (analyticAt_segC a's a'f 1) ?_)).mul
        (segH_analyticAt_one hV₃ hf₃ hμ (hV₃mem _ hP1) hsP1))
      grind [segC_one]) (by
      refine ((analyticAt_dualLC_comp (analyticAt_segC es ef 1) (analyticAt_segC as af 1)
        (analyticAt_segC a's a'f 1) ?_ ?_ ?_ ?_).mul (segR_analyticAt_one hRaf)).mul
        (segH_analyticAt_one hV₃ hf₃ hμ (hV₃mem _ hP2) hsP2)
      · rwa [segC_one]
      · rwa [segC_one]
      · rwa [segC_one, segC_one, segC_one]
      · rwa [segC_one, segC_one, segC_one])
  simp only [hG] at key
  rw [segH_one hμ hf₃eq hP1, segH_one hμ hf₃eq hP2, segC_one, segC_one, segC_one,
    segC_one] at key
  assumption

end DOZZ.Proofs

section

open MeasureTheory Filter Topology Set

namespace DOZZ.Proofs

/-- A meromorphic function is analytic at some real point of any open interval around a real point
of its strip of meromorphy. -/
theorem exists_analyticAt_near {R : ℂ → ℂ} {z₀ : ℝ} (hR : MeromorphicAt R z₀) {a b : ℝ}
    (ha : a < z₀) (hb : z₀ < b) : ∃ z , z ∈ Ioo a b ∧ AnalyticAt ℂ R z := by
  obtain ⟨u, hu1, hu2⟩ := ((eventually_analyticAt_affine hR  one_ne_zero).and (nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith) : Ioo (a - z₀) (b - z₀) ∈ 𝓝 _))).exists
  refine ⟨z₀ + u, ⟨by linarith, by linarith⟩, ?_⟩
  simpa using hu1

section Arith

variable {γ : ℝ}

/-- Extended Seiberg bounds at the start point `(γ/2 + σ₁, γ/2 + σ₃, 2/γ + σ)`. -/
theorem tkea_start_seiberg {σ es as : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hσ₁ : σ ≤ γ / 12) (hσ₂ : σ ≤ (4 / γ - γ) / 16) (hes₁ : γ / 2 + σ / 2 < es)
    (hes₂ : es < γ / 2 + σ) (has₁ : γ / 2 + 3 * σ < as) (has₂ : as < γ / 2 + 4 * σ) :
    ExtendedSeiberg3 γ (2 * Q γ - es - 2 / γ) as (2 / γ + σ) ∧
      ExtendedSeiberg3 γ es (2 * Q γ - as - 2 / γ) (2 / γ + σ) ∧
      ExtendedSeiberg3 γ (2 * Q γ - es - 2 / γ - γ) as (2 / γ + σ) := by
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  grind [extendedSeiberg3_of_lt]

/-- `Γ`- and shift-coefficient conditions at the start point. -/
theorem tkea_start_gamma {σ es as : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hσ₁ : σ ≤ γ / 12) (hσ₂ : σ ≤ (4 / γ - γ) / 16) (hes₁ : γ / 2 + σ / 2 < es)
    (hes₂ : es < γ / 2 + σ) (has₁ : γ / 2 + 3 * σ < as) (has₂ : as < γ / 2 + 4 * σ) :
    AnalyticAt ℂ Complex.Gamma (sExp γ (2 * Q γ - es - 2 / γ) as (2 / γ + σ)) ∧
      AnalyticAt ℂ Complex.Gamma (sExp γ es (2 * Q γ - as - 2 / γ) (2 / γ + σ)) ∧
      AnalyticAt ℂ Complex.Gamma (sExp γ (2 * Q γ - es - 2 / γ - γ) as (2 / γ + σ)) ∧
      AnalyticAt ℂ Complex.Gamma (dualArg₂ γ as) ∧
      AnalyticAt ℂ Complex.Gamma (1 - dualArg₃ γ es as (2 / γ + σ : ℝ)) ∧
      AnalyticAt ℂ Complex.Gamma (1 - dualArg₄ γ es as (2 / γ + σ : ℝ)) ∧
      ShiftCoeffGood γ ((2 * Q γ - es - 2 / γ : ℝ) - γ / 2) as (2 / γ + σ : ℝ) := by
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have h42 : 4 / γ = 2 * (2 / γ) := by ring
  have e₃ : -2 / γ ^ 2 - (es - as - (2 / γ + σ)) / γ = (as + σ - es) / γ := by
    ring
  have e₄ : 1 + 2 / γ ^ 2 - (es - as + (2 / γ + σ)) / γ = 1 + (as - es - σ) / γ := by
    ring
  -- division-free forms of the hypotheses, with `2 / γ` abstracted, so that `linarith` has no
  -- denominators to cancel
  set k := 2 / γ with hk
  clear_value k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, shiftCoeffGood_of_lt hγ (by linarith) (by linarith) (by linarith) (by linarith)
                              (by linarith)⟩
  · refine analyticAt_Gamma_ofReal_pos ?_
    apply div_pos <;> grind
  · refine analyticAt_Gamma_ofReal_neg_one_lt ?_ (div_neg_of_neg_of_pos (by linarith) hγ)
    · unfold sExp
      rw [lt_div_iff₀ hγ]
      linarith
  · refine analyticAt_Gamma_ofReal_neg_one_lt ?_ (div_neg_of_neg_of_pos (by linarith) hγ)
    · unfold sExp
      rw [lt_div_iff₀ hγ]
      linarith
  · rw [dualArg₂_ofReal]
    refine analyticAt_Gamma_ofReal_pos ?_
    rw [show 2 + 4 / γ ^ 2 - 2 * as / γ = 4 / γ ^ 2 + 2 * (γ - as) / γ by grind]
    have : 0 < 2 * (γ - as) / γ := div_pos (by linarith) hγ
    positivity
  · rw [one_sub_dualArg₃_ofReal]
    refine analyticAt_Gamma_ofReal_pos ?_
    rw [e₃]
    apply div_pos <;> grind
  · rw [one_sub_dualArg₄_ofReal]
    refine analyticAt_Gamma_ofReal_pos ?_
    rw [e₄]
    have : 0 < (as - es - σ) / γ := div_pos (by linarith) hγ
    linarith

end Arith

/-- **The crossed second dual seed (`TKEA`).** For `ε = γ/2 - θ` slightly below `γ/2` and
`α = γ/2 + η` with small `η > 0`, at points where `R` is analytic and the `l`-factor
`l(2(ε - Q)/γ)` is analytic:
`R(ε) R(Q + θ) C(Q - θ, γ/2 + η, 2/γ + θ) = L(ε, γ/2 + η, 2/γ + θ) R(γ/2 + η) C(ε, Q - η, 2/γ + θ)`.
-/
theorem tkea {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) {γ μ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hSeed : ∀ α ε α' , α < Q γ → ε < Q γ → α' < Q γ → 2 * Q γ + 2 / γ < α + ε + α' →
      ∃ Bε Bα , ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧ IsReflectionData P γ ε Bε Z ∧
          IsReflectionData P γ α Bα Z ∧
          reflectionR P γ μ ε Bε Z * structureConstant P M γ μ (2 * Q γ - ε - 2 / γ) α α' =
            dualCrossingL γ ε α α' * reflectionR P γ μ α Bα Z *
              structureConstant P M γ μ ε (2 * Q γ - α - 2 / γ) α')
    (hShiftGluing : ∀ η ,  0 < η ∧ Q γ - 2 * η > γ  → ∀ α₂ α₃ ,
       Q γ - η < α₂ ∧ α₂ < Q γ  →  Q γ - η < α₃ ∧ α₃ < Q γ  →
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α , γ / 2 < α → α < Q γ → IsReflectionData P γ α (B α) Z) ∧
            ∃ h , 0 < h ∧ ∃ C R ,
              MeromorphicOn C {z | |z.im| < h} ∧
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α , 2 * η < α → α < Q γ →
                C (α : ℂ) = (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
              (∀ α , γ / 2 < α → α < Q γ →
                R (α : ℂ) = (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              (∀ᶠ z in codiscrete ℂ, C z = R z * C (2 * Q γ - z)) ∧
               ∀ᶠ z in codiscrete ℂ,
                R (z + γ / 2) * C (2 * Q γ - z - γ / 2) =
                  -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ *
                    C (z - γ / 2) )
    {hR : ℝ} (hhR : 0 < hR) {R : ℂ → ℂ} (hRm : MeromorphicOn R (horizontalStrip hR))
    {BR : ℝ → Ω → BrownianPath × BrownianPath} {ZR : Ω → Measure ℝ}
    (hBR : ∀ α , γ / 2 < α → α < Q γ → IsReflectionData P γ α (BR α) ZR)
    (hRv : ∀ α , γ / 2 < α → α < Q γ → R α =  reflectionR P γ μ α (BR α) ZR )
    {θ η : ℝ} (hθ₁ : 0 < θ) (hθ₂ : θ < γ / 4) (hη₁ : 0 < η) (hη₂ : η < γ / 2)
    (hη₃ : η < 4 / γ - γ)
    (hRe : AnalyticAt ℂ R (γ / 2 - θ : ℝ)) (hRx : AnalyticAt ℂ R (Q γ + θ : ℝ))
    (hRa : AnalyticAt ℂ R (γ / 2 + η : ℝ))
    (hg₁ : AnalyticAt ℂ Complex.Gamma (dualArg₁ γ (γ / 2 - θ : ℝ))) :
    R (γ / 2 - θ : ℝ) * R (Q γ + θ : ℝ) *
         structureConstant P M γ μ (Q γ - θ) (γ / 2 + η) (2 / γ + θ)  =
      dualLC γ (γ / 2 - θ : ℝ) (γ / 2 + η : ℝ) (2 / γ + θ : ℝ) *
        R (γ / 2 + η : ℝ) *
           structureConstant P M γ μ (γ / 2 - θ) (Q γ - η) (2 / γ + θ)  := by
  set σ : ℝ := min (γ / 12) ((4 / γ - γ) / 16) with hσ
  have hσ₀ : 0 < σ := lt_min (by linarith) (by linarith)
  obtain ⟨es, as, hes, has, hRes, hRas, hgS1⟩ :=  show ∃ es as : ℝ, es ∈ Ioo (γ / 2 + σ / 2) (γ / 2 + σ) ∧ as ∈ Ioo (γ / 2 + 3 * σ) (γ / 2 + 4 * σ) ∧ AnalyticAt ℂ R es ∧ AnalyticAt ℂ R as ∧ AnalyticAt ℂ Complex.Gamma (dualArg₁ γ es) by
      obtain ⟨e₁, he₁, hRe₁, hge₁⟩ : ∃ e₁ , e₁ ∈ Ioo (γ / 2 + σ / 2) (γ / 2 + σ) ∧
          AnalyticAt ℂ R (e₁ : ℂ) ∧ AnalyticAt ℂ Complex.Gamma (dualArg₁ γ (e₁ : ℂ)) := by
        set z₀ : ℝ := γ / 2 + 3 * σ / 4 with hz₀
        have hm1  := hRm _ (ofReal_mem_horizontalStrip hhR z₀)
        have hm2 : MeromorphicAt Complex.Gamma (dualArg₁ γ (z₀ : ℂ)) := Meromorphic.Gamma _
        have ev1 := eventually_analyticAt_affine hm1 (a := 1) one_ne_zero
        have ev2 := eventually_analyticAt_affine hm2 (a := 2 / (γ : ℂ))
          (div_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hγ.ne'))
        have hI : Ioo (-(σ / 4)) (σ / 4) ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
        obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := ((ev1.and ev2).and (nhdsWithin_le_nhds hI)).exists
        refine ⟨z₀ + u, ⟨by linarith, by linarith⟩, ?_, ?_⟩
        · simpa using hu1
        · convert hu2 using 1
          unfold dualArg₁
          push_cast
          ring
      obtain ⟨a₁, ha₁, hRa₁⟩ : ∃ a₁ , a₁ ∈ Ioo (γ / 2 + 3 * σ) (γ / 2 + 4 * σ) ∧
          AnalyticAt ℂ R a₁ :=
        exists_analyticAt_near (z₀ := γ / 2 + 7 * σ / 2)
          (hRm _ (ofReal_mem_horizontalStrip hhR _)) (by linarith) (by linarith)
      grind 
  obtain ⟨hS1, hS2, hS3⟩ := tkea_start_seiberg hγ hγ2 (min_le_left _ _) (min_le_right _ _)
    hes.1 hes.2 has.1 has.2
  obtain ⟨hsS1, hsS2, hsS3, hgS2, hgS3, hgS4, hAS⟩ := tkea_start_gamma hγ hγ2
    (min_le_left _ _) (min_le_right _ _) hes.1 hes.2 has.1 has.2
  obtain ⟨hP1, hP2, hP3⟩ :=  show ExtendedSeiberg3 γ (2 * Q γ - (γ / 2 - θ) - 2 / γ - γ) (γ / 2 + η) (2 / γ + θ) ∧ ExtendedSeiberg3 γ (γ / 2 - θ) (2 * Q γ - (γ / 2 + η) - 2 / γ) (2 / γ + θ) ∧ ExtendedSeiberg3 γ (2 * Q γ - (2 * Q γ - (γ / 2 - θ) - 2 / γ)) (γ / 2 + η) (2 / γ + θ) by
      have hQ : Q γ = 2 / γ + γ / 2 := rfl
      have h42 : 4 / γ = 2 * (2 / γ) := by ring
      -- division-free forms of the hypotheses, with `2 / γ` abstracted, so that `linarith` has no
      -- denominators to cancel
      set k := 2 / γ with hk
      clear_value k
      exact ⟨extendedSeiberg3_of_lt hγ (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith), extendedSeiberg3_of_lt hγ (by linarith) (by linarith) (by linarith)
              (by linarith) (by linarith) (by linarith) (by linarith), extendedSeiberg3_of_lt hγ (by linarith) (by linarith) (by linarith)
                  (by linarith) (by linarith) (by linarith) (by linarith)⟩ 
  obtain ⟨hsP1, hsP2, hsP3, hgP2, hgP3, hgP4, hAP⟩ :=
     show AnalyticAt ℂ Complex.Gamma (sExp γ (2 * Q γ - (γ / 2 - θ) - 2 / γ - γ) (γ / 2 + η) (2 / γ + θ)) ∧ AnalyticAt ℂ Complex.Gamma (sExp γ (γ / 2 - θ) (2 * Q γ - (γ / 2 + η) - 2 / γ) (2 / γ + θ)) ∧ AnalyticAt ℂ Complex.Gamma (sExp γ (2 * Q γ - (2 * Q γ - (γ / 2 - θ) - 2 / γ)) (γ / 2 + η) (2 / γ + θ)) ∧ AnalyticAt ℂ Complex.Gamma (dualArg₂ γ (γ / 2 + η : ℝ)) ∧ AnalyticAt ℂ Complex.Gamma (1 - dualArg₃ γ (γ / 2 - θ : ℝ) (γ / 2 + η : ℝ) (2 / γ + θ : ℝ)) ∧ AnalyticAt ℂ Complex.Gamma (1 - dualArg₄ γ (γ / 2 - θ : ℝ) (γ / 2 + η : ℝ) (2 / γ + θ : ℝ)) ∧ ShiftCoeffGood γ ((2 * Q γ - (γ / 2 - θ) - 2 / γ : ℝ) - γ / 2) (γ / 2 + η : ℝ) (2 / γ + θ : ℝ) by
      have hQ : Q γ = 2 / γ + γ / 2 := rfl
      have h42 : 4 / γ = 2 * (2 / γ) := by ring
      have e₃ : -2 / γ ^ 2 - (γ / 2 - θ - (γ / 2 + η) - (2 / γ + θ)) / γ = (2 * θ + η) / γ := by
        ring
      have e₄ : 1 + 2 / γ ^ 2 - (γ / 2 - θ - (γ / 2 + η) + (2 / γ + θ)) / γ = 1 + η / γ := by
        ring
      -- division-free forms of the hypotheses, with `2 / γ` abstracted, so that `linarith` has no
      -- denominators to cancel
      set k := 2 / γ with hk
      clear_value k
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, shiftCoeffGood_of_lt hγ (by linarith) (by linarith) (by linarith) (by linarith)
                                  (by linarith)⟩
      · refine analyticAt_Gamma_ofReal_neg_one_lt ?_ (div_neg_of_neg_of_pos (by linarith) hγ)
        · unfold sExp
          rw [lt_div_iff₀ hγ]
          linarith
      · refine analyticAt_Gamma_ofReal_neg_one_lt ?_ (div_neg_of_neg_of_pos (by linarith) hγ)
        · unfold sExp
          rw [lt_div_iff₀ hγ]
          linarith
      · refine analyticAt_Gamma_ofReal_pos ?_
        exact div_pos (by linarith) hγ
      · rw [dualArg₂_ofReal]
        refine analyticAt_Gamma_ofReal_pos ?_
        rw [show 2 + 4 / γ ^ 2 - 2 * (γ / 2 + η) / γ = 4 / γ ^ 2 + 2 * (γ / 2 - η) / γ by grind]
        positivity
      · rw [one_sub_dualArg₃_ofReal]
        refine analyticAt_Gamma_ofReal_pos ?_
        rw [e₃]
        positivity
      · rw [one_sub_dualArg₄_ofReal]
        refine analyticAt_Gamma_ofReal_pos ?_
        rw [e₄]
        positivity 
  have hxf : 2 * Q γ - (γ / 2 - θ) - 2 / γ = Q γ + θ := by
    rw [show Q γ = 2 / γ + γ / 2 from rfl]
    ring
  have key := starG_segment hγ hγ2 hhR hμ hRm hX hM hBR hRv hSeed hShiftGluing hS1 hS2 hS3 hRes hRas hsS1 hsS2 hsS3 hgS1 hgS2 (by assumption) (by assumption) (by assumption) hP1 hP2 hRe hRa hsP1 hsP2 hg₁ hgP2 hgP3 hgP4 hAP
  have hrefl := reflectedShift_full hγ hγ2 hμ hX hM hShiftGluing hhR hRm hBR hRv hP3 hP1 (by rw [hxf]; assumption) hsP3 hsP1 hAP
  grind

end DOZZ.Proofs

end

namespace DOZZ.Proofs

/-- The constant-weight singular mass is the weighted GMC ball mass. -/
theorem lastone_origin_weighted {Ω : Type*} (M : Ω → Measure ℂ) (γ a : ℝ) (ω : Ω) :
    localSingularMass M (fun _ => 1) 0 γ a ω = weightedGmcBallMass γ (M ω) a 0 1 := by
  simp [localSingularMass, weightedGmcBallMass, ← lintegral_indicator Metric.isOpen_ball.measurableSet, Set.indicator]

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ}
  {γ μ : ℝ} (hγ : 0 < γ) {l : Filter ι} (hγ2 : γ < 2) {hR : ℝ} {e : ι → ℝ} (hhR : 0 < hR)
  (hμ : 0 < μ) (ε : ℝ) {R : ℂ → ℂ} (hRm : MeromorphicOn R (horizontalStrip hR))
  (hX : IsEquatorGFF P X) {BR : ℝ → Ω → BrownianPath × BrownianPath} {ZR : Ω → Measure ℝ}
  (hM : IsGMCOf P X γ M) {q : ℝ}
  (hBR : ∀ α : ℝ, γ / 2 < α → α < Q γ → IsReflectionData P γ α (BR α) ZR) (he : Tendsto e l (𝓝 0))
  (hepos : ∀ᶠ i in l, 0 < e i)
  (hRv : ∀ α : ℝ, γ / 2 < α → α < Q γ → R (α : ℂ) = (reflectionR P γ μ α (BR α) ZR : ℂ))
  (hq : 0 < q) (hq1 : q ≤ 1) {L : ℝ}

include he

/-- Multiplying by a fixed positive finite mass factor leaves a small-power limit unchanged. -/
theorem lastone_scale_smallPower_limit {A : ι → Ω → ℝ≥0∞} (hA : ∀ i, AEMeasurable (A i) P) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hcT : c ≠ ⊤) (hlim : Tendsto (fun i => (∫⁻ ω, A i ω ^ e i ∂P).toReal) l (𝓝 L)) :
    Tendsto (fun i => (∫⁻ ω, (c * A i ω) ^ e i ∂P).toReal) l (𝓝 L) := by
  have h := (show Tendsto (fun i => (c ^ e i).toReal) l _ by
      simp_rw [← ENNReal.toReal_rpow]
      simp_rw [Real.rpow_def_of_pos (ENNReal.toReal_pos hc0 hcT)]
      exact Real.continuous_exp.continuousAt.tendsto.comp (he.const_mul _)).mul hlim
  simp at h
  apply h.congr'
  filter_upwards [] with i
  rw [show  ∫⁻ ω, (c * A ..) ^ e i ∂P  =
      c ^ e i * ∫⁻ ω, A i ω ^ e i ∂P by
      exact (lintegral_congr fun ω => by
  simp [ENNReal.mul_rpow_eq_ite, hc0, hcT]).trans (lintegral_const_mul'' _ (by fun_prop)), ENNReal.toReal_mul]

include hepos hq hq1 in
/-- Adding a mass with a fixed positive moment preserves a critical small-power limit when
the retained mass has a fixed inverse moment. The error is `O(e)`, rather than order one. -/
theorem lastone_addition_smallPower_limit [IsProbabilityMeasure P] {A B : ι → Ω → ℝ≥0∞} {Ca Cb : ℝ≥0∞} (hCa : Ca < ⊤) (hCb : Cb < ⊤) (hA : ∀ᶠ i in l, AEMeasurable (A i) P) (hB : ∀ᶠ i in l, AEMeasurable (B i) P) (hfinite : ∀ᶠ i in l, ∀ᵐ ω ∂P, A i ω ≠ 0 ∧ A i ω ≠ ⊤ ∧ B i ω ≠ ⊤) (hAmoment : ∀ᶠ i in l,  ∫⁻ ω, A i ω ^ e i ∂P  < ⊤) (haBound : ∀ᶠ i in l, ∫⁻ ω, A i ω ^ (-2 * q) ∂P ≤ Ca) (hbBound : ∀ᶠ i in l, ∫⁻ ω, B i ω ^ (2 * q) ∂P ≤ Cb) (hlim : Tendsto (fun i => (∫⁻ ω, A i ω ^ e i ∂P).toReal) l (𝓝 L)) :
    Tendsto (fun i => (∫⁻ ω, (A i ω + B i ω) ^ e i ∂P).toReal) l (𝓝 L) := by
  let K : ℝ≥0∞ := 1 + 2 * Cb + Ca
  have hbounds : ∀ᶠ i in l,
      (∫⁻ ω, A i ω ^ e i ∂P).toReal ≤ (∫⁻ ω, (A i ω + B i ω) ^ e i ∂P).toReal ∧
      (∫⁻ ω, (A i ω + B i ω) ^ e i ∂P).toReal ≤
        (∫⁻ ω, A i ω ^ e i ∂P).toReal + e i / q * K.toReal := by
    filter_upwards [hepos,  he.eventually (eventually_le_nhds hq) , hA, hB, hfinite, hAmoment, haBound, hbBound]
      with i hpi hpq hAi hBi hfi hmi hai hbi
    have hpowB p : AEMeasurable (fun ω => _ ^ p) P :=
      ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hBi
    have hcombined : AEMeasurable (fun ω => 1 + 2 * B .. ^ (2 * q)) P :=
      aemeasurable_const.add ((hpowB _).const_mul 2)
    have hupp : _ ≤
         _  + _ * K := (lintegral_mono_ae (hfi.mono fun ω hω =>  by
        have haT := hω.2.1
        have hAp : _ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hpi.le haT
        have hAi :  A i ω  ^ (-2 * q) ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero hω.1 haT
        have h2B : (2 : _) *  B ..  ^ (2 * q) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg (by positivity) hω.2.2 : ( B ..  : ℝ≥0∞) ^ (2 * q) ≠ ⊤)
        have hE : ENNReal.ofReal (( e i  : ℝ) / q) * _ ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, h2B⟩, hAi⟩)
        apply (ENNReal.toReal_le_toReal (ENNReal.rpow_ne_top_of_nonneg hpi.le (ENNReal.add_ne_top.mpr ⟨haT, hω.2.2⟩))
          (ENNReal.add_ne_top.mpr ⟨hAp, hE⟩)).mp
        rw [← ENNReal.toReal_rpow, ENNReal.toReal_add haT hω.2.2,
          ENNReal.toReal_add hAp hE, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity),
          ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, h2B⟩) hAi,
          ENNReal.toReal_add ENNReal.one_ne_top h2B]
        simp only [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
          ← ENNReal.toReal_rpow]
        have h := lastone_rpow_add_increment_le_moments (a := ( A i ω  : ℝ≥0∞).toReal) (b := ( B i ω  : ℝ≥0∞).toReal) (p := ( e i  : ℝ)) (q := q) hpi (ENNReal.toReal_pos hω.1 haT) ENNReal.toReal_nonneg hpq hq1
        linarith )).trans (Eq.trans_le (by
                                                              rw [lintegral_add_left' (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                                                                lintegral_add_left' hcombined,
                                                                lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
                                                                lintegral_const_mul'' _ (by fun_prop)]) (add_le_add le_rfl (mul_le_mul' le_rfl
                                                     (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl hbi)) hai))))
    have hEt : ENNReal.ofReal (e i / q) * K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
                                                                            ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
                                                                              ENNReal.mul_ne_top (by norm_num) hCb.ne⟩, hCa.ne⟩)
    have hRt := ENNReal.add_ne_top.mpr ⟨hmi.ne, hEt⟩
    have hlow := ENNReal.toReal_mono (ne_top_of_le_ne_top hRt hupp) (lintegral_mono fun ω =>
      ENNReal.rpow_le_rpow (le_add_right le_rfl) hpi.le)
    have huppR := ENNReal.toReal_mono hRt hupp
    rw [ENNReal.toReal_add hmi.ne hEt, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)] at huppR
    grind
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim
    
  · simpa using hlim.add ((he.div_const q).mul_const K.toReal)
  · simp_all
  simp_all

omit he

/-- A sum retains finite small moments when one summand has those moments and the other has
one fixed positive moment. -/
theorem lastone_addition_smallPower_finite [IsProbabilityMeasure P] {A B : Ω → ℝ≥0∞} (hA : AEMeasurable A P) (hB : AEMeasurable B P) {p t : ℝ} (hp : 0 < p) (hpt : p ≤ t) (hAp : ∫⁻ ω, A ω ^ p ∂P < ⊤) (hBt : ∫⁻ ω, B ω ^ t ∂P < ⊤) :
    ∫⁻ ω, (A ω + B ω) ^ p ∂P < ⊤ := by
  have hBp : ∫⁻ ω, B ω ^ p ∂P < ⊤ := by
    calc
      _ ≤ 1 + ∫⁻ ω, B ω ^ t ∂P := (lintegral_mono fun ω => weightedGrid_ennreal_rpow_le_one_add_rpow _ hp hpt).trans_eq (by simp)
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨by norm_num, hBt⟩
  exact (lintegral_mono fun ω => ENNReal.rpow_add_le_mul_rpow_add_rpow' _ _ hp.le).trans_lt (Eq.trans_lt (by
     have hsum : AEMeasurable (fun ω => _ + B ω ^ p) P :=
       (hA.pow_const p).add (hB.pow_const p)
     rw [lintegral_const_mul'' _ hsum,
       lintegral_add_left' (hA.pow_const p)]) (ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top _)
(ENNReal.add_lt_top.mpr ⟨hAp, hBp⟩)))

include he hepos hq hq1 in
/-- A mass squeezed between two constant multiples of a critical mass, up to a fixed
subcritical remainder, has the same critical small-power limit. -/
theorem lastone_mass_comparison_limit [IsProbabilityMeasure P] {R C : ι → Ω → ℝ≥0∞} {U : Ω → ℝ≥0∞} (hR : ∀ i, AEMeasurable (R i) P) (hU : AEMeasurable U P) {k₁ k₂ k₃ : ℝ≥0∞} (hk₁0 : k₁ ≠ 0) (hk₁T : k₁ ≠ ⊤) (hk₂0 : k₂ ≠ 0) (hk₂T : k₂ ≠ ⊤) (hk₃T : k₃ ≠ ⊤) {D : ℝ≥0∞} (hD : D < ⊤) (hRi : ∀ᶠ i in l, ∫⁻ ω, R i ω ^ (-2 * q) ∂P ≤ D) (hUp : ∫⁻ ω, U ω ^ (2 * q) ∂P < ⊤) (hRp : ∀ᶠ i in l, ∫⁻ ω, R i ω ^ e i ∂P < ⊤) (hbounds : ∀ᶠ i in l, ∀ᵐ ω ∂P,
      k₁ * R i ω ≤ C i ω ∧ C i ω ≤ k₂ * R i ω + k₃ * U ω) (hlim : Tendsto (fun i => (∫⁻ ω, R i ω ^ e i ∂P).toReal) l (𝓝 L)) :
    Tendsto (fun i => (∫⁻ ω, C i ω ^ e i ∂P).toReal) l (𝓝 L) := by
  let A : ι → Ω → ℝ≥0∞ := fun i ω => k₂ * R i ω
  let B : ι → Ω → ℝ≥0∞ := fun _ ω => k₃ * U ω
  have hA (i) : AEMeasurable (A i) P := aemeasurable_const.mul (hR i)
  have hB (i) : AEMeasurable (B i) P := aemeasurable_const.mul hU
  have hAi : ∀ᶠ i in l, ∫⁻ ω, A i ω ^ (-2 * q) ∂P ≤ k₂ ^ (-2 * q) * D := by
    filter_upwards [hRi] with i hi
    have hmul ω : A i ω ^ (-2 * q) = k₂ ^ (-2 * q) * R i ω ^ (-2 * q) := by
      simp [A, ENNReal.mul_rpow_eq_ite, hk₂0, hk₂T]
    rw [lintegral_congr hmul, lintegral_const_mul'' _ (by fun_prop)]
    gcongr
  have hAit : k₂ ^ (-2 * q) * D < ⊤ := ENNReal.mul_lt_top
    (ENNReal.rpow_ne_top_of_ne_zero hk₂0 hk₂T).lt_top hD
  have hBp (i) : ∫⁻ ω, B i ω ^ (2 * q) ∂P < ⊤ :=
    lintegral_const_mul_rpow_lt_top hU (by positivity) hk₃T hUp
  have hAp : ∀ᶠ i in l, ∫⁻ ω, A i ω ^ e i ∂P < ⊤ := by
    filter_upwards [hRp, hepos] with i hi hp
    apply lintegral_const_mul_rpow_lt_top <;> grind
  have hrealbounds : ∀ᶠ i in l,
      (∫⁻ ω, (k₁ * R i ω) ^ e i ∂P).toReal ≤ (∫⁻ ω, C i ω ^ e i ∂P).toReal ∧
      (∫⁻ ω, C i ω ^ e i ∂P).toReal ≤ (∫⁻ ω, (A i ω + B i ω) ^ e i ∂P).toReal := by
    filter_upwards [hbounds, hAp, hepos,  he.eventually (eventually_le_nhds (by positivity : 0 < 2 * q)) ] with i hi hp hep hpeq
    have hsumfin := lastone_addition_smallPower_finite (hA i) (hB i) hep hpeq hp (hBp i)
    have hupper := lintegral_mono_ae (hi.mono fun ω hω => ENNReal.rpow_le_rpow hω.2 hep.le)
    exact ⟨ENNReal.toReal_mono (hupper.trans_lt hsumfin).ne (lintegral_mono_ae
      (hi.mono fun ω hω => ENNReal.rpow_le_rpow hω.1 hep.le)),
      ENNReal.toReal_mono hsumfin.ne hupper⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (lastone_scale_smallPower_limit he hR hk₁0 hk₁T hlim) (lastone_addition_smallPower_limit he hepos hq hq1 hAit (lintegral_const_mul_rpow_lt_top hU (by positivity) hk₃T hUp) (Eventually.of_forall hA) (Eventually.of_forall hB) (by
                                                                                                           filter_upwards [hAi, hAp, hepos] with i hi hp hep
                                                                                                           filter_upwards [ ae_lt_top' (by fun_prop) (hi.trans_lt hAit).ne ,  ae_lt_top' (by fun_prop) hp.ne ,  ae_lt_top' (by fun_prop) (hBp i).ne ] with ω hωi hωp hωb
                                                                                                           refine ⟨?_, (ENNReal.rpow_lt_top_iff_of_pos hep).mp hωp |>.ne,
                                                                                                             (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).mp hωb |>.ne⟩
                                                                                                           intro h0
                                                                                                           simp_all) hAp hAi (Eventually.of_forall fun _ => le_rfl) (lastone_scale_smallPower_limit he hR hk₂0 hk₂T hlim))
    (hrealbounds.mono fun _ hi => hi.1) (hrealbounds.mono fun _ hi => hi.2)

/-- The zero-mode exponent on the lastone charge line. -/
theorem lastone_sExp (δ : ℝ) :
    sExp γ ε (Q γ - δ) (Q γ - ε) = -δ / γ := by
  unfold sExp
  ring

include hγ hγ2 hμ hX hM

/-- The limit `-4` of [KRV, Lemma 10.6], with the target charge order and sign of erratum K7 (see
docs/ERRATA-AND-DEVIATIONS.md). -/
theorem structureConstant_lastone_limit (hε : 0 < ε ∧ ε < min (Q γ) (2 / γ)) :
    Tendsto (fun δ  =>
      δ * structureConstant P M γ μ ε (Q γ - δ) (Q γ - ε))
      (𝓝[>] 0) (𝓝 (-4)) := by
  apply (show ∀ (hmoment : Tendsto (fun δ : ℝ => (∫⁻ ω, rho γ (M ω) ε (Q γ - δ) (Q γ - ε) ^ (δ / γ) ∂P).toReal) _ (𝓝 2)), Tendsto (fun δ : ℝ => δ * structureConstant P M γ μ ε (Q γ - δ) (Q γ - ε)) _ _ by
      intro hmoment
      convert  (show Tendsto (fun δ : ℝ => δ * (2 * μ ^ (δ / γ) / γ * Real.Gamma (-δ / γ))) _ (𝓝 (-2)) by
          have hd : Tendsto (fun δ : ℝ => δ / γ) (𝓝[>] 0) (𝓝 0) := by
            have h0 := ((tendsto_id : Tendsto (fun δ : ℝ => δ) _ (𝓝 0)).div_const γ).mono_left
              (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
            grind
          have hμpow : Tendsto (fun δ  => μ ^ (δ / γ)) _ _ := by
            simp_rw [Real.rpow_def_of_pos hμ]
            exact Real.continuous_exp.continuousAt.tendsto.comp (hd.const_mul _)
          have hΓ : Tendsto (fun δ  => Real.Gamma (-δ / γ + 1)) _ _ := by
            simpa only [Function.comp_def, Real.Gamma_one] using (show ContinuousAt Real.Gamma (1 : ℝ) by
                apply (Real.differentiableAt_Gamma _).continuousAt
                grind).tendsto.comp (by simpa only [neg_zero, zero_add, neg_div] using hd.neg.add_const 1)
          apply (show Tendsto _
              _ _ by simpa using (hμpow.const_mul _).mul hΓ).congr'
          filter_upwards [self_mem_nhdsWithin] with δ hδ
          have hrec := Real.Gamma_add_one (neg_ne_zero.mpr (div_pos hδ hγ).ne')
          grind).mul hmoment  using 1
      · ext δ
        simp only [structureConstant, lastone_sExp, neg_div, neg_neg]
        ring
      grind)
  apply (show Tendsto (fun ν : ℝ => (∫⁻ ω, coulombMass γ (M ω) ![Q γ - ν, ε] ![0, 1] (Q γ - ε) ^ (ν / γ) ∂P).toReal) (𝓝[>] 0) (𝓝 2) by
      have hε : _ ∧ ε < Q γ := ⟨hε.1, hε.2.trans_le (by simp)⟩
      let  := hX.1
      let t  := min 1 (min (4 / γ ^ 2) (min (2 / γ * ε) (2 / γ * (Q γ - ε))))
      obtain ⟨q, hq, hqt⟩ := exists_between (lt_min zero_lt_one (lt_min (by positivity) (lt_min (mul_pos (by positivity) hε.1) (mul_pos (by positivity) (sub_pos.mpr hε.2)))) : 0 < t)
      -- A strict subcritical order leaves slack in every threshold.
      let q₀ := q / 2
      let R : ℝ → Ω → ℝ≥0∞ := fun ν => localSingularMass M (fun _ => 1) 0 γ (Q γ - ν)
      have hR (ν) : AEMeasurable (R ν) P :=
        localSingularMass_aemeasurable (P := P) (X := X) (γ := γ) (M := M) 0 hX hγ hγ2 hM measurable_const _
      have hsmall : ∀ᶠ ν  in 𝓝[>] 0, 0 < ν ∧ ν < Q γ := by
        filter_upwards [self_mem_nhdsWithin,
          (eventually_lt_nhds (hε.1.trans hε.2)).filter_mono nhdsWithin_le_nhds] with ν hν hνQ
        grind
      obtain ⟨D, hD, hDb⟩ := (show ∃ C , C < ⊤ ∧ ∀ a : ℝ, 0 ≤ a → ∫⁻ ω, localSingularMass M _ 0 γ a ω ^ (-(2 * q₀)) ∂P ≤ C by
          have hv : 0 < (2 * q₀) := (by positivity)
          refine ⟨gmcMassMoment .., gmc_ball_moment_lt_top_any_center (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ2 hM (-(2 * q₀)) 0 _ (by norm_num) le_rfl (by
              grind), fun a ha => lintegral_mono fun ω => ?_⟩
          simp only [ENNReal.rpow_eq_pow]
          rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
          exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow
            ((measure_mono (Metric.ball_subset_ball (by norm_num))).trans (show M ω (Metric.ball 0 1) ≤ localSingularMass M _ 0 γ a ω by
              rw [lastone_origin_weighted]
              simpa only [weightedGmcBallMass, mul_zero, ENNReal.rpow_eq_pow, ENNReal.rpow_zero, lintegral_one, Measure.restrict_apply_univ] using  weightedGmcBallMass_mono_charge _ le_rfl hγ.le _ ha)) hv.le))
      exact lastone_mass_comparison_limit (P := P) (R := R) (k₁ := (ENNReal.ofReal (1 / 2 : ℝ) ^ (γ * ε))) (k₂ := 2 ^ (γ * ε)) (k₃ := 2 ^ (γ * Q γ)) (q := q₀) (L := 2) (D := D) (by simpa using ((tendsto_id : Tendsto (fun ν : ℝ => ν) (𝓝 0) (𝓝 0)).div_const γ).mono_left nhdsWithin_le_nhds) (by
          simp_all) (by positivity) (by grind) hR (gmc_coulombMass_aemeasurable (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ2 hM _ _ _) (by positivity) (by simp) (by positivity) (by simp) (by simp) hD (by
          filter_upwards [hsmall] with ν hν
          simpa using hDb _ (by linarith)) (by
          have horder : 2 * q₀ < t := by grind
          have hti : t ≤ 2 / γ * ε :=
            (min_le_right ..).trans (by simp)
          have htinf : t ≤ 2 / γ * (Q γ - ε) :=
            (min_le_right ..).trans (by simp)
          exact coulombMass_moment_lt_top_of_pos (P := P) (X := X) (γ := γ) (M := M) (t := 2 * q₀) hX hγ hγ2 hM (![1] : Fin 1 → ℂ) (fun _ _ _ => Subsingleton.elim ..) ![ε] (Q γ - ε) (by positivity) (by grind) (fun k => by
         fin_cases k
         change _ < _ * (_ - ε)
         linarith) (by
           linarith)) (show ∀ᶠ ν  in 𝓝[>] 0, ∫⁻ ω, localSingularMass M (fun _ => 1) 0 γ (Q γ - ν) ω ^ (ν / γ) ∂P < ⊤ by
          have hbulk : 0 < 4 / γ ^ 2 := by positivity
          filter_upwards [self_mem_nhdsWithin, (show Tendsto .. by simpa using ((tendsto_id : Tendsto (fun ν : ℝ => ν) _ (𝓝 0)).div_const γ).mono_left nhdsWithin_le_nhds).eventually (eventually_lt_nhds hbulk)] with ν hν hb
          have hν0  := hν
          have hfin := weightedGmcBallMoment_lt_top_of_sharp_range (P := P) (X := X) (γ := γ) (M := M) (p := ν / γ) hX hγ hγ2 hM (Q γ - ν) 0 1 (by norm_num) (div_pos hν0 hγ) (lt_min hb (by
              rw [sub_sub_cancel]
              have  := div_pos hν0 hγ
              grind))
          simp_all [weightedGmcBallMoment, lastone_origin_weighted]) (by
          filter_upwards [hsmall] with ν hν
          filter_upwards [gmc_atomless_at_zero_of_isGMCOf (P := P) (X := X) (γ := γ) (M := M) hγ hX hγ2 hM] with ω hω
          exact lastone_coulombMass_bounds (a := Q γ - ν) (b := ε) (c := Q γ - ε) (M := M ω) γ (mul_pos hγ (by linarith)) (mul_nonneg hγ.le hε.1.le) (mul_le_mul_of_nonneg_left (by linarith) hγ.le) hω) (lastone_origin_smallPower_limit (P := P) (X := X) (M := M) (γ := γ) hγ hX hγ2 hM)).congr
  intro ν
  have hswap := rho_moment_swap12    γ (Q γ - ε) hX hγ hγ2 hM ε (Q γ - ν)
  simp only [lastone_sExp, neg_div, neg_neg] at hswap
  rw [hswap]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [gmc_rho_eq_coulombMass_ae    γ hX hγ hγ2 hM (Q γ - ν) ε (Q γ - ε)] with ω hω
  grind

include hhR hRm hBR hRv

/-- **The product identity** `2 R(ε) R(Q + θ) = λ ρ (-4)` for `ε = γ/2 - θ`. -/
theorem dualShift_product (hSeed : ∀ α ε α' , α < Q γ → ε < Q γ → α' < Q γ → 2 * Q γ + 2 / γ < α + ε + α' →
      ∃ Bε Bα , ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧ IsReflectionData P γ ε Bε Z ∧
          IsReflectionData P γ α Bα Z ∧
          reflectionR P γ μ ε Bε Z * structureConstant P M γ μ (2 * Q γ - ε - 2 / γ) α α' =
            dualCrossingL γ ε α α' * reflectionR P γ μ α Bα Z *
              structureConstant P M γ μ ε (2 * Q γ - α - 2 / γ) α') (hShiftGluing : ∀ η ,  0 < η ∧ Q γ - 2 * η > γ  → ∀ α₂ α₃ ,
       Q γ - η < α₂ ∧ α₂ < Q γ  →  Q γ - η < α₃ ∧ α₃ < Q γ  →
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α , γ / 2 < α → α < Q γ → IsReflectionData P γ α (B α) Z) ∧
            ∃ h , 0 < h ∧ ∃ C R ,
              MeromorphicOn C {z | |z.im| < h} ∧
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α , 2 * η < α → α < Q γ →
                C (α : ℂ) = (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
              (∀ α , γ / 2 < α → α < Q γ →
                R (α : ℂ) = (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              (∀ᶠ z in codiscrete ℂ, C z = R z * C (2 * Q γ - z)) ∧
               ∀ᶠ z in codiscrete ℂ,
                R (z + γ / 2) * C (2 * Q γ - z - γ / 2) =
                  -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ *
                    C (z - γ / 2) ) (hshift : ∀ᶠ z in codiscrete ℂ,
      R (z - γ / 2) = -(μ * Real.pi) * R z /
        (lFun (- γ ^ 2  / 4) * lFun (γ * z / 2 - γ ^ 2 / 4) *
          lFun (2 + γ ^ 2 / 2 - γ * z / 2))) (hRγ : AnalyticAt ℂ R γ) {θ : ℝ} (hθ₁ : 0 < θ) (hθ₂ : θ < γ / 4) (hRe : AnalyticAt ℂ R (γ / 2 - θ : ℝ)) (hRx : AnalyticAt ℂ R (Q γ + θ : ℝ)) (hg₁ : AnalyticAt ℂ Complex.Gamma (dualArg₁ γ (γ / 2 - θ : ℝ))) :
    R (γ / 2 - θ : ℝ) * R (Q γ + θ : ℝ) * 2 =
       -(1 / γ) * lFun (dualArg₁ γ (γ / 2 - θ : ℝ)) * lFun (1 + 4 / γ ^ 2) *
        (lFun (1 - 2 * θ / γ))⁻¹  *
      (2 * (μ * Real.pi) * R γ /
        (γ * (lFun (- γ ^ 2  / 4) * lFun (γ ^ 2 / 4)))) *  -4  := by
  have hγh : γ / 2 < 2 / γ := by
    gcongr
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  -- the crossed seed for all small `η > 0`
  have hRev : ∀ᶠ η  in 𝓝[>] 0, AnalyticAt ℂ R (γ / 2 + η : ℝ) := by
    have hm : MeromorphicAt R (γ / 2 : ℝ) := hRm _ (ofReal_mem_horizontalStrip hhR _)
    have hev := eventually_analyticAt_affine hm  one_ne_zero
    filter_upwards [nhdsWithin_mono _ (fun x (hx : (0 : ℝ) < x) => hx.ne') hev] with η hη
    simpa using hη
  have h42 : 4 / γ = 2 * (2 / γ) := by ring
  have hT : ∀ᶠ η  in 𝓝[>] 0,
      R (γ / 2 - θ : ℝ) * R (Q γ + θ : ℝ) *
           structureConstant P M γ μ (Q γ - θ) (γ / 2 + η) (2 / γ + θ)  =
        dualLC γ (γ / 2 - θ : ℝ) (γ / 2 + η : ℝ) (2 / γ + θ : ℝ) *
          R (γ / 2 + η : ℝ) *
             structureConstant P M γ μ (γ / 2 - θ) (Q γ - η) (2 / γ + θ)  := by
    filter_upwards [hRev, Ioo_mem_nhdsGT (lt_min (by linarith) (by linarith) : 0 < min (γ / 2) (4 / γ - γ))] with η hRa hη
    exact tkea P X M hγ hγ2 hμ hX hM hSeed hShiftGluing hhR hRm hBR hRv hθ₁ hθ₂ hη.1
      (lt_of_lt_of_le hη.2 (by simp)) (lt_of_lt_of_le hη.2 (by simp)) hRe hRx
      hRa hg₁
  -- the left side
  have hL : Tendsto (fun η : ℝ => (η : ℂ) * (R ((γ / 2 - θ : ℝ) : ℂ) * R ((Q γ + θ : ℝ) : ℂ) *
      (structureConstant P M γ μ (Q γ - θ) (γ / 2 + η) (2 / γ + θ) : ℂ))) (𝓝[>] 0)
      (𝓝 (R ((γ / 2 - θ : ℝ) : ℂ) * R ((Q γ + θ : ℝ) : ℂ) * 2)) := by
    have h1c := (Complex.continuous_ofReal.tendsto _).comp (tendsto_mul_structureConstant_chargeZero (a := Q γ - θ) (b := γ / 2) (c := 2 / γ + θ) hγ hγ2 hX hM hμ (by grind) (by linarith) (by linarith) (by linarith))
    refine ((tendsto_const_nhds (x := R _ * R _)).mul h1c).congr' (Eventually.of_forall fun η => ?_)
    simp only [Function.comp_apply]
    push_cast
    ring
  -- the right side
  have hRt : Tendsto (fun η : ℝ => (η : ℂ) *
      (dualLC γ ((γ / 2 - θ : ℝ) : ℂ) ((γ / 2 + η : ℝ) : ℂ) ((2 / γ + θ : ℝ) : ℂ) *
        R ((γ / 2 + η : ℝ) : ℂ) *
          (structureConstant P M γ μ (γ / 2 - θ) (Q γ - η) (2 / γ + θ) : ℂ))) (𝓝[>] 0)
      (𝓝 ( -(1 / (γ : ℂ)) * lFun (dualArg₁ γ ((γ / 2 - θ : ℝ) : ℂ)) *
        lFun (1 + 4 / (γ : ℂ) ^ 2) * (lFun (1 - 2 * θ / γ))⁻¹  *
        (2 * (μ * Real.pi : ℂ) * R γ /
          ((γ : ℂ) * (lFun (- (γ : ℂ) ^ 2  / 4) * lFun ((γ : ℂ) ^ 2 / 4)))) *  -4 )) := by
    have h3 := tendsto_mul_reflection_pole (μ := μ) hγ hγ2 hRγ hshift
    have h2 := structureConstant_lastone_limit hγ hγ2 hμ (γ / 2 - θ) hX hM ⟨by linarith, lt_min (by linarith) (by linarith)⟩
    have h2c := (Complex.continuous_ofReal.tendsto _).comp (by
        rw [show Q γ - (γ / 2 - θ) = 2 / γ + θ by rw [hQ]; ring] at h2
        exact h2)
    have h := ((show Tendsto (fun η : ℝ => dualLC γ ((γ / 2 - θ : ℝ) : ℂ) ((γ / 2 + η : ℝ) : ℂ) ((2 / γ + θ : ℝ) : ℂ) / η) (𝓝[>] 0) (𝓝 (-(1 / (γ : ℂ)) * lFun (dualArg₁ γ ((γ / 2 - θ : ℝ) : ℂ)) * lFun (1 + 4 / (γ : ℂ) ^ 2) * (lFun (1 - 2 * θ / γ))⁻¹)) by
        have hG1 : ContinuousAt Complex.Gamma 1 := (analyticAt_Gamma_ofReal_pos (by positivity)).continuousAt
        -- the factors as functions of `η`
        have hlim : Tendsto (fun η : ℝ => _ *
            lFun _ * _⁻¹ *
              (_ * Complex.Gamma _ * (Complex.Gamma (1 - η / γ))⁻¹)) _
            (𝓝 (lFun (dualArg₁ γ ((γ / 2 - θ : ℝ) : ℂ)) * _ *
              _ * (-(1 / (γ : ℂ)) * 1 * 1))) :=
          ((tendsto_const_nhds.mul (by
            have h0 := Complex.continuous_ofReal.tendsto (0 : ℝ)
            rw [Complex.ofReal_zero] at h0
            have h := (show AnalyticAt ℂ (fun s : ℂ => lFun (1 + 4 / (γ : ℂ) ^ 2 - 2 * s / γ)) 0 by
                refine analyticAt_lFun_comp (f := fun s : ℂ => 1 + 4 / (γ : ℂ) ^ 2 - 2 * s / γ) _ (by fun_prop) ?_
                convert (analyticAt_Gamma_ofReal_pos (show (0 : ℝ) < 1 + 4 / γ ^ 2 by positivity)) using 1
                simp).continuousAt.tendsto.comp h0
            simp at h
            assumption)).mul (by
            have h0 := Complex.continuous_ofReal.tendsto (0 : ℝ)
            rw [Complex.ofReal_zero] at h0
            have h := (show AnalyticAt ℂ (fun s : ℂ => (lFun (1 - (2 * θ + s) / γ))⁻¹) 0 by
                refine analyticAt_inv_lFun_comp (f := fun s : ℂ => 1 - (2 * θ + s) / γ) _ (by fun_prop) ?_
                convert (analyticAt_Gamma_ofReal_pos (show (0 : ℝ) < 2 * θ / γ by positivity)) using 1
                simp).continuousAt.tendsto.comp h0
            simp at h
            assumption)).mul ((tendsto_const_nhds.mul (by
            have h0 := (show Continuous fun η : ℝ => (1 : ℂ) + η / γ by fun_prop).tendsto 0
            simp at h0
            have h := hG1.tendsto.comp h0
            rwa [Complex.Gamma_one] at h)).mul (by
            have h0 := (show Continuous fun η : ℝ => (1 : ℂ) - η / γ by fun_prop).tendsto 0
            simp at h0
            have h := (hG1.tendsto.comp h0).inv₀ (by simp)
            simp_all))
        rw [show lFun _ * lFun _ *
            (lFun _)⁻¹ * (-(1 / (γ : ℂ)) * 1 * 1) = -(1 / (γ : ℂ)) *
              lFun _ * lFun (1 + 4 / (γ : ℂ) ^ 2) *
                (lFun (1 - 2 * θ / γ))⁻¹ by ring] at hlim
        refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with η hη
        set u : ℂ := η / γ with hu
        have hu0  := div_ne_zero (Complex.ofReal_ne_zero.mpr hη.ne') (Complex.ofReal_ne_zero.mpr hγ.ne')
        have h₂ : dualArg₂ γ (γ / 2 + η : ℝ) = 1 + 4 / γ ^ 2 - 2 * η / γ := by
          unfold dualArg₂
          push_cast
          grind
        have h₃ : dualArg₃ γ ((γ / 2 - θ : ℝ) : ℂ) ((γ / 2 + η : ℝ) : ℂ) ((2 / γ + θ : ℝ) : ℂ) =
            1 - (2 * θ + η) / γ := by
          unfold dualArg₃
          push_cast
          ring
        have h₄ : dualArg₄ γ ((γ / 2 - θ : ℝ) : ℂ) ((γ / 2 + η : ℝ) : ℂ) ((2 / γ + θ : ℝ) : ℂ) = -u := by
          unfold dualArg₄
          rw [hu]
          push_cast
          ring
        have hl₄ : (lFun (-u))⁻¹ = Complex.Gamma (1 + u) * (Complex.Gamma (-u))⁻¹ := by
          unfold lFun
          grind
        have hΓu : (Complex.Gamma (-u))⁻¹ = -u * (Complex.Gamma (1 - u))⁻¹ := by
          rw [show (1 : ℂ) - u = -u + 1 by ring, Complex.Gamma_add_one _ (neg_ne_zero.mpr hu0), mul_inv,
            ← mul_assoc, mul_inv_cancel₀ (neg_ne_zero.mpr hu0), one_mul]
        unfold dualLC
        grind).mul h3).mul h2c
    simp only [Complex.ofReal_neg, Complex.ofReal_ofNat] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    have hηc  := Complex.ofReal_ne_zero.mpr hη.ne'
    simp only [Function.comp_apply]
    push_cast
    field_simp
  exact tendsto_nhds_unique hL (hRt.congr' (hT.mono fun η h => by simp only [h]))

end DOZZ.Proofs
