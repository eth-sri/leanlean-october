module

public import DOZZ.ShiftEquations.DualR.SegFactors
public import DOZZ.ShiftEquations.DualR.DualL
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import DOZZ.Statements.Complex.RealUpperTail
import DOZZ.Brownian.Reflection.WitnessIndependence
import DOZZ.Brownian.Reflection.RtheorIdentification
import DOZZ.Correlations.Analytic.StructureConstantHolomorphic
import DOZZ.ShiftEquations.Strip.Representative
public import DOZZ.ShiftEquations.DualR.FirstShiftFull
import DOZZ.ShiftEquations.DualR.Segment
import DOZZ.ShiftEquations.Strip.OriginLimit
import DOZZ.Statements.FourPoint.DualCrossingL
public import DOZZ.Hypergeom.ODE.PathLift
public import DOZZ.ShiftEquations.DualR.ShiftGood
public import DOZZ.ShiftEquations.Gluing.BandLine
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory Filter Topology Set

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ}
  {γ μ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
  {ε α α' : ℝ}
  (hSeed : ∀ α ε α' : ℝ, α < Q γ → ε < Q γ → α' < Q γ → 2 * Q γ + 2 / γ < α + ε + α' → ∃ Bε Bα : Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ, IsSourceLateralProjection P X γ M Z ∧ IsReflectionData P γ ε Bε Z ∧ IsReflectionData P γ α Bα Z ∧ reflectionR P γ μ ε Bε Z * structureConstant P M γ μ (2 * Q γ - ε - 2 / γ) α α' = dualCrossingL γ ε α α' * reflectionR P γ μ α Bα Z * structureConstant P M γ μ ε (2 * Q γ - α - 2 / γ) α')
  {hR : ℝ} (hhR : 0 < hR) {R : ℂ → ℂ} (hRm : MeromorphicOn R (horizontalStrip hR))
  {BR : ℝ → Ω → BrownianPath × BrownianPath} {ZR : Ω → Measure ℝ}

include hγ hγ2 hμ hX hM hSeed hhR hRm

/-- **The shifted second dual seed at one point.** -/
theorem starG_point (hShiftGluing : ∀ η ,  0 < η ∧ Q γ - 2 * η > γ  → ∀ α₂ α₃ ,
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
                    C (z - γ / 2) ) (hBR : ∀ α , γ / 2 < α → α < Q γ → IsReflectionData P γ α (BR α) ZR) (hRv : ∀ α , γ / 2 < α → α < Q γ → R α =  reflectionR P γ μ α (BR α) ZR ) (h₁ : ExtendedSeiberg3 γ (2 * Q γ - ε - 2 / γ) α α') (h₂ : ExtendedSeiberg3 γ ε (2 * Q γ - α - 2 / γ) α') (h₃ : ExtendedSeiberg3 γ (2 * Q γ - ε - 2 / γ - γ) α α') (hRε : AnalyticAt ℂ R ε) (hRα : AnalyticAt ℂ R α) (hs₁ : AnalyticAt ℂ Complex.Gamma (sExp γ (2 * Q γ - ε - 2 / γ) α α')) (hs₂ : AnalyticAt ℂ Complex.Gamma (sExp γ ε (2 * Q γ - α - 2 / γ) α')) (hs₃ : AnalyticAt ℂ Complex.Gamma (sExp γ (2 * Q γ - ε - 2 / γ - γ) α α')) (g₁ : AnalyticAt ℂ Complex.Gamma (dualArg₁ γ ε)) (g₂ : AnalyticAt ℂ Complex.Gamma (dualArg₂ γ α)) (g₃ : AnalyticAt ℂ Complex.Gamma (1 - dualArg₃ γ ε α α')) (g₄ : AnalyticAt ℂ Complex.Gamma (1 - dualArg₄ γ ε α α')) (hA : ShiftCoeffGood γ ((2 * Q γ - ε - 2 / γ : ℝ) - γ / 2) α α') :
    R ε * (-(1 / (Real.pi * μ)) *
        shiftCoeffA γ (γ / 2) ((2 * Q γ - ε - 2 / γ : ℝ) - γ / 2) α α' *
           structureConstant P M γ μ (2 * Q γ - ε - 2 / γ - γ) α α' ) =
      dualLC γ ε α α' * R α *  structureConstant P M γ μ ε (2 * Q γ - α - 2 / γ) α'  := by
  rw [← firstShift_full hγ hμ hγ2 hX hM h₁ h₃ hs₁ hs₃ hA hShiftGluing]
  obtain ⟨V₃, hV₃, hV₃mem, f₃, hf₃, hf₃eq⟩ :=
    unitVolumeStructureConstant_holomorphic_near_extended_domain hX hγ hγ2 hM
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγh : γ / 2 < 2 / γ := by
    rw [div_lt_div_iff₀ (by norm_num) hγ]
    nlinarith
  have h2γ : 0 < 2 / γ := by positivity
  have h42 : 4 / γ = 2 * (2 / γ) := by ring
  -- the seed point
  set e₀ : ℝ := Q γ - γ / 12 with he₀
  have hq₀₁ : ExtendedSeiberg3 γ (2 * Q γ - e₀ - 2 / γ) e₀ e₀ :=
    extendedSeiberg3_of_lt hγ (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  have hq₀₂ : ExtendedSeiberg3 γ e₀ (2 * Q γ - e₀ - 2 / γ) e₀ :=
    extendedSeiberg3_of_lt hγ (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  set U : Set ℂ :=  segC e₀ ε ⁻¹' horizontalStrip hR ∩ segC e₀ α ⁻¹' horizontalStrip hR  ∩
    (segT (2 * Q γ - e₀ - 2 / γ) (2 * Q γ - ε - 2 / γ) e₀ α e₀ α' ⁻¹' V₃ ∩
      segT e₀ ε (2 * Q γ - e₀ - 2 / γ) (2 * Q γ - α - 2 / γ) e₀ α' ⁻¹' V₃) with hU
  set F : ℂ → ℂ := fun t => R (segC e₀ ε t) *
    structureConstantH f₃ γ μ (segT (2 * Q γ - e₀ - 2 / γ) (2 * Q γ - ε - 2 / γ) e₀ α e₀ α' t)
    with hF
  set G : ℂ → ℂ := fun t => dualLC γ (segC e₀ ε t) (segC e₀ α t) (segC e₀ α' t) *
    R (segC e₀ α t) *
      structureConstantH f₃ γ μ (segT e₀ ε (2 * Q γ - e₀ - 2 / γ) (2 * Q γ - α - 2 / γ) e₀ α' t)
    with hG
  have hGm : MeromorphicOn G U := fun t ht =>
    ((meromorphicAt_dualLC_comp (analyticAt_segC e₀ ε t) (analyticAt_segC e₀ α t)
      (analyticAt_segC e₀ α' t)).fun_mul (segR_meromorphicOn (a₀ := e₀) (a₁ := α) hRm t ht.1.2)).fun_mul
      (segH_meromorphicOn (a₀ := e₀) (a₁ := ε) (c₀ := e₀) (c₁ := α') hV₃ hf₃ hμ t ht.2.2)
  have hstart : ∀ᶠ t : ℝ in 𝓝[>] 0, F t = G t := by
    filter_upwards [eventually_segC_mem (b := ε) (N := Iio _) _ isOpen_Iio (show e₀ < Q γ by linarith),
      eventually_segC_mem (b := α) (N := Iio _) _ isOpen_Iio (show e₀ < Q γ by linarith),
      eventually_segC_mem (b := α') (N := Iio _) _ isOpen_Iio (show e₀ < Q γ by linarith),
      (eventually_segC_mem (a := e₀ + e₀ + e₀) (b := ε + α + α')
(N := Ioi _) isOpen_Ioi (show 2 * Q γ + 2 / γ < e₀ + e₀ + e₀ by linarith)), Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t hεt hαt hα't hst ht
    simp at hεt hαt hα't hst
    set εt : ℝ := e₀ + t * (ε - e₀) with hεt'
    set αt : ℝ := e₀ + t * (α - e₀) with hαt'
    set α't : ℝ := e₀ + t * (α' - e₀) with hα't'
    obtain ⟨Bε, Bα, Z, -, hBε, hBα, hseed⟩ := hSeed αt εt α't hαt hεt hα't (by
        have e : e₀ + e₀ + e₀ + t * (ε + α + α' - (e₀ + e₀ + e₀)) = αt + εt + α't := by
          rw [hεt', hαt', hα't']
          ring
        linarith)
    simp only [hF, hG]
    rw [segH_ofReal hμ hf₃eq (extendedSeiberg3_segment hγ hq₀₁ h₁ ht.1.le ht.2.le), segH_ofReal hμ hf₃eq (extendedSeiberg3_segment hγ hq₀₂ h₂ ht.1.le ht.2.le), segC_ofReal, segC_ofReal,
      segC_ofReal, show ∀ (ε α α' : ℝ), dualLC γ ε α α' = (dualCrossingL γ ε α α' : ℂ) by
        intro ε α α'
        have hγc  := Complex.ofReal_ne_zero.mpr hγ.ne'
        unfold dualLC dualCrossingL
        rw [show dualArg₁ γ ε = ((gaussParameterC γ (2 / γ) ε - 1 : ℝ) : ℂ) by
            unfold dualArg₁ gaussParameterC
            push_cast
            ring, show dualArg₂ γ α = ((gaussParameterC γ (2 / γ) ε - gaussParameterA γ (2 / γ) α ε α' -
            gaussParameterB γ (2 / γ) α ε α' + 1 : ℝ) : ℂ) by
            unfold dualArg₂ gaussParameterC gaussParameterA gaussParameterB
            push_cast
            ring, show dualArg₃ γ ε α α' =
            (gaussParameterC γ (2 / γ) ε - gaussParameterA γ (2 / γ) α ε α' : ℝ) by
            unfold dualArg₃ gaussParameterC gaussParameterA Q
            push_cast
            grind, show dualArg₄ γ ε α α' =
            (gaussParameterC γ (2 / γ) ε - gaussParameterB γ (2 / γ) α ε α' : ℝ) by
            unfold dualArg₄ gaussParameterC gaussParameterB Q
            push_cast
            grind, lFun_real_argument, lFun_real_argument, lFun_real_argument, lFun_real_argument]
        simp, hRv _ (by linarith) hεt, hRv _ (by linarith) hαt,
      reflectionR_eq_of_isReflectionData hBε μ (hBR _ (by linarith) hεt),
      reflectionR_eq_of_isReflectionData hBα μ (hBR _ (by linarith) hαt),
      show 2 * Q γ - e₀ - 2 / γ + t * (2 * Q γ - ε - 2 / γ - (2 * Q γ - e₀ - 2 / γ)) =
        2 * Q γ - εt - 2 / γ by rw [hεt']; ring,
      show 2 * Q γ - e₀ - 2 / γ + t * (2 * Q γ - α - 2 / γ - (2 * Q γ - e₀ - 2 / γ)) =
        2 * Q γ - αt - 2 / γ by rw [hαt']; ring]
    exact_mod_cast hseed
  have hG1 : AnalyticAt ℂ G 1 := by
    refine ((analyticAt_dualLC_comp (analyticAt_segC e₀ ε 1) (analyticAt_segC e₀ α 1)
      (analyticAt_segC e₀ α' 1) ?_ ?_ ?_ ?_).mul (segR_analyticAt_one hRα)).mul
      (segH_analyticAt_one hV₃ hf₃ hμ (hV₃mem _ h₂) hs₂)
    · rwa [segC_one]
    · rwa [segC_one]
    · rwa [segC_one, segC_one, segC_one]
    · rwa [segC_one, segC_one, segC_one]
  have key := eq_at_one_of_segment (fun t h0 h1 =>
⟨⟨segC_mem_horizontalStrip (a₀ := e₀) (a₁ := ε) (t := t) hhR, segC_mem_horizontalStrip (a₀ := e₀) (a₁ := α) (t := t) hhR⟩,
segT_mem hγ hV₃mem hq₀₁ h₁ h0 h1, segT_mem hγ hV₃mem hq₀₂ h₂ h0 h1⟩ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t : ℂ) ∈ U) (fun t ht =>
           (segR_meromorphicOn   hRm t ht.1.1).fun_mul
             (segH_meromorphicOn     hV₃ hf₃ hμ t ht.2.1) : MeromorphicOn F U) hGm hstart ((segR_analyticAt_one hRε).mul
                                                          (segH_analyticAt_one hV₃ hf₃ hμ (hV₃mem _ h₁) hs₁)) hG1
  simp only [hG] at key
  rw [segH_one hμ hf₃eq h₁, segH_one hμ hf₃eq h₂, segC_one, segC_one, segC_one] at key
  assumption

omit hSeed

/-- **The shifted second dual seed near a good point of a continuous curve.** -/
theorem starG_eventually (hSeed : ∀ α ε α' , α < Q γ → ε < Q γ → α' < Q γ → 2 * Q γ + 2 / γ < α + ε + α' →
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
            ∃ h , 0 < h ∧ ∃ C R : ℂ → ℂ,
              MeromorphicOn C {z | |z.im| < h} ∧
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α , 2 * η < α → α < Q γ →
                C α =  structureConstant P M γ μ α α₂ α₃ ) ∧
              (∀ α , γ / 2 < α → α < Q γ →
                R α =  reflectionR P γ μ α (B α) Z ) ∧
              (∀ᶠ z in codiscrete ℂ, C z = R z * C (2 * Q γ - z)) ∧
               ∀ᶠ z in codiscrete ℂ,
                R (z + γ / 2) * C (2 * Q γ - z - γ / 2) =
                  -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ *
                    C (z - γ / 2) ) (hBR : ∀ α , γ / 2 < α → α < Q γ → IsReflectionData P γ α (BR α) ZR) (hRv : ∀ α , γ / 2 < α → α < Q γ → R α =  reflectionR P γ μ α (BR α) ZR ) {f₁ f₂ f₃ : ℝ → ℝ} (hc₁ : Continuous f₁) (hc₂ : Continuous f₂) (hc₃ : Continuous f₃) {t₀ : ℝ} (h₁ : ExtendedSeiberg3 γ (2 * Q γ - f₁ t₀ - 2 / γ) (f₂ t₀) (f₃ t₀)) (h₂ : ExtendedSeiberg3 γ (f₁ t₀) (2 * Q γ - f₂ t₀ - 2 / γ) (f₃ t₀)) (h₃ : ExtendedSeiberg3 γ (2 * Q γ - f₁ t₀ - 2 / γ - γ) (f₂ t₀) (f₃ t₀)) (hRε : AnalyticAt ℂ R (f₁ t₀)) (hRα : AnalyticAt ℂ R (f₂ t₀)) (hs₁ : AnalyticAt ℂ Complex.Gamma (sExp γ (2 * Q γ - f₁ t₀ - 2 / γ) (f₂ t₀) (f₃ t₀))) (hs₂ : AnalyticAt ℂ Complex.Gamma (sExp γ (f₁ t₀) (2 * Q γ - f₂ t₀ - 2 / γ) (f₃ t₀))) (hs₃ : AnalyticAt ℂ Complex.Gamma
      (sExp γ (2 * Q γ - f₁ t₀ - 2 / γ - γ) (f₂ t₀) (f₃ t₀))) (g₁ : AnalyticAt ℂ Complex.Gamma (dualArg₁ γ (f₁ t₀))) (g₂ : AnalyticAt ℂ Complex.Gamma (dualArg₂ γ (f₂ t₀))) (g₃ : AnalyticAt ℂ Complex.Gamma (1 - dualArg₃ γ (f₁ t₀) (f₂ t₀) (f₃ t₀))) (g₄ : AnalyticAt ℂ Complex.Gamma (1 - dualArg₄ γ (f₁ t₀) (f₂ t₀) (f₃ t₀))) (hA : ShiftCoeffGood γ ((2 * Q γ - f₁ t₀ - 2 / γ : ℝ) - γ / 2) (f₂ t₀) (f₃ t₀)) :
    ∀ᶠ t in 𝓝 t₀, R (f₁ t) * (-(1 / (Real.pi * μ)) *
        shiftCoeffA γ (γ / 2) ((2 * Q γ - f₁ t - 2 / γ : ℝ) - γ / 2) (f₂ t) (f₃ t) *
           structureConstant P M γ μ (2 * Q γ - f₁ t - 2 / γ - γ) (f₂ t) (f₃ t) ) =
      dualLC γ (f₁ t) (f₂ t) (f₃ t) * R (f₂ t) *
         structureConstant P M γ μ (f₁ t) (2 * Q γ - f₂ t - 2 / γ) (f₃ t)  := by
  filter_upwards [
    eventually_extendedSeiberg3 (f₁ := fun t => 2 * Q γ - f₁ t - 2 / γ)
      (by fun_prop) hc₂.continuousAt hc₃.continuousAt h₁,
    eventually_extendedSeiberg3 (f₂ := fun t => 2 * Q γ - f₂ t - 2 / γ)
      hc₁.continuousAt (by fun_prop) hc₃.continuousAt h₂,
    eventually_extendedSeiberg3 (f₁ := fun t => 2 * Q γ - f₁ t - 2 / γ - γ)
      (by fun_prop) hc₂.continuousAt hc₃.continuousAt h₃,
    eventually_analyticAt_comp (φ := fun t => (f₁ t : ℂ)) (by fun_prop) hRε,
    eventually_analyticAt_comp (φ := fun t => (f₂ t : ℂ)) (by fun_prop) hRα,
    eventually_analyticAt_comp
      (φ := fun t => (sExp γ (2 * Q γ - f₁ t - 2 / γ) _ _ : ℂ))
      (by unfold sExp; fun_prop) hs₁,
    eventually_analyticAt_comp
      (φ := fun t => (sExp γ _ (2 * Q γ - f₂ t - 2 / γ) _ : ℂ))
      (by unfold sExp; fun_prop) hs₂,
    eventually_analyticAt_comp
      (φ := fun t => (sExp γ (2 * Q γ - f₁ t - 2 / γ - γ) _ _ : ℂ))
      (by unfold sExp; fun_prop) hs₃,
    eventually_analyticAt_comp (φ := fun t => dualArg₁ γ (f₁ t))
      (by unfold dualArg₁; fun_prop) g₁,
    eventually_analyticAt_comp (φ := fun t => dualArg₂ γ (f₂ t))
      (by unfold dualArg₂; fun_prop) g₂,
    eventually_analyticAt_comp (φ := fun t => 1 - dualArg₃ γ (f₁ t) (f₂ t) (f₃ t))
      (by unfold dualArg₃; fun_prop) g₃,
    eventually_analyticAt_comp (φ := fun t => 1 - dualArg₄ γ (f₁ t) (f₂ t) (f₃ t))
      (by unfold dualArg₄; fun_prop) g₄,
    eventually_shiftCoeffGood (f₁ := fun t => ((2 * Q γ - f₁ t - 2 / γ : ℝ) : ℂ) - γ / 2)
      (f₂ := fun t => (f₂ t : ℂ)) (f₃ := fun t => (f₃ t : ℂ)) (by fun_prop) (by fun_prop)
      (by fun_prop) hA]
    with t a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃
  apply starG_point <;> assumption

end DOZZ.Proofs
