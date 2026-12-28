module

public import DOZZ.ShiftEquations.DualR.FirstShiftFull
import DOZZ.ShiftEquations.Gluing.BandNear
import DOZZ.Brownian.Reflection.RtheorIdentification
import DOZZ.Brownian.Reflection.WitnessIndependence
import DOZZ.Correlations.Analytic.StructureConstantHolomorphic
import DOZZ.ShiftEquations.Strip.Representative
import DOZZ.Complex.Basic
import DOZZ.ShiftEquations.Gluing.BandLine
import DOZZ.ShiftEquations.Residual.Calibration
import DOZZ.ShiftEquations.Shift.Reflection
import DOZZ.ShiftEquations.Shift.ShiftGluing
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.ShiftEquations.DualR.SegFactors
public import DOZZ.ShiftEquations.DualR.Segment
public import DOZZ.ShiftEquations.DualR.ShiftGood
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.Complex.ComplexPolydisc

public section

open MeasureTheory Filter Topology Set

namespace DOZZ.Proofs

/-- **The reflected shift near `Q` from `DOZZ.structureConstant_reflected_shift_and_gluing`**, for a
strip-meromorphic `R` with the physical reflection values, at every real point of the near-`Q` box
where `R` is analytic. -/
theorem reflectedShift_nearQ_of_reflected_shift_and_gluing {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (M : Ω → Measure ℂ) {γ μ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) {η : ℝ} (hη : 0 < η ∧ Q γ - 2 * η > γ)
    (hShiftGluing : ∀ α₂ α₃ ,  Q γ - η < α₂ ∧ α₂ < Q γ  →  Q γ - η < α₃ ∧ α₃ < Q γ  →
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
                    C (z - γ / 2) )
    {hR : ℝ} (hhR : 0 < hR) {R : ℂ → ℂ} (hRm : MeromorphicOn R (horizontalStrip hR))
    {BR : ℝ → Ω → BrownianPath × BrownianPath} {ZR : Ω → Measure ℝ}
    (hBR : ∀ α , γ / 2 < α → α < Q γ → IsReflectionData P γ α (BR α) ZR)
    (hRv : ∀ α , γ / 2 < α → α < Q γ → R α =  reflectionR P γ μ α (BR α) ZR )
    (y b c : ℝ) (hy₁ : Q γ < y) (hy₂ : y < Q γ + γ) (hb₁ : Q γ - η < b) (hb₂ : b < Q γ)
    (hc₁ : Q γ - η < c) (hc₂ : c < Q γ) (hRy : AnalyticAt ℂ R y) :
    R y *  structureConstant P M γ μ (2 * Q γ - y) b c  = -(1 / (Real.pi * μ)) *
      shiftCoeffA γ (γ / 2) (y - γ / 2) b c *  structureConstant P M γ μ (y - γ) b c  := by
  obtain ⟨V₃, hV₃, hV₃mem, f₃, hf₃, hf₃eq⟩ :=
    unitVolumeStructureConstant_holomorphic_near_extended_domain hX hγ hγ2 hM
  obtain ⟨B, Z, -, hBd, h, hh, C, Rs, hCm, hRsm, hCv, hRsv, -, hrefl⟩ :=
    hShiftGluing b c ⟨hb₁, hb₂⟩ ⟨hc₁, hc₂⟩
  set h' : ℝ := min h hR with hh'
  have hh'pos  := lt_min hh hhR
  have hsub₁ : horizontalStrip h' ⊆ {z : ℂ | _ < h} := fun z hz =>
    lt_of_lt_of_le (show _ < h' from hz) (min_le_left _ _)
  have hsub₂ : horizontalStrip h' ⊆ horizontalStrip hR := fun z hz =>
    lt_of_lt_of_le (show _ < h' from hz) (min_le_right _ _)
  have hRsR : ∀ α : ℝ, _ → _ → Rs α = R α := fun α h1 h2 => by
    rw [hRsv α h1 h2, hRv α h1 h2,
      reflectionR_eq_of_isReflectionData (hBR α h1 h2) μ (hBd α h1 h2)]
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have h42 : 4 / γ = 2 * (2 / γ) := by ring
  have hgood : ShiftCoeffGood γ (y - _) b c :=
    shiftCoeffGood_of_lt hγ (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  have hAy  :=
    analyticAt_shiftCoeffA_comp   
      analyticAt_id analyticAt_const analyticAt_const hgood
  have hb : Q γ - η < b ∧ b < Q γ := ⟨hb₁, hb₂⟩
  have hc : Q γ - η < c ∧ c < Q γ := ⟨hc₁, hc₂⟩
  have hCm  :=  hCm.mono_set hsub₁ 
  have hRsm  :=  hRsm.mono_set hsub₁ 
  have hRm : MeromorphicOn R (horizontalStrip (min h hR)) :=  hRm.mono_set hsub₂ 
  obtain ⟨hη0, hηγ⟩ := hη
  set g : ℂ → ℂ := fun z => structureConstantH f₃ γ μ (tripleFirst b c z) with hg
  set z₀ : ℂ := (y : ℂ) - γ / 2 with hz₀
  have hg₁ := eventuallyEq_structureConstantH_of_physical (x := 2 * Q γ - y) hγ hγ2 hμ ⟨hη0, hηγ⟩ hb hc hV₃ hV₃mem hf₃ (by linarith) (by linarith) hf₃eq hh'pos hCm hCv
  have hg₂ := eventuallyEq_structureConstantH_of_physical (x := y - γ) hγ hγ2 hμ ⟨hη0, hηγ⟩ hb hc hV₃ hV₃mem hf₃ (by linarith) (by linarith) hf₃eq hh'pos hCm hCv
  have hval : ∀ t : ℝ, 2 * η < t → t < Q γ → g t = (structureConstant P M γ μ t b c : ℂ) :=
    fun t h1 h2 => by
      change structureConstantH f₃ γ μ _ = _
      rw [tripleFirst_ofReal]
      exact structureConstantH_complexify hμ (hf₃eq _ (extendedSeiberg3_slice hγ hγ2 ⟨hη0, hηγ⟩ hb hc
                                                                                 (lt_of_lt_of_le' h1 (by
                                                                                   grind)) h2 : ExtendedSeiberg3 γ t b c))
  -- the two reflection germs agree on the strip
  have hRR : Rs =ᶠ[𝓝[≠] (y : ℂ)] R := by
    set x₀ : ℝ := (γ / 2 + Q γ) / 2 with hx₀
    exact ShiftGluing.meromorphicOn_eventuallyEq_of_frequently hRsm hRm
      (isPreconnected_horizontalStrip (h := min h hR))
      (by change _ <  min h hR ; simpa using hh'pos)
      (by change _ <  min h hR ; simpa using hh'pos)
      ((tendsto_ofReal_nhdsNE x₀).frequently (eventually_nhdsWithin_of_eventually_nhds (eventually_of_mem (Ioo_mem_nhds (by rw [hx₀]; linarith) (by rw [hx₀]; linarith))
                                                      fun t ht => hRsR t ht.1 ht.2)).frequently)
  have hrel : ∀ᶠ z in 𝓝[≠] z₀, R (z + γ / 2) * g (2 * Q γ - z - γ / 2) =
      -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z b c * g (z - γ / 2) := by
    have e₁ : ∀ᶠ z in _, C _ = g _ :=
      eventually_comp_reflect (z := z₀) _
        (by rwa [show 2 * (Q γ : ℂ) - γ / 2 - z₀ = ((2 * Q γ - y : ℝ) : ℂ) by
              simp [hz₀]])
    have e₂ : ∀ᶠ z in 𝓝[≠] z₀, C _ = g _ :=
      ShiftGluing.eventually_comp_sub (z := z₀) (by rwa [show z₀ - (γ : ℂ) / 2 = ((y - γ : ℝ) : ℂ) by rw [hz₀]; push_cast; ring])
    filter_upwards [(eventually_codiscrete_iff_forall_eventually_nhdsNE.mp hrefl) z₀,  ShiftGluing.eventually_comp_add (z := z₀) (by rwa [hz₀, sub_add_cancel]) , e₁, e₂]
      with z h0 h1 h2 h3
    grind
  have hpt := eq_of_eventuallyEq_nhdsNE_of_continuousAt hrel
    (by
      have hRc : ContinuousAt R (z₀ + γ / 2) := by
        rw [hz₀, sub_add_cancel]
        exact hRy.continuousAt
      have hgc : ContinuousAt g (2 * Q γ - z₀ - γ / 2) := by
        rw [show 2 * (Q γ : ℂ) - z₀ - γ / 2 = ((2 * Q γ - y : ℝ) : ℂ) by
          rw [hz₀]; push_cast; ring]
        exact (analyticAt_structureConstantH_slice hγ hγ2 hμ ⟨hη0, hηγ⟩ hb hc hV₃ hV₃mem hf₃
    (x := 2 * Q γ - y) (by linarith) (by linarith)).continuousAt
      fun_prop)
    (by
      have hg' : ContinuousAt g (z₀ - γ / 2) := by
        rw [show z₀ - (γ : ℂ) / 2 = ((y - γ : ℝ) : ℂ) by rw [hz₀]; push_cast; ring]
        exact (analyticAt_structureConstantH_slice hγ hγ2 hμ ⟨hη0, hηγ⟩ hb hc hV₃ hV₃mem hf₃
    (x := y - γ) (by linarith) (by linarith)).continuousAt
      exact (continuousAt_const.mul hAy.continuousAt).mul
        (by fun_prop))
  rw [hz₀, sub_add_cancel,
    show 2 * (Q γ : ℂ) - ((y : ℂ) - γ / 2) - γ / 2 = ((2 * Q γ - y : ℝ) : ℂ) by push_cast; ring,
    show (y : ℂ) - γ / 2 - γ / 2 = ((y - γ : ℝ) : ℂ) by push_cast; ring,
    hval _ (by linarith) (by linarith), hval _ (by linarith) (by linarith)]
    at hpt
  assumption

/-- **The reflected shift on the two-triple extended domain**, from
`DOZZ.structureConstant_reflected_shift_and_gluing`: for a strip-meromorphic `R` with the physical
reflection values, at every real `(x, b, c)` with `(2Q - x, b, c)` and `(x - γ, b, c)` in the
extended Seiberg domain, `R` analytic at `x`, `Γ` analytic at both `s`-parameters and the shift
coefficient analytic. -/
theorem reflectedShift_full {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} {γ μ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) (hShiftGluing : ∀ η ,  0 < η ∧ Q γ - 2 * η > γ  → ∀ α₂ α₃ ,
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
                    C (z - γ / 2) ) {hR : ℝ} (hhR : 0 < hR) {R : ℂ → ℂ} (hRm : MeromorphicOn R (horizontalStrip hR)) {BR : ℝ → Ω → BrownianPath × BrownianPath} {ZR : Ω → Measure ℝ} (hBR : ∀ α , γ / 2 < α → α < Q γ → IsReflectionData P γ α (BR α) ZR) (hRv : ∀ α , γ / 2 < α → α < Q γ → R α =  reflectionR P γ μ α (BR α) ZR ) {x b c : ℝ} (h₁ : ExtendedSeiberg3 γ (2 * Q γ - x) b c) (h₂ : ExtendedSeiberg3 γ (x - γ) b c) (hRx : AnalyticAt ℂ R x) (hs₁ : AnalyticAt ℂ Complex.Gamma (sExp γ (2 * Q γ - x) b c)) (hs₂ : AnalyticAt ℂ Complex.Gamma (sExp γ (x - γ) b c)) (hA : ShiftCoeffGood γ (x - γ / 2) b c) :
    R x *  structureConstant P M γ μ (2 * Q γ - x) b c  = -(1 / (Real.pi * μ)) *
      shiftCoeffA γ (γ / 2) (x - γ / 2) b c *  structureConstant P M γ μ (x - γ) b c  := by
  obtain ⟨V₃, hV₃, hV₃mem, f₃, hf₃, hf₃eq⟩ :=
    unitVolumeStructureConstant_holomorphic_near_extended_domain hX hγ hγ2 hM
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγh : γ / 2 < 2 / γ := by
    gcongr
  have h42 : 4 / γ = 2 * (2 / γ) := by ring
  set η₀ : ℝ := (Q γ - γ) / 4 with hη₀
  have hη : 0 < η₀ ∧ Q γ - 2 * η₀ > γ := ⟨by linarith, by linarith⟩
  have hbox := reflectedShift_nearQ_of_reflected_shift_and_gluing P X M hγ hγ2 hμ hX hM hη (hShiftGluing η₀ hη) hhR hRm hBR hRv
  -- a start point where `R` is analytic
  set x₁ : ℝ := Q γ + γ / 2 with hx₁
  obtain ⟨u, hu, hRu⟩ : ∃ u , u ∈ Ioo _ _ ∧
      AnalyticAt ℂ R ((x₁ + u : ℝ) : ℂ) := by
    have hmer  := hRm _ (ofReal_mem_horizontalStrip hhR x₁)
    have hev := eventually_analyticAt_affine hmer (a := 1) one_ne_zero
    have hI : Ioo (-(γ / 4)) (γ / 4) ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
    obtain ⟨u, hu1, hu2⟩ := (hev.and (nhdsWithin_le_nhds hI)).exists
    exact ⟨u, hu2, by simpa using hu1⟩
  set x₀ : ℝ := x₁ + u with hx₀
  set b₀ : ℝ := Q γ - η₀ / 2 with hb₀
  have hx₀1 : Q γ < x₀ := by grind
  have hx₀2 : x₀ < Q γ + γ := by grind
  have hb₀1 : Q γ - η₀ < b₀ := by linarith
  have hb₀2 : b₀ < Q γ := by linarith
  have hq₀₁ : ExtendedSeiberg3 γ (2 * Q γ - x₀) b₀ b₀ :=
    extendedSeiberg3_of_lt hγ (by linarith) hb₀2 hb₀2 (by linarith) (by linarith) (by linarith)
      (by linarith)
  have hq₀₂ : ExtendedSeiberg3 γ (x₀ - γ) b₀ b₀ :=
    extendedSeiberg3_of_lt hγ (by linarith) hb₀2 hb₀2 (by linarith) (by linarith) (by linarith)
      (by linarith)
  set U : Set ℂ := segC x₀ x ⁻¹' horizontalStrip hR ∩
    (segT (2 * Q γ - x₀) (2 * Q γ - x) b₀ b b₀ c ⁻¹' V₃ ∩
      segT (x₀ - γ) (x - γ) b₀ b b₀ c ⁻¹' V₃) with hU
  set F : ℂ → ℂ := fun t => R (segC x₀ x t) *
    structureConstantH f₃ γ μ (segT (2 * Q γ - x₀) (2 * Q γ - x) b₀ b b₀ c t) with hF
  set G : ℂ → ℂ := fun t => -(1 / (Real.pi * μ)) *
    shiftCoeffA γ (γ / 2) (segC x₀ x t - γ / 2) (segC b₀ b t) (segC b₀ c t) *
      structureConstantH f₃ γ μ (segT (x₀ - γ) (x - γ) b₀ b b₀ c t) with hG
  have hGm : MeromorphicOn G U := fun t ht =>
    (MeromorphicAt.const _ t |>.fun_mul (meromorphicAt_shiftCoeffA_comp
       ((analyticAt_segC x₀ x t).sub analyticAt_const)
      (analyticAt_segC b₀ b t) (analyticAt_segC b₀ c t))).fun_mul
      (segH_meromorphicOn (b₀ := b₀) (b₁ := b) (c₀ := b₀) (c₁ := c) hV₃ hf₃ hμ t ht.2.2)
  have hstart : ∀ᶠ t : ℝ in 𝓝[>] 0, F t = G t := by
    filter_upwards [eventually_segC_mem (b := x) _ isOpen_Ioo ⟨hx₀1, hx₀2⟩,
      eventually_segC_mem (b := b) _ isOpen_Ioo ⟨hb₀1, hb₀2⟩, eventually_segC_mem (b := c) _ isOpen_Ioo ⟨hb₀1, hb₀2⟩,
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),  by
        have hev := (show ContinuousAt (fun t : ℝ => ((x₀ + t * (x - x₀) : ℝ) : ℂ)) 0 by fun_prop).preimage_mem_nhds (by rw [show ((x₀ + 0 * (x - x₀) : ℝ) : ℂ) = (x₀ : ℂ) by simp]; exact hRu.eventually_analyticAt)
        exact nhdsWithin_le_nhds hev ] with t hxt hbt hct ht hRt
    simp only [hF, hG]
    rw [segH_ofReal hμ hf₃eq (extendedSeiberg3_segment hγ hq₀₁ h₁ ht.1.le ht.2.le), segH_ofReal hμ hf₃eq (extendedSeiberg3_segment hγ hq₀₂ h₂ ht.1.le ht.2.le), segC_ofReal, segC_ofReal,
      segC_ofReal, show x₀ - γ + t * (x - γ - (x₀ - γ)) = x₀ + t * (x - x₀) - γ by ring,
      show 2 * Q γ - x₀ + t * (2 * Q γ - x - (2 * Q γ - x₀)) = 2 * Q γ - (x₀ + t * (x - x₀)) by
        ring]
    exact (fun y b' c' hy₁ hy₂ hb₁ hb₂ hc₁ hc₂ => hbox y b' c' hy₁ hy₂ hb₁ hb₂ hc₁ hc₂) _ _ _ hxt.1 hxt.2 hbt.1 hbt.2 hct.1 hct.2 hRt
  have key := eq_at_one_of_segment (fun t h0 h1 =>
⟨segC_mem_horizontalStrip (a₀ := x₀) (a₁ := x) (t := t) hhR, segT_mem hγ hV₃mem hq₀₁ h₁ h0 h1,
segT_mem hγ hV₃mem hq₀₂ h₂ h0 h1⟩ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t : ℂ) ∈ U) (fun t ht =>
           (segR_meromorphicOn (a₀ := x₀) (a₁ := x) hRm t ht.1).fun_mul
             (segH_meromorphicOn (b₀ := b₀) (b₁ := b) (c₀ := b₀) (c₁ := c) hV₃ hf₃ hμ t ht.2.1) : MeromorphicOn F U) hGm hstart ((segR_analyticAt_one hRx).mul
                                                          (segH_analyticAt_one hV₃ hf₃ hμ (hV₃mem _ h₁) hs₁)) (by
      refine (analyticAt_const.mul (analyticAt_shiftCoeffA_comp
        (f₁ := fun t => segC x₀ x t - γ / 2)
        ((analyticAt_segC x₀ x 1).sub analyticAt_const) (analyticAt_segC b₀ b 1)
        (analyticAt_segC b₀ c 1) ?_)).mul
        (segH_analyticAt_one hV₃ hf₃ hμ (hV₃mem ![x - γ, b, c] h₂) hs₂)
      grind [segC_one])
  simp only [hG] at key
  rw [segH_one hμ hf₃eq h₁, segH_one hμ hf₃eq h₂, segC_one, segC_one, segC_one] at key
  assumption

end DOZZ.Proofs
