module

public import DOZZ.ShiftEquations.DualR.SegFactors
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import DOZZ.Statements.Complex.RealUpperTail
import DOZZ.ShiftEquations.Gluing.BandNear
import DOZZ.Brownian.Reflection.RtheorIdentification
import DOZZ.Correlations.Analytic.StructureConstantHolomorphic
import DOZZ.ShiftEquations.Strip.Representative
import DOZZ.Complex.Basic
import DOZZ.ShiftEquations.Gluing.BandLine
import DOZZ.ShiftEquations.Residual.Calibration
import DOZZ.ShiftEquations.Shift.Reflection
import DOZZ.ShiftEquations.Shift.ShiftGluing
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.ShiftEquations.DualR.Segment
public import DOZZ.ShiftEquations.DualR.ShiftGood
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Correlations.ComplexifyNCharges

public section

open MeasureTheory Filter Topology Set

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ}
  {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) (hγ2 : γ < 2) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
  {x b c : ℝ} (h₁ : ExtendedSeiberg3 γ x b c) (h₂ : ExtendedSeiberg3 γ (x - γ) b c)
  (hs₁ : AnalyticAt ℂ Complex.Gamma (sExp γ x b c : ℂ))
  (hs₂ : AnalyticAt ℂ Complex.Gamma (sExp γ (x - γ) b c : ℂ))
  (hA : ShiftCoeffGood γ ((x : ℂ) - γ / 2) b c)

include hγ hμ h₁ h₂ hs₁ hs₂ hA

/-- **Continuation of the first structure shift from a box.** If the first structure shift holds
at every real point of an open box containing a point `(x₀, b₀, c₀)` of the two-triple extended
domain, then it holds at every real point `(x, b, c)` of that domain where `Γ` is analytic at both
`s`-parameters and `ShiftCoeffGood` holds. -/
theorem firstShift_of_box {V₃ : Set (Fin 3 → ℂ)} (hV₃ : IsOpen V₃) (hV₃mem : ∀ α , ExtendedSeiberg3 γ (α 0) (α 1) (α 2) → complexifyNCharges α ∈ V₃) {f₃ : (Fin 3 → ℂ) → ℂ} (hf₃ : DifferentiableOn ℂ f₃ V₃) (hf₃eq : ∀ α , ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      f₃ (complexifyNCharges α) =  unitVolumeStructureConstant P M γ (α 0) (α 1) (α 2) ) {xl xu bl bu cl cu : ℝ} (hbox : ∀ y b' c' , xl < y → y < xu → bl < b' → b' < bu → cl < c' → c' < cu →
       structureConstant P M γ μ y b' c'  = -(1 / (Real.pi * μ)) *
        shiftCoeffA γ (γ / 2) (y - γ / 2) b' c' *  structureConstant P M γ μ (y - γ) b' c' ) {x₀ b₀ c₀ : ℝ} (hx₀ : x₀ ∈ Ioo xl xu) (hb₀ : b₀ ∈ Ioo bl bu) (hc₀ : c₀ ∈ Ioo cl cu) (hq₀₁ : ExtendedSeiberg3 γ x₀ b₀ c₀) (hq₀₂ : ExtendedSeiberg3 γ (x₀ - γ) b₀ c₀) :
     structureConstant P M γ μ x b c  = -(1 / (Real.pi * μ)) *
      shiftCoeffA γ (γ / 2) (x - γ / 2) b c *  structureConstant P M γ μ (x - γ) b c  := by
  set U : Set ℂ := segT x₀ x b₀ b c₀ c ⁻¹' V₃ ∩ segT (x₀ - γ) (x - γ) b₀ b c₀ c ⁻¹' V₃ with hU
  set F : ℂ → ℂ := fun t => structureConstantH f₃ γ μ (segT x₀ x b₀ b c₀ c t) with hF
  set G : ℂ → ℂ := fun t => -(1 / (Real.pi * μ)) *
    shiftCoeffA γ ((γ : ℂ) / 2) (segC x₀ x t - γ / 2) (segC b₀ b t) (segC c₀ c t) *
      structureConstantH f₃ γ μ (segT (x₀ - γ) (x - γ) b₀ b c₀ c t) with hG
  have hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t : ℂ) ∈ U := fun t h0 h1 =>
    ⟨segT_mem hγ hV₃mem hq₀₁ h₁ h0 h1, segT_mem hγ hV₃mem hq₀₂ h₂ h0 h1⟩
  have hFm : MeromorphicOn F U :=
    (segH_meromorphicOn (a₀ := x₀) (a₁ := x) (b₀ := b₀) (b₁ := b) (c₀ := c₀) (c₁ := c) hV₃ hf₃ hμ).mono_set inter_subset_left
  have hGm : MeromorphicOn G U := fun t ht =>
    (MeromorphicAt.const _ t |>.fun_mul (meromorphicAt_shiftCoeffA_comp
      (f₁ := fun t => segC x₀ x t - γ / 2) ((analyticAt_segC x₀ x t).sub analyticAt_const) (analyticAt_segC b₀ b t)
      (analyticAt_segC c₀ c t))).fun_mul
      (segH_meromorphicOn (a₀ := x₀ - γ) (a₁ := x - γ) (b₀ := b₀) (b₁ := b) (c₀ := c₀) (c₁ := c) hV₃ hf₃ hμ t ht.2)
  have hstart : ∀ᶠ t : ℝ in 𝓝[>] 0, F t = G t := by
    filter_upwards [eventually_segC_mem (b := x) _ isOpen_Ioo hx₀,
      eventually_segC_mem (b := b) _ isOpen_Ioo hb₀, eventually_segC_mem (b := c) _ isOpen_Ioo hc₀,
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t hxt hbt hct ht
    have hE₁ := extendedSeiberg3_segment hγ hq₀₁ h₁ ht.1.le ht.2.le
    have hE₂ := extendedSeiberg3_segment hγ hq₀₂ h₂ ht.1.le ht.2.le
    grind [segH_ofReal, segC_ofReal]
  have hF1 : AnalyticAt ℂ F 1 := segH_analyticAt_one hV₃ hf₃ hμ (hV₃mem ![x, b, c] h₁) hs₁
  have hG1 : AnalyticAt ℂ G 1 := by
    refine (analyticAt_const.mul (analyticAt_shiftCoeffA_comp
      (f₁ := fun t => segC x₀ x t - γ / 2)
      ((analyticAt_segC x₀ x 1).sub analyticAt_const) (analyticAt_segC b₀ b 1)
      (analyticAt_segC c₀ c 1) ?_)).mul
      (segH_analyticAt_one hV₃ hf₃ hμ (hV₃mem ![x - γ, b, c] h₂) hs₂)
    grind [segC_one]
  have key := eq_at_one_of_segment hseg hFm hGm hstart hF1 hG1
  simp_all [segH_one hμ hf₃eq h₁, segH_one hμ hf₃eq h₂, segC_one]

include hγ2 hX hM

omit h₁ h₂ hs₁ hs₂ hA in
/-- **The first structure shift near `Q` from `DOZZ.structureConstant_reflected_shift_and_gluing`**,
at every real point of the near-`Q` box. -/
theorem firstShift_nearQ_of_reflected_shift_and_gluing {η : ℝ} (hη : 0 < η ∧ Q γ - 2 * η > γ) (hShiftGluing : ∀ α₂ α₃ ,  Q γ - η < α₂ ∧ α₂ < Q γ  →  Q γ - η < α₃ ∧ α₃ < Q γ  →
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
                    C (z - γ / 2) ) {y : ℝ} (hy₁ : 2 * η + γ < y) (hy₂ : y < Q γ) (hb₁ : Q γ - η < b) (hb₂ : b < Q γ) (hc₁ : Q γ - η < c) (hc₂ : c < Q γ) :
     structureConstant P M γ μ y b c  = -(1 / (Real.pi * μ)) *
      shiftCoeffA γ (γ / 2) (y - γ / 2) b c *  structureConstant P M γ μ (y - γ) b c  := by
  obtain ⟨V₃, hV₃, hV₃mem, f₃, hf₃, hf₃eq⟩ :=
    unitVolumeStructureConstant_holomorphic_near_extended_domain hX hγ hγ2 hM
  obtain ⟨B, Z, -, -, h, hh, C, R, hCm, -, hCv, -, hglue, hrefl⟩ :=
    hShiftGluing b c ⟨hb₁, hb₂⟩ ⟨hc₁, hc₂⟩
  have hCs : ∀ᶠ z in codiscrete ℂ, C (z + γ / 2) =
      -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z b c * C (z - γ / 2) := by
    filter_upwards [eventually_codiscrete_comp_add hglue (γ / 2), hrefl] with z h1 h2
    grind
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγh : γ / 2 < 2 / γ := by
    linarith
  have h42 : 4 / γ = 2 * (2 / γ) := by ring
  have hgood : ShiftCoeffGood γ (y - _) b c :=
    shiftCoeffGood_of_lt hγ (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  have hAy  :=
    analyticAt_shiftCoeffA_comp   
      analyticAt_id analyticAt_const analyticAt_const hgood
  have hb : _ ∧ _ := ⟨hb₁, hb₂⟩
  have hc : _ ∧ _ := ⟨hc₁, hc₂⟩
  set g : ℂ → ℂ := fun z => structureConstantH f₃ γ μ (tripleFirst b c z) with hg
  set z₀ : ℂ := y - γ / 2 with hz₀
  have hg₁ := eventuallyEq_structureConstantH_of_physical hγ hγ2 hμ hη hb hc hV₃ hV₃mem hf₃ (by linarith) hy₂ hf₃eq hh hCm hCv
  have hg₂ := eventuallyEq_structureConstantH_of_physical (x := y - γ) hγ hγ2 hμ hη hb hc hV₃ hV₃mem hf₃ (by linarith) (by linarith) hf₃eq hh hCm hCv
  have hga₁ := analyticAt_structureConstantH_slice hγ hγ2 hμ hη hb hc hV₃ hV₃mem hf₃
    (x := y) (by linarith) hy₂
  have hga₂ := analyticAt_structureConstantH_slice hγ hγ2 hμ hη hb hc hV₃ hV₃mem hf₃
    (x := y - γ) (by linarith) (by linarith)
  have hval (t : ℝ) : 2 * η < t → _ → g t = (structureConstant P M γ μ t b c : ℂ) := fun h1 h2 => by
       have hES  :=
         extendedSeiberg3_slice hγ hγ2 hη hb hc
           (lt_of_lt_of_le' h1 (by
             have : max (b - c) (c - b) < η := max_lt (by linarith)
               (by linarith)
             linarith)) h2
       change structureConstantH .. = _
       rw [tripleFirst_ofReal]
       exact structureConstantH_complexify hμ (hf₃eq _ hES)
  -- the relation for the continued slice near `z₀`
  have hrel : ∀ᶠ z in 𝓝[≠] z₀, g (z + γ / 2) =
      -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z b c * g (z - γ / 2) := by
    have e₁ : ∀ᶠ z in _, _ = g _ :=
      ShiftGluing.eventually_comp_add (z := z₀) (by rwa [hz₀, sub_add_cancel])
    have e₂ : ∀ᶠ z in _, _ = g _ :=
      ShiftGluing.eventually_comp_sub (z := z₀) (by rwa [show z₀ - (γ : ℂ) / 2 = ((y - γ : ℝ) : ℂ) by rw [hz₀]; push_cast; ring])
    filter_upwards [(eventually_codiscrete_iff_forall_eventually_nhdsNE.mp hCs) z₀, e₁, e₂]
      with z h0 h1 h2
    rwa [← h1, ← h2]
  have hpt := eq_of_eventuallyEq_nhdsNE_of_continuousAt hrel
    (by
      have : ContinuousAt g (z₀ + γ / 2) := by
        rw [hz₀, sub_add_cancel]
        exact hga₁.continuousAt
      exact ContinuousAt.comp (f := fun w : ℂ => w + (γ : ℂ) / 2) this (by fun_prop))
    (by
      have hg' : ContinuousAt g (z₀ - γ / 2) := by
        rw [show z₀ - (γ : ℂ) / 2 = ((y - γ : ℝ) : ℂ) by rw [hz₀]; push_cast; ring]
        exact hga₂.continuousAt
      exact (continuousAt_const.mul hAy.continuousAt).mul
        (by fun_prop))
  rw [hz₀, sub_add_cancel, show (y : ℂ) - γ / 2 - γ / 2 = ((y - γ : ℝ) : ℂ) by push_cast; ring,
    hval y (by linarith) hy₂, hval _ (by linarith) (by linarith)] at hpt
  assumption

/-- **The first structure shift on the two-triple extended domain**, from
`DOZZ.structureConstant_reflected_shift_and_gluing`: at every real `(x, b, c)` with `(x, b, c)` and
`(x - γ, b, c)` in the extended Seiberg domain, `Γ` analytic at both `s`-parameters and the shift
coefficient analytic. -/
theorem firstShift_full (hShiftGluing : ∀ η ,  0 < η ∧ Q γ - 2 * η > γ  → ∀ α₂ α₃ ,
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
                    C (z - γ / 2) ) :
     structureConstant P M γ μ x b c  = -(1 / (Real.pi * μ)) *
      shiftCoeffA γ (γ / 2) (x - γ / 2) b c *  structureConstant P M γ μ (x - γ) b c  := by
  obtain ⟨V₃, hV₃, hV₃mem, f₃, hf₃, hf₃eq⟩ :=
    unitVolumeStructureConstant_holomorphic_near_extended_domain hX hγ hγ2 hM
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγh : γ / 2 < 2 / γ := by
    gcongr
  have h42 : 4 / γ = 2 * (2 / γ) := by ring
  set η₀ : ℝ := (Q γ - γ) / 4 with hη₀
  have hη : 0 < η₀ ∧ Q γ - 2 * η₀ > γ := ⟨by linarith, by linarith⟩
  set x₀ : ℝ := (2 * η₀ + γ + Q γ) / 2 with hx₀
  set b₀ : ℝ := Q γ - η₀ / 2 with hb₀
  have hx₀2 : x₀ < Q γ := by linarith
  have hb₀1 : Q γ - η₀ < b₀ := by linarith
  have hb₀2 : b₀ < Q γ := by linarith
  exact firstShift_of_box hγ hμ h₁ h₂ hs₁ hs₂ hA hV₃ hV₃mem hf₃ hf₃eq (fun y b' c' hy₁ hy₂ hb₁ hb₂ => firstShift_nearQ_of_reflected_shift_and_gluing hγ hμ hγ2 hX hM hη (hShiftGluing η₀ hη) hy₁ hy₂ hb₁ hb₂) ⟨by linarith, hx₀2⟩ ⟨hb₀1, hb₀2⟩ ⟨hb₀1, hb₀2⟩ (extendedSeiberg3_of_lt hγ hx₀2 hb₀2 hb₀2 (by linarith) (by linarith) (by linarith)
                                              (by linarith)) (extendedSeiberg3_of_lt hγ (by linarith) hb₀2 hb₀2 (by linarith) (by linarith) (by linarith)
                                                   (by linarith))

end DOZZ.Proofs
