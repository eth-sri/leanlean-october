module

public import DOZZ.ShiftEquations.Strip.CoulombBounds
public import DOZZ.ShiftEquations.Strip.Representative
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import DOZZ.Statements.Complex.ComplexPolydisc
import DOZZ.Correlations.Symmetry.ReflectionMomentSwap
import DOZZ.Brownian.Reflection.WitnessIndependence
import DOZZ.ShiftEquations.Strip.SmallPower
import DOZZ.Brownian.Coupling.RadialTiltDensity
import DOZZ.Brownian.ReflectionRLimit
import DOZZ.Brownian.Williams.Disintegration
import DOZZ.ShiftEquations.Strip.OriginLimit
import DOZZ.Statements.FourPoint.FourPointSExp
import DOZZ.Statements.ShiftEquations.TwoPoleWindow
import Mathlib.Probability.BrownianMotion.Basic
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
import DOZZ.Statements.FourPoint.GammaHalfMoment
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.ShiftEquations.DualR.DualL
import DOZZ.ShiftEquations.DualR.SegFactors
import DOZZ.ShiftEquations.Residual.Calibration
import DOZZ.ShiftEquations.Shift.Reflection
import DOZZ.Correlations.Analytic.StructureConstantHolomorphic
public import DOZZ.Brownian.Reflection.RtheorIdentification
public import DOZZ.Correlations.Tails.WilliamsAuxiliaryLaw
public import DOZZ.ShiftEquations.DualR.Segment

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {γ : ℝ} {X : Ω → Distr}
  {M : Ω → Measure ℂ} {μ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hX : IsEquatorGFF P X) {a : ℝ}
  (hM : IsGMCOf P X γ M) (ha₁ : γ / 2 < a) (ha₂ : a < Q γ)

include hγ hγ2 ha₁ ha₂ in
/-- The charges `(a, γ, a)` lie in the extended domain for `γ/2 < a < Q`. -/
theorem extendedSeiberg3_diag_gamma : ExtendedSeiberg3 γ a γ a := by
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγh : γ / 2 < 2 / γ := by
    gcongr
  grind [extendedSeiberg3_of_lt]

/-- The charge triple `(z, γ, z)` of the `R̄` representation. -/
def reflectionTriple (γ : ℝ) (z : ℂ) : Fin 3 → ℂ := ![z, (γ : ℂ), z]

theorem differentiable_reflectionTriple : Differentiable ℂ (reflectionTriple γ) := by
  rw [differentiable_pi]
  intro i
  fin_cases i
  · exact differentiable_id
  · exact differentiable_const _
  · exact differentiable_id

theorem reflectionTriple_ofReal (t : ℝ) :
    reflectionTriple γ t = complexifyNCharges ![t, γ, t] := by
  funext i
  fin_cases i <;> simp [reflectionTriple, complexifyNCharges]

include hγ hγ2 hX hM

include ha₁ ha₂ in
/-- **`R̄ = coefficient · C̄(a, γ, a)`** from the diagonal crossing, the holomorphic extension of
`C̄`, and a residue-bridge limit with value `R`. -/
theorem eq_rbarCoefficientReal_mul_of_bridge (hCross : ∀ ε a , γ / 2 < ε → ε < 2 / γ → a < Q γ → 2 * Q γ < a + a + ε - γ / 2 →
      unitVolumeStructureConstant P M γ (a - γ / 2) ε a =
        gammaHalfUnitCrossingMultiplier γ 1 a ε a *
          unitVolumeStructureConstant P M γ a (ε + γ / 2) a) {V₃ : Set (Fin 3 → ℂ)} (hV₃ : IsOpen V₃) (hV₃mem : ∀ α , ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      complexifyNCharges α ∈ V₃) {f₃ : (Fin 3 → ℂ) → ℂ} (hf₃ : DifferentiableOn ℂ f₃ V₃) (hf₃eq : ∀ α , ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      f₃ (complexifyNCharges α) = (unitVolumeStructureConstant P M γ (α 0) (α 1) (α 2))) {R : ℝ} (hLim : Tendsto (fun ε  => ε * unitVolumeStructureConstant P M γ
        (a - (a - γ / 2) + ε) (a - γ / 2) a) (𝓝[>] 0)
      (𝓝 (bridgeMultiplicity (a - γ / 2) a * reflectionExponent γ a * R))) :
    R = rbarCoefficientReal γ a * unitVolumeStructureConstant P M γ a γ a := by
  have hγh : γ / 2 < 2 / γ := by
    gcongr
  have hlt : _ < min _ (2 * a - γ / 2) := lt_min hγh (by linarith)
  have hES0 := extendedSeiberg3_diag_gamma hγ hγ2 ha₁ ha₂
  have hval : (f₃ _).re = unitVolumeStructureConstant P M γ a γ a :=
    (congrArg Complex.re (hf₃eq ![a, γ, a] hES0)).trans (Complex.ofReal_re _)
  have hRight0 : Tendsto (fun ε  => unitVolumeStructureConstant P M γ a (ε + γ / 2) a)
      (𝓝[>] (γ / 2)) (𝓝 (unitVolumeStructureConstant P M γ a γ a)) := by
    rw [← hval]
    refine (((Complex.continuous_re.tendsto _).comp ((hf₃.differentiableAt (hV₃.mem_nhds (hV₃mem _ hES0))).continuousAt.tendsto.comp
                                                       ((show Continuous fun ε : ℝ => complexifyNCharges ![a, ε + γ / 2, a] by
                                                       refine continuous_pi fun i => ?_
                                                       fin_cases i
                                                       · show Continuous fun _ : ℝ => ((a : ℝ) : ℂ)
                                                         fun_prop
                                                       · show Continuous fun ε : ℝ => ((ε + γ / 2 : ℝ) : ℂ)
                                                         fun_prop
                                                       · show Continuous fun _ : ℝ => ((a : ℝ) : ℂ)
                                                         fun_prop).tendsto' _ _ (by simp)))).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hlt] with ε hε
    have hεa  := lt_of_lt_of_le hε.2 (min_le_right _ _)
    exact (congrArg Complex.re (hf₃eq _
      (extendedSeiberg3_raise (a := a) hγ hε.1 (lt_of_lt_of_le hε.2 (by simp)) (by linarith) ha₂))).trans
        (Complex.ofReal_re _)
  have huniq := tendsto_nhds_unique ((show Tendsto (fun ε  => (ε - γ / 2) * unitVolumeStructureConstant P M γ
      (a - γ / 2) ε a) _
      _ by
      refine (hLim.comp (by
          have h := (by fun_prop : Continuous fun ε  => ε - γ / 2).tendsto (γ / 2)
          rw [sub_self] at h
          exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (h.mono_left nhdsWithin_le_nhds)
            (eventually_nhdsWithin_of_forall fun _ => sub_pos.mpr))).congr fun ε => ?_
      simp only [Function.comp_apply]
      grind [unitVolumeStructureConstant_swap12]).congr' (by
      filter_upwards [Ioo_mem_nhdsGT hlt] with ε hε
      have hε₂ : ε < 2 / γ := lt_of_lt_of_le hε.2 (by simp)
      have hεa : ε < 2 * a - γ / 2 := lt_of_lt_of_le hε.2 (by simp)
      rw [show unitVolumeStructureConstant P M γ (a - γ / 2) ε a = crossingMultiplierReal γ ε a * unitVolumeStructureConstant P M γ a (ε + γ / 2) a by
          have hε₁ := hε.1
          have hQ : Q γ = 2 / γ + γ / 2 := rfl
          have h2γ : 0 < 2 / γ := by positivity
          set J : Set ℝ := Ioo (γ / 4 + ε / 2) (Q γ) with hJ
          -- the domain of both holomorphic sides
          set D : Set ℂ := reflectionStrip γ ∩ shiftTriple γ ε ⁻¹' V₃ ∩ raiseTriple γ ε ⁻¹' V₃ with hD
          have hS : ∀ t ∈ J, f₃ (shiftTriple γ ε t) =
               unitVolumeStructureConstant P M γ (t - γ / 2) ε t  := fun t ht => by
            rw [shiftTriple_ofReal]
            exact hf₃eq ![t - γ / 2, ε, t] (extendedSeiberg3_shift hγ hε₁ hε₂ ht.1 ht.2)
          have hR : ∀ t ∈ J, f₃ (raiseTriple γ ε t) =
              (unitVolumeStructureConstant P M γ t (ε + γ / 2) t : ℂ) := fun t ht => by
            rw [raiseTriple_ofReal]
            exact hf₃eq ![t, ε + γ / 2, t] (extendedSeiberg3_raise hγ hε₁ hε₂ ht.1 ht.2)
          have hJD : ∀ t ∈ J, (t : ℂ) ∈ D := fun t ht => by
            refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
            · rw [Complex.ofReal_re]
              grind
            · rw [Complex.ofReal_re]
              grind
            · change shiftTriple γ ε (t : ℂ) ∈ V₃
              rw [shiftTriple_ofReal]
              exact hV₃mem ![t - γ / 2, ε, t] (extendedSeiberg3_shift hγ hε₁ hε₂ ht.1 ht.2)
            · change raiseTriple γ ε (t : ℂ) ∈ V₃
              rw [raiseTriple_ofReal]
              exact hV₃mem ![t, ε + γ / 2, t] (extendedSeiberg3_raise hγ hε₁ hε₂ ht.1 ht.2)
          -- the two holomorphic sides
          set g₁ : ℂ → ℂ := fun z => f₃ (shiftTriple γ ε z) with hg₁
          set g₂ : ℂ → ℂ := fun z => crossingMultiplierDiag γ ε z * f₃ (raiseTriple γ ε z) with hg₂
          have hg₁d : DifferentiableOn ℂ g₁ D :=
            hf₃.comp (differentiable_shiftTriple (γ := γ) (ε := ε)).differentiableOn fun _ hz => hz.1.2
          have hg₂d : DifferentiableOn ℂ g₂ D :=
            ((show DifferentiableOn ℂ (crossingMultiplierDiag γ ε) (reflectionStrip γ) by
              intro z hz
              apply DifferentiableAt.differentiableWithinAt
              have hA : DifferentiableAt ℂ (fun w : ℂ => crossA γ ε w + 1) z := by
                unfold crossA
                fun_prop
              have hApos : 0 < (crossA γ ε z + 1).re := by
                rw [crossA_add_one_re]
                have h1 : _ * (2 * (γ / 2) + ε - Q γ - γ) < γ / 4 * (2 * z.re + ε - Q γ - γ) :=
                  mul_lt_mul_of_pos_left (by linarith [hz.1]) (by positivity)
                have h2 : γ / 4 * (2 * (γ / 2) + ε - Q γ - γ) + 1 / 2 = γ / 4 * (ε - γ / 2) := by
                  rw [Q]
                  grind
                nlinarith
              have hGA  :=
                (Complex.differentiableAt_Gamma _ (ne_neg_nat_of_re_pos hApos)).comp z hA
              have hG1A : DifferentiableAt ℂ (fun w  => (Complex.Gamma (1 - crossA γ ε w))⁻¹) z := (Complex.differentiable_one_div_Gamma _).comp z (by
                                                                                                 unfold crossA
                                                                                                 fun_prop)
              have hlC : DifferentiableAt ℂ (fun w  => (lFun (crossC γ w))⁻¹) z := by
                simp_rw [lFun_inv]
                exact ((Complex.differentiableAt_Gamma _ (ne_neg_nat_of_re_pos (by
                    rw [one_sub_crossC_re]
                    exact mul_pos (by positivity) (by linarith [hz.2])))).comp z (by
                    unfold crossC
                    fun_prop)).mul
                  ((Complex.differentiable_one_div_Gamma _).comp z (by
                    unfold crossC
                    fun_prop))
              unfold crossingMultiplierDiag
              fun_prop).mono fun _ hz => hz.1.1).mul
              (hf₃.comp (differentiable_raiseTriple (γ := γ) (ε := ε)).differentiableOn fun _ hz => hz.2)
          -- they agree on the crossing region
          set a₀ : ℝ := Q γ - (ε - γ / 2) / 4 with ha₀
          have ha₀J : a₀ ∈ J := ⟨by rw [ha₀, hQ]; linarith, by rw [ha₀]; linarith⟩
          set U := connectedComponentIn D (a₀ : ℂ) with hU
          have hUo : IsOpen U := (((isOpen_reflectionStrip (γ := γ)).inter
             (hV₃.preimage (differentiable_shiftTriple (γ := γ) (ε := ε)).continuous)).inter
               (hV₃.preimage (differentiable_raiseTriple (γ := γ) (ε := ε)).continuous)).connectedComponentIn
          have hUD : U ⊆ D := connectedComponentIn_subset D _
          have ha₀U : (a₀ : ℂ) ∈ U := mem_connectedComponentIn (hJD a₀ ha₀J)
          have hev : ∀ᶠ t : ℝ in 𝓝[≠] a₀, g₁ t = g₂ t :=
            eventually_nhdsWithin_of_eventually_nhds
              (eventually_of_mem (Ioo_mem_nhds (by linarith)
                (by linarith)) fun t ht => (show ∀ t : ℝ, Q γ - (ε - γ / 2) / 2 < t → t < Q γ → g₁ t = g₂ (t : ℂ) by
              intro t ht1 ht2
              have htJ : t ∈ J := ⟨by rw [hQ] at ht1; linarith, ht2⟩
              simp only [hg₁, hg₂]
              rw [hS t htJ, hR t htJ, (fun a' h1 => hCross ε a' hε.1 hε₂ h1) t ht2 (by linarith), Complex.ofReal_mul,
                show (gammaHalfUnitCrossingMultiplier γ (1) t ε t : ℂ) = crossingMultiplierDiag γ ε t by
                  rw [crossingMultiplierDiag_ofReal hγ,
                    gammaHalfUnitCrossingMultiplier_diag_real hγ one_pos hε₁ hε₂ (div_pos (by linarith) hγ)]
                  rfl]) t ht.1 ht.2)
          have htend : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] a₀) (𝓝[≠] (a₀ : ℂ)) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
              (eventually_nhdsWithin_of_forall fun t ht => by
                simpa [Complex.ofReal_inj] using ht)
          have hJU  :=
            (isPreconnected_Ioo.image _ Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn
              ⟨a₀, ha₀J, rfl⟩ (image_subset_iff.mpr hJD)
          have haJ : a ∈ J := ⟨(by linarith), ha₂⟩
          have h := ((hg₁d.mono hUD).analyticOnNhd hUo).eqOn_of_preconnected_of_frequently_eq
                       ((hg₂d.mono hUD).analyticOnNhd hUo) isPreconnected_connectedComponentIn ha₀U
                       (htend.frequently hev.frequently) (hJU ⟨a, haJ, rfl⟩)
          simp only [hg₁, hg₂] at h
          rw [hS a haJ, hR a haJ, crossingMultiplierDiag_ofReal hγ] at h
          exact_mod_cast h]
      ring)) ((show Tendsto (fun ε => (ε - γ / 2) * crossingMultiplierReal γ ε a) (𝓝[>] (γ / 2)) (𝓝 (2 * reflectionExponent γ a * rbarCoefficientReal γ a)) by
      have hQ : Q γ = 2 / γ + γ / 2 := rfl
      have hA₀q : γ / 2 * a - γ ^ 2 / 4 - 1 = -(γ / 2) * (Q γ - a) := by
        grind
      have hqpos : 0 < γ / 2 * (Q γ - a) := mul_pos (by positivity) (by linarith)
      have hqlt : γ / 2 * (Q γ - a) < 1 := by
        nlinarith
      have hA₀lo : -1 < γ / 2 * a - γ ^ 2 / 4 - 1 := by linarith
      have hA : Tendsto (fun ε : ℝ => γ ^ 2 / 4 * ((2 * a + ε - γ / 2 - 2 * Q γ) / γ)) (𝓝 (γ / 2))
          (𝓝 (γ / 2 * a - γ ^ 2 / 4 - 1)) := by
        rw [← crossA_real_at_half (a := a) _ hγ]
        exact (by fun_prop : Continuous _).tendsto _
      have hp1A : ∀ m : ℕ, 1 - (γ / 2 * a - γ ^ 2 / 4 - 1) ≠ _ :=
        real_ne_neg_nat_of_frac (k := 1) (by linarith) (by linarith)
      have hp0 : 0 < γ ^ 2 / 4 := by positivity
      have hp1 : γ ^ 2 / 4 < 1 := by nlinarith
      rw [← show -(4 * Real.pi / γ ^ 2) * Real.Gamma _ *
          (Real.Gamma (1 - (γ / 2 * a - γ ^ 2 / 4 - 1)))⁻¹ * (4 / γ) *
          ((lR (1 - γ / 2 * (Q γ - a)))⁻¹ * (lR (- γ ^ 2  / 4) * lR (γ ^ 2 / 4))⁻¹) =
          2 * reflectionExponent γ a * rbarCoefficientReal γ a by
          rw [Real.Gamma_add_one (show γ / 2 * a - γ ^ 2 / 4 - 1 < 0 by linarith).ne]
          unfold reflectionExponent rbarCoefficientReal
          grind [lR]]
      refine Tendsto.congr (fun ε => ?_) ((((((tendsto_realGamma_comp (hA.add_const 1) (real_ne_neg_nat_of_frac (k := 0) (by linarith) (by linarith))).const_mul
                                   _).mul
                                     ((tendsto_realGamma_comp ((tendsto_const_nhds (x := (1 : ℝ))).sub hA) hp1A).inv₀
                                       (Real.Gamma_ne_zero hp1A))).mono_left nhdsWithin_le_nhds).mul (show Tendsto (fun ε => (ε - γ / 2) * lR (γ / 4 * (ε - γ / 2))) (𝓝[>] (γ / 2)) (𝓝 (4 / γ)) by
          have h1 : ∀ m : ℕ, (1 : ℝ) ≠ -m := fun m h => by
            grind
          have hB : Tendsto (fun ε  => γ / 4 * (ε - γ / 2)) (𝓝 (γ / 2)) (𝓝 0) := by
            have h := (by fun_prop : Continuous fun ε  => γ / 4 * (ε - γ / 2)).tendsto (γ / 2)
            grind
          have h := ((tendsto_realGamma_comp (by simpa using hB.add_const 1) h1).div (tendsto_realGamma_comp (by simpa using (tendsto_const_nhds ).sub hB) h1) (by positivity)).const_mul (4 / γ)
          rw [Real.Gamma_one, div_one, mul_one] at h
          refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with ε hε
          exact (sub_mul_lR_eq _ hγ hε).symm)).mul
                              (((tendsto_const_nhds (x := (lR _)⁻¹)).mul
                      (((tendsto_const_nhds (x := lR _)).mul
                        ((continuousAt_lR hp0 hp1).tendsto.comp (by
                        rw [show γ ^ 2 / 4 = γ * (γ / 2) / 2 by ring]
                        exact (by fun_prop : Continuous fun ε : ℝ => γ * ε / 2).tendsto (γ / 2)))).inv₀ (mul_ne_zero (lR_ne_zero_of_mem_neg (by linarith) (by linarith))
                                                                               (lR_ne_zero_of_mem_unit hp0 hp1)))).mono_left nhdsWithin_le_nhds))
      simp only [Function.comp_apply]
      unfold crossingMultiplierReal
      ring).mul hRight0)
  rw [show bridgeMultiplicity _ a = 2 by
      have hne : a - γ / 2 ≠ a := fun h => by linarith
      simp [bridgeMultiplicity, hne]] at huniq
  grind [reflectionExponent]

/-- **`DOZZ.reflectionBarR_holomorphic_representation` from its inputs.** The hypotheses are, at the
given field and chaos, the unit-volume conjunct of `gammaHalf_crossing`, the conclusion of
`unitVolumeStructureConstant_threeToTwo_residue_bridge`, and the conclusion of
`unitVolumeStructureConstant_holomorphic_near_extended_domain`. -/
theorem reflectionBarR_holomorphic_representation_of_deps (hCross : ∀ μ α' ε α , 0 < μ → γ / 2 < ε → ε < 2 / γ → α < Q γ → α' < Q γ →
      2 * Q γ < α + α' + ε - γ / 2 →
      unitVolumeStructureConstant P M γ (α' - γ / 2) ε α =
        gammaHalfUnitCrossingMultiplier γ μ α' ε α *
          unitVolumeStructureConstant P M γ α' (ε + γ / 2) α) (hBridge : ∀ α2 α3 , 0 < α2 ∧ α2 ≤ α3 ∧ γ / 2 < α3 ∧ α3 < Q γ →
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧ IsReflectionData P γ α3 (B α3) Z ∧
        Tendsto (fun ε  => ε * unitVolumeStructureConstant P M γ
            (α3 - α2 + ε) α2 α3) (𝓝[>] 0)
          (𝓝 (bridgeMultiplicity α2 α3 * reflectionExponent γ α3 *
            reflectionBarR P γ α3 (B α3) Z))) (hHolo : ∃ V , IsOpen V ∧
      (∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) → complexifyNCharges α ∈ V) ∧
      ∃ f , DifferentiableOn ℂ f V ∧
        ∀ α , ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
          f (complexifyNCharges α) =
            (unitVolumeStructureConstant P M γ (α 0) (α 1) (α 2) : ℂ)) (I : Set ℝ) (hI : ∀ α ∈ I, γ / 2 < α ∧ α < Q γ) :
    ∃ B : ℝ → Ω → BrownianPath ×
        BrownianPath,
      ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α ∈ I,
            IsReflectionData P γ α (B α) Z) ∧
            ∃ V , IsOpen V ∧
              (∀ α ∈ I, (α : ℂ) ∈ V) ∧
              ∃ f , DifferentiableOn ℂ f V ∧
                (∀ α ∈ I,
                  f α =
                    (unitVolumeStructureConstant P M γ α γ α : ℂ)) ∧
                DifferentiableOn ℂ
                  (fun z => rbarCoefficient γ z * f z) V ∧
                (∀ α ∈ I,
                  rbarCoefficient γ α * f α =
                    (reflectionBarR P γ α (B α) Z)) := by
  obtain ⟨V₃, hV₃, hV₃mem, f₃, hf₃, hf₃eq⟩ := hHolo
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγh : γ / 2 < 2 / γ := by
    gcongr
  -- the witnesses: one bridge datum, extended to a family over all charges below `Q`
  set a₀ : ℝ := (γ / 2 + Q γ) / 2 with ha₀
  obtain ⟨B₀, Z, hSLP, hRD₀, -⟩ := hBridge _ a₀
    ⟨by linarith, by linarith, by linarith,
      by linarith⟩
  obtain ⟨B, hB⟩ := (exists_reflectionData_family hSLP hRD₀.2.1)
  have hf (α : ℝ) : _ < α → α < _ →
f₃ (reflectionTriple γ α) = (unitVolumeStructureConstant P M γ α γ α) := fun h1 h2 => by
     rw [reflectionTriple_ofReal]
     exact hf₃eq _ (extendedSeiberg3_diag_gamma hγ hγ2 h1 h2)
  have hR : ∀ α : ℝ, γ / 2 < α → α < Q γ →
      reflectionBarR .. =
        rbarCoefficientReal .. * unitVolumeStructureConstant .. := fun α h1 h2 => by
    obtain ⟨B', Z', -, hRD', hLim⟩ := hBridge (α - γ / 2) α ⟨by linarith, by linarith, h1, h2⟩
    rw [reflectionBarR_eq_of_isReflectionData hRD' (hB α h2)]
    exact eq_rbarCoefficientReal_mul_of_bridge hγ hγ2 hX hM h1 h2 (fun ε a h1 h2 h3 => hCross 1 a ε a one_pos h1 h2 h3 h3) hV₃ hV₃mem hf₃ hf₃eq hLim
  refine ⟨B, Z, hSLP, fun α hα => hB α (hI α hα).2,
    reflectionStrip γ ∩ reflectionTriple γ ⁻¹' V₃,
    (isOpen_reflectionStrip ).inter (hV₃.preimage (differentiable_reflectionTriple (γ := γ)).continuous),
    fun α hα => ⟨⟨by grind [Complex.ofReal_re],
      by grind [Complex.ofReal_re]⟩, by
        change _ ∈ V₃
        rw [reflectionTriple_ofReal]
        exact hV₃mem _ (extendedSeiberg3_diag_gamma hγ hγ2 (hI α hα).1 (hI α hα).2)⟩,
    fun z => f₃ (reflectionTriple γ z),
    hf₃.comp (differentiable_reflectionTriple (γ := γ)).differentiableOn fun _ hz => hz.2,
    fun α hα => hf α (hI α hα).1 (hI α hα).2,
    ((show DifferentiableOn ℂ (rbarCoefficient γ) (reflectionStrip γ) by
      intro z hz
      apply DifferentiableAt.differentiableWithinAt
      have hw : DifferentiableAt ℂ (fun u : ℂ => (γ : ℂ) / 2 * u - (γ : ℂ) ^ 2 / 4 - 1) z := by
        fun_prop
      have hwre : (γ / 2 * z - γ ^ 2 / 4 - 1).re = γ / 2 * z.re - γ ^ 2 / 4 - 1 := by
        simp [pow_two]
      have hw1 : -1 < γ / 2 * z.re - γ ^ 2 / 4 - 1 := by
        have  := mul_lt_mul_of_pos_left hz.1 (by positivity)
        nlinarith
      have hw2 : γ / 2 * z.re - γ ^ 2 / 4 - 1 < 0 := by
        have  := mul_lt_mul_of_pos_left hz.2 (by positivity)
        have hγQ : γ / 2 * Q γ = 1 + γ ^ 2 / 4 := by
          grind
        linarith
      have hnum : DifferentiableAt ℂ
          (fun u  => lFun (γ / 2 * u - (γ : ℂ) ^ 2 / 4 - 1)) z := by
        unfold lFun
        simp_rw [div_eq_mul_inv]
        exact ((Complex.differentiableAt_Gamma _ (ne_neg_nat_of_re_mem_neg (by linarith)
          (by linarith))).comp z hw).mul
          ((Complex.differentiable_one_div_Gamma _).comp z (by fun_prop))
      have hden : DifferentiableAt ℂ (fun u  => (lFun (crossC γ u))⁻¹) z := by
        simp_rw [lFun_inv]
        exact ((Complex.differentiableAt_Gamma _ (ne_neg_nat_of_re_pos (by
            rw [one_sub_crossC_re]
            exact mul_pos (by positivity) (by linarith [hz.2])))).comp z (by
            unfold crossC
            fun_prop)).mul
          ((Complex.differentiable_one_div_Gamma _).comp z (by
            unfold crossC
            fun_prop))
      rw [show rbarCoefficient γ = fun u : ℂ => 2 * (Real.pi : ℂ) / γ *
          lFun ((γ : ℂ) / 2 * u - (γ : ℂ) ^ 2 / 4 - 1) * (lFun (crossC γ u))⁻¹ *
            (lFun (-((γ : ℂ) ^ 2) / 4) * lFun ((γ : ℂ) ^ 2 / 4))⁻¹ by
          funext u
          unfold rbarCoefficient crossC
          ring_nf]
      fun_prop).mono inter_subset_left).mul
      (hf₃.comp (differentiable_reflectionTriple ).differentiableOn fun _ hz => hz.2),
    fun α hα => ?_⟩
  simp_all [rbarCoefficient_ofReal]

omit hγ hγ2 hX hM in
/-- **Meromorphic and continuous along the reals implies analytic.** -/
theorem analyticAt_of_meromorphicAt_of_tendsto_ofReal {f : ℂ → ℂ} {x₀ : ℝ}
    (hf : MeromorphicAt f x₀)
    (h : Tendsto (fun x : ℝ => f x) (𝓝[≠] x₀) (𝓝 (f x₀))) : AnalyticAt ℂ f x₀ := by
  have hreal := tendsto_ofReal_nhdsNE x₀
  obtain ⟨g, hg, hfg⟩ := hf.meromorphicOrderAt_nonneg_iff.mp (by
      by_contra hneg
      exact not_tendsto_atTop_of_tendsto_nhds h.norm (tendsto_norm_atTop_iff_cobounded.mpr ((tendsto_cobounded_of_meromorphicOrderAt_neg (not_le.mp hneg)).comp hreal)))
  have hfg'  := hreal.eventually hfg
  exact hg.congr (eventuallyEq_nhds_of_eventuallyEq_nhdsNE hfg.symm (tendsto_nhds_unique (h.congr' hfg') ((hg.continuousAt.tendsto.comp Complex.continuous_ofReal.continuousAt.tendsto).mono_left
                                                                                                            nhdsWithin_le_nhds)).symm)

/-- **The zero-mode limit**: `η C(a, b + η, c) → 2` when `a + b + c = 2Q` and all charges are
below `Q`. -/
theorem tendsto_mul_structureConstant_chargeZero (hμ : 0 < μ) {b c : ℝ} (hsum : a + b + c = 2 * Q γ) (ha : a < Q γ) (hb : b < Q γ) (hc : c < Q γ) :
    Tendsto (fun η  => η * structureConstant P M γ μ a (b + η) c) (𝓝[>] 0) (𝓝 2) := by
  have : IsProbabilityMeasure P := hX.1
  obtain ⟨V₃, hV₃, hV₃mem, f₃, hf₃, hf₃eq⟩ :=
    unitVolumeStructureConstant_holomorphic_near_extended_domain hX hγ hγ2 hM
  have h4 : 0 < 4 / γ := by positivity
  have hES0 : ExtendedSeiberg3 .. :=
    extendedSeiberg3_of_lt hγ ha hb hc (by linarith) (by linarith) (by linarith) (by linarith)
  have hs : ∀ η : ℝ, sExp γ a (b + η) c = η / γ := fun η => by
    unfold sExp
    grind
  -- continuity of the unit-volume structure constant along the curve
  have hval : unitVolumeStructureConstant P M γ a b c = _ :=
    unitVolumeStructureConstant_zeroMode P M (by
      have := hs 0
      grind)
  have hfc : ContinuousAt (fun η : ℝ => f₃ (complexifyNCharges ![a, b + η, c])) 0 :=
    ContinuousAt.comp  
      ((hf₃.differentiableAt (hV₃.mem_nhds (by
      rw [add_zero]
      tauto))).continuousAt) (show Continuous _ by
      unfold complexifyNCharges
      fun_prop).continuousAt
  have hES : ∀ᶠ η in 𝓝 (0 : ℝ), ExtendedSeiberg3 γ a (b + η) c :=
    eventually_extendedSeiberg3   
      continuousAt_const (by fun_prop) continuousAt_const (by grind)
  have hlim : Tendsto (fun η  => γ * Real.Gamma _ * _ *
      unitVolumeStructureConstant P M γ a (b + η) c) _ (𝓝 (_ * (2 / γ))) :=
    ((tendsto_const_nhds.mul (by
      have hc : ContinuousAt Real.Gamma 1 :=
        (Real.differentiableAt_Gamma fun m => by
         grind).continuousAt
      have h := hc.tendsto.comp (show Tendsto .. by
        have : Continuous fun η  => η / γ + 1 := by fun_prop
        simpa using this.tendsto 0)
      rwa [Real.Gamma_one] at h)).mul (by
      have : Continuous fun η  => μ ^ (-(η / γ)) :=
        continuous_const.rpow (by fun_prop) fun _ => Or.inl hμ.ne'
      simpa using this.tendsto 0)).mul (by
      have h1 : Tendsto (fun η : ℝ => (f₃ _).re) _
          (𝓝 ((f₃ _).re)) :=
        (Complex.continuous_re.continuousAt.tendsto).comp hfc
      rw [add_zero, hf₃eq _ hES0] at h1
      rw [← hval]
      refine h1.congr' ?_
      filter_upwards [hES] with η hη
      rw [hf₃eq _ hη, Complex.ofReal_re]
      rfl)
  rw [show γ * 1 * 1 * (2 / γ) = 2 by field_simp] at hlim
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  grind [residue_structureConstant_eq_unitVolume, Real.Gamma_add_one]

omit hX hM

/-- **The pole of `R` at `γ/2`**, from the first reflection shift
(`DOZZ.reflectionR_first_shift_meromorphic`): `η R(γ/2 + η) → 2μπ R(γ)/(γ l(-γ²/4) l(γ²/4))`. -/
theorem tendsto_mul_reflection_pole {R : ℂ → ℂ} (hRγ : AnalyticAt ℂ R γ) (hshift : ∀ᶠ z in codiscrete ℂ,
      R (z - γ / 2) = -(μ * Real.pi) * R z /
        (lFun (-(γ ^ 2) / 4) * lFun (γ * z / 2 - γ ^ 2 / 4) *
          lFun (2 + γ ^ 2 / 2 - γ * z / 2))) :
    Tendsto (fun η  => η * R (γ / 2 + η : ℝ)) (𝓝[>] 0)
      (𝓝 (2 * (μ * Real.pi) * R γ /
        (γ * (lFun (-(γ ^ 2) / 4) * lFun (γ ^ 2 / 4))))) := by
  have hmain : Tendsto (fun η : ℝ => -(μ * Real.pi : ℂ) * _ *
      ((η : ℂ) * _⁻¹) * (lFun (-((γ : ℂ) ^ 2) / 4))⁻¹ *
        _) (𝓝[>] 0)
      _ :=
    ((((tendsto_const_nhds.mul ((show Tendsto (fun η  => R (γ + η : ℝ)) _ _ by
      have h0 := (show Continuous fun η  => ((γ + η : ℝ) : ℂ) by fun_prop).tendsto 0
      simp only [add_zero] at h0
      exact hRγ.continuousAt.tendsto.comp h0).mono_left nhdsWithin_le_nhds)).mul (by
      have hG1 : ContinuousAt Complex.Gamma 1 := (analyticAt_Gamma_ofReal_pos (by positivity)).continuousAt
      have hG2 : ContinuousAt Complex.Gamma 2 := (analyticAt_Gamma_ofReal_pos (by positivity)).continuousAt
      have hlim : Tendsto (fun η : ℝ => 2 / (γ : ℂ) * Complex.Gamma ((γ : ℂ) * η / 2 + 1) /
          (((γ : ℂ) * η / 2 - 1) * Complex.Gamma (2 - (γ : ℂ) * η / 2))) (𝓝 0)
          (𝓝 (2 / (γ : ℂ) * 1 / ((-1) * 1))) :=
        (tendsto_const_nhds.mul (by
          have hc : Continuous fun η : ℝ => (γ : ℂ) * η / 2 + 1 := by fun_prop
          have h0 := hc.tendsto 0
          simp at h0
          have h := hG1.tendsto.comp h0
          rwa [Complex.Gamma_one] at h)).div ((show Tendsto .. by
          have hc : Continuous fun η : ℝ => (γ : ℂ) * η / 2 - 1 := by fun_prop
          simpa using hc.tendsto 0).mul (by
          have hc : Continuous fun η : ℝ => (2 : ℂ) - (γ : ℂ) * η / 2 := by fun_prop
          have h0 := hc.tendsto 0
          simp at h0
          have h := hG2.tendsto.comp h0
          rwa [show Complex.Gamma 2 = 1 by simp] at h)) (by norm_num)
      rw [show 2 / (γ : ℂ) * 1 / ((-1) * 1) = -(2 / (γ : ℂ)) by ring] at hlim
      refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        (Ioo_mem_nhdsGT (show (0 : ℝ) < 2 / γ by positivity))] with η (hη : 0 < η) hη2
      set v : ℂ := (γ : ℂ) * η / 2 with hv
      have hv0 : v ≠ 0 := by
        rw [hv]
        exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hγ.ne') (Complex.ofReal_ne_zero.mpr hη.ne')) two_ne_zero
      have hv1 : v - 1 ≠ 0 := by
        intro h
        have hre : (γ * η / 2 : ℝ) = 1 := by
          have : v = 1 := sub_eq_zero.mp h
          rw [hv] at this
          exact_mod_cast this
        grind
      -- `Γ(v + 1) = v (v - 1) Γ(v - 1)`
      have hrec : Complex.Gamma (v + 1) = v * ((v - 1) * Complex.Gamma (v - 1)) := by
        rw [Complex.Gamma_add_one v hv0, show v = (v - 1) + 1 by ring, Complex.Gamma_add_one _ hv1]
        ring_nf
      have hl : (lFun (2 - v))⁻¹ = Complex.Gamma (v - 1) / Complex.Gamma (2 - v) := by
        unfold lFun
        grind
      rw [hl]
      have hG : Complex.Gamma (v - 1) = Complex.Gamma (v + 1) / (v * (v - 1)) := by
        grind
      rw [hG, show (η : ℂ) = 2 / (γ : ℂ) * v by grind]
      field_simp)).mul
      tendsto_const_nhds).mul ((show Tendsto (fun η : ℝ => (lFun ((γ : ℂ) ^ 2 / 4 + (γ : ℂ) * η / 2))⁻¹) _
      _ by
      have ha : AnalyticAt ℂ (fun s : ℂ => (lFun ((γ : ℂ) ^ 2 / 4 + (γ : ℂ) * s / 2))⁻¹) 0 := by
        refine analyticAt_inv_lFun_comp (f := fun s : ℂ => (γ : ℂ) ^ 2 / 4 + (γ : ℂ) * s / 2) _ (by fun_prop) ?_
        convert (analyticAt_Gamma_ofReal_pos (show (0 : ℝ) < 1 - γ ^ 2 / 4 by nlinarith)) using 1
        simp
      have h0 := Complex.continuous_ofReal.tendsto (0 : ℝ)
      rw [Complex.ofReal_zero] at h0
      have h := ha.continuousAt.tendsto.comp h0
      simp at h
      assumption).mono_left nhdsWithin_le_nhds))
  rw [show -(μ * Real.pi) * R γ * (-(2 / γ)) * (lFun _)⁻¹ *
      (lFun _)⁻¹ = 2 * (μ * Real.pi) * R γ /
        (γ * (lFun _ * lFun (γ ^ 2 / 4))) by
    ring] at hmain
  refine hmain.congr' ?_
  filter_upwards [nhdsWithin_mono _ (fun x hx => hx.ne') ((show Tendsto (fun η  => ((γ + η : ℝ) : ℂ)) _ _ by
                                                        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
                                                        · have h0 := (show Continuous fun η : ℝ => ((γ + η : ℝ) : ℂ) by fun_prop).tendsto 0
                                                          simp only [add_zero] at h0
                                                          exact h0.mono_left nhdsWithin_le_nhds
                                                        · refine eventually_nhdsWithin_of_forall fun η (hη : η ≠ 0) => ?_
                                                          simp_all).eventually ((eventually_codiscrete_iff_forall_eventually_nhdsNE.mp hshift) γ))] with η hη
  rw [show (γ / 2 + η : ℝ) = ((γ + η : ℝ) : ℂ) - γ / 2 by push_cast; ring, hη,
    show (γ : ℂ) * ((γ + η : ℝ) : ℂ) / 2 - (γ : ℂ) ^ 2 / 4 = (γ : ℂ) ^ 2 / 4 + (γ : ℂ) * η / 2 by
      push_cast; ring,
    show 2 + (γ : ℂ) ^ 2 / 2 - (γ : ℂ) * ((γ + η : ℝ) : ℂ) / 2 = 2 - (γ : ℂ) * η / 2 by
      push_cast; ring]
  ring

end DOZZ.Proofs
