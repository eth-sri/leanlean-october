module

public import DOZZ.Roots.Normalization
public import DOZZ.Upsilon.JointContinuity
public import DOZZ.Correlations.Continuity.UnitVolume
import DOZZ.ShiftEquations.Reflection.RbarContinuity
import DOZZ.ShiftEquations.Strip.OriginLimit
public import DOZZ.ShiftEquations.Strip.Representative
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Upsilon.ZeroStructure
public import DOZZ.ShiftEquations.DualR.DualL
public import DOZZ.Statements.Correlations.ComplexifyNCharges
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.ClusterPt
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import DOZZ.Roots.CubeContinuation
public import DOZZ.Statements.ShiftEquations.TwoPoleWindow
public import DOZZ.GMC.Moments.ExactScaleBallMass
import DOZZ.Correlations.Tails.WilliamsAuxiliaryLaw
public import DOZZ.Statements.Complex.ComplexPolydisc
import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import DOZZ.GMC.Assembly.AdmissibleGMC
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import DOZZ.ShiftEquations.Assembly.ResidualFactor
public import DOZZ.Correlations.Analytic.StructureConstantHolomorphic

public section

open Complex Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Distributions
universe u

namespace DOZZ.Proofs

variable {γ μ a α₁ α₂ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) {b α₃ : ℝ} (hγ2 : γ < 2)
  (hs : ∀ n : ℕ, sExp γ α₁ α₂ α₃ ≠ -(n : ℝ)) {U : ℂ → ℂ} {c : ℝ} (hU : IsUpsilon γ U) {Ω : Type*}
  [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ}
  (hα : ExtendedSeiberg3 γ a b c) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)

include hγ hμ hγ2 hα

/-- The finite DOZZ formula is continuous in gamma for every characterized Upsilon family. -/
theorem roots_dozzFormula_gamma_continuousAt {U : ℝ → ℂ → ℂ} (hU : ∀ g ∈ Ioo 0 2, IsUpsilon g (U g)) (hs : ∀ n : ℕ, sExp γ a b c ≠ -n) :
    ContinuousAt (fun g => dozzFormula g μ (U g) a b c) γ := by
  have hUc (w : ℝ → ℂ) (hw : ContinuousAt w γ) : ContinuousAt (fun g => U g (w g)) γ := ((IsUpsilon.continuousOn_uncurry hU).continuousAt
                                                                                           ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hγ, hγ2⟩, by simp⟩)).comp (f := fun g : ℝ => (g, w g)) (continuousAt_id.prodMk hw)
  have hQ := continuousAt_Q _ hγ.ne'
  have hQc := Complex.continuous_ofReal.continuousAt.comp hQ
  have hbase : ContinuousAt (fun g : ℝ => ((_ * (g / 2) ^ (2 - g ^ 2 / 2) : ℝ) : ℂ)) γ :=
    Complex.continuous_ofReal.continuousAt.comp ((show ContinuousAt (fun g => dozzBase g μ) γ by
      have hr : 0 < γ ^ 2 / 4 ∧ γ ^ 2 / 4 < 1 := ⟨by positivity, by nlinarith only [hγ, hγ2]⟩
      have hx : ( (γ : ℂ) ^ 2 / 4 ).re = γ ^ 2 / 4 := by
        rw [show  (γ : ℂ) ^ 2 / 4  = ((γ ^ 2 / 4 : ℝ) : ℂ) by simp, Complex.ofReal_re]
      exact (continuousAt_const.mul continuousAt_const).mul (Complex.continuous_re.continuousAt.comp ((continuousAt_lFun (ne_neg_nat_of_re_pos (by linarith)) (ne_neg_nat_of_re_pos (by simp_all))).comp (f := fun g : ℝ => (g : ℂ) ^ 2 / 4) (by fun_prop)))).mul ((continuousAt_id.div_const 2).rpow (by fun_prop) (Or.inl (by positivity))))
  have hp := hbase.cpow ((continuousAt_const.mul hQc |>.sub continuousAt_const).div
                           Complex.continuous_ofReal.continuousAt (Complex.ofReal_ne_zero.mpr hγ.ne') : ContinuousAt (fun g : ℝ => (2 * Q g - ((a : ℂ) + b + c)) / g) γ) (Complex.ofReal_mem_slitPlane.mpr (dozzFormula_base_pos hγ hγ2 hμ))
  exact (hp.mul ((((show ContinuousAt _ γ by
      apply (hUc (fun g => (g / 2 : ℝ)) (by fun_prop)).congr_of_eventuallyEq
      filter_upwards [(isOpen_Ioo.mem_nhds ⟨hγ, hγ2⟩)] with g hg
      simpa using IsUpsilon.deriv_zero hg.1 hg.2 (hU g hg)).mul (by fun_prop)).mul (by fun_prop)).mul (by fun_prop))).div ((((hUc _ (by fun_prop)).mul
                           (by fun_prop)).mul (by fun_prop)).mul (by fun_prop)) (roots_dozz_denominator_ne_zero hγ2 hγ (hU γ ⟨hγ, hγ2⟩) hα hs)

omit hμ

/-- Strict extended charges persist when gamma varies near an admissible value. -/
theorem roots_extended_parameters_nhds :
    ∀ᶠ g  in nhds γ, 0 < g ∧ g < 2 ∧ ExtendedSeiberg3 g a b c := by
  filter_upwards [(continuousAt_id.tendsto.prodMk_nhds tendsto_const_nhds).eventually (extendedSeibergN_mem_nhds hγ hγ2 (extendedSeibergN_of_extendedSeiberg3 hα))] with g hg
  exact ⟨hg.1, hg.2.1, by
      have h : ExtendedSeibergN g ![a, b, c] := hg.2.2
      have he : nPointSExp g ![a, b, c] = sExp g a b c := by
        simp [nPointSExp, sExp, Fin.sum_univ_three]
      exact ⟨h.1 0, h.1 1, h.1 2, lt_min (by simpa only [he] using h.2.1)
                               (lt_min (by simpa only [he, Matrix.cons_val_zero] using h.2.2 0)
                                 (lt_min (by simpa only [he, Matrix.cons_val_zero, Matrix.cons_val_one] using h.2.2 1) (by simpa only [he, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using h.2.2 2)))⟩⟩

omit hγ2 hα

/-- Irrational squared parameters occur in every neighborhood of a positive gamma. -/
theorem roots_frequently_irrational_sq :
    ∃ᶠ g  in nhds γ, Irrational (g ^ 2) := by
  rw [Filter.frequently_iff]
  intro V hV
  have ht : Tendsto Real.sqrt (nhds (γ ^ 2)) (nhds γ) := by
    have ht := Real.continuous_sqrt.tendsto (γ ^ 2)
    have he  := Real.sqrt_sq hγ.le
    grind
  have hq : ∀ᶠ q  in nhds (γ ^ 2), Real.sqrt q ∈ V ∧ 0 ≤ q := by
    filter_upwards [ht.eventually hV,   continuousAt_const.eventually_lt  continuousAt_id  (by positivity : (0 : ℝ) < γ ^ 2)  ] with q hq hpos
    exact ⟨hq, hpos.le⟩
  have hi  :=
    mem_closure_iff_frequently.mp (dense_irrational (γ ^ 2))
  obtain ⟨q, hqi, hqV, hqpos⟩ := (hi.and_eventually hq).exists
  grind

omit hγ

/-- The zero-mode exponent is continuous as gamma varies away from zero. -/
theorem roots_sExp_gamma_continuousAt (hγ : γ ≠ 0) :
    ContinuousAt (fun g => sExp g a b c) γ := (continuousAt_const.sub (continuousAt_const.mul (continuousAt_Q _ hγ))).div continuousAt_id hγ

include hU

/-- Upsilon existence supplies a subcritical family taking the prescribed entire function at gamma. -/
theorem roots_Upsilon_family_through :
    ∃ V : ℝ → ℂ → ℂ, V γ = U ∧ ∀ g ∈ Ioo 0 2, IsUpsilon g (V g) := by
  classical
  let V g := if hg : g ∈ Ioo (0 : ℝ) 2 then
Classical.choose (exists_IsUpsilon hg.1 hg.2) else fun _ => 0
  refine ⟨fun g => if g = γ then U else V g, by simp, ?_⟩
  grind

include hγ hμ hγ2 hs

/-- The calibrated residual identity is the only additional input `hresidual` of the finite root
assembly. The input below is the complete statement of `DOZZ.unitVolume_residual_factor_eq_one`; the
full dual-shift statement is not used. -/
theorem dozz_main_of_residual_factor (hα : ExtendedSeiberg3 γ α₁ α₂ α₃) {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) (hresidual : ∀
    {Ω : Type u} [MeasurableSpace Ω] P X
    M γ μ η U
    (_hγ : 0 < γ) (_hγ2 : γ < 2) (_hγirr : Irrational (γ ^ 2)) (_hμ : 0 < μ)
    (_hη : 0 < η ∧ Q γ - 2 * η > γ ∧ 3 * η < Q γ)
    (_hX : IsEquatorGFF P X) (_hM : IsGMCOf P X γ M)
    (_hU : IsUpsilon γ U),
    ∃ B : ℝ → Ω → BrownianPath ×
        BrownianPath,
      ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α, γ / 2 < α → α < Q γ →
            IsReflectionData P γ α (B α) Z) ∧
            ∃ cγ , cγ = 1 ∧
              ∀ α₁ α₂ α₃ ,
                Q γ - η < α₁ → α₁ < Q γ →
                Q γ - η < α₂ → α₂ < Q γ →
                Q γ - η < α₃ → α₃ < Q γ →
                   unitVolumeStructureConstant P M γ α₁ α₂ α₃  =
                    cγ * (μ ^  (sExp γ α₁ α₂ α₃ : ℂ)  /
                      Complex.Gamma (sExp γ α₁ α₂ α₃) *
                        dozzFormula γ μ U α₁ α₂ α₃)) :
     structureConstant P M γ μ α₁ α₂ α₃  = dozzFormula γ μ U α₁ α₂ α₃ := by
  obtain ⟨N, hNγ, hN⟩ := (show ∃ N : ℝ → Ω → Measure ℂ, N γ = M ∧ ∀ g, 0 < g → g < 2 → IsGMCOf P X g (N g) by
      classical
      have hex : ∀ g ∈ Ioo (0 : ℝ) 2, ∃ N : Ω → Measure ℂ, IsGMCOf P X g N := by
        intro g hg
        obtain ⟨Xc, N, _hc, hN⟩ := equatorGFF_circle_average_GMC_exists P X hX g hg.1 hg.2
        exact ⟨N, hN⟩
      let N := fun g : ℝ => if hg : g ∈ Ioo (0 : ℝ) 2 then Classical.choose (hex g hg) else fun _ => 0
      refine ⟨fun g => if g = γ then M else N g, by simp only [ite_true], ?_⟩
      intro g hg hg2
      by_cases he : g = γ
      · subst g
        simpa only [ite_true] using hM
      · simp only [ite_eq_right he, N, dite_eq_left (show g ∈ Ioo (0 : ℝ) 2 from ⟨hg, hg2⟩)]
        apply Classical.choose_spec <;> assumption)
  obtain ⟨V, hVγ, hV⟩ := roots_Upsilon_family_through hU
  have he := tendsto_nhds_unique_of_frequently_eq (Complex.continuous_ofReal.continuousAt.comp
                                                     (show ContinuousAt (fun g => structureConstant P (N g) g μ α₁ α₂ α₃) γ by
      have hS := roots_sExp_gamma_continuousAt (a := α₁) (b := α₂) (c := α₃) hγ.ne'
      simpa only [Function.comp_def, Pi.mul_def, Pi.neg_def, residue_structureConstant_eq_unitVolume] using (((Real.continuous_const_rpow hμ.ne').continuousAt.comp hS.neg).mul ((Real.differentiableAt_Gamma hs).continuousAt.comp (f := fun g => sExp g α₁ α₂ α₃) hS)).mul (by
          obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (roots_extended_parameters_nhds hγ hγ2 hα)
          let J := Icc (γ - R / 2) (γ + R / 2)
          let A := fun g : ℝ => (g, (![α₁, α₂, α₃] : Fin 3 → ℝ))
          have hAc : Continuous A := continuous_id.prodMk continuous_const
          exact ((continuousOn_unitVolumeStructureConstant hX hN (isCompact_Icc.image hAc) (by
           rintro q ⟨g, hg, rfl⟩
           exact (show ∀ g ∈ J, 0 < g ∧ g < 2 ∧ ExtendedSeiberg3 g α₁ α₂ α₃ by
               intro g hg
               apply hball
               rw [Metric.mem_ball, Real.dist_eq, abs_lt]
               grind) g hg)).comp hAc.continuousOn fun g => mem_image_of_mem A).continuousAt (Icc_mem_nhds (by linarith)
            (by linarith))))).tendsto (roots_dozzFormula_gamma_continuousAt hγ hμ hγ2 hα hV hs).tendsto (by
      apply ((roots_frequently_irrational_sq hγ).and_eventually
 ((roots_extended_parameters_nhds hγ hγ2 hα).and (show ∀ᶠ g : ℝ in nhds γ, ∀ n : ℕ, sExp g α₁ α₂ α₃ ≠ -(n : ℝ) by
          filter_upwards [ (show ContinuousAt (fun g  => (Complex.Gamma (sExp g α₁ α₂ α₃))⁻¹) γ by exact Complex.differentiable_one_div_Gamma.continuous.continuousAt.comp  (Complex.continuous_ofReal.continuousAt.comp (roots_sExp_gamma_continuousAt (a := α₁) (b := α₂) (c := α₃) hγ.ne'))).eventually_ne (inv_ne_zero
                       (Complex.Gamma_ne_zero fun n hn => hs n (Complex.ofReal_inj.mp
                       (by simp_all)))) ] with g hg n hn
          grind [Complex.ofReal_neg, Complex.ofReal_natCast]))).mono
      rintro g ⟨hgirr, ⟨hg, hg2, hgα⟩, hgs⟩
      apply (show ∀ (hresidual : ∀ η : ℝ, (0 < η ∧ Q g - 2 * η > g ∧ 3 * η < Q g) → ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ, IsSourceLateralProjection P X g ((N g) : Ω → Measure ℂ) Z ∧ (∀ α, g / 2 < α → α < Q g → IsReflectionData P g α (B α) Z) ∧ ∃ cγ : ℂ, cγ = 1 ∧ ∀ α₁ α₂ α₃ : ℝ, Q g - η < α₁ → α₁ < Q g → Q g - η < α₂ → α₂ < Q g → Q g - η < α₃ → α₃ < Q g → (unitVolumeStructureConstant P ((N g) : Ω → Measure ℂ) g α₁ α₂ α₃ : ℂ) = cγ * ((μ : ℂ) ^ (sExp g α₁ α₂ α₃ : ℂ) / Complex.Gamma (sExp g α₁ α₂ α₃) * dozzFormula g μ ((V g) : ℂ → ℂ) α₁ α₂ α₃)) (a b c : ℝ) (hα : ExtendedSeiberg3 g a b c) (hs : ∀ n : ℕ, sExp g a b c ≠ -(n : ℝ)), (structureConstant P ((N g) : Ω → Measure ℂ) g μ a b c : ℂ) = dozzFormula g μ ((V g) : ℂ → ℂ) a b c by
          intro hresidual a b c hα hs
          obtain ⟨η, hη, _hsmall, hηshift, hηQ⟩ := (show ∃ η : ℝ, 0 < η ∧ η ≤ g / 4 ∧ Q g - 2 * η > g ∧ 3 * η < Q g by
              have hQ : g < Q g := by
                have hq : g / 2 < 2 / g := by
                  gcongr
                unfold Q
                linarith
              have hη : 0 <  min ((Q g - g) / 8) (g / 4)  := lt_min (by positivity) (by positivity)
              grind)
          obtain ⟨B, Z, _hZ, _hB, cγ, hcγ, hcube⟩ := hresidual η ⟨hη, hηshift, hηQ⟩
          have hGamma : Complex.Gamma (sExp g a b c : ℂ) ≠ 0 := Complex.Gamma_ne_zero (fun n hn =>
            hs n (Complex.ofReal_inj.mp (by grind [Complex.ofReal_neg, Complex.ofReal_natCast])))
          have hpow : (μ : ℂ) ^ (sExp g a b c : ℂ) ≠ 0 :=
            Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hμ.ne'))
          apply mul_left_cancel₀ (div_ne_zero hpow hGamma)
          exact (roots_unitVolume_normalization hμ hs P ((N g) : Ω → Measure ℂ)).trans (roots_unitVolume_of_cube hg hg2 hμ hη hηQ (hV g ⟨hg, hg2⟩) hX (hN g hg hg2) (by grind) hα hs))
      · intro η hη
        apply hresidual <;> grind
      · assumption
      assumption)
  grind

include hX hM

omit hs in
theorem dozz_unitVolume (hα : ExtendedSeiberg3 γ α₁ α₂ α₃) :
    Tendsto
      (fun a  =>
        (μ ^ (sExp γ a.1 a.2.1 a.2.2 : ℂ) / Complex.Gamma (sExp γ a.1 a.2.1 a.2.2)) *
          dozzFormula γ μ U a.1 a.2.1 a.2.2)
      (𝓝[{a | ExtendedSeiberg3 γ a.1 a.2.1 a.2.2 ∧
              ∀ n : ℕ, sExp γ a.1 a.2.1 a.2.2 ≠ -n}] (α₁, α₂, α₃))
      (𝓝 (unitVolumeStructureConstant P M γ α₁ α₂ α₃)) := by
  obtain ⟨V, hVo, _hVα, f, hfd, hfv⟩ :=
    unitVolumeStructureConstant_holomorphic_near_extended_domain hX hγ hγ2 hM
  let A : ℝ × ℝ × ℝ → Fin 3 → ℂ := fun a => complexifyNCharges ![a.1, a.2.1, a.2.2]
  have hA : Continuous A := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous fun a : ℝ × _ => (a.1 : ℂ)
      fun_prop
    · change Continuous fun a : ℝ × ℝ × ℝ => (a.2.1 : ℂ)
      fun_prop
    · change Continuous fun a : ℝ × ℝ × ℝ => (a.2.2 : ℂ)
      fun_prop
  have hpoint : A (α₁, α₂, α₃) ∈ V := _hVα _ hα
  have hl : Tendsto (fun a => f (A a))
      (𝓝[{a  | ExtendedSeiberg3 γ a.1 a.2.1 a.2.2 ∧
        ∀ n : ℕ, sExp γ a.1 a.2.1 a.2.2 ≠ -n}] (α₁, α₂, α₃))
      (𝓝 (unitVolumeStructureConstant P M γ α₁ α₂ α₃)) := by
    have he : f (A (α₁, α₂, α₃)) = (unitVolumeStructureConstant P M γ α₁ α₂ α₃ : ℂ) :=
      hfv _ hα
    rw [← he]
    exact ((hfd.continuousOn.continuousAt (hVo.mem_nhds hpoint)).comp
              hA.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [show f _ = (unitVolumeStructureConstant P M γ a.1 a.2.1 a.2.2) from
    hfv ![a.1, a.2.1, a.2.2] ha.1, ← roots_unitVolume_normalization hμ ha.2 P M, dozz_main_of_residual_factor hγ hμ hγ2 ha.2 hU ha.1 hX hM DOZZ.Proofs.unitVolume_residual_factor_eq_one]

theorem dozz_main (hα : ExtendedSeiberg3 γ α₁ α₂ α₃) :
     structureConstant P M γ μ α₁ α₂ α₃  = dozzFormula γ μ U α₁ α₂ α₃ := by
  grind [dozz_main_of_residual_factor, DOZZ.Proofs.unitVolume_residual_factor_eq_one]

end DOZZ.Proofs
