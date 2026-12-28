module

public import DOZZ.FourPoint.BPZ.GammaAnalytic
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import DOZZ.FourPoint.BPZ.WardTilt
public import DOZZ.FourPoint.Reflected.LateralCutoffCovariance
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public section

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The rooted expectation of a nonnegative functional is measurable in the root. -/
theorem measurable_bpz_cutoff_root_lintegral (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (r : ℝ)
    (H : ℂ → Measure ℂ → Measure ℂ → ℝ≥0∞)
    (hHm : Measurable  fun p : Ω × ℂ => H p.2 (regularizedGMC P Xc γ r p.1) (M p.1) )
    (hHx : ∀ x, Measurable  fun q : Measure ℂ × Measure ℂ => H x q.1 q.2 ) :
    Measurable  fun x => ∫⁻ ω, H x ((regularizedGMC P Xc γ r ω).withDensity
      (bpzCutRootDensity γ r x)) ((M ω).withDensity (bpzLimRootDensity γ r x)) ∂P  := by
  let _  := hX.1
  simp_rw [fun x => (bpz_cutoff_root_tilt P X hX hγ hγ2 M hM Xc hXc r x _ (hHx x)).symm]
  exact (((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (((hXc.1 r).const_mul γ).sub
             (((measurable_bpz_circle_variance P Xc hXc.1 r).comp measurable_snd).const_mul _)))).mul hHm).comp measurable_swap).lintegral_prod_right'

/-- Integrals of jointly measurable integrands against the cutoff chaos are measurable. -/
theorem measurable_lintegral_regularizedGMC (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ)
    (G : Ω × ℂ → ℝ≥0∞) (hG : Measurable G) :
    Measurable  fun ω => ∫⁻ x, G (ω, x) ∂regularizedGMC P Xc γ r ω  := by
  let _  := hX.1
  set dens : Ω × ℂ → ℝ≥0∞ := fun p => ENNReal.ofReal
    (Real.exp (γ * Xc p.1 p.2 r - γ ^ 2 / 2 * ∫ ω', Xc ω' p.2 r ^ 2 ∂P) *
      normPlus p.2 ^ (-4 : ℝ)) with hdens
  have hdm : Measurable dens := ENNReal.measurable_ofReal.comp (Measurable.mul (Real.measurable_exp.comp (((hXc.1 r).const_mul γ).sub
                                                                             (((measurable_bpz_circle_variance P Xc hXc.1 r).comp measurable_snd).const_mul _))) ((bpz_measurable_normPlus.comp measurable_snd).pow_const _))
  simp_rw [show ∀ ω, ∫⁻ x, G _ ∂regularizedGMC P Xc γ r ω = ∫⁻ x, dens _ * G _ by
      intro ω
      change ∫⁻ x, _ ∂ volume.withDensity _  = _
      have hd : Measurable fun x => dens (ω, x) := hdm.comp (measurable_const.prodMk measurable_id)
      have hg : Measurable fun x => G (ω, x) := hG.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_withDensity_eq_lintegral_mul _ hd hg]
      rfl]
  fun_prop

/-- The signed cutoff rooting identity. -/
theorem bpz_cutoff_deroot_real (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (hMm : Measurable M) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (r : ℝ)
    (F : ℂ → Measure ℂ → Measure ℂ → ℝ)
    (hFm : Measurable  fun p : Ω × ℂ => F p.2 (regularizedGMC P Xc γ r p.1) (M p.1) )
    (hFx : ∀ x, Measurable  fun q : Measure ℂ × Measure ℂ => F x q.1 q.2 )
    (hint : ∫⁻ ω, ∫⁻ x, ENNReal.ofReal |F x (regularizedGMC P Xc γ r ω) (M ω)|
      ∂regularizedGMC P Xc γ r ω ∂P < ⊤) :
    ∫ ω, ∫ x, F x (regularizedGMC P Xc γ r ω) (M ω) ∂regularizedGMC P Xc γ r ω ∂P =
      ∫ x, normPlus x ^ (-4 : ℝ) *
        ∫ ω, F x ((regularizedGMC P Xc γ r ω).withDensity (bpzCutRootDensity γ r x))
          ((M ω).withDensity (bpzLimRootDensity γ r x)) ∂P := by
  set Mr : Ω → Measure ℂ := (regularizedGMC P Xc γ r) with hMr
  set T₁ : ℂ → Ω → Measure ℂ := fun x ω => (Mr ω).withDensity _
  set T₂ : ℂ → Ω → Measure ℂ := fun x ω => (M ω).withDensity _
  set Hp : ℂ → Measure ℂ → Measure ℂ → ℝ≥0∞ := fun x m₁ m₂ => ENNReal.ofReal (F x m₁ m₂)
  set Hn : ℂ → Measure ℂ → Measure ℂ → ℝ≥0∞ := fun x m₁ m₂ => ENNReal.ofReal (-F x m₁ m₂)
  have hHpm : Measurable (fun p : Ω × ℂ => Hp p.2 (Mr p.1) (M p.1)) :=
    ENNReal.measurable_ofReal.comp hFm
  have hHnm : Measurable (fun p : Ω × ℂ => Hn p.2 ..) :=
    ENNReal.measurable_ofReal.comp hFm.neg
  have hHpx x : Measurable (fun q : _ × _ => Hp x q.1 q.2) := ENNReal.measurable_ofReal.comp (hFx x)
  have hHnx x : Measurable (fun q : _ × _ => Hn x q.1 q.2) := ENNReal.measurable_ofReal.comp (by fun_prop)
  have hp := bpz_cutoff_deroot P X hX hγ hγ2 M hM Xc hXc r Hp hHpm hHpx
  have hn := bpz_cutoff_deroot P X hX hγ hγ2 M hM Xc hXc r Hn hHnm hHnx
  have habs ω x : ENNReal.ofReal |F x (Mr ω) (M ω)| =
      Hp x (Mr ω) (M ω) + Hn x (Mr ω) (M ω) := by
    grind [ENNReal.ofReal_of_nonpos, add_zero, zero_add]
  -- finiteness of the two parts
  have hApm : Measurable (fun ω => ∫⁻ x, Hp x (Mr ω) (M ω) ∂Mr ω) :=
    measurable_lintegral_regularizedGMC P X hX Xc hXc γ r _
      hHpm
  have hAnm : Measurable (fun ω => ∫⁻ x, Hn x (Mr ω) (M ω) ∂Mr ω) :=
    measurable_lintegral_regularizedGMC P X hX Xc hXc γ r _
      hHnm
  have hAp : ∫⁻ ω, ∫⁻ x, Hp x (Mr ω) (M ω) ∂Mr ω ∂P < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun x => ?_) hint
    simp_all
  have hAn : ∫⁻ ω, ∫⁻ x, Hn x (Mr ω) (M ω) ∂Mr ω ∂P < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun x => ?_) hint
    simp_all
  -- the left side
  have hLHS : ∫ ω, ∫ x, F x (Mr ω) (M ω) ∂Mr ω ∂P =
      (∫⁻ ω, ∫⁻ x, Hp x (Mr ω) (M ω) ∂Mr ω ∂P).toReal -
        (∫⁻ ω, ∫⁻ x, Hn x (Mr ω) (M ω) ∂Mr ω ∂P).toReal := by
    rw [integral_congr_ae (by
        filter_upwards [(ae_lt_top (measurable_lintegral_regularizedGMC P X hX Xc hXc γ r
                                      (fun p => ENNReal.ofReal |F p.2 ..|)
                                      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hFm))) hint.ne)] with ω hω
        exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part (by
            refine ⟨(hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
            rw [hasFiniteIntegral_iff_norm]
            assumption)), integral_sub
      (integrable_toReal_of_lintegral_ne_top hApm.aemeasurable hAp.ne)
      (integrable_toReal_of_lintegral_ne_top hAnm.aemeasurable hAn.ne), integral_toReal hApm.aemeasurable (ae_lt_top hApm hAp.ne), integral_toReal hAnm.aemeasurable (ae_lt_top hAnm hAn.ne)]
  -- the right side
  set c : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (normPlus x ^ (-4 : ℝ)) with hc
  have hcm : Measurable c := ENNReal.measurable_ofReal.comp (bpz_measurable_normPlus.pow_const _)
  have hBpm' : Measurable fun x => _ * ∫⁻ ω, Hp x (T₁ x ω) (T₂ x ω) ∂P := hcm.mul (measurable_bpz_cutoff_root_lintegral P X hX hγ hγ2 M hM Xc hXc r Hp hHpm hHpx)
  have hBnm' : Measurable fun x => _ * ∫⁻ ω, Hn x (T₁ x ω) (T₂ x ω) ∂P := hcm.mul (measurable_bpz_cutoff_root_lintegral P X hX hγ hγ2 M hM Xc hXc r Hn hHnm hHnx)
  have hBp : ∫⁻ x, c x * ∫⁻ ω, Hp x (T₁ x ω) (T₂ x ω) ∂P < ⊤ := by grind
  have hBn : ∫⁻ x, c x * ∫⁻ ω, Hn x (T₁ x ω) (T₂ x ω) ∂P < ⊤ := by grind
  have hfinp := ae_lt_top hBpm' hBp.ne
  have hfinn := ae_lt_top hBnm' hBn.ne
  have hRHS : ∫ x, normPlus x ^ (-4 : ℝ) * ∫ ω, F x (T₁ x ω) (T₂ x ω) ∂P =
      (∫⁻ x, c x * ∫⁻ ω, Hp x (T₁ x ω) (T₂ x ω) ∂P).toReal -
        (∫⁻ x, c x * ∫⁻ ω, Hn x (T₁ x ω) (T₂ x ω) ∂P).toReal := by
    have hcongr : (fun x => normPlus x ^ (-4 : ℝ) * ∫ ω, F x (T₁ x ω) (T₂ x ω) ∂P) =ᵐ[volume]
        fun x => (c x * ∫⁻ ω, Hp x (T₁ x ω) (T₂ x ω) ∂P).toReal -
          (c x * ∫⁻ ω, Hn x (T₁ x ω) (T₂ x ω) ∂P).toReal := by
      filter_upwards [hfinp, hfinn] with x hxp hxn
      have hc0 : c x ≠ 0 := (show ∀ x : ℂ, ENNReal.ofReal (normPlus x ^ (-4 : ℝ)) ≠ 0 by
          intro x
          exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (bpz_normPlus_pos x) _)).ne') x
      have hmeasω : Measurable fun ω => F x (T₁ ..) (T₂ ..) :=
        (hFx x).comp (((show ∀ x, Measurable (T₁ x) by
          intro x
          refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
          rw [show (fun ω => T₁ x ω t) = (fun μ : Measure ℂ =>
              ∫⁻ y, t.indicator (bpzCutRootDensity γ r x) y ∂μ) ∘
                (regularizedGMC P Xc γ r) by
              grind [withDensity_apply, lintegral_indicator]]
          exact (Measure.measurable_lintegral ((measurable_bpzCutRootDensity ..).indicator ht)).comp
            (regularizedGMC_measurable γ r hX hXc)) x).prodMk ((show ∀ x, Measurable (T₂ x) by
          intro x
          refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
          rw [show (fun ω => T₂ x ω t) = (fun μ : Measure ℂ =>
              ∫⁻ y, t.indicator (bpzLimRootDensity γ r x) y ∂μ) ∘ M by
              grind [withDensity_apply, lintegral_indicator]]
          exact (Measure.measurable_lintegral ((measurable_bpzLimRootDensity ..).indicator ht)).comp
            hMm) x))
      rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (by
          refine ⟨hmeasω.aestronglyMeasurable, ?_⟩
          rw [hasFiniteIntegral_iff_norm]
          simp
          simp_rw [show ∀ ω, ENNReal.ofReal |F x (T₁ x ω) (T₂ x ω)| =
              Hp .. + Hn .. by
              intro ω
              simp only [Hp, Hn]
              rcases le_total 0 (F x (T₁ ..) (T₂ ..)) with h | h
              · rw [abs_of_nonneg h, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h), add_zero]
              simp [abs_of_nonpos h, ENNReal.ofReal_of_nonpos h]]
          have hmHp : Measurable fun ω => Hp .. :=
            ENNReal.measurable_ofReal.comp hmeasω
          rw [lintegral_add_left hmHp]
          exact ENNReal.add_lt_top.mpr ⟨by
              rcases ENNReal.mul_lt_top_iff.mp hxp with h | h | h
              · exact h.2
              · exact absurd h hc0
              simp [h], by
              rcases ENNReal.mul_lt_top_iff.mp hxn with h | h | h
              · exact h.2
              · exact absurd h hc0
              simp [h]⟩), ENNReal.toReal_mul,
        ENNReal.toReal_mul, hc, ENNReal.toReal_ofReal (Real.rpow_nonneg
          (bpz_normPlus_pos x).le _)]
      ring
    rw [integral_congr_ae hcongr, integral_sub
      (integrable_toReal_of_lintegral_ne_top hBpm'.aemeasurable hBp.ne)
      (integrable_toReal_of_lintegral_ne_top hBnm'.aemeasurable hBn.ne), integral_toReal hBpm'.aemeasurable hfinp, integral_toReal hBnm'.aemeasurable hfinn]
  grind

end DOZZ.Proofs

end
