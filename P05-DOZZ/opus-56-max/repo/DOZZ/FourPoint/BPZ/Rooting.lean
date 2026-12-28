module

public import DOZZ.FourPoint.Reflected.LateralCutoffCovariance
public import DOZZ.GMC.Construction.RootedIdentity
import DOZZ.GMC.SharpMoments.MomentRange
import DOZZ.GMC.SharpMoments.SeibergMoment
import DOZZ.GMC.SharpMoments.SeibergPieces
import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public section

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {γ χ α₁ α₂ α₃ : ℝ}

/-- The density of the rooted measure is measurable. -/
theorem measurable_gmcRootedDensity (u : ℂ) :
    Measurable fun x  => ENNReal.ofReal (Real.exp (γ ^ 2 * gffKernel u x)) := by
  refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
  refine Measurable.const_mul ?_ _
  exact (((measurable_const.sub measurable_id).norm.log.neg).add
    measurable_const).add
    (Real.measurable_log.comp bpz_measurable_normPlus)

/-- The rooted measure dominates `2^{-γ²}` times the measure. -/
theorem lintegral_le_lintegral_gmcRootedMeasure (u : ℂ) (m : Measure ℂ) (g : ℂ → ℝ≥0∞)
    (hg : Measurable g) :
    ENNReal.ofReal (2 ^ (-γ ^ 2)) * ∫⁻ x, g x ∂m ≤
      ∫⁻ x, g x ∂gmcRootedMeasure γ u m := by
  rw [gmcRootedMeasure, lintegral_withDensity_eq_lintegral_mul _
    (measurable_gmcRootedDensity u) hg, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  simp
  gcongr
  rw [Real.rpow_def_of_pos (by positivity)]
  apply Real.exp_le_exp.mpr
  have  : -Real.log 2 ≤ gffKernel u x := by
      unfold gffKernel
      have hu := bpz_one_le_normPlus u
      have hx := bpz_one_le_normPlus x
      rcases eq_or_ne u x with h | h
      · grind [sub_self, norm_zero, Real.log_zero, Real.log_nonneg]
      · have hpos  := norm_pos_iff.mpr (sub_ne_zero.mpr h)
        have hle : ‖u - x‖ ≤ 2 * (normPlus u * normPlus x) := by
          have h1 : _ ≤ normPlus u := le_max_right ..
          have h2 : _ ≤ normPlus x := le_max_right ..
          have h3 := norm_sub_le u x
          nlinarith
        have hlog := Real.log_le_log hpos hle
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (bpz_normPlus_pos u).ne' (by positivity)] at hlog
        linarith
  nlinarith

/-- A lower bound by a positive multiple transfers to nonpositive powers, including the case of
an infinite lower bound. -/
theorem bpz_rpow_neg_le_of_le' {a b : ℝ≥0∞} {c : ℝ} (hc : 0 < c)
    (hab : ENNReal.ofReal c * b ≤ a) (q : ℝ) (hq : 0 ≤ q) :
    a ^ (-q) ≤ ENNReal.ofReal (c ^ (-q)) * b ^ (-q) := by
  rcases eq_or_ne b ⊤ with hb | hb
  · rcases hq.eq_or_lt with hq0 | hq0
    · subst hq0
      simp
    simp_all
  · apply bpz_rpow_neg_le_of_le <;> assumption

/-- The rooted bound: a negative power of the mass against a chaos integral is controlled by the
same reference-measure integral, with the constant `2^{γ²q} E[I^{-q}]`. -/
theorem bpz_rooted_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (ε q : ℝ) (hq : 0 ≤ q) (z : ℂ) (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ω, bpzMass γ χ α₁ α₂ α₃ ε (M ω) z ^ (-q) * ∫⁻ x, f x ∂M ω ∂P ≤
      ENNReal.ofReal (2 ^ (γ ^ 2 * q)) *
        (∫⁻ ω, bpzMass γ χ α₁ α₂ α₃ ε (M ω) z ^ (-q) ∂P) *
          ∫⁻ x, f x ∂gmcReferenceMeasure := by
  set F : Measure ℂ → ℝ≥0∞ := fun m => bpzMass γ χ α₁ α₂ α₃ ε m z ^ (-q) with hF
  have hmeasI : AEMeasurable (fun ω => F (M ω)) P := by
    have := gmc_lintegral_aemeasurable (P := P) (X := X) (γ := γ) (M := M) (f := fun x => ENNReal.ofReal (bpzSoftWeight γ χ α₁ α₂ α₃ ε z x)) hX hγ hγ2 hM (ENNReal.measurable_ofReal.comp (measurable_bpzSoftWeight ..))
    exact this.pow_const _
  rw [show ∫⁻ ω, F _ * ∫⁻ x, f x ∂M ω ∂P =
      ∫⁻ ω, ∫⁻ u, f u * F (M ω) ∂M ω ∂P by
      simp [lintegral_mul_const _ hf, mul_comm], equatorGFF_rooted_GMC_identity (P := P) (X := X) (M := M) (H := fun u _ m => f u * F m) hX γ hγ hγ2 hM ((hf.comp measurable_fst).mul (((ENNReal.continuous_rpow_const.measurable).comp (show Measurable _ from Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp (measurable_bpzSoftWeight ..)))).comp (measurable_snd.comp measurable_snd)))]
  calc _
      ≤ ∫⁻ u, ∫⁻ ω, f u * (ENNReal.ofReal ((2 : ℝ) ^ (γ ^ 2 * q)) * F (M ω)) ∂P
          ∂gmcReferenceMeasure := by
        apply lintegral_mono
        intro u
        apply lintegral_mono
        intro ω
        exact mul_le_mul_right ((show ∀ u ω, F (gmcRootedMeasure γ u (M ω)) ≤
      ENNReal.ofReal _ * F (M ω) by
            intro u ω
            have h := bpz_rpow_neg_le_of_le' (by positivity) (show ENNReal.ofReal _ * bpzMass .. ≤ bpzMass γ χ α₁ α₂ α₃ ε (gmcRootedMeasure γ u (M ω)) z from lintegral_le_lintegral_gmcRootedMeasure u _ _
                                                                (ENNReal.measurable_ofReal.comp (measurable_bpzSoftWeight ..))) q hq
            have hpow : ((2 : ℝ) ^ (-γ ^ 2)) ^ (-q) = (2 : ℝ) ^ (γ ^ 2 * q) := by
              rw [← Real.rpow_mul (by norm_num)]
              ring_nf
            grind) u ω) _
    _ = ∫⁻ u, f u * (ENNReal.ofReal ((2 : ℝ) ^ (γ ^ 2 * q)) * ∫⁻ ω, F (M ω) ∂P)
          ∂gmcReferenceMeasure := by
        simp [lintegral_const_mul'' _ (hmeasI.const_mul _), lintegral_const_mul'' _ hmeasI]
    _ = _ := by
        grind [lintegral_mul_const, mul_comm]

end DOZZ.Proofs

end
