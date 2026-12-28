module

public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.GMC.SharpMoments.SeibergWeight
import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.DualCrossingL
import DOZZ.GMC.Construction.RootedMeasureKernel
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.FourPoint.TwoRootedDomination
public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
import Mathlib.Tactic
public import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.Brownian.Reflection.LastCut
public import DOZZ.Brownian.Reflection.MomentAssembly
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Hypergeom.Planar.TaylorFiniteDifference
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {κ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {p : ℝ} {P : Measure Ω} (γ : ℝ) {η : ℝ}
  {f : ℂ → ℂ} (hp : 0 < p) (hγ : 0 < γ) (hf : DOZZ.IsComplexLittleOAtZero κ f) (hη : κ < η)

/-- The fusion kernel is jointly measurable in the negative insertion and the integration point. -/
theorem fusion_measurable_gammaHalfKernel (α₁ α₂ α₃ : ℝ) :
    Measurable  fun q : ℂ × ℂ => gammaHalfKernel γ α₁ α₂ α₃ q.1 q.2  := by
  unfold gammaHalfKernel normPlus
  fun_prop

include hγ in
/-- The rooted mass used in fusion has the shifted-charge interpretation almost surely. -/
theorem fusion_gammaHalfRootedMass_eq_ae {X : Ω → Distr} (hX : IsEquatorGFF P X) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) (α₁ α₂ α₃ : ℝ) :
    ∀ᵐ ω ∂P, gammaHalfRootedMass γ α₁ α₂ α₃ M ω =
      coulombMass γ (M ω) ![α₁ + γ / 2, α₂] ![0, 1] α₃ := by
  filter_upwards [gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0] with ω hω
  show coulombMass γ _ ![-γ / 2, α₁, α₂] .. = coulombMass γ _ ![α₁ + γ / 2, α₂] ..
  have hd : Measurable  fun x : ℂ =>
      ENNReal.ofReal (Real.exp (γ ^ 2 * gffKernel 0 x))  := ENNReal.measurable_ofReal.comp
                                                         (measurable_const.mul (measurable_pointRootPotential.comp
                                                          (measurable_const.prodMk measurable_id))).exp 
  rw [coulombMass_eq_lintegral_coulombWeight, gmcRootedMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hd (measurable_coulombWeight ..),
    coulombMass_eq_lintegral_coulombWeight]
  apply lintegral_congr_ae
  have hx : ∀ᵐ x ∂( M ω  : Measure ℂ), x ≠ (0 : ℂ) := by
    rw [ae_iff]
    simpa using hω
  filter_upwards [hx] with x hx
  show ENNReal.ofReal _ * coulombWeight .. = coulombWeight ..
  have hd : 0 < normPlus x / ‖x‖ := div_pos (lt_of_lt_of_le zero_lt_one (le_max_left ..)) (norm_pos_iff.mpr hx)
  rw [show Real.exp _ = (normPlus x / ‖x‖) ^  γ ^ 2  by
      have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hp : 0 < normPlus x := lt_of_lt_of_le zero_lt_one (le_max_left ..)
      rw [Real.rpow_def_of_pos (by positivity), Real.log_div hp.ne' hn.ne']
      simp only [gffKernel, zero_sub, norm_neg, normPlus, norm_zero, max_eq_left zero_le_one,
        Real.log_one, add_zero]
      ring_nf]
  simp only [coulombWeight, Fin.prod_univ_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.prod_univ_zero, mul_one, sub_zero]
  rw [ fun e => coulombWeight_rpow_ofReal e hd ,  fun e => coulombWeight_rpow_ofReal e hd ,
     fun e => coulombWeight_rpow_ofReal e hd , ← mul_assoc, ← mul_assoc, coulombWeight_ofReal_rpow_mul hd,
    ← mul_assoc, coulombWeight_ofReal_rpow_mul hd]
  ring_nf

/-- The mass difference is small unless a local error or the exterior difference is large.
This estimate requires no first moment of the exterior part. -/
theorem fusion_probability_split_bound {Zr Z badr badl goodr goodl : Ω → ℝ≥0∞} (hZr : ∀ᵐ ω ∂P, Zr ω = badr ω + goodr ω) (hZ : ∀ᵐ ω ∂P, Z ω = badl ω + goodl ω) (hbr : ∀ᵐ ω ∂P, badr ω ≠ ⊤) (hbl : ∀ᵐ ω ∂P, badl ω ≠ ⊤) (hgr : ∀ᵐ ω ∂P, goodr ω ≠ ⊤) (hgl : ∀ᵐ ω ∂P, goodl ω ≠ ⊤) {e : ℝ} (he : 0 < e) {ε : ℝ≥0∞} (hεe : ENNReal.ofReal e ≤ ε) :
    P {ω | ε ≤ edist (Zr ω).toReal (Z ω).toReal} ≤
      P {ω | ENNReal.ofReal (e / 3) ≤ badr ω} +
      P {ω | ENNReal.ofReal (e / 3) ≤ badl ω} +
      P {ω | ENNReal.ofReal (e / 3) ≤ ENNReal.ofReal |(goodr ω).toReal - (goodl ω).toReal|} := by
  set a : ℝ≥0∞ := ENNReal.ofReal _ with ha
  set B1 : Set Ω := {ω | a ≤ badr ω} with hB1
  set B2 : Set Ω := {ω | a ≤ badl ω} with hB2
  set B3 : Set Ω := {ω | a ≤ ENNReal.ofReal _} with hB3
  exact (measure_mono_ae (by
      filter_upwards [hZr, hZ, hbr, hbl, hgr, hgl] with ω h1 h2 h3 h4 h5 h6 hA
      rcases le_of_three_le_sum ((ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp (hεe.trans (by
                                   grind [edist_dist, Real.dist_eq]))) (toReal_abs_sub_le_of_split h1 h2 h3 h5 h4 h6) with hx | hx | hx
      · left; left
        show a ≤ badr ω
        rw [ha, ← ENNReal.ofReal_toReal h3]
        gcongr
      · left; right
        show a ≤ badl ω
        rw [ha, ← ENNReal.ofReal_toReal h4]
        gcongr
      · right
        exact ENNReal.ofReal_le_ofReal hx)).trans ((measure_union_le ..).trans
(add_le_add_left (measure_union_le ..) _))

/-- The complex norm convention agrees with a signed real remainder limit. -/
theorem isComplexLittleOAtZero_ofReal_iff (f : ℂ → ℝ) :
    IsComplexLittleOAtZero κ (fun z =>  f z ) ↔
      Tendsto (fun z => f z / ‖z‖ ^ κ)
        (nhdsWithin 0 {z  | z ≠ 0}) (nhds 0) := by
  unfold IsComplexLittleOAtZero
  simp [tendsto_zero_iff_norm_tendsto_zero]

include hf

/-- Addition preserves the little-o remainder convention. -/
theorem IsComplexLittleOAtZero.add {g : ℂ → ℂ} (hg : DOZZ.IsComplexLittleOAtZero κ g) :
    DOZZ.IsComplexLittleOAtZero κ  fun z => f z + g z  := by
  apply squeeze_zero fun z => div_nonneg (norm_nonneg _) (by positivity)
  · intro z
    exact (div_le_div_of_nonneg_right (norm_add_le ..) (by positivity)).trans_eq (add_div ..)
  · simpa using hf.add hg

/-- Multiplication by a fixed scalar preserves the little-o convention. -/
theorem IsComplexLittleOAtZero.const_mul (c : ℂ) :
    DOZZ.IsComplexLittleOAtZero κ  fun z => c * f z  := by
  unfold DOZZ.IsComplexLittleOAtZero at hf ⊢
  simpa only [norm_mul, mul_div_assoc, mul_zero] using hf.const_mul _

omit hf

include hη

/-- A strictly higher power of the radius is negligible at the reflected scale. -/
theorem reflected_radius_power_ratio_tendsto :
    Tendsto (fun z : ℂ => ‖z‖ ^ η / ‖z‖ ^ κ)
      (nhdsWithin 0 {z  | z ≠ 0}) (nhds 0) := by
  have he  := sub_pos.mpr hη
  apply (show Tendsto (fun z  => ‖z‖ ^ (η - κ))
      _ _ by simpa only [Function.comp_def, norm_zero, Real.zero_rpow he.ne'] using (((Real.continuous_rpow_const he.le).comp continuous_norm).tendsto
                                                                                                                 (0 : ℂ)).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  apply Real.rpow_sub <;> positivity

/-- Uniform power bounds suffice for every decorrelation and buffer remainder. -/
theorem isComplexLittleOAtZero_of_norm_le_power {C : ℝ} (hb : ∀ᶠ z in nhdsWithin 0 {z  | z ≠ 0}, ‖f z‖ ≤ C * ‖z‖ ^ η) :
    DOZZ.IsComplexLittleOAtZero κ f := by
  have ht := (reflected_radius_power_ratio_tendsto hη).const_mul C
  apply squeeze_zero' (Filter.Eventually.of_forall fun z =>
   div_nonneg (norm_nonneg _) (by positivity))
  · filter_upwards [hb] with z hz
    exact (div_le_div_of_nonneg_right hz (Real.rpow_nonneg (norm_nonneg z) κ)).trans_eq (mul_div_assoc ..)
  grind

omit hη

/-- At zero the half-charge kernel has exactly the effective first charge `α₁-γ/2`. -/
theorem reflected_zero_kernel_weight (α₁ α₂ α₃ : ℝ) {x : ℂ} (hx : x ≠ 0) (hx1 : x ≠ 1) :
    gammaHalfKernel γ α₁ α₂ α₃ 0 x =
      normPlus x ^ (γ * ( α₁ - γ / 2  + α₂ + α₃)) /
        (‖x‖ ^ (γ * (α₁ - γ / 2)) * ‖x - 1‖ ^ (γ * α₂)) := by
  have hprod := Real.rpow_add (norm_pos_iff.mpr hx) (γ ^ 2 / 2) (γ * (α₁ - γ / 2))
  rw [show γ ^ 2 / 2 + γ * (α₁ - γ / 2) = γ * α₁ by ring] at hprod
  unfold gammaHalfKernel
  rw [sub_zero, hprod,
    show α₁ + α₂ + α₃ - γ / 2 =  α₁ - γ / 2  + α₂ + α₃ by ring]
  field_simp

include hγ in
/-- The same supplied reflection witness gives the exponentially small moment gap between
the full mass and every nonnegative last-cut level. -/
theorem dual_reflection_cut_moment_gap {α q : ℝ} (hγ₂ : γ < 2) {B : Ω → BrownianPath × BrownianPath} {Z : Ω → Measure ℝ} (hα : α < Q γ) (hData : IsReflectionData P γ α B Z) (hq0 : 0 < q) (hq : q < 4/γ^2) :
    ∃ C , 0 ≤ C ∧ ∀ c , 0 ≤ c →
      0 ≤ (∫⁻ ω, twoSidedReflectionMass γ B Z ω^q ∂P).toReal-
        (∫⁻ ω, twoSidedReflectionCutMass γ c B Z ω^q ∂P).toReal ∧
      (∫⁻ ω, twoSidedReflectionMass γ B Z ω^q ∂P).toReal-
        (∫⁻ ω, twoSidedReflectionCutMass γ c B Z ω^q ∂P).toReal ≤ C*Real.exp (-γ*c) := by
  obtain ⟨C, hC, hb⟩ := reflectionMass_lastCut_bound    (Kp := {q}) (Z := Z) hγ hγ₂ _ hData.2.1 isCompact_singleton isCompact_singleton (by
      intro ν hν
      rw [mem_singleton_iff.mp hν]
      exact ⟨sub_pos.mpr hα,hData.1⟩) (fun _ _ => hData.2.2) (by grind)
  tauto

include hp

/-- The full signed integral from the independent exponential maximum. -/
theorem reflected_pareto_integral {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) :
    IntegrableOn (fun w : ℝ => ((1 + w) ^ (-p) - 1) * w ^ (-a - 1)) (Ioi 0) ∧
       ∫ w  in Ioi 0, ((1 + w) ^ (-p) - 1) * w ^ (-a - 1)  =
        Real.Gamma (-a) * Real.Gamma (p + a) / Real.Gamma p := by
  have h := beta_negative_power_integral (a + 1) hp (by linarith) (by linarith)
  grind

/-- The omitted small Pareto values have a first-order bound, valid on the entire half-line. -/
theorem reflected_negative_power_increment {v : ℝ} (hv : 0 ≤ v) :
    |(1 + v) ^ (-p) - 1| ≤ p * v := by
  have hd : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun y  => (1 + y) ^ (-p))
        ( -p  * (1 + x) ^ (-p - 1)) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    simpa only [Function.comp_def, mul_one] using  (Real.hasDerivAt_rpow_const (x := 1 + x) (p := -p)
                                          (Or.inl (by positivity))).comp x ((hasDerivAt_id x).const_add 1) 
  simpa only [add_zero, Real.one_rpow, sub_zero, Real.norm_eq_abs, abs_of_nonneg hv]
    using (Convex.norm_image_sub_le_of_norm_deriv_le
  (fun x hx => (hd x hx).differentiableAt) (by
    intro x hx
    have hx0 : 0 ≤ x := hx
    rw [(hd x hx).deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hp,
      abs_of_nonneg (by positivity)]
    grind [mul_le_of_le_one_right, Real.rpow_le_one_of_one_le_of_nonpos]) (convex_Ici _)
   le_rfl   hv )

/-- A nonnegative added mass has an integrable signed inverse increment whenever the actual
retained inverse moment is integrable; no moment of the added mass is required. -/
theorem reflected_inverse_increment_integrable {A T : Ω → ℝ} (hA : ∀ᵐ ω ∂P, 0 < A ω) (hT : ∀ᵐ ω ∂P, 0 ≤ T ω) (hAm : AEMeasurable A P) (hTm : AEMeasurable T P) (hInv : Integrable (fun ω =>  A ω ^(-p)) P) :
    Integrable (fun ω => (A ω+T ω)^(-p)- A ω ^(-p)) P := by
  have hpow : Measurable  fun x : ℝ => x^(-p)  := by fun_prop
  apply hInv.mono' ((hpow.comp_aemeasurable (hAm.add hTm)).sub
           (hpow.comp_aemeasurable hAm)).aestronglyMeasurable
  filter_upwards [hA,hT] with ω hAω hTω
  have hneg  :=
    sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos hAω
      (le_add_of_nonneg_right hTω) (neg_nonpos.mpr hp.le))
  change ‖(_+_)^(-p)- A ω ^(-p)‖ ≤ _
  grind [Real.norm_eq_abs, Real.rpow_nonneg]

end DOZZ.Proofs
