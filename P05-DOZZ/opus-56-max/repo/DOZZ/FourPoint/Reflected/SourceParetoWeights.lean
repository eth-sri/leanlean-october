module

public import DOZZ.FourPoint.Reflected.CopiedWilliamsLaw
public import DOZZ.FourPoint.Reflected.Normalization
public import DOZZ.FourPoint.Reflected.ChargeShift
import Mathlib.Tactic
public import DOZZ.FourPoint.ReflectedOuter.KernelPerturbation
public import DOZZ.FourPoint.Reflected.CircleTilt
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.FourPoint.DualCrossingL
public import DOZZ.FourPoint.Reflected.SourceRadialMoments
public import DOZZ.FourPoint.Reflected.LeadingRadialMoment
public import DOZZ.FourPoint.Reflected.SourceOuterMoments

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : ℝ} {X : Ω → Distr} (R : ℝ) {γ p : ℝ}
  (hX : IsEquatorGFF P X) {b : ℝ} (hγ : 0 < γ) (hγ₂ : γ < 2) {M : Ω → Measure ℂ}
  (hM : IsGMCOf P X γ M) {ξ : ℝ} (e : ℝ) {Xc : Ω → ℂ → ℝ → ℝ} (hξ : 0 < ξ) (hA : 0 < A)
  (hp : 0 < p) (hb : 0 ≤ b) {z : ℂ}

include hX hγ hγ₂ hM in
/-- Exact Cameron-Martin identification of the inverse outer moment at arbitrary real circle time. -/
theorem dual_outerMass_circle_tilt (hXc : IsCircleAverage P X Xc) (a m α₁ α₂ α₃ q : ℝ) (hm : 0 ≤ m) (hr : 0 < ‖z‖ ^ (1 - ξ)) (houtside : Real.exp (-m) ≤ ‖z‖ ^ (1 - ξ)) :
     ∫⁻ ω, ENNReal.ofReal (Real.exp (a * Xc ω 0 m - m * a ^ 2 / 2)) *
      dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ∂P  =
      ∫⁻ ω, dualOuterMass γ (α₁ + a) α₂ α₃ (M ω) z ξ ^ (-q) ∂P := by
  rw [reflected_lintegral_circleTilt hm hX hγ hγ₂ hM hXc a ((dual_outerMass_measure_measurable ..).pow_const _)]
  apply lintegral_congr
  intro ω
  rw [show dualOuterMass γ α₁ α₂ α₃ _ z ξ = dualOuterMass γ (α₁ + a) α₂ α₃ ( M ω  : Measure ℂ) z ξ by
      have hD : MeasurableSet ({x | ‖z‖ ^ (1 - ξ) ≤ ‖x‖} : Set ℂ) := (isClosed_le continuous_const continuous_norm).measurableSet
      unfold dualOuterMass
      rw [restrict_withDensity hD,
        coulombMass_eq_lintegral_coulombWeight,
        lintegral_withDensity_eq_lintegral_mul _ (by
          unfold normPlus
          fun_prop) (measurable_coulombWeight ..),
        coulombMass_eq_lintegral_coulombWeight]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hD] with x hx
      have hn : 0 < ‖x‖ := hr.trans_le hx
      dsimp only [Pi.mul_apply]
      rw [reflected_circle_density_outside γ a m hn (houtside.trans hx)]
      have hd : 0 < normPlus x / ‖x‖ := div_pos (lt_of_lt_of_le zero_lt_one (le_max_left ..)) (by positivity)
      simp only [coulombWeight, Fin.prod_univ_succ, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Fin.prod_univ_zero, mul_one, sub_zero]
      rw [ fun e => coulombWeight_rpow_ofReal e hd ,  fun e => coulombWeight_rpow_ofReal e hd , show γ * (α₁ + a) = γ * a + γ * α₁ by ring, Real.rpow_add hd, ENNReal.ofReal_mul (by positivity)]
      ring]

/-- Uniform bounds for the actual half-charge kernel in the inner fusion disk. The root at
one contributes a factor tending to one with the disk radius. -/
theorem reflected_inner_kernel_squeeze (α₁ α₂ α₃ : ℝ) {η : ℝ} {x : ℂ} (hR : 0 ≤ R) (hR₁ : R < 1) (hη : 0 ≤ η) (hη₁ : η < 1) (hz : 0 < ‖z‖) (hx : 0 < ‖x‖) (hsep : ‖x‖ ≤ R * ‖z‖) (hsmall : ‖x‖ ≤ η) :
     (1 - R) ^ (γ ^ 2 / 2) * (1 - η)⁻¹ ^ (-|γ * α₂|)  *
        (‖z‖ ^ (γ ^ 2 / 2) * ‖x‖ ^ (-(γ * α₁))) ≤
      gammaHalfKernel γ α₁ α₂ α₃ z x ∧
    gammaHalfKernel γ α₁ α₂ α₃ z x ≤
       (1 + R) ^ (γ ^ 2 / 2) * (1 - η)⁻¹ ^ |γ * α₂|  *
        (‖z‖ ^ (γ ^ 2 / 2) * ‖x‖ ^ (-(γ * α₁))) := by
  have hk : 0 ≤ γ ^ 2 / 2 := by positivity
  have hηp : 0 < 1 - η := by linarith
  have hL : 1 ≤ (1 - η)⁻¹ := by
    rw [one_le_inv₀ hηp]
    linarith
  have hd1 :  1 - η  ≤ ‖x - 1‖ := by
    have hh := norm_sub_norm_le (1 : ℂ) x
    grind [norm_one, norm_sub_rev]
  have hd2 : ‖x - 1‖ ≤ (1 - η)⁻¹ := by
    have hh := norm_sub_le x (1 : ℂ)
    rw [norm_one] at hh
    apply hh.trans
    rw [← one_div]
    apply (le_div_iff₀ hηp).mpr
    nlinarith
  have hlo := coulombWeight_le_rpow hL (by grind) hd2
    (-(γ * α₂))
  have hup := coulombWeight_rpow_le hL (by grind) hd2
    (-(γ * α₂))
  simp only [abs_neg] at hlo hup
  have hdistlo : (1 - R) * ‖z‖ ≤ ‖x - z‖ := by
    grind [norm_sub_norm_le, norm_sub_rev]
  have hdisthi : ‖x - z‖ ≤ (1 + R) * ‖z‖ := by
    grind [norm_sub_le]
  have hpowlo := Real.rpow_le_rpow (by positivity) hdistlo hk
  have hpowhi := Real.rpow_le_rpow (norm_nonneg _) hdisthi hk
  rw [Real.mul_rpow (by positivity) hz.le] at hpowlo
  rw [Real.mul_rpow (by positivity) hz.le] at hpowhi
  rw [show gammaHalfKernel .. =
      ‖x-z‖ ^ (γ^2/2) * ‖x‖ ^ (-(γ*α₁)) * ‖x-1‖ ^ (-(γ*α₂)) by
      unfold gammaHalfKernel normPlus
      rw [max_eq_left (hsmall.trans hη₁.le), Real.one_rpow, mul_one,
        Real.rpow_neg hx.le, Real.rpow_neg (by positivity)]
      ring]
  constructor
  · have hh' := mul_le_mul (mul_le_mul_of_nonneg_right hpowlo (Real.rpow_nonneg hx.le (-(γ*α₁)))) hlo (by positivity) (by positivity)
    linarith
  · have hh' := mul_le_mul (mul_le_mul_of_nonneg_right hpowhi (Real.rpow_nonneg hx.le (-(γ*α₁)))) hup (by positivity) (by positivity)
    linarith

/-- The extra factor from the root at one vanishes in the first, insertion-point limit. -/
theorem reflected_inner_root_factor_limit :
    Tendsto (fun z : ℂ => (1 - R * ‖z‖)⁻¹ ^ e) (𝓝 0) (𝓝 1) := by
  simpa using ((show Tendsto (fun z : ℂ => 1 - R * ‖z‖) (𝓝 0) (𝓝 1) by simpa using tendsto_const_nhds.sub ((show Tendsto (fun z : ℂ => ‖z‖) (𝓝 0) (𝓝 0) by simpa only [norm_zero] using  continuous_norm.tendsto (0 : ℂ) ).const_mul R)).inv₀ (by positivity)).rpow_const  (by simp)

include hA hb

/-- Larger inner masses give smaller signed inverse-power increments. -/
theorem dual_negative_increment_antitone {u v : ℝ} (hp : 0 ≤ p) (hu : 0 ≤ u) (huv : u ≤ v) :
    (A+b*v)^(-p)-A^(-p) ≤ (A+b*u)^(-p)-A^(-p) := sub_le_sub_right (Real.rpow_le_rpow_of_nonpos
                                             (by positivity) (add_le_add le_rfl (mul_le_mul_of_nonneg_left huv hb))
                                               (neg_nonpos.mpr hp)) _

include hp

/-- A random cut squeezed between a fixed cut and the full mass gives a signed sandwich.
The only error is the first-order majorant on the bounded-maximum region. -/
theorem dual_negative_increment_sandwich {c m J Jc j : ℝ} (hγ : 0 ≤ γ) (hj : 0 ≤ j) (hjJ : j ≤ J) (hJc : 0 ≤ Jc) (hJcJ : Jc ≤ J) (hcut : c ≤ m → Jc ≤ j) :
    (A+b*Real.exp (γ*m)*J)^(-p)-A^(-p) ≤
      (A+b*Real.exp (γ*m)*j)^(-p)-A^(-p) ∧
    (A+b*Real.exp (γ*m)*j)^(-p)-A^(-p) ≤
      (A+b*Real.exp (γ*m)*Jc)^(-p)-A^(-p) +
         if m < c then p*A^(-p-1)*b*Real.exp (γ*c)*J else 0  := by
  constructor
  · exact dual_negative_increment_antitone hA (by positivity) hp.le hj hjJ
  · by_cases hm : m < c
    · rw [ite_eq_left hm]
      have hnonpos := dual_negative_increment_antitone (b := b*Real.exp (γ*m)) hA (by positivity) hp.le le_rfl hj
      simp only [mul_zero, add_zero, sub_self] at hnonpos
      have hbound := reflected_bounded_maximum_increment_bound γ hp hA hb hγ hm.le hJc hJcJ
      grind
    · rw [ite_eq_right hm, add_zero]
      exact dual_negative_increment_antitone hA (by positivity) hp.le hJc (hcut (le_of_not_gt hm))

omit hA hb hp

include hξ in
/-- Every cutoff exponent in `(0,1)` eventually separates the moving root from its retained
region, while making that radius arbitrarily small. -/
theorem reflected_outer_cutoff_geometry {ε : ℝ} (hξ₁ : ξ < 1) (hε : 0 < ε) :
    ∀ᶠ z : ℂ in nhdsWithin 0 {z | z ≠ 0},
      0 < ‖z‖ ^ (1 - ξ) ∧ ‖z‖ ^ (1 - ξ) ≤ 1 ∧ ‖z‖ ≤ 1 ∧
        ‖z‖ ≤ ‖z‖ ^ (1 - ξ) / 2 ∧ ‖z‖ ^ (1 - ξ) < ε := by
  let l := nhdsWithin (0 : ℂ) {z  | z ≠ 0}
  have hn : Tendsto (fun z  => ‖z‖) l (nhds 0) := by
    simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have hr : Tendsto (fun z  => ‖z‖ ^ (1 - ξ)) l (nhds 0) := by
    simpa only [Function.comp_def, Real.zero_rpow (by positivity : 1 - ξ ≠ 0)] using  ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 - ξ)).tendsto 0).comp hn 
  filter_upwards [hr.eventually (gt_mem_nhds hε), hr.eventually (gt_mem_nhds zero_lt_one),
    hn.eventually (gt_mem_nhds zero_lt_one), (show Tendsto .. by simpa only [Real.zero_rpow hξ.ne'] using  ((Real.continuous_rpow_const hξ.le).tendsto 0).comp hn ).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    self_mem_nhdsWithin] with z hzε hzr hz₁ hzsep hz0
  have hz  := norm_pos_iff.mpr hz0
  have he : ‖z‖ ^ (1 - ξ) * ‖z‖ ^ ξ = ‖z‖ := by
    simp [← Real.rpow_add hz]
  grind [mul_le_mul_of_nonneg_left, Real.rpow_nonneg]

/-- Dividing the two explicit rates by the target power leaves two strictly positive powers. -/
theorem reflected_outer_rate_littleO {κ : ℝ} (C₁ C₂ : ℝ) {f : ℂ → ℂ} (hslack : κ < ξ) (hfreeze : κ < (1 - ξ) * e) (hb : ∀ᶠ z  in nhdsWithin 0 {z | z ≠ 0},
      ‖f z‖ ≤ C₁ * ‖z‖ ^ ξ + C₂ * (‖z‖ ^ (1 - ξ)) ^ e) :
    IsComplexLittleOAtZero κ f := by
  have ht (a : ℝ) (ha : 0 < a) : Tendsto (fun z  => ‖z‖ ^ a) (nhdsWithin (0 : ℂ) {z : ℂ | z ≠ 0}) (nhds 0) := by
    simpa only [Function.comp_def, Real.zero_rpow ha.ne'] using  ((Real.continuous_rpow_const ha.le).tendsto 0).comp (by simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds) 
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa using ((ht (ξ - κ) (sub_pos.mpr hslack)).const_mul C₁).add
                    ((ht ((1 - ξ) * e - κ) (sub_pos.mpr hfreeze)).const_mul C₂))
    (Filter.Eventually.of_forall fun z => div_nonneg (norm_nonneg _) (by positivity))
  filter_upwards [hb, self_mem_nhdsWithin] with z hz hz0
  have hnz  := norm_pos_iff.mpr hz0
  exact (div_le_div_of_nonneg_right hz (by positivity)).trans_eq (by
          simp [add_div, mul_div_assoc, ← Real.rpow_sub hnz, ← Real.rpow_mul hnz.le])

include hX hγ hγ₂ hM hp hξ

/-- The source retained mass and actual restart scale supply both integrable Pareto weights;
positive finite mass is proved from source moments rather than assumed. -/
theorem reflected_source_pareto_weights_integrable (hc : IsCircleAverage P X Xc) {ν h α₁ α₂ α₃ : ℝ} (hν : 0 < ν) (hh : 0 ≤ h) (hξ1 : ξ < 1) (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz : ‖z‖ ≤ 1) :
    let A := fun ω => (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
    let b := reflected_radial_scale γ ν h Xc z
    let a := 2*ν/γ
    (∀ᵐ ω ∂P, 0 < A ω) ∧
      Integrable (fun ω =>  A ω ^(-p)*(b ω/A ω)^a) P ∧
      Integrable (fun ω =>  A ω ^(-p)*(b ω/A ω)) P := by
  let b := reflected_radial_scale γ ν h Xc z
  let a := 2*ν/γ
  have hpos  :=
    (reflected_source_outerMass_positive_finite_ae hX hγ α₁ hM α₂ α₃ hα₂ z hα₃ hγ₂ ξ hα₁ hz0 hz1 hz (by simpa using Real.rpow_le_rpow (norm_nonneg z) hz (sub_nonneg.mpr hξ1.le))).mono
        fun ω hω => ENNReal.toReal_pos hω.1.ne' hω.2.ne
  have hβ ω : 0 ≤ b ω := by
    dsimp only [b,reflected_radial_scale]
    positivity
  have h0 := (reflected_radial_scale_real_expectation hγ hγ₂ hX hM hc ν a α₁ α₂ α₃ (p+a) hh hξ hξ1 (by positivity) hz0 hz).1
  have h1 := (reflected_radial_scale_real_expectation hγ hγ₂ hX hM hc ν 1 α₁ α₂ α₃ (p+1) hh hξ hξ1 (by positivity) hz0 hz).1
  simp only [show -(p+a) = -p-a by ring] at h0
  simp only [show -(p+1) = -p-1 by ring,Real.rpow_one] at h1
  refine ⟨hpos, h0.congr ?_, h1.congr ?_⟩
  · filter_upwards [hpos] with ω hω
    exact (reflected_pareto_parameter_weights p a hω (hβ ω)).1.symm
  · filter_upwards [hpos] with ω hω
    exact (reflected_pareto_parameter_weights p a hω (hβ ω)).2.symm

end DOZZ.Proofs
