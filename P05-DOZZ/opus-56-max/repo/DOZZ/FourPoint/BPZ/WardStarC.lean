module

public import DOZZ.FourPoint.BPZ.WardStar
public import DOZZ.FourPoint.BPZ.WardPsi
public import DOZZ.FourPoint.BPZ.WardPsiPath
public import DOZZ.FourPoint.BPZ.WardStarPrep
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import DOZZ.FourPoint.BPZ.WardDeroot
public import DOZZ.FourPoint.RetainedAnnuliJoint
public import DOZZ.FourPoint.BPZ.GammaAnalytic
public import DOZZ.FourPoint.BPZ.WardPsiKernel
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
  {γ q r δ : ℝ} {ρ kt k₂ φ : ℂ → ℝ} {D : Set ℂ}
  {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} {Xc : Ω → ℂ → ℝ → ℝ}

/-- The cutoff part of the data is almost surely integrable against the cutoff chaos. -/
theorem bpzWard_cut_integrable (hd : BPZWardData γ q r δ ρ kt k₂ φ D)
    (hp : BPZWardProb P X γ M Xc ρ k₂ D) :
    ∀ᵐ ω ∂P, Integrable (fun y => ρ y * bpzWardCutWeight γ q r kt y *
      Real.exp (γ ^ 2 * bpzPin r y)) (regularizedGMC P Xc γ r ω) := by
  obtain ⟨B, hB0, hB⟩ :=  show ∃ B , 0 ≤ B ∧ ∀ y, ρ y ≠ 0 → bpzWardCutWeight γ q r kt y * Real.exp (γ ^ 2 * bpzPin r y) ≤ B by
      obtain ⟨R, hR⟩ := hd.ρ_bdd
      obtain ⟨Bk, hBk⟩ := hd.kt_bdd
      have hq0 : 0 ≤ q := le_trans zero_le_one hd.q_ge
      refine ⟨max Bk 0 * (max R 0 + 1) ^ (4 : ℝ) *
          Real.exp (γ ^ 2 * (q + 1) * (Real.log (max R 0 + 1) + 1)), by positivity, ?_⟩
      intro y hy
      have hnp : normPlus y ≤ max R 0 + 1 := by
        unfold normPlus
        grind
      have hpin : bpzPin r y ≤ Real.log (max R 0 + 1) + 1 := by
        have h1 := bpzPin_le_log_normPlus_add r y
        have h2 := Real.log_le_log (bpz_normPlus_pos y) hnp
        grind [Real.exp_le_one_iff, hd.r_nonneg]
      unfold bpzWardCutWeight
      rw [mul_assoc _, ← Real.exp_add]
      have hexp : Real.exp (γ ^ 2 * q * bpzPin r y + γ ^ 2 * bpzPin r y) ≤
          Real.exp (γ ^ 2 * (q + 1) * (Real.log (max R 0 + 1) + 1)) := by
        apply Real.exp_le_exp.mpr
        rw [show γ ^ 2 * q * bpzPin .. + γ ^ 2 * bpzPin .. = γ ^ 2 * (q + 1) * bpzPin .. by ring]
        gcongr
      have hkt : _ ≤ max Bk 0 := le_trans (hBk y hy) (by simp)
      have hp4 : _ ≤ _ ^ (4 : ℝ) :=
        Real.rpow_le_rpow (bpz_normPlus_pos y).le hnp (by norm_num)
      have hkt0 := hd.kt_nonneg y
      have hn4 : 0 ≤ normPlus y ^ (4 : ℝ) := Real.rpow_nonneg (bpz_normPlus_pos y).le _
      gcongr 
  filter_upwards [regularizedGMC_finite_ae P X hp.hX Xc hp.hXc γ r] with ω hfin
  refine Integrable.of_bound ((hd.ρ_meas.mul (measurable_bpzWardCutWeight hd)).mul
                         (Real.measurable_exp.comp ((continuous_bpzPin r).measurable.const_mul _))).aestronglyMeasurable B (Eventually.of_forall fun y => ?_)
  · have hk := bpzWardCutWeight_nonneg hd y
    have hρ0 := hd.ρ_nonneg y
    have hρ1 := hd.ρ_le_one y
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    by_cases hy : ρ y = 0
    · simp_all
    · have h := hB y hy
      nlinarith

/-- The rooted moment has a line derivative on the support of the test function. -/
theorem bpzWard_hasLineDerivAt_Psi (hd : BPZWardData γ q r δ ρ kt k₂ φ D)
    (hp : BPZWardProb P X γ M Xc ρ k₂ D) {x₀ : ℂ} (hx₀ : x₀ ∈ tsupport φ) (v : ℂ) :
    HasLineDerivAt ℝ (fun x => ∫ ω, bpzRootedMixedReal γ r ρ (bpzWardCutWeight γ q r kt) k₂ x
        (regularizedGMC P Xc γ r ω) (M ω) ^ (-q) ∂P)
      (∫ ω, -q * bpzRootedMixedReal γ r ρ (bpzWardCutWeight γ q r kt) k₂ x₀
          (regularizedGMC P Xc γ r ω) (M ω) ^ (-q - 1) *
        bpzRootedMixedDerivApply γ r ρ (bpzWardCutWeight γ q r kt) k₂ x₀ v
          (regularizedGMC P Xc γ r ω) (M ω) ∂P) x₀ v := by
  set k₁ := bpzWardCutWeight γ q r kt with hk₁def
  have hk₁m : Measurable k₁ := measurable_bpzWardCutWeight hd
  have hk₁0 : ∀ y, 0 ≤ k₁ y := bpzWardCutWeight_nonneg hd
  have hsep := hd.sep x₀ hx₀
  have hq0 : 0 ≤ q := le_trans zero_le_one hd.q_ge
  have hI₁ := bpzWard_cut_integrable hd hp
  obtain ⟨c, hc, hlow⟩ := bpzWard_J_lower  hd k₁ hk₁0 ‖x₀‖
  have hlowω : ∀ᵐ ω ∂P, c * (M ω D).toReal ≤
      bpzRootedMixedReal γ r ρ k₁ k₂ x₀ (regularizedGMC P Xc γ r ω) (M ω) := by
    filter_upwards [hp.k₂_int] with ω hω
    exact hlow _ _ x₀ le_rfl (integrable_bpz_lim_part hd.ρ_meas hd.k₂_meas hd.ρ_le_one
      hd.k₂_nonneg hω hd.δ_pos hd.δ_r hsep (Metric.mem_ball_self hd.δ_pos))
  have hmeas (t : ℝ) : AEStronglyMeasurable (fun ω => bpzRootedMixedReal γ r ρ k₁ k₂
(x₀ + t • v) (regularizedGMC P Xc γ r ω) (M ω)) P := ((measurable_bpzWard_J (γ := γ) (r := r) P X hp.hX M hp.hMm hp.hM.1 Xc hp.hXc
         hd.ρ_meas hk₁m hd.k₂_meas).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hDeq : (fun ω => bpzRootedMixedDeriv γ r ρ k₁ k₂ x₀ (regularizedGMC P Xc γ r ω) (M ω) v)
      =ᵐ[P] fun ω => bpzRootedMixedDerivApply γ r ρ k₁ k₂ x₀ v (regularizedGMC P Xc γ r ω)
        (M ω) := by
    filter_upwards [hI₁, hp.k₂_int] with ω h1 h2
    have hρ1 := hd.ρ_le_one
    have hδr := hd.δ_r
    unfold bpzRootedMixedDeriv bpzRootedMixedDerivApply
    rw [add_apply, ContinuousLinearMap.integral_apply (by
        refine ( (integrable_bpz_cut_part (γ := γ) hd.ρ_meas hk₁m hd.ρ_nonneg hk₁0 h1 x₀).mul_const (γ ^ 2 * Real.exp r) ).mono' (((hd.ρ_meas.mul hk₁m).mul ((continuous_bpzCutRootKernel_snd γ r x₀).measurable.mul_const
                                                       _)).smul ((measurable_bpzLamDeriv r).comp
                                                         (measurable_const.sub measurable_id))).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
        · have hw  :=
            mul_nonneg (mul_nonneg (hd.ρ_nonneg y) (hk₁0 y))
              (mul_nonneg (bpzCutRootKernel_pos γ r x₀ y).le (sq_nonneg γ))
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
          exact (mul_le_mul_of_nonneg_left (norm_bpzLamDeriv_le_exp r) hw).trans_eq (by ring)),
      ContinuousLinearMap.integral_apply (by
        refine ( (integrable_bpz_lim_part (γ := γ) hd.ρ_meas hd.k₂_meas hρ1 hd.k₂_nonneg h2 hd.δ_pos hδr hsep
         (Metric.mem_ball_self hd.δ_pos)).mul_const (γ ^ 2 * Real.exp r) ).mono' ((((measurable_const.sub hd.ρ_meas).mul hd.k₂_meas).mul
                                                       ((continuous_bpzLimRootKernel_snd γ r x₀).measurable.mul_const _)).smul
                                                         ((measurable_bpzTruncLogDeriv r).comp
                                                           (measurable_const.sub measurable_id))).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
        · have hw : 0 ≤ (1 - ρ y) * _ * (_ * γ ^ 2) :=
            mul_nonneg (mul_nonneg (by grind) (hd.k₂_nonneg y))
              (mul_nonneg (bpzLimRootKernel_pos γ r x₀ y).le (sq_nonneg γ))
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
          exact (mul_le_mul_of_nonneg_left (norm_bpzTruncLogDeriv_le r _).1 hw).trans_eq (by ring))]
    rfl
  have hderiv : HasDerivAt (fun t : ℝ => ∫ ω, bpzRootedMixedReal γ r ρ k₁ k₂ (x₀ + t • v) ((regularizedGMC P Xc γ r) ω) (M ω) ^ (-q) ∂P) (∫ ω, -q * bpzRootedMixedReal γ r ρ k₁ k₂ x₀ ((regularizedGMC P Xc γ r) ω) (M ω) ^ (-q - 1) * bpzRootedMixedDeriv γ r ρ k₁ k₂ x₀ ((regularizedGMC P Xc γ r) ω) (M ω) v ∂P) 0 := by
      have hρm : Measurable ρ := hd.ρ_meas
      have hk₂ : Measurable k₂ := hd.k₂_meas
      have hρ0 : ∀ y, _ := hd.ρ_nonneg
      have hρ1 : ∀ y, _ := hd.ρ_le_one
      have hk₂0 : ∀ y, _ := hd.k₂_nonneg
      have hδ : 0 < δ := hd.δ_pos
      have hδr : Real.exp _ ≤ δ := hd.δ_r
      have hpos : ∀ᵐ ω ∂P, 0 < bpzRootedMixedReal γ r ρ k₁ k₂ x₀ _ _ := (by
                       filter_upwards [hlowω, bpzWard_far_mass_pos hp hd.D_meas] with ω h1 h2
                       nlinarith)
      have hmeasD  := ((((measurable_bpzWard_S (γ := γ) (r := r) P X hp.hX M hp.hMm hp.hM.1 Xc hp.hXc hd.ρ_meas hk₁m hd.k₂_meas v).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).congr hDeq.symm)
      have hint : Integrable _ P := (bpzWard_integrable_rpow_neg hp hd.D_meas (hmeas 0 |>.congr (by simp)) hc hlowω hq0)
      set L := bpzKernelLip γ r δ with hLdef
      set J : ℂ → Ω → ℝ := fun x ω => bpzRootedMixedReal γ r ρ k₁ k₂ x ((regularizedGMC P Xc γ r) ω) (M ω) with hJ
      set ε : ℝ := δ / (‖v‖ + 1) with hε
      have hε0 : 0 < ε := by positivity
      have hball (t : ℝ) : t ∈ Metric.ball (0 : ℝ) ε → x₀ + t • v ∈ Metric.ball x₀ δ := by
        intro ht
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        calc _ < ε * (‖v‖ + 1) := by
              rcases eq_or_ne  ‖v‖  0 with hv | hv
              · simp_all
              · linarith only [mul_le_mul_of_nonneg_right ht.le (norm_nonneg v), hε0]
          _ = δ := by rw [hε]; field_simp
      set C : ℝ := q * Real.exp (L * δ * (q + 1)) * (L * Real.exp (L * δ)) * ‖v‖ with hC
      have hmain := hasDerivAt_integral_of_dominated_loc_of_lip (μ := P) (x₀ := (0 : ℝ))
        (s := Metric.ball _ ε)
        (F := fun t ω => J _ ω ^ (-q))
        (F' := fun ω => -q * J x₀ ω ^ (-q - 1) * bpzRootedMixedDeriv γ r ρ k₁ k₂ x₀ _ _ v)
        (bound := fun ω => C * J x₀ ω ^ (-q)) (Metric.ball_mem_nhds 0 hε0)
        (Eventually.of_forall fun t => by
          have := hmeas t
          exact (this.aemeasurable.pow_const (-q)).aestronglyMeasurable)
        (by simpa using hint)
        (by
          have h1 : AEStronglyMeasurable (fun ω => J x₀ ω ^ (-q - 1)) P := by
            have := hmeas 0
            simp at this
            exact (this.aemeasurable.pow_const _).aestronglyMeasurable
          fun_prop)
        (by
          filter_upwards [hI₁, hp.k₂_int, hpos] with ω hω₁ hω₂ hω₀
          refine LipschitzOnWith.of_dist_le_mul fun t ht t' ht' => ?_
          have hx := hball t ht
          have hx' := hball t' ht'
          obtain ⟨hlow, -⟩ := bpzRootedMixedReal_ratio hρm hk₁m hk₂ hρ0 hρ1 hk₁0 hk₂0 hω₁ hω₂
            hδ hδr hsep hx hx
          obtain ⟨hlow', -⟩ := bpzRootedMixedReal_ratio hρm hk₁m hk₂ hρ0 hρ1 hk₁0 hk₂0 hω₁ hω₂
            hδ hδr hsep hx' hx'
          obtain ⟨-, hlip⟩ := bpzRootedMixedReal_ratio hρm hk₁m hk₂ hρ0 hρ1 hk₁0 hk₂0 hω₁ hω₂
            hδ hδr hsep hx hx'
          have hJ0 : 0 < J x₀ ω := hω₀
          rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs,
            abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
                     (mul_nonneg bpzKernelLip_nonneg (by positivity))) (norm_nonneg v)) (by positivity))]
          have hpow :  min (J (x₀ + t • v) ω) (J (x₀ + t' • v) ω)  ^ (-q - 1) ≤
              (Real.exp (-(L * δ)) * J x₀ ω) ^ (-q - 1) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (le_min hlow hlow') (by linarith)
          rw [show ‖x₀ + t • v - (x₀ + t' • v)‖ = |t - t'| * ‖v‖ by
              rw [show x₀ + t • v - (x₀ + t' • v) = (t - t') • v by rw [sub_smul]; ring, norm_smul,
                Real.norm_eq_abs]] at hlip
          have hJq : J x₀ ω ^ (-q - 1) * J x₀ ω = J x₀ ω ^ (-q) := by
            simp [← Real.rpow_add_one hJ0.ne']
          calc _ ≤ q * (Real.exp (L * δ * (q + 1)) * J x₀ ω ^ (-q - 1)) *
                  (L * Real.exp (L * δ) * J x₀ ω * (|t - t'| * ‖v‖)) := (bpz_abs_rpow_neg_sub_le (lt_of_lt_of_le (by positivity) hlow) (lt_of_lt_of_le (by positivity) hlow') hq0).trans (by
                  rw [← show (Real.exp (-(L * δ)) * J x₀ ω) ^ (-q - 1) =
              Real.exp (L * δ * (q + 1)) * J x₀ ω ^ (-q - 1) by
                      rw [Real.mul_rpow (by positivity) hJ0.le, ← Real.exp_mul]
                      ring_nf]
                  gcongr)
            _ = C * J x₀ ω ^ (-q) * |t - t'| := by
                grind)
        (hint.const_mul C)
        (by
          filter_upwards [hI₁, hp.k₂_int, ((Eventually.of_forall fun ω => (withDensity_absolutelyContinuous _ _ (measure_singleton x₀))) : ∀ᵐ ω ∂P, (regularizedGMC P Xc γ r) ω {x₀} = 0), hpos] with ω hω₁ hω₂ hωa hω₀
          have hline : HasDerivAt (fun t : ℝ => x₀ + t • v) v 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
          have hne : ((fun x => bpzRootedMixedReal γ r ρ k₁ k₂ x ((regularizedGMC P Xc γ r) ω) (M ω)) ∘
              fun t : ℝ => x₀ + t • v) 0 ≠ 0 := by
            simpa using hω₀.ne'
          refine (((hasFDerivAt_bpzRootedMixedReal _ _ hρm hk₁m hk₂ hρ0 hρ1 hk₁0 hk₂0 hω₁ hω₂ hωa hδ hδr hsep).comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).rpow_const (p := -q) (Or.inl hne)).congr_deriv ?_
          grind [zero_smul])
      grind
  have hcongr : (fun ω => -q * bpzRootedMixedReal γ r ρ k₁ k₂ x₀ (regularizedGMC P Xc γ r ω)
      (M ω) ^ (-q - 1) * bpzRootedMixedDeriv γ r ρ k₁ k₂ x₀ (regularizedGMC P Xc γ r ω) (M ω) v)
      =ᵐ[P] fun ω => -q * bpzRootedMixedReal γ r ρ k₁ k₂ x₀ (regularizedGMC P Xc γ r ω)
        (M ω) ^ (-q - 1) * bpzRootedMixedDerivApply γ r ρ k₁ k₂ x₀ v
          (regularizedGMC P Xc γ r ω) (M ω) := by
    filter_upwards [hDeq] with ω hω
    grind
  rw [integral_congr_ae hcongr] at hderiv
  assumption

/-- A pointwise bound by a multiple of an integrable nonnegative weight bounds the lintegral. -/
theorem bpz_lintegral_ofReal_abs_le {m : Measure ℂ} {F w : ℂ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hw : Integrable w m) (hw0 : ∀ y, 0 ≤ w y) (hF : ∀ y, |F y| ≤ C * w y) :
    ∫⁻ y, ENNReal.ofReal |F y| ∂m ≤ ENNReal.ofReal (C * ∫ y, w y ∂m) := (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hF y)).trans_eq ((ofReal_integral_eq_lintegral_ofReal (hw.const_mul C)
                                                                (Eventually.of_forall fun y => mul_nonneg hC (hw0 y))).symm.trans (by rw [integral_const_mul]))

/-- The cutoff weight alone is almost surely integrable against the cutoff chaos. -/
theorem bpzWard_cut_integrable' (hd : BPZWardData γ q r δ ρ kt k₂ φ D)
    (hp : BPZWardProb P X γ M Xc ρ k₂ D) :
    ∀ᵐ ω ∂P, Integrable (fun y => ρ y * bpzWardCutWeight γ q r kt y)
      (regularizedGMC P Xc γ r ω) := by
  filter_upwards [bpzWard_cut_integrable hd hp] with ω hω
  refine hω.mono' (hd.ρ_meas.mul (measurable_bpzWardCutWeight hd)).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have h0 := mul_nonneg (hd.ρ_nonneg y) (bpzWardCutWeight_nonneg hd y)
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact le_mul_of_one_le_right h0
    (Real.one_le_exp (mul_nonneg (sq_nonneg γ) (integral_nonneg fun a => Real.log_nonneg (bpz_one_le_normPlus a))))

theorem bpzMixedReal_nonneg {ρ k₁ k₂ : ℂ → ℝ} (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∀ y, ρ y ≤ 1)
    (hk₁0 : ∀ y, 0 ≤ k₁ y) (hk₂0 : ∀ y, 0 ≤ k₂ y) (m₁ m₂ : Measure ℂ) :
    0 ≤ bpzMixedReal ρ k₁ k₂ m₁ m₂ :=
  add_nonneg (integral_nonneg fun y => mul_nonneg (hρ0 y) (hk₁0 y))
    (integral_nonneg fun y => mul_nonneg (by grind) (hk₂0 y))

theorem bpzRootedMixedReal_nonneg {γ r : ℝ} {ρ k₁ k₂ : ℂ → ℝ} (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∀ y, ρ y ≤ 1) (hk₁0 : ∀ y, 0 ≤ k₁ y) (hk₂0 : ∀ y, 0 ≤ k₂ y) (x : ℂ)
    (m₁ m₂ : Measure ℂ) : 0 ≤ bpzRootedMixedReal γ r ρ k₁ k₂ x m₁ m₂ :=
  add_nonneg (integral_nonneg fun y => mul_nonneg (mul_nonneg (hρ0 y) (hk₁0 y))
      (bpzCutRootKernel_pos γ r x y).le)
    (integral_nonneg fun y => mul_nonneg (mul_nonneg (by grind) (hk₂0 y))
      (bpzLimRootKernel_pos γ r x y).le)

theorem bpz_exp_mul_rpow_neg {a J q : ℝ} (hJ : 0 ≤ J) :
    (Real.exp a * J) ^ (-q) = Real.exp (-(q * a)) * J ^ (-q) := by
  rw [Real.mul_rpow (by positivity) hJ, ← Real.exp_mul]
  ring_nf

/-- A bounded function vanishing off the support of the test function, times the pinned `|x|₊⁴`
factor, is dominated by the cutoff weight. -/
theorem bpzWard_weight_bound_of (hd : BPZWardData γ q r δ ρ kt k₂ φ D) {g : ℂ → ℝ} {B : ℝ}
    (hgB : ∀ x, |g x| ≤ B) (hg0 : ∀ x, x ∉ tsupport φ → g x = 0) :
    ∃ C , 0 ≤ C ∧ ∀ x, |g x * normPlus x ^ (4 : ℝ) * Real.exp (γ ^ 2 * q * bpzPin r x)| ≤
      C * (ρ x * bpzWardCutWeight γ q r kt x) := by
  obtain ⟨c, hc, hck⟩ := hd.kt_pos
  refine ⟨max B 0 / c, by positivity, fun x => ?_⟩
  have hn : 0 ≤ _ ^ (4 : ℝ) * Real.exp (γ ^ 2 * q * bpzPin r x) :=
    mul_nonneg (Real.rpow_nonneg (bpz_normPlus_pos x).le _) (by positivity)
  by_cases hx : x ∈ tsupport φ
  · have hkx := hck x hx
    rw [show ρ x = 1 by
        by_contra hne
        have h := hd.sep x hx x (lt_of_le_of_ne (hd.ρ_le_one x) hne)
        grind [sub_self, norm_zero, hd.δ_pos], one_mul, mul_assoc, abs_mul, abs_of_nonneg hn]
    calc |g x| * (normPlus x ^ (4 : ℝ) * Real.exp (γ ^ 2 * q * bpzPin r x))
        ≤ max B 0 * (normPlus x ^ (4 : ℝ) * Real.exp (γ ^ 2 * q * bpzPin r x)) :=
          mul_le_mul_of_nonneg_right ((hgB x).trans (by simp)) hn
      _ ≤ max B 0 / c * kt x * (normPlus x ^ (4 : ℝ) * Real.exp (γ ^ 2 * q * bpzPin r x)) := by
          apply mul_le_mul_of_nonneg_right _ hn
          rw [div_mul_eq_mul_div, le_div_iff₀ hc]
          gcongr
      _ = max B 0 / c * (kt x * normPlus x ^ (4 : ℝ) * Real.exp (γ ^ 2 * q * bpzPin r x)) := by
          ring
  · rw [hg0 x hx, zero_mul, zero_mul, abs_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (hd.ρ_nonneg x) (bpzWardCutWeight_nonneg hd x))

/-- The right side of the cutoff Ward identity, rooted at the integration point. -/
theorem bpzWard_right_deroot (hd : BPZWardData γ q r δ ρ kt k₂ φ D)
    (hp : BPZWardProb P X γ M Xc ρ k₂ D) (v : ℂ) :
    ∫ ω, bpzMixedReal ρ (bpzWardCutWeight γ q r kt) k₂ (regularizedGMC P Xc γ r ω) (M ω) ^
        (-q - 1) * ∫ x, φ x * bpzWardCutWeight γ q r kt x * bpzMixedDerivReal γ r ρ
          (bpzWardCutWeight γ q r kt) k₂ x v (regularizedGMC P Xc γ r ω) (M ω)
          ∂regularizedGMC P Xc γ r ω ∂P =
      ∫ x, φ x * kt x *
        ∫ ω, bpzRootedMixedReal γ r ρ (bpzWardCutWeight γ q r kt) k₂ x
            (regularizedGMC P Xc γ r ω) (M ω) ^ (-q - 1) *
          bpzRootedMixedDerivApply γ r ρ (bpzWardCutWeight γ q r kt) k₂ x v
            (regularizedGMC P Xc γ r ω) (M ω) ∂P := by
  set k₁ := bpzWardCutWeight γ q r kt with hk₁def
  have hk₁m : Measurable k₁ := measurable_bpzWardCutWeight hd
  have hk₁0 : ∀ y, 0 ≤ k₁ y := bpzWardCutWeight_nonneg hd
  have hk₁x x : k₁ x = kt x * normPlus x ^ (4 : ℝ) * Real.exp _ := rfl
  have hImeas : Measurable fun ω => bpzMixedReal ρ k₁ k₂ (regularizedGMC P Xc γ r ω) (M ω) :=
    (measurable_bpzMixedReal hd.ρ_meas hk₁m hd.k₂_meas).comp ((regularizedGMC_measurable    γ r hp.hX hp.hXc).prodMk hp.hMm)
  set F : ℂ → Measure ℂ → Measure ℂ → ℝ := fun x m₁ m₂ =>
    φ x * k₁ x * (bpzMixedReal ρ k₁ k₂ m₁ m₂ ^ (-q - 1) *
      bpzMixedDerivReal γ r ρ k₁ k₂ x v m₁ m₂) with hF
  simp_rw [show ∀ ω, bpzMixedReal ρ k₁ k₂ (regularizedGMC P Xc γ r ω) (M ω) ^ (-q - 1) *
      ∫ x, φ x * k₁ x * bpzMixedDerivReal γ r ρ k₁ k₂ x v (regularizedGMC P Xc γ r ω) (M ω)
        ∂regularizedGMC P Xc γ r ω =
        ∫ x, F x (regularizedGMC P Xc γ r ω) (M ω) ∂regularizedGMC P Xc γ r ω by
      grind [integral_const_mul]]
  have hgc : Continuous fun x => _ * kt x := hd.f_C1.continuous
  obtain ⟨B, hB⟩ := hgc.bounded_above_of_compact_support hd.φ_compact.mul_right
  obtain ⟨C, hC0, hC⟩ := bpzWard_weight_bound_of hd (g := fun x => φ x * kt x) (B := B)
    (fun x => by bound)
    fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
  set K : ℝ := γ ^ 2 * Real.exp r * ‖v‖ with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨cI, hcI, hlowI⟩ := bpzWard_mixed_lower hd hp k₁ hk₁0  (Xc := Xc) (r := r)
  have hInt1 := bpzWard_integrable_rpow_neg hp hd.D_meas hImeas.aestronglyMeasurable hcI hlowI
    (p := q - 1) (by linarith [hd.q_ge])
  have hint : ∫⁻ ω, ∫⁻ x, ENNReal.ofReal |F x (regularizedGMC P Xc γ r ω) (M ω)|
      ∂regularizedGMC P Xc γ r ω ∂P < ⊤ := by
    have hbound : ∀ᵐ ω ∂P, ∫⁻ x, ENNReal.ofReal |F x (regularizedGMC P Xc γ r ω) (M ω)|
        ∂regularizedGMC P Xc γ r ω ≤ ENNReal.ofReal (C * K *
          bpzMixedReal ρ k₁ k₂ (regularizedGMC P Xc γ r ω) (M ω) ^ (-(q - 1))) := by
      filter_upwards [(bpzWard_cut_integrable' hd hp), hlowI, bpzWard_far_mass_pos hp hd.D_meas, hp.k₂_int] with
        ω hρk hlow hpos hk₂i
      set I := bpzMixedReal ρ k₁ k₂ _ _ with hIdef
      have hIpos : 0 < I := lt_of_lt_of_le (by positivity) hlow
      have hIq1 : 0 ≤ I ^ (-q - 1) := Real.rpow_nonneg hIpos.le _
      have hY : ∀ (x v : ℂ), |bpzMixedDerivReal γ r ρ k₁ k₂ x v (regularizedGMC P Xc γ r ω) (M ω)| ≤ γ ^ 2 * Real.exp r * ‖v‖ * bpzMixedReal ρ k₁ k₂ (regularizedGMC P Xc γ r ω) (M ω) := by
          have hρ0 := hd.ρ_nonneg
          have hρ1 := hd.ρ_le_one
          have hk₂0 := hd.k₂_nonneg
          intro x v
          set K : ℝ := γ ^ 2 * Real.exp r * ‖v‖ with hK
          unfold bpzMixedDerivReal bpzMixedReal
          rw [mul_add]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [← integral_const_mul]
            refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
              (Eventually.of_forall fun y => abs_nonneg _) (hρk.const_mul K)
              (Eventually.of_forall fun y => ?_))
            have hw := mul_nonneg (hρ0 y) (hk₁0 y)
            dsimp only
            rw [abs_mul, abs_of_nonneg hw, abs_mul, abs_of_nonneg (sq_nonneg γ)]
            have hL : |bpzLamDeriv r (x - y) v| ≤ Real.exp r * ‖v‖ := by
              rw [← Real.norm_eq_abs]
              exact ((bpzLamDeriv r _).le_opNorm v).trans
                (mul_le_mul_of_nonneg_right (norm_bpzLamDeriv_le_exp r) (norm_nonneg v))
            calc ρ y * k₁ y * (γ ^ 2 * |bpzLamDeriv r (x - y) v|)
                ≤ ρ y * k₁ y * (γ ^ 2 * (Real.exp r * ‖v‖)) := by gcongr
              _ = K * (ρ y * k₁ y) := by ring
          · rw [← integral_const_mul]
            refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
              (Eventually.of_forall fun y => abs_nonneg _) (hk₂i.const_mul K)
              (Eventually.of_forall fun y => ?_))
            have hw : 0 ≤ (1 - ρ y) * _ := mul_nonneg (by grind) (hk₂0 y)
            dsimp only
            rw [abs_mul, abs_of_nonneg hw, abs_mul, abs_of_nonneg (sq_nonneg γ)]
            have hT : |bpzTruncLogDeriv r (x - y) v| ≤ Real.exp r * ‖v‖ := by
              rw [← Real.norm_eq_abs]
              exact ((bpzTruncLogDeriv r _).le_opNorm v).trans
                (mul_le_mul_of_nonneg_right (norm_bpzTruncLogDeriv_le r _).1 (norm_nonneg v))
            calc (1 - ρ y) * k₂ y * (γ ^ 2 * |bpzTruncLogDeriv r (x - y) v|)
                ≤ (1 - ρ y) * k₂ y * (γ ^ 2 * (Real.exp r * ‖v‖)) := by gcongr
              _ = K * ((1 - ρ y) * k₂ y) := by ring
      have hle := bpz_lintegral_ofReal_abs_le (m := regularizedGMC P Xc γ r ω)
        (F := fun x => F x _ _) (w := fun y => ρ y * k₁ y)
        (C := C * K * I ^ (-q)) (by positivity) hρk
        (fun y => mul_nonneg (hd.ρ_nonneg y) (hk₁0 y)) fun x => by
         simp only [hF]
         rw [abs_mul]
         calc |φ x * k₁ x| * |I ^ (-q - 1) * bpzMixedDerivReal γ r ρ k₁ k₂ x v
               (regularizedGMC P Xc γ r ω) (M ω)| ≤ C * (ρ x * k₁ x) * (K * I ^ (-q)) :=
               mul_le_mul ((fun x => by grind) x) (by
             rw [abs_mul, abs_of_nonneg hIq1]
             calc I ^ (-q - 1) * |bpzMixedDerivReal γ r ρ k₁ k₂ x v
                   (regularizedGMC P Xc γ r ω) (M ω)| ≤ K * I ^ (-q - 1 + 1) := (mul_le_mul_of_nonneg_left (hY x v) hIq1).trans_eq (by grind [Real.rpow_add_one])
               _ = K * I ^ (-q) := by rw [show -q - 1 + 1 = -q by ring]) (abs_nonneg _)
                 (mul_nonneg hC0 (mul_nonneg (hd.ρ_nonneg x) (hk₁0 x)))
           _ = C * K * I ^ (-q) * (ρ x * k₁ x) := by ring
      refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
      calc _ ≤ (C * K) * I ^ (-q) * I :=
            mul_le_mul_of_nonneg_left (by
          have hρ1 := hd.ρ_le_one
          have hk₂0 := hd.k₂_nonneg
          have h2 := integral_nonneg (μ := (M ω)) (f := fun y => (1 - ρ y) * k₂ y)
            fun y => mul_nonneg (by grind) (hk₂0 y)
          show ∫ y, ρ y * k₁ y ∂(regularizedGMC P Xc γ r ω) ≤ ∫ y, ρ y * k₁ y ∂(regularizedGMC P Xc γ r ω) + ∫ y, (1 - ρ y) * k₂ y ∂(M ω)
          linarith) (by positivity)
        _ = (C * K) * I ^ (-(q - 1)) := by
            rw [mul_assoc, ← Real.rpow_add_one hIpos.ne']
            ring_nf
    refine lt_of_le_of_lt (lintegral_mono_ae hbound) ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (by fun_prop)
      (Eventually.of_forall fun ω => mul_nonneg (by positivity) (Real.rpow_nonneg
        (bpzMixedReal_nonneg hd.ρ_nonneg hd.ρ_le_one hk₁0 hd.k₂_nonneg _ _) _))]
    norm_num
  rw [bpz_cutoff_deroot_real P X hp.hX hd.γ_pos hp.γ2 M hp.hM hp.hMm Xc hp.hXc r F (((show Continuous fun x => φ x * k₁ x by
      simp_rw [show ∀ x, φ x * k₁ x =
        φ x * kt x * normPlus x ^ (4 : ℝ) * Real.exp (γ ^ 2 * q * bpzPin r x) by grind]
      exact (hd.f_C1.continuous.mul (bpz_continuous_normPlus.rpow_const fun x => Or.inl
        (bpz_normPlus_pos x).ne')).mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_bpzPin r)))).measurable.comp measurable_snd).mul
                                                                                      (((hImeas.comp measurable_fst).pow_const _).mul (Measurable.add (measurable_integral_regularizedGMC_param P X hp.hX Xc hp.hXc γ r
                                                                                                                                                    (fun x y => ρ y * k₁ y * (γ ^ 2 * bpzLamDeriv r (x - y) v))
                                                                                                                                                    (((hd.ρ_meas.mul hk₁m).comp measurable_snd).mul (((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp
                                                                                                                                                                                                 ((measurable_bpzLamDeriv r).comp (measurable_fst.sub measurable_snd))).const_mul _))) (measurable_integral_finite_family (m := M) (g := fun x y => (1 - ρ y) * k₂ y * (γ ^ 2 * bpzTruncLogDeriv r _ v)) hp.hMm hp.hM.1 ((((measurable_const.sub hd.ρ_meas).mul hd.k₂_meas).comp measurable_snd).mul (((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp
                                                                                                                                                                                                                           ((measurable_bpzTruncLogDeriv r).comp (measurable_fst.sub measurable_snd))).const_mul _)))))) (fun x => measurable_const.mul
                                                                                          (((measurable_bpzMixedReal hd.ρ_meas hk₁m hd.k₂_meas).pow_const _).mul
                                                                                            (((measurable_integral_measure ((hd.ρ_meas.mul hk₁m).mul (measurable_const.mul ((ContinuousLinearMap.apply ℝ ℝ v).continuous
                                                                                                                              |>.measurable.comp ((measurable_bpzLamDeriv r).comp (measurable_const.sub measurable_id)))))).comp measurable_fst).add
                                                                                         ((measurable_integral_measure (((measurable_const.sub hd.ρ_meas).mul hd.k₂_meas).mul (measurable_const.mul
                                                                                                                          ((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp
                                                                                                                            ((measurable_bpzTruncLogDeriv r).comp (measurable_const.sub measurable_id)))))).comp measurable_snd)))) hint]
  congr 1
  funext x
  simp_rw [show ∀ ω, F x _
      _ =
        φ x * k₁ x * Real.exp _ *
          (bpzRootedMixedReal γ r ρ k₁ k₂ x _ _ ^ (-q - 1) *
            bpzRootedMixedDerivApply γ r ρ k₁ k₂ x v (regularizedGMC P Xc γ r ω) (M ω)) by
      intro ω
      simp only [hF]
      rw [bpzMixedReal_tilt, bpzMixedDerivReal_tilt, show -q - 1 = -(q + 1) by ring,
        bpz_exp_mul_rpow_neg (bpzRootedMixedReal_nonneg hd.ρ_nonneg hd.ρ_le_one hk₁0
          hd.k₂_nonneg x _ _), ← show Real.exp (-((q + 1) * (γ ^ 2 * bpzPin r x))) * Real.exp (γ ^ 2 * bpzPin r x) =
          Real.exp (-(q * (γ ^ 2 * bpzPin r x))) by
          rw [← Real.exp_add]
          congr 1
          ring]
      ring]
  rw [integral_const_mul]
  have hn : normPlus x ^ (-4 : ℝ) * normPlus x ^ (4 : ℝ) = 1 := by
    rw [← Real.rpow_add (bpz_normPlus_pos x)]
    norm_num
  have he : Real.exp (γ ^ 2 * q * bpzPin r x) * Real.exp (-(q * (γ ^ 2 * bpzPin r x))) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  grind

end DOZZ.Proofs

end

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]
  {γ q r δ : ℝ} {ρ kt k₂ φ : ℂ → ℝ} {D : Set ℂ}
  {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} {Xc : Ω → ℂ → ℝ → ℝ}

/-- A continuous compactly supported function times a measurable function bounded on its
support is integrable. -/
theorem bpz_integrable_mul_of_bdd_on_tsupport {f g : ℂ → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hg : AEStronglyMeasurable g volume) {K : ℝ}
    (hK : ∀ x ∈ tsupport f, |g x| ≤ K) : Integrable  fun x => f x * g x  := by
  refine ((hf.integrable_of_hasCompactSupport hfc).norm.const_mul K).mono'
    (hf.aestronglyMeasurable.mul hg) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs (g x)]
  by_cases hx : x ∈ tsupport f
  · rw [mul_comm K]
    bound
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- Integration by parts against the rooted moment. -/
theorem bpzWard_ibp (hd : BPZWardData γ q r δ ρ kt k₂ φ D)
    (hp : BPZWardProb P X γ M Xc ρ k₂ D) (v : ℂ) :
    ∫ x, fderiv ℝ (fun x => φ x * kt x) x v *
        ∫ ω, bpzRootedMixedReal γ r ρ (bpzWardCutWeight γ q r kt) k₂ x
          (regularizedGMC P Xc γ r ω) (M ω) ^ (-q) ∂P =
      q * ∫ x, φ x * kt x *
        ∫ ω, bpzRootedMixedReal γ r ρ (bpzWardCutWeight γ q r kt) k₂ x
            (regularizedGMC P Xc γ r ω) (M ω) ^ (-q - 1) *
          bpzRootedMixedDerivApply γ r ρ (bpzWardCutWeight γ q r kt) k₂ x v
            (regularizedGMC P Xc γ r ω) (M ω) ∂P := by
  have  := hp.hX.1
  set k₁ := bpzWardCutWeight γ q r kt with hk₁def
  have hk₁m : Measurable k₁ := measurable_bpzWardCutWeight hd
  set f : ℂ → ℝ := fun x => φ x * kt x with hf
  set Ψ : ℂ → ℝ := fun x => ∫ ω, bpzRootedMixedReal γ r ρ k₁ k₂ x
    (regularizedGMC P Xc γ r ω) (M ω) ^ (-q) ∂P with hΨ
  set E : ℂ → ℝ := fun x => ∫ ω, bpzRootedMixedReal γ r ρ k₁ k₂ x
    (regularizedGMC P Xc γ r ω) (M ω) ^ (-q - 1) *
      bpzRootedMixedDerivApply γ r ρ k₁ k₂ x v (regularizedGMC P Xc γ r ω) (M ω) ∂P with hE
  set Ψ' : ℂ → ℝ := fun x => ∫ ω, -q * bpzRootedMixedReal γ r ρ k₁ k₂ x
    (regularizedGMC P Xc γ r ω) (M ω) ^ (-q - 1) *
      bpzRootedMixedDerivApply γ r ρ k₁ k₂ x v (regularizedGMC P Xc γ r ω) (M ω) ∂P with hΨ'
  have hΨ'E x : Ψ' x = -q * E x := by
    grind [integral_const_mul]
  have hJm := measurable_bpzWard_J (γ := γ) (r := r) P X hp.hX M hp.hMm hp.hM.1 Xc hp.hXc
    hd.ρ_meas hk₁m hd.k₂_meas
  have hΨm : AEStronglyMeasurable Ψ volume :=
    ((hJm.pow_const _).stronglyMeasurable.integral_prod_left' (μ := P)).aestronglyMeasurable
  obtain ⟨K, hK⟩ := (show ∃ K , ∀ x ∈ tsupport φ, |∫ ω, bpzRootedMixedReal γ r ρ (bpzWardCutWeight γ q r kt) k₂ x (regularizedGMC P Xc γ r ω) (M ω) ^ (-q) ∂P| ≤ K ∧ |∫ ω, -q * bpzRootedMixedReal γ r ρ (bpzWardCutWeight γ q r kt) k₂ x (regularizedGMC P Xc γ r ω) (M ω) ^ (-q - 1) * bpzRootedMixedDerivApply γ r ρ (bpzWardCutWeight γ q r kt) k₂ x v (regularizedGMC P Xc γ r ω) (M ω) ∂P| ≤ K by
      set k₁ := bpzWardCutWeight γ q r kt with hk₁def
      have hk₁0  := bpzWardCutWeight_nonneg hd
      have hq0  := le_trans zero_le_one hd.q_ge
      obtain ⟨R, hR⟩ := hd.φ_compact.isCompact.isBounded.exists_norm_le
      obtain ⟨c, hc, hlow⟩ := bpzWard_J_lower  hd k₁ hk₁0 R
      set G : Ω → ℝ := fun ω => (c * (M ω D).toReal) ^ (-q) with hG
      have hGi : Integrable G P := bpzWard_integrable_rpow_neg hp hd.D_meas
        (((Measure.measurable_coe hd.D_meas).comp hp.hMm).ennreal_toReal.const_mul c).aestronglyMeasurable hc (Eventually.of_forall fun ω => le_rfl) hq0
      set L : ℝ := γ ^ 2 * Real.exp r * ‖v‖ with hL
      have hL0 : 0 ≤ L := by positivity
      have hG0 : 0 ≤ ∫ ω, G ω ∂P :=
        integral_nonneg fun ω => Real.rpow_nonneg (mul_nonneg hc.le ENNReal.toReal_nonneg) _
      refine ⟨(1 + q * L) * ∫ ω, G ω ∂P, fun x hx => ?_⟩
      have hpath : ∀ᵐ ω ∂P,
          bpzRootedMixedReal γ r ρ k₁ k₂ x (regularizedGMC P Xc γ r ω) (M ω) ^ (-q) ≤ G ω ∧
          |-q * bpzRootedMixedReal γ r ρ k₁ k₂ x (regularizedGMC P Xc γ r ω) (M ω) ^ (-q - 1) *
            bpzRootedMixedDerivApply γ r ρ k₁ k₂ x v (regularizedGMC P Xc γ r ω) (M ω)| ≤
            q * L * G ω := by
        filter_upwards [bpzWard_cut_integrable hd hp, hp.k₂_int,
          bpzWard_far_mass_pos hp hd.D_meas] with ω h1 h2 hpos
        have hlim := integrable_bpz_lim_part (γ := γ) hd.ρ_meas hd.k₂_meas hd.ρ_le_one hd.k₂_nonneg
          h2 hd.δ_pos hd.δ_r (hd.sep x hx) (Metric.mem_ball_self hd.δ_pos)
        set J := bpzRootedMixedReal .. with hJdef
        have hJ := hlow (regularizedGMC P Xc γ r ω) _ x (hR x hx) hlim
        have hcpos  := mul_pos hc hpos
        have hJpos  := lt_of_lt_of_le hcpos hJ
        have hJq : J ^ (-q) ≤ G ω := Real.rpow_le_rpow_of_nonpos hcpos hJ (by linarith)
        refine ⟨hJq, ?_⟩
        have hJq1 : 0 ≤ J ^ (-q - 1) := Real.rpow_nonneg hJpos.le _
        calc _ ≤ q * L * J ^ (-q - 1 + 1) := (Eq.trans_le (by simp_all [abs_of_nonneg hq0]) (mul_le_mul_of_nonneg_left (show |bpzRootedMixedDerivApply γ r ρ (bpzWardCutWeight γ q r kt) k₂ x v (regularizedGMC P Xc γ r ω) (M ω)| ≤ γ ^ 2 * Real.exp r * ‖v‖ * bpzRootedMixedReal γ r ρ (bpzWardCutWeight γ q r kt) k₂ x (regularizedGMC P Xc γ r ω) (M ω) by
            have hρ0 := hd.ρ_nonneg
            have hρ1 := hd.ρ_le_one
            have hk₂0 := hd.k₂_nonneg
            have h₁ := (integrable_bpz_cut_part hd.ρ_meas (measurable_bpzWardCutWeight hd) hd.ρ_nonneg hk₁0 h1 x)
            set K : ℝ := γ ^ 2 * Real.exp r * ‖v‖ with hK
            unfold bpzRootedMixedDerivApply bpzRootedMixedReal
            rw [mul_add]
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [← integral_const_mul]
              refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
                (Eventually.of_forall fun y => abs_nonneg _) (h₁.const_mul K)
                (Eventually.of_forall fun y => ?_))
              have ha  :=
                mul_nonneg (mul_nonneg (hρ0 y) (hk₁0 y))
                  (mul_nonneg (bpzCutRootKernel_pos γ r x y).le (sq_nonneg γ))
              have hL : |bpzLamDeriv r (x - y) v| ≤ Real.exp r * ‖v‖ := by
                rw [← Real.norm_eq_abs]
                exact ((bpzLamDeriv ..).le_opNorm v).trans
                  (mul_le_mul_of_nonneg_right (norm_bpzLamDeriv_le_exp r) (norm_nonneg v))
              dsimp only
              rw [abs_mul, abs_of_nonneg ha]
              nlinarith
            · rw [← integral_const_mul]
              refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
                (Eventually.of_forall fun y => abs_nonneg _) (hlim.const_mul K)
                (Eventually.of_forall fun y => ?_))
              have ha : 0 ≤ (1 - ρ y) * _ * (_ * γ ^ 2) :=
                mul_nonneg (mul_nonneg (by grind) (hk₂0 y))
                  (mul_nonneg (bpzLimRootKernel_pos γ r x y).le (sq_nonneg γ))
              have hT : |bpzTruncLogDeriv r (x - y) v| ≤ Real.exp r * ‖v‖ := by
                rw [← Real.norm_eq_abs]
                exact ((bpzTruncLogDeriv ..).le_opNorm v).trans
                  (mul_le_mul_of_nonneg_right (norm_bpzTruncLogDeriv_le ..).1 (norm_nonneg v))
              dsimp only
              rw [abs_mul, abs_of_nonneg ha]
              nlinarith) (mul_nonneg hq0 hJq1))).trans_eq (by grind [Real.rpow_add_one])
          _ ≤ _ := Eq.trans_le (by simp) (mul_le_mul_of_nonneg_left hJq (mul_nonneg hq0 hL0))
      constructor
      · rw [abs_of_nonneg (integral_nonneg fun ω => Real.rpow_nonneg
          (bpzRootedMixedReal_nonneg hd.ρ_nonneg hd.ρ_le_one hk₁0 hd.k₂_nonneg ..) _)]
        exact (integral_mono_of_nonneg (Eventually.of_forall fun ω =>
    Real.rpow_nonneg (bpzRootedMixedReal_nonneg hd.ρ_nonneg hd.ρ_le_one hk₁0
    hd.k₂_nonneg ..) _) hGi (hpath.mono fun ω h => h.1)).trans (le_mul_of_one_le_left hG0 (by linarith [mul_nonneg hq0 hL0]))
      · exact LE.le.trans (by
                rw [← Real.norm_eq_abs]
                exact norm_integral_le_of_norm_le (hGi.const_mul (q * L))
                  (hpath.mono fun ω h => by simp_all)) ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_right (by linarith) hG0)))
  have hfc : Continuous f := hd.f_C1.continuous
  have hfcs : HasCompactSupport f := hd.φ_compact.mul_right
  have htsf : tsupport f ⊆ tsupport φ := tsupport_mul_subset_left
  have hfg' : Integrable (fun x => ContinuousLinearMap.mul ℝ ℝ _ (Ψ' x)) := bpz_integrable_mul_of_bdd_on_tsupport hfc hfcs (((measurable_const.mul (hJm.pow_const _)).mul (measurable_bpzWard_S   P X hp.hX M hp.hMm hp.hM.1 Xc hp.hXc
                                                                                                                                                                             hd.ρ_meas hk₁m hd.k₂_meas v)).stronglyMeasurable.integral_prod_left'
                                                                                                                                  ).aestronglyMeasurable fun x hx => (hK x (htsf hx)).2
  have hfg : Integrable (fun x => ContinuousLinearMap.mul ℝ ℝ _ (Ψ x)) := bpz_integrable_mul_of_bdd_on_tsupport hfc hfcs hΨm fun x hx => (hK x (htsf hx)).1
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (bpz_integrable_mul_of_bdd_on_tsupport ((hd.f_C1.continuous_fderiv one_ne_zero).clm_apply continuous_const) ((hfcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℝ => L v) (by simp)) hΨm fun x hx => (hK x (((tsupport_comp_subset (g := fun L : ℂ →L[ℝ] ℝ => L v) (by simp) _).trans
                                                                                                                                                           (tsupport_fderiv_subset ℝ)).trans htsf hx)).1) hfg' hfg
    (fun x _ =>
((hd.f_C1.differentiable one_ne_zero) x).hasFDerivAt.hasLineDerivAt v) fun x hx =>
bpzWard_hasLineDerivAt_Psi hd hp (htsf hx) v
  simp at key
  simp_rw [(fun x => by rw [hΨ'E]; ring : ∀ x, f x * Ψ' x = -q * (f x * E x))] at key
  rw [integral_const_mul] at key
  grind

/-- **The cutoff Ward identity.** For the mixed mass `Î` (the cutoff chaos with the pinned
weight `k₁` on `{ρ > 0}` and the limit chaos with the weight `k₂` elsewhere),
`E[Î^{-q} ∫ ∂_v(φ k̃) |x|₊⁴ e^{γ² q h_r} dM_r] = q E[Î^{-q-1} ∫ φ k₁ Ŷ_v dM_r]`. -/
theorem bpzWard_cutoff_identity (hd : BPZWardData γ q r δ ρ kt k₂ φ D)
    (hp : BPZWardProb P X γ M Xc ρ k₂ D) (v : ℂ) :
    ∫ ω, bpzMixedReal ρ (bpzWardCutWeight γ q r kt) k₂ (regularizedGMC P Xc γ r ω) (M ω) ^ (-q) *
        ∫ x, bpzWardLeftWeight γ q r kt φ v x ∂regularizedGMC P Xc γ r ω ∂P =
      q * ∫ ω, bpzMixedReal ρ (bpzWardCutWeight γ q r kt) k₂ (regularizedGMC P Xc γ r ω) (M ω) ^
        (-q - 1) * ∫ x, φ x * bpzWardCutWeight γ q r kt x * bpzMixedDerivReal γ r ρ
          (bpzWardCutWeight γ q r kt) k₂ x v (regularizedGMC P Xc γ r ω) (M ω)
          ∂regularizedGMC P Xc γ r ω ∂P := by
  rw [show ∫ ω, bpzMixedReal ρ (bpzWardCutWeight γ q r kt) k₂ (regularizedGMC P Xc γ r ω) (M ω) ^ (-q) * ∫ x, bpzWardLeftWeight γ q r kt φ v x ∂regularizedGMC P Xc γ r ω ∂P = ∫ x, fderiv ℝ (fun x => φ x * kt x) x v * ∫ ω, bpzRootedMixedReal γ r ρ (bpzWardCutWeight γ q r kt) k₂ x (regularizedGMC P Xc γ r ω) (M ω) ^ (-q) ∂P by
      set k₁ := bpzWardCutWeight γ q r kt with hk₁def
      have hk₁m : Measurable k₁ := measurable_bpzWardCutWeight hd
      have hk₁0 : ∀ y, 0 ≤ k₁ y := bpzWardCutWeight_nonneg hd
      set wL : ℂ → ℝ := bpzWardLeftWeight γ q r kt φ v with hwL
      have hImeas : Measurable fun ω => bpzMixedReal ρ k₁ k₂ (regularizedGMC P Xc γ r ω) (M ω) :=
        (measurable_bpzMixedReal hd.ρ_meas hk₁m hd.k₂_meas).comp ((regularizedGMC_measurable γ r hp.hX hp.hXc).prodMk hp.hMm)
      set F : ℂ → Measure ℂ → Measure ℂ → ℝ := fun x m₁ m₂ =>
        wL x * bpzMixedReal ρ k₁ k₂ m₁ m₂ ^ (-q) with hF
      simp_rw [show ∀ ω, bpzMixedReal ρ k₁ k₂ (regularizedGMC P Xc γ r ω) (M ω) ^ (-q) *
          ∫ x, wL x ∂regularizedGMC P Xc γ r ω =
            ∫ x, F x (regularizedGMC P Xc γ r ω) (M ω) ∂regularizedGMC P Xc γ r ω by
          grind [integral_mul_const, mul_comm]]
      have hFm : Measurable (fun p : Ω × ℂ => F p.2 ..) :=
        (((((hd.f_C1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul (bpz_continuous_normPlus.rpow_const fun x => Or.inl
      (bpz_normPlus_pos x).ne')).mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_bpzPin r)))).measurable.comp measurable_snd).mul ((hImeas.comp measurable_fst).pow_const _)
      obtain ⟨C, hC0, hC⟩ := (show ∃ C , 0 ≤ C ∧ ∀ x, |bpzWardLeftWeight γ q r kt φ v x| ≤ C * (ρ x * bpzWardCutWeight γ q r kt x) by
          set f : ℂ → ℝ := fun x => φ x * kt x with hf
          obtain ⟨Cf, hCf⟩ := ((hd.f_C1.continuous_fderiv one_ne_zero).clm_apply continuous_const).bounded_above_of_compact_support ((hd.φ_compact.mul_right.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℝ => L v) (by simp))
          obtain ⟨c, hc, hck⟩ := hd.kt_pos
          refine ⟨max Cf 0 / c, by positivity, fun x => ?_⟩
          by_cases hx : x ∈ tsupport φ
          · have hkx := hck x hx
            unfold bpzWardLeftWeight bpzWardCutWeight
            rw [show ρ x = 1 by
                by_contra hne
                have h := hd.sep x hx x (lt_of_le_of_ne (hd.ρ_le_one x) hne)
                grind [sub_self, norm_zero, hd.δ_pos], one_mul]
            have hn : 0 ≤ _ ^ (4 : ℝ) * Real.exp (γ ^ 2 * q * bpzPin r x) :=
              mul_nonneg (Real.rpow_nonneg (bpz_normPlus_pos x).le _) (by positivity)
            rw [mul_assoc, abs_mul, abs_of_nonneg hn]
            calc _
                ≤ max Cf 0 * (normPlus x ^ (4 : ℝ) * Real.exp (γ ^ 2 * q * bpzPin r x)) :=
                  mul_le_mul_of_nonneg_right (by bound) hn
              _ ≤ max Cf 0 / c * kt x * (normPlus x ^ (4 : ℝ) * Real.exp (γ ^ 2 * q * bpzPin r x)) := by
                  apply mul_le_mul_of_nonneg_right _ hn
                  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
                  gcongr
              _ = _ := by
                  ring
          · unfold bpzWardLeftWeight
            rw [show fderiv ℝ f x = 0 by
                apply image_eq_zero_of_notMem_tsupport
                exact fun h => hx ((tsupport_fderiv_subset ℝ).trans
                  (tsupport_mul_subset_left  ) h)]
            simp
            exact mul_nonneg (by positivity) (mul_nonneg (hd.ρ_nonneg x)
              (bpzWardCutWeight_nonneg hd x)))
      obtain ⟨cI, hcI, hlowI⟩ := bpzWard_mixed_lower hd hp k₁ hk₁0   
      have hInt1 := bpzWard_integrable_rpow_neg hp hd.D_meas hImeas.aestronglyMeasurable hcI hlowI
        (p := q - 1) (by linarith [hd.q_ge])
      have hcut := bpzWard_cut_integrable hd hp
      have hcut' := bpzWard_cut_integrable' hd hp
      rw [bpz_cutoff_deroot_real P X hp.hX hd.γ_pos hp.γ2 M hp.hM hp.hMm Xc hp.hXc r F hFm (fun x => measurable_const.mul
                                                                                              ((measurable_bpzMixedReal hd.ρ_meas hk₁m hd.k₂_meas).pow_const _)) (by
          have hbound : ∀ᵐ ω ∂P, ∫⁻ x, ENNReal.ofReal |F x (regularizedGMC P Xc γ r ω) (M ω)|
              ∂regularizedGMC P Xc γ r ω ≤ ENNReal.ofReal (C *
                bpzMixedReal ρ k₁ k₂ (regularizedGMC P Xc γ r ω) (M ω) ^ (-(q - 1))) := by
            filter_upwards [hcut', hlowI, bpzWard_far_mass_pos hp hd.D_meas, hp.k₂_int] with
              ω hρk hlow hpos hk₂i
            set I := bpzMixedReal .. with hIdef
            have hIpos : 0 < I := lt_of_lt_of_le (by positivity) hlow
            have hIq : 0 ≤ I ^ (-q) := Real.rpow_nonneg hIpos.le _
            have hle := bpz_lintegral_ofReal_abs_le (m := regularizedGMC ..)
              (F := fun x => F ..) (w := fun y => ρ y * k₁ y)
              (C := C * I ^ (-q)) (by positivity) hρk
              (fun y => mul_nonneg (hd.ρ_nonneg y) (hk₁0 y)) fun x => by
               simp only [hF]
               rw [abs_mul, abs_of_nonneg hIq]
               exact (mul_le_mul_of_nonneg_right (hC x) hIq).trans_eq (by ring)
            refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
            have hsub : ∫ y, ρ y * k₁ y ∂regularizedGMC P Xc γ r ω ≤ I := by
              have h2 := integral_nonneg (μ := M ω) (f := fun y => (1 - ρ y) * k₂ y)
                fun y => mul_nonneg (by linarith [hd.ρ_le_one y]) (hd.k₂_nonneg y)
              show ∫ y, ρ y * k₁ y ∂regularizedGMC .. ≤
                ∫ y, ρ y * k₁ y ∂regularizedGMC .. + ∫ y, (1 - ρ y) * k₂ y ∂M ω
              linarith
            exact (mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq (by
                    rw [mul_assoc, ← Real.rpow_add_one hIpos.ne']
                    ring_nf)
          refine lt_of_le_of_lt (lintegral_mono_ae hbound) ?_
          rw [← ofReal_integral_eq_lintegral_ofReal (hInt1.const_mul C)
            (Eventually.of_forall fun ω => mul_nonneg hC0 (Real.rpow_nonneg
              (bpzMixedReal_nonneg hd.ρ_nonneg hd.ρ_le_one hk₁0 hd.k₂_nonneg ..) _))]
          norm_num)]
      congr 1
      funext x
      simp_rw [show ∀ ω, F x ((regularizedGMC P Xc γ r ω).withDensity (bpzCutRootDensity γ r x))
          ((M ω).withDensity (bpzLimRootDensity γ r x)) =
            wL x * Real.exp (-(q * (γ ^ 2 * bpzPin r x))) *
              bpzRootedMixedReal γ r ρ k₁ k₂ x (regularizedGMC P Xc γ r ω) (M ω) ^ (-q) by
          grind [bpzMixedReal_tilt, bpz_exp_mul_rpow_neg, bpzRootedMixedReal_nonneg, hd.ρ_nonneg, hd.ρ_le_one, hd.k₂_nonneg]]
      rw [integral_const_mul]
      have hn : normPlus x ^ (-4 : ℝ) * normPlus x ^ (4 : ℝ) = 1 := by
        rw [← Real.rpow_add (bpz_normPlus_pos x)]
        norm_num
      have he : Real.exp (γ ^ 2 * q * bpzPin r x) * Real.exp (-(q * (γ ^ 2 * bpzPin r x))) = 1 := by
        rw [← Real.exp_add]
        ring_nf
        exact Real.exp_zero
      grind [bpzWardLeftWeight], bpzWard_right_deroot hd hp v]
  exact bpzWard_ibp hd hp v

end DOZZ.Proofs

end
