/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.TwoSided.TwoSidedReflectionMassMomentRange
public import DOZZ.FourPoint.Reflected.CopiedPolarTransport

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-! A measurable retained outer mass on the complete stopped-past carrier. -/

def reflectedPastOuterMassCode (γ α₁ α₂ α₃ r : ℝ) (z : ℂ)
    (p : (BrownianPath × BrownianPath) × Measure ℂ) : ℝ≥0∞ :=
  reflectedPuncturedMassCode (fun q : (BrownianPath × BrownianPath) × ℂ =>
    (reflected_outerRegion r).indicator (fun x => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)*
      ENNReal.ofReal (reflectedPastPlaneWeight γ q.1 x)) q.2) p

/-- On the retained exterior, stopping the inward path at the restart leaves its mass
unchanged, including the complete exterior half of the radial path. -/
theorem reflected_pastOuterMassCode_eq (γ α₁ α₂ α₃ r : ℝ) (z : ℂ) (a : TwoSidedPath)
    (T : ℝ≥0) (μ : Measure ℂ) (hr : 0 < r) (hT : Real.exp (-T) ≤ r)
    (hfin : ∀ K, IsCompact K → K ⊆ ({0})ᶜ → μ K < ⊤) :
    reflectedPastOuterMassCode γ α₁ α₂ α₃ r z
      ((stopBrownianPath (radialPositiveHalf a) T,radialNegativeHalf a),μ) =
      ∫⁻ x in reflected_outerRegion r, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)*
        ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂μ := by
  have hU : MeasurableSet (reflected_outerRegion r) :=
    (measurableSet_lt measurable_const measurable_norm).inter (measurableSet_insert.mpr (measurableSet_singleton 1)).compl
  rw [reflectedPastOuterMassCode,reflected_puncturedMassCode_eq _ _ _ hfin]
  dsimp only [Prod.fst,Prod.snd]
  rw [setLIntegral_indicator hU,inter_eq_left.mpr (by
    intro x hx
    simpa only [mem_compl_iff,mem_singleton_iff] using norm_pos_iff.mp (hr.trans hx.1))]
  apply setLIntegral_congr_fun hU
  intro x hx
  have hl := Real.log_le_log (Real.exp_pos _) (hT.trans hx.1.le)
  rw [Real.log_exp] at hl
  beta_reduce
  rw [reflected_pastPlaneWeight_eq γ a T x (by linarith)]

/-! The actual retained GMC mass is a stopped-past observable, shown by radial reinsertion. -/

/-- Exact radial removal/reinsertion identifies the stopped-past mass code with the literal
ordinary-GMC outer mass, on one source full-measure event. -/
theorem reflected_source_outerMass_pastCode_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (A : Ω → TwoSidedPath) (N : Ω → Measure ℂ)
    (heq : N =ᵐ[P] (fun ω => (M ω).withDensity (lateralRadialWeight γ (A ω))))
    (hfin : ∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤)
    (α₁ α₂ α₃ ξ : ℝ) (z : ℂ) (T : ℝ≥0)
    (hr : 0 < ‖z‖^(1-ξ)) (hz : ‖z‖ < ‖z‖^(1-ξ))
    (hT : Real.exp (-(T : ℝ)) ≤ ‖z‖^(1-ξ)) :
    ∀ᵐ ω ∂P, reflectedPastOuterMassCode γ α₁ α₂ α₃ (‖z‖^(1-ξ)) z
      ((stopBrownianPath (radialPositiveHalf (A ω)) T,radialNegativeHalf (A ω)),N ω) =
        gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ := by
  let U := reflected_outerRegion (‖z‖^(1-ξ))
  let F := fun x => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)
  have hU : MeasurableSet U := (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_insert.mpr (measurableSet_singleton 1)).compl
  have hU0 : U ⊆ ({0})ᶜ := by
    intro x hx
    simpa only [mem_compl_iff,mem_singleton_iff] using norm_pos_iff.mp (hr.trans hx.1)
  filter_upwards [heq,reflected_source_outerMass_eq_comparison_region P X hX γ hγ hγ₂ M hM
    α₁ α₂ α₃ ξ z hz] with ω hω ho
  rw [reflected_pastOuterMassCode_eq γ α₁ α₂ α₃ (‖z‖^(1-ξ)) z (A ω) T (N ω) hr hT (hfin ω)]
  have hW : Measurable (fun x => ENNReal.ofReal (reflected_global_reinsertionWeight γ (A ω) x)) :=
    ((reflected_global_reinsertionWeight_measurable γ).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [ho]
  change (∫⁻ x in U, F x*ENNReal.ofReal (reflected_global_reinsertionWeight γ (A ω) x) ∂N ω) =
    ∫⁻ x in U, F x ∂M ω
  rw [show (fun x : ℂ => F x*ENNReal.ofReal (reflected_global_reinsertionWeight γ (A ω) x)) =
    (fun x => ENNReal.ofReal (reflected_global_reinsertionWeight γ (A ω) x)*F x) from
      funext fun _ => mul_comm _ _]
  have hw := setLIntegral_withDensity_eq_setLIntegral_mul (N ω) hW (reflected_gammaHalfKernel_measurable γ α₁ α₂ α₃ z).ennreal_ofReal hU
  simp only [Pi.mul_apply] at hw
  rw [← hw, hω, reflected_global_reinsertion_measure, Measure.restrict_restrict hU,
    inter_eq_left.mpr hU0]

/-! The actual retained outer mass and radial likelihood are independent of the restarted future. -/

/-- The source outer mass and restart scale are genuine stopped-past observables. Their
independence from the full restarted Brownian path follows from the radial law and
actual removed lateral carrier, rather than from an independence premise on the outer mass. -/
theorem reflected_source_outer_past_indep
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (N : Ω → Measure ℂ) (hN : Measurable N)
    (hi : IndepFun (originRadialPath Xc) N P)
    (heq : N =ᵐ[P] (fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))))
    (hfin : ∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤)
    (α₁ α₂ α₃ ν ξ h : ℝ) (z : ℂ) (T : ℝ≥0)
    (hcoord : T = -Real.log ‖z‖+h)
    (hr : 0 < ‖z‖^(1-ξ)) (hz : ‖z‖ < ‖z‖^(1-ξ))
    (hT : Real.exp (-(T : ℝ)) ≤ ‖z‖^(1-ξ)) :
    IndepFun (fun ω => brownianShiftPath T (radialPositiveHalf (originRadialPath Xc ω)))
      (fun ω => (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ,
        reflected_radial_scale γ ν h Xc z ω)) P := by
  have reflected_pastOuterMassCode_measurable :
      Measurable (reflectedPastOuterMassCode γ α₁ α₂ α₃ (‖z‖^(1-ξ)) z) := by
    apply reflected_puncturedMassCode_measurable
    exact Measurable.ite (((measurableSet_lt measurable_const measurable_norm).inter (measurableSet_insert.mpr (measurableSet_singleton 1)).compl).preimage measurable_snd) (((reflected_gammaHalfKernel_measurable γ α₁ α₂ α₃ z).comp measurable_snd).ennreal_ofReal.mul
      (reflected_pastPlaneWeight_measurable γ).ennreal_ofReal) measurable_const
  let _ : IsProbabilityMeasure P := hX.1
  let A := originRadialPath Xc
  let Φ : (BrownianPath × BrownianPath) × Measure ℂ → ℝ≥0∞ × ℝ := fun p =>
    (reflectedPastOuterMassCode γ α₁ α₂ α₃ (‖z‖^(1-ξ)) z p,
      Real.exp (γ*p.1.1 T-γ*ν*T-γ^2/2*(-Real.log ‖z‖)))
  have hiΦ := (reflected_radial_future_indep_full_past_lateral P A (originRadialPath_aemeasurable P X Xc hc hcont) (originRadialPath_isBrownian P X Xc hX hc hcont).1 (originRadialPath_halves_indep P X Xc hX hc hcont) N hN.aemeasurable hi T).comp measurable_id ((reflected_pastOuterMassCode_measurable).prodMk
    ((((ContinuousMap.measurable_eval T).comp measurable_fst.fst).const_mul γ).sub_const
      (γ*ν*T) |>.sub_const (γ^2/2*(-Real.log ‖z‖)) |>.exp))
  apply hiΦ.congr (ae_of_all P fun _ => rfl)
  filter_upwards [(reflected_source_outerMass_pastCode_ae P X hX γ hγ hγ₂ M hM A N heq hfin
    α₁ α₂ α₃ ξ z T hr hz hT),originRadialPath_eval_ae hcont] with ω hω hev
  apply Prod.ext hω
  change Real.exp (γ*stopBrownianPath (radialPositiveHalf (A ω)) T T-γ*ν*T-γ^2/2*(-Real.log ‖z‖)) = _
  conv_lhs => arg 1; arg 1; arg 1; arg 2; equals A ω T =>
    change A ω (min (T : ℝ) (T : ℝ)) = _
    rw [min_self]
  dsimp only [reflected_radial_scale]
  rw [hev,hcoord]

/-! The copied restarted inner polar mass retains its joint law with the literal source outer mark. -/

/-! The literal source buffer error is bounded by its first-order retained-mass expectation. -/

theorem reflected_source_buffer_inverse_error
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (α₁ α₂ α₃ ξ s p : ℝ)
    (hp : 0 < p) (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (z : ℂ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzn : ‖z‖ ≤ 1)
    (hr1 : ‖z‖^(1-ξ) ≤ 1) (hz : ‖z‖ < ‖z‖^(1-ξ))
    (hs : 0 < s) (hsr : s ≤ ‖z‖^(1-ξ))
    (hBuffer : (∫⁻ ω, (∫⁻ x in {x : ℂ | s ≤ ‖x‖ ∧ ‖x‖ < ‖z‖^(1-ξ)},
      ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω)*
        gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ^(-(p+1)) ∂P) < ⊤) :
    |gammaHalfMoment P M γ α₁ α₂ α₃ p z-
      (reflected_source_separatedMoment P M γ α₁ α₂ α₃ z s (‖z‖^(1-ξ)) p).toReal| ≤
    p*(∫⁻ ω, (∫⁻ x in {x : ℂ | s ≤ ‖x‖ ∧ ‖x‖ < ‖z‖^(1-ξ)},
      ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω)*
        gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ^(-(p+1)) ∂P).toReal := by
  let K := fun x => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)
  let F := fun ω => coulombMass γ (M ω) ![-γ/2,α₁,α₂] ![z,0,1] α₃
  let I := fun ω => ∫⁻ x in reflected_innerRegion s, K x ∂M ω
  let B := fun ω => ∫⁻ x in {x : ℂ | s ≤ ‖x‖ ∧ ‖x‖ < ‖z‖^(1-ξ)}, K x ∂M ω
  let O := fun ω => gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ
  have hK := (reflected_gammaHalfKernel_measurable γ α₁ α₂ α₃ z).ennreal_ofReal
  have hU : MeasurableSet (reflected_innerRegion s) :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have houter := reflected_source_outerMass_eq_comparison_region P X hX γ hγ hγ₂ M hM
    α₁ α₂ α₃ ξ z hz
  change (∀ᵐ ω ∂P, O ω = ∫⁻ x in reflected_outerRegion (‖z‖^(1-ξ)), K x ∂M ω) at houter
  have heq : ∀ᵐ ω ∂P, F ω = (I ω+O ω)+B ω := by
    have reflected_source_three_region_partition :
        ∀ᵐ ω ∂P, coulombMass γ (M ω) ![-γ/2,α₁,α₂] ![z,0,1] α₃ =
          (∫⁻ x in reflected_innerRegion s, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω)+
          (∫⁻ x in {x : ℂ | s ≤ ‖x‖ ∧ ‖x‖ < ‖z‖^(1-ξ)},
            ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω)+
          ∫⁻ x in reflected_outerRegion (‖z‖^(1-ξ)),
            ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω := by
      filter_upwards [gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM 0,
        gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM 1,
        reflected_gmc_sphere_null P X hX γ hγ hγ₂ M hM 0 (‖z‖^(1-ξ)),
        gammaHalfMass_eq_coulombMass_ae P X hX γ hγ hγ₂ M hM α₁ α₂ α₃ z] with ω h0 h1 hr he
      exact he.symm ▸ reflected_three_region_kernel_partition _ s _ hs hsr h0 h1 hr _
        (reflected_gammaHalfKernel_measurable γ α₁ α₂ α₃ z).ennreal_ofReal
    filter_upwards [reflected_source_three_region_partition,houter] with ω he ho
    change F ω = I ω+B ω+(∫⁻ x in reflected_outerRegion (‖z‖^(1-ξ)), K x ∂M ω) at he
    rw [← ho] at he
    exact he.trans (by ac_rfl)
  have hFf :=
    (reflected_coulombMass_ae_finite P X hX γ hγ hγ₂ M hM ![z,0,1] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all)
      ![-γ/2,α₁,α₂] α₃ (by
        intro i
        fin_cases i
        · change -γ/2 < _
          have hQ : 0 < Q γ := by unfold Q; positivity
          linarith
        · exact hα₁
        · exact hα₂) hα₃).mono fun _ hω => hω.ne
  obtain ⟨C,_,hC⟩ := reflected_outerMass_inverse_moment_uniform P X hX γ hγ hγ₂ M hM α₁ α₂ α₃ p hp.le
  have he := reflected_three_mass_inverse_error P F I B O (gmc_coulombMass_aemeasurable P X hX γ hγ hγ₂ M hM
    ![-γ/2,α₁,α₂] ![z,0,1] α₃) (by
    simpa only [lintegral_indicator hU] using gmc_lintegral_aemeasurable
      P X hX γ hγ hγ₂ M hM _ (hK.indicator hU)) ((reflected_outerMass_measure_measurable γ α₁ α₂ α₃ ξ z).comp_aemeasurable
    (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ₂ M hM)) p hp heq ((reflected_source_outerMass_positive_finite_ae P X hX γ hγ hγ₂ M hM
    α₁ α₂ α₃ ξ hα₁ hα₂ hα₃ z hz0 hz1 hzn hr1).mono fun _ hω => hω.1) hFf (lt_of_le_of_lt (hC z ξ hzn hr1) ENNReal.ofReal_lt_top) hBuffer
  have hsep : reflected_source_separatedMoment P M γ α₁ α₂ α₃ z s (‖z‖^(1-ξ)) p =
      ∫⁻ ω, (I ω+O ω)^(-p) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [houter] with ω hω
    rw [← hω]
  exact hsep ▸ he

/-! The copied spatial inner mass has the actual unweighted lateral polar projection. -/

/-- Reinsertion followed by radial projection recovers the logarithmic pushforward of the
lateral plane carrier. The only excluded mass is its null origin. -/
theorem reflected_reinserted_lateral_projection (γ : ℝ) (A : TwoSidedPath)
    (N : Measure ℂ) (h0 : N {0} = 0) :
    lateralProjectedGMC γ A (N.withDensity
      (fun x => ENNReal.ofReal (reflected_global_reinsertionWeight γ A x))) =
        N.map (fun x => -Real.log ‖x‖) := by
  have hL : Measurable (lateralRadialWeight γ A) := by
    change Measurable ((fun p =>
      lateralRadialWeight p.1.1 p.1.2 p.2) ∘ fun x => ((γ, A), x))
    exact measurable_lateralRadialWeight.comp (measurable_const.prodMk measurable_id)
  have hW : Measurable (fun x => ENNReal.ofReal (reflected_global_reinsertionWeight γ A x)) :=
    ((reflected_global_reinsertionWeight_measurable γ).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  change ((N.withDensity (fun x => ENNReal.ofReal
    (reflected_global_reinsertionWeight γ A x))).withDensity
      (lateralRadialWeight γ A)).map _ = _
  rw [show (N.withDensity (fun x => ENNReal.ofReal
    (reflected_global_reinsertionWeight γ A x))).withDensity (lateralRadialWeight γ A) =
    (N.withDensity (lateralRadialWeight γ A)).withDensity
      (fun x => ENNReal.ofReal (reflected_global_reinsertionWeight γ A x)) by
    rw [← withDensity_mul N hW hL, ← withDensity_mul N hL hW]
    congr 1
    funext x
    exact mul_comm _
      (lateralRadialWeight γ A x),
    reflected_global_reinsertion_measure]
  have hrest : N.restrict ({0})ᶜ = N :=
    Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.mp h0)
  rw [hrest]

/-- The actual independently reinserted inner radial mass equals its lateral polar integral. -/
theorem reflected_copied_inner_radial_polar (γ α : ℝ) (A : TwoSidedPath)
    (N : Measure ℂ) (h0 : N {0} = 0) (T : ℝ≥0) :
    (∫⁻ x in {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-T)},
      ENNReal.ofReal (‖x‖ ^ (-(γ * α))) *
        ENNReal.ofReal (reflected_global_reinsertionWeight γ A x) ∂N) =
      ∫⁻ s in Ioi (T : ℝ), ENNReal.ofReal
        (Real.exp (γ * (A s - (Q γ - α) * s))) ∂N.map (fun x => -Real.log ‖x‖) := by
  have hW : Measurable (fun x => ENNReal.ofReal (reflected_global_reinsertionWeight γ A x)) :=
    ((reflected_global_reinsertionWeight_measurable γ).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hi := reflected_inner_radial_polar γ α A
    (N.withDensity (fun x => ENNReal.ofReal (reflected_global_reinsertionWeight γ A x))) T
  rw [reflected_reinserted_lateral_projection γ A N h0] at hi
  have hf : Measurable (fun x : ℂ => ENNReal.ofReal (‖x‖ ^ (-(γ * α)))) := by fun_prop
  have hU : MeasurableSet {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-T)} :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  rw [setLIntegral_withDensity_eq_setLIntegral_mul N hW hf hU] at hi
  simpa [Pi.mul_apply, mul_comm] using hi

/-- The actual removed plane carrier projects to the source lateral GMC on one common
full-measure event; its plane origin has zero mass on that event. -/
theorem reflected_removed_carrier_projection
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ : ℝ)
    (A : Ω → TwoSidedPath) (M N : Ω → Measure ℂ)
    (heq : N =ᵐ[P] (fun ω => (M ω).withDensity (lateralRadialWeight γ (A ω)))) :
    ∀ᵐ ω ∂P, N ω {0} = 0 ∧
      (N ω).map (fun x => -Real.log ‖x‖) = lateralProjectedGMC γ (A ω) (M ω) := by
  filter_upwards [heq] with ω hω
  rw [hω]
  constructor
  · simp [lateralRadialWeight_zero]
  · rfl

/-! The actual copied radial inner mass has precisely the source restart scale. -/

theorem reflected_source_copied_radial_restart
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Xc : Ω → ℂ → ℝ → ℝ)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (γ α h : ℝ) (M N : Ω → Measure ℂ)
    (heq : N =ᵐ[P] (fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))))
    (z : ℂ) (hz : z ≠ 0) (T : ℝ≥0) (hcoord : T = -Real.log ‖z‖+h) :
    ∀ᵐ ω : Ω × Ω ∂P.prod P,
      ENNReal.ofReal (‖z‖^(γ^2/2))*(∫⁻ x in {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-T)},
        ENNReal.ofReal (‖x‖^(-(γ*α)))*
          ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc ω.1) x) ∂N ω.2) =
      ENNReal.ofReal (reflected_radial_scale γ (Q γ-α) h Xc z ω.1)*
        ∫⁻ u, (if 0 < u then ENNReal.ofReal (Real.exp
          (γ*(brownianShiftPath T (radialPositiveHalf (originRadialPath Xc ω.1)) (Real.toNNReal u)-
            (Q γ-α)*u))) else 0)
          ∂(lateralProjectedGMC γ (originRadialPath Xc ω.2) (M ω.2)).map (·-(T : ℝ)) := by
  /- Independently reinserted inner masses restart against the translated actual source lateral
measure, uniformly over the copied radial path and deterministic restart time. -/
  have reflected_copied_inner_source_restart :
      ∀ᵐ ω ∂P, ∀ a : TwoSidedPath, ∀ T : ℝ≥0,
        (∫⁻ x in {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-T)},
          ENNReal.ofReal (‖x‖ ^ (-(γ * α))) *
            ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂N ω) =
          ENNReal.ofReal (Real.exp (γ * (a T - (Q γ - α) * T))) *
            ∫⁻ u, (if 0 < u then ENNReal.ofReal (Real.exp
              (γ * (brownianShiftPath T (radialPositiveHalf a) (Real.toNNReal u) -
                (Q γ - α) * u))) else 0)
              ∂(lateralProjectedGMC γ ((originRadialPath Xc) ω) (M ω)).map (· - (T : ℝ)) := by
    filter_upwards [reflected_removed_carrier_projection P γ (originRadialPath Xc) M N heq] with ω hω a T
    rw [reflected_copied_inner_radial_polar γ α a _ hω.1 T, hω.2]
    exact reflected_inner_polar_restart γ _ a _ T
  have hn := norm_pos_iff.mpr hz
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (originRadialPath_eval_ae hcont),
    measurePreserving_snd.quasiMeasurePreserving.ae
      (reflected_copied_inner_source_restart)] with ω hev hi
  rw [hi,← mul_assoc,← ENNReal.ofReal_mul (Real.rpow_nonneg hn.le _)]
  rw [hev,Real.rpow_def_of_pos hn,← Real.exp_add]
  unfold reflected_radial_scale
  rw [hcoord]
  congr 1
  ring

/-! Exact joint law of the radial inner mass and the retained source mass. -/

theorem reflected_source_copied_radial_joint_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (N : Ω → Measure ℂ) (hN : Measurable N) (hi : IndepFun (originRadialPath Xc) N P)
    (heq : N =ᵐ[P] (fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))))
    (hfin : ∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤)
    (α₁ α₂ α₃ ξ h : ℝ) (hα₁ : α₁ < Q γ)
    (B : Ω → BrownianPath × BrownianPath)
    (hL : IsLateralGMCOf P γ (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)))
    (hData : IsReflectionData P γ α₁ B (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)))
    (Qν : Measure BrownianPath) (hQν : IsNegativeConditionedBrownianLaw (Q γ-α₁) Qν)
    (z : ℂ) (hz0 : z ≠ 0) (T : ℝ≥0) (hcoord : T = -Real.log ‖z‖+h)
    (hr : 0 < ‖z‖^(1-ξ)) (hz : ‖z‖ < ‖z‖^(1-ξ))
    (hT : Real.exp (-T) ≤ ‖z‖^(1-ξ)) :
    let Y := fun ω => (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ,
      reflected_radial_scale γ (Q γ-α₁) h Xc z ω)
    let F := fun p => (p.1.1,ENNReal.ofReal p.1.2*p.2)
    (P.prod P).map (fun ω : Ω × Ω =>
      (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω.1) z ξ,
        ENNReal.ofReal (‖z‖^(γ^2/2))*(∫⁻ x in {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-(T : ℝ))},
          ENNReal.ofReal (‖x‖^(-(γ*α₁)))*
            ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc ω.1) x) ∂N ω.2))) =
      ((P.map Y).prod (((brownianMaximumReferenceLaw (Q γ-α₁)).prod P).map
        (fun q => ENNReal.ofReal (Real.exp (γ*q.1))*twoSidedReflectionCutMass γ q.1 B
          (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) q.2))).map F := by
  /- The actual retained source mass and restart scale carry the independent Williams inner
law after translation of the inner lateral copy. All source Brownian/past independences are
proved from the given field, chaos and removed carrier. -/
  have reflected_source_copied_williams_joint_law :
      let A := originRadialPath Xc
        let Z := fun ω => lateralProjectedGMC γ (A ω) (M ω)
        let D := fun ω => brownianShiftPath T (radialPositiveHalf (A ω))
        let Y := fun ω => (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ,
          reflected_radial_scale γ (Q γ-α₁) h Xc z ω)
        (P.prod P).map (fun v => (Y v.1,∫⁻ t,
          (if 0 < t then ENNReal.ofReal (Real.exp (γ*(D v.1 (Real.toNNReal t)-(Q γ-α₁)*t))) else 0)
            ∂(Z v.2).map (·-(T : ℝ)))) =
        (P.map Y).prod (((brownianMaximumReferenceLaw (Q γ-α₁)).prod P).map
          (fun q => ENNReal.ofReal (Real.exp (γ*q.1))*twoSidedReflectionCutMass γ q.1 B Z q.2)) := by
    let _ : IsProbabilityMeasure P := hX.1
    let A := originRadialPath Xc
    let Z := fun ω => lateralProjectedGMC γ (A ω) (M ω)
    let D := fun ω => brownianShiftPath T (radialPositiveHalf (A ω))
    let Y := fun ω => (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ,
      reflected_radial_scale γ (Q γ-α₁) h Xc z ω)
    have hA := originRadialPath_aemeasurable P X Xc hc hcont
    have hs : Measurable (fun a => brownianShiftPath T (radialPositiveHalf a)) :=
      continuous_brownianShiftPath.measurable.comp (measurable_const.prodMk continuous_radialPositiveHalf.measurable)
    have hB₀ := (originRadialPath_isBrownian P X Xc hX hc hcont).1
    have hYm : AEMeasurable Y P := by
      exact ((reflected_outerMass_measure_measurable γ α₁ α₂ α₃ ξ z).comp_aemeasurable
        (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ₂ M hM)).prodMk ((((hc.2.1 0 (-Real.log ‖z‖+h)).aemeasurable.const_mul γ).sub aemeasurable_const).sub aemeasurable_const |>.exp)
    have hh := reflected_copied_translated_williams_joint_law P D (hs.comp_aemeasurable hA) (by
      rw [show P.map D = P.map (fun ω => radialPositiveHalf (A ω)) from (reflected_restarted_radial_path_law P A hA hB₀ T)]
      exact radialPositiveHalf_map_isBrownian P A hA hB₀) γ Z hL ((lateralProjectedGMC_indep P X Xc hX hc hm hcont γ hγ hγ₂ M hM).comp₀ hA
      hL.2.2.2.1 hs.aemeasurable measurable_id.aemeasurable)
      Y hYm (reflected_source_outer_past_indep P X hX Xc hc hcont γ hγ hγ₂ M hM
        N hN hi heq hfin α₁ α₂ α₃ (Q γ-α₁) ξ h z T hcoord hr hz hT).symm (Q γ-α₁) (sub_pos.mpr hα₁) Qν hQν T
    rw [williams_source_input_law P γ α₁ hα₁ B Z hData Qν hQν] at hh
    exact hh
  let _ : IsProbabilityMeasure P := hX.1
  let A := originRadialPath Xc
  let Z := fun ω => lateralProjectedGMC γ (A ω) (M ω)
  let D := fun ω => brownianShiftPath T (radialPositiveHalf (A ω))
  let Y := fun ω => (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ,
    reflected_radial_scale γ (Q γ-α₁) h Xc z ω)
  let I := fun ω : Ω × Ω => ∫⁻ t,
    (if 0 < t then ENNReal.ofReal (Real.exp (γ*(D ω.1 (Real.toNNReal t)-(Q γ-α₁)*t))) else 0)
      ∂(Z ω.2).map (fun s => s-(T : ℝ))
  let F := fun p : (ℝ≥0∞ × ℝ) × ℝ≥0∞ => (p.1.1,ENNReal.ofReal p.1.2*p.2)
  have hF : Measurable F := (measurable_fst.comp measurable_fst).prodMk
    (((measurable_snd.comp measurable_fst).ennreal_ofReal).mul measurable_snd)
  have hI := reflected_translated_polar_aemeasurable
    P D ((continuous_brownianShiftPath.measurable.comp
      (measurable_const.prodMk continuous_radialPositiveHalf.measurable)).comp_aemeasurable (originRadialPath_aemeasurable P X Xc hc hcont)) Z hL.2.2.2.1 hL.2.2.2.2.1 γ (Q γ-α₁) T
  have ho := (reflected_outerMass_measure_measurable γ α₁ α₂ α₃ ξ z).comp_aemeasurable
    (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ₂ M hM)
  have ht := (hc.2.1 0 (-Real.log ‖z‖+h)).aemeasurable
  have hb : AEMeasurable (reflected_radial_scale γ (Q γ-α₁) h Xc z) P :=
    ((ht.const_mul γ).sub aemeasurable_const).sub aemeasurable_const |>.exp
  have hpack := ((ho.prodMk hb).comp_quasiMeasurePreserving
    measurePreserving_fst.quasiMeasurePreserving).prodMk hI
  change AEMeasurable (fun ω => (Y ω.1,I ω)) _ at hpack
  have hp : (fun ω : Ω × Ω =>
      (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω.1) z ξ,
        ENNReal.ofReal (‖z‖^(γ^2/2))*(∫⁻ x in {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-T)},
          ENNReal.ofReal (‖x‖^(-(γ*α₁)))*
            ENNReal.ofReal (reflected_global_reinsertionWeight γ (A ω.1) x) ∂N ω.2))) =ᵐ[P.prod P]
      F ∘ (fun ω => (Y ω.1,I ω)) := by
    filter_upwards [(reflected_source_copied_radial_restart P Xc hcont γ α₁ h M N heq z hz0 T hcoord)] with ω hω
    exact Prod.ext rfl hω
  rw [Measure.map_congr hp,← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hpack]
  exact congrArg (fun μ => μ.map F) (reflected_source_copied_williams_joint_law)

/-! Exact regrouping of the literal reinserted inner and exterior masses. -/

theorem reflected_copied_reinserted_regions_regroup
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Ω → TwoSidedPath) (N : Ω → Measure ℂ)
    (hA : AEMeasurable A P) (hN : Measurable N) (hi : IndepFun A N P)
    (hfin : ∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤)
    (γ : ℝ) (U V : Set ℂ) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hU0 : U ⊆ ({0})ᶜ) (hV0 : V ⊆ ({0})ᶜ)
    (K : ℂ → ℝ≥0∞) (hK : Measurable K)
    (F : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞) (hF : Measurable F) :
    let J := fun W a ω =>
      ∫⁻ x in W, K x*ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂N ω
    (∫⁻ p : TwoSidedPath × (Ω × Ω), F (J U p.1 p.2.1,J V p.1 p.2.2)
      ∂(P.map A).prod (P.prod P)) =
    ∫⁻ ω : Ω × Ω, F (J U (A ω.1) ω.2,J V (A ω.1) ω.1) ∂P.prod P := by
  let CU := reflectedReinsertedRegionMassCode γ U K
  let CV := reflectedReinsertedRegionMassCode γ V K
  let G : TwoSidedPath × (Measure ℂ × Measure ℂ) → ℝ≥0∞ :=
    fun p => F (CU (p.1,p.2.1),CV (p.1,p.2.2))
  have he := reflected_copied_carrier_regroup P A N hA hN hi G (hF.comp
    (((reflected_reinsertedRegionMassCode_measurable γ U hU K hK).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    ((reflected_reinsertedRegionMassCode_measurable γ V hV K hK).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))))
  dsimp only [G,CU,CV] at he
  simp_rw [reflected_reinsertedRegionMassCode_eq γ U hU hU0 K _ _ (hfin _),
    reflected_reinsertedRegionMassCode_eq γ V hV hV0 K _ _ (hfin _)] at he
  exact he

theorem reflected_copied_region_mass_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Ω → TwoSidedPath) (N : Ω → Measure ℂ) (hA : AEMeasurable A P) (hN : Measurable N)
    (hfin : ∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤)
    (γ : ℝ) (U : Set ℂ) (hU : MeasurableSet U) (hU0 : U ⊆ ({0})ᶜ)
    (K : ℂ → ℝ≥0∞) (hK : Measurable K) :
    AEMeasurable (fun ω : Ω × Ω => ∫⁻ x in U,
      K x*ENNReal.ofReal (reflected_global_reinsertionWeight γ (A ω.1) x) ∂N ω.2) (P.prod P) := by
  apply ((reflected_reinsertedRegionMassCode_measurable γ U hU K hK).comp_aemeasurable
    ((hA.comp_quasiMeasurePreserving (measurePreserving_fst (μ := P) (ν := P)).quasiMeasurePreserving).prodMk
      (hN.aemeasurable.comp_quasiMeasurePreserving (measurePreserving_snd (μ := P) (ν := P)).quasiMeasurePreserving))).congr
  exact Filter.Eventually.of_forall fun ω =>
    reflected_reinsertedRegionMassCode_eq γ U hU hU0 K _ _ (hfin _)

/-! # The actual supplied reflection mass has the moments needed for Pareto integration -/

/-- Every strict subcritical order of the actual supplied reflection mass is finite. -/
theorem reflected_reflection_mass_moment_lt_top
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ α q : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hα : α < Q γ) (hData : IsReflectionData P γ α B Z) (hq : q < 4 / γ ^ 2) :
    (∫⁻ ω, twoSidedReflectionMass γ B Z ω ^ q ∂P) < ⊤ := by
  obtain ⟨C, hC, hb⟩ := DOZZ.twoSidedReflectionMass_moment_range P
    {γ} {Q γ - α} {q} isCompact_singleton isCompact_singleton isCompact_singleton
    (fun _ => B) (fun _ => Z) (by
      intro g hg ν hν
      subst g
      subst ν
      exact hData)
    (by grind)
    (by grind)
  exact (hb γ (mem_singleton _) _ (mem_singleton _) q (mem_singleton _)).trans_lt hC

/-- The first moment required by the explicit Pareto remainder is finite for every gamma in (0,2). -/
theorem reflected_reflection_mass_first_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ α : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hα : α < Q γ) (hData : IsReflectionData P γ α B Z) :
    (∫⁻ ω, twoSidedReflectionMass γ B Z ω ∂P) < ⊤ := by
  simpa only [ENNReal.rpow_one] using
    reflected_reflection_mass_moment_lt_top P γ α 1 B Z hα hData (by
      rw [lt_div_iff₀ (sq_pos_of_pos hγ)]
      nlinarith only [hγ, hγ₂])

/-- The actual reflection mass is positive and finite on one full-measure event. -/
theorem reflected_reflection_mass_positive_finite_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ α : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hα : α < Q γ) (hData : IsReflectionData P γ α B Z) :
    ∀ᵐ ω ∂P, 0 < twoSidedReflectionMass γ B Z ω ∧ twoSidedReflectionMass γ B Z ω < ⊤ := by
  have hB := conditionedPair_aemeasurable P B (Q γ - α) hData.1
  have hp := twoSidedReflectionMass_pos_ae_of_negative_moment P γ (-1) B Z hB hData.2.1
    (by norm_num) (reflected_reflection_mass_moment_lt_top P γ α (-1) B Z hα hData (lt_trans (by norm_num : (-1 : ℝ) < 0) (by positivity)))
  have hf := twoSidedReflectionMass_finite_ae_of_positive_moment P γ 1 B Z hB hData.2.1
    zero_lt_one (by simpa using reflected_reflection_mass_first_moment P γ α B Z hγ hγ₂ hα hData)
  filter_upwards [hp, hf] with ω hp hf using ⟨hp, hf⟩

/-! Signed real expectations of the actual supplied reflection mass. -/

/-- Every required real reflection moment is integrable and is exactly the extended-real
moment converted to real. -/
theorem reflected_reflection_real_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ α q : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hα : α < Q γ) (hData : IsReflectionData P γ α B Z) (hq : q < 4/γ^2) :
    Integrable (fun ω => (twoSidedReflectionMass γ B Z ω).toReal ^q) P ∧
    (∫ ω, (twoSidedReflectionMass γ B Z ω).toReal ^q ∂P) =
      (∫⁻ ω, twoSidedReflectionMass γ B Z ω ^q ∂P).toReal := by
  have hm := twoSidedReflectionMass_aemeasurable_of_lateral P γ B Z
    (conditionedPair_aemeasurable P B (Q γ-α) hData.1) hData.2.1
  have hf := reflected_reflection_mass_moment_lt_top P γ α q B Z hα hData hq
  constructor
  · simpa only [ENNReal.toReal_rpow] using
      integrable_toReal_of_lintegral_ne_top (hm.pow_const q) hf.ne
  · simpa only [ENNReal.toReal_rpow] using
      integral_toReal (hm.pow_const q) (ae_lt_top' (hm.pow_const q) hf.ne)

/-! Signed real expectations of the actual supplied reflection mass. -/

/-- Nonnegative-order moments of the retained cut are integrable, including when the cut
mass vanishes, and equal their extended-real expectations. -/
theorem reflected_reflection_cut_real_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ α H q : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hα : α < Q γ) (hData : IsReflectionData P γ α B Z)
    (hq0 : 0 ≤ q) (hq : q < 4/γ^2) :
    Integrable (fun ω => (twoSidedReflectionCutMass γ H B Z ω).toReal ^q) P ∧
    (∫ ω, (twoSidedReflectionCutMass γ H B Z ω).toReal ^q ∂P) =
      (∫⁻ ω, twoSidedReflectionCutMass γ H B Z ω ^q ∂P).toReal := by
  have hm := twoSidedReflectionCutMass_aemeasurable P γ H B Z
    (conditionedPair_aemeasurable P B (Q γ-α) hData.1)
    hData.2.1.2.2.2.1 hData.2.1.2.2.2.2.1
  have hf :=
    lt_of_le_of_lt (lintegral_mono fun ω => ENNReal.rpow_le_rpow
      (twoSidedReflectionCutMass_le_mass γ H B Z ω) hq0)
      (reflected_reflection_mass_moment_lt_top P γ α q B Z hα hData hq)
  constructor
  · simpa only [ENNReal.toReal_rpow] using
      integrable_toReal_of_lintegral_ne_top (hm.pow_const q) hf.ne
  · simpa only [ENNReal.toReal_rpow] using
      integral_toReal (hm.pow_const q) (ae_lt_top' (hm.pow_const q) hf.ne)

/-! Measurability and signed cut comparisons for the actual reflection witness. -/

/-- All maximum-dependent real cut data needed by the signed expectation squeeze are provided
by the actual supplied reflection witness and its moment theorem. -/
theorem reflected_williams_real_cut_data
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (γ α : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (hα : α < Q γ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hData : IsReflectionData P γ α B Z)
    (B₀ : Measure BrownianPath) [SFinite B₀] (hB₀ : IsBrownianReal (fun t p => p t) B₀)
    (H : ℝ≥0) (hH : 0 < H) :
    let J := fun v => (twoSidedReflectionMass γ B Z v.2).toReal
    let K := fun v => (twoSidedReflectionCutMass γ H B Z v.2).toReal
    let j := fun v : ℝ × Ω => (twoSidedReflectionCutMass γ v.1 B Z v.2).toReal
    AEMeasurable J (μ.prod P) ∧ AEMeasurable K (μ.prod P) ∧ AEMeasurable j (μ.prod P) ∧
    Integrable J (μ.prod P) ∧
    (∀ᵐ v : ℝ × Ω ∂μ.prod P, 0 ≤ j v ∧ j v ≤ J v ∧ 0 ≤ K v ∧ K v ≤ J v ∧
      ((H : ℝ) < v.1 → K v ≤ j v)) := by
  let _ : IsProbabilityMeasure P := hData.2.1.2.2.1
  let ν := Q γ-α
  have hBm := conditionedPair_aemeasurable P B ν hData.1
  have hZm := hData.2.1.2.2.2.1
  have hfin := hData.2.1.2.2.2.2.1
  have hcode := (measurable_williamsCutMassCode γ).comp_aemeasurable
    (measurable_fst.aemeasurable.prodMk ((hBm.prodMk hZm).comp_quasiMeasurePreserving
      (measurePreserving_snd (μ := μ) (ν := P)).quasiMeasurePreserving))
  have hfinp := (measurePreserving_snd (μ := μ) (ν := P)).quasiMeasurePreserving.ae hfin
  refine ⟨(twoSidedReflectionMass_aemeasurable_of_lateral P γ B Z hBm hData.2.1).ennreal_toReal.comp_quasiMeasurePreserving
    (measurePreserving_snd (μ := μ) (ν := P)).quasiMeasurePreserving,(twoSidedReflectionCutMass_aemeasurable P γ H B Z hBm hZm hfin).ennreal_toReal.comp_quasiMeasurePreserving
    (measurePreserving_snd (μ := μ) (ν := P)).quasiMeasurePreserving,(hcode.congr (by
    filter_upwards [hfinp] with v hv
    exact williamsCutMassCode_eq γ _ _ _ hv)).ennreal_toReal,(by simpa using (integrable_const 1).mul_prod (reflected_reflection_real_moment P γ α 1 B Z hα hData (by
    rw [lt_div_iff₀ (sq_pos_of_pos hγ)]
    nlinarith only [hγ,hγ₂])).1), ?_⟩
  filter_upwards [(reflected_random_reflection_cut_squeeze_ae P μ γ ν B Z hData.1 B₀ hB₀
    (sub_pos.mpr hα) H hH),((measurePreserving_snd (μ := μ) (ν := P)).quasiMeasurePreserving.ae
    (reflected_reflection_mass_positive_finite_ae P γ α B Z hγ hγ₂ hα hData))] with v hv ht
  have hjJ := twoSidedReflectionCutMass_le_mass γ v.1 B Z v.2
  refine ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono ht.2.ne hjJ,
    ENNReal.toReal_nonneg,ENNReal.toReal_mono ht.2.ne (twoSidedReflectionCutMass_le_mass γ H B Z _), ?_⟩
  intro hm
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ht.2.ne hjJ) (hv hm.le).1

/-! The copied separated moment retains the literal source outer mass. -/

theorem reflected_copied_separatedMoment_source
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (N : Ω → Measure ℂ) (hN : Measurable N) (hi : IndepFun (originRadialPath Xc) N P)
    (heq : N =ᵐ[P] (fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))))
    (hfin : ∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤)
    (α₁ α₂ α₃ ξ s q : ℝ) (z : ℂ)
    (hr : 0 < ‖z‖^(1-ξ)) (hz : ‖z‖ < ‖z‖^(1-ξ)) :
    reflected_copied_separatedMoment P Xc N γ α₁ α₂ α₃ z s (‖z‖^(1-ξ)) q =
      ∫⁻ ω : Ω × Ω, ((∫⁻ x in reflected_innerRegion s,
        ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)*
          ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc ω.1) x) ∂N ω.2)+
        gammaHalfOuterMass γ α₁ α₂ α₃ (M ω.1) z ξ)^(-q) ∂P.prod P := by
  let _ : IsProbabilityMeasure P := hX.1
  let U := reflected_innerRegion s
  let V := reflected_outerRegion (‖z‖^(1-ξ))
  let K := fun x => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)
  have hU : MeasurableSet U := (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)
  have hV : MeasurableSet V := (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_insert.mpr (measurableSet_singleton 1)).compl
  have hV0 : V ⊆ ({0})ᶜ := by
    intro x hx
    simpa only [mem_compl_iff,mem_singleton_iff] using norm_pos_iff.mp (hr.trans hx.1)
  have hK := (reflected_gammaHalfKernel_measurable γ α₁ α₂ α₃ z).ennreal_ofReal
  have hF : Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ => (p.1+p.2)^(-q)) := by fun_prop
  have he := reflected_copied_reinserted_regions_regroup P (originRadialPath Xc) N
    (originRadialPath_aemeasurable P X Xc hc hcont) hN hi hfin γ U V hU hV (by
      intro x hx
      simpa only [mem_compl_iff,mem_singleton_iff] using norm_pos_iff.mp hx.1) hV0 K hK _ hF
  change reflected_copied_separatedMoment P Xc N γ α₁ α₂ α₃ z s _ q = _ at he
  rw [he]
  apply lintegral_congr_ae
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae heq,
    measurePreserving_fst.quasiMeasurePreserving.ae
      (reflected_source_outerMass_eq_comparison_region P X hX γ hγ hγ₂ M hM α₁ α₂ α₃ ξ z hz)] with ω hn ho
  rw [hn,reflected_reinserted_region_eq γ _ _ V hV hV0 K hK,ho]
  rfl

/-! The signed Pareto estimate on the supplied field, chaos and reflection data. -/

/-- All random moment and measurability hypotheses of the Pareto product estimate are proved
from the supplied field/chaos and reflection data. Its two scalar factors are the actual leading
charge-shift moment and first-order freezing moment. -/
theorem reflected_source_pareto_increment_error
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (α₁ α₂ α₃ ξ h p : ℝ) (hα₁ : α₁ < Q γ) (hreflect : Q γ-α₁ < γ/2)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hh : 0 ≤ h) (hp : 0 < p)
    (hξ : 0 < ξ) (hξ1 : ξ < 1)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hData : IsReflectionData P γ α₁ B Z)
    (z : ℂ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz : ‖z‖ ≤ 1) :
    let ν := Q γ-α₁
    let a := 2*ν/γ
    let A := fun ω => (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
    let b := reflected_radial_scale γ ν h Xc z
    let S := fun ω => (twoSidedReflectionMass γ B Z ω).toReal
    let E := fun v => ∫ w,
      ((A v.1+b v.1*S v.2*w)^(-p)-A v.1^(-p)) ∂paretoMeasure 1 a
    let L := (∫⁻ ω, ENNReal.ofReal (b ω^a)*
      gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+a)) ∂P).toReal
    let F := (∫⁻ ω, ENNReal.ofReal (b ω)*
      gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+1)) ∂P).toReal
    Integrable E (P.prod P) ∧
      |(∫ v, E v ∂P.prod P)-(a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)*
        L*(∫⁻ ω, twoSidedReflectionMass γ B Z ω ^a ∂P).toReal| ≤
      (a*p/(1-a))*F*(∫⁻ ω, twoSidedReflectionMass γ B Z ω ∂P).toReal := by
  let _ : IsProbabilityMeasure P := hX.1
  let ν := Q γ-α₁
  let a := 2*ν/γ
  let A := fun ω => (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
  let b := reflected_radial_scale γ ν h Xc z
  let S := fun ω => (twoSidedReflectionMass γ B Z ω).toReal
  have hν : 0 < ν := sub_pos.mpr hα₁
  have ha : 0 < a := div_pos (mul_pos (by norm_num) hν) hγ
  have ha1 : a < 1 := by
    rw [div_lt_one hγ]
    linarith only [hreflect]
  have h4 : 1 < 4/γ^2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hγ)]
    nlinarith only [hγ,hγ₂]
  have hS1 := reflected_reflection_real_moment P γ α₁ 1 B Z hα₁ hData h4
  have hSa := reflected_reflection_real_moment P γ α₁ a B Z hα₁ hData (ha1.trans h4)
  have hbm : AEMeasurable b P := by
    exact (((hc.2.1 0 (-Real.log ‖z‖+h)).aemeasurable.const_mul γ).sub aemeasurable_const).sub aemeasurable_const |>.exp
  have hbp (ω : Ω) : 0 < b ω := by
    exact Real.exp_pos _
  obtain ⟨hAp,hF0,hF1⟩ := reflected_source_pareto_weights_integrable P X hX γ hγ hγ₂ M hM
    Xc hc ν h p α₁ α₂ α₃ ξ hν hh hp hξ hξ1 hα₁ hα₂ hα₃ z hz0 hz1 hz
  have hhpareto := reflected_pareto_product_increment_error P P p a hp ha ha1 A b S
    hAp (ae_of_all P hbp) ((reflected_reflection_mass_positive_finite_ae P γ α₁ B Z hγ hγ₂ hα₁ hData).mono
      fun ω hω => ENNReal.toReal_pos hω.1.ne' hω.2.ne) hF0 hF1 hSa.1 (by simpa using hS1.1)
    ((reflected_outerMass_measure_measurable γ α₁ α₂ α₃ ξ z).comp_aemeasurable
      (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ₂ M hM)).ennreal_toReal hbm (twoSidedReflectionMass_aemeasurable_of_lateral P γ B Z
      (conditionedPair_aemeasurable P B ν hData.1) hData.2.1).ennreal_toReal
  conv at hhpareto => rhs; lhs; rhs; rhs; lhs; rhs; equals (∫⁻ ω, ENNReal.ofReal (b ω^a)*
    gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+a)) ∂P).toReal =>
    rw [integral_congr_ae (hAp.mono fun ω hω =>
      (reflected_pareto_parameter_weights p a (A ω) (b ω) hω (hbp ω).le).1)]
    simpa only [show -(p+a) = -p-a by ring] using (reflected_radial_scale_real_expectation P X hX γ hγ hγ₂ M hM Xc hc
      ν h a α₁ α₂ α₃ ξ _ hh hξ hξ1 (add_pos hp ha).le z hz0 hz).2
  conv at hhpareto => rhs; rhs; lhs; rhs; equals (∫⁻ ω, ENNReal.ofReal (b ω)*
    gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+1)) ∂P).toReal =>
    rw [integral_congr_ae (hAp.mono fun ω hω =>
      (reflected_pareto_parameter_weights p a (A ω) (b ω) hω (hbp ω).le).2)]
    simpa only [Real.rpow_one,show -(p+1) = -p-1 by ring] using (reflected_radial_scale_real_expectation P X hX γ hγ hγ₂ M hM Xc hc
      ν h 1 α₁ α₂ α₃ ξ (p+1) hh hξ hξ1 (by linarith) z hz0 hz).2
  rw [hSa.2] at hhpareto
  convert hhpareto using 3
  symm
  simpa using hS1.2

/-! The full independent-maximum source observable has its normalized Pareto limit. -/

/-- The actual independent Pareto maximum, full reflection mass, retained source mass and
radial restart scale give the required leading coefficient for each fixed radial buffer. -/
theorem reflected_source_pareto_increment_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (α₁ α₂ α₃ ξ h : ℝ) (hα₁ : α₁ < Q γ) (hreflect : Q γ-α₁ < γ/2)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hh : 0 ≤ h)
    (hs : 2*Q γ+γ/2 < α₁+α₂+α₃) (hξ : 0 < ξ) (hξ1 : ξ < 1)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hData : IsReflectionData P γ α₁ B Z) :
    let ν := Q γ-α₁
    let a := 2*ν/γ
    let p := (α₁+α₂+α₃-γ/2-2*Q γ)/γ
    let D := fun z : ℂ => ∫ v : Ω × Ω, (∫ w,
      (((gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
        reflected_radial_scale γ ν h Xc z v.1*(twoSidedReflectionMass γ B Z v.2).toReal*w)^(-p)-
        (gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal ^(-p)) ∂paretoMeasure 1 a) ∂P.prod P
    Tendsto (fun z => D z/‖z‖^(γ*ν)) (𝓝[≠] 0)
      (𝓝 ((a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)*
        (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-γ/2) α₂ α₃ ^(-(p+a)) ∂P).toReal*
        (∫⁻ ω, twoSidedReflectionMass γ B Z ω ^a ∂P).toReal)) := by
  let ν := Q γ-α₁
  let a := 2*ν/γ
  let p := (α₁+α₂+α₃-γ/2-2*Q γ)/γ
  let κ := γ*ν
  let c := a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p
  let C := a*p/(1-a)
  let S := (∫⁻ ω, twoSidedReflectionMass γ B Z ω ^a ∂P).toReal
  let J := (∫⁻ ω, twoSidedReflectionMass γ B Z ω ∂P).toReal
  let L := fun z => (∫⁻ ω, ENNReal.ofReal
    (reflected_radial_scale γ ν h Xc z ω^a)*
      gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+a)) ∂P).toReal
  let F := fun z => (∫⁻ ω, ENNReal.ofReal (reflected_radial_scale γ ν h Xc z ω)*
    gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+1)) ∂P).toReal
  let D := fun z : ℂ => ∫ v : Ω × Ω, (∫ w,
    (((gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
      reflected_radial_scale γ ν h Xc z v.1*(twoSidedReflectionMass γ B Z v.2).toReal*w)^(-p)-
      (gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal ^(-p)) ∂paretoMeasure 1 a) ∂P.prod P
  have hν := sub_pos.mpr hα₁
  have ha : 0 < a := div_pos (mul_pos (by norm_num) hν) hγ
  have hp : 0 < p := div_pos (by linarith) hγ
  have hshift : α₁+2*ν-γ/2 < Q γ := by linarith only [hreflect]
  have hcharge : α₁+2*ν-γ/2 = 2*Q γ-α₁-γ/2 := by ring
  let Λ := (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-γ/2) α₂ α₃ ^(-(p+a)) ∂P).toReal
  have hL : Tendsto (fun z => L z/‖z‖^κ) (𝓝[≠] 0) (𝓝 Λ) := by
    simpa only [L,κ,a,hcharge,Λ] using reflected_leading_radial_moment_toReal_tendsto
      P X hX γ hγ hγ₂ M hM Xc hc ν α₁ α₂ α₃ ξ _ h hh hξ hξ1
        (add_pos hp ha).le hshift hα₂ hα₃
  have hF : Tendsto (fun z => F z/‖z‖^κ) (𝓝[≠] 0) (𝓝 0) := by
    have ht := (isComplexLittleOAtZero_ofReal_iff (γ*(Q γ-α₁)) _).mp
      (reflected_first_order_radial_error_littleO P X hX γ hγ hγ₂ M hM Xc hc
        α₁ α₂ α₃ ξ h hh hξ hξ1 hα₁ hreflect hs)
    exact ht
  have hsmall : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 ∧ z ≠ 1 ∧ ‖z‖ ≤ 1 := by
    have hn : Tendsto (‖·‖) (𝓝[≠] (0 : ℂ)) (𝓝 ‖(0 : ℂ)‖) :=
      (continuous_norm.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hn.eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))]
      with z hz hzn
    have hz1 : z ≠ 1 := by intro he; simp [he] at hzn
    exact ⟨hz,hz1,hzn.le⟩
  have hbound : ∀ᶠ z : ℂ in 𝓝[≠] 0, |D z-c*L z*S| ≤ C*F z*J := by
    filter_upwards [hsmall] with z hz
    exact (reflected_source_pareto_increment_error P X hX γ hγ hγ₂ M hM Xc hc
      α₁ α₂ α₃ ξ h p hα₁ hreflect hα₂ hα₃ hh hp hξ hξ1 B Z hData z hz.1 hz.2.1 hz.2.2).2
  have herr : Tendsto (fun z => (D z-c*L z*S)/‖z‖^κ) (𝓝[≠] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Filter.Eventually.of_forall fun z => norm_nonneg _) ?_ (by simpa using hF.const_mul (C*J))
    filter_upwards [hbound] with z hz
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
    convert div_le_div_of_nonneg_right hz (Real.rpow_nonneg (norm_nonneg z) κ) using 1; ring
  change Tendsto (fun z => D z / ‖z‖^κ) (𝓝[≠] 0) (𝓝 (c*Λ*S))
  have he : (fun z => (D z-c*L z*S)/‖z‖^κ+c*(L z/‖z‖^κ)*S) =
      (fun z => D z/‖z‖^κ) := by funext z; ring
  simpa [Pi.add_apply, zero_add, he] using herr.add ((hL.const_mul c).mul_const S)

/-! The signed Pareto estimate on the supplied field, chaos and reflection data. -/

/-- All random moment and measurability hypotheses of the Pareto product estimate are proved
from the supplied field/chaos and reflection data. Its two scalar factors are the actual leading
charge-shift moment and first-order freezing moment. -/
theorem reflected_source_pareto_cut_increment_error
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (α₁ α₂ α₃ ξ h p H : ℝ) (hα₁ : α₁ < Q γ) (hreflect : Q γ-α₁ < γ/2)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hh : 0 ≤ h) (hp : 0 < p)
    (hξ : 0 < ξ) (hξ1 : ξ < 1)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hData : IsReflectionData P γ α₁ B Z)
    (z : ℂ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz : ‖z‖ ≤ 1) :
    let ν := Q γ-α₁
    let a := 2*ν/γ
    let A := fun ω => (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
    let b := reflected_radial_scale γ ν h Xc z
    let S := fun ω => (twoSidedReflectionCutMass γ H B Z ω).toReal
    let E := fun v => ∫ w,
      ((A v.1+b v.1*S v.2*w)^(-p)-A v.1^(-p)) ∂paretoMeasure 1 a
    let L := (∫⁻ ω, ENNReal.ofReal (b ω^a)*
      gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+a)) ∂P).toReal
    let F := (∫⁻ ω, ENNReal.ofReal (b ω)*
      gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+1)) ∂P).toReal
    Integrable E (P.prod P) ∧
      |(∫ v, E v ∂P.prod P)-(a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)*
        L*(∫⁻ ω, twoSidedReflectionCutMass γ H B Z ω ^a ∂P).toReal| ≤
      (a*p/(1-a))*F*(∫⁻ ω, twoSidedReflectionCutMass γ H B Z ω ∂P).toReal := by
  let _ : IsProbabilityMeasure P := hX.1
  let ν := Q γ-α₁
  let a := 2*ν/γ
  let A := fun ω => (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
  let b := reflected_radial_scale γ ν h Xc z
  let S := fun ω => (twoSidedReflectionCutMass γ H B Z ω).toReal
  have hν : 0 < ν := sub_pos.mpr hα₁
  have ha : 0 < a := div_pos (mul_pos (by norm_num) hν) hγ
  have ha1 : a < 1 := by
    rw [div_lt_one hγ]
    linarith only [hreflect]
  have h4 : 1 < 4/γ^2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hγ)]
    nlinarith only [hγ,hγ₂]
  have hS1 := reflected_reflection_cut_real_moment P γ α₁ H 1 B Z hα₁ hData zero_le_one h4
  have hSa := reflected_reflection_cut_real_moment P γ α₁ H a B Z hα₁ hData ha.le (ha1.trans h4)
  have hbm : AEMeasurable b P := by
    exact (((hc.2.1 0 (-Real.log ‖z‖+h)).aemeasurable.const_mul γ).sub aemeasurable_const).sub aemeasurable_const |>.exp
  have hbp (ω : Ω) : 0 < b ω := by
    exact Real.exp_pos _
  obtain ⟨hAp,hF0,hF1⟩ := reflected_source_pareto_weights_integrable P X hX γ hγ hγ₂ M hM
    Xc hc ν h p α₁ α₂ α₃ ξ hν hh hp hξ hξ1 hα₁ hα₂ hα₃ z hz0 hz1 hz
  have hhpareto := reflected_pareto_product_increment_error_nonneg P P p a hp ha ha1 A b S
    hAp (ae_of_all P hbp) (ae_of_all P fun _ => ENNReal.toReal_nonneg) hF0 hF1 hSa.1 (by simpa using hS1.1)
    ((reflected_outerMass_measure_measurable γ α₁ α₂ α₃ ξ z).comp_aemeasurable
      (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ₂ M hM)).ennreal_toReal hbm (twoSidedReflectionCutMass_aemeasurable P γ H B Z
      (conditionedPair_aemeasurable P B ν hData.1)
      hData.2.1.2.2.2.1 hData.2.1.2.2.2.2.1).ennreal_toReal
  conv at hhpareto => rhs; lhs; rhs; rhs; lhs; rhs; equals (∫⁻ ω, ENNReal.ofReal (b ω^a)*
    gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+a)) ∂P).toReal =>
    rw [integral_congr_ae (hAp.mono fun ω hω =>
      (reflected_pareto_parameter_weights p a (A ω) (b ω) hω (hbp ω).le).1)]
    simpa only [show -(p+a) = -p-a by ring] using (reflected_radial_scale_real_expectation P X hX γ hγ hγ₂ M hM Xc hc
      ν h a α₁ α₂ α₃ ξ _ hh hξ hξ1 (add_pos hp ha).le z hz0 hz).2
  conv at hhpareto => rhs; rhs; lhs; rhs; equals (∫⁻ ω, ENNReal.ofReal (b ω)*
    gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+1)) ∂P).toReal =>
    rw [integral_congr_ae (hAp.mono fun ω hω =>
      (reflected_pareto_parameter_weights p a (A ω) (b ω) hω (hbp ω).le).2)]
    simpa only [Real.rpow_one,show -(p+1) = -p-1 by ring] using (reflected_radial_scale_real_expectation P X hX γ hγ hγ₂ M hM Xc hc
      ν h 1 α₁ α₂ α₃ ξ (p+1) hh hξ hξ1 (by linarith) z hz0 hz).2
  rw [hSa.2] at hhpareto
  convert hhpareto using 3
  symm
  simpa using hS1.2

/-! The fixed-cut independent-maximum source observable has its normalized Pareto limit. -/

/-- The actual independent Pareto maximum, fixed-cut reflection mass, retained source mass and
radial restart scale give the required leading coefficient for each fixed radial buffer. -/
theorem reflected_source_pareto_cut_increment_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (α₁ α₂ α₃ ξ h H : ℝ) (hα₁ : α₁ < Q γ) (hreflect : Q γ-α₁ < γ/2)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hh : 0 ≤ h)
    (hs : 2*Q γ+γ/2 < α₁+α₂+α₃) (hξ : 0 < ξ) (hξ1 : ξ < 1)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hData : IsReflectionData P γ α₁ B Z) :
    let ν := Q γ-α₁
    let a := 2*ν/γ
    let p := (α₁+α₂+α₃-γ/2-2*Q γ)/γ
    let D := fun z : ℂ => ∫ v : Ω × Ω, (∫ w,
      (((gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
        reflected_radial_scale γ ν h Xc z v.1*(twoSidedReflectionCutMass γ H B Z v.2).toReal*w)^(-p)-
        (gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal ^(-p)) ∂paretoMeasure 1 a) ∂P.prod P
    Tendsto (fun z => D z/‖z‖^(γ*ν)) (𝓝[≠] 0)
      (𝓝 ((a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)*
        (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-γ/2) α₂ α₃ ^(-(p+a)) ∂P).toReal*
        (∫⁻ ω, twoSidedReflectionCutMass γ H B Z ω ^a ∂P).toReal)) := by
  let ν := Q γ-α₁
  let a := 2*ν/γ
  let p := (α₁+α₂+α₃-γ/2-2*Q γ)/γ
  let κ := γ*ν
  let c := a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p
  let C := a*p/(1-a)
  let S := (∫⁻ ω, twoSidedReflectionCutMass γ H B Z ω ^a ∂P).toReal
  let J := (∫⁻ ω, twoSidedReflectionCutMass γ H B Z ω ∂P).toReal
  let L := fun z => (∫⁻ ω, ENNReal.ofReal
    (reflected_radial_scale γ ν h Xc z ω^a)*
      gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+a)) ∂P).toReal
  let F := fun z => (∫⁻ ω, ENNReal.ofReal (reflected_radial_scale γ ν h Xc z ω)*
    gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+1)) ∂P).toReal
  let D := fun z : ℂ => ∫ v : Ω × Ω, (∫ w,
    (((gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
      reflected_radial_scale γ ν h Xc z v.1*(twoSidedReflectionCutMass γ H B Z v.2).toReal*w)^(-p)-
      (gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal ^(-p)) ∂paretoMeasure 1 a) ∂P.prod P
  have hν := sub_pos.mpr hα₁
  have ha : 0 < a := div_pos (mul_pos (by norm_num) hν) hγ
  have hp : 0 < p := div_pos (by linarith) hγ
  have hshift : α₁+2*ν-γ/2 < Q γ := by linarith only [hreflect]
  have hcharge : α₁+2*ν-γ/2 = 2*Q γ-α₁-γ/2 := by ring
  let Λ := (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-γ/2) α₂ α₃ ^(-(p+a)) ∂P).toReal
  have hL : Tendsto (fun z => L z/‖z‖^κ) (𝓝[≠] 0) (𝓝 Λ) := by
    simpa only [L,κ,a,hcharge,Λ] using reflected_leading_radial_moment_toReal_tendsto
      P X hX γ hγ hγ₂ M hM Xc hc ν α₁ α₂ α₃ ξ _ h hh hξ hξ1
        (add_pos hp ha).le hshift hα₂ hα₃
  have hF : Tendsto (fun z => F z/‖z‖^κ) (𝓝[≠] 0) (𝓝 0) := by
    have ht := (isComplexLittleOAtZero_ofReal_iff (γ*(Q γ-α₁)) _).mp
      (reflected_first_order_radial_error_littleO P X hX γ hγ hγ₂ M hM Xc hc
        α₁ α₂ α₃ ξ h hh hξ hξ1 hα₁ hreflect hs)
    exact ht
  have hsmall : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 ∧ z ≠ 1 ∧ ‖z‖ ≤ 1 := by
    have hn : Tendsto (‖·‖) (𝓝[≠] (0 : ℂ)) (𝓝 ‖(0 : ℂ)‖) :=
      (continuous_norm.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hn.eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))]
      with z hz hzn
    have hz1 : z ≠ 1 := by intro he; simp [he] at hzn
    exact ⟨hz,hz1,hzn.le⟩
  have hbound : ∀ᶠ z : ℂ in 𝓝[≠] 0, |D z-c*L z*S| ≤ C*F z*J := by
    filter_upwards [hsmall] with z hz
    exact (reflected_source_pareto_cut_increment_error P X hX γ hγ hγ₂ M hM Xc hc
      α₁ α₂ α₃ ξ h p H hα₁ hreflect hα₂ hα₃ hh hp hξ hξ1 B Z hData z hz.1 hz.2.1 hz.2.2).2
  have herr : Tendsto (fun z => (D z-c*L z*S)/‖z‖^κ) (𝓝[≠] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Filter.Eventually.of_forall fun z => norm_nonneg _) ?_ (by simpa using hF.const_mul (C*J))
    filter_upwards [hbound] with z hz
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
    convert div_le_div_of_nonneg_right hz (Real.rpow_nonneg (norm_nonneg z) κ) using 1; ring
  change Tendsto (fun z => D z / ‖z‖^κ) (𝓝[≠] 0) (𝓝 (c*Λ*S))
  have he : (fun z => (D z-c*L z*S)/‖z‖^κ+c*(L z/‖z‖^κ)*S) =
      (fun z => D z/‖z‖^κ) := by funext z; ring
  simpa [Pi.add_apply, zero_add, he] using herr.add ((hL.const_mul c).mul_const S)

end DOZZ.Proofs
