/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.Diagonal.Assembly
public import DOZZ.FourPoint.Dual.OuterLittleO
public import DOZZ.FourPoint.Reflected.SourceRadialJointLaw

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-! The copied exterior mass is an observable of the stopped inward past and outward half. -/

/-- Evaluate the inward/outward pair without imposing a matching endpoint on arbitrary inputs. -/
def dualPastRadialValue (p : BrownianPath × BrownianPath) (t : ℝ) : ℝ :=
  if 0 ≤ t then p.1 (Real.toNNReal t) else p.2 (Real.toNNReal (-t))

/-- The past-pair evaluation is jointly measurable in paths and signed time. -/
theorem dual_past_radial_value_measurable :
    Measurable (fun p : (BrownianPath × BrownianPath) × ℝ => dualPastRadialValue p.1 p.2) := by
  exact Measurable.ite (measurableSet_le measurable_const measurable_snd) (continuous_eval.measurable.comp ((measurable_fst.comp measurable_fst).prodMk (by fun_prop))) (continuous_eval.measurable.comp ((measurable_snd.comp measurable_fst).prodMk (by fun_prop)))

/-- The stopped inward path together with the full outward path recovers every radial value
at a signed time before the restart. -/
theorem dual_past_radial_value_eq (A : TwoSidedPath) (T : ℝ≥0) (t : ℝ) (ht : t ≤ T) :
    dualPastRadialValue (stopBrownianPath (radialPositiveHalf A) T, radialNegativeHalf A) t = A t := by
  unfold dualPastRadialValue
  by_cases ht0 : 0 ≤ t
  · simp [ite_eq_left ht0, stopBrownianPath, ContinuousMap.coe_mk,
      min_eq_left ((Real.toNNReal_le_iff_le_coe).mpr ht), radialPositiveHalf,
      ContinuousMap.comp_apply]
    change A (Real.toNNReal t) = _
    rw [Real.coe_toNNReal t ht0]
  · simp [ite_eq_right ht0, radialNegativeHalf, ContinuousMap.comp_apply]
    change A (-Real.toNNReal (-t)) = _
    rw [Real.coe_toNNReal _ (neg_nonneg.mpr (le_of_not_ge ht0)), neg_neg]

/-- The literal radial Wick factor evaluated on a past pair. -/
def dualPastReinsertionWeight (γ : ℝ) (p : BrownianPath × BrownianPath) (x : ℂ) : ℝ :=
  if ‖x‖ = 0 then 0 else Real.exp
    (γ*dualPastRadialValue p (-Real.log ‖x‖)-γ*Q γ*|Real.log ‖x‖|)

/-- The past Wick factor is jointly measurable on arbitrary path pairs. -/
theorem dual_past_reinsertion_weight_measurable (γ : ℝ) :
    Measurable (fun p : (BrownianPath × BrownianPath) × ℂ => dualPastReinsertionWeight γ p.1 p.2) := by
  have hl : Measurable (fun p : (BrownianPath × BrownianPath) × ℂ => Real.log ‖p.2‖) := by fun_prop
  exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
    measurable_const (Real.measurable_exp.comp ((measurable_const.mul (dual_past_radial_value_measurable.comp (measurable_fst.prodMk hl.neg))).sub
      (measurable_const.mul (continuous_abs.measurable.comp hl))))

/-! Measurable exterior observables on the locally finite lateral carrier. -/

/-- Lateral plane measures finite on compact subsets away from the origin. -/
abbrev DualLocalPlaneMeasure := {μ : Measure ℂ //
  ∀ K, IsCompact K → K ⊆ ({0} : Set ℂ)ᶜ → μ K < ⊤}

/-- The copied exterior mass evaluated from stopped radial data. -/
def dualPastExteriorMass (γ α₁ α₂ α₃ : ℝ) (z : ℂ) (r : ℝ)
    (p : (BrownianPath × BrownianPath) × DualLocalPlaneMeasure) : ℝ≥0∞ :=
  ∫⁻ x in ({0} : Set ℂ)ᶜ,
    (reflected_outerRegion r).indicator
      (fun x => ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) *
        ENNReal.ofReal (dualPastReinsertionWeight γ p.1 x)) x ∂p.2.val

/-- Lifting an independent variable to a subtype with the induced sigma algebra preserves
independence; no measurable-set assumption on the subtype predicate is needed. -/
theorem dual_indepFun_subtype_lift {Ω A B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure Ω) (f : Ω → A) (g : Ω → B) (S : B → Prop)
    (hg : ∀ ω, S (g ω)) (hi : IndepFun f g P) :
    IndepFun f (fun ω => (⟨g ω, hg ω⟩ : Subtype S)) P := by
  rw [IndepFun_iff_Indep] at hi ⊢
  erw [MeasurableSpace.comap_comp]
  exact hi

/-- The dual restart likelihood evaluated solely at the terminal stopped-past value. -/
def dualPastRestartWeight (γ ν : ℝ) (T : ℝ≥0) (z : ℂ)
    (p : BrownianPath × BrownianPath) : ℝ :=
  ‖z‖ ^ (2 : ℝ) * Real.exp (γ * (p.1 T - ν * T))

/-- Both the restart likelihood and exterior mass are measurable past observables. -/
theorem dual_past_restart_exterior_measurable (γ ν α₁ α₂ α₃ : ℝ)
    (T : ℝ≥0) (z : ℂ) (r : ℝ) :
    Measurable (fun p =>
      (dualPastRestartWeight γ ν T z p.1,
        dualPastExteriorMass γ α₁ α₂ α₃ z r p)) := by
  /- Local finiteness suffices for the unbounded exterior mass to be measurable. -/
  have dual_past_exterior_mass_measurable : Measurable (dualPastExteriorMass γ α₁ α₂ α₃ z r) := by
    apply reflected_chart_parameter_mass_measurable
      ({0} : Set ℂ)ᶜ (isClosed_singleton.isOpen_compl) (fun μ : DualLocalPlaneMeasure => μ.val) measurable_subtype_coe
      (fun μ K hK hKU => μ.property K hK hKU)
      (fun p => (reflected_outerRegion r).indicator
        (fun x => ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) *
          ENNReal.ofReal (dualPastReinsertionWeight γ p.1 x)) p.2)
    exact (((dual_kernel_measurable γ α₁ α₂ α₃ z).comp measurable_snd).ennreal_ofReal.mul
      (dual_past_reinsertion_weight_measurable γ).ennreal_ofReal).indicator (((isOpen_lt continuous_const continuous_norm).measurableSet.inter
        (Set.Finite.measurableSet (by simp)).compl).preimage measurable_snd)
  exact (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul
    (((ContinuousMap.measurable_eval T).comp
      (measurable_fst.comp measurable_fst)).sub measurable_const)))).prodMk (dual_past_exterior_mass_measurable)

/-- The likelihood and exterior mass remain jointly independent of the future inward path. -/
theorem dual_radial_future_indep_restart_exterior
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (A : Ω → TwoSidedPath)
    (hA : AEMeasurable A P)
    (hB : IsBrownianReal (fun t ω => A ω t) P)
    (hhalves : IndepFun (fun ω => fun t : ℝ≥0 => A ω t)
      (fun ω => fun t : ℝ≥0 => A ω (-t)) P)
    (N : Ω → DualLocalPlaneMeasure) (hN : AEMeasurable N P)
    (hi : IndepFun A N P) (T : ℝ≥0) (γ ν α₁ α₂ α₃ : ℝ) (z : ℂ) (r : ℝ) :
    IndepFun (fun ω => brownianShiftPath T (radialPositiveHalf (A ω)))
      (fun ω => (dualPastRestartWeight γ ν T z
        (stopBrownianPath (radialPositiveHalf (A ω)) T, radialNegativeHalf (A ω)),
        dualPastExteriorMass γ α₁ α₂ α₃ z r
          ((stopBrownianPath (radialPositiveHalf (A ω)) T,
            radialNegativeHalf (A ω)), N ω))) P := (reflected_radial_future_indep_full_past_lateral
    P A hA hB hhalves N hN hi T).comp measurable_id
      (dual_past_restart_exterior_measurable γ ν α₁ α₂ α₃ T z r)

/-! Joint-law transport of exterior mass under independent radial reinsertion. -/

/-- The full measurable reinsertion identity determines the joint law of the radial path
and exterior weighted mass, retaining every correlated terminal radial likelihood. -/
theorem dual_copied_radial_weighted_mass_joint_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Ω → TwoSidedPath) (hA : AEMeasurable A P)
    (M N : Ω → Measure ℂ) (hN : Measurable N)
    (hfin : ∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤)
    (γ : ℝ) (f : ℂ → ℝ≥0∞) (hf : Measurable f)
    (hmass : AEMeasurable (fun ω => ∫⁻ x in ({0})ᶜ, f x ∂M ω) P)
    (hwhole : ∀ G : TwoSidedPath × ℝ≥0∞ → ℝ≥0∞, Measurable G →
      (∫⁻ ω, G (A ω, ∫⁻ x in ({0} : Set ℂ)ᶜ, f x ∂M ω) ∂P) =
      ∫⁻ ω : Ω × Ω, G (A ω.1, ∫⁻ x in ({0})ᶜ,
        f x*ENNReal.ofReal (reflected_global_reinsertionWeight γ (A ω.1) x) ∂N ω.2)
          ∂P.prod P) :
    P.map (fun ω => (A ω, ∫⁻ x in ({0} : Set ℂ)ᶜ, f x ∂M ω)) =
      (P.prod P).map (fun ω => (A ω.1, ∫⁻ x in ({0})ᶜ,
        f x*ENNReal.ofReal (reflected_global_reinsertionWeight γ (A ω.1) x) ∂N ω.2)) := by
  let F := fun p : TwoSidedPath × Ω => ∫⁻ x in ({0})ᶜ,
    f x*ENNReal.ofReal (reflected_global_reinsertionWeight γ p.1 x) ∂N p.2
  have hFm := reflected_chart_parameter_mass_measurable
    ({0} : Set ℂ)ᶜ isClosed_singleton.isOpen_compl N hN hfin _
      ((hf.comp measurable_snd).mul (reflected_global_reinsertionWeight_measurable γ).ennreal_ofReal)
  have hAc : AEMeasurable (fun ω : Ω × Ω => A ω.1) (P.prod P) := hA.comp_fst
  have hpack : AEMeasurable (fun ω : Ω × Ω => (A ω.1, F (A ω.1,ω.2))) (P.prod P) :=
    hAc.prodMk (hFm.comp_aemeasurable (hAc.prodMk measurable_snd.aemeasurable))
  apply Measure.ext
  intro S hS
  let G : TwoSidedPath × ℝ≥0∞ → ℝ≥0∞ := S.indicator (fun _ => 1)
  have hG : Measurable G := measurable_const.indicator hS
  have he := hwhole G hG
  rw [← lintegral_map' hG.aemeasurable (hA.prodMk hmass), ← lintegral_map' hG.aemeasurable hpack] at he
  simpa only [G, lintegral_indicator hS, setLIntegral_one] using he

/-! Exact source joint law of the retained exterior and radial path. -/

/-- One actual removed lateral carrier preserves the joint radial-path/outer-mass law
at every retained dual scale. The sphere boundary and insertion roots are removed using
the supplied ordinary GMC, rather than assumed absent. -/
theorem dual_source_copied_outer_joint_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) :
    ∃ N : Ω → Measure ℂ, Measurable N ∧ IndepFun (originRadialPath Xc) N P ∧
      (∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤) ∧
      N =ᵐ[P] (fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))) ∧
      ∀ α₁ α₂ α₃ ξ : ℝ, ∀ z : ℂ, ‖z‖ < ‖z‖^(1-ξ) →
        P.map (fun ω => (originRadialPath Xc ω, dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ)) =
          (P.prod P).map (fun ω => (originRadialPath Xc ω.1,
            ∫⁻ x in reflected_outerRegion (‖z‖^(1-ξ)),
              ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
                ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc ω.1) x)
                  ∂N ω.2)) := by
  let _ : IsProbabilityMeasure P := hX.1
  obtain ⟨N, hNm, hi, hfin, heq, _, hwhole⟩ := reflected_copied_radial_plane_observable
    P X Xc hX hc hm hcont γ hγ hγ₂ M hM
  refine ⟨N, hNm, hi, hfin, heq, ?_⟩
  intro α₁ α₂ α₃ ξ z hz
  let U := reflected_outerRegion (‖z‖^(1-ξ))
  let k := fun x => ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)
  let f := U.indicator k
  have hU : MeasurableSet U := (isOpen_lt continuous_const continuous_norm).measurableSet.inter
    (Set.Finite.measurableSet (by simp)).compl
  have hU0 : U ⊆ ({0})ᶜ := by
    intro x hx hx0
    have he := mem_singleton_iff.mp hx0
    exact hx.2 (by simp [he])
  have hf := (dual_kernel_measurable γ α₁ α₂ α₃ z).ennreal_ofReal.indicator hU
  have hint (μ : Measure ℂ) : (∫⁻ x in ({0})ᶜ, f x ∂μ) = ∫⁻ x in U, k x ∂μ := by
    rw [setLIntegral_indicator hU, inter_eq_left.mpr hU0]
  have he : (fun ω => ∫⁻ x in ({0})ᶜ, f x ∂M ω) =ᵐ[P]
      (fun ω => dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ) := by
    filter_upwards [dual_source_outerMass_eq_comparison_region P X hX γ hγ hγ₂ M hM
      α₁ α₂ α₃ ξ z hz] with ω hω
    rw [hint]
    exact hω.symm
  have hl := dual_copied_radial_weighted_mass_joint_law P (originRadialPath Xc)
    (originRadialPath_aemeasurable P X Xc hc hcont) M N hNm hfin γ f hf (((dual_outerMass_measure_measurable γ α₁ α₂ α₃ ξ z).comp_aemeasurable
      (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ₂ M hM)).congr he.symm) (hwhole f hf)
  have hpair : (fun ω => (originRadialPath Xc ω, ∫⁻ x in ({0})ᶜ, f x ∂M ω)) =ᵐ[P]
      (fun ω => (originRadialPath Xc ω, dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ)) :=
    he.mono fun ω hω => Prod.ext rfl hω
  rw [Measure.map_congr hpair] at hl
  have hcopied (a : TwoSidedPath) (μ : Measure ℂ) :
      (∫⁻ x in ({0})ᶜ, f x*ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂μ) =
      ∫⁻ x in U, k x*ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂μ := by
    conv_lhs => arg 2; equals U.indicator (fun x => k x*ENNReal.ofReal (reflected_global_reinsertionWeight γ a x)) =>
      funext x
      by_cases hx : x ∈ U <;> simp [f, hx]
    rw [setLIntegral_indicator hU, inter_eq_left.mpr hU0]
  simpa [hcopied] using hl

/-! The stopped-past exterior observable is the actual retained source mass. -/

/-- On an exterior region beyond the restart disk, the measurable past mass is precisely
the kernel mass of the radially reinserted lateral measure. -/
theorem dual_past_exterior_mass_reinserted (γ α₁ α₂ α₃ : ℝ) (z : ℂ)
    (A : TwoSidedPath) (T : ℝ≥0) (r : ℝ) (hr : Real.exp (-T) ≤ r)
    (N : DualLocalPlaneMeasure) :
    dualPastExteriorMass γ α₁ α₂ α₃ z r
      ((stopBrownianPath (radialPositiveHalf A) T, radialNegativeHalf A), N) =
      ∫⁻ x in reflected_outerRegion r, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)
        ∂N.val.withDensity (fun x => ENNReal.ofReal (reflected_global_reinsertionWeight γ A x)) := by
  /- Beyond the restart radius, the measurable past observable is exactly the literal
copied exterior kernel integral. -/
  have dual_past_exterior_mass_eq :
      dualPastExteriorMass γ α₁ α₂ α₃ z r
          ((stopBrownianPath (radialPositiveHalf A) T, radialNegativeHalf A), N) =
        ∫⁻ x in ({0})ᶜ, (reflected_outerRegion r).indicator
          (fun x => ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) *
            ENNReal.ofReal (reflected_global_reinsertionWeight γ A x)) x ∂N.val := by
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ reflected_outerRegion r
    · have dual_past_reinsertion_weight_eq :
          dualPastReinsertionWeight γ (stopBrownianPath (radialPositiveHalf A) T, radialNegativeHalf A) x =
            reflected_global_reinsertionWeight γ A x := by
        have ht : -Real.log ‖x‖ ≤ T := by
          have hh := Real.log_le_log (Real.exp_pos _) (hr.trans hx.1.le)
          rw [Real.log_exp] at hh
          linarith only [hh]
        simp only [dualPastReinsertionWeight, reflected_global_reinsertionWeight,
          ite_eq_right ((Real.exp_pos _).trans_le (hr.trans hx.1.le)).ne', dual_past_radial_value_eq A T _ ht]
      simp [Set.indicator_of_mem hx, dual_past_reinsertion_weight_eq]
    · simp [Set.indicator_of_notMem hx]
  rw [dual_past_exterior_mass_eq]
  let U := reflected_outerRegion r
  have hU : MeasurableSet U := (isOpen_lt continuous_const continuous_norm).measurableSet.inter
    (Set.Finite.measurableSet (by simp)).compl
  rw [setLIntegral_indicator hU, inter_eq_left.mpr (by
    intro x hx hx0
    exact hx.2 (by simp [mem_singleton_iff.mp hx0]))]
  have hW : Measurable (fun x => ENNReal.ofReal (reflected_global_reinsertionWeight γ A x)) :=
    ((reflected_global_reinsertionWeight_measurable γ).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [setLIntegral_withDensity_eq_setLIntegral_mul N.val hW
    (dual_kernel_measurable γ α₁ α₂ α₃ z).ennreal_ofReal hU]
  ac_rfl

/-- The supplied GMC and its exact radial removal identify the stopped-past observable
with the actual retained mass, including the removed deterministic boundary. -/
theorem dual_source_past_exterior_mass_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M N : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (A : Ω → TwoSidedPath)
    (hfin : ∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤)
    (heq : N =ᵐ[P] (fun ω => (M ω).withDensity (lateralRadialWeight γ (A ω))))
    (α₁ α₂ α₃ ξ : ℝ) (z : ℂ) (hz : ‖z‖ < ‖z‖^(1-ξ))
    (T : ℝ≥0) (hT : Real.exp (-T) ≤ ‖z‖^(1-ξ)) :
    ∀ᵐ ω ∂P, dualPastExteriorMass γ α₁ α₂ α₃ z (‖z‖^(1-ξ))
      ((stopBrownianPath (radialPositiveHalf (A ω)) T, radialNegativeHalf (A ω)),
        ⟨N ω, hfin ω⟩) = dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ := by
  let U := reflected_outerRegion (‖z‖^(1-ξ))
  have hU : MeasurableSet U := (isOpen_lt continuous_const continuous_norm).measurableSet.inter
    (Set.Finite.measurableSet (by simp)).compl
  filter_upwards [heq, dual_source_outerMass_eq_comparison_region P X hX γ hγ hγ₂ M hM
    α₁ α₂ α₃ ξ z hz] with ω hω houter
  rw [dual_past_exterior_mass_reinserted γ α₁ α₂ α₃ z (A ω) T _ hT]
  change (∫⁻ x in U, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)
    ∂(N ω).withDensity (fun x => ENNReal.ofReal (reflected_global_reinsertionWeight γ (A ω) x))) = _
  conv_lhs => arg 1; arg 1; equals (M ω).restrict ({0})ᶜ =>
    rw [hω]
    exact reflected_global_reinsertion_measure γ _ _
  rw [Measure.restrict_restrict hU, inter_eq_left.mpr (by
    intro x hx hx0
    exact hx.2 (by simp [mem_singleton_iff.mp hx0]))]
  exact houter.symm

/-! A single copied carrier preserves the entire radial path and the actual fusion error. -/

/-- The supplied chaos admits independent lateral copies whose actual signed separated-mass
error is little-o at every exponent below `ξ`. Their radial removal and independence are
proved on the same eventual family of source carriers. The joint law retains the full
radial path, including the future increment and terminal likelihood simultaneously. -/
theorem dual_full_copied_path_law_carrier
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun v : Ω × (ℂ × ℝ) => Xc v.1 v.2.1 v.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun v : ℂ × ℝ => Xc ω v.1 v.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ q h ξ κ : ℝ) (hq : 0 < q)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hβ : γ*α₁ < 4) (hslack : κ < (1-ξ)*(4-γ*α₁)) (hξ : 0 < ξ) (hξ1 : ξ < 1) (hκ : κ < ξ) :
    ∃ N : Ω → Measure ℂ, Measurable N ∧ IndepFun (originRadialPath Xc) N P ∧
      (∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤) ∧
      N =ᵐ[P] (fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))) ∧
      (∀ β₁ β₂ β₃ ξ' : ℝ, ∀ z : ℂ, ‖z‖ < ‖z‖^(1-ξ') →
        P.map (fun ω => (originRadialPath Xc ω,
          dualOuterMass γ β₁ β₂ β₃ (M ω) z ξ')) =
          (P.prod P).map (fun ω =>
            (originRadialPath Xc ω.1,
              ∫⁻ x in reflected_outerRegion (‖z‖^(1-ξ')),
                ENNReal.ofReal (dualFusionKernel γ β₁ β₂ β₃ z x)*
                  ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc ω.1) x)
                    ∂N ω.2))) ∧
      Tendsto (fun z : ℂ =>
        ((∫⁻ ω, (∫⁻ x, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)^(-q) ∂P).toReal-
         (dualCopiedSeparatedInverseMoment P Xc N γ α₁ α₂ α₃ q z
          (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ))).toReal)/‖z‖^κ)
        (𝓝[≠] 0) (𝓝 0) := by
  /- The supplied chaos admits independent lateral copies whose actual signed separated-mass
error is little-o at every exponent below `ξ`. Their radial removal and independence are
proved on the same eventual family of source carriers. -/
  have dual_full_copied_constant_carrier :
      ∃ N : Ω → Measure ℂ, Measurable N ∧ IndepFun (originRadialPath Xc) N P ∧
        (∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤) ∧
        N =ᵐ[P] (fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))) ∧
        Tendsto (fun z : ℂ =>
          ((∫⁻ ω, (∫⁻ x, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)^(-q) ∂P).toReal-
           (dualCopiedSeparatedInverseMoment P Xc N γ α₁ α₂ α₃ q z
            (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ))).toReal)/‖z‖^κ)
          (𝓝[≠] 0) (𝓝 0) := by
    let _ : IsProbabilityMeasure P := hX.1
    obtain ⟨N, hNm, hi, hfin, heq, _, _⟩ := reflected_copied_radial_plane_observable
      P X Xc hX hc hm hcont γ hγ hγ₂ M hM
    obtain ⟨Nz, hNz, ht⟩ := dual_full_copied_inverse_littleO P X Xc hX hc hm hcont
      γ hγ hγ₂ M hM α₁ α₂ α₃ q h ξ κ hq hα₁ hα₂ hα₃ hβ hslack hξ hξ1 hκ
    refine ⟨N, hNm, hi, hfin, heq, ?_⟩
    apply ht.congr'
    filter_upwards [hNz] with z hz
    rw [dual_copied_inverse_moment_congr P Xc (originRadialPath_aemeasurable P X Xc hc hcont) (Nz z) N
      (hz.2.2.2.trans heq.symm) γ α₁ α₂ α₃ q z (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ))]
  let _ : IsProbabilityMeasure P := hX.1
  obtain ⟨N, hNm, hi, hfin, heq, hlaw⟩ := dual_source_copied_outer_joint_law
    P X Xc hX hc hm hcont γ hγ hγ₂ M hM
  obtain ⟨N₀, _, _, _, heq₀, ht⟩ := dual_full_copied_constant_carrier
  refine ⟨N, hNm, hi, hfin, heq, hlaw, ?_⟩
  apply ht.congr
  intro z
  rw [dual_copied_inverse_moment_congr P Xc (originRadialPath_aemeasurable P X Xc hc hcont) N₀ N
    (heq₀.trans heq.symm) γ α₁ α₂ α₃ q z (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ))]

/-! Identifying the actual likelihood with its radial-path and stopped-past observables. -/

/-- The restart scale as a measurable function of the complete signed radial path. -/
def dualPathRadialScale (γ ν h : ℝ) (z : ℂ) (A : TwoSidedPath) : ℝ :=
  Real.exp (γ*A (-Real.log ‖z‖+h)-γ*ν*(-Real.log ‖z‖+h)-2*(-Real.log ‖z‖))

/-- Fixed-time radial evaluation gives a measurable path likelihood. -/
theorem dual_path_radial_scale_measurable (γ ν h : ℝ) (z : ℂ) :
    Measurable (dualPathRadialScale γ ν h z) :=
  (((ContinuousMap.measurable_eval _).const_mul γ).sub measurable_const).sub measurable_const |>.exp

/-- The actual circle-average likelihood agrees almost surely with its radial-path version. -/
theorem dual_source_radial_scale_eq_path_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (γ ν h : ℝ) (z : ℂ) :
    dual_radial_scale γ ν h Xc z =ᵐ[P]
      (fun ω => dualPathRadialScale γ ν h z (originRadialPath Xc ω)) := by
  filter_upwards [originRadialPath_eval_ae hcont] with ω hω
  unfold dual_radial_scale dualPathRadialScale
  rw [hω]

/-- At the actual restart time, the path likelihood is exactly the stopped-past terminal
likelihood used in the Williams joint law. -/
theorem dual_path_radial_scale_eq_past (γ ν h : ℝ) (z : ℂ) (hz0 : z ≠ 0)
    (A : TwoSidedPath) (T : ℝ≥0) (hT : (T : ℝ) = -Real.log ‖z‖+h) :
    dualPathRadialScale γ ν h z A = dualPastRestartWeight γ ν T z
      (stopBrownianPath (radialPositiveHalf A) T, radialNegativeHalf A) := by
  have he := dual_radial_scale_eq_restart γ ν h
    (fun (_ : Unit) (_ : ℂ) t => A t) z hz0 ()
  change dualPathRadialScale γ ν h z A =
    _ at he
  rw [he]
  unfold dualPastRestartWeight
  simp only [stopBrownianPath, ContinuousMap.coe_mk, min_self,
    radialPositiveHalf, ContinuousMap.comp_apply]
  change _ =
    ‖z‖^(2 : ℝ)*Real.exp (γ*(A T-ν*T))
  rw [hT]

/-! Source-space future independence of the actual dual exterior and restart likelihood. -/

/-! Exact source joint Williams law, including the translated inner lateral copy. -/

/-- The actual source likelihood/exterior pair is retained in the translated restarted
polar-mass Williams law, on the same supplied reflection witness. Future independence
and the lateral translation are proved by the source restart and stationarity theorems. -/
theorem dual_source_restart_outer_williams_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (h α₁ α₂ α₃ ξ : ℝ) (hα₁ : α₁ < Q γ) (z : ℂ) (hz0 : z ≠ 0)
    (hz : ‖z‖ < ‖z‖^(1-ξ)) (T : ℝ≥0) (hT : T = -Real.log ‖z‖+h)
    (hr : Real.exp (-T) ≤ ‖z‖^(1-ξ))
    (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z)
    (hiZ : IndepFun (originRadialPath Xc) Z P)
    (B : Ω → BrownianPath × BrownianPath) (Z₀ : Ω → Measure ℝ)
    (hData : IsReflectionData P γ α₁ B Z₀) :
    let ν := Q γ-α₁
    let D := fun ω => brownianShiftPath T (radialPositiveHalf (originRadialPath Xc ω))
    let Y := fun ω => (dual_radial_scale γ ν h Xc z ω,
      (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal)
    (P.prod P).map (fun ω => (Y ω.1, ∫⁻ t,
      (if 0 < t then ENNReal.ofReal (Real.exp
        (γ * (D ω.1 (Real.toNNReal t) - ν * t))) else 0)
          ∂(Z ω.2).map (· - (T : ℝ)))) =
      (P.map Y).prod
        (((brownianMaximumReferenceLaw ν).prod P).map (fun q =>
          ENNReal.ofReal (Real.exp (γ*q.1))*twoSidedReflectionCutMass γ q.1 B Z₀ q.2)) := by
  /- The actual exterior mass and restart likelihood jointly depend only on the stopped
past and lateral carrier, so are independent of the future inward Brownian path. -/
  have dual_source_future_indep_outer_restart (ν h α₁ α₂ α₃ ξ : ℝ) (z : ℂ) (hz0 : z ≠ 0)
      (hz : ‖z‖ < ‖z‖^(1-ξ)) (T : ℝ≥0) (hT : T = -Real.log ‖z‖+h)
      (hr : Real.exp (-T) ≤ ‖z‖^(1-ξ)) :
      IndepFun (fun ω => brownianShiftPath T (radialPositiveHalf (originRadialPath Xc ω)))
        (fun ω => (dual_radial_scale γ ν h Xc z ω,
          (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal)) P := by
    let A := originRadialPath Xc
    obtain ⟨N, hNm, hi, hfin, heq, _, _⟩ := reflected_copied_radial_plane_observable
      P X Xc hX hc hm hcont γ hγ hγ₂ M hM
    let NL : Ω → DualLocalPlaneMeasure := fun ω => ⟨N ω, hfin ω⟩
    have hip := dual_radial_future_indep_restart_exterior P A (originRadialPath_aemeasurable P X Xc hc hcont) (originRadialPath_isBrownian P X Xc hX hc hcont).1 (originRadialPath_halves_indep P X Xc hX hc hcont) NL hNm.subtype_mk.aemeasurable
      (dual_indepFun_subtype_lift P A N _ hfin hi) T γ ν α₁ α₂ α₃ z (‖z‖^(1-ξ))
    have he : (fun ω =>
        (dualPastRestartWeight γ ν T z (stopBrownianPath (radialPositiveHalf (A ω)) T,
          radialNegativeHalf (A ω)),
          (dualPastExteriorMass γ α₁ α₂ α₃ z (‖z‖^(1-ξ))
            ((stopBrownianPath (radialPositiveHalf (A ω)) T, radialNegativeHalf (A ω)),NL ω)).toReal)) =ᵐ[P]
        (fun ω => (dual_radial_scale γ ν h Xc z ω,
          (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal)) := by
      filter_upwards [(dual_source_past_exterior_mass_eq P X hX γ hγ hγ₂ M N hM A hfin heq
        α₁ α₂ α₃ ξ z hz T hr),(dual_source_radial_scale_eq_path_ae P Xc hcont γ ν h z)] with ω hω hβω
      refine Prod.ext ?_ (congrArg ENNReal.toReal hω)
      rw [← dual_path_radial_scale_eq_past γ ν h z hz0 (A ω) T hT]
      exact hβω.symm
    exact (hip.comp measurable_id (measurable_fst.prodMk measurable_snd.ennreal_toReal)).congr (ae_of_all _ (fun _ => rfl)) he
  let A := originRadialPath Xc
  have hA := originRadialPath_aemeasurable P X Xc hc hcont
  have hB := (originRadialPath_isBrownian P X Xc hX hc hcont).1
  let D := fun ω => brownianShiftPath T (radialPositiveHalf (A ω))
  have hs : Measurable (fun a => brownianShiftPath T (radialPositiveHalf a)) :=
    continuous_brownianShiftPath.measurable.comp
      (measurable_const.prodMk continuous_radialPositiveHalf.measurable)
  have hcoord := (hc.2.1 0 (-Real.log ‖z‖+h)).aemeasurable
  let Qν := P.map (fun ω => (B ω).1)
  have hQν := hData.1.1.2
  have hl := reflected_copied_translated_williams_joint_law P D (hs.comp_aemeasurable hA) (reflected_restarted_radial_path_law P A hA hB T ▸ radialPositiveHalf_map_isBrownian P A hA hB) γ Z hZ (hiZ.comp₀ hA hZ.2.2.2.1 hs.aemeasurable measurable_id.aemeasurable)
    _ ((((hcoord.const_mul γ).sub aemeasurable_const).sub aemeasurable_const |>.exp).prodMk (((dual_outerMass_measure_measurable γ α₁ α₂ α₃ ξ z).comp_aemeasurable
      (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ₂ M hM)).ennreal_toReal)) (dual_source_future_indep_outer_restart
      (Q γ-α₁) h α₁ α₂ α₃ ξ z hz0 hz T hT hr).symm (Q γ-α₁) (sub_pos.mpr hα₁) Qν hQν T
  rw [isLateralGMCOf_map_eq P P γ Z Z₀ hZ hData.2.1,
    williams_source_input_law P γ α₁ hα₁ B Z₀ hData Qν hQν] at hl
  exact hl

/-! The signed Pareto estimate on the supplied field, chaos and reflection data. -/

/-- All random moment and measurability hypotheses of the Pareto product estimate are proved
from the supplied field/chaos and reflection data. Its two scalar factors are the actual leading
charge-shift moment and first-order freezing moment. -/
theorem dual_source_pareto_increment_error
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
    let A := fun ω => (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
    let b := dual_radial_scale γ ν h Xc z
    let S := fun ω => (twoSidedReflectionMass γ B Z ω).toReal
    let E := fun v => ∫ w,
      ((A v.1+b v.1*S v.2*w)^(-p)-A v.1^(-p)) ∂paretoMeasure 1 a
    let L := (∫⁻ ω, ENNReal.ofReal (b ω^a)*
      dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+a)) ∂P).toReal
    let F := (∫⁻ ω, ENNReal.ofReal (b ω)*
      dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+1)) ∂P).toReal
    Integrable E (P.prod P) ∧
      |(∫ v, E v ∂P.prod P)-(a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)*
        L*(∫⁻ ω, twoSidedReflectionMass γ B Z ω ^a ∂P).toReal| ≤
      (a*p/(1-a))*F*(∫⁻ ω, twoSidedReflectionMass γ B Z ω ∂P).toReal := by
  let _ : IsProbabilityMeasure P := hX.1
  let ν := Q γ-α₁
  let a := 2*ν/γ
  let A := fun ω => (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
  let b := dual_radial_scale γ ν h Xc z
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
  obtain ⟨hAp,hF0,hF1⟩ := dual_source_pareto_weights_integrable P X hX γ hγ hγ₂ M hM
    Xc hc ν h p α₁ α₂ α₃ ξ hν hh hp hξ hξ1 hα₁ hα₂ hα₃ z hz0 hz1 hz
  have hhpareto := reflected_pareto_product_increment_error P P p a hp ha ha1 A b S
    hAp (ae_of_all P hbp) ((reflected_reflection_mass_positive_finite_ae P γ α₁ B Z hγ hγ₂ hα₁ hData).mono
      fun ω hω => ENNReal.toReal_pos hω.1.ne' hω.2.ne) hF0 hF1 hSa.1 (by simpa using hS1.1)
    ((dual_outerMass_measure_measurable γ α₁ α₂ α₃ ξ z).comp_aemeasurable
      (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ₂ M hM)).ennreal_toReal hbm (twoSidedReflectionMass_aemeasurable_of_lateral P γ B Z
      (conditionedPair_aemeasurable P B ν hData.1) hData.2.1).ennreal_toReal
  conv at hhpareto => rhs; lhs; rhs; rhs; lhs; rhs; equals (∫⁻ ω, ENNReal.ofReal (b ω^a)*
    dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+a)) ∂P).toReal =>
    rw [integral_congr_ae (hAp.mono fun ω hω =>
      (reflected_pareto_parameter_weights p a (A ω) (b ω) hω (hbp ω).le).1)]
    simpa only [show -(p+a) = -p-a by ring] using (dual_radial_scale_real_expectation P X hX γ hγ hγ₂ M hM Xc hc
      ν h a α₁ α₂ α₃ ξ _ hh hξ hξ1 (add_pos hp ha).le z hz0 hz).2
  conv at hhpareto => rhs; rhs; lhs; rhs; equals (∫⁻ ω, ENNReal.ofReal (b ω)*
    dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+1)) ∂P).toReal =>
    rw [integral_congr_ae (hAp.mono fun ω hω =>
      (reflected_pareto_parameter_weights p a (A ω) (b ω) hω (hbp ω).le).2)]
    simpa only [Real.rpow_one,show -(p+1) = -p-1 by ring] using (dual_radial_scale_real_expectation P X hX γ hγ hγ₂ M hM Xc hc
      ν h 1 α₁ α₂ α₃ ξ (p+1) hh hξ hξ1 (by linarith) z hz0 hz).2
  rw [hSa.2] at hhpareto
  convert hhpareto using 3
  symm
  simpa using hS1.2

/-! The full independent-maximum source observable has its normalized Pareto limit. -/

/-- The actual independent Pareto maximum, full reflection mass, retained source mass and
radial restart scale give the required leading coefficient for each fixed radial buffer. -/
theorem dual_source_pareto_increment_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (α₁ α₂ α₃ ξ h : ℝ) (hα₁ : α₁ < Q γ) (hreflect : Q γ-α₁ < γ/2)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hh : 0 ≤ h)
    (hs : 2*Q γ+2/γ < α₁+α₂+α₃)
    (hshifted : 2*Q γ-α₁-2/γ < Q γ)
    (hslack : (4/γ)*(Q γ-α₁) < 2+γ*(Q γ-α₁)-γ^2/2) (hξ : 0 < ξ) (hξ1 : ξ < 1)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hData : IsReflectionData P γ α₁ B Z) :
    let ν := Q γ-α₁
    let a := 2*ν/γ
    let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
    let D := fun z : ℂ => ∫ v : Ω × Ω, (∫ w,
      (((dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
        dual_radial_scale γ ν h Xc z v.1*(twoSidedReflectionMass γ B Z v.2).toReal*w)^(-p)-
        (dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal ^(-p)) ∂paretoMeasure 1 a) ∂P.prod P
    Tendsto (fun z => D z/‖z‖^((4/γ)*ν)) (𝓝[≠] 0)
      (𝓝 ((a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)*
        (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-2/γ) α₂ α₃ ^(-(p+a)) ∂P).toReal*
        (∫⁻ ω, twoSidedReflectionMass γ B Z ω ^a ∂P).toReal)) := by
  let ν := Q γ-α₁
  let a := 2*ν/γ
  let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
  let κ := (4/γ)*ν
  let c := a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p
  let C := a*p/(1-a)
  let S := (∫⁻ ω, twoSidedReflectionMass γ B Z ω ^a ∂P).toReal
  let J := (∫⁻ ω, twoSidedReflectionMass γ B Z ω ∂P).toReal
  let L := fun z => (∫⁻ ω, ENNReal.ofReal
    (dual_radial_scale γ ν h Xc z ω^a)*
      dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+a)) ∂P).toReal
  let F := fun z => (∫⁻ ω, ENNReal.ofReal (dual_radial_scale γ ν h Xc z ω)*
    dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+1)) ∂P).toReal
  let D := fun z : ℂ => ∫ v : Ω × Ω, (∫ w,
    (((dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
      dual_radial_scale γ ν h Xc z v.1*(twoSidedReflectionMass γ B Z v.2).toReal*w)^(-p)-
      (dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal ^(-p)) ∂paretoMeasure 1 a) ∂P.prod P
  have hν := sub_pos.mpr hα₁
  have ha : 0 < a := div_pos (mul_pos (by norm_num) hν) hγ
  have hp : 0 < p := div_pos (by linarith) hγ
  have hshift : α₁+2*ν-2/γ < Q γ := by linarith only [hshifted]
  have hcharge : α₁+2*ν-2/γ = 2*Q γ-α₁-2/γ := by ring
  let Λ := (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-2/γ) α₂ α₃ ^(-(p+a)) ∂P).toReal
  have hL : Tendsto (fun z => L z/‖z‖^κ) (𝓝[≠] 0) (𝓝 Λ) := by
    simpa only [L,κ,a,hcharge,Λ] using dual_leading_radial_moment_toReal_tendsto
      P X hX γ hγ hγ₂ M hM Xc hc ν α₁ α₂ α₃ ξ _ h hh hξ hξ1
        (add_pos hp ha).le hshift hα₂ hα₃
  have hF : Tendsto (fun z => F z/‖z‖^κ) (𝓝[≠] 0) (𝓝 0) := by
    have ht := dual_radial_first_order_littleO P X hX γ hγ hγ₂ M hM Xc hc
      α₁ α₂ α₃ ξ (p+1) h κ hh hξ hξ1 (by linarith) hslack
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [F, dual_radial_scale_eq_restart γ ν h Xc z hz]
    rfl
  have hsmall : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 ∧ z ≠ 1 ∧ ‖z‖ ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, ((continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))]
      with z hz hzn
    have hz1 : z ≠ 1 := by intro he; simp [he] at hzn
    exact ⟨hz,hz1,hzn.le⟩
  have hbound : ∀ᶠ z : ℂ in 𝓝[≠] 0, |D z-c*L z*S| ≤ C*F z*J := by
    filter_upwards [hsmall] with z hz
    exact (dual_source_pareto_increment_error P X hX γ hγ hγ₂ M hM Xc hc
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

/-! The physical classification `DOZZ.degenerateFourPoint_diagonal_classification` identifies the
remaining stochastic fusion coefficient. -/

/-! # Dual fusion normalization and classification assembly

The actual normalized inverse-moment limit is the explicit stochastic input. The exact
zero-mode and reflection normalizations give the full complex asymptotic with the same
witness, and its positive-ray specialization is fed to the diagonal classification.
-/

-- The literal interface retains source premises used by the stochastic proof of its normalized
-- limit. Several are redundant once that limit is given.
set_option linter.unusedVariables false in
/-- From the literal full inverse-moment limit to both dual fusion conclusions. -/
theorem dual_full_fusion_of_normalized_inverse_limit {Ω : Type*} [MeasurableSpace Ω]
    {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H)
    (P : Measure Ω) (M : Ω → Measure ℂ) (X : Ω → Distr)
    (γ μ α₁ α₂ α₃ η ξ : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hμ : 0 < μ)
    (hη : 0 < η) (hη₂ : η < γ / 2) (hξ : 0 < ξ) (hξ₂ : ξ < 1)
    (hαlo : Q γ - η < α₁) (hαhi : α₁ < Q γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 2 * Q γ + 2 / γ < α₁ + α₂ + α₃)
    (hslack₁ : (4 / γ) * (Q γ - α₁) < ξ)
    (hslack₂ : (4 / γ) * (Q γ - α₁) <
      (1 - ξ) * (4 - γ * α₁ - 2 * γ * η))
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (B : ℝ → Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hData : IsReflectionData P γ α₁ (B α₁) Z)
    (hLimit :
      let ν := Q γ-α₁
      let a := 2*ν/γ
      let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
      Tendsto (fun z =>
        ((∫⁻ ω, (∫⁻ x, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)^(-p) ∂P).toReal-
          (∫⁻ ω, coulombMass γ (M ω) ![-2/γ,α₁,α₂] ![0,0,1] α₃^(-p) ∂P).toReal)/
            ‖z‖^((4/γ)*ν)) (𝓝[≠] 0)
        (𝓝 ((a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)*
          (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-2/γ) α₂ α₃^(-(p+a)) ∂P).toReal*
          (∫⁻ ω, twoSidedReflectionMass γ (B α₁) Z ω^a ∂P).toReal))) :
let a := gaussParameterA γ (2 / γ) α₁ α₂ α₃
let b := gaussParameterB γ (2 / γ) α₁ α₂ α₃
let c := gaussParameterC γ (2 / γ) α₁
let κ := (4 / γ) * (Q γ - α₁)
(∃ r : ℂ → ℝ,
  (∀ z, fourPointT P M γ μ (-2 / γ) α₁ α₂ α₃ z =
    structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ +
      reflectionR P γ μ α₁ (B α₁) Z *
        structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃ *
          (‖z‖ ^ κ : ℝ) + r z) ∧
    Tendsto (fun z => r z / ‖z‖ ^ κ)
      (nhdsWithin 0 {z : ℂ | z ≠ 0}) (nhds 0)) ∧
  (∀ z ∈ gaussCutPlane,
    fourPointT P M γ μ (-2 / γ) α₁ α₂ α₃ z =
      structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ *
          ‖gaussFMinus H a b c z‖ ^ 2 +
        reflectionR P γ μ α₁ (B α₁) Z *
          structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃ *
            ‖gaussFPlus H a b c z‖ ^ 2) := by
  let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
  let a := 2*(Q γ-α₁)/γ
  let κ := (4/γ)*(Q γ-α₁)
  let N := 2*μ^(-p)/γ*Real.Gamma p
  let C₀ := structureConstant P M γ μ (α₁-2/γ) α₂ α₃
  let D := reflectionR P γ μ α₁ (B α₁) Z *
    structureConstant P M γ μ (2*Q γ-α₁-2/γ) α₂ α₃
  let E := fun z => (∫⁻ ω,
    (∫⁻ x, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)^(-p) ∂P).toReal
  let E₀ := (∫⁻ ω, coulombMass γ (M ω) ![-2/γ,α₁,α₂] ![0,0,1] α₃^(-p) ∂P).toReal
  let L := (a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)*
    (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-2/γ) α₂ α₃^(-(p+a)) ∂P).toReal*
    (∫⁻ ω, twoSidedReflectionMass γ (B α₁) Z ω^a ∂P).toReal
  have hcoeff : N*L = D := by
    /- The independent-maximum coefficient is exactly the inner-limit coefficient. -/
    have hi :
        let p := (α₁ + α₂ + α₃ - 2 / γ - 2 * Q γ) / γ
          let a := reflectionExponent γ α₁
          (a * Real.Gamma (-a) * Real.Gamma (p + a) / Real.Gamma p) *
            reflectionBarR P γ α₁ (B α₁) Z *
            (∫⁻ ω, rho γ (M ω) (2 * Q γ - α₁ - 2 / γ) α₂ α₃ ^ (-(p + a)) ∂P).toReal =
          1 / 2 * μ ^ p * γ * (Real.Gamma p)⁻¹ * reflectionR P γ μ α₁ (B α₁) Z *
            structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃ := by
      dsimp only
      let p := (α₁ + α₂ + α₃ - 2 / γ - 2 * Q γ) / γ
      let a := reflectionExponent γ α₁
      have hp : 0 < p := div_pos (by linarith) hγ
      unfold reflectionR structureConstant
      rw [show sExp γ (2 * Q γ - α₁ - 2 / γ) α₂ α₃ = p + a by
        exact dual_window_zero_mode_order γ α₁ α₂ α₃]
      have hpow : μ ^ p * μ ^ a * μ ^ (-(p + a)) = 1 := by
        rw [← Real.rpow_add hμ, ← Real.rpow_add hμ, add_neg_cancel, Real.rpow_zero]
      grind
    have he : L = 1/2*μ^p*γ*(Real.Gamma p)⁻¹ *
        reflectionR P γ μ α₁ (B α₁) Z *
          structureConstant P M γ μ (2*Q γ-α₁-2/γ) α₂ α₃ := by
      dsimp only at hi
      simp only [reflectionBarR, reflectionExponent, ENNReal.rpow_eq_pow] at hi
      simp only [L, a, p, ← hi]
      ring
    exact he ▸ reflected_prefactor_cancel γ μ p _ _ hγ hμ (div_pos (by linarith) hγ)
  have hT (z : ℂ) :=
    fourPointT_eq_dualKernelMoment P X hX γ hγ hγ₂ M hM μ α₁ α₂ α₃ z
  have hzero : N*E₀ = C₀ := by
    have h2 : 0 < 2/γ := by positivity
    have hz := DOZZ.fourPointT_zero_eq_structureConstant P X M γ μ (2/γ) α₁ α₂ α₃
      hγ hγ₂ hμ (by linarith)
      hα₂ hα₃ (by linarith) hX hM
    conv_rhs => unfold C₀
    rw [← hz]
    unfold fourPointT
    rw [show fourPointSExp γ (-(2/γ)) α₁ α₂ α₃ = p from
      by simpa [neg_div] using fourPointSExp_dual γ α₁ α₂ α₃]
    simp only [N, E₀, ENNReal.rpow_eq_pow, neg_div]
  have hfull : Tendsto (fun z : ℂ =>
      (fourPointT P M γ μ (-2/γ) α₁ α₂ α₃ z-C₀)/‖z‖^κ)
      (𝓝[≠] (0 : ℂ)) (𝓝 D) := by
    have ht := hLimit.const_mul N
    rw [hcoeff] at ht
    apply ht.congr'
    filter_upwards [] with z
    rw [hT, ← hzero]
    ring
  let r : ℂ → ℝ := fun z => fourPointT P M γ μ (-2/γ) α₁ α₂ α₃ z-C₀-D*‖z‖^κ
  dsimp only
  constructor
  · refine ⟨r, ?_, ?_⟩
    · intro z
      ring
    · have ht := hfull.sub_const D
      simp only [sub_self] at ht
      apply ht.congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hn : ‖z‖^κ ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _).ne'
      grind
  · have dual_physical_fusion_coefficient (hκ : (4 / γ) * (Q γ - α₁) < 1) (hX : IsEquatorGFF P X)
        (hM : IsGMCOf P X γ M)
        (hfusion : Tendsto (fun t : ℝ =>
          (fourPointT P M γ μ (-(2 / γ)) α₁ α₂ α₃ (t : ℂ) -
            structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃) /
              t ^ ((4 / γ) * (Q γ - α₁))) (nhdsWithin 0 (Ioi 0)) (nhds D)) :
        let a := gaussParameterA γ (2 / γ) α₁ α₂ α₃
          let b := gaussParameterB γ (2 / γ) α₁ α₂ α₃
          let c := gaussParameterC γ (2 / γ) α₁
          D = structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ * gaussCoefficientRatio a b c ∧
          ∀ z ∈ gaussCutPlane, fourPointT P M γ μ (-(2 / γ)) α₁ α₂ α₃ z =
            structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ * ‖gaussFMinus H a b c z‖ ^ 2 +
              D * ‖gaussFPlus H a b c z‖ ^ 2 := dual_physical_classification_reduction hH P M γ μ α₁ α₂ α₃ D hγ hγ₂
      hαhi hα₂ hα₃ hs hκ
      (DOZZ.degenerateFourPoint_diagonal_classification hH P X M γ μ (2/γ) α₁ α₂ α₃
        hγ hγ₂ hμ (Or.inr rfl) hαhi hα₂ hα₃ hs hX hM) hfusion
    have hray : Tendsto (fun t : ℝ =>
        (fourPointT P M γ μ (-(2/γ)) α₁ α₂ α₃ (t : ℂ)-C₀)/t^κ)
        (𝓝[>] (0 : ℝ)) (𝓝 D) := by
      apply (hfull.comp (by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with t ht
        simpa only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_ne_zero] using ne_of_gt ht)).congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Function.comp_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, neg_div]
    simpa [neg_div] using (dual_physical_fusion_coefficient (hslack₁.trans hξ₂) hX hM hray).2

/-! # Radial comparison of the actual dual inner mass

The source lateral projection and original chaos parameter are retained in
both scalar bounds. This is the deterministic part of the dual inner-limit comparison.
-/

/-! Finite signed cut moments and the last-cut gap for the same reflection witness. -/

/-- Each positive subcritical cut moment has its genuine integrable real representative.
The full reflection mass supplies finiteness; the cut is not replaced by an independent mass. -/
theorem dual_reflection_cut_real_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ α q c : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hα : α < Q γ) (hData : IsReflectionData P γ α B Z)
    (hq0 : 0 ≤ q) (hq : q < 4/γ^2) :
    Integrable (fun ω => (twoSidedReflectionCutMass γ c B Z ω).toReal^q) P ∧
    (∫ ω, (twoSidedReflectionCutMass γ c B Z ω).toReal^q ∂P) =
      (∫⁻ ω, twoSidedReflectionCutMass γ c B Z ω^q ∂P).toReal := by
  have hZ := hData.2.1
  have hm := twoSidedReflectionCutMass_aemeasurable P γ c B Z
    (conditionedPair_aemeasurable P B (Q γ-α) hData.1) hZ.2.2.2.1 hZ.2.2.2.2.1
  have hf :=
    lt_of_le_of_lt (lintegral_mono fun ω => ENNReal.rpow_le_rpow
      (twoSidedReflectionCutMass_le_mass γ c B Z ω) hq0)
      (reflected_reflection_mass_moment_lt_top P γ α q B Z hα hData hq)
  constructor
  · simpa only [ENNReal.toReal_rpow] using
      integrable_toReal_of_lintegral_ne_top (hm.pow_const q) hf.ne
  · simpa only [ENNReal.toReal_rpow] using
      integral_toReal (hm.pow_const q) (ae_lt_top' (hm.pow_const q) hf.ne)

/-- Sending the last-cut level to infinity recovers the finite full reflection moment of the
same witness, with the exponential gap supplied by the Brownian estimate
`DOZZ.reflectionMass_lastCut_bound`. -/
theorem dual_reflection_cut_moment_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ α q : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hα : α < Q γ) (hData : IsReflectionData P γ α B Z)
    (hq0 : 0 < q) (hq : q < 4/γ^2) :
    Tendsto (fun c : ℝ => (∫⁻ ω, twoSidedReflectionCutMass γ c B Z ω^q ∂P).toReal)
      atTop (𝓝 (∫⁻ ω, twoSidedReflectionMass γ B Z ω^q ∂P).toReal) := by
  /- The same supplied reflection witness gives the exponentially small moment gap between
the full mass and every nonnegative last-cut level. -/
  have dual_reflection_cut_moment_gap :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℝ, 0 ≤ c →
        0 ≤ (∫⁻ ω, twoSidedReflectionMass γ B Z ω^q ∂P).toReal-
          (∫⁻ ω, twoSidedReflectionCutMass γ c B Z ω^q ∂P).toReal ∧
        (∫⁻ ω, twoSidedReflectionMass γ B Z ω^q ∂P).toReal-
          (∫⁻ ω, twoSidedReflectionCutMass γ c B Z ω^q ∂P).toReal ≤ C*Real.exp (-γ*c) := by
    obtain ⟨C, hC, hb⟩ := DOZZ.reflectionMass_lastCut_bound P γ hγ hγ₂
      {Q γ-α} {q} isCompact_singleton isCompact_singleton _
      (by
        intro ν hν
        exact mem_singleton_iff.mp hν ▸ ⟨sub_pos.mpr hα,hData.1⟩)
      Z hData.2.1 (fun _ _ => hData.2.2)
      (by grind)
    exact ⟨C,hC,fun c hc => hb _ (mem_singleton _) q (mem_singleton _) c hc⟩
  obtain ⟨C, _, hb⟩ := dual_reflection_cut_moment_gap
  have hscale : Tendsto (fun c : ℝ => γ*c) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hγ).mpr tendsto_id
  have he : Tendsto (fun c => C*Real.exp (-γ*c)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale).const_mul C
  have hgap : Tendsto (fun c =>
      (∫⁻ ω, twoSidedReflectionMass γ B Z ω^q ∂P).toReal-
        (∫⁻ ω, twoSidedReflectionCutMass γ c B Z ω^q ∂P).toReal) atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ he
    · filter_upwards [eventually_ge_atTop 0] with c hc
      exact (hb c hc).1
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with c hc
      exact (hb c hc).2
  have ht := (tendsto_const_nhds (x :=
    (∫⁻ ω, twoSidedReflectionMass γ B Z ω^q ∂P).toReal)).sub hgap
  simpa using ht

/-! Positivity of each literal Williams last-cut mass on the same reflection data. -/

/-! Ordering and measurability of the actual dual Williams last-cut mass. -/

/-- The random last-cut reflection mass is a measurable real observable. -/
theorem dual_williams_cut_real_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (γ α : ℝ) (hα : α < Q γ) (B : Ω → BrownianPath × BrownianPath)
    (Z : Ω → Measure ℝ) (hData : IsReflectionData P γ α B Z) :
    AEMeasurable (fun q : ℝ × Ω =>
      (twoSidedReflectionCutMass γ q.1 B Z q.2).toReal)
      ((brownianMaximumReferenceLaw (Q γ-α)).prod P) := by
  let _ := isProbabilityMeasure_brownianMaximumReferenceLaw (sub_pos.mpr hα)
  exact (actual_cut_mass_joint_aemeasurable P _ γ B Z
    (aemeasurable_of_twoSidedConditioned hData.1) hData.2.1.2.2.2.1
      hData.2.1.2.2.2.2.1).ennreal_toReal

/-! Signed inverse-power comparison for the Williams positive-maximum cutoff. -/

/-- Larger inner masses give smaller signed inverse-power increments. -/
theorem dual_negative_increment_antitone (p A b u v : ℝ)
    (hp : 0 ≤ p) (hA : 0 < A) (hb : 0 ≤ b) (hu : 0 ≤ u) (huv : u ≤ v) :
    (A+b*v)^(-p)-A^(-p) ≤ (A+b*u)^(-p)-A^(-p) := sub_le_sub_right (Real.rpow_le_rpow_of_nonpos
    (by positivity) (add_le_add le_rfl (mul_le_mul_of_nonneg_left huv hb))
      (neg_nonpos.mpr hp)) _

/-- A random cut squeezed between a fixed cut and the full mass gives a signed sandwich.
The only error is the first-order majorant on the bounded-maximum region. -/
theorem dual_negative_increment_sandwich (p A b γ c m J Jc j : ℝ)
    (hp : 0 < p) (hA : 0 < A) (hb : 0 ≤ b) (hγ : 0 ≤ γ)
    (hj : 0 ≤ j) (hjJ : j ≤ J) (hJc : 0 ≤ Jc) (hJcJ : Jc ≤ J)
    (hcut : c ≤ m → Jc ≤ j) :
    (A+b*Real.exp (γ*m)*J)^(-p)-A^(-p) ≤
      (A+b*Real.exp (γ*m)*j)^(-p)-A^(-p) ∧
    (A+b*Real.exp (γ*m)*j)^(-p)-A^(-p) ≤
      (A+b*Real.exp (γ*m)*Jc)^(-p)-A^(-p) +
        (if m < c then p*A^(-p-1)*b*Real.exp (γ*c)*J else 0) := by
  constructor
  · exact dual_negative_increment_antitone p A _ j J
      hp.le hA (by positivity) hj hjJ
  · by_cases hm : m < c
    · rw [ite_eq_left hm]
      have hnonpos := dual_negative_increment_antitone p A (b*Real.exp (γ*m)) 0 j
        hp.le hA (by positivity) le_rfl hj
      simp only [mul_zero, add_zero, sub_self] at hnonpos
      have hbound := reflected_bounded_maximum_increment_bound p A b γ c m J Jc
        hp hA hb hγ hm.le hJc hJcJ
      have hlow := neg_abs_le ((A+b*Real.exp (γ*m)*Jc)^(-p)-A^(-p))
      linarith
    · rw [ite_eq_right hm, add_zero]
      exact dual_negative_increment_antitone p A _ Jc j
        hp.le hA (by positivity) hJc (hcut (le_of_not_gt hm))

end DOZZ.Proofs
