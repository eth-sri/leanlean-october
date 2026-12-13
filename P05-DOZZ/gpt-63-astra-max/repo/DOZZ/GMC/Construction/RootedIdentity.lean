/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Construction.GMCGeneralTiltLimit
public import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency

public section

namespace DOZZ.Proofs

open Filter MeasureTheory Topology
open scoped Distributions _root_.ENNReal

/-! Almost-sure convergence of the field and chaos coordinates under a circle root shift. -/

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory Topology
open scoped BoundedContinuousFunction Distributions _root_.ENNReal _root_.NNReal

/-! Convergence of bounded continuous marked observables under circle-root insertion. -/

/-- The circle-rooted marked expectation converges after integration against any finite root
measure for which the point insertion is almost surely finite. -/
theorem circleRooted_bounded_coordinate_lintegral_tendsto
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (hMmeas : Measurable M)
    (ν : Measure ℂ) [IsFiniteMeasure ν]
    (hRoot : ∀ᵐ u ∂ν, ∀ᵐ ω ∂P, IsFiniteMeasure (gmcRootedMeasure γ u (M ω)))
    (s : Finset gmcTiltCoordinateIndex)
    (φ : BoundedContinuousFunction (∀ _i : {i // i ∈ s}, ℝ) ℝ) :
    Tendsto (fun n : ℕ => ∫⁻ u, ∫⁻ ω, ENNReal.ofReal (φ (gmcTiltFiniteCoordinatePath s
      (fun f => X ω f + γ * circleCross u (n : ℝ) f)
      ((M ω).withDensity (fun x => ENNReal.ofReal
        (Real.exp (γ ^ 2 * ∫ v, gffKernel x v ∂circleMeasure u (n : ℝ))))))) ∂P ∂ν)
      atTop (𝓝 (∫⁻ u, ∫⁻ ω, ENNReal.ofReal (φ (gmcTiltFiniteCoordinatePath s
        (fun f => X ω f + γ * gffRootCovariance u f)
        (gmcRootedMeasure γ u (M ω)))) ∂P ∂ν)) := by
  let _ := hX.1
  let F : ℕ → ℂ × Ω → ℝ≥0∞ := fun n q => ENNReal.ofReal (φ (gmcTiltFiniteCoordinatePath s
    (fun f => X q.2 f + γ * circleCross q.1 (n : ℝ) f)
    ((M q.2).withDensity (fun x => ENNReal.ofReal
      (Real.exp (γ ^ 2 * ∫ v, gffKernel x v ∂circleMeasure q.1 (n : ℝ)))))))
  let G : ℂ × Ω → ℝ≥0∞ := fun q => ENNReal.ofReal (φ (gmcTiltFiniteCoordinatePath s
    (fun f => X q.2 f + γ * gffRootCovariance q.1 f)
    (gmcRootedMeasure γ q.1 (M q.2))))
  have hF (n : ℕ) : Measurable (F n) := by
    /- The one-circle inserted measure is jointly measurable in root and sample. -/
    have measurable_circleRootedMeasure_family :
        Measurable (fun q : ℂ × Ω =>
          (M q.2).withDensity (fun x => ENNReal.ofReal
            (Real.exp (γ ^ 2 * ∫ v, gffKernel x v ∂circleMeasure q.1 (n : ℝ))))) := by
      apply measurable_withDensity_finite_family _
        (hMmeas.comp measurable_snd) (hM.1 ·.2)
        (fun q => ENNReal.ofReal
          (Real.exp (γ ^ 2 * ∫ v, gffKernel q.2 v ∂circleMeasure q.1.1 (n : ℝ))))
      exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul ((measurable_circleRootPotential (n : ℝ)).comp
         
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))
    refine ENNReal.measurable_ofReal.comp (φ.continuous.measurable.comp ((measurable_gmcTiltFiniteCoordinatePath s).comp
      (Measurable.prodMk ?_ (measurable_circleRootedMeasure_family))))
    rw [measurable_pi_iff]
    intro f
    exact ((hX.2 f).1.comp measurable_snd).add
      (measurable_const.mul ((measurable_circleCross_center (n : ℝ) f).comp measurable_fst))
  have hbound (n : ℕ) (q : ℂ × Ω) : F n q ≤ ENNReal.ofReal ‖φ‖ := by
    apply ENNReal.ofReal_le_ofReal
    exact (le_abs_self _).trans (φ.norm_coe_le_norm _)
  have hlim : ∀ᵐ u ∂ν, Tendsto (fun n => ∫⁻ ω, F n (u, ω) ∂P) atTop
      (𝓝 (∫⁻ ω, G (u, ω) ∂P)) := by
    filter_upwards [hRoot] with u hu
    apply tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal ‖φ‖)
    · fun_prop
    · intro n
      exact ae_of_all _ fun ω => hbound n (u, ω)
    · simp
    · have ae_circleRootedCoordinatePath_tendsto :
          ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => gmcTiltCoordinatePath
            (fun f => X ω f + γ * circleCross u (n : ℝ) f)
            ((M ω).withDensity (fun x => ENNReal.ofReal
              (Real.exp (γ ^ 2 * ∫ v, gffKernel x v ∂circleMeasure u (n : ℝ))))))
            atTop (𝓝 (gmcTiltCoordinatePath
              (fun f => X ω f + γ * gffRootCovariance u f)
              (gmcRootedMeasure γ u (M ω)))) := by
        filter_upwards [hu, gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ2 M hM u]
          with ω hfinite hAtom
        let _ := hfinite
        apply tendsto_pi_nhds.mpr
        intro i
        cases i with
        | inl f =>
          exact tendsto_const_nhds.add
            (((circleCross_tendsto_gffRootCovariance u f).comp
              (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).const_mul γ)
        | inr j =>
          exact (ENNReal.continuousAt_toReal
            (measure_ne_top (gmcRootedMeasure γ u (M ω)) (gmcTiltCoordinateSet j))).tendsto.comp
              (circleRootedMeasure_mass_tendsto γ u (M ω) hAtom hfinite _ (by
                cases j with
                | none => exact MeasurableSet.univ
                | some j => exact gmcLowerBox_measurableSet j))
      filter_upwards [ae_circleRootedCoordinatePath_tendsto]
        with ω hω
      apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      apply φ.continuous.continuousAt.tendsto.comp
      apply tendsto_pi_nhds.mpr
      intro i
      exact (tendsto_pi_nhds.mp hω) i.1
  apply tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal ‖φ‖)
  · intro n
    exact (hF n).lintegral_prod_right'
  · intro n
    exact ae_of_all _ fun u => by
      refine le_of_le_of_eq (lintegral_mono fun ω => hbound n (u, ω)) ?_
      simp
  · simp only [lintegral_const]
    finiteness
  · exact hlim

/-! The rooted identity for bounded continuous marks of finitely many determining coordinates. -/

/-! Rooted laws of the determining field and measure coordinates. -/

/-- The point-rooted field and chaos coordinate path is jointly measurable. -/
theorem measurable_pointRootedCoordinatePath
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (M : Ω → Measure ℂ)
    (hMmeas : Measurable M) (hfinite : ∀ ω, IsFiniteMeasure (M ω)) :
    Measurable (fun q : ℂ × Ω => gmcTiltCoordinatePath
      (fun f => X q.2 f + γ * gffRootCovariance q.1 f)
      (gmcRootedMeasure γ q.1 (M q.2))) := by
  refine measurable_gmcTiltCoordinatePath.comp
    (Measurable.prodMk ?_ (measurable_gmcRootedMeasure_family M hMmeas hfinite γ))
  rw [measurable_pi_iff]
  intro f
  exact ((hX.2 f).1.comp measurable_snd).add
    (measurable_const.mul ((gffRootCovariance_continuous f).measurable.comp measurable_fst))

/-- The finite-dimensional rooted marked law on a bounded root set. -/
theorem rooted_finite_coordinate_law
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (hMmeas : Measurable M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (A : Set ℂ) (hA : MeasurableSet A) (R : ℝ)
    (hAR : A ⊆ Metric.closedBall 0 R)
    (hRoot : ∀ᵐ u ∂gmcReferenceMeasure.restrict A,
      ∀ᵐ ω ∂P, IsFiniteMeasure (gmcRootedMeasure γ u (M ω)))
    (s : Finset gmcTiltCoordinateIndex) :
    Measure.map (fun ω => gmcTiltFiniteCoordinatePath s (fun f => X ω f) (M ω))
      (P.withDensity (fun ω => M ω A)) =
    Measure.map (fun q : ℂ × Ω => gmcTiltFiniteCoordinatePath s
      (fun f => X q.2 f + γ * gffRootCovariance q.1 f)
      (gmcRootedMeasure γ q.1 (M q.2))) ((gmcReferenceMeasure.restrict A).prod P) := by
  let _ := hX.1
  let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
  have hmass : Measurable (fun ω => M ω A) := (Measure.measurable_coe hA).comp hMmeas
  have hmean : (∫⁻ ω, M ω A ∂P) ≠ ⊤ := by
    exact equatorGFF_GMC_intensity P X hX γ hγ hγ2 M hM A hA ▸ measure_ne_top _ _
  let _ := isFiniteMeasure_withDensity hmean
  have hl : Measurable (fun ω => gmcTiltFiniteCoordinatePath s (fun f => X ω f) (M ω)) :=
    (measurable_gmcTiltFiniteCoordinatePath s).comp
      ((measurable_pi_iff.mpr fun f => (hX.2 f).1).prodMk hMmeas)
  have hr : Measurable (fun q : ℂ × Ω => gmcTiltFiniteCoordinatePath s
      (fun f => X q.2 f + γ * gffRootCovariance q.1 f)
      (gmcRootedMeasure γ q.1 (M q.2))) := by
    rw [measurable_pi_iff]
    exact fun i => (measurable_pi_apply i.1).comp
      (measurable_pointRootedCoordinatePath P X hX γ M hMmeas hM.1)
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro φ
  rw [lintegral_map (by fun_prop) hl, lintegral_map (by fun_prop) hr,
    lintegral_withDensity_eq_lintegral_mul _ hmass (by fun_prop)]
  have hj : AEMeasurable (fun q => (φ (gmcTiltFiniteCoordinatePath s
      (fun f => X q.2 f + γ * gffRootCovariance q.1 f)
      (gmcRootedMeasure γ q.1 (M q.2))) : ℝ≥0∞))
      ((gmcReferenceMeasure.restrict A).prod P) := by
    exact (measurable_coe_nnreal_ennreal.comp (φ.continuous.measurable.comp hr)).aemeasurable
  rw [lintegral_prod _ hj]
  let ψ := φ.comp ((↑) : ℝ≥0 → ℝ) NNReal.isometry_coe.lipschitzWith
  /- On a bounded root set where point insertion is finite almost surely, rooting agrees with
singular insertion for every nonnegative bounded continuous finite-coordinate mark. -/
  have heq :
      (∫⁻ ω, ENNReal.ofReal (ψ (gmcTiltFiniteCoordinatePath s (X ω) (M ω))) *
          M ω A ∂P) =
        ∫⁻ u in A, ∫⁻ ω, ENNReal.ofReal (ψ (gmcTiltFiniteCoordinatePath s
          (fun f => X ω f + γ * gffRootCovariance u f)
          (gmcRootedMeasure γ u (M ω)))) ∂P ∂gmcReferenceMeasure := by
    let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
    let mark : Ω → ℝ := fun ω => ψ (gmcTiltFiniteCoordinatePath s (X ω) (M ω))
    have hmark : Measurable mark := by
      exact ψ.continuous.measurable.comp
        ((measurable_gmcTiltFiniteCoordinatePath s).comp ((measurable_pi_iff.mpr fun f => (hX.2 f).1).prodMk hMmeas))
    let H : ℂ → (TestFn → ℝ) → Measure ℂ → ℝ≥0∞ := fun u q μ =>
      A.indicator (fun _ => ENNReal.ofReal (ψ (gmcTiltFiniteCoordinatePath s q μ))) u
    have heq (n : ℕ) :
        (∫⁻ ω, ENNReal.ofReal (mark ω) * regularizedGMC P Xc γ (n : ℝ) ω A ∂P) =
        ∫⁻ u in A, ∫⁻ ω, ENNReal.ofReal (ψ (gmcTiltFiniteCoordinatePath s
          (fun f => X ω f + γ * circleCross u n f)
          ((M ω).withDensity (fun x => ENNReal.ofReal
            (Real.exp (γ ^ 2 * ∫ v, gffKernel x v ∂circleMeasure u n)))))) ∂P
          ∂gmcReferenceMeasure := by
      have ht := regularizedGMC_integrated_rooted_limiting_mark_identity
        P X hX γ hγ hγ2 M hM hMmeas Xc hXc (n : ℝ) H ((ENNReal.measurable_ofReal.comp (ψ.continuous.measurable.comp
          ((measurable_gmcTiltFiniteCoordinatePath s).comp measurable_snd))).indicator
            (hA.preimage measurable_fst))
      have hl : (∫⁻ ω, ∫⁻ u, H u (fun f => X ω f) (M ω)
          ∂regularizedGMC P Xc γ (n : ℝ) ω ∂P) =
          ∫⁻ ω, ENNReal.ofReal (mark ω) * regularizedGMC P Xc γ (n : ℝ) ω A ∂P := by
        apply lintegral_congr
        intro ω
        exact lintegral_indicator_const hA _
      have hr : (∫⁻ u, ∫⁻ ω, H u (fun f => X ω f + γ * circleCross u n f)
          ((M ω).withDensity (fun x => ENNReal.ofReal
            (Real.exp (γ ^ 2 * ∫ v, gffKernel x v ∂circleMeasure u n)))) ∂P
          ∂gmcReferenceMeasure) =
          ∫⁻ u in A, ∫⁻ ω, ENNReal.ofReal (ψ (gmcTiltFiniteCoordinatePath s
            (fun f => X ω f + γ * circleCross u n f)
            ((M ω).withDensity (fun x => ENNReal.ofReal
              (Real.exp (γ ^ 2 * ∫ v, gffKernel x v ∂circleMeasure u n)))))) ∂P
            ∂gmcReferenceMeasure := by
        rw [← lintegral_indicator hA]
        apply lintegral_congr
        intro u
        by_cases hu : u ∈ A
        · simp [H, Set.indicator_of_mem hu]
        · simp [H, Set.indicator_of_notMem hu]
      exact hl.symm.trans (ht.trans hr)
    have hr := circleRooted_bounded_coordinate_lintegral_tendsto
      P X hX γ hγ hγ2 M hM hMmeas (gmcReferenceMeasure.restrict A) hRoot s ψ
    exact tendsto_nhds_unique (regularizedGMC_bounded_mass_mark_lintegral_tendsto
      P X hX γ hγ hγ2 M hM Xc hXc A hA R hAR mark hmark.aestronglyMeasurable
      (fun ω => (fun q => (φ q).coe_nonneg) _) ‖ψ‖ (norm_nonneg _)
      (fun ω => ψ.norm_coe_le_norm _)) (by simpa [heq] using hr)
  simpa only [ψ, BoundedContinuousFunction.comp_apply, ENNReal.ofReal_coe_nnreal,
    Pi.mul_apply, mul_comm] using heq

/-- Finite measures on a product sigma algebra are determined by all finite-coordinate maps. -/
theorem measure_eq_of_finite_coordinate_map_eq
    {ι : Type*} (μ ν : Measure (ι → ℝ)) [IsFiniteMeasure μ]
    (h : ∀ s : Finset ι, Measure.map (fun q : ι → ℝ => fun i : {i // i ∈ s} => q i.1) μ =
      Measure.map (fun q : ι → ℝ => fun i : {i // i ∈ s} => q i.1) ν) : μ = ν := by
  let C := measurableCylinders (fun _ : ι => ℝ)
  have hC : ∀ A ∈ C, μ A = ν A := by
    intro A hA
    obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders A).mp hA
    have hm : Measurable (fun q : ι → ℝ => fun i : {i // i ∈ s} => q i.1) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply _
    have heq := congrArg (· S) (h s)
    rw [Measure.map_apply hm hS, Measure.map_apply hm hS] at heq
    exact heq
  exact ext_of_generate_finite C
    (generateFrom_measurableCylinders).symm
    isPiSystem_measurableCylinders hC
    (hC Set.univ (univ_mem_measurableCylinders _))

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace Topology
open scoped Distributions _root_.ENNReal _root_.NNReal

/-! The law of the root together with all determining field and chaos coordinates. -/

/-- Including the root in the full coordinate law permits arbitrary measurable root-dependent
observables on every bounded root set with almost surely finite insertion. -/
theorem rooted_joint_coordinate_law
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (hMmeas : Measurable M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (B : Set ℂ) (hB : MeasurableSet B) (R : ℝ)
    (hBR : B ⊆ Metric.closedBall 0 R)
    (hRoot : ∀ᵐ u ∂gmcReferenceMeasure.restrict B,
      ∀ᵐ ω ∂P, IsFiniteMeasure (gmcRootedMeasure γ u (M ω))) :
    P.bind (fun ω => Measure.map
      (fun u => (u, gmcTiltCoordinatePath (X ω) (M ω))) ((M ω).restrict B)) =
    Measure.map (fun q => (q.1, gmcTiltCoordinatePath
      (fun f => X q.2 f + γ * gffRootCovariance q.1 f)
      (gmcRootedMeasure γ q.1 (M q.2)))) ((gmcReferenceMeasure.restrict B).prod P) := by
  /- The complete determining-coordinate law on a bounded root set, without restricting the
observable to finitely many coordinates. -/
  have rooted_full_coordinate_law (A : Set ℂ) (hA : MeasurableSet A) (R : ℝ)
      (hAR : A ⊆ Metric.closedBall 0 R)
      (hRoot : ∀ᵐ u ∂gmcReferenceMeasure.restrict A,
        ∀ᵐ ω ∂P, IsFiniteMeasure (gmcRootedMeasure γ u (M ω))) :
      Measure.map (fun ω => gmcTiltCoordinatePath (fun f => X ω f) (M ω))
          (P.withDensity (fun ω => M ω A)) =
        Measure.map (fun q => gmcTiltCoordinatePath
          (fun f => X q.2 f + γ * gffRootCovariance q.1 f)
          (gmcRootedMeasure γ q.1 (M q.2))) ((gmcReferenceMeasure.restrict A).prod P) := by
    let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
    let _ := isFiniteMeasure_withDensity (equatorGFF_GMC_intensity P X hX γ hγ hγ2 M hM A hA ▸ measure_ne_top _ _)
    have hl : Measurable (fun ω => gmcTiltCoordinatePath (fun f => X ω f) (M ω)) :=
      measurable_gmcTiltCoordinatePath.comp
        ((measurable_pi_iff.mpr fun f => (hX.2 f).1).prodMk hMmeas)
    have hr := measurable_pointRootedCoordinatePath P X hX γ M hMmeas hM.1
    apply measure_eq_of_finite_coordinate_map_eq
    intro s
    have hm : Measurable (fun q : gmcTiltCoordinateIndex → ℝ =>
        fun i : {i // i ∈ s} => q i.1) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply _
    rw [Measure.map_map hm hl, Measure.map_map hm hr]
    exact rooted_finite_coordinate_law P X hX γ hγ hγ2 M hM hMmeas
      Xc hXc A hA R hAR hRoot s
  let _ := hX.1
  let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
  let leftPath : Ω → gmcTiltCoordinateIndex → ℝ := fun ω =>
    gmcTiltCoordinatePath (X ω) (M ω)
  let rightPath : ℂ × Ω → gmcTiltCoordinateIndex → ℝ := fun q =>
    gmcTiltCoordinatePath (fun f => X q.2 f + γ * gffRootCovariance q.1 f)
      (gmcRootedMeasure γ q.1 (M q.2))
  have hl := measurable_gmcTiltCoordinatePath.comp
    ((measurable_pi_iff.mpr fun f => (hX.2 f).1).prodMk hMmeas)
  have hr := measurable_pointRootedCoordinatePath P X hX γ M hMmeas hM.1
  have hres : Measurable (fun ω => (M ω).restrict B) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp_rw [Measure.restrict_apply hA]
    exact (Measure.measurable_coe (hA.inter hB)).comp hMmeas
  have hfin (ω : Ω) : IsFiniteMeasure ((M ω).restrict B) := by
    let _ := hM.1 ω
    infer_instance
  let _ := isFiniteMeasure_bind_markedMeasure P _ hres hfin leftPath hl (by
    simp only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      equatorGFF_GMC_intensity P X hX γ hγ hγ2 M hM B hB]
    exact measure_lt_top _ _)
  apply Measure.ext_prod
  intro A D hA hD
  rw [bind_markedMeasure_apply_prod P _ hres hfin leftPath hl A hA D hD]
  conv_lhs => lhs; rhs; rhs; equals (M · (A ∩ B)) =>
    funext ω
    exact Measure.restrict_apply hA
  rw [congrArg (fun μ : Measure (gmcTiltCoordinateIndex → ℝ) => μ D) (rooted_full_coordinate_law (A ∩ B) (hA.inter hB) R (Set.inter_subset_right.trans hBR) (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hRoot)),
    Measure.map_apply hr hD, Measure.map_apply (measurable_fst.prodMk hr) (hA.prod hD),
    ← Measure.restrict_restrict hA, Measure.restrict_prod_eq_prod_univ,
    Measure.restrict_apply (hr hD)]
  congr 1
  grind

/-! The arbitrary measurable rooted identity on bounded root sets. -/

/-! Whole-plane exhaustion of the measurable rooted identity. -/

/-- For a measurable GMC version, point-insertion finiteness for reference-almost every root
is the only remaining input to the full rooted identity. -/
theorem rooted_GMC_identity_of_ae_root_finite_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (hMmeas : Measurable M)
    (hRoot : ∀ᵐ u ∂gmcReferenceMeasure,
      ∀ᵐ ω ∂P, IsFiniteMeasure (gmcRootedMeasure γ u (M ω)))
    (H : ℂ → (TestFn → ℝ) → Measure ℂ → ℝ≥0∞)
    (hH : Measurable (fun q : ℂ × ((TestFn → ℝ) × Measure ℂ) => H q.1 q.2.1 q.2.2)) :
    (∫⁻ ω, ∫⁻ u, H u (X ω) (M ω) ∂M ω ∂P) =
      ∫⁻ u, ∫⁻ ω, H u (fun f => X ω f + γ * gffRootCovariance u f)
        (gmcRootedMeasure γ u (M ω)) ∂P ∂gmcReferenceMeasure := by
  obtain ⟨Xc, hXc, _⟩ := hM.2
  let B : ℕ → Set ℂ := fun n => Metric.closedBall 0 n
  have hB (n : ℕ) : MeasurableSet (B n) := measurableSet_closedBall
  have hmono : Monotone B := fun i j hij => Metric.closedBall_subset_closedBall (by exact_mod_cast hij)
  have hcover : ⋃ n, B n = Set.univ := Metric.iUnion_closedBall_nat _
  have hmeas (n : ℕ) : Measurable (fun ω => ∫⁻ u in B n, H u (fun f => X ω f) (M ω) ∂M ω) := by
    convert measurable_lintegral_finite_family M hMmeas hM.1
      (fun q => (B n).indicator (fun u => H u (X q.1) (M q.1)) q.2)
      ((hH.comp (measurable_snd.prodMk
        (((measurable_pi_iff.mpr fun f => (hX.2 f).1).comp measurable_fst).prodMk (hMmeas.comp measurable_fst)))).indicator ((hB n).preimage measurable_snd)) using 1
    funext ω
    exact (lintegral_indicator (hB n) _).symm
  have hleft (ω : Ω) : (∫⁻ u, H u (X ω) (M ω) ∂M ω) =
      ⨆ n, ∫⁻ u in B n, H u (X ω) (M ω) ∂M ω := by
    simpa only [hcover, Measure.restrict_univ] using
      (setLIntegral_iUnion_of_directed
        _ hmono.directed_le)
  have hright : (∫⁻ u, ∫⁻ ω, H u (fun f => X ω f + γ * gffRootCovariance u f)
      (gmcRootedMeasure γ u (M ω)) ∂P ∂gmcReferenceMeasure) =
      ⨆ n, ∫⁻ u in B n, ∫⁻ ω, H u (fun f => X ω f + γ * gffRootCovariance u f)
        (gmcRootedMeasure γ u (M ω)) ∂P ∂gmcReferenceMeasure := by
    simpa only [hcover, Measure.restrict_univ] using
      (setLIntegral_iUnion_of_directed
        _ hmono.directed_le)
  simp_rw [hleft]
  rw [lintegral_iSup hmeas, hright]
  · have rooted_GMC_identity_on_bounded_set (B : Set ℂ) (hB : MeasurableSet B) (R : ℝ)
        (hBR : B ⊆ Metric.closedBall 0 R)
        (hRoot : ∀ᵐ u ∂gmcReferenceMeasure.restrict B,
          ∀ᵐ ω ∂P, IsFiniteMeasure (gmcRootedMeasure γ u (M ω)))
        (H : ℂ → (TestFn → ℝ) → Measure ℂ → ℝ≥0∞)
        (hH : Measurable (fun q : ℂ × ((TestFn → ℝ) × Measure ℂ) => H q.1 q.2.1 q.2.2)) :
        (∫⁻ ω, ∫⁻ u in B, H u (X ω) (M ω) ∂M ω ∂P) =
          ∫⁻ u in B, ∫⁻ ω, H u (fun f => X ω f + γ * gffRootCovariance u f)
            (gmcRootedMeasure γ u (M ω)) ∂P ∂gmcReferenceMeasure := by
      let _ := hX.1
      let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
      obtain ⟨K, hK, hfactor⟩ := rooted_observable_factors_through_coordinates H hH
      let leftPath : Ω → gmcTiltCoordinateIndex → ℝ := fun ω =>
        gmcTiltCoordinatePath (X ω) (M ω)
      let rightPath : ℂ × Ω → gmcTiltCoordinateIndex → ℝ := fun q =>
        gmcTiltCoordinatePath (fun f => X q.2 f + γ * gffRootCovariance q.1 f)
          (gmcRootedMeasure γ q.1 (M q.2))
      have hr := measurable_pointRootedCoordinatePath P X hX γ M hMmeas hM.1
      have hfin (ω : Ω) : IsFiniteMeasure ((M ω).restrict B) := by
        let _ := hM.1 ω
        infer_instance
      trans ∫⁻ p, K p ∂P.bind (fun ω => Measure.map (fun u => (u, leftPath ω)) ((M ω).restrict B))
      · trans ∫⁻ ω, ∫⁻ u in B, K (u, leftPath ω) ∂M ω ∂P
        · apply lintegral_congr
          intro ω
          apply lintegral_congr
          intro u
          exact hfactor u _ _ (hM.1 ω)
        rw [Measure.lintegral_bind (measurable_markedMeasure_family _ (by
          apply Measure.measurable_of_measurable_coe
          intro A hA
          simp_rw [Measure.restrict_apply hA]
          exact (Measure.measurable_coe (hA.inter hB)).comp hMmeas) hfin leftPath (measurable_gmcTiltCoordinatePath.comp
          ((measurable_pi_iff.mpr fun f => (hX.2 f).1).prodMk hMmeas))).aemeasurable hK.aemeasurable]
        apply lintegral_congr
        intro ω
        exact (lintegral_map hK (show Measurable (fun u => (u, leftPath ω)) from
          measurable_id.prodMk measurable_const)).symm
      rw [rooted_joint_coordinate_law P X hX γ hγ hγ2 M hM hMmeas
      Xc hXc B hB R hBR hRoot]
      trans ∫⁻ u in B, ∫⁻ ω, K (u, rightPath (u, ω)) ∂P ∂gmcReferenceMeasure
      · rw [lintegral_map hK (show Measurable (fun q : ℂ × Ω => (q.1, rightPath q)) from
          measurable_fst.prodMk hr)]
        exact lintegral_prod _ (hK.comp (measurable_fst.prodMk hr)).aemeasurable
      apply lintegral_congr_ae
      filter_upwards [hRoot] with u hu
      apply lintegral_congr_ae
      filter_upwards [hu] with ω hω
      exact (hfactor u _ _ hω).symm
    apply congrArg
    funext n
    exact rooted_GMC_identity_on_bounded_set _ (hB n) _ Set.Subset.rfl (ae_restrict_of_ae hRoot) H hH
  · intro i j hij ω
    exact lintegral_mono' (Measure.restrict_mono (hmono hij) le_rfl) le_rfl

/-! All-root finiteness from sharp small-ball bounds, including the unit-circle boundary. -/

private theorem rooted_density_le_local_weighted_bound
    (γ : ℝ) (hγ : 0 < γ) (u : ℂ) (r : ℝ) (hr : 0 < r)
    (x : ℂ) :
    ENNReal.ofReal (Real.exp (γ ^ 2 * gffKernel u x)) ≤
      ENNReal.ofReal ((normPlus u * (1 + ‖u‖ + r)) ^ (γ ^ 2)) *
      (Metric.ball u r).indicator
        (fun y => ENNReal.rpow (ENNReal.ofReal ‖y - u‖) (-γ ^ 2)) x +
      ENNReal.ofReal
        ((normPlus u * (1 + (1 + ‖u‖) / r)) ^ (γ ^ 2)) := by
  let K : ℝ := normPlus u * (1 + (1 + ‖u‖) / r)
  have huPlus : 0 < normPlus u := by
    unfold normPlus
    positivity
  have hK : 0 < K := by
    positivity
  by_cases hxBall : x ∈ Metric.ball u r
  · rw [Set.indicator_of_mem hxBall]
    by_cases hxu : x = u
    · subst x
      simp [ENNReal.zero_rpow_of_neg, show -γ ^ 2 < 0 by nlinarith,
        ENNReal.mul_top, ENNReal.ofReal_eq_zero, Real.rpow_pos_of_pos,
        show 0 < normPlus u * (1 + ‖u‖ + r) by positivity]
    · have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hxu)
      have hx : normPlus x ≤ 1 + ‖u‖ + r := by
        apply max_le
        · linarith [norm_nonneg u]
        · have ht := norm_add_le (x - u) u
          rw [sub_add_cancel] at ht
          have hb := hxBall
          simp [Metric.mem_ball, dist_eq_norm] at hb
          linarith
      have hxpos : 0 < normPlus x := by unfold normPlus; positivity
      conv_lhs => rhs; equals (normPlus u * normPlus x) ^ (γ ^ 2) * ‖x - u‖ ^ (-γ ^ 2) =>
        rw [Real.rpow_def_of_pos (mul_pos huPlus hxpos), Real.rpow_def_of_pos hd,
          ← Real.exp_add, gffKernel, Real.log_mul huPlus.ne' hxpos.ne', norm_sub_rev]
        congr 1
        ring
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
        ← ENNReal.ofReal_rpow_of_pos hd]
      apply le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left hx huPlus.le) (sq_nonneg γ))) le_rfl)
      simp
  · have hdist : r ≤ ‖x - u‖ := by
      have hnot := hxBall
      exact le_of_not_gt (by simpa [dist_eq_norm] using hnot)
    have hnormX : ‖x‖ ≤ ‖u‖ + ‖x - u‖ := by
      refine le_of_eq_of_le (b := ‖(x - u) + u‖) ?_ ?_
      · congr 1; abel
      refine le_of_le_of_eq (norm_add_le _ _) ?_
      ring
    have hplusX : normPlus x ≤ 1 + ‖u‖ + ‖x - u‖ := by
      apply max_le
      · linarith [norm_nonneg u, norm_nonneg (x - u)]
      · linarith
    have hfactor : 1 + ‖u‖ ≤ (‖x - u‖ / r) * (1 + ‖u‖) := by
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right ((one_le_div hr).2 hdist) (by positivity))
      ring
    have hplusBound : normPlus x ≤ ‖x - u‖ * (1 + (1 + ‖u‖) / r) := by
      grind
    have hdistPos := lt_of_lt_of_le hr hdist
    have hratioPos : 0 < normPlus u * normPlus x / ‖x - u‖ :=
      div_pos (mul_pos huPlus (by unfold normPlus; positivity)) hdistPos
    have hkernel : gffKernel u x =
        Real.log (normPlus u * normPlus x / ‖x - u‖) := by
      have hu0 := huPlus.ne'
      have hx0 : normPlus x ≠ 0 := by
        unfold normPlus
        positivity
      rw [gffKernel, show ‖u - x‖ = ‖x - u‖ by simp [norm_sub_rev]]
      refine Eq.trans ?_ (Real.log_div (mul_ne_zero hu0 hx0) hdistPos.ne').symm
      rw [Real.log_mul hu0 hx0]
      ring
    have hkernelBound : gffKernel u x ≤ Real.log K := by refine hkernel ▸ Real.log_le_log hratioPos ?_
                                                         have hdistPos : 0 < ‖x - u‖ := lt_of_lt_of_le hr hdist
                                                         apply (div_le_iff₀ hdistPos).2
                                                         refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hplusBound huPlus.le) ?_
                                                         ring
    simpa [hxBall] using ENNReal.ofReal_le_ofReal (by
      rw [Real.rpow_def_of_pos hK]
      convert Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hkernelBound (sq_nonneg γ)) using 2
      symm
      ring)

/-- Local insertion control implies finite rooted mass at an arbitrary root. -/
theorem isFiniteMeasure_rooted_of_local_mass_any_root
    (γ : ℝ) (hγ : 0 < γ) (u : ℂ) (r : ℝ) (hr : 0 < r)
    (μ : Measure ℂ) (hμ : IsFiniteMeasure μ)
    (hlocal : weightedGmcBallMass γ μ γ u r < ⊤) :
    IsFiniteMeasure (gmcRootedMeasure γ u μ) := by
  have hinsertionBase : Measurable (ENNReal.ofReal ‖· - u‖) := by
    fun_prop
  have hinsertion : Measurable (fun x =>
      ENNReal.rpow (ENNReal.ofReal ‖x - u‖) (-γ ^ 2)) :=
    ENNReal.continuous_rpow_const.measurable.comp hinsertionBase
  have hinsertionLocal : Measurable ((Metric.ball u r).indicator
        (fun y => ENNReal.rpow (ENNReal.ofReal ‖y - u‖) (-γ ^ 2))) :=
    hinsertion.indicator Metric.isOpen_ball.measurableSet
  let C := ENNReal.ofReal
    ((normPlus u * (1 + (1 + ‖u‖) / r)) ^ (γ ^ 2))
  let A := ENNReal.ofReal ((normPlus u * (1 + ‖u‖ + r)) ^ (γ ^ 2))
  have htotalBound :
      ∫⁻ x, ENNReal.ofReal (Real.exp (γ ^ 2 * gffKernel u x)) ∂μ ≤
        A * weightedGmcBallMass γ μ γ u r + C * μ Set.univ := by
    refine le_of_le_of_eq (lintegral_mono (rooted_density_le_local_weighted_bound γ hγ u r hr)) ?_
    rw [lintegral_add_left (show Measurable (fun x => A * (Metric.ball u r).indicator
        (fun y => ENNReal.rpow (ENNReal.ofReal ‖y - u‖) (-γ ^ 2)) x) from
        measurable_const.mul hinsertionLocal),
      lintegral_const_mul _ hinsertionLocal, lintegral_indicator
      Metric.isOpen_ball.measurableSet, lintegral_const, weightedGmcBallMass]
    congr 2
    apply lintegral_congr
    intro x
    ring
  exact isFiniteMeasure_withDensity (lt_of_le_of_lt htotalBound (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlocal, (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ.measure_univ_lt_top)⟩)).ne

/-- The inserted chaos measure is almost surely finite for every deterministic root. -/
theorem equatorGFF_rooted_measure_finite
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (u : ℂ) :
    ∀ᵐ ω ∂P, IsFiniteMeasure (gmcRootedMeasure γ u (M ω)) := by
  /- Every root has a finite local insertion mass, including roots on the unit circle. -/
  have ae_weighted_mass_finite_at_every_root : ∀ᵐ ω ∂P, weightedGmcBallMass γ (M ω) γ u (1 / 8) < ⊤ := by
    let : IsProbabilityMeasure P := hX.1
    obtain ⟨p, hp, hp1, hpRange⟩ := exists_subunit_order_below_gamma_insertion hγ hγ2
    let ξ := 2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2
    obtain ⟨C, hC, hball⟩ := gmc_ball_moment_sharp_upper_center P X hX γ hγ hγ2 M hM u p
      (lt_of_lt_of_le hpRange (min_le_left _ _))
    have hmoment := rooted_local_moment_of_ball_upper P M
      (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM)
      γ γ p ξ C (1 / 8) u hγ hγ hp (by norm_num) hp1 (by norm_num) (by
        have hs := weightedGmcMomentExponent_pos_of_sharp_range hγ hp hpRange
        have hid : γ * (Q γ - γ) * p - γ ^ 2 * p ^ 2 / 2 = ξ - γ * γ * p := by
          dsimp [ξ, Q]
          field_simp [ne_of_gt hγ]
          ring
        rwa [hid] at hs) hball
    let f := (Metric.ball u (1 / 8)).indicator
      (fun x => ENNReal.rpow (ENNReal.ofReal ‖x - u‖) (-γ * γ))
    have hf : Measurable f := by
      apply Measurable.indicator
      · exact ENNReal.continuous_rpow_const.measurable.comp
          (ENNReal.measurable_ofReal.comp (by fun_prop))
      · exact Metric.isOpen_ball.measurableSet
    obtain ⟨N, hN, _, hMN⟩ := equatorGFF_GMC_measurable_version P X hX γ hγ hγ2 M hM
    filter_upwards [(ae_lt_top' (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable (by
      apply ((Measure.measurable_lintegral hf).comp hN).aemeasurable.congr
      filter_upwards [hMN] with ω hω
      rw [weightedGmcBallMass, ← lintegral_indicator Metric.isOpen_ball.measurableSet, hω]
      rfl))
      hmoment.ne)] with ω hω
    by_contra hn
    change weightedGmcBallMass γ (M ω) γ u (1 / 8) ^ p < ⊤ at hω
    rw [top_unique (not_lt.mp hn), ENNReal.top_rpow_of_pos hp] at hω
    grind
  filter_upwards [ae_weighted_mass_finite_at_every_root] with ω hω
  exact isFiniteMeasure_rooted_of_local_mass_any_root γ hγ u _ (by norm_num)
    _ (hM.1 ω) hω

/-! The rooted identity for all nonnegative measurable observables. -/

/-- The exact rooted identity, using almost sure finiteness at every deterministic root. -/
theorem _root_.DOZZ.equatorGFF_rooted_GMC_identity
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M)
    (H : ℂ → (TestFn → ℝ) → Measure ℂ → ℝ≥0∞)
    (hH : Measurable (fun q : ℂ × ((TestFn → ℝ) × Measure ℂ) =>
      H q.1 q.2.1 q.2.2)) :
    (∫⁻ ω, ∫⁻ u, H u (X ω) (M ω) ∂M ω ∂P) =
      ∫⁻ u, ∫⁻ ω, H u (fun f => X ω f + γ * gffRootCovariance u f)
        (gmcRootedMeasure γ u (M ω)) ∂P ∂gmcReferenceMeasure := by
  /- For every GMC version, the whole-plane rooted identity is reduced to point-insertion
  finiteness for reference-almost every root. No measurability assumption on the version remains. -/
  obtain ⟨N, hNmeas, hNfinite, hMN⟩ := equatorGFF_GMC_measurable_version P X hX γ hγ hγ2 M hM
  trans ∫⁻ ω, ∫⁻ u, H u (X ω) (N ω) ∂N ω ∂P
  · apply lintegral_congr_ae
    filter_upwards [hMN] with ω hω
    rw [hω]
  rw [rooted_GMC_identity_of_ae_root_finite_measurable P X hX γ hγ hγ2 N (by
    obtain ⟨Xc, hXc, hconv⟩ := hM.2
    refine ⟨hNfinite, Xc, hXc, fun f => ?_⟩
    apply TendstoInMeasure.congr_right _ (hconv f)
    filter_upwards [hMN] with ω hω
    rw [hω]) hNmeas (by
    filter_upwards [(ae_of_all gmcReferenceMeasure fun u =>
      equatorGFF_rooted_measure_finite P X hX γ hγ hγ2 M hM u)] with u hu
    filter_upwards [hu, hMN] with ω hω heq
    rwa [← heq]) H hH]
  apply lintegral_congr
  intro u
  apply lintegral_congr_ae
  filter_upwards [hMN] with ω hω
  rw [hω]

end DOZZ.Proofs
