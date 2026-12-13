/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Assembly.RealizationMeasure
public import DOZZ.Statements.GMC.IsAdmissibleGMCVersion
public import DOZZ.GMC.Construction.AdmissibleCircleFiniteMass
public import DOZZ.GMC.Construction.CircleAverageJointVersion
public import DOZZ.Statements.GMC.IsCompatibleAdmissibleRegularizations
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import DOZZ.GMC.Assembly.CircleUniformL1
public import DOZZ.GMC.AdmissibleGMCDetermines
public import DOZZ.GMC.Construction.L1CauchyMeasureLimit

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set
open scoped Distributions ENNReal NNReal

namespace DOZZ.Assembly

open DOZZ.Proofs

theorem tendstoInMeasure_of_tendsto_lintegral_ofReal_abs {Ω ι : Type*} [MeasurableSpace Ω]
    {l : Filter ι} (P : Measure Ω) (F : ι → Ω → ℝ) (G : Ω → ℝ)
    (hF : ∀ i, AEStronglyMeasurable (F i) P) (hG : AEStronglyMeasurable G P)
    (h : Tendsto (fun i => ∫⁻ ω, ENNReal.ofReal |F i ω - G ω| ∂P) l (𝓝 0)) :
    TendstoInMeasure P F l G := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  simpa only [show (fun i => eLpNorm (F i - G) 1 P) =
    fun i => ∫⁻ ω, ENNReal.ofReal |F i ω - G ω| ∂P from funext fun i => by
      rw [eLpNorm_one_eq_lintegral_enorm ((hF i).sub hG)]
      simp only [Pi.sub_apply, Real.enorm_eq_ofReal_abs]] using h

theorem gaussianCovariance_comm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : Ω → ℝ) : gaussianCovariance P A B = gaussianCovariance P B A := by
  unfold gaussianCovariance; congr 1; funext ω; ring

theorem admissibleGMCVersion_lintegral_abs_sub_le
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsAdmissibleGMCVersion P U dens Y γ M)
    (f : BoundedContinuousFunction ℂ ℝ) (hfc : HasCompactSupport (f : ℂ → ℝ))
    (hfU : tsupport (f : ℂ → ℝ) ⊆ U) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ r, R ≤ r → ∫⁻ ω, ENNReal.ofReal |admissibleCutoffIntegral P U dens Y γ r f ω -
      ∫ x, f x ∂M ω| ∂P ≤ ENNReal.ofReal ε := by
  obtain ⟨R, hR⟩ := admissibleCutoffIntegral_L1_uniform_cauchy P U dens ε₀ Y hY (tsupport f) hfc
    hfU {γ} isCompact_singleton (Set.singleton_subset_iff.mpr ⟨hγ, hγ2⟩) ‖f‖ ε hε
  exact ⟨R, fun r hr => lintegral_abs_sub_limit_le_of_uniform_l1_cauchy P
    (fun r => admissibleCutoffIntegral P U dens Y γ r f) _
    (fun r => admissibleCutoffIntegral_measurable P U dens ε₀ Y hY γ r f f.continuous.measurable)
    (hM.2.2.2 f hfc hfU) r R ε fun s hs => (hR r s hr hs γ rfl f f.continuous.measurable
      (fun x => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm x)
      (fun x hx => image_eq_zero_of_notMem_tsupport hx)).le⟩

end DOZZ.Assembly

namespace DOZZ.Proofs

open DOZZ.Assembly

theorem admissibleLogRegularization_GMC_exists
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∃ M : Ω → Measure ℂ, IsAdmissibleGMCVersion P U dens Y γ M := by
  have : IsProbabilityMeasure P := admissibleLogRegularization_isProbabilityMeasure P U dens ε₀ Y hY
  have hU : IsOpen U := hY.openChart
  obtain ⟨T⟩ := exists_chartTestSystem U hU
  obtain ⟨R, hR⟩ := exists_test_cauchy_thresholds P U dens ε₀ Y hY T γ hγ hγ2
  obtain ⟨e, he⟩ := exists_surjective_nat ChartTestSystem.Index
  set c := |Real.log ε₀|
  have hc : 0 ≤ c := abs_nonneg _
  have hcut : Real.exp (-c) ≤ ε₀ :=
    (Real.exp_le_exp.mpr (by linarith [neg_abs_le (Real.log ε₀)])).trans_eq (Real.exp_log hY.cutoffPositive)
  have hgood := ae_mem_realizationGoodSet P U dens ε₀ Y hY T γ R hR e c hc hcut
  refine ⟨realizationMeasure P U hU dens ε₀ Y hY T γ R e he c,
    measurable_realizationMeasure P U hU dens ε₀ Y hY T γ R e he c,
    realizationMeasure_compl P U hU dens ε₀ Y hY T γ R e he c,
    fun ω K hK hKU => realizationMeasure_lt_top_of_isCompact P U hU dens ε₀ Y hY T γ R e he c ω K hK hKU,
    fun f hfc hfU => ?_⟩
  have hFm (r : ℝ) : Measurable (admissibleCutoffIntegral P U dens Y γ r f) :=
    admissibleCutoffIntegral_measurable P U dens ε₀ Y hY γ r f f.continuous.measurable
  refine tendstoInMeasure_of_tendsto_lintegral_ofReal_abs P _ _ (fun r => (hFm r).aestronglyMeasurable)
    ((measurable_indicator_realizationLimit P U dens ε₀ Y hY T γ R e he c f f.continuous hfc hfU).aestronglyMeasurable.congr
      (hgood.mono fun ω hω => by
        rw [Set.indicator_of_mem hω, integral_realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω hω
          f f.continuous hfc hfU])) ?_
  obtain ⟨Lf, hLf⟩ := f.continuous.bounded_above_of_compact_support hfc
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hεtop : ε = ⊤
  · exact Eventually.of_forall fun _ => hεtop ▸ le_top
  obtain ⟨R₀, hR₀⟩ := admissibleCutoffIntegral_L1_uniform_cauchy P U dens ε₀ Y hY (tsupport (f : ℂ → ℝ)) hfc
    hfU {γ} isCompact_singleton (Set.singleton_subset_iff.mpr ⟨hγ, hγ2⟩) Lf ε.toReal (ENNReal.toReal_pos hε.ne' hεtop)
  filter_upwards [eventually_ge_atTop R₀] with r hr
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun j => ENNReal.ofReal |admissibleCutoffIntegral P U dens Y γ r f ω -
      admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j) f ω|) atTop
      (𝓝 (ENNReal.ofReal |admissibleCutoffIntegral P U dens Y γ r f ω -
        ∫ x, f x ∂realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω|)) :=
    hgood.mono fun ω hω => by
      rw [integral_realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω hω f f.continuous hfc hfU]
      exact (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_abs.tendsto _).comp
        (tendsto_const_nhds.sub (tendsto_realizationLimit P U dens ε₀ Y hY T γ R e he c ω hω f f.continuous hfc hfU)))
  calc _ = ∫⁻ ω, liminf (fun j => ENNReal.ofReal |admissibleCutoffIntegral P U dens Y γ r f ω -
          admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j) f ω|) atTop ∂P :=
        lintegral_congr_ae (hlim.mono fun _ hω => hω.liminf_eq.symm)
    _ ≤ liminf (fun j => ∫⁻ ω, ENNReal.ofReal |admissibleCutoffIntegral P U dens Y γ r f ω -
          admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j) f ω| ∂P) atTop :=
        lintegral_liminf_le fun j => ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ((hFm r).sub (hFm _)))
    _ ≤ ε := liminf_le_of_frequently_le' (Eventually.frequently
        (((tendsto_fastCutoff R e c hc).eventually (eventually_ge_atTop R₀)).mono fun j hj => by
          have h := hR₀ r (fastCutoff R e c j) hr hj γ rfl f f.continuous.measurable
            (fun x => by rw [← Real.norm_eq_abs]; exact hLf x)
            (fun x hx => image_eq_zero_of_notMem_tsupport hx)
          rw [ENNReal.ofReal_toReal hεtop] at h; exact h.le))

theorem equatorGFF_circle_average_GMC_exists
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∃ Xc : Ω → ℂ → ℝ → ℝ, ∃ M : Ω → Measure ℂ,
      IsCircleAverage P X Xc ∧ IsGMCOf P X γ M := by
  obtain ⟨Xc, hXc⟩ := exists_equatorGFF_circle_average_witness X hX
  obtain ⟨M, hM⟩ := admissibleLogRegularization_GMC_exists P Set.univ circleDensity 1
    (circleRegularization Xc) (circleRegularization_admissible P X hX Xc hXc) γ hγ hγ2
  obtain ⟨N, -, hN, -⟩ := admissibleCircleVersion_to_IsGMCOf P X hX γ Xc hXc M hM
  exact ⟨Xc, N, hXc, hN⟩

theorem admissibleLogRegularization_GMC_unique_ae
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ ε₁ : ℝ)
    (Y Z : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (hZ : IsAdmissibleLogRegularization P U dens ε₁ Z)
    (hYZ : IsCompatibleAdmissibleRegularizations P U ε₀ ε₁ Y Z)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M N : Ω → Measure ℂ)
    (hM : IsAdmissibleGMCVersion P U dens Y γ M)
    (hN : IsAdmissibleGMCVersion P U dens Z γ N) :
    ∀ᵐ ω ∂P, M ω = N ω := by
  classical
  have : IsProbabilityMeasure P := admissibleLogRegularization_isProbabilityMeasure P U dens ε₀ Y hY
  have hU : IsOpen U := hY.openChart
  let sec : ℝ → Prop := fun ε => Odd ⌊Real.log (1 / ε)⌋ ∧ ∀ k : ℕ, Real.log (1 / ε) ≠ k
  let W : Ω → ℝ → ℂ → ℝ := fun ω ε x => if sec ε then Z ω ε x else Y ω ε x
  have hlog : ∀ r : ℝ, Real.log (1 / Real.exp (-r)) = r := fun r => by
    rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
  have hnot_nat : ∀ k : ℕ, ¬ sec (Real.exp (-(k : ℝ))) := fun k h => h.2 k (hlog _)
  have hodd_half : ∀ j : ℕ, sec (Real.exp (-(2 * (j : ℝ) + 3 / 2))) := fun j => by
    rw [show sec _ ↔ _ from Iff.rfl, hlog]
    refine ⟨?_, fun k hk => by
      have h2' : (2 : ℤ) * ((k : ℤ) - 2 * j) = 3 := by exact_mod_cast (by linarith : (2 : ℝ) * (k - 2 * j) = 3)
      omega⟩
    have hfl : ⌊2 * (j : ℝ) + 3 / 2⌋ = 2 * (j : ℤ) + 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [hfl]; exact ⟨j, by ring⟩
  have hnat (k : ℕ) (ω : Ω) (x : ℂ) : W ω (Real.exp (-(k : ℝ))) x = Y ω (Real.exp (-(k : ℝ))) x := by
    simp [W, hnot_nat k]
  have hW : IsAdmissibleLogRegularization P U dens (min ε₀ ε₁) W := by
    obtain ⟨hjoint, hcovYZ, hcoarseYZ, hoffYZ, hfixYZ⟩ := hYZ
    refine
      { measurableAtScale := fun ε => by by_cases h : sec ε <;> simp only [W, h, ite_true, ite_false]
                                         · exact hZ.measurableAtScale ε
                                         · exact hY.measurableAtScale ε
        openChart := hY.openChart
        densityContinuous := hY.densityContinuous
        densityPositive := hY.densityPositive
        cutoffPositive := lt_min hY.cutoffPositive hZ.cutoffPositive
        gaussian := fun n q hq => by
          convert hjoint n (fun i => (decide (¬ sec (q i).1), (q i).1, (q i).2)) hq using 2 with ω
          funext i; by_cases hs : sec (q i).1 <;> simp [W, hs]
        covarianceBound := fun K hK hKU => by
          obtain ⟨CY, hCY, hY'⟩ := hY.covarianceBound K hK hKU
          obtain ⟨CZ, hCZ, hZ'⟩ := hZ.covarianceBound K hK hKU
          obtain ⟨CX, hCX, hX'⟩ := hcovYZ K hK hKU
          refine ⟨max CY (max CZ CX), le_max_of_le_left hCY, fun ε δ hε hεc hδ hδc x hx y hy => ?_⟩
          have hεY := hεc.trans (min_le_left _ _); have hεZ := hεc.trans (min_le_right _ _)
          have hδY := hδc.trans (min_le_left _ _); have hδZ := hδc.trans (min_le_right _ _)
          by_cases hsε : sec ε <;> by_cases hsδ : sec δ <;> simp only [W, hsε, hsδ, ite_true, ite_false]
          · exact (hZ' ε δ hε hεZ hδ hδZ x hx y hy).trans ((le_max_left _ _).trans (le_max_right _ _))
          · rw [gaussianCovariance_comm, norm_sub_rev, max_comm ε δ]
            exact (hX' δ ε hδ hδY hε hεZ y hy x hx).trans ((le_max_right _ _).trans (le_max_right _ _))
          · exact (hX' ε δ hε hεY hδ hδZ x hx y hy).trans ((le_max_right _ _).trans (le_max_right _ _))
          · exact (hY' ε δ hε hεY hδ hδY x hx y hy).trans (le_max_left _ _)
        coarseVarianceBound := fun K hK hKU => by
          obtain ⟨C, hC, hvar⟩ := hY.coarseVarianceBound K hK hKU
          exact ⟨C, hC, fun k hk x hx => by simp only [hnat]; exact hvar k (hk.trans (min_le_left _ _)) x hx⟩
        coarseMixedBound := fun K hK hKU => by
          obtain ⟨CY, hCY, hY'⟩ := hY.coarseMixedBound K hK hKU
          obtain ⟨CX, hCX, hX'⟩ := hcoarseYZ K hK hKU
          refine ⟨max CY CX, le_max_of_le_left hCY, fun k hk ε hε hεk x hx => ?_⟩
          simp only [hnat]
          by_cases hs : sec ε <;> simp only [W, hs, ite_true, ite_false]
          · exact (hX' k (hk.trans (min_le_left _ _)) ε hε
              (le_min (hεk.trans (hk.trans (min_le_right _ _))) hεk) x hx).trans (le_max_right _ _)
          · exact (hY' k (hk.trans (min_le_left _ _)) ε hε hεk x hx).trans (le_max_left _ _)
        offDiagonalLimit := by
          obtain ⟨H, hH, hlim⟩ := hY.offDiagonalLimit
          refine ⟨H, hH, fun K hK hKU s hs η hη => ?_⟩
          obtain ⟨δ₁, hδ₁, h₁⟩ := hlim K hK hKU s hs (η / 2) (half_pos hη)
          obtain ⟨δ₂, hδ₂, h₂⟩ := hoffYZ K hK hKU s hs (η / 2) (half_pos hη)
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε ε' hε hεc hε' hε'c x hx y hy hxy => ?_⟩
          have hε1 : ε ≤ min δ₁ ε₀ := le_min ((hεc.trans (min_le_left _ _)).trans (min_le_left _ _))
            ((hεc.trans (min_le_right _ _)).trans (min_le_left _ _))
          have hε'1 : ε' ≤ min δ₁ ε₀ := le_min ((hε'c.trans (min_le_left _ _)).trans (min_le_left _ _))
            ((hε'c.trans (min_le_right _ _)).trans (min_le_left _ _))
          have hε2 : ε ≤ min δ₂ (min ε₀ ε₁) := le_min ((hεc.trans (min_le_left _ _)).trans (min_le_right _ _))
            (hεc.trans (min_le_right _ _))
          have hε'2 : ε' ≤ min δ₂ (min ε₀ ε₁) := le_min ((hε'c.trans (min_le_left _ _)).trans (min_le_right _ _))
            (hε'c.trans (min_le_right _ _))
          have hYY := h₁ ε ε' hε hε1 hε' hε'1 x hx y hy hxy
          by_cases hsε : sec ε <;> by_cases hsε' : sec ε' <;> simp only [W, hsε, hsε', ite_true, ite_false]
          · linarith [abs_sub_le (gaussianCovariance P (fun ω => Z ω ε x) (fun ω => Z ω ε' y))
              (gaussianCovariance P (fun ω => Y ω ε x) (fun ω => Y ω ε' y)) (Real.log (1 / ‖x - y‖) + H x y),
              (h₂ ε ε' hε hε2 hε' hε'2 x hx y hy hxy).2]
          · have h := (h₂ ε' ε hε' hε'2 hε hε2 y hy x hx (by rwa [norm_sub_rev])).1
            rw [gaussianCovariance_comm P (fun ω => Y ω ε' y) (fun ω => Z ω ε x),
              gaussianCovariance_comm P (fun ω => Y ω ε' y) (fun ω => Y ω ε x)] at h
            linarith [abs_sub_le (gaussianCovariance P (fun ω => Z ω ε x) (fun ω => Y ω ε' y))
              (gaussianCovariance P (fun ω => Y ω ε x) (fun ω => Y ω ε' y)) (Real.log (1 / ‖x - y‖) + H x y)]
          · linarith [abs_sub_le (gaussianCovariance P (fun ω => Y ω ε x) (fun ω => Z ω ε' y))
              (gaussianCovariance P (fun ω => Y ω ε x) (fun ω => Y ω ε' y)) (Real.log (1 / ‖x - y‖) + H x y),
              (h₂ ε ε' hε hε2 hε' hε'2 x hx y hy hxy).1]
          · linarith
        fixedCoarseLimit := by
          obtain ⟨κ, hκ⟩ := hY.fixedCoarseLimit
          refine ⟨κ, fun K hK hKU k hk η hη => ?_⟩
          obtain ⟨δ₁, hδ₁, h₁⟩ := hκ K hK hKU k (hk.trans (min_le_left _ _)) (η / 2) (half_pos hη)
          obtain ⟨δ₂, hδ₂, h₂⟩ := hfixYZ K hK hKU k hk (η / 2) (half_pos hη)
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε hεc x hx y hy => ?_⟩
          have hYk := h₁ ε hε (le_min ((hεc.trans (min_le_left _ _)).trans (min_le_left _ _))
            ((hεc.trans (min_le_right _ _)).trans (min_le_left _ _))) x hx y hy
          simp only [hnat]
          by_cases hs : sec ε <;> simp only [W, hs, ite_true, ite_false]
          · have h := h₂ ε hε (le_min ((hεc.trans (min_le_left _ _)).trans (min_le_right _ _))
              (hεc.trans (min_le_right _ _))) x hx y hy
            linarith [abs_sub_le (gaussianCovariance P (fun ω => Z ω ε x) (fun ω => Y ω (Real.exp (-(k : ℝ))) y))
              (gaussianCovariance P (fun ω => Y ω ε x) (fun ω => Y ω (Real.exp (-(k : ℝ))) y)) (κ k x y)]
          · linarith }
  have htest : ∀ f : BoundedContinuousFunction ℂ ℝ, HasCompactSupport (f : ℂ → ℝ) →
      tsupport (f : ℂ → ℝ) ⊆ U → (fun ω => ∫ x, f x ∂M ω) =ᵐ[P] fun ω => ∫ x, f x ∂N ω := by
    intro f hfc hfU
    have hMf : AEStronglyMeasurable (fun ω => ∫ x, f x ∂M ω) P :=
      (hM.2.2.2 f hfc hfU).aestronglyMeasurable fun r =>
        (admissibleCutoffIntegral_measurable P U dens ε₀ Y hY γ r f f.continuous.measurable).aestronglyMeasurable
    have hNf : AEStronglyMeasurable (fun ω => ∫ x, f x ∂N ω) P :=
      (hN.2.2.2 f hfc hfU).aestronglyMeasurable fun r =>
        (admissibleCutoffIntegral_measurable P U dens ε₁ Z hZ γ r f f.continuous.measurable).aestronglyMeasurable
    have hzero : ∫⁻ ω, ENNReal.ofReal |∫ x, f x ∂M ω - ∫ x, f x ∂N ω| ∂P = 0 := by
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) zero_le
      rw [zero_add]
      set ε : ℝ := (δ : ℝ) / 3
      have hε : 0 < ε := by positivity
      obtain ⟨RY, hRY⟩ := admissibleGMCVersion_lintegral_abs_sub_le P U dens ε₀ Y hY γ hγ hγ2 M hM f hfc hfU ε hε
      obtain ⟨RZ, hRZ⟩ := admissibleGMCVersion_lintegral_abs_sub_le P U dens ε₁ Z hZ γ hγ hγ2 N hN f hfc hfU ε hε
      obtain ⟨RW, hRW⟩ := admissibleCutoffIntegral_L1_uniform_cauchy P U dens (min ε₀ ε₁) W hW
        (tsupport (f : ℂ → ℝ)) hfc hfU {γ} isCompact_singleton (Set.singleton_subset_iff.mpr ⟨hγ, hγ2⟩) ‖f‖ ε hε
      obtain ⟨j, hj⟩ := exists_nat_ge (max RY (max RZ RW))
      set r : ℝ := ((2 * j : ℕ) : ℝ)
      set s : ℝ := 2 * (j : ℝ) + 3 / 2
      have hjr : max RY (max RZ RW) ≤ r := by
        dsimp [r]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
      have hjs : max RY (max RZ RW) ≤ s := by dsimp [s]; linarith [Nat.cast_nonneg (α := ℝ) j]
      have hYmeas := admissibleCutoffIntegral_measurable P U dens ε₀ Y hY γ r f f.continuous.measurable
      have hZmeas := admissibleCutoffIntegral_measurable P U dens ε₁ Z hZ γ s f f.continuous.measurable
      have hmid : ∫⁻ ω, ENNReal.ofReal |admissibleCutoffIntegral P U dens Y γ r f ω -
          admissibleCutoffIntegral P U dens Z γ s f ω| ∂P ≤ ENNReal.ofReal ε := by
        have h := (hRW r s (((le_max_right _ _).trans (le_max_right _ _)).trans hjr)
          (((le_max_right _ _).trans (le_max_right _ _)).trans hjs) γ rfl f f.continuous.measurable
          (fun x => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm x)
          (fun x hx => image_eq_zero_of_notMem_tsupport hx)).le
        have hWr : admissibleCutoffIntegral P U dens W γ r f = admissibleCutoffIntegral P U dens Y γ r f := by
          funext ω; unfold admissibleCutoffIntegral; simp only [r, hnat]
        have hWs : admissibleCutoffIntegral P U dens W γ s f = admissibleCutoffIntegral P U dens Z γ s f := by
          funext ω; unfold admissibleCutoffIntegral; simp only [s, W, hodd_half j, ite_true]
        rwa [hWr, hWs] at h
      have hstart : ∫⁻ ω, ENNReal.ofReal |∫ x, f x ∂M ω -
          admissibleCutoffIntegral P U dens Y γ r f ω| ∂P ≤ ENNReal.ofReal ε := by
        simpa only [abs_sub_comm] using hRY r ((le_max_left _ _).trans hjr)
      calc _ ≤ (∫⁻ ω, ENNReal.ofReal |∫ x, f x ∂M ω - admissibleCutoffIntegral P U dens Y γ r f ω| ∂P) +
              (∫⁻ ω, ENNReal.ofReal |admissibleCutoffIntegral P U dens Y γ r f ω - ∫ x, f x ∂N ω| ∂P) :=
            lintegral_ofReal_abs_sub_le_add P _ _ _ hMf.aemeasurable hYmeas.aemeasurable
        _ ≤ ENNReal.ofReal ε + (ENNReal.ofReal ε + ENNReal.ofReal ε) := add_le_add hstart
            ((lintegral_ofReal_abs_sub_le_add P _ _ _ hYmeas.aemeasurable hZmeas.aemeasurable).trans
              (add_le_add hmid (hRZ s (((le_max_left _ _).trans (le_max_right _ _)).trans hjs))))
        _ = (δ : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_add hε.le hε.le, ← ENNReal.ofReal_add hε.le (by positivity),
              show ε + (ε + ε) = (δ : ℝ) by dsimp [ε]; ring]
            exact ENNReal.ofReal_coe_nnreal
    exact ((lintegral_eq_zero_iff' (ENNReal.measurable_ofReal.comp_aemeasurable
      (continuous_abs.measurable.comp_aemeasurable (hMf.aemeasurable.sub hNf.aemeasurable)))).mp hzero).mono
      fun ω hω => sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hω) (abs_nonneg _)))
  obtain ⟨K, hKc, hKU, -, -, hcof, f, hf, hdense⟩ := DOZZ.Proofs.exists_countable_dense_admissible_tests U hU
  exact (ae_all_iff.mpr fun nm : ℕ × ℕ => htest (f nm) (hf nm.1 nm.2).1 (hf nm.1 nm.2).2.2).mono fun ω hω =>
    DOZZ.Proofs.admissible_countable_tests_determine_chart_measures U hU (M ω) (N ω)
      (hM.2.1 ω) (hN.2.1 ω) (fun L hL hLU => hM.2.2.1 ω L hL hLU) (fun L hL hLU => hN.2.2.1 ω L hL hLU)
      K hKc hKU hcof f (fun n m => ⟨(hf n m).1, (hf n m).2.1⟩) hdense fun n m => hω (n, m)

end DOZZ.Proofs
