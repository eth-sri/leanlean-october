module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.GMC.Moments.ExactScaleBallMass
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Continuity
public import DOZZ.GMC.Construction.GMCMeasurableVersion
public import DOZZ.Statements.Complex.ComplexPolydisc

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  {γ : ℝ} (hγ : 0 < γ) {Xc : Ω → ℂ → ℝ → ℝ} (hγ2 : γ < 2) (hXc : IsCircleAverage P X Xc)
  {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {A : Set ℂ} (hA : MeasurableSet A)

/-- If nonnegative observables converge in expected absolute difference to a limit, their
extended expectations converge to the same value as the approximants' constant expectation. -/
theorem lintegral_ofReal_eq_of_tendsto_l1 (F : ℝ → Ω → ℝ) {G : Ω → ℝ} {c : ℝ≥0∞} (hFmeas : ∀ r, AEMeasurable (F r) P) (hGmeas : AEMeasurable G P) (hFnonneg : ∀ r ω, 0 ≤ F r ω) (hGnonneg : ∀ ω, 0 ≤ G ω) (hmean : ∀ r, ∫⁻ ω, ENNReal.ofReal (F r ω) ∂P = c) (hL1 : Tendsto (fun r => ∫⁻ ω, ENNReal.ofReal |F r ω - G ω| ∂P)
      atTop (𝓝 0)) :
    ∫⁻ ω, ENNReal.ofReal (G ω) ∂P = c := by
  let err (r : ℝ) := ∫⁻ ω, ENNReal.ofReal |F r ω - G ω| ∂P
  have herr : Tendsto err atTop (𝓝 0) := by
    assumption
  have hsplitF r :
      ∫⁻ ω, ENNReal.ofReal _ + _ ∂P =
         ∫⁻ ω, ENNReal.ofReal _ ∂P  + err r := lintegral_add_left' (ENNReal.measurable_ofReal.comp_aemeasurable (hFmeas r)) _
  have hsplitG r :
      ∫⁻ ω, ENNReal.ofReal _ + _ ∂P =
         ∫⁻ ω, ENNReal.ofReal _ ∂P  + err r := lintegral_add_left' (ENNReal.measurable_ofReal.comp_aemeasurable hGmeas) _
  have hmeanG_le r :
      ∫⁻ ω, ENNReal.ofReal (G ω) ∂P ≤ c + err r := by
    have hpoint ω : ENNReal.ofReal (G ω) ≤
        _ + ENNReal.ofReal |F r ω - G ω| := (ENNReal.ofReal_le_ofReal (by grind)).trans_eq (ENNReal.ofReal_add (hFnonneg r ω) (abs_nonneg _))
    exact (lintegral_mono hpoint).trans_eq (by simp_all)
  have hmean_le r : c ≤
       ∫⁻ ω, ENNReal.ofReal (G ω) ∂P  + err r := by
    have hpoint ω : ENNReal.ofReal (F r ω) ≤
        _ + ENNReal.ofReal |F r ω - G ω| := (ENNReal.ofReal_le_ofReal (by grind)).trans_eq (ENNReal.ofReal_add (hGnonneg ω) (abs_nonneg _))
    exact (hmean r).symm.trans_le ((lintegral_mono hpoint).trans_eq (hsplitG r))
  have hle1  :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa using Tendsto.add  tendsto_const_nhds  herr) hmeanG_le
  have hle2  :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (by
      simpa using Tendsto.add  tendsto_const_nhds  herr) hmean_le
  grind

include hX hγ hγ2 hXc hM hA

/-- Exact intensity on any measurable set follows from L¹ convergence of its cutoff mass. -/
theorem equatorGFF_GMC_lintegral_mass_eq_reference_of_l1 (hL1 : Tendsto (fun r => ∫⁻ ω,
      ENNReal.ofReal |(regularizedGMC P Xc γ r ω A).toReal - (M ω A).toReal| ∂P)
      atTop (𝓝 0)) :
    ∫⁻ ω, M ω A ∂P = gmcReferenceMeasure A := by
  let G (ω : Ω) := (M ω A).toReal
  have h := lintegral_ofReal_eq_of_tendsto_l1  (G := G) (fun r ω => (regularizedGMC P Xc γ r ω A).toReal) (by
      intro r
      have hcut  :=
        (Measure.measurable_coe hA).comp
          (regularizedGMC_measurable (P := P) (X := X) (Xc := Xc) γ r hX hXc)
      fun_prop) (ENNReal.measurable_toReal.comp_aemeasurable
                          (gmc_set_mass_aemeasurable_of_isGMCOf
                            P X hX γ hγ hγ2 M hM A hA)) (by
      intro r ω
      positivity) (by
      intro ω
      positivity) (by
      intro r
      have hreal : ∀ᵐ ω ∂P,
          ENNReal.ofReal  (regularizedGMC P Xc γ r ω A).toReal  =
            regularizedGMC P Xc γ r ω A := by
        filter_upwards [ regularizedGMC_finite_ae P X hX Xc hXc γ r ] with ω hω
        simp
      exact Eq.trans (by
              apply lintegral_congr_ae
              assumption) (regularizedGMC_lintegral_eq_reference     γ hX hXc r hA)) (by assumption)
  have hmass : ∫⁻ ω, ENNReal.ofReal (G ω) ∂P = ∫⁻ ω, M ω A ∂P := by
    apply lintegral_congr_ae
    filter_upwards [] with ω
    exact ENNReal.ofReal_toReal
      (@MeasureTheory.measure_ne_top ℂ _ _ (hM.1 ω) A)
  grind

/-- Exact intensity on every measurable set follows once the cutoff set masses converge in L¹
on bounded sets. The unbounded case is monotone exhaustion by closed balls. -/
theorem equatorGFF_GMC_intensity_of_bounded_mass_l1 (hL1 : ∀ A , MeasurableSet A → ∀ R ,
      A ⊆ Metric.closedBall 0 R →
      Tendsto (fun r => ∫⁻ ω,
        ENNReal.ofReal |(regularizedGMC P Xc γ r ω A).toReal - (M ω A).toReal| ∂P)
        atTop (𝓝 0)) :
    ∫⁻ ω, M ω A ∂P = gmcReferenceMeasure A := by
  obtain ⟨N, hNmeas, _hNfinite, hMN⟩ :=
    equatorGFF_GMC_measurable_version hX hγ hγ2 hM
  let ν  := (P.map N).join
  have hνEval B (hB : MeasurableSet B) :
      ν B = ∫⁻ ω, M ω B ∂P := by
    dsimp [ν]
    rw [Measure.join_apply hB,
      lintegral_map (Measure.measurable_coe hB) hNmeas]
    apply lintegral_congr_ae
    filter_upwards [hMN] with ω hω
    grind
  let B (n : ℕ) := A ∩ Metric.closedBall 0 ((n + 1 : ℕ) : ℝ)
  have hBmeas n : MeasurableSet (B n) :=
    hA.inter Metric.isClosed_closedBall.measurableSet
  have hBintensity n : ν (B n) = gmcReferenceMeasure (B n) := by
    grind [equatorGFF_GMC_lintegral_mass_eq_reference_of_l1]
  have hBmono : Monotone B := by
    intro i j hij
    apply Set.inter_subset_inter_right
    exact Metric.closedBall_subset_closedBall (by gcongr)
  have hBunion : (⋃ n, B n) = A := by
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
      grind
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      apply Set.mem_iUnion.mpr
      refine ⟨n, ⟨hx, ?_⟩⟩
      change _ ≤ _
      rw [dist_zero_right]
      grind
  have hνlim : Tendsto (fun n  => ν (B n)) atTop (𝓝 (ν A)) := by
    rw [← hBunion]
    exact tendsto_measure_iUnion_atTop  hBmono
  have hrefLim : Tendsto (fun n  => gmcReferenceMeasure (B n)) atTop
      (𝓝 (gmcReferenceMeasure A)) := by
    rw [← hBunion]
    exact tendsto_measure_iUnion_atTop  hBmono
  have hSeqEq  :=
    funext hBintensity
  have hνA  :=
    tendsto_nhds_unique hνlim (hSeqEq ▸ hrefLim)
  grind

end DOZZ.Proofs
