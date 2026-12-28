module

public import DOZZ.GMC.Construction.RootedContinuousCutoff
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import DOZZ.GMC.SharpMoments.ExteriorScale
public import DOZZ.GMC.Moments.InversionCutoff
public import DOZZ.GMC.Construction.GMCVaryingWeightedTotalMassLimit
public import DOZZ.GMC.Construction.GMCGeneralTiltBasisProxy
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Topology.EMetricSpace.Pi
import DOZZ.GMC.FieldChaosConstantTrickConcave
import DOZZ.GMC.SharpMoments.PaleyZygmund
import Mathlib.MeasureTheory.Measure.Prod
public import DOZZ.GMC.Construction.GMCGeneralTilt
public import DOZZ.GMC.Construction.GMCGeneralTiltRawCutoff
public import DOZZ.GMC.Moments.InversionKernelLaw
public import DOZZ.GMC.WeightedCutoff.Bound
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.GMC.GmcRootedMeasure
import Mathlib.MeasureTheory.Measure.Map

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Distributions ENNReal NNReal BoundedContinuousFunction

namespace DOZZ.Proofs

def gmcExpBCF
    (γ : ℝ) (f : BoundedContinuousFunction ℂ ℝ) (K : ℝ)
    (hf : ∀ x, |f x| ≤ K) : BoundedContinuousFunction ℂ ℝ :=
  BoundedContinuousFunction.mk
    ⟨fun x => Real.exp (γ * f x),
      Real.continuous_exp.comp (continuous_const.mul f.continuous)⟩
    ⟨2 * Real.exp (|γ| * K), by
      intro x y
      rw [Real.dist_eq]
      have harg (z : ℂ) : γ * f z ≤ |γ| * K := by
        calc
          γ * f z ≤ |γ * f z| := le_abs_self _
          _ = |γ| * |f z| := abs_mul _ _
          _ ≤ |γ| * K := mul_le_mul_of_nonneg_left (hf z) (abs_nonneg γ)
      have hexp (z : ℂ) : Real.exp (γ * f z) ≤ Real.exp (|γ| * K) :=
        Real.exp_le_exp.mpr (harg z)
      calc
        |Real.exp (γ * f x) - Real.exp (γ * f y)| ≤
            |Real.exp (γ * f x)| + |Real.exp (γ * f y)| := abs_sub _ _
        _ ≤ Real.exp (|γ| * K) + Real.exp (|γ| * K) := by
              exact add_le_add
                (by rw [abs_of_nonneg (Real.exp_nonneg _)]; exact hexp x)
                (by rw [abs_of_nonneg (Real.exp_nonneg _)]; exact hexp y)
        _ = 2 * Real.exp (|γ| * K) := by ring⟩

variable {Ω α : Type*} [MeasurableSpace Ω] {ι : Type*} {P : Measure Ω} [MeasurableSpace α]
  {X : Ω → Distr} (hX : IsEquatorGFF P X) {μ : Measure α} {Xc : Ω → ℂ → ℝ → ℝ} {γ : ℝ}
  (hXc : IsCircleAverage P X Xc) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {L : Ω → ℝ}
  (hL : IsGaussianL2Limit P X L) {c : BoundedContinuousFunction ℂ ℝ}
  (s : Finset gmcTiltCoordinateIndex)

/-- Convergence in measure is preserved by a fixed integrable density. This is the fixed-size
tilt passage needed when a GMC cutoff converges under a Gaussian change of measure. -/
theorem tendstoInMeasure_withDensity_of_lintegral_lt_top {E : Type*} [MeasurableSpace E] [PseudoEMetricSpace E] [BorelSpace E] [SecondCountableTopology E] {l : Filter ι} {f : ι → α → E} {g : α → E} (ρ : α → ℝ≥0∞) (hρ : ∫⁻ x, ρ x ∂μ < ∞) (hf : ∀ i, Measurable (f i)) (hg : Measurable g) (hconv : TendstoInMeasure μ f l g) :
    TendstoInMeasure (μ.withDensity ρ) f l g := by
  intro ε hε
  have hset i : MeasurableSet {x | ε ≤ edist (f i x) (g x)} := by
    measurability
  have hweighted := tendsto_setLIntegral_zero (ne_of_lt hρ) (hconv ε hε)
  simp_all

theorem tendstoInMeasure_pi_of_coord (s : Finset ι) (f : ℝ → α → (∀ _i , ℝ)) (g : α → (∀ _i : {i // i ∈ s}, ℝ)) (hcoord : ∀ i ,
      TendstoInMeasure μ (fun r ω => f r ω i) atTop (fun ω => g ω i)) :
    TendstoInMeasure μ f atTop g := by
  intro ε hε
  let A : ℝ → {i // i ∈ s} → Set α := fun r i =>
    {ω | ε ≤ edist (f r ω i) (g ω i)}
  have hsub r : {ω | ε ≤ edist (f r ω) (g ω)} ⊆ ⋃ i, A r i := by
    intro ω hω
    by_contra hnot
    have hlt i : edist .. < ε := lt_of_not_ge fun hi => hnot (Set.mem_iUnion.2 ⟨i, hi⟩)
    have hsup : Finset.univ.sup _ < ε :=
      (Finset.sup_lt_iff hε).2 fun i _ => hlt i
    grind [edist_pi_def]
  have hbound r : μ _ ≤
      ∑ i : {i // i ∈ s}, μ _ := (measure_mono (hsub r)).trans (by
                                         simpa using measure_biUnion_finset_le 
                                           Finset.univ (A r))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      simpa using  tendsto_finsetSum (s := Finset.univ)
       fun i hi => hcoord i ε hε )
    (fun _ => zero_le) hbound

theorem tendstoInMeasure_add_of_sub_GMCFiniteCoordinateLimit {f : ℝ → Ω → ℝ} (g : ℝ → Ω → ℝ) {y : Ω → ℝ} (hfg : TendstoInMeasure P (fun r ω => f r ω - g r ω) atTop (fun _ => 0)) (hgy : TendstoInMeasure P g atTop y) : TendstoInMeasure P f atTop y := by
  rw [tendstoInMeasure_iff_norm] at hfg hgy ⊢
  intro ε hε
  let δ  := ε / 2
  have hδ : 0 < δ := by positivity
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by simpa using (show Tendsto (fun r => P {ω | δ ≤ ‖f r ω - g r ω‖}) atTop (𝓝 0) by simp_all).add (hgy δ hδ))
  · simp
  · filter_upwards [] with r
    exact LE.le.trans (by
            apply measure_mono
            intro ω hω
            by_contra hnot
            rcases not_or.mp (by assumption) with ⟨h1, h2⟩
            have hsum : ‖f r ω - y ω‖ < ε := by
              calc
                ‖f r ω - y ω‖ ≤ ‖f r ω - g r ω‖ + ‖g r ω - y ω‖ := Eq.trans_le (by simp) (norm_add_le _ _)
                _ < ε := (add_lt_add (lt_of_not_ge h1) (lt_of_not_ge h2)).trans_eq (by ring)
            grind) (MeasureTheory.measure_union_le ..)

include hX hXc

theorem measurable_regularizedGMC_withDensity (r : ℝ) {W : ℂ → ℝ≥0∞} (hW : Measurable W) :
    Measurable  fun ω => (regularizedGMC P Xc γ r ω).withDensity W  := by
  have hμ  :=
    regularizedGMC_measurable γ r hX hXc
  apply Measure.measurable_of_measurable_coe
  intro A hA
  rw [show (fun ω => (regularizedGMC ..).withDensity W A) =
      fun ω => ∫⁻ z, A.indicator W z ∂regularizedGMC P Xc γ r ω by simp_all]
  fun_prop

include hM

/-- The unweighted joint field/chaos finite coordinates converge in measure to any `IsGMCOf`
limit. -/
theorem regularizedGMC_finiteCoordinatePath_tendstoInMeasure :
    TendstoInMeasure P
      (fun r ω => gmcTiltFiniteCoordinatePath s (fun f => X ω f)
        (regularizedGMC P Xc γ r ω)) atTop
      (fun ω => gmcTiltFiniteCoordinatePath s (fun f => X ω f) (M ω)) := by
  apply tendstoInMeasure_pi_of_coord s
  intro i
  change TendstoInMeasure P
    (fun r ω => gmcTiltCoordinatePath (X ω)
      (regularizedGMC P Xc γ r ω) i.1) atTop
    fun ω => gmcTiltCoordinatePath (X ω) (M ω) i.1
  rcases i.1 with f | j
  · intro ε hε
    simp [gmcTiltCoordinatePath, hε.ne']
  · cases j with
    | none =>
      simpa [gmcTiltCoordinatePath, gmcTiltCoordinateSet] using (regularizedGMC_withDensity_univ_mass_tendstoInMeasure (w := (1 : BoundedContinuousFunction ℂ ℝ)) hX hXc (by simp) hM)
    | some j =>
      obtain ⟨Yc, hYc, hYlim⟩ := hM.2
      have hConvTest (f : BoundedContinuousFunction ℂ ℝ) :
          TendstoInMeasure P
            (fun r ω => ∫ z, f z ∂regularizedGMC P Xc γ r ω) atTop
            (fun ω => ∫ z, f z ∂M ω) := by
        have hcut (r : ℝ) :
            (fun ω => ∫ z, f z ∂regularizedGMC P Xc γ r ω) =ᵐ[P]
              fun ω => ∫ z, f z ∂regularizedGMC P Yc γ r ω := by
          filter_upwards [regularizedGMC_ae_eq_of_circleAverage P hX r γ hXc hYc] with ω hω
          grind
        exact TendstoInMeasure.congr (fun r => (hcut r).symm)
          (by simp) (hYlim f)
      have hεevent (ε : ℝ) (hε : 0 < ε) :
          Tendsto (fun r => P {ω | ε ≤ |(regularizedGMC P Xc γ r ω
              (gmcLowerBox j)).toReal - (M ω (gmcLowerBox j)).toReal|})
            atTop (𝓝 0) := by
        let ε₃  := ε / 3
        let den  := ENNReal.ofReal ε₃
        rw [ENNReal.tendsto_nhds_zero]
        intro δ hδ
        let η  := min δ (1 : ℝ≥0∞)
        let large  := η / 2
        let small  := large / 2
        have hlargepos : 0 < large := ENNReal.div_pos (by positivity) (by norm_num)
        have hsmallpos : 0 < small := ENNReal.div_pos hlargepos.ne' (by norm_num)
        have hhalf (a : ℝ≥0∞) : a / 2 + a / 2 = a := by
          simp
        have hlargeAdd : large + large = η := by
          grind
        have hRefEventual  := ENNReal.tendsto_nhds_zero.mp
                         (by
            have hlim : ∀ᵐ z ∂gmcReferenceMeasure,
                Tendsto (fun n => gmcLowerBoxApproxGapIntegrand j n z) atTop (𝓝 0) := by
              apply ae_of_all
              intro z
              have hfn := gmcLowerBoxApprox_tendsto j z
              let c  := (gmcLowerBox j).indicator (fun _ => (1 : ℝ)) z
              have hdiff : Tendsto (fun n => c - (gmcLowerBoxApprox j n) z) atTop (𝓝 0) := by
                have hc : Tendsto (fun _ : ℕ => c) atTop _ := tendsto_const_nhds
                have h := hc.sub hfn
                grind
              have h := (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa using hdiff.abs)
              convert h using 1
              · rfl
              simp
            simpa using tendsto_lintegral_of_dominated_convergence
              (fun _  => (1 : ℝ≥0∞)) (by
                intro n
                apply ENNReal.measurable_ofReal.comp
                have hs  := gmcLowerBox_measurableSet j
                fun_prop) (by
                intro n
                filter_upwards [] with z
                have h := gmcLowerBoxApprox_bounds j n z
                have hpos : 0 ≤ (gmcLowerBoxApprox j n) z := h.1
                have hle : (gmcLowerBoxApprox j n) z ≤ 1 := h.2
                change ENNReal.ofReal
                  _ ≤ 1
                rw [ENNReal.ofReal_le_one, abs_le]
                by_cases hz : z ∈ gmcLowerBox j
                · simp [hz]
                  grind
                · simp [hz]
                  grind) (by simpa using gmcReferenceMeasure_univ_ne_top) hlim) (small * den) (by positivity)
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hRefEventual.and (ENNReal.tendsto_nhds_zero.mp ((tendstoInMeasure_iff_norm.mp (by
            let _ := hX.1
            have hFmeas n : AEMeasurable
                (fun ω => ∫ z, gmcLowerBoxApprox j n z ∂M ω) P := by
              obtain ⟨g, hg, hEq⟩ :=
                equatorGFF_GMC_testIntegral_raw_measurable_version_of_IsGMCOf hX γ (gmcLowerBoxApprox j n) hM
              exact (hg.mono ((measurable_pi_iff.mpr fun g => (hX.2 g).1).comap_le) le_rfl).aemeasurable.congr hEq.symm
            exact tendstoInMeasure_of_tendsto_ae
              (fun n => (hFmeas n).aestronglyMeasurable) (by
                apply ae_of_all
                intro ω
                exact @gmcLowerBoxApprox_integral_tendsto j _ (hM.1 ω)))) ε₃ (by positivity)) small hsmallpos))
        have htri r :
            {ω | ε ≤ ‖(regularizedGMC P Xc γ r ω (gmcLowerBox j)).toReal -
              (M ω (gmcLowerBox j)).toReal‖} ⊆
            {ω | ε₃ ≤ ‖(regularizedGMC P Xc γ r ω (gmcLowerBox j)).toReal -
              ∫ z, gmcLowerBoxApprox j N z ∂regularizedGMC P Xc γ r ω‖} ∪
            ({ω | ε₃ ≤ ‖(∫ z, gmcLowerBoxApprox j N z
              ∂regularizedGMC P Xc γ r ω) -
              (∫ z, gmcLowerBoxApprox j N z ∂M ω)‖} ∪
             {ω | ε₃ ≤ ‖(∫ z, gmcLowerBoxApprox j N z ∂M ω) -
              (M ω (gmcLowerBox j)).toReal‖}) := by
          intro ω hω
          by_contra hnot
          have htri' : ‖(regularizedGMC P Xc γ r ω (gmcLowerBox j)).toReal -
              (M ω (gmcLowerBox j)).toReal‖ ≤
              ‖(regularizedGMC P Xc γ r ω (gmcLowerBox j)).toReal -
                ∫ z, gmcLowerBoxApprox j N z ∂regularizedGMC P Xc γ r ω‖ +
              (‖(∫ z, gmcLowerBoxApprox j N z ∂regularizedGMC P Xc γ r ω) -
                (∫ z, gmcLowerBoxApprox j N z ∂M ω)‖ +
              ‖(∫ z, gmcLowerBoxApprox j N z ∂M ω) -
                (M ω (gmcLowerBox j)).toReal‖) := (abs_sub_le
                                       _
                                       _
                                       _).trans (add_le_add_right (abs_sub_le
                                                                     _
                                                                     _
                                                                     _) _)
          grind
        filter_upwards [(ENNReal.tendsto_nhds_zero.mp ((tendstoInMeasure_iff_norm.mp
                                                         (hConvTest (gmcLowerBoxApprox j N))) ε₃ (by positivity)) large hlargepos)] with r hr
        exact (((measure_mono (htri r)).trans (((measure_union_le _ _).trans
    (add_le_add_right (measure_union_le _ _) _)).trans (add_le_add ((show ∀ r : ℝ,
            P {ω | ε₃ ≤ ‖(regularizedGMC P Xc γ r ω (gmcLowerBox j)).toReal -
              ∫ z, gmcLowerBoxApprox j N z ∂regularizedGMC P Xc γ r ω‖} ≤ small by
              intro r
              exact (show P {ω | ε₃ ≤ |(regularizedGMC P Xc γ r ω (gmcLowerBox j)).toReal - ∫ z, gmcLowerBoxApprox j N z ∂regularizedGMC P Xc γ r ω|} ≤ (∫⁻ z, gmcLowerBoxApproxGapIntegrand j N z ∂gmcReferenceMeasure) / ENNReal.ofReal ε₃ by
                  let B := gmcLowerBox j
                  let f  := gmcLowerBoxApprox j N
                  let ib  := B.indicator fun _ => (1 : ℝ)
                  let φ : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal |ib z - f z|
                  let gap : Ω → ℝ≥0∞ := fun ω => ∫⁻ z, φ z ∂regularizedGMC P Xc γ r ω
                  have hB : MeasurableSet B := gmcLowerBox_measurableSet j
                  have hφ : Measurable φ := by
                    fun_prop
                  have hgapExp : ∫⁻ ω, gap ω ∂P = ∫⁻ z, φ z ∂gmcReferenceMeasure := by
                    apply regularizedGMC_lintegral_test_eq_reference <;> assumption
                  have hphiBound z : φ z ≤ 1 := by
                    have h := gmcLowerBoxApprox_bounds j N z
                    have hpos : 0 ≤ f z := h.1
                    have hle : f z ≤ 1 := h.2
                    rw [ENNReal.ofReal_le_one, abs_le]
                    by_cases hz : z ∈ B
                    · simp [ib, hz]
                      grind
                    · simp [ib, hz]
                      grind
                  calc
                    _ ≤
                        _ := measure_mono_ae (by
                      filter_upwards [ regularizedGMC_finite_ae P X hX Xc hXc γ r ] with ω hfin hω
                      let μ  := regularizedGMC P Xc γ r ω
                      have hIbInt : ∫ z, ib z ∂μ = (μ B).toReal := integral_indicator_one hB
                      have hdist : dist  (μ B).toReal  (∫ z, f z ∂μ) ≤ (gap ω).toReal := by
                        rw [← hIbInt, ← show ∫⁻ z, edist (ib z) (f z) ∂μ = gap ω by
                            grind [lintegral_congr, edist_dist, Real.dist_eq]]
                        exact dist_integral_le_lintegral_edist
                          (by fun_prop)
                          ((@MemLp.of_bound ℂ ℝ _ 1 μ _ hfin f
                        (by fun_prop) 1 (by
                          filter_upwards [] with z
                          have h := gmcLowerBoxApprox_bounds j N z
                          rw [Real.norm_eq_abs, abs_le]
                          constructor
                          · have h0 : 0 ≤ f z := h.1
                            linarith
                          bound)).integrable (by simp))
                      exact (ENNReal.ofReal_le_iff_le_toReal (by
                          apply ne_of_lt
                          calc
                            _ ≤ ∫⁻ z, (1 : ℝ≥0∞) ∂μ := by
                              apply lintegral_mono
                              assumption
                            _ = μ Set.univ := by simp
                            _ < ∞ := lt_top_iff_ne_top.mpr (by simp))).2 (hω.trans (by assumption)))
                    _ ≤ (∫⁻ z, φ z ∂gmcReferenceMeasure) / ENNReal.ofReal ε₃ := (show P {ω | ENNReal.ofReal ε₃ ≤ gap ω} ≤
                      (∫⁻ ω, gap ω ∂P) / ENNReal.ofReal ε₃ by
                      apply meas_ge_le_lintegral_div ((Measure.measurable_lintegral hφ).comp (regularizedGMC_measurable γ r hX hXc)).aemeasurable
                      · positivity
                      simp).trans_eq (by grind)
                    _ = _ := by rfl).trans ((ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top).2 (hN N le_rfl).1)) r) (add_le_add hr (hN N le_rfl).2)))).trans_eq (by
    exact Eq.trans (by ac_rfl) (Eq.trans (by grind) hlargeAdd))).trans (by grind)
      rw [tendstoInMeasure_iff_norm]
      assumption

omit hX hXc hM in
/-- A fixed Cameron--Martin density has total mass one. -/
theorem equatorGFF_gaussianL2_tilt_density_integral_eq_one
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (L : Ω → ℝ) (hL : IsGaussianL2Limit P X L) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (L ω - gaussianVariance P L / 2)) ∂P = 1 := by
  calc
    _ = P Set.univ := by simpa [div_eq_mul_inv, mul_comm] using  equatorGFF_finite_test_circle_tilt
                                                     (P := P) (X := X) (hX := hX) (Xc := Xc) (hXc := hXc) (r := 0)
                                                     (L := L) (hL := hL) (coord := fun i : Empty => i.elim)
                                                     (t := 1) (F := fun _ => (1 : ℝ≥0∞)) (hF := measurable_const) 
    _ = 1 := measure_univ

include hL

/-- The radius-dependent exact covariance weights have the same finite-coordinate limit as
their uniformly convergent bounded-continuous representatives. -/
theorem equatorGFF_expCovariance_finiteCoordinate_tendstoInMeasure (hc : TendstoUniformly
      (fun r z => gaussianCovariance P (fun ω => Xc ω z r) L) c atTop) :
    ∃ u : ℝ → BoundedContinuousFunction ℂ ℝ,
    ∃ w : BoundedContinuousFunction ℂ ℝ,
      (∀ r z, 0 ≤ u r z) ∧ (∀ z, 0 ≤ w z) ∧
      TendstoUniformly (fun r z => u r z) w atTop ∧
      (∀ᶠ r  in atTop, ∀ z ,
        u r z = Real.exp (γ * gaussianCovariance P (fun ω => Xc ω z r) L)) ∧
      TendstoInMeasure P
        (fun r ω => gmcTiltFiniteCoordinatePath s
          (fun f => X ω f + gaussianCovariance P (fun ω' => X ω' f) L)
          ((regularizedGMC P Xc γ r ω).withDensity
            (fun z => ENNReal.ofReal (Real.exp
              (γ * gaussianCovariance P (fun ω' => Xc ω' z r) L))))) atTop
        (fun ω => gmcTiltFiniteCoordinatePath s
          (fun f => X ω f + gaussianCovariance P (fun ω' => X ω' f) L)
          ((M ω).withDensity (fun z => ENNReal.ofReal (w z)))) := by
  obtain ⟨u, w, hu, hw, hconv, heventual⟩ :=
    (show ∃ u : ℝ → BoundedContinuousFunction ℂ ℝ, ∃ w : BoundedContinuousFunction ℂ ℝ, (∀ r x, 0 ≤ u r x) ∧ (∀ x, 0 ≤ w x) ∧ TendstoUniformly (fun r x => u r x) w atTop ∧ (∀ᶠ r : ℝ in atTop, ∀ x : ℂ, u r x = Real.exp (γ * gaussianCovariance P (fun ω => Xc ω x r) L)) by
      let cov : ℝ → ℂ → ℝ := fun r x => gaussianCovariance P (fun ω => Xc ω x r) L
      let covCont r : C(ℂ, ℝ) :=
        ⟨cov r, continuous_gaussianCovariance_circle_of_IsGaussianL2Limit (P := P) (X := X) (Xc := Xc) (L := L) hX r hXc hL⟩
      obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp hc) 1 zero_lt_one)
      let K : ℝ := ‖c‖ + 1
      have hK : 0 ≤ K := by positivity
      have hcBound x : |c x| ≤ K := by
        exact ((Real.norm_eq_abs _).symm.trans_le (c.norm_coe_le_norm x)).trans (by linarith)
      have hcovBound r (hr : R ≤ r) x : |cov r x| ≤ K := by
        have hdiff : |cov r x - c x| < 1 := by
          grind [Real.dist_eq]
        calc
          |cov r x| ≤ |cov r x - c x| + |c x| := Eq.trans_le (by simp) (abs_add_le _ _)
          _ ≤ K := (add_le_add (le_of_lt hdiff) (by
 exact (Real.norm_eq_abs _).symm.trans_le (c.norm_coe_le_norm x))).trans_eq (by ring)
      let covBCF r : BoundedContinuousFunction ℂ ℝ :=
        if hr : R ≤ r then
          BoundedContinuousFunction.mk (covCont r)
            ⟨2 * K, by
              intro x y
              rw [Real.dist_eq]
              exact ((abs_sub _ _).trans (add_le_add (hcovBound r hr x) (hcovBound r hr y))).trans_eq (by ring)⟩
        else c
      have hcovBCF_bound r x : |covBCF r x| ≤ K := by
        dsimp only [covBCF]
        bound
      have hcovBCF_eq r (hr : R ≤ r) x : covBCF r x = cov r x := by
        aesop
      let w : BoundedContinuousFunction ℂ ℝ := gmcExpBCF γ c K hcBound
      let u : ℝ → BoundedContinuousFunction ℂ ℝ := fun r => gmcExpBCF γ (covBCF r) K
        (hcovBCF_bound r)
      have hu r x : 0 ≤ u r x := Real.exp_nonneg _
      have hw x : 0 ≤ w x := Real.exp_nonneg _
      have heventR : ∀ᶠ r  in atTop, R ≤ r :=
        Filter.eventually_atTop.2 ⟨R, fun r hr => hr⟩
      have huEq r (hr : R ≤ r) x : u r x = Real.exp (γ * cov r x) := by
        change Real.exp (γ * covBCF r x) = Real.exp (γ * cov r x)
        grind
      have hwEq x : w x = Real.exp (γ * c x) := by
        rfl
      have huc : UniformContinuousOn (fun t  => Real.exp (γ * t)) (Set.Icc (-K) K) :=
        isCompact_Icc.uniformContinuousOn_of_continuous (by fun_prop)
      refine ⟨u, w, hu, hw, by
          rw [Metric.tendstoUniformly_iff]
          intro ε hε
          obtain ⟨δ, hδ, hcontrol⟩ := (Metric.uniformContinuousOn_iff.mp huc) ε hε
          have hclose  :=
            (Metric.tendstoUniformly_iff.mp hc) δ hδ
          filter_upwards [hclose, heventR] with r hclose hr x
          rw [hwEq, huEq r hr x]
          apply hcontrol (c x) ?_ (cov r x) ?_ (hclose x)
          · grind
          · have hbound := hcovBound r hr x
            grind, ?_⟩
      filter_upwards [heventR] with r hr x
      grind)
  let cutoffBCF : ℝ → Ω → (∀ _i : {i // i ∈ s}, ℝ) := fun r ω =>
    gmcTiltFiniteCoordinatePath s
      (fun f => X ω f + gaussianCovariance P (fun ω' => X ω' f) L)
      ((regularizedGMC P Xc γ r ω).withDensity
        fun z => ENNReal.ofReal (u r z))
  let limit : Ω → (∀ _i : {i // i ∈ s}, ℝ) := fun ω =>
    gmcTiltFiniteCoordinatePath s
      (fun f => X ω f + gaussianCovariance P (fun ω' => X ω' f) L)
      ((M ω).withDensity fun z => ENNReal.ofReal (w z))
  exact ⟨u, w, hu, hw, hconv, heventual, (show TendstoInMeasure P cutoffBCF atTop limit by
                                        apply tendstoInMeasure_pi_of_coord (μ := P) s
                                        intro i
                                        change TendstoInMeasure P
                                          (fun r ω => gmcTiltCoordinatePath (fun f => X ω f + ((fun f => gaussianCovariance P (fun ω => X ω f) L) : TestFn → ℝ) f)
                                            ((regularizedGMC P Xc γ r ω).withDensity
                                              fun z => ENNReal.ofReal (u r z)) i.1) atTop
                                          fun ω => gmcTiltCoordinatePath (fun f => X ω f + ((fun f => gaussianCovariance P (fun ω => X ω f) L) : TestFn → ℝ) f)
                                           ((M ω).withDensity fun z => ENNReal.ofReal (w z)) i.1
                                        rcases i.1 with f | j
                                        · intro ε hε
                                          simp [gmcTiltCoordinatePath, hε.ne']
                                        · cases j with
                                          | none =>
                                            apply regularizedGMC_varyingWithDensity_univ_mass_tendstoInMeasure <;> assumption
                                          | some j =>
                                            let leftVarying : ℝ → Ω → ℝ := fun r ω =>
                                              (((regularizedGMC P Xc γ r ω).withDensity
                                                fun z => ENNReal.ofReal (u r z)) (gmcLowerBox j)).toReal
                                            let rightVarying : ℝ → Ω → ℝ := fun r ω =>
                                              (((regularizedGMC P Xc γ r ω).withDensity
                                                fun z => ENNReal.ofReal (w z)) (gmcLowerBox j)).toReal
                                            let limitMass : Ω → ℝ := fun ω =>
                                              (((M ω).withDensity fun z => ENNReal.ofReal (w z))
                                                (gmcLowerBox j)).toReal
                                            exact tendstoInMeasure_add_of_sub_GMCFiniteCoordinateLimit (P := P) (f := leftVarying) (y := limitMass) rightVarying (by
                                                    simpa using
                                                      (by
                                                        let B := gmcLowerBox j
                                                        let μ : ℝ → Ω → Measure ℂ := fun r => regularizedGMC P Xc γ r
                                                        let diff : ℝ → ℂ → ℝ := fun r z => |u r z - w z|
                                                        let gap : ℝ → Ω → ℝ≥0∞ := fun r ω => ∫⁻ z,
                                                          ENNReal.ofReal (diff r z) ∂μ r ω
                                                        let refMass  := gmcReferenceMeasure Set.univ
                                                        have hμMeas r  := regularizedGMC_measurable (P := P) (X := X) (Xc := Xc) γ r hX hXc
                                                        have hgapMeas r : Measurable (gap r) := by
                                                          fun_prop
                                                        have hdiffBound r z : diff r z ≤ ‖_ - w‖ := (Real.norm_eq_abs _).symm.trans_le ((u r - w).norm_coe_le_norm z)
                                                        have hnorm : Tendsto (fun r  => ‖u r - w‖) atTop (𝓝 0) := by
                                                          rw [Metric.tendsto_nhds]
                                                          intro ε hε
                                                          filter_upwards [((Metric.tendstoUniformly_iff.mp hconv) (ε / 2) (by linarith))] with r hr
                                                          have hle : ‖u r - w‖ ≤ ε / 2 := by
                                                            apply (BoundedContinuousFunction.norm_le (by linarith)).2
                                                            intro z
                                                            rw [Real.norm_eq_abs]
                                                            exact le_of_lt (by simp_all [Real.dist_eq, abs_sub_comm])
                                                          have hstrict : ε / 2 < ε := by linarith
                                                          have hle'  := lt_of_le_of_lt hle hstrict
                                                          simp_all
                                                        have hgapExpectation r :
                                                            ∫⁻ ω, gap r ω ∂P = ∫⁻ z, ENNReal.ofReal _ ∂gmcReferenceMeasure := regularizedGMC_lintegral_test_eq_reference (P := P) (X := X) (Xc := Xc) γ r hX hXc (by fun_prop)
                                                        have hgapBound r :
                                                            ∫⁻ z, ENNReal.ofReal (diff r z) ∂gmcReferenceMeasure ≤
                                                              ENNReal.ofReal ‖u r - w‖ * refMass := by
                                                          calc
                                                            _ ≤
                                                                ∫⁻ z, ENNReal.ofReal ‖u r - w‖ ∂gmcReferenceMeasure := by
                                                                  apply lintegral_mono
                                                                  intro z
                                                                  apply ENNReal.ofReal_le_ofReal <;> grind
                                                            _ = _ := by
                                                                  rw [lintegral_const]
                                                        rw [tendstoInMeasure_iff_norm]
                                                        intro ε hε
                                                        let den  := ENNReal.ofReal ε
                                                        have hden0 : den ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
                                                        have hdenTop : den ≠ ∞ := ENNReal.ofReal_ne_top
                                                        have hrefTop : refMass ≠ ∞ := gmcReferenceMeasure_univ_ne_top
                                                        have hprobT : Tendsto (fun r  =>
                                                            (ENNReal.ofReal ‖u r - w‖ * refMass) / den) atTop (𝓝 0) := by
                                                          have hOf  := (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
                                                          have hmul' := ((ENNReal.continuous_mul_const hrefTop).tendsto
                                                            _).comp hOf
                                                          change Tendsto (fun r : ℝ => ENNReal.ofReal _ * refMass) atTop
                                                            _ at hmul'
                                                          have hmul : Tendsto (fun r : ℝ => ENNReal.ofReal ‖u r - w‖ * refMass)
                                                              atTop (𝓝 0) := by simpa using hmul'
                                                          have hdiv := (ENNReal.continuous_div_const den hden0).tendsto 0
                                                          have hdiv' := hdiv.comp hmul
                                                          change Tendsto (fun r : ℝ => _ / den) atTop
                                                            _ at hdiv'
                                                          simpa using hdiv'
                                                        have hεevent (r : ℝ) : P {ω | ε ≤ |(((μ r ω).withDensity
                                                              fun z => ENNReal.ofReal (u r z)) B).toReal -
                                                              (((μ r ω).withDensity fun z => ENNReal.ofReal (w z)) B).toReal|} ≤
                                                              (ENNReal.ofReal ‖u r - w‖ * refMass) / den := by
                                                          have hfinite : ∀ᵐ ω ∂P, IsFiniteMeasure (μ r ω) := by
                                                            have hmass : ∫⁻ ω, (μ r ω) Set.univ ∂P = gmcReferenceMeasure Set.univ := by
                                                              simpa using regularizedGMC_lintegral_test_eq_reference (P := P) (X := X) (Xc := Xc) (φ := (fun _  => (1 : ℝ≥0∞))) γ r hX hXc measurable_const
                                                            have hm  :=
                                                              (Measure.measurable_coe MeasurableSet.univ).comp (hμMeas r)
                                                            filter_upwards [ae_lt_top hm (by grind)] with ω hω
                                                            exact ⟨hω⟩
                                                          have hsub : ∀ᵐ ω ∂P,
                                                              ε ≤ |(((μ r ω).withDensity fun z => ENNReal.ofReal (u r z)) B).toReal -
                                                                  (((μ r ω).withDensity fun z => ENNReal.ofReal (w z)) B).toReal| →
                                                                ENNReal.ofReal ε ≤ gap r ω := by
                                                            filter_upwards [hfinite] with ω hμfin hω
                                                            have hmassU := regularizedGMC_withDensity_box_mass_eq_indicator_integral (P := P) (Xc := Xc) (γ := γ) (r := r) (ω := ω) j (hu r) hμfin
                                                            have hmassV := regularizedGMC_withDensity_box_mass_eq_indicator_integral (P := P) (Xc := Xc) (γ := γ) (r := r) (w := w) (ω := ω) j hw hμfin
                                                            let fU  := B.indicator (u r)
                                                            let fV  := B.indicator w
                                                            have hfU  := (u r).continuous.measurable.indicator
                                                              (gmcLowerBox_measurableSet j)
                                                            have hfV  := w.continuous.measurable.indicator
                                                              (gmcLowerBox_measurableSet j)
                                                            have hUbd : ∀ᵐ z ∂μ r ω, ‖fU z‖ ≤ ‖u r‖ := by
                                                              filter_upwards [] with z
                                                              by_cases hz : z ∈ B
                                                              · simpa [fU, hz, Real.norm_eq_abs] using (u r).norm_coe_le_norm z
                                                              simp [fU, hz]
                                                            have hVbd : ∀ᵐ z ∂μ r ω, ‖fV z‖ ≤ ‖w‖ := by
                                                              filter_upwards [] with z
                                                              by_cases hz : z ∈ B
                                                              · simpa [fV, hz, Real.norm_eq_abs] using w.norm_coe_le_norm z
                                                              simp [fV, hz]
                                                            have hmemU  :=
                                                              @MemLp.of_bound ℂ ℝ _ 1 _ _ hμfin fU hfU.aestronglyMeasurable
                                                                _ hUbd
                                                            have hmemV  :=
                                                              @MemLp.of_bound ℂ ℝ _ 1 _ _ hμfin fV hfV.aestronglyMeasurable
                                                                _ hVbd
                                                            have hdist := dist_integral_le_lintegral_edist
                                                              (hmemU.integrable (by simp))
                                                              (hmemV.integrable (by simp))
                                                            have hmassEq :
                                                                (((μ r ω).withDensity fun z => ENNReal.ofReal (u r z)) B).toReal -
                                                                  (((μ r ω).withDensity fun z => ENNReal.ofReal (w z)) B).toReal =
                                                                ∫ z, fU z ∂μ r ω - ∫ z, fV z ∂μ r ω := by
                                                              grind
                                                            rw [hmassEq] at hω
                                                            have hgap : ∫⁻ z, edist (fU z) (fV z) ∂μ r ω ≤ gap r ω := by
                                                              apply lintegral_mono
                                                              intro z
                                                              by_cases hz : z ∈ B
                                                              · aesop
                                                              simp [fU, fV, hz]
                                                            have hgapTop : gap r ω ≠ ∞ := by
                                                              apply ne_of_lt
                                                              calc
                                                                _ ≤ ∫⁻ z, ENNReal.ofReal ‖u r - w‖ ∂μ r ω := by
                                                                  apply lintegral_mono
                                                                  intro z
                                                                  apply ENNReal.ofReal_le_ofReal <;> grind
                                                                _ < ∞ := by
                                                                  rw [lintegral_const]
                                                                  apply ENNReal.mul_lt_top <;> simp_all
                                                            have hdist2 : dist _ (∫ z, fV z ∂μ r ω) ≤
                                                                _ := hdist.trans (ENNReal.toReal_mono hgapTop hgap)
                                                            have hdist' : |(∫ z, fU z ∂μ r ω) - ∫ z, fV z ∂μ r ω| ≤
                                                                (gap r ω).toReal := hdist2
                                                            grind [ENNReal.ofReal_le_iff_le_toReal]
                                                          have hmarkov : P {ω | ENNReal.ofReal ε ≤ _} ≤
                                                              _ / den := meas_ge_le_lintegral_div (hgapMeas r).aemeasurable hden0 hdenTop
                                                          exact ((measure_mono_ae hsub).trans hmarkov).trans (Eq.trans_le (by rw [hgapExpectation]) (ENNReal.div_le_div_right (hgapBound r) den))
                                                        have hprob : Tendsto (fun r  => P {ω | ε ≤ |(
                                                            (((μ r ω).withDensity fun z => ENNReal.ofReal (u r z)) B).toReal -
                                                            (((μ r ω).withDensity fun z => ENNReal.ofReal (w z)) B).toReal)|})
                                                            atTop (𝓝 0) := by
                                                          apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
                                                            tendsto_const_nhds hprobT
                                                          · exact Filter.Eventually.of_forall fun r => bot_le
                                                          · exact Filter.Eventually.of_forall hεevent
                                                        simpa using hprob)) (by
                                                    simpa using
                                                      regularizedGMC_withDensity_box_mass_tendstoInMeasure (P := P) (X := X) (Xc := Xc) (M := M) (w := w) γ hX hXc hM hw j)).congr' (by
      filter_upwards [heventual] with r hr
      aesop) EventuallyEq.rfl⟩

omit hX hXc hM hL in
/-- The uniform limit of the bounded-continuous covariance exponential weights is the stated
exponential of the limiting covariance profile. -/
theorem equatorGFF_expCovariance_weight_limit_value
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ) (L : Ω → ℝ) (γ : ℝ)
    (c : BoundedContinuousFunction ℂ ℝ)
    (hc : TendstoUniformly
      (fun r z => gaussianCovariance P (fun ω => Xc ω z r) L) c atTop)
    (u : ℝ → BoundedContinuousFunction ℂ ℝ)
    (w : BoundedContinuousFunction ℂ ℝ)
    (hconv : TendstoUniformly (fun r z => u r z) w atTop)
    (heventual : ∀ᶠ r  in atTop, ∀ z ,
      u r z = Real.exp (γ * gaussianCovariance P (fun ω => Xc ω z r) L))
    (z : ℂ) : w z = Real.exp (γ * c z) := tendsto_nhds_unique (hconv.tendsto_at z) (((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul (hc.tendsto_at z))).congr' (show (fun r  => u r z) =ᶠ[atTop]
                                        fun r => Real.exp _ by
                                        filter_upwards [heventual] with r hr
                                        grind).symm)

/-- Equality of the finite-dimensional weak limits passes the exact finite-radius
Cameron--Martin identity to the limiting chaos coordinates. -/
theorem equatorGFF_finiteGmcCoordinate_limit_law (hc : TendstoUniformly
      (fun r z => gaussianCovariance P (fun ω => Xc ω z r) L) c atTop) :
    Measure.map
      (fun ω => gmcTiltFiniteCoordinatePath s (fun f => X ω f) (M ω))
      (P.withDensity (fun ω => ENNReal.ofReal
        (Real.exp (L ω - gaussianVariance P L / 2)))) =
    Measure.map
      (fun ω => gmcTiltFiniteCoordinatePath s
        (fun f => X ω f + gaussianCovariance P (fun ω' => X ω' f) L)
        ((M ω).withDensity (fun z => ENNReal.ofReal (Real.exp (γ * c z))))) P := by
  classical
  let density : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal
    (Real.exp (L ω - gaussianVariance P L / 2))
  let Q  := P.withDensity density
  let field : Ω → TestFn → ℝ := fun ω f => X ω f
  let shift : TestFn → ℝ := fun f => gaussianCovariance P (fun ω => X ω f) L
  let leftCutoff : ℝ → Ω → (∀ _i : {i // i ∈ s}, ℝ) := fun r ω =>
    gmcTiltFiniteCoordinatePath s (field ω) (regularizedGMC P Xc γ r ω)
  let leftLimit : Ω → (∀ _i : {i // i ∈ s}, ℝ) := fun ω =>
    gmcTiltFiniteCoordinatePath s (field ω) (M ω)
  obtain ⟨u, w, hu, hw, hconv, heventual, hrightMeasure⟩ :=
    equatorGFF_expCovariance_finiteCoordinate_tendstoInMeasure hX hXc hM hL s hc
  let rightCutoff : ℝ → Ω → (∀ _i : {i // i ∈ s}, ℝ) := fun r ω =>
    gmcTiltFiniteCoordinatePath s (fun f => field ω f + shift f)
      ((regularizedGMC P Xc γ r ω).withDensity
        fun z => ENNReal.ofReal (Real.exp
         (γ * gaussianCovariance P (fun ω' => Xc ω' z r) L)))
  let rightLimit : Ω → (∀ _i : {i // i ∈ s}, ℝ) := fun ω =>
    gmcTiltFiniteCoordinatePath s (fun f => field ω f + shift f)
      ((M ω).withDensity fun z => ENNReal.ofReal (w z))
  have hwEq (z : ℂ) : w z = Real.exp (γ * c z) := by
    exact equatorGFF_expCovariance_weight_limit_value
      P Xc L γ c hc u w hconv heventual z
  have hfield : Measurable field := by
    rw [measurable_pi_iff]
    exact fun f => (hX.2 f).1
  have hshiftMeas : Measurable (fun ω f => field ω f + shift f) := by
    fun_prop
  have hmass : ∫⁻ ω, density ω ∂P = 1 := @equatorGFF_gaussianL2_tilt_density_integral_eq_one Ω _ P hX.1 X hX Xc hXc L hL
  have hQprob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    simp_all [Q]
  have hleftDistAux [IsProbabilityMeasure Q]  :=
    (show TendstoInMeasure Q leftCutoff atTop leftLimit by
      let density : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal
        (Real.exp (L ω - gaussianVariance P L / 2))
      have hdenAEMeas : AEMeasurable density P := by
        have hLmeas  := hL.1.aestronglyMeasurable.aemeasurable
        fun_prop
      have hdenNe : ∀ᵐ ω ∂P, density ω ≠ 0 := by
        filter_upwards [] with ω
        positivity
      obtain ⟨proxy, hproxyMeas, hproxyAE⟩ :=
        (show ∃ G : Ω → (∀ _i : {i // i ∈ s}, ℝ), Measurable G ∧ (fun ω => gmcTiltFiniteCoordinatePath s (fun f => X ω f) (M ω)) =ᵐ[P] G by
          obtain ⟨E, hE, hEae⟩ := equatorGFF_GMC_finiteEval_field_proxy P X hX γ M hM
          let eval : Ω → TestFn → ℝ := fun ω f => X ω f
          let G : Ω →  ∀ _i : {i // i ∈ s}, ℝ  := fun ω i =>
            match i.1 with
            | .inl f => eval ω f
            | .inr j => (E (eval ω) j).toReal
          have hG : Measurable G := by
            rw [measurable_pi_iff]
            intro i
            cases hi : i.1 with
            | inl f =>
              simpa [G, hi] using (hX.2 f).1
            | inr j =>
              measurability
          have hEq : (fun ω => gmcTiltFiniteCoordinatePath s (eval ω) (M ω)) =ᵐ[P] G := by
            filter_upwards [hEae] with ω hω
            funext i
            cases hi : i.1 with
            | inl f =>
              simp_all [gmcTiltFiniteCoordinatePath, gmcTiltCoordinatePath, G]
            | inr j =>
              simp only [gmcTiltFiniteCoordinatePath, gmcTiltCoordinatePath, G, hi, eval]
              convert congrArg ENNReal.toReal (congrFun hω j) using 1
              rfl
          grind)
      exact (tendstoInMeasure_withDensity_of_lintegral_lt_top density
               (by rw [show ∫⁻ ω, density ω ∂P = 1 by
                       assumption]; norm_num) (fun r => (measurable_gmcTiltFiniteCoordinatePath s).comp
                                               (Measurable.prodMk (by
               assumption)
                                                 (regularizedGMC_measurable γ r hX hXc))) hproxyMeas ((regularizedGMC_finiteCoordinatePath_tendstoInMeasure hX hXc hM s).congr_right (by assumption))).congr_right ((withDensity_ae_eq hdenAEMeas hdenNe).2 (by assumption)).symm).tendstoInDistribution fun r => ((show ∀ r, Measurable _ by
      intro r
      exact (measurable_gmcTiltFiniteCoordinatePath s).comp
        (Measurable.prodMk hfield (regularizedGMC_measurable γ r hX hXc))) r).aemeasurable
  have hrightDistAux [IsProbabilityMeasure P]  := (show TendstoInMeasure P rightCutoff atTop rightLimit by assumption).tendstoInDistribution fun r => ((show ∀ r, Measurable _ by
      intro r
      exact (measurable_gmcTiltFiniteCoordinatePath s).comp
        (Measurable.prodMk hshiftMeas
          (measurable_regularizedGMC_withDensity (γ := γ) hX hXc r (ENNReal.measurable_ofReal.comp
                                                                        (Real.measurable_exp.comp (measurable_const.mul (continuous_gaussianCovariance_circle_of_IsGaussianL2Limit hX r hXc hL).measurable)))))) r).aemeasurable
  have hcutlaw (r : ℝ) : Measure.map (leftCutoff r) Q = Measure.map (rightCutoff r) P := by
    dsimp [leftCutoff, rightCutoff, Q, density, field, shift]
    classical
    let density : Ω → _ := fun ω => ENNReal.ofReal
      (Real.exp (L ω - gaussianVariance P L / 2))
    let field : Ω → _ := fun ω => X ω
    let fieldShift : Ω → _ := fun ω f => X ω f +
      gaussianCovariance P (fun ω' => X ω' f) L
    let leftPath : Ω → _ := fun ω =>
      gmcTiltFiniteCoordinatePath s (field ω) (regularizedGMC P Xc γ r ω)
    let rightPath : Ω → _ := fun ω =>
      gmcTiltFiniteCoordinatePath s (fieldShift ω)
        ((regularizedGMC P Xc γ r ω).withDensity fun z => ENNReal.ofReal
         (Real.exp (γ * gaussianCovariance P (fun ω' => Xc ω' z r) L)))
    have hfieldShift : Measurable fieldShift := by
      assumption
    have hregMeas  :=
      regularizedGMC_measurable γ r hX hXc
    have hcovCont  :=
      continuous_gaussianCovariance_circle_of_IsGaussianL2Limit hX r hXc hL
    have hweight : Measurable (fun z : ℂ => ENNReal.ofReal
        (Real.exp (γ * _))) :=
      ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (measurable_const.mul hcovCont.measurable))
    have hleft : Measurable leftPath := (measurable_gmcTiltFiniteCoordinatePath s).comp
                                    (Measurable.prodMk (by
        assumption) hregMeas)
    have hregWeighted : Measurable (fun ω =>
        (regularizedGMC P Xc γ r ω).withDensity fun z => ENNReal.ofReal
         (Real.exp (γ * gaussianCovariance P (fun ω' => Xc ω' z r) L))) := by
      apply Measure.measurable_of_measurable_coe
      intro A hA
      rw [show (fun ω => (regularizedGMC P Xc γ r ω).withDensity
          _ A) =
          fun ω => ∫⁻ z, A.indicator (fun z => ENNReal.ofReal
            (Real.exp (γ * gaussianCovariance P (fun ω' => Xc ω' z r) L))) z ∂regularizedGMC P Xc γ r ω by simp_all]
      fun_prop
    have hright : Measurable rightPath := (measurable_gmcTiltFiniteCoordinatePath s).comp
                                      (Measurable.prodMk hfieldShift hregWeighted)
    apply Measure.ext
    intro A hA
    let F : _ → _ → ℝ≥0∞ := fun q μ =>
      if gmcTiltFiniteCoordinatePath s q μ ∈ A then 1 else 0
    have hEqInt := equatorGFF_tilted_test_regularizedGMC_cutoff_lintegral γ hX hXc r hL F (by
        dsimp [F]
        exact Measurable.ite (hA.preimage (measurable_gmcTiltFiniteCoordinatePath s)) measurable_const measurable_const)
    have hPreLeft  := hA.preimage hleft
    have hPreRight  := hA.preimage hright
    have hleftInt : (∫⁻ ω in leftPath ⁻¹' A, density ω ∂P) =
        ∫⁻ ω, density ω * F (field ω) (regularizedGMC P Xc γ r ω) ∂P := by
      rw [← lintegral_indicator hPreLeft]
      apply lintegral_congr_ae
      filter_upwards [] with ω
      by_cases hx : leftPath ω ∈ A <;> simp [Set.indicator, F, leftPath, field, hx]
    have hrightInt : (P (rightPath ⁻¹' A)) =
        ∫⁻ ω, F (fieldShift ω)
          ((regularizedGMC P Xc γ r ω).withDensity fun z => ENNReal.ofReal
           (Real.exp (γ * gaussianCovariance P (fun ω' => Xc ω' z r) L))) ∂P := by
      calc
        _ =
            ∫⁻ ω, (rightPath ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
              simp_all
        _ = _ := by
              rfl
    aesop
  have hseqAux [IsProbabilityMeasure Q] [IsProbabilityMeasure P] :
      (fun r : ℝ => (⟨Q.map (leftCutoff r), inferInstance⟩ :
        ProbabilityMeasure _)) = fun r =>
      (⟨P.map (rightCutoff r), inferInstance⟩ :
        ProbabilityMeasure _) := by
    simp_all
  have hrightTendsto := @TendstoInDistribution.tendsto
    (ι := ℝ) (E := ∀ _i : {i // i ∈ s}, ℝ) (Ω' := Ω)
    (Ω := fun _ : ℝ => Ω) (m := fun _ => inferInstance)
    (m' := inferInstance) (mE := inferInstance) inferInstance inferInstance
    (X := rightCutoff) (l := atTop) (Z := rightLimit)
    (μ := fun _ : ℝ => P) (fun _ => hX.1)
    (μ' := P) hX.1 (@hrightDistAux hX.1)
  rw [← @hseqAux hQprob hX.1] at hrightTendsto
  have hlimit := tendsto_nhds_unique (@TendstoInDistribution.tendsto
                   (ι := ℝ) (E := ∀ _i : {i // i ∈ s}, ℝ) (Ω' := Ω)
                   (Ω := fun _ : ℝ => Ω) (m := fun _ => inferInstance)
                   (m' := inferInstance) (mE := inferInstance) inferInstance inferInstance
                   (X := leftCutoff) (l := atTop) (Z := leftLimit)
                   (μ := fun _ : ℝ => Q) (fun _ => hQprob)
                   (μ' := Q) hQprob (@hleftDistAux hQprob)) hrightTendsto
  have hrightPath : (fun ω => gmcTiltFiniteCoordinatePath s
      (fun f => X ω f + gaussianCovariance P (fun ω' => X ω' f) L)
      ((M ω).withDensity fun z => ENNReal.ofReal (Real.exp (γ * c z)))) = rightLimit := by
    grind
  grind

/-- The complete product path of field evaluations and determining GMC masses has the tilted
law asserted by Cameron--Martin. -/
theorem equatorGFF_GMC_fullCoordinate_limit_law (hc : TendstoUniformly
      (fun r z => gaussianCovariance P (fun ω => Xc ω z r) L) c atTop) :
    Measure.map (fun ω => gmcTiltCoordinatePath (fun f => X ω f) (M ω))
      (P.withDensity (fun ω => ENNReal.ofReal
        (Real.exp (L ω - gaussianVariance P L / 2)))) =
    Measure.map (fun ω => gmcTiltCoordinatePath
      (fun f => X ω f + gaussianCovariance P (fun ω' => X ω' f) L)
      ((M ω).withDensity (fun z => ENNReal.ofReal (Real.exp (γ * c z))))) P := by
  classical
  let density : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal
    (Real.exp (L ω - gaussianVariance P L / 2))
  let Q  := P.withDensity density
  let leftPath : Ω → gmcTiltCoordinateIndex → ℝ := fun ω =>
    gmcTiltCoordinatePath (X ω) (M ω)
  let shift : TestFn → ℝ := fun f => gaussianCovariance P (fun ω => X ω f) L
  let rightPath : Ω → gmcTiltCoordinateIndex → ℝ := fun ω =>
    gmcTiltCoordinatePath (fun f => X ω f + shift f)
      ((M ω).withDensity fun z => ENNReal.ofReal (Real.exp (γ * c z)))
  have hmass : ∫⁻ ω, density ω ∂P = 1 := @equatorGFF_gaussianL2_tilt_density_integral_eq_one Ω _ P hX.1 X hX Xc hXc L hL
  have hQprob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    simp_all [Q]
  obtain ⟨leftProxy, hleftProxyMeas, hleftProxyAE⟩ :=
    (show ∃ G : Ω → gmcTiltCoordinateIndex → ℝ, Measurable G ∧ (fun ω => gmcTiltCoordinatePath (fun f => X ω f) (M ω)) =ᵐ[P] G by
      obtain ⟨E, hE, hEae⟩ := equatorGFF_GMC_finiteEval_field_proxy P X hX γ M hM
      let eval : Ω → TestFn → ℝ := fun ω f => X ω f
      have heval : Measurable eval := by
        rw [measurable_pi_iff]
        exact fun f => (hX.2 f).1
      let G : Ω → gmcTiltCoordinateIndex → ℝ := fun ω i =>
        match i with
        | .inl f => eval ω f
        | .inr j => (E (eval ω) j).toReal
      have hG : Measurable G := by
        rw [measurable_pi_iff]
        intro i
        cases i with
        | inl f => fun_prop
        | inr j =>
          fun_prop
      have hEq : (fun ω => gmcTiltCoordinatePath (eval ω) (M ω)) =ᵐ[P] G := by
        filter_upwards [hEae] with ω hω
        funext i
        cases i with
        | inl f => rfl
        | inr j =>
          change (M ω _).toReal = (E ..).toReal
          have hcoord := congrFun hω j
          change M ω (gmcTiltCoordinateSet j) = E .. at hcoord
          grind
      grind)
  have hdenAEMeas : AEMeasurable density P := by
    have hLmeas  := hL.1.aestronglyMeasurable.aemeasurable
    fun_prop
  have hdenNe : ∀ᵐ ω ∂P, density ω ≠ 0 := by
    filter_upwards [] with ω
    positivity
  have hleftProxyQ  := (withDensity_ae_eq hdenAEMeas hdenNe).2 (by assumption)
  have hleftAEMeas  :=
    hleftProxyMeas.aemeasurable.congr hleftProxyQ.symm
  obtain ⟨u, w, -, hw, hconv, heventual, -⟩ :=
    equatorGFF_expCovariance_finiteCoordinate_tendstoInMeasure hX hXc hM hL (∅ : Finset gmcTiltCoordinateIndex) hc
  have hwEq (z : ℂ)  := equatorGFF_expCovariance_weight_limit_value
                                              P Xc L γ c hc u w hconv heventual z
  obtain ⟨rightProxy, hrightProxyMeas, hrightProxyAE⟩ :=
    (show ∃ G : Ω → gmcTiltCoordinateIndex → ℝ, Measurable G ∧ (fun ω => gmcTiltCoordinatePath (fun f => X ω f + shift f) ((M ω).withDensity fun z => ENNReal.ofReal (w z))) =ᵐ[P] G by
      classical
      have heval : Measurable (fun ω f => X ω f) := by
        rw [measurable_pi_iff]
        exact fun f => (hX.2 f).1
      have hcoord (j : Option _) : ∃ g : (TestFn → ℝ) → ℝ, Measurable g ∧
            (fun ω => ((M ω).withDensity (fun z => ENNReal.ofReal (w z))
              (gmcTiltCoordinateSet j)).toReal) =ᵐ[P]
              fun ω => g (fun f => X ω f) := by
        let B := gmcTiltCoordinateSet j
        have hB : MeasurableSet B := by
          cases j with
          | none => exact MeasurableSet.univ
          | some i => exact gmcLowerBox_measurableSet i
        let H : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞ := fun _ μ =>
          (μ.withDensity fun z => ENNReal.ofReal (w z)) B
        have hH : Measurable (fun p : (TestFn → ℝ) × Measure ℂ => H p.1 p.2) := by
          have hEval : (fun μ : Measure ℂ =>
              (μ.withDensity fun z => ENNReal.ofReal (w z)) B) =
              fun μ => ∫⁻ z, B.indicator (fun z => ENNReal.ofReal (w z)) z ∂μ := by
            simp_all
          rw [show (fun p : (TestFn → ℝ) × Measure ℂ => H p.1 p.2) =
              fun p => ∫⁻ z, B.indicator _ z ∂p.2 by
                funext p
                exact congrFun hEval p.2]
          fun_prop
        obtain ⟨gE, hgE, hEq⟩ :=
          equatorGFF_GMC_function_field_proxy P X hX γ M hM H hH
        refine ⟨fun q => (gE q).toReal, ENNReal.measurable_toReal.comp hgE, ?_⟩
        filter_upwards [hEq] with ω hω
        grind
      choose g hg hEq using hcoord
      let eval : Ω → TestFn → ℝ := fun ω => X ω
      let G : Ω → gmcTiltCoordinateIndex → ℝ := fun ω i =>
        match i with
        | .inl f => eval ω f + shift f
        | .inr j => g j (eval ω)
      have hG : Measurable G := by
        rw [measurable_pi_iff]
        intro i
        cases i with
        | inl f => exact (hX.2 f).1.add measurable_const
        | inr j => fun_prop
      have hEqAll : (fun ω => gmcTiltCoordinatePath
          (fun f => X ω f + shift f)
          ((M ω).withDensity fun z => ENNReal.ofReal (w z))) =ᵐ[P] G := by
        filter_upwards [(ae_all_iff.mpr hEq)] with ω hω
        funext i
        cases i with
        | inl f => rfl
        | inr j => exact hω j
      grind)
  have hrightAEMeas  :=
    hrightProxyMeas.aemeasurable.congr (show rightPath =ᵐ[P] rightProxy by grind).symm
  let leftMeasure  := Measure.map leftPath Q
  let rightMeasure  := Measure.map rightPath P
  let C  :=
    MeasureTheory.measurableCylinders fun _ : gmcTiltCoordinateIndex => ℝ
  have hCylinder : ∀ A ∈ C, leftMeasure A = rightMeasure A := by
    intro A hA
    obtain ⟨s, S, hS, rfl⟩ :=
      (MeasureTheory.mem_measurableCylinders
         A).mp hA
    let leftFinite : Ω → (∀ _i : {i // i ∈ s}, ℝ) := fun ω =>
      gmcTiltFiniteCoordinatePath s (X ω) (M ω)
    let rightFinite : Ω → (∀ _i : {i // i ∈ s}, ℝ) := fun ω =>
      gmcTiltFiniteCoordinatePath s
        (fun f => X ω f + shift f)
        ((M ω).withDensity fun z => ENNReal.ofReal (Real.exp (γ * c z)))
    have hleftFiniteComp : leftFinite =
        (fun φ  => fun i  => φ i.1) ∘ leftPath := by
      rfl
    have hrightFiniteComp : rightFinite =
        (fun φ  => fun i  => φ i.1) ∘ rightPath := by
      rfl
    have hleftFiniteAEMeas : AEMeasurable leftFinite Q := by
      rw [hleftFiniteComp]
      fun_prop
    have hrightFiniteAEMeas : AEMeasurable rightFinite P := by
      rw [hrightFiniteComp]
      fun_prop
    have hFiniteLaw : Measure.map leftFinite Q = Measure.map rightFinite P := by
      apply equatorGFF_finiteGmcCoordinate_limit_law <;> assumption
    have hmap := congrArg (fun μ  => μ S) hFiniteLaw
    rw [Measure.map_apply_of_aemeasurable hleftFiniteAEMeas hS,
      Measure.map_apply_of_aemeasurable hrightFiniteAEMeas hS] at hmap
    calc
      leftMeasure (MeasureTheory.cylinder s S) = Q (leftPath ⁻¹' MeasureTheory.cylinder s S) := by
        rw [Measure.map_apply_of_aemeasurable hleftAEMeas hS.cylinder]
      _ = P (rightPath ⁻¹' MeasureTheory.cylinder s S) := Eq.trans (by rfl) (hmap.trans (by rfl))
      _ = rightMeasure (MeasureTheory.cylinder s S) := by
        simp [rightMeasure, Measure.map_apply_of_aemeasurable hrightAEMeas hS.cylinder]
  have hUnivC : Set.univ ∈ C :=
    MeasureTheory.univ_mem_measurableCylinders _
  exact @ext_of_generate_finite _ _ leftMeasure rightMeasure C
    ((MeasureTheory.generateFrom_measurableCylinders
       ).symm)
    MeasureTheory.isPiSystem_measurableCylinders ⟨by simp⟩ hCylinder (by grind)

omit hX hXc hM in
theorem gmcTilt_density_aemeasurable :
    let density : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal
      (Real.exp (L ω - gaussianVariance P L / 2))
    AEMeasurable density P ∧ ∀ᵐ ω ∂P, density ω ≠ 0 := by
  constructor
  · have hLmeas  := hL.1.aestronglyMeasurable.aemeasurable
    fun_prop
  · filter_upwards [] with ω
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

/-- General GMC Cameron--Martin identity for every measurable nonnegative functional of the
test field and the limiting chaos measure. -/
theorem equatorGFF_GMC_tilt (hγ : 0 < γ) (hγ2 : γ < 2) (hc : TendstoUniformly
      (fun r x => gaussianCovariance P (fun ω => Xc ω x r) L) c atTop) {H : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞} (hH : Measurable (fun q : (TestFn → ℝ) × Measure ℂ => H q.1 q.2)) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (L ω - gaussianVariance P L / 2)) *
        H (fun f => X ω f) (M ω) ∂P) =
      ∫⁻ ω, H (fun f => X ω f + gaussianCovariance P (fun ω => X ω f) L)
        ((M ω).withDensity (fun x => ENNReal.ofReal (Real.exp (γ * c x)))) ∂P := by
  classical
  let density : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal
    (Real.exp (L ω - gaussianVariance P L / 2))
  let eval : Ω → TestFn → ℝ := fun ω => X ω
  let shift : TestFn → ℝ := fun f => gaussianCovariance P (fun ω => X ω f) L
  let leftPath : Ω → gmcTiltCoordinateIndex → ℝ := fun ω =>
    gmcTiltCoordinatePath (eval ω) (M ω)
  let rightPath : Ω → gmcTiltCoordinateIndex → ℝ := fun ω =>
    gmcTiltCoordinatePath (fun f => eval ω f + shift f)
      ((M ω).withDensity fun z => ENNReal.ofReal (Real.exp (γ * c z)))
  let decode : (gmcTiltCoordinateIndex → ℝ) →
      (TestFn → ℝ) × (Option (ℚ × ℚ) → ℝ≥0∞) := fun v =>
    (fun f => v (.inl f), fun j => ENNReal.ofReal (v (.inr j)))
  obtain ⟨G, hG, hGfactor⟩ := gmc_measurable_function_factors_through_finite_eval H hH
  let K : (gmcTiltCoordinateIndex → ℝ) → ℝ≥0∞ := fun v => G (decode v)
  have hK : Measurable K := hG.comp (by fun_prop)
  obtain ⟨u, w, -, hw, hconv, heventual, -⟩ :=
    equatorGFF_expCovariance_finiteCoordinate_tendstoInMeasure hX hXc hM hL (∅) hc
  have hwEq  := (equatorGFF_expCovariance_weight_limit_value
                                                   P Xc L γ c hc u w hconv heventual)
  obtain ⟨leftProxy, hleftProxyMeas, hleftProxyAE⟩ :=
    (show ∃ G : Ω → gmcTiltCoordinateIndex → ℝ, Measurable G ∧ (fun ω => gmcTiltCoordinatePath (fun f => X ω f) (M ω)) =ᵐ[P] G by
      obtain ⟨E, hE, hEae⟩ := equatorGFF_GMC_finiteEval_field_proxy P X hX γ M hM
      let eval : Ω → TestFn → ℝ := fun ω f => X ω f
      have heval : Measurable eval := by
        rw [measurable_pi_iff]
        exact fun f => (hX.2 f).1
      let G : Ω → gmcTiltCoordinateIndex → ℝ := fun ω i =>
        match i with
        | .inl f => eval ω f
        | .inr j => (E (eval ω) j).toReal
      have hG : Measurable G := by
        rw [measurable_pi_iff]
        intro i
        cases i with
        | inl f => fun_prop
        | inr j =>
          fun_prop
      have hEq : (fun ω => gmcTiltCoordinatePath (eval ω) (M ω)) =ᵐ[P] G := by
        filter_upwards [hEae] with ω hω
        funext i
        cases i with
        | inl f => rfl
        | inr j =>
          change (M ω _).toReal = _
          have hcoord := congrFun hω j
          change M ω (gmcTiltCoordinateSet j) = _ at hcoord
          grind
      grind)
  have hleftAE_P : leftPath =ᵐ[P] leftProxy := by
    assumption
  have hdenData := gmcTilt_density_aemeasurable hL
  have hdenAEMeas : AEMeasurable density P := by
    exact hdenData.1
  have hdenNe : ∀ᵐ ω ∂P, density ω ≠ 0 := by
    grind
  obtain ⟨rightProxy, hrightProxyMeas, hrightProxyAE⟩ :=
    (show ∃ G : Ω → gmcTiltCoordinateIndex → ℝ, Measurable G ∧ (fun ω => gmcTiltCoordinatePath (fun f => X ω f + shift f) ((M ω).withDensity (fun z => ENNReal.ofReal (w z)))) =ᵐ[P] G by
      classical
      have heval : Measurable (fun ω f => X ω f) := by
        rw [measurable_pi_iff]
        exact fun f => (hX.2 f).1
      have hcoord (j : Option _) : ∃ g : (TestFn → ℝ) → ℝ, Measurable g ∧
            (fun ω => ((M ω).withDensity (fun z => ENNReal.ofReal (w z))
              (gmcTiltCoordinateSet j)).toReal) =ᵐ[P]
              fun ω => g (fun f => X ω f) := by
        let B := gmcTiltCoordinateSet j
        have hB : MeasurableSet B := by
          cases j with
          | none => exact MeasurableSet.univ
          | some i => exact gmcLowerBox_measurableSet i
        let H : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞ := fun _ μ =>
          (μ.withDensity fun z => ENNReal.ofReal (w z)) B
        have hH : Measurable (fun p : (TestFn → ℝ) × Measure ℂ => H p.1 p.2) := by
          have hEval : (fun μ : Measure ℂ =>
              (μ.withDensity fun z => ENNReal.ofReal (w z)) B) =
              fun μ => ∫⁻ z, B.indicator (fun z => ENNReal.ofReal (w z)) z ∂μ := by
            simp_all
          rw [show (fun p : (TestFn → ℝ) × Measure ℂ => H p.1 p.2) =
              fun p => ∫⁻ z, B.indicator _ z ∂p.2 by
                funext p
                exact congrFun hEval p.2]
          fun_prop
        obtain ⟨gE, hgE, hEq⟩ :=
          equatorGFF_GMC_function_field_proxy P X hX γ M hM H hH
        refine ⟨fun q => (gE q).toReal, ENNReal.measurable_toReal.comp hgE, ?_⟩
        filter_upwards [hEq] with ω hω
        grind
      choose g hg hEq using hcoord
      let eval : Ω → TestFn → ℝ := fun ω => X ω
      let G : Ω → gmcTiltCoordinateIndex → ℝ := fun ω i =>
        match i with
        | .inl f => eval ω f + shift f
        | .inr j => g j (eval ω)
      have hG : Measurable G := by
        rw [measurable_pi_iff]
        intro i
        cases i with
        | inl f => exact (hX.2 f).1.add measurable_const
        | inr j => fun_prop
      have hEqAll : (fun ω => gmcTiltCoordinatePath
          (fun f => X ω f + shift f)
          ((M ω).withDensity fun z => ENNReal.ofReal (w z))) =ᵐ[P] G := by
        filter_upwards [(ae_all_iff.mpr hEq)] with ω hω
        funext i
        cases i with
        | inl f => rfl
        | inr j => exact hω j
      grind)
  have hweightEq ω :
      (M ω).withDensity (fun z => ENNReal.ofReal (w z)) =
      (M ω).withDensity (fun z => ENNReal.ofReal (Real.exp (γ * c z))) := by
    grind
  have hrightAE_P : rightPath =ᵐ[P] rightProxy := by
    grind
  have hjoint := equatorGFF_GMC_fullCoordinate_limit_law hX hXc hM hL hc
  have hFiniteLeft ω  := hM.1 ω
  have hDecodeLeft ω : decode (leftPath ω) =
      (eval ω, gmcFiniteMeasureEval ⟨M ω, hFiniteLeft ω⟩) := by
    apply Prod.ext
    · rfl
    · funext j
      simp only [decode, leftPath, gmcTiltCoordinatePath,
        gmcFiniteMeasureEval, gmcTiltCoordinateSet]
      rw [ENNReal.ofReal_toReal
        (by simp)]
      rfl
  have hLeftFactor ω : H (eval ω) (M ω) = K (leftPath ω) := by
    have hfactor := congrFun hGfactor (eval ω, ⟨M ω, hFiniteLeft ω⟩)
    aesop
  have hFiniteRight ω : IsFiniteMeasure
      ((M ω).withDensity fun z => ENNReal.ofReal (Real.exp (γ * c z))) := by
    rw [← hweightEq ω]
    apply MeasureTheory.isFiniteMeasure_withDensity
    have hbound :  ∫⁻ z, ENNReal.ofReal (w z) ∂((M ω) : _)  ≤ ENNReal.ofReal ‖w‖ * _ := (lintegral_mono (by
                                                                                     intro z
                                                                                     apply ENNReal.ofReal_le_ofReal
                                                                                     exact le_trans (le_abs_self _) (w.norm_coe_le_norm z))).trans_eq (lintegral_const _)
    grind [ENNReal.mul_ne_top, ENNReal.ofReal_ne_top, measure_lt_top]
  have hDecodeRight ω : decode (rightPath ω) =
      ((fun f => eval ω f + shift f),
        gmcFiniteMeasureEval ⟨(M ω).withDensity
          fun z => ENNReal.ofReal (Real.exp (γ * c z)), hFiniteRight ω⟩) := by
    apply Prod.ext
    · rfl
    · funext j
      simp only [decode, rightPath, gmcTiltCoordinatePath,
        gmcFiniteMeasureEval, gmcTiltCoordinateSet]
      rw [ENNReal.ofReal_toReal
        (by simp)]
      rfl
  have hRightFactor ω :
      H (fun f => eval ω f + shift f)
        ((M ω).withDensity fun z => ENNReal.ofReal (Real.exp (γ * c z))) =
      K (rightPath ω) := by
    have hfactor := congrFun hGfactor
      ((fun f => eval ω f + shift f), ⟨(M ω).withDensity fun z => ENNReal.ofReal (Real.exp (γ * c z)), hFiniteRight ω⟩)
    aesop
  calc
    (∫⁻ ω, density ω * H (eval ω) (M ω) ∂P) =
        ∫⁻ ω, density ω * K (leftPath ω) ∂P := by
          grind
    _ = ∫⁻ ω, H (fun f => eval ω f + shift f)
        ((M ω).withDensity fun z => ENNReal.ofReal (Real.exp (γ * c z))) ∂P := (Eq.trans (by
symm
exact lintegral_withDensity_eq_lintegral_mul₀ hdenAEMeas (hK.aemeasurable.comp_aemeasurable (hleftProxyMeas.aemeasurable.congr hleftAE_P.symm))) ((lintegral_map' hK.aemeasurable (hleftProxyMeas.aemeasurable.congr ((withDensity_ae_eq hdenAEMeas hdenNe).2 hleftAE_P).symm)).symm.trans (by grind))).trans ((lintegral_map' hK.aemeasurable (hrightProxyMeas.aemeasurable.congr hrightAE_P.symm)).trans (by simp_all))

end DOZZ.Proofs
