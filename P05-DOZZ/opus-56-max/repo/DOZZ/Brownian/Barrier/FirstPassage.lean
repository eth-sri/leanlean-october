module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Probability.Martingale.OptionalSampling
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Topology.Order.Monotone

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The raw natural filtration of a pointwise measurable real process. -/
def brownianRawFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (hB : ∀ t, Measurable (B t)) :
    MeasureTheory.Filtration ℝ≥0 mΩ where
  seq t := ⨆ s : ℝ≥0, ⨆ (_ : s ≤ t), MeasurableSpace.comap (B s) inferInstance
  mono' := by
    intro s t hst
    refine iSup_le fun u => iSup_le fun hus => ?_
    exact le_iSup_of_le u (le_iSup_of_le (hus.trans hst) le_rfl)
  le' := by
    intro t
    refine iSup_le fun s => iSup_le fun _ => ?_
    exact (hB s).comap_le

variable {Ω E : Type*} [MeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω} (p : BrownianPath)
  {B : ℝ≥0 → Ω → ℝ} (β : ℝ) (hB : IsBrownianReal B P) (s T : ℝ≥0) (hβ : 0 < β) {τ : Ω → ℝ≥0}
  (h0 : p 0 < β) {A : Set Ω} (t : ℝ≥0) (θ : ℝ) (hT : T ≠ 0) {X : BrownianPath → E}

/-- The past-process map generates precisely the raw natural sigma algebra. -/
theorem brownianHistorySigma_eq :
    MeasurableSpace.comap (fun ω (u : Set.Iic s) => B u ω) inferInstance =
      ⨆ u : ℝ≥0, ⨆ (_ : u ≤ s), MeasurableSpace.comap (B u) inferInstance := by
  rw [MeasurableSpace.comap_process_pi]
  apply le_antisymm
  · refine iSup_le fun u => ?_
    exact le_iSup_of_le u.1 (le_iSup_of_le u.2 le_rfl)
  · refine iSup_le fun u => iSup_le fun hus => ?_
    exact le_iSup_of_le ⟨u, hus⟩ le_rfl

/-- Each fixed-time exponential of a Brownian motion is integrable. -/
theorem brownian_exp_integrable (hB : IsPreBrownianReal B P) {c : ℝ} :
    Integrable (fun ω => Real.exp (θ * B t ω + c)) P := by
  have h := (hB.hasLaw_eval t).integrable_comp (integrable_exp_mul_gaussianReal   θ)
  rw [show (fun ω => Real.exp _) =
      fun ω => Real.exp c * Real.exp (θ * B t ω) by
      grind [Real.exp_add]]
  fun_prop

/-- Every time marginal of the Brownian exponential martingale has mean one. -/
theorem brownian_exponential_expectation_one (hB : IsPreBrownianReal B P) :
    ∫ ω, Real.exp (θ * B t ω - θ ^ 2 * t / 2) ∂P = 1 := by
  rw [show (fun ω => Real.exp _) =
      fun ω => Real.exp (- (θ ^ 2 * t / 2)) * Real.exp (θ * B ..) by
      funext ω
      rw [← Real.exp_add]
      ring_nf, integral_const_mul, show ∫ ω, Real.exp _ ∂P =
      Real.exp _ by
      exact  mgf_gaussianReal (hB.hasLaw_eval t) θ , ← Real.exp_add]
  simp; ring

/-- The standard exponential Brownian process is a martingale for the raw natural filtration.
Pointwise measurability is stated explicitly because Mathlib's `IsBrownianReal` only records
almost-everywhere measurability of each evaluation. -/
theorem brownian_exponential_martingale
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hmeas : ∀ t, Measurable (B t)) (θ : ℝ) :
    MeasureTheory.Martingale
      (fun t ω => Real.exp (θ * B t ω - θ ^ 2 * t / 2))
      (brownianRawFiltration B hmeas) P := by
  let 𝓕 := brownianRawFiltration B hmeas
  have hP  :=
    (hB.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨?_, ?_⟩
  · intro t
    have hBt : Measurable[𝓕 t] (B t) := by
      apply Measurable.of_comap_le
      exact le_iSup_of_le t (by simp)
    fun_prop
  · intro s t hst
    let d  := t - s
    let Xf : Ω → ℝ≥0 → ℝ := fun ω u => B (s + u) ω - B s ω
    let Xh : Ω → Set.Iic s → ℝ := fun ω u => B u ω
    let mF  := MeasurableSpace.comap Xf inferInstance
    let mH  := MeasurableSpace.comap Xh inferInstance
    let  := mΩ
    let G (f : ℝ≥0 → ℝ) := Real.exp (θ * f d - θ ^ 2 * d / 2)
    let g  := G ∘ Xf
    let M : ℝ≥0 → Ω → ℝ := fun u ω =>
      Real.exp (θ * B u ω - θ ^ 2 * u / 2)
    have hsd : s + d = t := add_tsub_cancel_of_le hst
    have hdist : (nndist (t : ℝ) (s : ℝ) : ℝ) = (d : ℝ) := by
      rw [show (nndist .. : ℝ) = (t : ℝ) - (s : ℝ) by
          simp_all [Real.dist_eq]]
      dsimp [d]
      exact (NNReal.coe_sub hst).symm
    have hpast : mH = 𝓕 s := brownianHistorySigma_eq  s
    have hXfMeas : Measurable[mΩ] Xf := by
      fun_prop
    have hXhMeas : Measurable[mΩ] Xh := by
      fun_prop
    have hInd  := hB.toIsPreBrownianReal.indepFun_shift s
    have hgMeas : Measurable[mF] g := (show Measurable G by fun_prop).comp (comap_measurable Xf)
    have hgStrong  := hgMeas.stronglyMeasurable
    have hpastLe : mH ≤ mΩ := hXhMeas.comap_le
    have hgCond  :=
      condExp_indep_eq (hXfMeas.comap_le : mF ≤ mΩ) hpastLe hgStrong hInd
    have hgIntExp : Integrable (fun ω => Real.exp (θ * (_ - _))) P := (hB.toIsPreBrownianReal.hasLaw_sub t s).integrable_comp
                                                                          (integrable_exp_mul_gaussianReal (μ := 0)
                                                                            (v := nndist ..) θ)
    have hgInt : Integrable g P := by
      have heq : g = fun ω => Real.exp (-(θ ^ 2 * (d : ℝ) / 2)) *
          Real.exp (θ * (B t ω - B s ω)) := by
        funext ω
        dsimp [g, G, Xf]
        rw [hsd, ← Real.exp_add]
        ring_nf
      rw [heq]
      fun_prop
    have hgMean : P[g] = 1 := by
      have heq : g = fun ω => Real.exp (-(θ ^ 2 * (d : ℝ) / 2)) *
          Real.exp (θ * (B t ω - B s ω)) := by
        funext ω
        dsimp [g, G, Xf]
        rw [hsd, ← Real.exp_add]
        ring_nf
      rw [heq, integral_const_mul, show ∫ ω, Real.exp _ ∂P = Real.exp ((nndist (t : ℝ) (s : ℝ) : ℝ) * θ ^ 2 / 2) by simpa [ProbabilityTheory.mgf] using  mgf_gaussianReal (hB.toIsPreBrownianReal.hasLaw_sub ..) θ, hdist, ← Real.exp_add]
      simp; ring
    have hMsStrong : StronglyMeasurable[mH] (M s) := by
      rw [hpast]
      have hBs : Measurable[𝓕 s] (B s) := by
        apply Measurable.of_comap_le
        change MeasurableSpace.comap _ inferInstance ≤
          ⨆ u , _
        exact le_iSup_of_le s (by simp)
      fun_prop
    have hMtInt : Integrable (M t) P := brownian_exp_integrable t θ hB.toIsPreBrownianReal
    have hfactor : (fun ω => M s ω * g ω) = M t := by
      funext ω
      dsimp [M, g, G, Xf]
      rw [hsd, ← Real.exp_add]
      congr 1
      dsimp [d]
      rw [NNReal.coe_sub hst]
      ring
    have hprodInt : Integrable (fun ω => M s ω * g ω) P := by
      rw [hfactor]
      assumption
    have hpull := condExp_mul_of_stronglyMeasurable_left hMsStrong hprodInt hgInt
    have hcondProd : P[fun ω => M s ω * g ω | mH] =ᵐ[P] M s := by
      filter_upwards [hpull, hgCond] with ω hpullω hcondω
      change P[_ * g | mH] ω = _
      simp_all
    grind

include hB

/-- Optional stopping for any bounded countable-range stopping time of the raw filtration. This
uses Mathlib's optional-sampling theorem directly and is the approximation input for general
bounded times. -/
theorem brownian_exponential_countable_range_optional_stopping (hmeas : ∀ t, Measurable (B t)) {τ : Ω → WithTop ℝ≥0} (hτ : MeasureTheory.IsStoppingTime
      (brownianRawFiltration B hmeas) τ) (hτT : ∀ ω, τ ω ≤ T) (hτrange : (Set.range τ).Countable) :
    ∫ ω, MeasureTheory.stoppedValue
        (fun t ω => Real.exp (θ * B t ω - θ ^ 2 * t / 2)) τ ω ∂P = 1 := by
  have hP  :=
    (hB.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  exact ((integral_congr_ae ((brownian_exponential_martingale hB hmeas θ).stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
                 hτ hτT hτrange)).trans (integral_condExp (hτ.measurableSpace_le_of_le hτT))).trans (brownian_exponential_expectation_one T θ hB.toIsPreBrownianReal)

/-- Continuous-time optional stopping follows from a bounded approximation by countable-range
stopping times. This is the Vitali-convergence step: all approximating stopped values are
conditional expectations of one fixed terminal value, hence uniformly integrable. -/
theorem brownian_exponential_bounded_optional_stopping_of_approx (hmeas : ∀ t, Measurable (B t)) {τn : ℕ → Ω → ℝ≥0} (hτnStop : ∀ n, MeasureTheory.IsStoppingTime
      (brownianRawFiltration B hmeas) (fun ω => (τn n ω))) (hτnT : ∀ n ω, τn n ω ≤ T) (hτnRange : ∀ n, (Set.range (fun ω => (τn n ω : WithTop ℝ≥0))).Countable) (hτnTendsto : ∀ᵐ ω ∂P, Tendsto (fun n => τn n ω) atTop (𝓝 (τ ω))) :
    ∫ ω, Real.exp (θ * B (τ ω) ω - θ ^ 2 * ((τ ω)) / 2) ∂P = 1 := by
  let M : ℝ≥0 → Ω → ℝ := fun t ω =>
    Real.exp (θ * B t ω - θ ^ 2 * t / 2)
  let F : ℕ → Ω → ℝ := fun n ω => M (τn n ω) ω
  let Fτ (ω : Ω) := M (τ ω) ω
  have hP  :=
    (hB.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have hStopped n ω :
      MeasureTheory.stoppedValue M (fun ω => (τn n ω)) ω = F n ω := by
    rfl
  have hStopCE n  := (brownian_exponential_martingale hB hmeas θ).stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
                                                      (hτnStop n) (fun ω => by exact_mod_cast hτnT n ω) (hτnRange n)
  have hFG n : (fun n => P[M T | (hτnStop n).measurableSpace]) n =ᵐ[P] F n := by
    filter_upwards [hStopCE n] with ω hω
    grind
  have hUI  := ((show Integrable _ P by
      exact brownian_exp_integrable T θ hB.toIsPreBrownianReal).uniformIntegrable_condExp fun n =>
                  (hτnStop n).measurableSpace_le_of_le
                    fun ω => by exact_mod_cast hτnT n ω).ae_eq hFG
  have hMcont : ∀ᵐ ω ∂P, Continuous (fun t => M t ω) := by
    filter_upwards [hB.cont] with ω hω
    fun_prop
  have hF_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (Fτ ω)) := by
    filter_upwards [hMcont, hτnTendsto] with ω hω hτω
    exact hω.continuousAt.tendsto.comp hτω
  have hFInt n : Integrable (F n) P := (integrable_condExp.congr (hFG n))
  have hIntegralTendsto  :=
    tendsto_integral_of_L1' Fτ (Filter.Eventually.of_forall hFInt) ((tendstoInMeasure_iff_tendsto_Lp_finite
                                                                 (by norm_num) (by simp)
                                                                (fun n => memLp_one_iff_integrable.mpr (hFInt n))
                                                                (memLp_one_iff_integrable.mpr (hUI.integrable_of_ae_tendsto hF_tendsto))).mp ⟨tendstoInMeasure_of_tendsto_ae (hUI.aestronglyMeasurable) hF_tendsto, hUI.1⟩)
  have hStopOne n  := Eq.trans (by rfl) (brownian_exponential_countable_range_optional_stopping hB T θ hmeas (hτnStop n) (fun ω => by exact_mod_cast hτnT n ω) (hτnRange n))
  aesop

omit hB

/-- The dyadic mesh used to approximate bounded stopping times from above. -/
def brownianDyadicMesh (n : ℕ) : ℝ≥0 := (2 : ℝ≥0) ^ n

/-- Round a nonnegative time upward to the next dyadic mesh point. -/
def brownianDyadicCeiling {Ω : Type*} (τ : Ω → ℝ≥0)
    (n : ℕ) (ω : Ω) : ℝ≥0 :=
  (Nat.ceil (τ ω * brownianDyadicMesh n) : ℝ≥0) / brownianDyadicMesh n

theorem brownian_dyadic_ceiling_upper {x q : ℝ≥0} (hq : 0 < q) :
     Nat.ceil (x * q)  / q ≤ x + q⁻¹ := by
  apply (div_le_iff₀ hq).2
  have hceil :  Nat.ceil (x * q)  ≤ x * q + 1 := LE.le.trans (by exact_mod_cast Nat.ceil_le_floor_add_one (x * q)) (add_le_add (Nat.floor_le zero_le) le_rfl)
  have hmul : (x + q⁻¹) * q = x * q + 1 := by
    field_simp
  grind

theorem brownian_dyadic_mesh_pos (n : ℕ) : 0 < brownianDyadicMesh n :=
  pow_pos (by positivity) n

/-- The dyadic ceilings of a bounded stopping time have countable range, stay below `T+1`, and
converge pointwise to the stopping time. -/
theorem brownian_dyadicCeiling_properties {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : MeasureTheory.Filtration ℝ≥0 mΩ} {τ : Ω → ℝ≥0} (hτ : MeasureTheory.IsStoppingTime 𝓕 (fun ω => (τ ω))) (T : ℝ≥0) (hτT : ∀ ω, τ ω ≤ T) :
    (∀ n, MeasureTheory.IsStoppingTime 𝓕
      (fun ω => (brownianDyadicCeiling τ n ω))) ∧
    (∀ n ω, brownianDyadicCeiling τ n ω ≤ T + 1) ∧
    (∀ ω, Tendsto (fun n => brownianDyadicCeiling τ n ω) atTop (𝓝 (τ ω))) ∧
    (∀ n, (Set.range (fun ω =>
      (brownianDyadicCeiling τ n ω : WithTop ℝ≥0))).Countable) := by
  refine ⟨ by
      intro n t
      let q := brownianDyadicMesh n
      let g :=  Nat.floor (t * q)  / q
      have hq  := brownian_dyadic_mesh_pos n
      rw [show {ω | (brownianDyadicCeiling .. : WithTop ℝ≥0) ≤ t} =
            {ω | τ ω ≤ g} by
          ext ω
          simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe]
          constructor
          · intro h
            have h₁  := (div_le_iff₀ hq).1 h
            exact (le_div_iff₀ hq).2 (by exact_mod_cast  Nat.ceil_le.mp ((Nat.le_floor_iff zero_le).2 (by assumption)) )
          · intro h
            have h₁  := (le_div_iff₀ hq).1 h
            apply (div_le_iff₀ hq).2
            exact_mod_cast (Nat.le_floor_iff zero_le).1 ((Nat.ceil_le).2 (by assumption))]
      apply 𝓕.mono (by
          apply (div_le_iff₀ hq).2
          exact_mod_cast Nat.floor_le  zero_le )
      simpa only [WithTop.coe_le_coe] using hτ.measurableSet_le g , ?_, ?_, ?_⟩
  · intro n ω
    have hq1 : 1 ≤  brownianDyadicMesh n  := one_le_pow₀ (by simp)
    exact ((brownian_dyadic_ceiling_upper (brownian_dyadic_mesh_pos n)).trans (add_le_add (hτT ω) le_rfl)).trans (add_le_add le_rfl (by bound))
  · intro ω
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa using tendsto_const_nhds.add (show Tendsto (fun n : ℕ => (brownianDyadicMesh n)⁻¹) atTop (𝓝 0) by
                                 have h := tendsto_pow_atTop_nhds_zero_of_lt_one
                                   (r := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num)
                                 simp_all [brownianDyadicMesh]))
    · intro n
      apply (le_div_iff₀ (brownian_dyadic_mesh_pos n)).2
      exact_mod_cast  Nat.le_ceil _
    · intro n
      exact brownian_dyadic_ceiling_upper (brownian_dyadic_mesh_pos n)
  · intro n
    let q := brownianDyadicMesh n
    apply Set.Countable.mono ?_ (Set.countable_range fun k : ℕ =>
      (((k : ℝ≥0) / q : ℝ≥0) : WithTop ℝ≥0))
    rintro x ⟨ω, rfl⟩
    refine ⟨Nat.ceil (τ ω * q), ?_⟩
    rfl

/-- The stopped sigma algebra localizes each event to every finite stopping-time fiber. -/
theorem brownian_stopped_event_fiber {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓕  fun ω =>  τ ω  ) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) (s : ℝ≥0) :
    MeasurableSet[𝓕 s] (A ∩ {ω | τ ω = s}) := by
  simpa only [WithTop.coe_eq_coe] using  (hτ.measurableSet_inter_eq_iff A s).mp (hA.inter (hτ.measurableSet_eq' s))

/-- A jointly measurable scalar process can be evaluated at any measurable random time. -/
theorem measurable_brownian_random_increment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (hBm : Measurable  fun p : ℝ≥0 × Ω => B p.1 p.2 )
    (τ : Ω → ℝ≥0) (hτm : Measurable τ) (t : ℝ≥0) :
    Measurable  fun ω => B (τ ω+t) ω-B (τ ω) ω  := by
  fun_prop

/-- Every finite raw stopping time is a measurable real-time random variable. -/
theorem measurable_finite_brownian_stoppingTime {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓕  fun ω =>  τ ω  ) : Measurable τ := by
  apply measurable_of_Iic
  intro s
  simpa only [Set.preimage,mem_Iic,WithTop.coe_le_coe] using  𝓕.le s _ (hτ.measurableSet_le s)

/-- Deterministic Brownian restart preserves the full evaluation-generated process law. -/
theorem brownian_shift_process_map_eq (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    P.map (fun ω t => B (s+t) ω-B s ω) = P.map  fun ω t => B t ω  := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  apply (map_eq_iff_forall_finset_map_restrict_eq
     (Measurable.of_eval fun t => (hm _).sub (hm s)).aemeasurable 
     (Measurable.of_eval hm).aemeasurable ).mpr
  intro I
  exact ((hB.shift s).hasLaw I).map_eq.trans (hB.hasLaw I).map_eq.symm

/-- Countable-range restart retains every finite joint increment law on each stopped-past event. -/
theorem brownian_countable_stopped_finite_setIntegral (hB : IsPreBrownianReal B P) (hm : ∀ s, Measurable (B s)) (hBm : Measurable (fun p : ℝ≥0 × Ω => B p.1 p.2)) (hτ : IsStoppingTime (brownianRawFiltration B hm) (fun ω => (τ ω : WithTop ℝ≥0))) (hc : (range τ).Countable) (hA : MeasurableSet[hτ.measurableSpace] A) {I : Type*} [Fintype I] (times : I → ℝ≥0) {F : (I → ℝ) → ℝ} (hF : Measurable F) {C : ℝ} (hbound : ∀ x, ‖F x‖ ≤ C) :
    (∫ ω in A, F (fun i => B (τ ω+times i) ω-B (τ ω) ω) ∂P) =
      P.real A*(∫ ω, F (fun i => B (times i) ω) ∂P) := by
  classical
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let _ := hc.to_subtype
  let S (s : range τ)  := A ∩ {ω | τ ω = s.1}
  have hs (s : range τ)  :=
    brownian_stopped_event_fiber hτ hA s.1
  have hsm (s : range τ)  := (brownianRawFiltration B hm).le s.1 _ (hs s)
  have hunion :  ⋃ s : range τ, S s  = A := by
    ext ω
    simp [S]
  have hdis : Pairwise  fun s u => Disjoint (S s) (S u)  := by
    intro s u hsu
    grind
  let L  := ∫ ω, F  fun i => B (times i) ω  ∂P
  have hlocal s :  ∫ ω in S s, (fun ω => F fun i => B (τ ω+times i) ω-B (τ ω) ω) ω ∂P  = ∫ _ in S s, L ∂P := (Eq.trans (by
                                                                                                   apply setIntegral_congr_fun (hsm s)
                                                                                                   intro ω hω
                                                                                                   grind) (show  ∫ ω in ( A ∩ {ω | τ ω = ↑s}  : Set Ω), F  fun i => B (s.1+times i) ω-B s.1 ω  ∂P  = P.real _* ∫ ω, F _ ∂P  by
      have hG : Measurable (fun f => F fun i => f (times i) : (_ → ℝ) → ℝ) := hF.comp (by fun_prop)
      have hind := (IndepFun_iff_Indep ..).mp (hB.indepFun_shift s.1).symm
      rw [brownianHistorySigma_eq (B := B) s.1] at hind
      rw [hind.setIntegral_eq_mul (brownianRawFiltration B hm |>.le s.1)
     (Measurable.of_eval fun t => (hm _).sub (hm s.1)).aemeasurable  (hs s) hG.aestronglyMeasurable]
      congr 1
      exact Eq.trans (by
              simpa only [Pi.sub_apply] using (integral_map
                 (Measurable.of_eval fun t => (hm (s.1+t)).sub (hm s.1)).aemeasurable  hG.aestronglyMeasurable).symm) (Eq.trans (by rw [brownian_shift_process_map_eq s.1 hB hm]) (integral_map  (Measurable.of_eval hm).aemeasurable  hG.aestronglyMeasurable)))).trans (setIntegral_const L).symm
  exact (Eq.trans (by
rw [← hunion]
exact integral_iUnion hsm hdis (Integrable.of_bound (hF.comp (Measurable.of_eval fun i => measurable_brownian_random_increment B hBm τ
                                         (measurable_finite_brownian_stoppingTime hτ) _)).aestronglyMeasurable C (ae_of_all P fun ω => hbound _)).integrableOn) (tsum_congr hlocal)).trans (Eq.trans (by
     rw [← hunion]
     exact (integral_iUnion hsm hdis (integrable_const L).integrableOn).symm) (setIntegral_const L))

include hB

/-- The entire evaluation-generated restarted process has the original Brownian law on every bounded stopped event. -/
theorem brownian_bounded_stopped_process_restrict_map (hm : ∀ s, Measurable (B s)) (hBm : Measurable  fun p : ℝ≥0 × Ω => B p.1 p.2 ) (hτ : IsStoppingTime (brownianRawFiltration B hm)  fun ω =>  τ ω  ) (hτT : ∀ ω, τ ω ≤ T) (hA : MeasurableSet[hτ.measurableSpace] A) :
    (P.restrict A).map (fun ω t => B (τ ω+t) ω-B (τ ω) ω) =
      P A • P.map  fun ω t => B t ω  := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let K (I : Finset ℝ≥0)  := P A • P.map fun ω (i : I) => B i ω
  have hK I : IsFiniteMeasure (K I) := Measure.smul_finite _ (by simp)
  let _ := hK
  apply IsProjectiveLimit.unique (P := K)
  · intro I
    rw [Measure.map_map (Finset.measurable_restrict I) (Measurable.of_eval (measurable_brownian_random_increment B hBm τ
                                                    (measurable_finite_brownian_stoppingTime hτ)))]
    show (P.restrict A).map (fun ω i => B ..-B ..) = P A • P.map _
    let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
    let _ := Measure.smul_finite (P.map fun ω i => B (((Subtype.val) : I → ℝ≥0) i) ω) (measure_ne_top P A)
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro F
    rw [integral_map (Measurable.of_eval fun i => measurable_brownian_random_increment B hBm τ
           (measurable_finite_brownian_stoppingTime hτ) _).aemeasurable F.continuous.measurable.aestronglyMeasurable,
      integral_smul_measure,integral_map (by fun_prop) F.continuous.measurable.aestronglyMeasurable]
    show (∫ ω in A, F _ ∂P) = P.real A*(∫ ω, F _ ∂P)
    let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
    obtain ⟨hτn,_hτnT,hτnlim,_hτnrange⟩ := brownian_dyadicCeiling_properties hτ T hτT
    have hAn n  :=
      hτ.measurableSpace_mono (hτn n)
        (fun ω => WithTop.coe_le_coe.mpr (by
        apply (le_div_iff₀ (pow_pos (by norm_num) n)).mpr
        exact Nat.le_ceil _)) _ hA
    have hmean n := brownian_countable_stopped_finite_setIntegral hB.toIsPreBrownianReal hm hBm (hτn n) (by
        apply Set.Countable.mono ?_ (Set.countable_range fun k : ℕ => (k : ℝ≥0)/brownianDyadicMesh n)
        rintro s ⟨ω,rfl⟩
        exact ⟨Nat.ceil _,rfl⟩) (hAn n) ((Subtype.val) : I → ℝ≥0) F.continuous.measurable F.norm_coe_le_norm
    have hgm n : Measurable (fun ω => F fun i => B (_+((Subtype.val) : _) i) ω-_) :=
      F.continuous.measurable.comp (Measurable.of_eval fun i => measurable_brownian_random_increment B hBm _
       (measurable_finite_brownian_stoppingTime (hτn n)) _)
    have ht := tendsto_integral_of_dominated_convergence (μ := P.restrict A)
      (f := fun ω => F fun i => B (τ ω+((Subtype.val) : I → ℝ≥0) i) ω-B (τ ω) ω)
      _ (fun n => (hgm n).aestronglyMeasurable) (by fun_prop)
      (fun n => ae_of_all _ fun ω => F.norm_coe_le_norm _) ?_
    · simp_all
    · filter_upwards [ae_restrict_of_ae hB.cont] with ω hω
      exact (F.continuous.tendsto _).comp
        (tendsto_pi_nhds.mpr fun i =>
         ((hω.tendsto _).comp ((hτnlim ω).add_const _)).sub
           ((hω.tendsto _).comp (hτnlim ω)))
  · intro I
    rw [Measure.map_smul _ (by fun_prop),Measure.map_map (Finset.measurable_restrict I) (Measurable.of_eval hm)]
    rfl

/-- Bounded restart gives the actual original law of the whole future increment process. -/
theorem brownian_bounded_stopped_process_map_eq (hm : ∀ s, Measurable (B s)) (hBm : Measurable  fun p : ℝ≥0 × Ω => B p.1 p.2 ) (hτ : IsStoppingTime (brownianRawFiltration B hm)  fun ω =>  τ ω  ) (hτT : ∀ ω, τ ω ≤ T) :
    P.map (fun ω t => B (τ ω+t) ω-B (τ ω) ω) = P.map  fun ω t => B t ω  := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  simpa using brownian_bounded_stopped_process_restrict_map hB T hm hBm hτ hτT MeasurableSet.univ

omit hB

/-- The continuous-path sigma algebra is the pullback of the evaluation-generated process sigma algebra. -/
theorem brownianPath_measurableSpace_eq_comap :
    (inferInstance : MeasurableSpace BrownianPath) =
      MeasurableSpace.comap (fun p  => fun t => p t) MeasurableSpace.pi := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval,MeasurableSpace.comap_process_pi]

/-- Equality of process laws determines equality of the actual continuous-path laws. -/
theorem brownianPath_measure_eq_of_process_map_eq (P Q : Measure BrownianPath)
    (h : P.map (fun p t => p t) = Q.map  fun p t => p t ) : P = Q := by
  apply Measure.ext
  intro S hS
  obtain ⟨A,hA,rfl⟩ :=  brownianPath_measurableSpace_eq_comap.le S hS 
  simp [← Measure.map_apply (Measurable.of_eval  fun t => ContinuousMap.measurable_eval t) hA, h]

/-- The literal future increment path on the continuous-path carrier. -/
def brownianShiftPath (s : ℝ≥0) (p : BrownianPath) : BrownianPath :=
  ⟨fun t => p (s+t)-p s,(p.continuous.comp (continuous_const.add continuous_id)).sub continuous_const⟩

/-- Joint shift evaluation is continuous, including variation of the initial path. -/
theorem continuous_brownianShiftPath : Continuous  fun z : ℝ≥0 × BrownianPath => brownianShiftPath z.1 z.2  := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun z : (_ × BrownianPath) × _ => _-z.1.2 z.1.1
  fun_prop

/-- Canonical Brownian path evaluation is jointly measurable. -/
theorem measurable_brownianPath_evaluation :
    Measurable  fun z : ℝ≥0 × BrownianPath => z.2 z.1  :=
  (continuous_eval.comp continuous_swap).measurable

/-- Bounded dyadic restart preserves the actual law on the continuous-path carrier. -/
theorem brownianPath_bounded_restart_map {P : Measure BrownianPath} (hB : IsBrownianReal (fun t p => p t) P) {τ : BrownianPath → ℝ≥0} (hτ : IsStoppingTime (brownianRawFiltration (fun t p => p t)
      (fun t => ContinuousMap.measurable_eval t)) (fun p => (τ p))) (hτT : ∀ p, τ p ≤ T) :
    P.map (fun p => brownianShiftPath (τ p) p) = P := by
  have hτm := measurable_finite_brownian_stoppingTime hτ
  have hm : Measurable  fun p => brownianShiftPath (τ p) p  :=
    continuous_brownianShiftPath.measurable.comp (hτm.prodMk measurable_id)
  apply brownianPath_measure_eq_of_process_map_eq
  rw [Measure.map_map (Measurable.of_eval ContinuousMap.measurable_eval) hm]
  exact brownian_bounded_stopped_process_map_eq hB T ContinuousMap.measurable_eval measurable_brownianPath_evaluation hτ hτT

/-- A nonnegative compact initial interval is compact. -/
theorem isCompact_nnreal_Iic : IsCompact (Iic s) := by
  rw [show Iic s = Icc (0 : ℝ≥0) s by
      ext u
      simp]
  exact isCompact_Icc

/-- Every continuous path is bounded above on a compact initial interval. -/
theorem brownianPath_Iic_bddAbove :
    BddAbove (range  fun u : Iic s => p u ) := by
  have h := ((isCompact_nnreal_Iic s).image p.continuous).bddAbove
  have he : range (fun u : Iic s => p u) = p '' Iic s := by
    ext y
    simp
  grind

/-- The compact running maximum depends measurably only on the raw history. -/
theorem measurable_brownianPath_runningMaximum :
    Measurable[brownianRawFiltration (fun t p => p t)
      (fun t => ContinuousMap.measurable_eval t) s]
      (fun p : BrownianPath => ⨆ u : Iic s, p u) := by
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense (Iic s)
  let _ := hDc.to_subtype
  have hm (u : D) : Measurable[brownianRawFiltration (fun t (p : BrownianPath) => p t)
      (ContinuousMap.measurable_eval) s] (fun p : BrownianPath => p u.1.1) := by
    apply Measurable.of_comap_le
    exact le_iSup_of_le u.1.1 (le_iSup_of_le u.1.2 le_rfl)
  convert (Measurable.iSup hm) using 1
  funext p
  exact (hDd.ciSup (p.continuous.comp continuous_subtype_val) (brownianPath_Iic_bddAbove ..)).symm

/-- The maximum on a compact initial interval is actually attained. -/
theorem brownianPath_runningMaximum_attained :
    ∃ u : Iic s,  ⨆ v : Iic s, p v  = p u := by
  obtain ⟨u,hu,hmax⟩ := (isCompact_nnreal_Iic s).exists_isMaxOn  (by simp) p.continuous.continuousOn
  refine ⟨⟨u,hu⟩,le_antisymm ?_ (le_ciSup (brownianPath_Iic_bddAbove ..) _)⟩
  exact ciSup_le fun v  => hmax v.2

/-- The compact crossing event is measurable in the raw history sigma algebra. -/
theorem measurableSet_brownianPath_crossing :
    MeasurableSet[brownianRawFiltration (fun t p => p t)
      (fun t => ContinuousMap.measurable_eval t) s] {p : BrownianPath | ∃ u ≤ s, β ≤ p u} := by
  rw [show {p : BrownianPath | ∃ u ≤ s, β ≤ p u} = {p : BrownianPath | β ≤ ⨆ u : Iic s, p u} by
      ext p
      constructor
      · rintro ⟨u,hu,hβ⟩
        exact hβ.trans (le_ciSup (brownianPath_Iic_bddAbove ..) ⟨u,hu⟩)
      · intro hβ
        obtain ⟨u,hu⟩ := brownianPath_runningMaximum_attained p s
        grind]
  exact measurableSet_le measurable_const (measurable_brownianPath_runningMaximum s)

/-- First passage capped at a finite horizon, with a literal terminal point ensuring nonemptiness. -/
def cappedBrownianFirstPassage (β : ℝ) (T : ℝ≥0) (p : BrownianPath) : ℝ≥0 :=
  sInf ({u : ℝ≥0 | u ≤ T ∧ β ≤ p u} ∪ {T})

/-- The capped hit is bounded by its terminal horizon. -/
theorem cappedBrownianFirstPassage_le (β : ℝ) (T : ℝ≥0) (p : BrownianPath) :
    cappedBrownianFirstPassage β T p ≤ T :=
  csInf_le (OrderBot.bddBelow _) (by simp)

/-- The capped first passage belongs to the compact hitting set or is the terminal horizon. -/
theorem cappedBrownianFirstPassage_mem :
     cappedBrownianFirstPassage β T p ≤ T ∧ β ≤ p (cappedBrownianFirstPassage β T p)  ∨
      cappedBrownianFirstPassage β T p = T := ((isClosed_Iic.inter (isClosed_le continuous_const p.continuous)).union isClosed_singleton).csInf_mem (by simp) (OrderBot.bddBelow _)

/-- Capped hitting sublevels are exactly compact crossing events before the horizon. -/
theorem cappedBrownianFirstPassage_le_iff :
    cappedBrownianFirstPassage β T p ≤ s ↔ T ≤ s ∨ ∃ u ≤ s, u ≤ T ∧ β ≤ p u := by
  constructor
  · grind [cappedBrownianFirstPassage_mem]
  · rintro (hT | ⟨u,hus,huT,hβ⟩)
    · exact (cappedBrownianFirstPassage_le β T p).trans hT
    · exact (csInf_le (s := {u  | u ≤ T ∧ β ≤ p u} ∪ {T}) (OrderBot.bddBelow _) (Or.inl ⟨huT,hβ⟩)).trans hus

/-- Capped first passage is a stopping time of the raw natural Brownian filtration. -/
theorem cappedBrownianFirstPassage_isStoppingTime :
    IsStoppingTime (brownianRawFiltration (fun t p => p t)
      (fun t => ContinuousMap.measurable_eval t))
      (fun p => (cappedBrownianFirstPassage β T p)) := by
  intro s
  rw [show {p  | (cappedBrownianFirstPassage .. : WithTop ℝ≥0) ≤ s} =
      if T ≤ s then univ else {p  | ∃ u ≤ s, β ≤ p u} by
      ext p
      grind [WithTop.coe_le_coe, cappedBrownianFirstPassage_le_iff]]
  split_ifs
  · measurability
  · exact measurableSet_brownianPath_crossing β s

include h0

/-- Before the cap, a path starting strictly below the barrier hits it without overshoot. -/
theorem cappedBrownianFirstPassage_value (hτ : cappedBrownianFirstPassage β T p < T) :
    p (cappedBrownianFirstPassage β T p) = β := by
  obtain ⟨u,hu,hpu⟩ := intermediate_value_Icc  
     zero_le p.continuous.continuousOn ⟨h0.le,by
      rcases cappedBrownianFirstPassage_mem p β T with h | h
      · linarith
      grind⟩
  have hτu :  cappedBrownianFirstPassage β T p  ≤ u := csInf_le 
    (OrderBot.bddBelow _) (Or.inl ⟨hu.2.trans (cappedBrownianFirstPassage_le ..),by linarith⟩)
  grind

/-- A strict terminal crossing forces the capped hit strictly before the cap. -/
theorem cappedBrownianFirstPassage_lt_of_terminal (hT : β < p T) :
    cappedBrownianFirstPassage β T p < T := by
  obtain ⟨u,hu,hpu⟩ := intermediate_value_Icc  
     zero_le p.continuous.continuousOn ⟨h0.le,hT.le⟩
  exact lt_of_le_of_lt (csInf_le 
    (OrderBot.bddBelow _) (Or.inl ⟨hu.2,by linarith⟩)) (lt_of_le_of_ne hu.2 (by grind))

omit h0

/-- The finite stopping time itself is measurable for its stopped sigma algebra. -/
theorem measurable_finite_stoppingTime_stopped {Ω : Type*} [mΩ : MeasurableSpace Ω] {Φ : Filtration ℝ≥0 mΩ} {τ : Ω → ℝ≥0} (hτ : IsStoppingTime Φ  fun ω =>  τ ω  ) :
    Measurable[hτ.measurableSpace] τ := by
  apply measurable_of_Iic
  intro s
  simpa only [preimage,mem_Iic,WithTop.coe_le_coe] using hτ.measurableSet_le' s

/-- A stopping-time observable and the full continuous future path are independent. -/
theorem brownianPath_bounded_restart_indepFun {P : Measure BrownianPath} (hB : IsBrownianReal (fun t p => p t) P) {τ : BrownianPath → ℝ≥0} (hτ : IsStoppingTime (brownianRawFiltration (fun t p => p t)
      (fun t => ContinuousMap.measurable_eval t)) (fun p => (τ p))) (hτT : ∀ p, τ p ≤ T) (hX : Measurable[hτ.measurableSpace] X) :
    IndepFun X (fun p => brownianShiftPath (τ p) p) P := by
  apply (Indep_iff ..).mpr
  intro A S hA hS
  exact (Indep_iff _ _ P).mp (show Indep hτ.measurableSpace (MeasurableSpace.comap (fun p => brownianShiftPath (τ p) p) inferInstance) P by
      rw [brownianPath_measurableSpace_eq_comap,MeasurableSpace.comap_comp]
      show Indep hτ.measurableSpace (MeasurableSpace.comap (fun ω t => (fun t p => p t) (τ ω+t) ω-(fun t p => p t) (τ ω) ω) MeasurableSpace.pi) P
      have hV  := Measurable.of_eval (measurable_brownian_random_increment (fun t p => p t) measurable_brownianPath_evaluation τ
    (measurable_finite_brownian_stoppingTime hτ))
      apply (Indep_iff ..).mpr
      intro A E hA hE
      obtain ⟨S,hS,rfl⟩ := hE
      have he := congrArg (fun μ  => μ S) (brownian_bounded_stopped_process_restrict_map hB T ContinuousMap.measurable_eval measurable_brownianPath_evaluation hτ hτT hA)
      rw [Measure.map_apply hV hS,Measure.restrict_apply (hS.preimage hV),Measure.smul_apply, inter_comm] at he
      rw [← Measure.map_apply hV hS,brownian_bounded_stopped_process_map_eq hB T ContinuousMap.measurable_eval measurable_brownianPath_evaluation hτ hτT]
      assumption)
    A S (hX.comap_le A hA) hS

/-- The joint law of a stopped observable and the future path factors into its actual marginal laws. -/
theorem brownianPath_bounded_restart_joint_map {P : Measure BrownianPath} (hB : IsBrownianReal (fun t p => p t) P) {τ : BrownianPath → ℝ≥0} (hτ : IsStoppingTime (brownianRawFiltration (fun t p => p t)
      (fun t => ContinuousMap.measurable_eval t)) (fun p => (τ p))) (hτT : ∀ p, τ p ≤ T) (hX : Measurable[hτ.measurableSpace] X) :
    P.map (fun p => (X p,brownianShiftPath (τ p) p)) = (P.map X).prod P := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hmτ := measurable_finite_brownian_stoppingTime hτ
  have hmV : Measurable  fun p => brownianShiftPath (τ p) p  :=
    continuous_brownianShiftPath.measurable.comp (hmτ.prodMk measurable_id)
  rw [(brownianPath_bounded_restart_indepFun T hB hτ hτT hX).map_prod_eq_prod_map_map
    (hX.mono hτ.measurableSpace_le le_rfl).aemeasurable hmV.aemeasurable,
    brownianPath_bounded_restart_map T hB hτ hτT]

/-- Centered Brownian motion is symmetric as an actual continuous-path law. -/
theorem brownianPath_neg_map {P : Measure BrownianPath} (hB : IsBrownianReal (fun t p => p t) P) : P.map (fun p => -p) = P := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  apply brownianPath_measure_eq_of_process_map_eq
  rw [Measure.map_map (Measurable.of_eval ContinuousMap.measurable_eval) measurable_neg]
  apply (map_eq_iff_forall_finset_map_restrict_eq
     (Measurable.of_eval fun t => (ContinuousMap.measurable_eval t).neg).aemeasurable 
     (Measurable.of_eval ContinuousMap.measurable_eval).aemeasurable ).mpr
  intro I
  exact (hB.neg.hasLaw I).map_eq.trans (hB.hasLaw I).map_eq.symm

/-- A stopped observable cannot distinguish the future path from its negative. -/
theorem brownianPath_bounded_restart_joint_neg {P : Measure BrownianPath} (hB : IsBrownianReal (fun t p => p t) P) {τ : BrownianPath → ℝ≥0} (hτ : IsStoppingTime (brownianRawFiltration (fun t p => p t)
      (fun t => ContinuousMap.measurable_eval t)) (fun p => (τ p))) (hτT : ∀ p, τ p ≤ T) (hX : Measurable[hτ.measurableSpace] X) :
    P.map (fun p => (X p,brownianShiftPath (τ p) p)) =
      P.map (fun p => (X p,-brownianShiftPath (τ p) p)) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hmV : Measurable  fun p => brownianShiftPath (τ p) p  :=
    continuous_brownianShiftPath.measurable.comp ((measurable_finite_brownian_stoppingTime hτ).prodMk measurable_id)
  have he := (brownianPath_bounded_restart_indepFun T hB hτ hτT hX).neg_right.map_prod_eq_prod_map_map
    (hX.mono hτ.measurableSpace_le le_rfl).aemeasurable hmV.neg.aemeasurable
  rw [show P.map _ = P by
      have he := (Measure.map_map (μ := P) measurable_neg hmV).symm
      rw [brownianPath_bounded_restart_map T hB hτ hτT,brownianPath_neg_map hB] at he
      assumption] at he
  exact (brownianPath_bounded_restart_joint_map T hB hτ hτT hX).trans he.symm

include hT

/-- A nondegenerate Brownian time marginal has no atom at any barrier. -/
theorem brownianPath_terminal_ne_ae {P : Measure BrownianPath} (hB : IsBrownianReal (fun t p => p t) P) :
    ∀ᵐ p ∂P, p T ≠ β := by
  let _ := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) hT
  have he : P {p | _ = β} = 0 := ((hB.hasLaw_eval T).measure_eq 
                           (measurableSet_singleton β)).trans (measure_singleton β)
  apply ae_iff.mpr
  grind

include hβ

/-- Crossing by the terminal horizon differs from crossing before it only on an endpoint atom. -/
theorem brownianPath_crossing_ae_firstHit {P : Measure BrownianPath} (hB : IsBrownianReal (fun t p => p t) P) :
    {p  | ∃ u ≤ T, β ≤ p u} =ᵐ[P]
      {p | cappedBrownianFirstPassage β T p < T} := by
  filter_upwards [hB.eval_zero_ae_eq_zero,brownianPath_terminal_ne_ae β T hT hB] with p hp hn
  apply propext
  constructor
  · rintro ⟨u,hu,hβu⟩
    by_cases hτT : cappedBrownianFirstPassage β T p < T
    · assumption
    · exact cappedBrownianFirstPassage_lt_of_terminal p β T (by linarith) (lt_of_le_of_ne ( le_antisymm hu ( le_antisymm (cappedBrownianFirstPassage_le β T p) (le_of_not_gt hτT)  ▸  csInf_le  (OrderBot.bddBelow _)
                                                                                                                (Or.inl ⟨hu,hβu⟩) )  ▸ hβu) hn.symm)
  · intro hτ
    exact ⟨_, cappedBrownianFirstPassage_le β T p ,(cappedBrownianFirstPassage_value p β T (by linarith) hτ).ge⟩

/-- The reflection principle for the running maximum of the canonical continuous Brownian path. -/
theorem brownianPath_runningMaximum_reflection {P : Measure BrownianPath} (hB : IsBrownianReal (fun t p => p t) P) :
    P {p | ∃ u ≤ T, β ≤ p u} = 2*P {p | β < p T} := by
  rw [measure_congr (brownianPath_crossing_ae_firstHit β T hβ hT hB)]
  let τ := cappedBrownianFirstPassage β T
  have hu : {p  | τ p < T} =ᵐ[P]
       {p | β < p T} ∪ {p | τ p < T ∧ p T < β}  := by
    filter_upwards [hB.eval_zero_ae_eq_zero,brownianPath_terminal_ne_ae β T hT hB] with p hp hn
    apply propext
    grind [cappedBrownianFirstPassage_lt_of_terminal]
  have hd : Disjoint {p  | β < p T} {p | τ p < T ∧ p T < β} := by
    grind
  rw [measure_congr hu,measure_union hd
    ((measurableSet_lt (measurable_finite_brownian_stoppingTime (cappedBrownianFirstPassage_isStoppingTime β T)) measurable_const).inter
      (measurableSet_lt (ContinuousMap.measurable_eval T) measurable_const)),
    ← show P {p | β < p T} = P {p | cappedBrownianFirstPassage β T p < T ∧ p T < β} by
      let τ := cappedBrownianFirstPassage β T
      exact (measure_congr (by
          filter_upwards [hB.eval_zero_ae_eq_zero] with p hp
          have hv (hτ : τ p < T) : brownianShiftPath (τ p) p (T-τ p) = p T-β := by
            dsimp [brownianShiftPath]
            rw [add_tsub_cancel_of_le (cappedBrownianFirstPassage_le β T p),
              cappedBrownianFirstPassage_value p β T (hp ▸ hβ) hτ]
          apply propext
          grind [cappedBrownianFirstPassage_lt_of_terminal])).symm.trans ((show P {p | τ p < T ∧ 0 < brownianShiftPath (τ p) p (T-τ p)} = P {p | τ p < T ∧ brownianShiftPath (τ p) p (T-τ p) < 0} by
          have hτ := (cappedBrownianFirstPassage_isStoppingTime β T)
          have hmτ := measurable_finite_brownian_stoppingTime hτ
          have hmV : Measurable (fun p => brownianShiftPath (τ p) p) :=
            continuous_brownianShiftPath.measurable.comp (hmτ.prodMk measurable_id)
          let S : Set (ℝ≥0 × BrownianPath) := {z | z.1 < T ∧ 0 < z.2 (T-z.1)}
          have hS : MeasurableSet S := by
            measurability
          have he := congrArg (fun μ  => μ S)
            (brownianPath_bounded_restart_joint_neg T hB hτ (cappedBrownianFirstPassage_le β T) (measurable_finite_stoppingTime_stopped hτ))
          rw [Measure.map_apply (hmτ.prodMk hmV) hS,
            Measure.map_apply (by fun_prop) hS] at he
          simpa only [S,preimage,mem_ofPred_eq,ContinuousMap.neg_apply,neg_pos] using he).trans (measure_congr (by
          filter_upwards [hB.eval_zero_ae_eq_zero] with p hp
          by_cases hτ : τ p < T
          · apply propext
            dsimp [brownianShiftPath]
            rw [add_tsub_cancel_of_le (cappedBrownianFirstPassage_le β T p),
              cappedBrownianFirstPassage_value p β T (by linarith) hτ,sub_neg]
          grind))),two_mul]

omit hT hβ

/-- The barrier event is the closed sublevel of the compact running maximum. -/
theorem brownianPath_barrier_iff_runningMaximum :
    (∀ u , u ≤ T → p u ≤ β) ↔  ⨆ u : Iic T, p u  ≤ β := by
  constructor
  · grind [ciSup_le]
  · intro h u hu
    exact (le_ciSup (brownianPath_Iic_bddAbove ..) ⟨u,hu⟩).trans h

/-- The barrier event is measurable in the raw terminal history. -/
theorem measurableSet_brownianPath_barrier :
    MeasurableSet[brownianRawFiltration (fun t p => p t)
      (fun t => ContinuousMap.measurable_eval t) T]
      {p : BrownianPath | ∀ u , u ≤ T → p u ≤ β} := by
  rw [show {p : BrownianPath | ∀ u : ℝ≥0, u ≤ T → p u ≤ β} =
      {p |  ⨆ u : Iic T, p u  ≤ β} by
      ext p
      exact brownianPath_barrier_iff_runningMaximum ..]
  exact measurableSet_le (measurable_brownianPath_runningMaximum T) measurable_const

/-- A strict maximum above the barrier is witnessed by a time in the compact interval. -/
theorem brownianPath_runningMaximum_gt_iff :
    β <  ⨆ u : Iic T, p u  ↔ ∃ u ≤ T, β < p u := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := brownianPath_runningMaximum_attained p T
    grind
  · rintro ⟨u,hu,hβ⟩
    exact hβ.trans_le (le_ciSup (brownianPath_Iic_bddAbove ..) ⟨u,hu⟩)

/-- The strict crossing event is measurable in the raw terminal history. -/
theorem measurableSet_brownianPath_strict_crossing :
    MeasurableSet[brownianRawFiltration (fun t p => p t)
      (fun t => ContinuousMap.measurable_eval t) T]
      {p : BrownianPath | ∃ u ≤ T, β < p u} := by
  rw [show {p : BrownianPath | ∃ u ≤ T, β < p u} = {p | β <  ⨆ u : Iic T, p u } by
      ext p
      exact (brownianPath_runningMaximum_gt_iff ..).symm]
  exact measurableSet_lt measurable_const (measurable_brownianPath_runningMaximum T)

end DOZZ.Proofs
