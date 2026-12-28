module

public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.StrongLaw
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import DOZZ.GMC.FiniteChaosTestIntegrationByParts
public import DOZZ.GMC.Moments.GaussianFDD
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public noncomputable section

open Set TopologicalSpace MeasureTheory Filter Topology ProbabilityTheory Function
open scoped CompactlySupported ENNReal NNReal Distributions

namespace DOZZ.Proofs

/-- Every open planar chart admits a countable family of compactly supported continuous tests
which is uniformly dense on each member of a compact exhaustion of the chart. -/
theorem exists_countable_dense_admissible_tests {U : Set ℂ} (hU : IsOpen U) :
    ∃ K : ℕ → Set ℂ,
      (∀ n, IsCompact (K n)) ∧
      (∀ n, K n ⊆ U) ∧
      (∀ n, K n ⊆ K (n + 1)) ∧
       ⋃ n, K n  = U ∧
      (∀ L, IsCompact L → L ⊆ U → ∃ n, L ⊆ K n) ∧
      ∃ f : ℕ × ℕ → BoundedContinuousFunction ℂ ℝ,
        (∀ n m, HasCompactSupport (f (n, m)) ∧
          tsupport (f (n, m)) ⊆ K n ∧
          tsupport (f (n, m)) ⊆ U) ∧
         ∀ n (g : C(ℂ, ℝ)), HasCompactSupport g → tsupport g ⊆ K n →
          ∀ δ , 0 < δ → ∃ m, ∀ x, ‖f (n, m) x - g x‖ < δ  := by
  classical
  let  := hU.locallyCompactSpace
  let E : CompactExhaustion (↥U) := CompactExhaustion.choice (↥U)
  let K (n : ℕ) := Subtype.val '' E n
  have hKcompact (n : ℕ) : IsCompact (K n) := by
    dsimp [K]
    exact (E.isCompact n).image continuous_subtype_val
  have hKU (n : ℕ) : K n ⊆ U := by
    grind
  have hKmono (n : ℕ) : K n ⊆ K _ := Set.image_mono (E.subset_succ n)
  have hKcover : (⋃ n, K n) = U := by
    ext x
    constructor
    · intro hx
      rcases mem_iUnion.mp hx with ⟨n, hx⟩
      grind
    · intro hx
      obtain ⟨n, hn⟩ := E.exists_mem ⟨x, hx⟩
      apply mem_iUnion.mpr
      grind
  have hKcofinal L (hL : IsCompact L) (hLU : L ⊆ U) :
      ∃ n, L ⊆ K n := by
    let S : Set (↥U) := {y | (y : ℂ) ∈ L}
    have hSc : IsCompact S := by
      rw [← show Set.range (fun x => ⟨x.1, hLU x.2⟩ : L → ↥U) = S by
          ext y
          constructor
          · grind
          · intro hy
            refine ⟨⟨y.1, hy⟩, ?_⟩
            rfl]
      let : CompactSpace L := isCompact_iff_compactSpace.mp hL
      exact isCompact_range (by fun_prop)
    obtain ⟨n, hn⟩ := E.exists_superset_of_isCompact hSc
    refine ⟨n, ?_⟩
    intro x hx
    refine ⟨⟨x, hLU hx⟩, hn (hx), rfl⟩
  let S : ℕ → Set C(ℂ, ℝ) := fun n =>
    {g | HasCompactSupport g ∧ tsupport g ⊆ K n}
  let R : (n : ℕ) → Set C(↑(K n), ℝ) := fun n =>
    Set.range fun g : ↥(S n) => g.1.restrict (K n)
  have hRsep (n : ℕ) : SeparableSpace (↥(R n)) := by
    have  := isCompact_iff_compactSpace.mp (hKcompact n)
    infer_instance
  have hRnonempty (n : ℕ) : Nonempty (↥(R n)) := by
    refine ⟨⟨0, ?_⟩⟩
    refine ⟨⟨0, ?_⟩, ?_⟩
    · change _ ∧ _
      simp [HasCompactSupport]
    rfl
  let seq : (n : ℕ) → ℕ → ↥(R n) := fun n => by
    letI  := hRsep n
    letI  := hRnonempty n
    exact TopologicalSpace.denseSeq _
  have hseq (n : ℕ) : DenseRange (seq n) := by
    grind [TopologicalSpace.denseRange_denseSeq]
  let source : (n m : ℕ) → ↥(S n) :=
    fun n m => Classical.choose (Set.mem_range.mp (seq n m).property)
  have hsource (n m : ℕ)  := Classical.choose_spec (Set.mem_range.mp (seq n m).property)
  let test (nm : ℕ × ℕ) := ((⟨(source nm.1 nm.2).1, (source nm.1 nm.2).property.1⟩ :
                             C_c(ℂ, ℝ)).toBoundedContinuousFunction)
  have htestSupport (n m : ℕ) :
      HasCompactSupport (test (n, m) : _) ∧
        tsupport (test (n, m) : _) ⊆ _ ∧
        tsupport (test (n, m) : _) ⊆ U := ⟨(source ..).property.1, (source n m).property.2, (source ..).property.2.trans (hKU n)⟩
  have hdense (n : ℕ) (g : C(ℂ, ℝ))
      (hg : HasCompactSupport g) (hgs : tsupport g ⊆ K n)
      (δ : ℝ) (hδ : 0 < δ) :
      ∃ m, ∀ x, ‖test (n, m) x - g x‖ < δ := by
    let  := isCompact_iff_compactSpace.mp (hKcompact n)
    let target  := g.restrict (K n)
    obtain ⟨q, hq, hdist⟩ := (Metric.mem_closure_iff.mp (hseq n ⟨target, ⟨⟨g, ⟨hg, hgs⟩⟩, rfl⟩⟩)) δ hδ
    obtain ⟨m, rfl⟩ := hq
    refine ⟨m, ?_⟩
    intro x
    by_cases hx : x ∈ K n
    · rw [show test _ x = (seq n m).1 _ by
          exact (congrArg (fun F  => F ⟨x, hx⟩) (hsource ..))]
      exact ((dist_eq_norm ..).symm.trans (dist_comm ..)).trans_lt (lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist
                                                                         (f := target) (g := (seq ..).1) ⟨x, hx⟩) (hdist))
    · simpa [(image_eq_zero_of_notMem_tsupport
fun hx' => hx (hgs hx') : g x = 0), (image_eq_zero_of_notMem_tsupport
                        fun hx' => hx ((source n m).property.2 hx') : (test (n, m) : ℂ → ℝ) x = 0)] using hδ
  tauto

variable {u : ℂ} {Ω ι Ω' S : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace Ω']
  [MeasurableSpace S] {P : Measure Ω} {a : ℝ≥0∞} [IsProbabilityMeasure P] {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {F : ℝ → Ω → ℝ} (ν : Measure S) {e : ℝ} {k : ℕ} {W : Ω → ℝ} {m : ℕ}
  [IsProbabilityMeasure ν] (G : Ω → ℝ) {X : Ω → S → ℝ} (γ : ℝ) (hu : u ≠ 0) {Y : Ω' → S → ℝ}
  {V : Ω → Fin k → ℝ} {v : ℝ≥0} {variance : S → ℝ≥0} {V' : Ω' → Fin k → ℝ}
  {weight : Fin m → S → ℝ} (hV : Measurable V) {r : ℝ} (hV' : Measurable V') {w : ℝ}
  (hvariance : Measurable variance) (hweight : ∀ j, Measurable (weight j)) {t : ℝ} (ht : 0 < t)
  (φ : BoundedContinuousFunction ((Fin k → ℝ) × (Fin m → ℝ)) ℝ)

omit [IsProbabilityMeasure P] in
/-- If real random variables converge in measure and their positive-part expectations are uniformly
bounded, the limiting positive-part expectation has the same bound. -/
theorem lintegral_ofReal_limit_le_of_tendstoInMeasure {C : ℝ≥0∞} (hFmeas : ∀ r, Measurable (F r)) (hT : TendstoInMeasure P F atTop G) (hbound : ∀ r, ∫⁻ ω, ENNReal.ofReal (F r ω) ∂P ≤ C) :
    ∫⁻ ω, ENNReal.ofReal (G ω) ∂P ≤ C := by
  obtain ⟨ns, hns, hae⟩ := hT.exists_seq_tendsto_ae'
  let Q (n : ℕ) (ω : Ω) := ENNReal.ofReal (F (ns n) ω)
  have hQmeas n : Measurable (Q n) := ENNReal.measurable_ofReal.comp (by fun_prop)
  have hQlim : ∀ᵐ ω ∂P, Tendsto (fun n => Q n ω) atTop (𝓝 (ENNReal.ofReal (G ω))) := by
    filter_upwards [hae] with ω hω
    exact ENNReal.tendsto_ofReal hω
  have hliminf : (fun ω => liminf (fun n => Q n ω) atTop) =ᵐ[P]
      fun ω => ENNReal.ofReal (G ω) := by
    filter_upwards [hQlim] with ω hω
    exact hω.liminf_eq
  exact (lintegral_congr_ae hliminf.symm).trans_le ((lintegral_liminf_le hQmeas).trans (liminf_le_of_frequently_le' <| Frequently.of_forall fun n => by
bound))

omit [IsProbabilityMeasure P] in
/-- If a real family is uniformly Cauchy in expected absolute difference and converges in
measure, its distance in expected absolute value to the limit obeys the same eventual bound. -/
theorem lintegral_abs_sub_limit_le_of_uniform_l1_cauchy [IsFiniteMeasure P] (hFmeas : ∀ r, Measurable (F r)) (hFG : TendstoInMeasure P F atTop G) (R : ℝ) {C : ℝ} (hbound : ∀ s, R ≤ s →
      ∫⁻ ω, ENNReal.ofReal |F r ω - F s ω| ∂P ≤ ENNReal.ofReal C) :
    ∫⁻ ω, ENNReal.ofReal |F r ω - G ω| ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨ns, hnsTop, hseqMeasure⟩ := hFG.exists_seq_tendstoInMeasure_atTop
  obtain ⟨nsub, hnsub, hae⟩ := hseqMeasure.exists_seq_tendsto_ae
  let ms : ℕ → ℝ := ns ∘ nsub
  have hmsTop : Tendsto ms atTop atTop := hnsTop.comp hnsub.tendsto_atTop
  let Q (n : ℕ) (ω : Ω) := ENNReal.ofReal |F r ω - F (ms n) ω|
  have hQlim : ∀ᵐ ω ∂P, Tendsto (fun n => Q n ω) atTop
      (𝓝 (ENNReal.ofReal |F r ω - G ω|)) := by
    filter_upwards [hae] with ω hω
    exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub hω).abs
  exact (lintegral_congr_ae (show (fun ω => liminf ..) =ᵐ[P]
      fun ω => ENNReal.ofReal _ by
      filter_upwards [hQlim] with ω hω
      exact hω.liminf_eq).symm).trans_le ((lintegral_liminf_le (by
      intro n
      apply ENNReal.measurable_ofReal.comp <;> fun_prop)).trans (liminf_le_of_frequently_le' (show ∀ᶠ n  in atTop,
      ∫⁻ ω, Q .. ∂P ≤ ENNReal.ofReal C by
      filter_upwards [(hmsTop.eventually (eventually_ge_atTop R))] with n hn
      simp_all [Q]).frequently))

omit [IsProbabilityMeasure P] in
/-- The exponential moment of a centered Gaussian, in the normalization used by GMC scaling. -/
theorem gaussian_exponential_moment_of_hasLaw (hW : HasLaw W (gaussianReal 0 v) P) :
     ∫ ω, Real.exp (t * W ω) ∂P  =
      Real.exp (v * t ^ 2 / 2) := by
  simpa only [mgf, zero_mul, zero_add] using  mgf_gaussianReal hW t 

omit [IsProbabilityMeasure P] in
/-- Scalar spatial weights preserve integrability and multiply the Wick mean by their value. -/
theorem weightedWick_integrable_expectation_of_hasLaw (hW : HasLaw W (gaussianReal 0 v) P) :
    Integrable (fun ω => w * Real.exp (γ * W ω - γ ^ 2 / 2 * v)) P ∧
       ∫ ω, w * Real.exp (γ * W ω - γ ^ 2 / 2 * v) ∂P  = w := by
  obtain ⟨hInt, hMean⟩ := (show Integrable (fun ω => Real.exp (γ * W ω - γ ^ 2 / 2 * v)) P ∧ (∫ ω, Real.exp _ ∂P) = 1 by
      have hExpMap : Integrable (fun x  => Real.exp (γ * x)) (P.map W) := by
        rw [hW.map_eq]
        exact integrable_exp_mul_gaussianReal γ
      refine ⟨by
          convert (show Integrable (fun ω => Real.exp (γ * W ω)) P by
              exact (integrable_map_measure hExpMap.aestronglyMeasurable hW.aemeasurable).mp hExpMap).const_mul (Real.exp (-(γ ^ 2 / 2 * v))) using 1
          ext ω
          rw [show γ * W ω - γ ^ 2 / 2 * v =
            -(γ ^ 2 / 2 * v) + γ * W ω by ring, Real.exp_add], ?_⟩
      calc
        (∫ ω, Real.exp (γ * W ω - γ ^ 2 / 2 * v) ∂P) = Real.exp (v * γ ^ 2 / 2 - γ ^ 2 / 2 * v) := Eq.trans (by
              apply integral_congr_ae
              filter_upwards [] with ω
              rw [show γ * W ω - γ ^ 2 / 2 * v =
                -(γ ^ 2 / 2 * v) + γ * W ω by ring, ← Real.exp_add]) ((integral_const_mul ..).trans (by
rw [gaussian_exponential_moment_of_hasLaw  hW, ← Real.exp_add]
ring_nf))
        _ = 1 := by grind [Real.exp_zero])
  refine ⟨by fun_prop, ?_⟩
  calc
    _ =
        ∫ ω, Real.exp (γ * W ω - γ ^ 2 / 2 * v) * w ∂P := by
          ring_nf
    _ = w := (integral_mul_const _ _).trans (by grind)

/-- An integrable nonnegative spatial weight times a Wick exponential has integrable spatial
sections almost surely. This is the Tonelli input for sampled-law transfer. -/
theorem ae_integrable_weighted_wick_sections {W : Ω → S → ℝ} {v : S → ℝ≥0} {w : S → ℝ} (hW : Measurable (fun p : Ω × S => W p.1 p.2)) (hv : Measurable v) (hw : Measurable w) (hLaw : ∀ x, HasLaw (fun ω => W ω x) (gaussianReal 0 (v x)) P) (hw_nonneg : ∀ x, 0 ≤ w x) (hw_int : Integrable w ν) :
    ∀ᵐ ω ∂P, Integrable (fun x => w x *
      Real.exp (γ * W ω x - γ ^ 2 / 2 * (v x))) ν := by
  let g (p : Ω × S) := w p.2 *
Real.exp (γ * W p.1 p.2 - γ ^ 2 / 2 *  v p.2 )
  have hpoint x : Integrable (fun ω => g (ω, x)) P ∧
       ∫ ω, g (ω, x) ∂P  = w x := by
    simpa using
       weightedWick_integrable_expectation_of_hasLaw (w := w x) γ (hLaw x) 
  have hnorm x :  ∫ ω, ‖g (ω, x)‖ ∂P  = w x := by
    have hnonneg : ∀ ω, 0 ≤ g (ω, x) := by
      bound
    exact Eq.trans (by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun ω => by
              simp_all) (hpoint x).2
  exact (show Integrable g _ by
apply (integrable_prod_iff' (by fun_prop)).2
simp_all).prod_right_ae

omit [IsProbabilityMeasure P] in
theorem ae_empirical_average_tendsto_ChaosLawFDD {f : Ω → S → ℝ} (hjoint : Measurable (fun p : Ω × S => f p.1 p.2)) (hint : ∀ᵐ ω ∂P, Integrable (f ω) ν) :
    ∀ᵐ p ∂P.prod (Measure.infinitePi (fun _ : ℕ => ν)),
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, f p.1 (p.2 i.val))
        atTop (𝓝 (∫ x, f p.1 x ∂ν)) := by
  let Q  := Measure.infinitePi fun _ : ℕ => ν
  have hEvalIdent i : IdentDistrib (fun q  => q i) id Q ν := by
    refine ⟨(measurable_pi_apply i).aemeasurable, aemeasurable_id, ?_⟩
    simpa using (Measure.infinitePi_map_eval ..)
  have hCoordIdent i  := (hEvalIdent i).trans (hEvalIdent 0).symm
  have hInner ω (hω : Integrable (f ω) ν) :
      ∀ᵐ q ∂Q,
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, f ω (q i.val))
          atTop (𝓝 (∫ x, f ω x ∂ν)) := by
    have hfmeas : Measurable (f ω) := by
      fun_prop
    have hsampleIdent : IdentDistrib (fun q => f ..) (f ω) Q ν :=
      (hEvalIdent 0).comp hfmeas
    filter_upwards [(ProbabilityTheory.strong_law_ae (μ := Q)
          (fun i (q : ℕ → S) => f ..) (hsampleIdent.integrable_iff.mpr hω) (by
            intro i j hij
            exact ((show iIndepFun _ Q by
        simpa using
          (iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ : ℕ => id)
            (by fun_prop))).comp _ fun _ => hfmeas).indepFun hij) (by
            intro i
            exact (hCoordIdent i).comp hfmeas))] with q hq
    grind [smul_eq_mul, Fin.sum_univ_eq_sum_range, hsampleIdent.integral_eq]
  exact Measure.ae_prod_iff_ae_ae (measurableSet_tendsto_fun  (by fun_prop) ((hjoint.stronglyMeasurable.integral_prod_right').measurable.comp measurable_fst)) |>.2 (by
      filter_upwards [hint] with ω hω
      grind)

/-- The vector of empirical weighted Wick sums associated with a finite list of sample points. -/
def empiricalWickVector {S : Type*} [MeasurableSpace S] {k m n : ℕ}
    (z : Fin m → S → ℝ → ℝ) (u : ℕ → S)
    (w : (Fin k → ℝ) × (Fin n → ℝ)) :
    (Fin k → ℝ) × (Fin m → ℝ) :=
  (w.1, fun j => (n : ℝ)⁻¹ * ∑ i : Fin n, z j (u i.val) (w.2 i))

omit [IsProbabilityMeasure P] [IsProbabilityMeasure P'] in
/-- If two sequences of random vectors have the same law at every index and converge almost
everywhere on their respective finite measure spaces, then their limits agree in law as tested
by every bounded continuous real function. -/
theorem integral_bcf_eq_of_map_eq_of_ae_tendsto {E : Type*} [MeasurableSpace E] [PseudoEMetricSpace E] [BorelSpace E] [IsFiniteMeasure P] [IsFiniteMeasure P'] (f : ℕ → Ω → E) (g : ℕ → Ω' → E) {fLimit : Ω → E} {gLimit : Ω' → E} (hf : ∀ n, AEMeasurable (f n) P) (hg : ∀ n, AEMeasurable (g n) P') (hmap : ∀ n, Measure.map (f n) P = Measure.map (g n) P') (hf_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (fLimit ω))) (hg_tendsto : ∀ᵐ ω ∂P', Tendsto (fun n => g n ω) atTop (𝓝 (gLimit ω))) (φ : BoundedContinuousFunction E ℝ) :
    (∫ ω, φ (fLimit ω) ∂P) = ∫ ω, φ (gLimit ω) ∂P' := by
  have hP'  :=
    tendsto_integral_of_dominated_convergence _
      (fun n => φ.continuous.aestronglyMeasurable.comp_aemeasurable (hg n)) (integrable_const _) (fun n => Filter.Eventually.of_forall fun ω => φ.norm_coe_le_norm _) (by
      filter_upwards [hg_tendsto] with ω hω
      exact φ.continuous.continuousAt.tendsto.comp hω)
  have hterms n : (∫ ω, φ _ ∂P) = ∫ ω, φ _ ∂P' := ((integral_map (hf n) φ.continuous.measurable.aestronglyMeasurable).symm.trans (by grind)).trans (integral_map (hg n) φ.continuous.measurable.aestronglyMeasurable)
  apply tendsto_nhds_unique (tendsto_integral_of_dominated_convergence _
                               (fun n => φ.continuous.aestronglyMeasurable.comp_aemeasurable (hf n)) (integrable_const _) (fun n => Filter.Eventually.of_forall fun ω => φ.norm_coe_le_norm _) (by
      filter_upwards [hf_tendsto] with ω hω
      exact φ.continuous.continuousAt.tendsto.comp hω))
  simp_all

include hV hV'

/-- The law of finitely many Wick integrals, jointly with finitely many field coordinates, is
determined by the finite dimensional laws of a jointly measurable field. The weights and Wick
normalizations are encoded by the common measurable transforms `z`; the only analytic input is
almost-sure integrability of each transformed section. -/
theorem chaosLawFDD_of_integrable (z : Fin m → S → ℝ → ℝ) (hX : Measurable (fun p : Ω × S => X p.1 p.2)) (hY : Measurable (fun p : Ω' × S => Y p.1 p.2)) (hz : ∀ j, Measurable (fun p : S × ℝ => z j p.1 p.2)) (hintX : ∀ j, ∀ᵐ ω ∂P, Integrable (fun x => z j x (X ω x)) ν) (hintY : ∀ j, ∀ᵐ ω ∂P', Integrable (fun x => z j x (Y ω x)) ν) (hFDD : ∀ r (xs : Fin r → S),
      Measure.map (fun ω => (V ω, fun i => X ω (xs i))) P =
        Measure.map (fun ω => (V' ω, fun i => Y ω (xs i))) P') :
    Measure.map (fun ω => (V ω, fun j => ∫ x, z j x (X ω x) ∂ν)) P =
      Measure.map (fun ω => (V' ω, fun j => ∫ x, z j x (Y ω x) ∂ν)) P' ∧
    (∫ ω, φ (V ω, fun j => ∫ x, z j x (X ω x) ∂ν) ∂P) =
      ∫ ω, φ (V' ω, fun j => ∫ x, z j x (Y ω x) ∂ν) ∂P' := by
  let Q  := Measure.infinitePi fun _ : ℕ => ν
  let EX (r : ℕ) (p : Ω × (ℕ → S)) := empiricalWickVector z p.2
                                        (V p.1, fun i : Fin r => X p.1 (p.2 i.val))
  let EY (r : ℕ) (p : Ω' × (ℕ → S)) := empiricalWickVector z p.2
                                         (V' p.1, fun i : Fin r => Y p.1 (p.2 i.val))
  let LX (ω : Ω) := (V ω, fun j => ∫ x, z j x (X ω x) ∂ν)
  let LY (ω : Ω') := (V' ω, fun j => ∫ x, z j x (Y ω x) ∂ν)
  have hXtransform : ∀ j, Measurable (fun p : Ω × S => z j p.2 (X p.1 p.2)) := by
    fun_prop
  have hYtransform : ∀ j, Measurable (fun p : Ω' × S => z j p.2 (Y p.1 p.2)) := by
    fun_prop
  have hmap r : Measure.map (EX r) (P.prod Q) = Measure.map (EY r) (P'.prod Q) := by
    let F (ω : Ω) (u : ℕ → S) := empiricalWickVector z u (V ω, fun i : Fin r => X ω (u i.val))
    let G (ω : Ω') (u : ℕ → S) := empiricalWickVector z u (V' ω, fun i : Fin r => Y ω (u i.val))
    have hsection u : Measure.map (F · u) P = Measure.map (G · u) P' := by
      have htransform : Measurable (empiricalWickVector z u : ((Fin k → ℝ) × (Fin r → ℝ)) → (Fin k → ℝ) × (Fin m → ℝ)) := by
          apply Measurable.prodMk measurable_fst
          fun_prop
      have hfd := hFDD r fun i => u i.val
      calc
        _ =
            (Measure.map (fun ω : Ω => (V ω, fun i : Fin r => X ω (u i.val))) P).map
              (empiricalWickVector z u) := by
            change Measure.map
              (empiricalWickVector z u ∘ _) P = _
            rw [Measure.map_map htransform (by fun_prop)]
        _ = (Measure.map (fun ω : Ω' => (V' ω, fun i : Fin r => Y ω (u i.val))) P').map
              (empiricalWickVector z u) := by grind
        _ = _ := by
            change _ = Measure.map
              (empiricalWickVector z u ∘ _) P'
            rw [Measure.map_map htransform (by fun_prop)]
    have hF : Measurable (fun p : Ω × _ => F p.1 p.2) := (by
apply Measurable.prodMk (hV.comp measurable_fst)
fun_prop)
    have hG : Measurable (fun p : Ω' × _ => G p.1 p.2) := (by
    apply Measurable.prodMk (hV'.comp measurable_fst)
    fun_prop)
    apply Measure.ext
    intro t ht
    rw [Measure.map_apply hF ht, Measure.map_apply hG ht,
      Measure.prod_apply_symm (hF ht),
      Measure.prod_apply_symm (hG ht)]
    apply lintegral_congr
    intro s
    calc
      _ = _ := (Measure.map_apply (by fun_prop) ht).symm.trans (congrArg (fun μ => μ t) (hsection s))
      _ = _ := Measure.map_apply (by fun_prop) ht
  have hXscalar j : ∀ᵐ p ∂P.prod Q,
      Tendsto (fun r : ℕ => (r : ℝ)⁻¹ *
        ∑ i : Fin r, z j (p.2 i.val) (X p.1 (p.2 i.val))) atTop
          (𝓝 (∫ x, z j x (X p.1 x) ∂ν)) := by
    have hconv := ae_empirical_average_tendsto_ChaosLawFDD ν (hXtransform j) (hintX j)
    assumption
  have hYscalar j : ∀ᵐ p ∂P'.prod Q,
      Tendsto (fun r : ℕ => (r : ℝ)⁻¹ *
        ∑ i : Fin r, z j (p.2 i.val) (Y p.1 (p.2 i.val))) atTop
          (𝓝 (∫ x, z j x (Y p.1 x) ∂ν)) := by
    have hconv := ae_empirical_average_tendsto_ChaosLawFDD ν (hYtransform j) (hintY j)
    assumption
  have hXlim : ∀ᵐ p ∂P.prod Q, Tendsto (fun r => EX r p) atTop (𝓝 (LX p.1)) := by
    have hcoords  := hXscalar
    filter_upwards [ae_all_iff.2 hcoords] with p hp
    have hpair  :=
      (Prod.tendsto_iff (fun r : ℕ => (V p.1, fun j => (r : ℝ)⁻¹ *
          ∑ i : Fin r, z j (p.2 i.val) (X p.1 (p.2 i.val))))
        (V p.1, fun j => ∫ x, z j x (X p.1 x) ∂ν)).2 ⟨tendsto_const_nhds, tendsto_pi_nhds.2 hp⟩
    assumption
  have hYlim : ∀ᵐ p ∂P'.prod Q, Tendsto (fun r => EY r p) atTop (𝓝 (LY p.1)) := by
    have hcoords  := hYscalar
    filter_upwards [ae_all_iff.2 hcoords] with p hp
    have hpair  :=
      (Prod.tendsto_iff (fun r : ℕ => (V' p.1, fun j => (r : ℝ)⁻¹ *
          ∑ i : Fin r, z j (p.2 i.val) (Y p.1 (p.2 i.val))))
        (V' p.1, fun j => ∫ x, z j x (Y p.1 x) ∂ν)).2 ⟨tendsto_const_nhds, tendsto_pi_nhds.2 hp⟩
    assumption
  have hLXmeas : Measurable LX := by
    apply Measurable.prodMk hV
    apply measurable_pi_iff.2
    intro j
    exact (hXtransform j).stronglyMeasurable.integral_prod_right'.measurable
  have hLYmeas : Measurable LY := by
    apply Measurable.prodMk hV'
    apply measurable_pi_iff.2
    intro j
    exact (hYtransform j).stronglyMeasurable.integral_prod_right'.measurable
  have htestAll (ψ : BoundedContinuousFunction
      ((Fin k → ℝ) × (Fin m → ℝ)) ℝ) : (∫ ω, ψ (LX ω) ∂P) = ∫ ω, ψ (LY ω) ∂P' := by
    have htest := integral_bcf_eq_of_map_eq_of_ae_tendsto EX EY (fun r => ((show ∀ r, Measurable _ by
        intro r
        change Measurable _
        apply Measurable.prodMk (hV.comp measurable_fst)
        fun_prop) r).aemeasurable) (fun r => ((show ∀ r, Measurable _ by
        intro r
        change Measurable _
        apply Measurable.prodMk (hV'.comp measurable_fst)
        fun_prop) r).aemeasurable) hmap hXlim hYlim ψ
    have htestX : (∫ p, ψ (LX p.1) ∂P.prod Q) = ∫ ω, ψ (LX ω) ∂P := by
      have hφP : AEStronglyMeasurable (fun ω => ψ _) P :=
        (ψ.continuous.measurable.comp hLXmeas).aestronglyMeasurable
      have hφ : AEStronglyMeasurable (fun ω => ψ (LX ω))
          (Measure.map Prod.fst (P.prod Q)) := by
        rwa [Measure.map_fst_prod, measure_univ, one_smul]
      have h := integral_map measurable_fst.aemeasurable hφ
      grind [Measure.map_fst_prod, measure_univ, one_smul]
    calc
      _ = _ := htestX.symm
      _ = _ := htest.trans (by
        have hφP : AEStronglyMeasurable (fun ω => ψ _) P' :=
          (ψ.continuous.measurable.comp hLYmeas).aestronglyMeasurable
        have hφ : AEStronglyMeasurable (fun ω => ψ (LY ω))
            (Measure.map Prod.fst (P'.prod Q)) := by
          rwa [Measure.map_fst_prod, measure_univ, one_smul]
        have h := integral_map measurable_fst.aemeasurable hφ
        grind [Measure.map_fst_prod, measure_univ, one_smul])
  have hmapLaw : Measure.map LX P = Measure.map LY P' := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro ψ
    exact (integral_map hLXmeas.aemeasurable ψ.continuous.measurable.aestronglyMeasurable).trans ((htestAll ψ).trans (integral_map hLYmeas.aemeasurable
ψ.continuous.measurable.aestronglyMeasurable).symm)
  tauto

include hvariance hweight

/-- Finite dimensional field laws determine jointly the law of any finite list of Wick
integrals, including an auxiliary finite vector. The weights may be unbounded provided the
resulting spatial integrals are almost surely integrable. -/
theorem chaosLawFDD_weightedWick (hX : Measurable (fun p : Ω × S => X p.1 p.2)) (hY : Measurable (fun p : Ω' × S => Y p.1 p.2)) (hweight_nonneg : ∀ j x, 0 ≤ weight j x) (hXlaw : ∀ x, HasLaw (fun ω => X ω x)
      (gaussianReal 0 (variance x)) P) (hYlaw : ∀ x, HasLaw (fun ω => Y ω x)
      (gaussianReal 0 (variance x)) P') (hintX hintY : ∀ j, Integrable (weight j) ν) (hFDD : ∀ r (xs : Fin r → S),
      Measure.map (fun ω => (V ω, fun i => X ω (xs i))) P =
        Measure.map (fun ω => (V' ω, fun i => Y ω (xs i))) P') :
    (∫ ω, φ (V ω, fun j => ∫ x, weight j x *
      Real.exp (γ * X ω x - γ ^ 2 / 2 * (variance x)) ∂ν) ∂P) =
      ∫ ω, φ (V' ω, fun j => ∫ x, weight j x *
      Real.exp (γ * Y ω x - γ ^ 2 / 2 * (variance x)) ∂ν) ∂P' := by
  have hIntX j : ∀ᵐ ω ∂P, Integrable (fun x =>
      weight j x * Real.exp (γ * X ω x - γ ^ 2 / 2 * (variance x))) ν := by
    apply ae_integrable_weighted_wick_sections <;> grind
  have hIntY j : ∀ᵐ ω ∂P', Integrable (fun x =>
      weight j x * Real.exp (γ * Y ω x - γ ^ 2 / 2 * (variance x))) ν := by
    apply ae_integrable_weighted_wick_sections <;> grind
  have hLaw := chaosLawFDD_of_integrable ν hV hV' φ (fun j x t =>
                          weight j x * Real.exp (γ * t - γ ^ 2 / 2 * (variance x))) hX hY (by fun_prop) (by assumption) (by assumption) hFDD
  grind

/-- Bounded nonnegative weights on a finite reference space satisfy the integrability hypotheses
of `chaosLawFDD_finiteReference` automatically. -/
theorem chaosLawFDD_boundedWeights {ν : FiniteMeasure S} [Nonempty S] (hX : Measurable (fun p : Ω × S => X p.1 p.2)) (hY : Measurable (fun p : Ω' × S => Y p.1 p.2)) (hweight_nonneg : ∀ j x, 0 ≤ weight j x) (hweight_bdd : ∀ j, ∃ C , 0 ≤ C ∧ ∀ x, weight j x ≤ C) (hXlaw : ∀ x, HasLaw (fun ω => X ω x)
      (gaussianReal 0 (variance x)) P) (hYlaw : ∀ x, HasLaw (fun ω => Y ω x)
      (gaussianReal 0 (variance x)) P') (hFDD : ∀ r (xs : Fin r → S),
      Measure.map (fun ω => (V ω, fun i => X ω (xs i))) P =
        Measure.map (fun ω => (V' ω, fun i => Y ω (xs i))) P') :
    (∫ ω, φ (V ω, fun j => ∫ x, weight j x *
      Real.exp (γ * X ω x - γ ^ 2 / 2 * (variance x)) ∂ν) ∂P) =
      ∫ ω, φ (V' ω, fun j => ∫ x, weight j x *
      Real.exp (γ * Y ω x - γ ^ 2 / 2 * (variance x)) ∂ν) ∂P' := by
  have hweight_int j : Integrable (weight j) ν.normalize := by
    obtain ⟨C, hC0, hC⟩ := hweight_bdd j
    refine (integrable_const C).mono' (by fun_prop) ?_
    exact Filter.Eventually.of_forall fun x => by
      simpa [abs_of_nonneg (hweight_nonneg j x)] using hC x
  let weight' : Fin m → S → ℝ := fun j x => ν.mass * weight j x
  have hweight' : ∀ j, Measurable (weight' j) := by
    fun_prop
  have hweight'_nonneg : ∀ j x, 0 ≤ weight' j x := by
    bound
  have hintX' : ∀ j, Integrable (weight' j) ν.normalize := by
    fun_prop
  have hnormalized := chaosLawFDD_weightedWick ν.normalize γ hV hV' hvariance hweight' φ hX hY hweight'_nonneg hXlaw hYlaw hintX' (by assumption) hFDD
  have hmassIntegralX ω j :
       ∫ x, weight j x * Real.exp
        (γ * X ω x - γ ^ 2 / 2 * (variance x : ℝ)) ∂(ν : Measure S)  =
      ∫ x, weight' j x * Real.exp
        (γ * X ω x - γ ^ 2 / 2 * (variance x : ℝ)) ∂(ν.normalize : Measure S) := by
    let f : S → ℝ := fun x => weight j x * Real.exp
      (γ * X ω x - γ ^ 2 / 2 * (variance x : ℝ))
    have hmeasure : (ν : _) =
        (ν.mass : _) • (ν.normalize : Measure S) := congrArg _
                                                  ν.self_eq_mass_smul_normalize
    calc
      _ =
          ∫ x, f x ∂ (ν.mass : ℝ≥0) • (ν.normalize : Measure S)  := by
            grind
      _ = (ν.mass : ℝ) * ∫ x, f x ∂(ν.normalize : Measure S) := by
            rw [integral_smul_nnreal_measure]
            rfl
      _ = ∫ x, (ν.mass : ℝ) * f x ∂(ν.normalize : Measure S) := by
            rw [integral_const_mul]
      _ = _ := by
            grind
  have hmassIntegralY ω j :
       ∫ x, weight j x * Real.exp
        (γ * Y ω x - γ ^ 2 / 2 * (variance x : ℝ)) ∂(ν : Measure S)  =
      ∫ x, weight' j x * Real.exp
        (γ * Y ω x - γ ^ 2 / 2 * (variance x : ℝ)) ∂(ν.normalize : Measure S) := by
    let f : S → ℝ := fun x => weight j x * Real.exp
      (γ * Y ω x - γ ^ 2 / 2 * (variance x : ℝ))
    have hmeasure : (ν : _) =
        (ν.mass : _) • (ν.normalize : Measure S) := congrArg _
                                                  ν.self_eq_mass_smul_normalize
    calc
      _ =
          ∫ x, f x ∂ (ν.mass : ℝ≥0) • (ν.normalize : Measure S)  := by
            grind
      _ = (ν.mass : ℝ) * ∫ x, f x ∂(ν.normalize : Measure S) := by
            rw [integral_smul_nnreal_measure]
            rfl
      _ = ∫ x, (ν.mass : ℝ) * f x ∂(ν.normalize : Measure S) := by
            rw [integral_const_mul]
      _ = _ := by
            grind
  simp_all

omit hV hV' hvariance hweight

include hu

/-- `normPlus` has the expected inversion factor. -/
theorem normPlus_inv_identity :
    normPlus u⁻¹ = normPlus u / ‖u‖ := by
  have hρ  := norm_pos_iff.mpr hu
  grind [normPlus, norm_inv, inv_le_one₀]

/-- The compactifying reference density transforms with the planar inversion Jacobian. -/
theorem normPlus_inv_mul_jacobian :
    normPlus u⁻¹ ^ (-4 : ℝ) * ‖u‖ ^ (-4 : ℝ) = normPlus u ^ (-4 : ℝ) := by
  rw [normPlus_inv_identity hu, Real.div_rpow (show 0 < normPlus u by
      unfold normPlus
      positivity).le (by positivity) _]
  field_simp

/-- The logarithmic equator covariance kernel is invariant under inversion away from its poles. -/
theorem gffKernel_inv {v : ℂ} (hv : v ≠ 0) (huv : u ≠ v) :
    gffKernel u⁻¹ v⁻¹ = gffKernel u v := by
  have hρu  := norm_pos_iff.mpr hu
  have hρv  := norm_pos_iff.mpr hv
  rw [gffKernel, gffKernel, show ‖u⁻¹ - v⁻¹‖ = ‖u - v‖ / (‖u‖ * ‖v‖) by rw [show u⁻¹ - v⁻¹ = (v - u) / (u * v) by field_simp, norm_div, norm_mul, norm_sub_rev], normPlus_inv_identity hu, normPlus_inv_identity hv,
    show Real.log _ =
      Real.log ‖u - v‖ - Real.log ‖u‖ - Real.log ‖v‖ by
      rw [Real.log_div (ne_of_gt (norm_pos_iff.mpr (sub_ne_zero.mpr huv))) (by positivity), Real.log_mul
        (ne_of_gt hρu) (ne_of_gt hρv)]
      ring, Real.log_div (ne_of_gt (by unfold normPlus; positivity)) (ne_of_gt hρu), Real.log_div (ne_of_gt (by unfold normPlus; positivity)) (ne_of_gt hρv)]
  ring

omit hu

/-- For a positive mass, its negative `q`th power is a normalized Laplace integral. -/
theorem ofReal_rpow_neg_eq_mellin_lintegral
    {m q : ℝ} (hm : 0 < m) (hq : 0 < q) :
    ENNReal.ofReal (m ^ (-q)) = ENNReal.ofReal (1 / Real.Gamma q) *
      ∫⁻ t in Ioi 0,
        ENNReal.ofReal (t ^ (q - 1) * Real.exp (-(m * t))) ∂volume := by
  let F (t : ℝ) := Real.exp (-t) * t ^ (q - 1)
  let G (t : ℝ) := t ^ (q - 1) * Real.exp (-(m * t))
  have hEq t (ht : t ∈ Ioi (0 : ℝ)) :
      F (m * t) = m ^ (q - 1) * G t := by
    grind [Real.mul_rpow]
  have hlin  := (ofReal_integral_eq_lintegral_ofReal ((integrable_smul_iff (Real.rpow_pos_of_pos hm _).ne' G).mp ((integrableOn_congr_fun hEq measurableSet_Ioi).mp ((integrableOn_Ioi_comp_mul_left_iff F 0 hm).2 (by simpa using  Real.GammaIntegral_convergent hq )))) (by
                                                   filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
                                                   exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_nonneg _))).symm.trans (by rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hq hm])
  have hpow : m ^ (-q) = (1 / m) ^ q := by
    simp [Real.rpow_def_of_pos hm, Real.rpow_def_of_pos (inv_pos.mpr hm)]
  have hgamma  := Real.Gamma_pos_of_pos hq
  calc
    _ =
        ENNReal.ofReal ( 1 / Real.Gamma q  * ((1 / m) ^ q * Real.Gamma q)) := by
          grind
    _ = ENNReal.ofReal (1 / Real.Gamma q) *
        ENNReal.ofReal ((1 / m) ^ q * Real.Gamma q) := by
          rw [ENNReal.ofReal_mul (by positivity)]
    _ = _ := by grind

/-- The weighted radial scaling exponent factors into the positive charge factor and the
insertion-slack factor. -/
theorem weightedGmcMomentExponent_factorization (α p : ℝ) :
    γ * (Q γ - α) * p - γ ^ 2 * p ^ 2 / 2 =
       γ * p / 2  * (2 * (Q γ - α) - γ * p) := by
  ring

/-- Strict slack in the positive weighted moment range makes the annular scaling exponent
positive. -/
theorem weightedGmcMomentExponent_pos_of_sharp_range {α p : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hpRange : p < min (4 / γ ^ 2) (2 / γ * (Q γ - α))) :
    0 < γ * (Q γ - α) * p - γ ^ 2 * p ^ 2 / 2 := (show 0 < γ * (Q γ - α) * p - γ ^ 2 * p ^ 2 / 2 ↔ p < 2 * (Q γ - α) / γ by
                                               rw [weightedGmcMomentExponent_factorization, mul_pos_iff_of_pos_left (by positivity), lt_div_iff₀ hγ]
                                               grind).2 (by grind)

/-- Every Wick weight in a finite family has a common absolute-exponential envelope. -/
theorem finiteChaosVectorWeight_absExp_bound (a v : ι → ℝ) :
    ∃ B , 0 ≤ B ∧ ∀ z i,
      ‖finiteChaosVectorWeight a v γ z i‖ ≤
        B * Real.exp (|γ| * ∑ j, |z j|) := by
  classical
  let b (i : ι) := |a i| * Real.exp (|γ ^ 2 / 2 * v i|)
  let B  := 1 + ∑ i, b i
  have hb i : 0 ≤ b i := by
    positivity
  have hbi i : b i ≤ B := by
    have hle  := (Finset.single_le_sum  
                       (fun j hj => hb j) (Finset.mem_univ i))
    linarith
  refine ⟨B, by positivity, ?_⟩
  intro z i
  rw [finiteChaosVectorWeight, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have harg : γ * z i - γ ^ 2 / 2 * v i ≤
      |γ| * ∑ j, |z j| + |γ ^ 2 / 2 * v i| := by
    have hlin : γ * _ ≤ |γ| * |z i| := (le_abs_self _).trans_eq (abs_mul ..)
    have hcoord  := (Finset.single_le_sum 
        
                              (fun j hj => abs_nonneg (z j)) (Finset.mem_univ i))
    have hcoord'  :=
      mul_le_mul_of_nonneg_left hcoord (abs_nonneg γ)
    grind
  exact ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (abs_nonneg _)).trans_eq (by
rw [Real.exp_add]
ring)).trans (mul_le_mul_of_nonneg_right (hbi i) (Real.exp_nonneg _))

/-- Bounded first and second derivatives give an exponential-linear envelope for the score used
in the Gaussian integration-by-parts formula. -/
theorem finiteChaosVectorTestScore_exp_growth_bounds [DecidableEq ι] (a v : ι → ℝ) {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) {F' F'' : ℝ → ℝ} (hF' : ∀ x, ‖F' x‖ ≤ B₁) (hF'' : ∀ x, ‖F'' x‖ ≤ B₂) :
    ∃ M , 0 ≤ M ∧ ∀ z i j,
      ‖finiteChaosVectorTestScore a v γ F' z i‖ ≤
          M * Real.exp (2 * (|γ| * ∑ k, |z k|)) ∧
      ‖finiteChaosVectorTestScoreDerivative a v γ F' F'' z i j‖ ≤
          M * Real.exp (2 * (|γ| * ∑ k, |z k|)) := by
  classical
  obtain ⟨B, hB, hWeight⟩ := finiteChaosVectorWeight_absExp_bound γ a v
  let u (z : ι → ℝ) := |γ| * ∑ k, |z k|
  let E (z : ι → ℝ) := Real.exp (2 * u z)
  let M  := B * B₁ + |γ| * (B * B₁ + B ^ 2 * B₂)
  have hu z : 0 ≤ u z :=
    mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun k hk => abs_nonneg _)
  have hExp z : Real.exp (u z) ≤ E z := by
    apply Real.exp_le_exp.mpr
    linarith [hu z]
  have hExpSq z :
      Real.exp (u z) * Real.exp (u z) = E z := by
    rw [← Real.exp_add]
    grind
  refine ⟨M, ?_, ?_⟩
  · positivity
  · intro z i j
    constructor
    · rw [finiteChaosVectorTestScore]
      have hw := hWeight z i
      calc
        _ ≤
            ‖finiteChaosVectorWeight a v γ z i‖ * B₁ := by
              rw [norm_mul]
              bound
        _ ≤ B * Real.exp (u z) * B₁ := by
              gcongr
        _ ≤ _ := Eq.trans_le (by ring) (mul_le_mul_of_nonneg_left (hExp z) (mul_nonneg hB hB₁))
        _ ≤ _ := by
              bound
    · rw [finiteChaosVectorTestScoreDerivative]
      have hw₁ := hWeight z i
      have hsum :
          ‖γ * (if i = j then
              finiteChaosVectorWeight a v γ z i * F' (finiteChaosVectorMass a v γ z)
              else 0) +
            γ * finiteChaosVectorWeight a v γ z i *
              finiteChaosVectorWeight a v γ z j *
                F'' (finiteChaosVectorMass a v γ z)‖ ≤
          |γ| * (B * B₁ + B ^ 2 * B₂) * E z := by
        calc
          _ ≤ |γ| * (B * B₁ * E z) + |γ| * (B ^ 2 * B₂ * E z) := (norm_add_le _ _).trans (Eq.trans_le (by rw [show ‖γ * (if i = j then
              finiteChaosVectorWeight a v γ z i * F' (finiteChaosVectorMass a v γ z)
              else 0)‖ = |γ| * ‖if i = j then
              finiteChaosVectorWeight a v γ z i * F' (finiteChaosVectorMass a v γ z)
              else 0‖ by rw [norm_mul, Real.norm_eq_abs], show ‖γ * finiteChaosVectorWeight a v γ z i *
              finiteChaosVectorWeight a v γ z j *
              F'' (finiteChaosVectorMass a v γ z)‖ =
            |γ| * ‖finiteChaosVectorWeight a v γ z i *
              finiteChaosVectorWeight a v γ z j *
              F'' (finiteChaosVectorMass a v γ z)‖ by
                                                                                                              grind [Real.norm_eq_abs]]) (add_le_add
(mul_le_mul_of_nonneg_left (by
            have hdiag' : ‖_ *
                F' (finiteChaosVectorMass a v γ z)‖ ≤ B * B₁ * _ := (((norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hF' _) (norm_nonneg _))).trans (mul_le_mul_of_nonneg_right hw₁ hB₁)).trans (Eq.trans_le (by ring) (mul_le_mul_of_nonneg_left (hExp z) (mul_nonneg hB hB₁)))
            by_cases hij : i = j
            · grind
            · rw [ite_eq_right hij]
              simp only [norm_zero]
              positivity) (abs_nonneg γ))
(mul_le_mul_of_nonneg_left (by
            calc
              _ = ‖finiteChaosVectorWeight a v γ z i‖ *
                    ‖finiteChaosVectorWeight a v γ z j‖ *
                    ‖F'' (finiteChaosVectorMass a v γ z)‖ := by
                  simp
              _ ≤  B * Real.exp (u z)  * (B * Real.exp (u z)) * B₂ := by
                bound
              _ = B ^ 2 * B₂ * E z := by
                calc
                  _ = B ^ 2 * B₂ * (Real.exp (u z) * Real.exp (u z)) := by ring
                  _ = B ^ 2 * B₂ * E z := by rw [hExpSq]) (abs_nonneg γ))))
          _ = _ := by ring
      exact (rfl.trans_le hsum).trans (by
              apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
              exact (le_add_of_nonneg_right (mul_nonneg hB hB₁)).trans_eq (by ring))

omit [IsProbabilityMeasure P] in
include ht in
/-- Markov's inequality for a positive power. -/
theorem meas_ge_le_lintegral_rpow_div {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) (ha : a ≠ 0) (ha' : a ≠ ⊤) :
    P {ω | a ≤ f ω} ≤ (∫⁻ ω, f ω ^ t ∂P) / a ^ t := by
  refine le_trans (measure_mono fun ω hω => ?_) (meas_ge_le_lintegral_div (hf.pow_const t) (by positivity)
    (ENNReal.rpow_ne_top_of_nonneg ht.le ha'))
  exact ENNReal.rpow_le_rpow hω ht.le

/-- Real parts of two quantities split into bad and good parts. -/
theorem toReal_abs_sub_le_of_split {b c a' b' c' : ℝ≥0∞} (ha : a = b + c) (ha' : a' = b' + c') (hb : b ≠ ⊤) (hc : c ≠ ⊤) (hb' : b' ≠ ⊤) (hc' : c' ≠ ⊤) :
    |a.toReal - a'.toReal| ≤ b.toReal + b'.toReal + |c.toReal - c'.toReal| := by
  grind [ENNReal.toReal_add, ENNReal.toReal_nonneg]

/-- If a real number is at least `e`, one of three nonnegative summands bounding it is at least
`e / 3`. -/
theorem le_of_three_le_sum {x y z : ℝ} (hxw : e ≤ w) (hw : w ≤ x + y + z) :
    e / 3 ≤ x ∨ e / 3 ≤ y ∨ e / 3 ≤ z := by
  grind

include ht

omit [IsProbabilityMeasure P] in
/-- The probability that two split quantities differ by at least `ε` is controlled by the
moments of the bad parts and the `L¹` distance of the good parts. -/
theorem prob_edist_le_of_split {Zr Z badr badl goodr goodl : Ω → ℝ≥0∞} (hZr : ∀ᵐ ω ∂P, Zr ω = badr ω + goodr ω) (hZ : ∀ᵐ ω ∂P, Z ω = badl ω + goodl ω) (hbr : ∀ᵐ ω ∂P, badr ω ≠ ⊤) (hbl : ∀ᵐ ω ∂P, badl ω ≠ ⊤) (hgr : ∀ᵐ ω ∂P, goodr ω ≠ ⊤) (hgl : ∀ᵐ ω ∂P, goodl ω ≠ ⊤) (hbrm : AEMeasurable badr P) (hblm : AEMeasurable badl P) (hgm : AEMeasurable (fun ω => ENNReal.ofReal |(goodr ω).toReal - (goodl ω).toReal|) P) (he : 0 < e) {ε : ℝ≥0∞} (hεe : ENNReal.ofReal e ≤ ε) :
    P {ω | ε ≤ edist (Zr ω).toReal (Z ω).toReal} ≤
      (∫⁻ ω, badr ω ^ t ∂P) / ENNReal.ofReal (e / 3) ^ t +
        (∫⁻ ω, badl ω ^ t ∂P) / ENNReal.ofReal (e / 3) ^ t +
          (∫⁻ ω, ENNReal.ofReal |(goodr ω).toReal - (goodl ω).toReal| ∂P) /
            ENNReal.ofReal (e / 3) := by
  set a : ℝ≥0∞ := ENNReal.ofReal _ with ha
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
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
        exact ENNReal.ofReal_le_ofReal hx)).trans (((measure_union_le ..).trans
(add_le_add_left (measure_union_le ..) _)).trans (by
     gcongr
     · exact meas_ge_le_lintegral_rpow_div ht hbrm ha0 ENNReal.ofReal_ne_top
     · exact meas_ge_le_lintegral_rpow_div ht hblm ha0 ENNReal.ofReal_ne_top
     · exact meas_ge_le_lintegral_div hgm ha0 ENNReal.ofReal_ne_top))

end DOZZ.Proofs
