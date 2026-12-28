module

public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Statements.FourPoint.FourPointSExp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Topology.Algebra.Support
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.FourPointT
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import DOZZ.GMC.FiniteGaussianExponentialIntegrability
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.GMC.FieldGaussianCommonScalar
public import DOZZ.GMC.FieldChaosConvexPower

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set EuclideanGeometry
open scoped Distributions ENNReal NNReal CompactlySupported RealInnerProductSpace

namespace DOZZ.Proofs

variable {Ω α : Type*} {U : Set ℂ} {ι : Type*} [MeasurableSpace Ω] {V : Set ℂ} [Fintype ι]
  {P : Measure Ω} (dens : ℂ → ℝ) (Z : Ω → ι → ℝ) {X : Ω → Distr} (b : ι → ℝ) (γ : ℝ)
  (hV : MeasurableSet V) (hX : IsEquatorGFF P X) (hVU : V ⊆ U) (f : ι → TestFn)

/-- Integrating a function which vanishes off a measurable set is unchanged by restricting the
measure to that set. -/
theorem integral_restrict_eq_integral_of_zero_on_compl [MeasurableSpace α] (μ : Measure α) {V : Set α} (hV : MeasurableSet V) {g : α → ℝ} (hg : ∀ x, x ∉ V → g x = 0) :
    ∫ x, g x ∂μ.restrict V = ∫ x, g x ∂μ := MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hg

include hV hVU in
/-- The log-regularization reference measure on a subchart is the restriction of the reference
measure on the original chart. -/
theorem logRegularizationReference_restrict_of_subset :
    logRegularizationReference V dens = (logRegularizationReference U dens).restrict V := by
  simp [logRegularizationReference, MeasureTheory.restrict_withDensity hV, Measure.restrict_restrict_of_subset hVU]

/-- A compactly supported continuous test whose topological support lies in `V` vanishes outside
`V`. -/
theorem boundedContinuousFunction_eq_zero_off_tsupport_subset {f : BoundedContinuousFunction ℂ ℝ} (hfV : tsupport f ⊆ V) :
    ∀ x, x ∉ V → f x = 0 := by
  intro x hx
  by_contra hne
  exact hx (hfV (subset_tsupport f (by assumption)))

include hV hVU in
/-- Restricting the limiting random measure to a measurable subchart preserves the admissible GMC
version property. The reference measure and every cutoff test integral restrict in the same way. -/
theorem admissibleGMCVersion_restrict_of_subset {Y : Ω → ℝ → ℂ → ℝ} {M : Ω → Measure ℂ} (hM : IsAdmissibleGMCVersion P U dens Y γ M) :
    IsAdmissibleGMCVersion P V dens Y γ  fun ω => (M ω).restrict V  := by
  rcases hM with ⟨hMMeas, hMSupport, hMCompact, hMLimit⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Measure.measurable_of_measurable_coe
    intro s hs
    rw [show (fun ω => (M ω).restrict V s) = fun ω => M ω _ by
        funext ω
        exact Measure.restrict_apply hs]
    exact (Measure.measurable_coe (hs.inter hV)).comp hMMeas
  · simp_all
  · intro ω K hK hKV
    rw [Measure.restrict_apply hK.measurableSet,
      Set.inter_eq_left.mpr hKV]
    grind
  · intro f hfCompact hfSupport
    have hfzero := boundedContinuousFunction_eq_zero_off_tsupport_subset hfSupport
    have hMass r ω :
        regularizedLogChaosTestMass P V dens Y γ r ω f =
          regularizedLogChaosTestMass P U dens Y γ r ω f := by
      grind [regularizedLogChaosTestMass, logRegularizationReference_restrict_of_subset, integral_restrict_eq_integral_of_zero_on_compl]
    have hTarget ω  :=
      integral_restrict_eq_integral_of_zero_on_compl (M ω) hV hfzero 
    exact TendstoInMeasure.congr (by simp_all) (Eventually.of_forall fun ω => (hTarget ω).symm) (hMLimit f hfCompact (hfSupport.trans hVU))

/-- A countable family of locally dense compactly supported tests determines locally finite
measures carried by an open planar chart. -/
theorem admissible_countable_tests_determine_chart_measures (hU : IsOpen U) {μ ν : Measure ℂ} (hμsupp : μ Uᶜ = 0) (hνsupp : ν Uᶜ = 0) (hμfin : ∀ K , IsCompact K → K ⊆ U → μ K < ∞) (hνfin : ∀ K , IsCompact K → K ⊆ U → ν K < ∞) {K : ℕ → Set ℂ} (hKcompact : ∀ n, IsCompact (K n)) (hKU : ∀ n, K n ⊆ U) (hKcofinal : ∀ L, IsCompact L → L ⊆ U → ∃ n, L ⊆ K n) (f : ℕ × ℕ → BoundedContinuousFunction ℂ ℝ) (hfK : ∀ n m, HasCompactSupport (f (n, m)) ∧
      tsupport (f (n, m)) ⊆ K n) (hdense : ∀ n (g : C(ℂ, ℝ)), HasCompactSupport g → tsupport g ⊆ K n →
      ∀ δ , 0 < δ → ∃ m, ∀ x, ‖f (n, m) x - g x‖ < δ) (hfamily : ∀ n m, ∫ x, f (n, m) x ∂μ = ∫ x, f (n, m) x ∂ν) :
    μ = ν := by
  have : LocallyCompactSpace (↥U) := hU.locallyCompactSpace
  let μU : Measure (↥U) := μ.comap Subtype.val
  let νU : Measure (↥U) := ν.comap Subtype.val
  let e := MeasurableEmbedding.subtype_coe hU.measurableSet
  have hμUfinite : IsFiniteMeasureOnCompacts μU := by
    constructor
    intro S hS
    rw [e.comap_apply]
    apply hμfin (Subtype.val '' S) (hS.image continuous_subtype_val)
    simp
  have hνUfinite : IsFiniteMeasureOnCompacts νU := by
    constructor
    intro S hS
    rw [e.comap_apply]
    apply hνfin (Subtype.val '' S) (hS.image continuous_subtype_val)
    simp
  have  := hμUfinite
  have  := hνUfinite
  have hμUreg : μU.Regular := inferInstance
  have hνUreg : νU.Regular := inferInstance
  have  := hμUreg
  have  := hνUreg
  have hUintegrals : ∀ g : C_c(↥U, ℝ), ∫ x, g x ∂μU = ∫ x, g x ∂νU := by
    intro g
    let gext : ℂ → ℝ := Subtype.val.extend (fun x  => g x) 0
    have hgextval (x : ↥U) : gext x = g x := by
      simp [gext]
    have hgextCompact  :=
      g.hasCompactSupport'.extend_zero continuous_subtype_val
    let gC : C(ℂ, ℝ) := ⟨gext, HasCompactSupport.continuous_extend_zero hU g.continuous g.hasCompactSupport'⟩
    obtain ⟨n, hgnK⟩ := hKcofinal (tsupport gext) hgextCompact.isCompact (by
        exact (g.hasCompactSupport'.tsupport_extend_zero_subset continuous_subtype_val).trans
          (by simp))
    let W : Set (↥U) := Subtype.val ⁻¹' K n
    have hWcompact : IsCompact W := by
      have  := isCompact_iff_compactSpace.mp (hKcompact n)
      let j : ↥(K n) → ↥U := fun x => ⟨x.1, hKU n x.2⟩
      rw [← show Set.range j = W by
          ext x
          constructor
          · grind
          · intro hx
            refine ⟨⟨x.1, hx⟩, ?_⟩
            rfl]
      exact isCompact_range (by fun_prop)
    have hWμ : μU W < ∞ := by
      rw [e.comap_apply]
      have himage : Subtype.val '' W = K n := by
        ext x
        constructor
        · grind
        · intro hx
          exact ⟨⟨x, hKU n hx⟩, hx, rfl⟩
      grind
    have hWν : νU W < ∞ := by
      rw [e.comap_apply]
      have himage : Subtype.val '' W = K n := by
        ext x
        constructor
        · grind
        · intro hx
          exact ⟨⟨x, hKU n hx⟩, hx, rfl⟩
      grind
    have hWmeas : MeasurableSet W := (hKcompact n).isClosed.measurableSet.preimage continuous_subtype_val.measurable
    let gCc : C_c(ℂ, ℝ) := ⟨gC, hgextCompact⟩
    have hlift (lam : Measure ℂ) (lamU : Measure (↥U))
        (hlam : lamU = lam.comap Subtype.val) (q : BoundedContinuousFunction ℂ ℝ)
        (hq : tsupport q ⊆ U) :
        ∫ x : ↥U, q x ∂lamU = ∫ x, q x ∂lam := by
      rw [hlam, integral_subtype_comap hU.measurableSet]
      exact integral_restrict_eq_integral_of_zero_on_compl lam hU.measurableSet (boundedContinuousFunction_eq_zero_off_tsupport_subset hq)
    have hfamilyU m :
        ∫ x , f (n, m) x ∂μU = ∫ x , f (n, m) x ∂νU := ((hlift μ μU rfl (f (n, m)) ((hfK n m).2.trans (hKU n))).trans (hfamily n m)).trans (hlift ν νU rfl (f (n, m)) ((hfK n m).2.trans (hKU n))).symm
    have hclose (lamU : Measure (↥U)) (hlamfin : IsFiniteMeasureOnCompacts lamU)
        (hlamW : lamU W < ∞) (q : BoundedContinuousFunction ℂ ℝ)
        (hqK : tsupport q ⊆ K n) (δ : ℝ) (hδ : 0 < δ)
        (happrox : ∀ x, ‖q x - gC x‖ < δ) :
        ‖∫ x , g x ∂lamU - ∫ x , q x ∂lamU‖ ≤ δ * lamU.real W := by
      have  := hlamfin
      have hgint : Integrable g lamU :=
        g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport'
      have hqUzero : ∀ x, x ∉ W → q x = 0 := by
        grind [image_eq_zero_of_notMem_tsupport]
      have hqsupp  :=
        HasCompactSupport.of_support_subset_isCompact hWcompact
          (Function.support_subset_iff'.mpr hqUzero)
      have hqint : Integrable (fun x : ↥U => q x) lamU :=
        (q.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport hqsupp
      let d : ↥U → ℝ := fun x => g x - q x
      have hdzero : ∀ x, x ∉ W → d x = 0 := by
        grind [image_eq_zero_of_notMem_tsupport]
      have hdint : Integrable d lamU := (show Continuous d by fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hWcompact
                                                                                  (Function.support_subset_iff'.mpr hdzero))
      have hconstOn : IntegrableOn (fun _ : ↥U => δ) W lamU :=
        integrableOn_const hlamW.ne
      have hindicator  :=
        hconstOn.integrable_indicator hWcompact.measurableSet
      have hmono := integral_mono hdint.norm hindicator (by
          intro x
          by_cases hx : x ∈ W
          · simp [Set.indicator, hx, d]
            have h := happrox x.1
            have hcg : gC x.1 = g x := by simpa [gC] using hgextval x
            rw [hcg] at h
            rw [abs_sub_comm]
            exact h.le
          · have hzero := hdzero x hx
            simp [hx, hzero])
      exact (Eq.trans_le (by rw [integral_sub hgint hqint]) (norm_integral_le_integral_norm _)).trans (hmono.trans_eq (by
simp [integral_indicator_const δ hWmeas, mul_comm]))
    let Mμ  := μU.real W
    let Mν  := νU.real W
    have hMμ : 0 ≤ Mμ := by simp [Mμ]
    have hMν : 0 ≤ Mν := by simp [Mν]
    by_contra hne
    have hD  := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let δ  := ‖(∫ x , g x ∂μU) - ∫ x , g x ∂νU‖ /
      (2 * (Mμ + Mν + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨m, happrox⟩ := hdense n gC hgextCompact hgnK δ hδ
    have hDle :
        ‖(∫ x , g x ∂μU) - ∫ x , g x ∂νU‖ ≤ δ * Mμ + δ * Mν := by
      rw [show (∫ x , g x ∂μU) - ∫ x , g x ∂νU =
          ((∫ x , g x ∂μU) - ∫ x , f (n, m) x ∂μU) +
            ((∫ x , f (n, m) x ∂νU) - ∫ x , g x ∂νU) by
          rw [hfamilyU m]
          ring]
      exact (norm_add_le _ _).trans (by
              grind [norm_sub_rev])
    have hfactor : (Mμ + Mν) / (2 * (Mμ + Mν + 1)) < 1 := by
      apply (div_lt_one (by positivity)).2
      nlinarith
    have hsmall : δ * Mμ + δ * Mν <
        ‖(∫ x , g x ∂μU) - ∫ x , g x ∂νU‖ := (Eq.trans_lt (by
                                 ring) (mul_lt_mul_of_pos_left hfactor hD)).trans_eq (by ring)
    grind
  have hμae : ∀ᵐ x ∂μ, x ∈ U := by
    rwa [ae_iff]
  have hνae : ∀ᵐ x ∂ν, x ∈ U := by
    rwa [ae_iff]
  have hμrestrict  := Measure.restrict_eq_self_of_ae_mem hμae
  have hνrestrict  := Measure.restrict_eq_self_of_ae_mem hνae
  have hrange : Set.range (Subtype.val : ↥U → ℂ) = U := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have hmapμ : μU.map Subtype.val = μ.restrict U := by
    rw [e.map_comap μ, hrange]
  have hmapν : νU.map Subtype.val = ν.restrict U := by
    rw [e.map_comap ν, hrange]
  calc
    μ = μU.map Subtype.val := hμrestrict.symm.trans hmapμ.symm
    _ = νU.map Subtype.val := congrArg (fun lam  => lam.map Subtype.val) <|
      Measure.ext_of_integral_eq_on_compactlySupported hUintegrals
    _ = ν := hmapν.trans hνrestrict

def gaussianRectangleIndicator {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (Z : Ω → ι → ℝ) (b c : ι → ℝ) : Ω → ℝ :=
  fun ω => if ∀ i, Z ω i + c i ≤ b i then 1 else 0

def gaussianRectangleShiftBandIndicator
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (Z : Ω → ι → ℝ) (b c d : ι → ℝ) (i : ι) : Ω → ℝ :=
  Set.indicator {ω | Z ω i ∈ Set.Icc (min (b i - c i) (b i - d i))
      (max (b i - c i) (b i - d i))} (fun _ => (1 : ℝ))

theorem gaussianRectangleShiftBandIndicator_nonneg (c d : ι → ℝ) (i : ι) (ω : Ω) :
    0 ≤ gaussianRectangleShiftBandIndicator Z b c d i ω := by
  change 0 ≤ Set.indicator ..
  by_cases hi : Z ω i ∈ Set.Icc (min (b i - c i) (b i - d i))
      (max (b i - c i) (b i - d i))
  · simp_all
  simp_all

/-- The finite Gaussian rectangle probability is Lipschitz in its deterministic shift, with a
modulus independent of all correlations, as soon as every marginal variance is at least one. -/
theorem finite_gaussian_rectangle_probability_shift_lipschitz (hZ : IsCenteredJointlyGaussian P Z) (hv : ∀ i, 1 ≤ gaussianVariance P  fun ω => Z ω i ) (c d : ι → ℝ) :
    |(∫ ω, gaussianRectangleIndicator Z b c ω ∂P) -
      (∫ ω, gaussianRectangleIndicator Z b d ω ∂P)| ≤
         Fintype.card ι  * ‖c - d‖ := by
  classical
  have hPfinite : IsFiniteMeasure P := by
    refine ⟨?_⟩
    rw [hZ.1.measure_univ]
    simp
  have hone : Integrable (fun _ : Ω => (1 : ℝ)) P := by
    fun_prop
  have hrectAEM e : AEStronglyMeasurable (gaussianRectangleIndicator Z b e) P := by
      rw [show gaussianRectangleIndicator Z b e =
          (fun z  => if z ∈  {z | ∀ i, z i + e i ≤ b i}  then (1 : ℝ) else 0) ∘ Z by rfl]
      exact (Measurable.ite (by measurability) measurable_const measurable_const).comp_aemeasurable (by
          apply AEMeasurable.of_eval
          intro i
          exact hZ.2.1 i) |>.aestronglyMeasurable
  have hrectBound e :
      ∀ᵐ ω ∂P, ‖gaussianRectangleIndicator Z b e ω‖ ≤ 1 := by
    apply ae_of_all
    intro ω
    dsimp [gaussianRectangleIndicator]
    grind
  have hrectInt e :
      Integrable (gaussianRectangleIndicator Z b e) P :=
    hone.mono' (hrectAEM e) (hrectBound e)
  have hbandAEM i : AEStronglyMeasurable (gaussianRectangleShiftBandIndicator Z b c d i) P := by
      let S : Set (ι → ℝ) := {z | z i ∈ Set.Icc (min (b i - c i) (b i - d i))
        (max (b i - c i) (b i - d i))}
      rw [show gaussianRectangleShiftBandIndicator Z b c d i =
          (fun z  => if z ∈ S then (1 : ℝ) else 0) ∘ Z by
          funext ω
          simp [S, gaussianRectangleShiftBandIndicator, Set.indicator]]
      exact (Measurable.ite (by measurability) measurable_const measurable_const).comp_aemeasurable (by
          apply AEMeasurable.of_eval
          intro j
          exact hZ.2.1 j) |>.aestronglyMeasurable
  have hbandBound i :
      ∀ᵐ ω ∂P, ‖gaussianRectangleShiftBandIndicator Z b c d i ω‖ ≤ 1 := by
    apply ae_of_all
    intro ω
    by_cases hi : Z ω i ∈ Set.Icc (min (b i - c i) (b i - d i))
        (max (b i - c i) (b i - d i))
    · change ‖Set.indicator ..‖ ≤ 1
      have hi' : ω ∈ {ω' | Z ω' i ∈ Set.Icc _
          _} := hi
      rw [Set.indicator_of_mem hi']
      norm_num
    · change ‖Set.indicator ..‖ ≤ 1
      have hi' : ω ∉ {ω' | Z ω' i ∈ Set.Icc _
          _} := hi
      rw [Set.indicator_of_notMem hi']
      norm_num
  have hbandInt i :
      Integrable (gaussianRectangleShiftBandIndicator Z b c d i) P :=
    hone.mono' (hbandAEM i) (hbandBound i)
  have hbandNull i : NullMeasurableSet
      {ω | _ ∈ Set.Icc (min (b i - c i) (b i - d i))
        (max (b i - c i) (b i - d i))} P :=
    (hZ.2.1 i).nullMeasurableSet_preimage isClosed_Icc.measurableSet
  have hbandIntegral i :
       ∫ ω, gaussianRectangleShiftBandIndicator .. ∂P  =
        P.real {ω | Z ω i ∈ Set.Icc (min (b i - c i) (b i - d i))
          (max (b i - c i) (b i - d i))} := (Eq.trans (by rfl) (integral_indicator₀ (hbandNull i))).trans (by simp)
  have hbandProb i :
      P.real {ω | Z ω i ∈ Set.Icc (min (b i - c i) (b i - d i))
        (max (b i - c i) (b i - d i))} ≤ |c i - d i| := by
    let lo  := min (b i - c i) (b i - d i)
    let hi  := max (b i - c i) (b i - d i)
    have hprob' : P {ω | Z ω i ∈ Set.Icc lo hi} ≤ ENNReal.ofReal (hi - lo) := by
        have hv  := (hv i)
        have hab : lo ≤ hi := min_le_max
        obtain ⟨v, hmap, _, hvar⟩ := coordinate_mean_variance hZ i
        rw [show P _ =
            gaussianReal 0 v (Set.Icc lo hi) by
            let Zi (ω : Ω) := Z ω i
            calc
              _ = P _ := by rfl
              _ = P.map Zi _ := by
                symm
                exact Measure.map_apply_of_aemeasurable (hZ.2.1 i) isClosed_Icc.measurableSet
              _ = _ := by grind]
        have hv : 1 ≤ (v : ℝ) := (by linarith)
        have hpdf x : gaussianPDFReal (0 : ℝ) v x ≤ 1 := by
          rw [gaussianPDFReal_def]
          have harg : (1 : ℝ) ≤ 2 * Real.pi * v := by
            nlinarith [Real.pi_gt_three]
          have hden : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * v) := by
            have h := Real.sqrt_le_sqrt harg
            grind
          have hexp  :=  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg (x - (0 : ℝ)))) (show 0 < 2 * (v : ℝ) by positivity).le) 
          bound
        have hInt :  ∫ x in Set.Icc lo hi, _  ≤ hi - lo := (setIntegral_mono_on (integrable_gaussianPDFReal ..).integrableOn (integrableOn_const (by simp)) isClosed_Icc.measurableSet fun x _ => hpdf x).trans_eq (by simp_all)
        rw [gaussianReal_apply_eq_integral _ (by
            intro hz
            rw [hz] at hv
            norm_num at hv) _]
        gcongr
    rw [show hi - lo = |c i - d i| by grind] at hprob'
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob'
    rw [ENNReal.toReal_ofReal (abs_nonneg _)] at hreal
    assumption
  calc
    _ =
          ‖∫ ω, gaussianRectangleIndicator Z b c ω -
            gaussianRectangleIndicator Z b d ω ∂P‖ := by
              grind [integral_sub, Real.norm_eq_abs]
    _ ≤ _ := (norm_integral_le_integral_norm _).trans (integral_mono (by fun_prop) (by fun_prop)
          fun ω => by classical
                      by_cases hc : ∀ i, Z ω i + c i ≤ b i
                      · by_cases hd : ∀ i, Z ω i + d i ≤ b i
                        · simpa [gaussianRectangleIndicator, hc, hd] using (Finset.sum_nonneg fun j _ => gaussianRectangleShiftBandIndicator_nonneg Z b c d j ω)
                        · obtain ⟨i, hi⟩ := not_forall.mp hd
                          have hmem : Z ω i ∈ Set.Icc (min (b i - c i) (b i - d i))
                              (max (b i - c i) (b i - d i)) := by
                            grind
                          simpa [gaussianRectangleIndicator, hc, hd] using ((show gaussianRectangleShiftBandIndicator .. = 1 by
                              change Set.indicator .. = 1
                              simp_all).symm.trans_le (Finset.single_le_sum
                                                                              (fun j _ => gaussianRectangleShiftBandIndicator_nonneg Z b c d j ω)
                                                                              (Finset.mem_univ i)))
                      · by_cases hd : ∀ i, Z ω i + d i ≤ b i
                        · obtain ⟨i, hi⟩ := not_forall.mp hc
                          have hmem : Z ω i ∈ Set.Icc (min (b i - c i) (b i - d i))
                              (max (b i - c i) (b i - d i)) := by
                            grind
                          simpa [gaussianRectangleIndicator, hc, hd] using ((show gaussianRectangleShiftBandIndicator .. = 1 by
                              change Set.indicator .. = 1
                              simp_all).symm.trans_le (Finset.single_le_sum
                                                                              (fun j _ => gaussianRectangleShiftBandIndicator_nonneg Z b c d j ω)
                                                                              (Finset.mem_univ i)))
                        · simpa [gaussianRectangleIndicator, hc, hd] using (Finset.sum_nonneg fun j _ => gaussianRectangleShiftBandIndicator_nonneg Z b c d j ω))
    _ ≤ _ := ((show  ∫ ω, ∑ i, gaussianRectangleShiftBandIndicator Z b c d i ω ∂P  =
        ∑ i, P.real {ω | Z ω i ∈ Set.Icc (min (b i - c i) (b i - d i))
          (max (b i - c i) (b i - d i))} by
      rw [integral_finsetSum]
      · grind
      fun_prop).trans_le (Finset.sum_le_sum fun i _ => hbandProb i)).trans (by
      calc
        _ ≤ ∑ i, ‖c - d‖ := by
          apply Finset.sum_le_sum
          intro i _
          exact norm_le_pi_norm (c - d) i
        _ = _ := by simp)

/-- Uniform convergence of every coordinate shift implies uniform convergence of finite Gaussian
rectangle probabilities, with a bound independent of the correlations and of the parameterized
Gaussian vectors. -/
theorem finite_gaussian_rectangle_probability_two_shift_tendsto_uniformly (Γ : Set ℝ) {S : Set α} {Z : α → Ω → ι → ℝ} (hZ : ∀ a ∈ S, IsCenteredJointlyGaussian P (Z a)) (hv : ∀ a ∈ S, ∀ i, 1 ≤ gaussianVariance P  fun ω => Z a ω i ) (c : ℝ → ℝ → ℝ → α → ι → ℝ) (d : ℝ → α → ι → ℝ) (hshift : ∀ η , 0 < η → ∃ δ , 0 < δ ∧
      ∀ ε ε' , 0 < ε → ε ≤ δ → 0 < ε' → ε' ≤ δ →
        ∀ γ ∈ Γ, ∀ a ∈ S, ∀ i, |c ε ε' γ a i - d γ a i| < η) :
    ∀ η , 0 < η → ∃ δ , 0 < δ ∧
      ∀ ε ε' , 0 < ε → ε ≤ δ → 0 < ε' → ε' ≤ δ →
        ∀ γ ∈ Γ, ∀ a ∈ S,
          |(∫ ω, gaussianRectangleIndicator (Z a) b (c ε ε' γ a) ω ∂P) -
            (∫ ω, gaussianRectangleIndicator (Z a) b (d γ a) ω ∂P)| < η := by
  intro η hη
  let η'  := η / ( Fintype.card ι  + 1)
  have hη' : 0 < η' := by
    positivity
  obtain ⟨δ, hδ, hcoord⟩ := hshift η' hη'
  refine ⟨δ, hδ, ?_⟩
  intro ε ε' hε hεcut hε' hε'cut γ hγ a ha
  have hnorm : ‖c ε ε' γ a - d γ a‖ ≤ η' := by
    rw [pi_norm_le_iff_of_nonneg (le_of_lt hη')]
    intro i
    exact (hcoord ε ε' hε hεcut hε' hε'cut γ hγ a ha i).le
  have hprob := finite_gaussian_rectangle_probability_shift_lipschitz _ b (hZ a ha) (hv a ha) (c ε ε' γ a) (d γ a)
  have hcardη :  Fintype.card ι  * η' < η := by
    dsimp [η']
    field_simp
    nlinarith
  nlinarith

/-- A centered Gaussian process restricts to a centered jointly Gaussian finite family. -/
theorem centeredJointlyGaussian_of_isGaussianProcess {T : Type*} [Fintype T] (Z : T → Ω → ℝ) (hZ : IsGaussianProcess Z P) (hMean : ∀ i,  ∫ ω, Z i ω ∂P  = 0) :
    IsCenteredJointlyGaussian P  fun ω i => Z i ω  := by
  refine ⟨hZ.isProbabilityMeasure,  hZ.aemeasurable , ?_⟩
  intro a
  let S (ω : Ω) := ∑ i, a i * Z i ω
  have hLaw : HasGaussianLaw S P := (show IsGaussianProcess _ P by exact hZ.smul a).hasGaussianLaw_fun_sum 
  refine ⟨hLaw.memLp_two, ⟨(Var[S; P]).toNNReal, ?_⟩⟩
  rw [hLaw.map_eq_gaussianReal, show  ∫ ω, S ω ∂P  = 0 by
      rw [integral_finsetSum]
      · simp [integral_const_mul, hMean]
      · intro i hi
        exact (hZ.hasGaussianLaw_eval i).integrable.const_mul _]

include hX

/-- Every finite family of evaluations of an equator GFF is centered jointly Gaussian. -/
theorem equatorGFF_finite_evaluations_jointly_gaussian :
    IsCenteredJointlyGaussian P  fun ω i => X ω (f i)  := centeredJointlyGaussian_of_isGaussianProcess _ (equatorGFF_test_family_isGaussianProcess X hX f) fun i => equatorGFF_test_integral X hX _

/-- A finite family of GFF evaluations remains jointly Gaussian after adjoining a centered
`L²` limit of test evaluations. -/
theorem equatorGFF_finite_evaluations_with_L_jointly_gaussian {L : Ω → ℝ} (hL : IsGaussianL2Limit P X L) :
    IsCenteredJointlyGaussian P
      (fun ω (i : Option ι) => match i with
        | none => L ω
        | some j => X ω (f j)) := by
  obtain ⟨hLmem, fL, hLapprox⟩ := hL
  let _  := hX.1
  let Z : ℕ → Option ι → Ω → ℝ := fun n i ω =>
    match i with
    | none => X ω (fL n)
    | some j => X ω (f j)
  let W : Option ι → Ω → ℝ := fun i ω =>
    match i with
    | none => L ω
    | some j => X ω (f j)
  have hApprox i : Tendsto (fun n => eLpNorm (fun ω => Z n i ω - W i ω) 2 P)
        atTop (𝓝 0) := by
    cases i with
    | none =>
        have hcomm n : eLpNorm (fun ω => _ - L ω) 2 P =
                     eLpNorm (fun ω => _ - X ω (fL n)) 2 P := eLpNorm_sub_comm ..
        simpa only [Z, W, hcomm] using hLapprox
    | some j =>
        simp [Z, W]
  have hMeanL : (∫ ω, L ω ∂P) = 0 := by
    have hcomm n : eLpNorm (fun ω => _ - L ω) 2 P =
                 eLpNorm (fun ω => _ - X ω (fL n)) 2 P := eLpNorm_sub_comm ..
    exact integral_eq_zero_of_eLpNorm_sub
      (fun n => equatorGFF_test_memLp X hX _) hLmem
      (fun n => equatorGFF_test_integral X hX (fL n)) (by simp_all)
  exact centeredJointlyGaussian_of_isGaussianProcess W (isGaussianProcess_of_eLpNorm_sub Z W (by
                                             intro n
                                             have h := equatorGFF_test_family_isGaussianProcess X hX
                                               fun i  => match i with
                                                | none => fL n
                                                | some j => f j
                                             grind) (by
                                             intro i
                                             cases i with
                                             | none => assumption
                                             | some j => exact equatorGFF_test_memLp X hX _) hApprox) fun i => by
          cases i with
          | none => assumption
          | some j => apply equatorGFF_test_integral <;> assumption

omit hX

def euclideanInv : ℂ → ℂ := EuclideanGeometry.inversion 0 1

theorem euclideanInv_eq_star_inv {z : ℂ} : euclideanInv z = star  z⁻¹  := by
  by_cases hz : z = 0
  · simp [euclideanInv, hz]
  rw [euclideanInv, EuclideanGeometry.inversion, dist_eq_norm, Complex.inv_def, Complex.normSq_eq_norm_sq]
  simp
  ring

theorem euclideanInv_measurable : Measurable euclideanInv := by
  rw [show euclideanInv = fun z => star _ by
    funext z
    exact euclideanInv_eq_star_inv]
  fun_prop

theorem euclideanInv_involutive : Function.Involutive euclideanInv :=  EuclideanGeometry.inversion_involutive 0 (by norm_num)

def refWeight (x : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (normPlus x ^ (-4 : ℝ))

theorem refWeight_measurable : Measurable refWeight := by
  change Measurable fun x : ℂ => ENNReal.ofReal (_ ^ (-4 : ℝ))
  fun_prop [normPlus]

theorem euclideanInv_preimage_image_away (A : Set ℂ) :
    euclideanInv '' (A ∩ {x | x ≠ 0}) =
      euclideanInv ⁻¹' A ∩ {x | x ≠ 0} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    constructor
    · simpa [euclideanInv_involutive x] using hx.1
    · intro hy0
      have hx0 : x = 0 := by
        have h := congrArg euclideanInv hy0
        rw [euclideanInv_involutive x, show euclideanInv 0 = 0 by
          simp [euclideanInv]] at h
        assumption
      grind
  · intro hy
    refine ⟨euclideanInv y, ?_, euclideanInv_involutive y⟩
    constructor
    · grind
    · intro hx0
      have h := congrArg euclideanInv hx0
      have hy0 : y = 0 := by
        rw [euclideanInv_involutive y, show euclideanInv 0 = 0 by simp [euclideanInv]] at h
        assumption
      grind

theorem gmcReferenceMeasure_map_complexInv :
    gmcReferenceMeasure.map (fun x  => x⁻¹) = gmcReferenceMeasure := by
  rw [show (fun x  => x⁻¹) = star ∘ euclideanInv by
      funext x
      simp [euclideanInv_eq_star_inv], show star ∘ euclideanInv =
       ⇑Complex.conjLIE  ∘ euclideanInv by rfl, ← AEMeasurable.map_map_of_aemeasurable
     Complex.conjLIE.measurePreserving.measurable.aemeasurable 
     euclideanInv_measurable.aemeasurable , show gmcReferenceMeasure.map euclideanInv = gmcReferenceMeasure by
      apply Measure.ext
      intro A hA
      rw [Measure.map_apply euclideanInv_measurable hA]
      have hzero : ∀ᵐ x ∂volume, x ≠ (0 : ℂ) := by
        rw [ae_iff]
        simp
      have hAae : A =ᵐ[volume] A ∩ {x | x ≠ 0} := by
        filter_upwards [hzero] with x hx
        grind
      have hpreae : euclideanInv ⁻¹' A =ᵐ[volume]
          euclideanInv ⁻¹' A ∩ {x | x ≠ 0} := by
        filter_upwards [hzero] with x hx
        grind
      have hAres := Measure.restrict_congr_set hAae
      have hpreres := Measure.restrict_congr_set hpreae
      calc
        _ =
            ∫⁻ x in euclideanInv ⁻¹' A, refWeight x ∂volume := by
              rw [gmcReferenceMeasure, withDensity_apply _
                (hA.preimage euclideanInv_measurable)]
              rfl
        _ = ∫⁻ x in A, refWeight x ∂volume := (Eq.trans (by grind) (show  ∫⁻ x in euclideanInv ⁻¹' A ∩ {x | x ≠ 0}, refWeight x ∂volume  =  ∫⁻ x in A ∩ {x | x ≠ 0}, refWeight x ∂volume  by
          let S  := A ∩ {x | x ≠ 0}
          have hS : MeasurableSet S := hA.inter (by measurability)
          have hchange := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
            (μ := volume) hS (fun x hx =>  show HasFDerivWithinAt euclideanInv (fderiv ℝ euclideanInv x) S x by
              change HasFDerivWithinAt _
                (fderiv ℝ (EuclideanGeometry.inversion _ 1) x) ..
              rw [(EuclideanGeometry.hasFDerivAt_inversion (c := (0 : ℂ)) (R := (1 : ℝ))
                (x := x) hx.2).fderiv]
              exact (EuclideanGeometry.hasFDerivAt_inversion  
                 hx.2).hasFDerivWithinAt ) euclideanInv_involutive.injective.injOn refWeight
          rw [euclideanInv_preimage_image_away A] at hchange
          exact hchange.trans (by
                  apply MeasureTheory.setLIntegral_congr_fun hS
                  intro x hx
                  show ENNReal.ofReal |(fderiv ℝ euclideanInv x).det| * refWeight _ = refWeight x
                  rw [show |(fderiv ℝ euclideanInv x).det| = ‖x‖ ^ (-4 : ℝ) by
                      let K  := ℝ ∙ x
                      let R : ℂ →L[ℝ] ℂ := Kᗮ.reflection
                      have hsum := Submodule.finrank_add_finrank_orthogonal (K := Kᗮ)
                      rw [show Module.finrank ℝ _ = 1 by
                          dsimp [K]
                          let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by
                            simp⟩
                          exact Submodule.finrank_orthogonal_span_singleton hx.2, Complex.finrank_real_complex] at hsum
                      have hdimDouble : Module.finrank ℝ Kᗮᗮ = 1 := by omega
                      rw [show fderiv ℝ euclideanInv x =  ‖x‖⁻¹  ^ 2 • R by
                          change fderiv ℝ (EuclideanGeometry.inversion _ 1) x = _
                          rw [(EuclideanGeometry.hasFDerivAt_inversion (c := (0 : ℂ)) (R := (1 : ℝ))
                            (x := x) hx.2).fderiv]
                          simp [R, K]]
                      change |LinearMap.det (  ‖x‖⁻¹  ^ 2 • R.toLinearMap )| = _
                      rw [LinearMap.det_smul, show LinearMap.det R.toLinearMap = -1 by
                          rw [show R.toLinearMap = Kᗮ.reflection.toLinearEquiv.toLinearMap by rfl]
                          simp_all, Complex.finrank_real_complex, abs_mul, abs_neg, abs_one, mul_one, abs_of_nonneg (by positivity)]
                      calc
                        _ =  ‖x‖⁻¹  ^ 4 := by ring
                        _ = (‖x‖ ^ 4)⁻¹ := by simp
                        _ = _ := by
                          simp, refWeight, refWeight, show normPlus _ = normPlus x⁻¹ by
                      have hnorm : ‖euclideanInv x‖ = ‖x‖⁻¹ := by
                        simpa [euclideanInv] using  EuclideanGeometry.dist_inversion_center (0 : ℂ) x (1 : ℝ) 
                      have hcomplex : ‖euclideanInv x‖ = ‖x⁻¹‖ := by
                        simp_all
                      unfold normPlus
                      grind, ← ENNReal.ofReal_mul (by positivity), mul_comm, normPlus_inv_mul_jacobian hx.2]))).trans (by grind)
        _ = _ := by
              rw [gmcReferenceMeasure, withDensity_apply _ hA]
              rfl, show  ⇑Complex.conjLIE  = star by rfl, show gmcReferenceMeasure.map star = gmcReferenceMeasure by
      let hstar : MeasurePreserving star (volume : Measure ℂ) volume :=
        Complex.conjLIE.measurePreserving
      apply Measure.ext
      intro A hA
      rw [Measure.map_apply hstar.measurable hA]
      change (volume.withDensity refWeight) _ =
        (volume.withDensity refWeight) A
      rw [withDensity_apply _ (hA.preimage hstar.measurable), withDensity_apply _ hA]
      exact Eq.trans (by
              simp [refWeight, normPlus]) ((hstar.restrict_preimage hA).lintegral_comp refWeight_measurable)]

/-- Continuum constant trick for every real power, with one absolute quadratic correction. -/
theorem kahane_field_constant_trick {ΩX ΩY S : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY] [MeasurableSpace S] {PX : Measure ΩX} {PY : Measure ΩY} {Φ : ΩX → S → ℝ} {Ψ : ΩY → S → ℝ} (hΦ : IsCenteredGaussianField PX Φ) (hΨ : IsCenteredGaussianField PY Ψ) {ν : Measure S} [IsFiniteMeasure ν] {h : S → ℝ≥0} (hh : Measurable h) (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c) (γ : ℝ) {C : ℝ} (hC : 0 ≤ C) (p : ℝ) (hcov : ∀ᵐ q ∂ν.prod ν,
      |(∫ ω, Φ ω q.1 * Φ ω q.2 ∂PX) - (∫ ω, Ψ ω q.1 * Ψ ω q.2 ∂PY)| ≤ C) (hdiag : ∀ᵐ x ∂ν,
      |(∫ ω, Φ ω x ^ 2 ∂PX) - (∫ ω, Ψ ω x ^ 2 ∂PY)| ≤ C) :
    (∫⁻ ω, fieldChaosMass PX Φ ν h γ ω ^ p ∂PX) ≤
      ENNReal.ofReal (Real.exp (γ ^ 2 * C / 2 * |p ^ 2 - p|)) *
        (∫⁻ ω, fieldChaosMass PY Ψ ν h γ ω ^ p ∂PY) := by
  obtain ⟨c, rfl⟩ : ∃ c, c ^ 2 = C := ⟨_, Real.sq_sqrt hC⟩
  have hX := gaussianCovariance_field_independent_common_scalar_add hΦ c
  have hY := gaussianCovariance_field_independent_common_scalar_add hΨ c
  have hX' x := hX x x
  have hY' x := hY x x
  simp only [gaussianCovariance, ← pow_two] at hX hY hX' hY'
  simp only [abs_le] at hcov hdiag
  by_cases hp : p ≤ 0 ∨ 1 ≤ p
  · rw [abs_of_nonneg (by rcases hp with h | h <;> nlinarith), ← fieldChaosMoment_independent_common_scalar_factor γ ν hΨ h c hh hhb]
    exact kahane_field_power_convex ν h hh γ hhb hΦ (independent_common_scalar_add_isCenteredGaussianField hΨ c) (hcov.mono fun q hq => by rw [hY]; linarith) (hdiag.mono fun x hx => by rw [hY']; linarith) hp
  · push Not at hp
    have h := kahane_field_power_concave ν h hh γ hhb hΨ (independent_common_scalar_add_isCenteredGaussianField hΦ c) (hcov.mono fun q hq => by rw [hX]; linarith) (hdiag.mono fun x hx => by rw [hX']; linarith) hp
    rw [fieldChaosMoment_independent_common_scalar_factor γ ν hΦ _ c hh hhb] at h
    refine Eq.trans_le ?_ (mul_le_mul_right h _)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, abs_of_neg (by nlinarith),
      show γ ^ 2 * c ^ 2 / 2 * -(p ^ 2 - p) + γ ^ 2 * c ^ 2 / 2 * (p ^ 2 - p) = 0 by ring]
    simp

end DOZZ.Proofs
