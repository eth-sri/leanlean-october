module

public import DOZZ.FourPoint.Reflected.IndependentRegroup
public import Mathlib.MeasureTheory.Integral.Prod
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.FourPoint.Reflected.DecorrelationError
public import DOZZ.FourPoint.Reflected.SpatialBoundary
import Mathlib.Tactic
public import DOZZ.FourPoint.Reflected.SourceOuterMoments
public import DOZZ.FourPoint.Reflected.MassFiniteness
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.FourPoint.DualCrossingL
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import DOZZ.GMC.SharpMoments.ExteriorScale
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import DOZZ.FourPoint.Reflected.SourceParetoWeights
public import DOZZ.FourPoint.Reflected.ChargeShift
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
public import DOZZ.Brownian.ReflectionRLimit
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.FourPoint.Reflected.LeadingRadialMoment
public import DOZZ.Correlations.Tails.WilliamsSourceInputLaw
public import DOZZ.FourPoint.Reflected.AnnularLower
public import DOZZ.FourPoint.Reflected.CopiedWilliamsLaw
import DOZZ.FourPoint.Dual.SourceRadialMoments
public import DOZZ.Brownian.Barrier.FirstPassage
public import DOZZ.Brownian.Lateral.GlobalIndependence
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Correlations.Tails.IndependentProductLaw
public import DOZZ.FourPoint.Reflected.SourceRadialMoments
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import DOZZ.Brownian.Reflection.LastCut
public import DOZZ.Correlations.Tails.OffCenterMultiplier

@[expose] public noncomputable section

open MeasureTheory Set ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- A finite restriction with a measurable zero fallback. -/
def reflectedFinitePlaneRestriction (K : Set ℂ) (μ : Measure ℂ) : FiniteMeasure ℂ :=
  if h : μ K < ⊤ then ⟨μ.restrict K,isFiniteMeasure_restrict.mpr h.ne⟩ else 0

theorem reflected_finitePlaneRestriction_measurable {K : Set ℂ} (hK : MeasurableSet K) :
    Measurable (reflectedFinitePlaneRestriction K) := by
  have hg : MeasurableSet {μ : Measure ℂ | μ K < ⊤} :=
    measurableSet_lt (Measure.measurable_coe hK) measurable_const
  have hm : Measurable  fun μ  => (reflectedFinitePlaneRestriction K μ : Measure ℂ)  := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have he : (fun μ  => (reflectedFinitePlaneRestriction K μ : Measure ℂ) s) =
         fun μ => if μ K < ⊤ then μ (s ∩ K) else 0  := by
      funext μ
      by_cases h : μ K < ⊤
      · simp_all [reflectedFinitePlaneRestriction]
      simp [reflectedFinitePlaneRestriction, h]
    rw [he]
    exact Measurable.ite hg (Measure.measurable_coe (hs.inter hK)) measurable_const
  exact Measurable.subtype_mk hm

def reflectedPuncturedPlane : Set ℂ := ({0} : Set ℂ)ᶜ

/-- A fixed compact exhaustion of the punctured plane. -/
def reflectedPuncturedExhaustion : CompactExhaustion reflectedPuncturedPlane := by
  let _ : LocallyCompactSpace reflectedPuncturedPlane :=
    (isClosed_singleton (x := (0 : ℂ))).isOpen_compl.locallyCompactSpace
  exact CompactExhaustion.choice _

def reflectedPuncturedCompact (n : ℕ) : Set ℂ :=
  Subtype.val '' reflectedPuncturedExhaustion n

/-- A globally measurable code agrees with the full punctured mass on locally finite inputs. -/
def reflectedPuncturedMassCode {A : Type*} (F : A × ℂ → ℝ≥0∞)
    (p : A × Measure ℂ) : ℝ≥0∞ :=
  ⨆ n : ℕ, ∫⁻ x, F (p.1,x) ∂(reflectedFinitePlaneRestriction (reflectedPuncturedCompact n) p.2 : Measure ℂ)

theorem reflected_puncturedMassCode_measurable {A : Type*} [MeasurableSpace A]
    (F : A × ℂ → ℝ≥0∞) (hF : Measurable F) : Measurable (reflectedPuncturedMassCode F) := by
  apply Measurable.iSup
  intro n
  exact (measurable_lintegral_finiteMeasure_parameter hF).comp
    (measurable_fst.prodMk ((reflected_finitePlaneRestriction_measurable ((reflectedPuncturedExhaustion.isCompact n).image continuous_subtype_val).measurableSet).comp measurable_snd))

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Distr} {P : Measure Ω} (hX : IsEquatorGFF P X)
  {Xc : Ω → ℂ → ℝ → ℝ} (hc : IsCircleAverage P X Xc) {p : ℝ}
  (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2)) {c : ℝ} (γ : ℝ) (hγ : 0 < γ)
  {A : Ω → ℝ≥0∞} (hγ₂ : γ < 2) {M N : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {U : Set ℂ} (α₁ : ℝ)
  (hN : Measurable N) (hA : AEMeasurable A P) {a : TwoSidedPath} (α₂ : ℝ) {R : ℝ}
  (hi : IndepFun (originRadialPath Xc) N P) (α₃ : ℝ)
  (heq : N =ᵐ[P] (fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))))
  {K : ℂ → ℝ≥0∞} (hfin : ∀ ω K, IsCompact K → K ⊆ ({0} : Set ℂ)ᶜ → N ω K < ⊤)
  (hU : MeasurableSet U) {μ : Measure ℂ} {ξ : ℝ} (hU0 : U ⊆ ({0} : Set ℂ)ᶜ) {z : ℂ}
  (hα₁ : α₁ < Q γ) (hp : 0 < p) {B : Ω → BrownianPath × BrownianPath}
  (hL : IsLateralGMCOf P γ (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)))
  {T : ℝ≥0}
  (hData : IsReflectionData P γ α₁ B (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)))
  {Qν : Measure BrownianPath} (hα₂ : α₂ < Q γ) (hR : 0 ≤ R) (hz0 : z ≠ 0) (hα₃ : α₃ < Q γ)
  (hQν : IsNegativeConditionedBrownianLaw (Q γ-α₁) Qν) (hK : Measurable K) (hr : 0 < ‖z‖^(1-ξ))
  (hT : Real.exp (-(T : ℝ)) < 1) (hz : ‖z‖ < ‖z‖^(1-ξ)) (hsep : Real.exp (-(T : ℝ)) ≤ R*‖z‖)

theorem reflected_puncturedMassCode_eq {A : Type*} {F : A × ℂ → ℝ≥0∞} {p : A} (hfin : ∀ K, IsCompact K → K ⊆ ({0})ᶜ → μ K < ⊤) :
    reflectedPuncturedMassCode F (p,μ) = ∫⁻ x in ({0})ᶜ, F (p,x) ∂μ := by
  have hK n : IsCompact (reflectedPuncturedCompact n) :=
    (reflectedPuncturedExhaustion.isCompact n).image continuous_subtype_val
  have hK0 n : reflectedPuncturedCompact n ⊆ ({0})ᶜ := by
    rintro x ⟨y,-,rfl⟩
    exact y.property
  have hKm : Monotone reflectedPuncturedCompact := fun _ _ h => image_mono
    (reflectedPuncturedExhaustion.subset h)
  unfold reflectedPuncturedMassCode
  have he n : (reflectedFinitePlaneRestriction (reflectedPuncturedCompact n) μ : Measure ℂ) =
      μ.restrict (reflectedPuncturedCompact n) := by
    simp_all [reflectedFinitePlaneRestriction]
  simp_rw [he]
  rw [← show  ⋃ n,reflectedPuncturedCompact n  = ({0})ᶜ by
      ext x
      constructor
      · rintro ⟨-,⟨n,rfl⟩,hx⟩
        grind
      · intro hx
        obtain ⟨n,hn⟩ := reflectedPuncturedExhaustion.exists_mem _
        exact mem_iUnion.mpr ⟨n,⟨⟨x,hx⟩,hn,rfl⟩⟩]
  exact (setLIntegral_iUnion_of_directed _ hKm.directed_le).symm

def reflectedReinsertedRegionMassCode (γ : ℝ) (U : Set ℂ) (K : ℂ → ℝ≥0∞)
    (p : TwoSidedPath × Measure ℂ) : ℝ≥0∞ :=
  reflectedPuncturedMassCode (fun q : TwoSidedPath × ℂ => U.indicator
    (fun x => K x*ENNReal.ofReal (reflected_global_reinsertionWeight γ q.1 x)) q.2) p

include hU hK

theorem reflected_reinsertedRegionMassCode_measurable : Measurable (reflectedReinsertedRegionMassCode γ U K) := by
  apply reflected_puncturedMassCode_measurable
  exact Measurable.ite (hU.preimage measurable_snd)
    ((hK.comp measurable_snd).mul (reflected_global_reinsertionWeight_measurable γ).ennreal_ofReal) measurable_const

include hU0

omit hK in
theorem reflected_reinsertedRegionMassCode_eq (hfin : ∀ K, IsCompact K → K ⊆ ({0})ᶜ → μ K < ⊤) :
    reflectedReinsertedRegionMassCode γ U K (a,μ) =
      ∫⁻ x in U, K x*ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂μ := by
  simp [reflectedReinsertedRegionMassCode, reflected_puncturedMassCode_eq hfin, setLIntegral_indicator hU, inter_eq_left.mpr hU0]

/-- Exact removal and reinsertion recover any measurable regional mass away from the origin. -/
theorem reflected_reinserted_region_eq :
     ∫⁻ x in U, K x*ENNReal.ofReal (reflected_global_reinsertionWeight γ a x)
      ∂μ.withDensity (lateralRadialWeight γ a)  = ∫⁻ x in U, K x ∂μ := by
  have hW : Measurable  fun x : ℂ => ENNReal.ofReal (reflected_global_reinsertionWeight γ a x)  :=
    ((reflected_global_reinsertionWeight_measurable γ).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [funext fun _ => mul_comm ..]
  have hw := setLIntegral_withDensity_eq_setLIntegral_mul
    (μ.withDensity (lateralRadialWeight γ a)) hW hK hU
  simp_all [reflected_global_reinsertion_measure, inter_eq_left.mpr hU0]

include hN hfin

theorem reflected_copied_reinserted_regions_regroup [IsProbabilityMeasure P] {A : Ω → TwoSidedPath} (hA : AEMeasurable A P) (hi : IndepFun A N P) {V : Set ℂ} (hV : MeasurableSet V) (hV0 : V ⊆ ({0})ᶜ) {F : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞} (hF : Measurable F) :
    let J := fun W a ω =>
      ∫⁻ x in W, K x*ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂N ω
     ∫⁻ p , F (J U p.1 p.2.1,J V p.1 p.2.2)
      ∂(P.map A).prod (P.prod P)  =
    ∫⁻ ω , F (J U (A ω.1) ω.2,J V (A ω.1) ω.1) ∂P.prod P := by
  let G : TwoSidedPath ×  Measure ℂ × Measure ℂ  → ℝ≥0∞ :=
    fun p => F (reflectedReinsertedRegionMassCode γ U K (p.1,p.2.1),reflectedReinsertedRegionMassCode γ V K (p.1,p.2.2))
  have he : (∫⁻ p , G (p.1,(N p.2.1,N p.2.2)) ∂(P.map A).prod (P.prod P)) = ∫⁻ ω , G (A ω.1,(N ω.2,N ω.1)) ∂P.prod P := by
      have hG : Measurable G := (hF.comp (((reflected_reinsertedRegionMassCode_measurable γ hU hK).comp (by fun_prop)).prodMk ((reflected_reinsertedRegionMassCode_measurable γ hV hK).comp (by fun_prop))))
      let H : (TwoSidedPath) ×  Ω × Ω  → (TwoSidedPath) ×  (Measure ℂ) × (Measure ℂ)  := fun p => (p.1,(N p.2.1,N p.2.2))
      have hbase (F : (TwoSidedPath) ×  (Measure ℂ) × (Measure ℂ)  → ℝ≥0∞) (hF : Measurable F) :
           ∫⁻ p : (TwoSidedPath) ×  Ω × Ω , F (H p) ∂(P.map A).prod (P.prod P)  =
            ∫⁻ ω : Ω × Ω, F (A ω.1,(N ω.1,N ω.2)) ∂P.prod P := by
        rw [← lintegral_map hF (measurable_fst.prodMk
        (by fun_prop)), show ((P.map A).prod _).map H =
          (P.map A).prod ((P.map N).prod (P.map N)) by
            change ((P.map A).prod _).map (Prod.map id (Prod.map N N)) = _
            rw [← Measure.map_prod_map _ _ measurable_id (hN.prodMap hN), Measure.map_id, Measure.map_prod_map P P hN hN],
          ← reflected_copied_triple_law hA hN.aemeasurable hN.aemeasurable hi]
        apply lintegral_map' <;> fun_prop
      rw [← hbase (fun p => G (p.1,(p.2.2,p.2.1))) (hG.comp (by fun_prop)), lintegral_prod _ (by fun_prop),
        lintegral_prod _ (by fun_prop)]
      apply lintegral_congr
      intro a
      exact (lintegral_prod_swap _).symm
  grind [reflected_reinsertedRegionMassCode_eq]

theorem reflected_copied_region_mass_aemeasurable [IsProbabilityMeasure P] {A : Ω → TwoSidedPath} (hA : AEMeasurable A P) :
    AEMeasurable (fun ω  => ∫⁻ x in U,
      K x*ENNReal.ofReal (reflected_global_reinsertionWeight γ (A ω.1) x) ∂N ω.2) (P.prod P) := by
  apply ((reflected_reinsertedRegionMassCode_measurable γ hU hK).comp_aemeasurable
((hA.comp_quasiMeasurePreserving (measurePreserving_fst  ).quasiMeasurePreserving).prodMk
  (hN.aemeasurable.comp_quasiMeasurePreserving (measurePreserving_snd  ).quasiMeasurePreserving))).congr
  exact Filter.Eventually.of_forall fun ω =>
    reflected_reinsertedRegionMassCode_eq γ hU hU0 (hfin ω.2)

omit hU hK hU0 hfin

include hX hc hγ hγ₂ hM hi heq hr hz in
theorem reflected_copied_separatedMoment_source (hcont : ∀ᵐ ω ∂P, Continuous  fun p : ℂ × ℝ => Xc ω p.1 p.2 ) (hfin : ∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤) (s q : ℝ) :
    reflected_copied_separatedMoment P Xc N γ α₁ α₂ α₃ z s (‖z‖^(1-ξ)) q =
      ∫⁻ ω , ( ∫⁻ x in reflected_innerRegion s,
        ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)*
          ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc ω.1) x) ∂N ω.2 +
        gammaHalfOuterMass γ α₁ α₂ α₃ (M ω.1) z ξ)^(-q) ∂P.prod P := by
  let _  := hX.1
  let V := reflected_outerRegion (‖z‖^(1-ξ))
  let K := fun x : ℂ => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)
  have hV : MeasurableSet V := (measurableSet_lt measurable_const measurable_norm).inter
    (by measurability)
  have hV0 : V ⊆ ({0})ᶜ := by
    intro x hx
    exact norm_pos_iff.mp (hr.trans hx.1)
  have hK : Measurable K := (gammaHalfKernel_measurable ..).ennreal_ofReal
  have hF : Measurable  fun p : ℝ≥0∞ × ℝ≥0∞ => (p.1+p.2)^(-q)  := by fun_prop
  have he := reflected_copied_reinserted_regions_regroup (P := P) (N := N) (U := reflected_innerRegion s) (V := V) (K := K) γ hN hfin ((measurableSet_lt measurable_const measurable_norm).inter
                                           (measurableSet_lt measurable_norm measurable_const)) (by
      intro x hx
      exact norm_pos_iff.mp hx.1) hK (originRadialPath_aemeasurable (P := P) (X := X) (Xc := Xc) hc hcont) hi hV hV0 hF
  change reflected_copied_separatedMoment .. = _ at he
  rw [he]
  apply lintegral_congr_ae
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae heq,
    measurePreserving_fst.quasiMeasurePreserving.ae
      (reflected_source_outerMass_eq_comparison_region       hX hγ hγ₂ hM α₁ α₂ α₃ hz)] with ω hn ho
  rw [hn,reflected_reinserted_region_eq   γ hV hV0 hK,ho]
  rfl

omit hN

include hA in
theorem reflected_ennreal_inverse_increment_expectation {T : Ω → ℝ≥0∞} (hT : AEMeasurable T P) (hp : 0 ≤ p) (hfin :  ∫⁻ ω, A ω^(-p) ∂P  < ⊤) :
     ∫⁻ ω, (A ω+T ω)^(-p) ∂P  < ⊤ ∧
    Integrable (fun ω => ((A ω+T ω)^(-p)).toReal-(A ω^(-p)).toReal) P ∧
    (∫⁻ ω, (A ω+T ω)^(-p) ∂P).toReal-(∫⁻ ω, A ω^(-p) ∂P).toReal =
      ∫ ω, ((A ω+T ω)^(-p)).toReal-(A ω^(-p)).toReal ∂P := by
  have hsum :  ∫⁻ ω, (A ω+T ω)^(-p) ∂P  < ⊤ := lt_of_le_of_lt
    (lintegral_mono  fun ω => ennreal_rpow_antitone_of_nonpos
      (by simp) (neg_nonpos.mpr hp) ) hfin
  have hmA := hA.pow_const (-p)
  have hmS : AEMeasurable (fun ω => (_+T ω)^(-p)) P := (hA.add hT).pow_const _
  have hiA := integrable_toReal_of_lintegral_ne_top hmA hfin.ne
  have hiS := integrable_toReal_of_lintegral_ne_top hmS hsum.ne
  refine ⟨hsum,hiS.sub hiA,?_⟩
  rw [integral_sub hiS hiA,integral_toReal hmS (ae_lt_top' hmS hsum.ne),
    integral_toReal hmA (ae_lt_top' hmA hfin.ne)]

theorem reflected_inverse_increment_scale_small {A t : ℝ} (hp : 0 ≤ p) (hA : 0 < A) (ht : 0 ≤ t) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    (A+t)^(-p)-A^(-p) ≤ (A+c*t)^(-p)-A^(-p) ∧
    (A+c*t)^(-p)-A^(-p) ≤ c*((A+t)^(-p)-A^(-p)) := by
  have hj := (show ConvexOn ℝ _  fun x : ℝ => x^(-p)  by
      apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0)
        (f' := fun x =>  -p *x^(-p-1)) (f'' := fun x =>  -p *(-p-1)*x^(-p-2))
      · exact fun x hx => (Real.continuousAt_rpow_const x _ (Or.inl (ne_of_gt hx))).continuousWithinAt
      · intro x hx
        rw [interior_Ioi] at hx
        exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).hasDerivWithinAt
      · intro x hx
        rw [interior_Ioi] at hx
        convert ((Real.hasDerivAt_rpow_const (p := -p-1)
          (Or.inl (ne_of_gt hx))).const_mul _).hasDerivWithinAt using 1; ring_nf
      grind [mul_nonneg, mul_nonneg_of_nonpos_of_nonpos, Real.rpow_nonneg, interior_Ioi]).2 hA
    (add_pos_of_pos_of_nonneg hA ht) (sub_nonneg.mpr hc1) hc (by simp)
  simp at hj
  grind [sub_le_sub_right, Real.rpow_le_rpow_of_nonpos, add_pos_of_pos_of_nonneg, mul_nonneg, add_le_add_right, mul_le_of_le_one_left]

include hp in
theorem reflected_ennreal_inverse_increment_scaled {A : ℝ≥0∞} (J : ℝ≥0∞) (hc : 0 < c) (hA : 0 < A) (hAf : A ≠ ⊤) :
    max 1 c*(((A+J)^(-p)).toReal-(A^(-p)).toReal) ≤
      ((A+ENNReal.ofReal c*J)^(-p)).toReal-(A^(-p)).toReal ∧
    ((A+ENNReal.ofReal c*J)^(-p)).toReal-(A^(-p)).toReal ≤
      min 1 c*(((A+J)^(-p)).toReal-(A^(-p)).toReal) := by
  by_cases hJ : J = ⊤
  · simp only [hJ,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne',add_top,ENNReal.top_rpow_of_neg (neg_neg_of_pos hp),
      ENNReal.toReal_zero,zero_sub]
    constructor <;> nlinarith only [(le_max_left .. : 1 ≤ max 1 c),(min_le_left .. : min 1 c ≤ 1), ENNReal.toReal_nonneg (a := A^(-p)) ]
  · simp only [← ENNReal.toReal_rpow,ENNReal.toReal_add hAf hJ,
      ENNReal.toReal_add hAf (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ),ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le]
    have hA :=  ENNReal.toReal_pos hA.ne' hAf 
    by_cases hc1 : c ≤ 1
    · simpa only [max_eq_left hc1,min_eq_right hc1,one_mul] using
        reflected_inverse_increment_scale_small (p := p) (A := A.toReal) (t := J.toReal) (c := c) hp.le hA ENNReal.toReal_nonneg hc.le hc1
    · have h1c := le_of_lt (lt_of_not_ge hc1)
      simpa only [min_eq_left h1c] using
         by
          have hc0  := lt_of_lt_of_le zero_lt_one h1c
          have hb := reflected_inverse_increment_scale_small   (t := c*J.toReal) (c := c⁻¹) hp.le hA (by positivity) (inv_nonneg.mpr hc0.le) ((inv_le_one₀ hc0).mpr h1c)
          grind [mul_inv_cancel_left₀, mul_le_mul_of_nonneg_left] 

include hA

theorem reflected_product_inverse_increment_expectation {Λ : Type*} [MeasurableSpace Λ] {R : Measure Λ} [IsProbabilityMeasure P] [IsProbabilityMeasure R] {b : Ω → ℝ} {T : Λ → ℝ≥0∞} (hb : AEMeasurable b P) (hT : AEMeasurable T R) (hAf : ∀ᵐ ω ∂P, A ω ≠ ⊤) (hbf : ∀ᵐ ω ∂P, 0 ≤ b ω) (hTf : ∀ᵐ ω ∂R, T ω ≠ ⊤) (hp : 0 ≤ p) (hfin :  ∫⁻ ω, A ω^(-p) ∂P  < ⊤) :
    let D := fun v  => ((A v.1).toReal+b v.1*(T v.2).toReal)^(-p)-(A v.1).toReal^(-p)
     ∫⁻ v , (A v.1+ENNReal.ofReal (b v.1)*T v.2)^(-p) ∂P.prod R  < ⊤ ∧
    Integrable D (P.prod R) ∧
    (∫⁻ v , (A v.1+ENNReal.ofReal (b v.1)*T v.2)^(-p) ∂P.prod R).toReal-
      (∫⁻ ω, A ω^(-p) ∂P).toReal = ∫ v, D v ∂P.prod R := by
  have hbase :  ∫⁻ v , A v.1^(-p) ∂P.prod R  = ∫⁻ ω, A ω^(-p) ∂P := by
    have hf : AEMeasurable (fun ω => A ω^(-p)) ((P.prod R).map Prod.fst) := by
      measurability
    have he := lintegral_map' hf
      measurable_fst.aemeasurable
    simp_all
  have h := reflected_ennreal_inverse_increment_expectation (P := P.prod R) (A := fun v  => A v.1) (T := fun v => ENNReal.ofReal (b v.1)*T v.2) (p := p) (hA.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving) (by fun_prop) hp (hbase.symm ▸ hfin)
  have he : (fun v  => ((A v.1+ENNReal.ofReal (b v.1)*T v.2)^(-p)).toReal-
      (A v.1^(-p)).toReal) =ᵐ[P.prod R]
      fun v => ((A v.1).toReal+b v.1*(T v.2).toReal)^(-p)-(A v.1).toReal^(-p) := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hAf,
      measurePreserving_fst.quasiMeasurePreserving.ae hbf,
      measurePreserving_snd.quasiMeasurePreserving.ae hTf] with v hAv hbv hTv
    simp only [← ENNReal.toReal_rpow,
      ENNReal.toReal_add hAv (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hTv),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal hbv]
  refine ⟨h.1,h.2.1.congr he,?_⟩
  grind [integral_congr_ae]

include hp

theorem reflected_kernel_inverse_expectation_squeeze {J I : Ω → ℝ≥0∞} (hJ : AEMeasurable J P) (hI : AEMeasurable I P) {cLo cHi : ℝ} (hcLo : 0 < cLo) (hcHi : 0 < cHi) (hAf : ∀ᵐ ω ∂P, 0 < A ω ∧ A ω ≠ ⊤) (hsand : ∀ᵐ ω ∂P, ENNReal.ofReal cLo*J ω ≤ I ω ∧ I ω ≤ ENNReal.ofReal cHi*J ω) (hfin :  ∫⁻ ω, A ω^(-p) ∂P  < ⊤) :
    let D := (∫⁻ ω, (A ω+J ω)^(-p) ∂P).toReal-(∫⁻ ω, A ω^(-p) ∂P).toReal
    let E := (∫⁻ ω, (A ω+I ω)^(-p) ∂P).toReal-(∫⁻ ω, A ω^(-p) ∂P).toReal
     ∫⁻ ω, (A ω+I ω)^(-p) ∂P  < ⊤ ∧
     ∫⁻ ω, (A ω+J ω)^(-p) ∂P  < ⊤ ∧
    max 1 cHi*D ≤ E ∧ E ≤ min 1 cLo*D := by
  have hi := reflected_ennreal_inverse_increment_expectation hA hI hp.le hfin
  have hj := reflected_ennreal_inverse_increment_expectation hA hJ hp.le hfin
  have hpoint : ∀ᵐ ω ∂P,
      max 1 cHi*(((A ω+J ω)^(-p)).toReal-(A ω^(-p)).toReal) ≤
        ((A ω+I ω)^(-p)).toReal-(A ω^(-p)).toReal ∧
      ((A ω+I ω)^(-p)).toReal-(A ω^(-p)).toReal ≤
        min 1 cLo*(((A ω+J ω)^(-p)).toReal-(A ω^(-p)).toReal) := by
    filter_upwards [hAf,hsand] with ω hω hs
    have hfin :  A ω ^(-p) ≠ ⊤ := by
      simp [hω.1.ne', hω.2]
    have hbound (K : ℝ≥0∞)  := ne_top_of_le_ne_top hfin
      (ennreal_rpow_antitone_of_nonpos (le_add_of_nonneg_right (show 0 ≤ K from bot_le))
        (neg_nonpos.mpr hp.le))
    exact ⟨(reflected_ennreal_inverse_increment_scaled hp _ hcHi hω.1 hω.2).1.trans (sub_le_sub_right (ENNReal.toReal_mono (hbound _)
      (ennreal_rpow_antitone_of_nonpos (add_le_add_right hs.2 _) (neg_nonpos.mpr hp.le))) _),(sub_le_sub_right (ENNReal.toReal_mono (hbound _)
                                                                                        (ennreal_rpow_antitone_of_nonpos (add_le_add_right hs.1 _) (neg_nonpos.mpr hp.le))) _).trans (reflected_ennreal_inverse_increment_scaled hp _ hcLo hω.1 hω.2).2⟩
  have hlo := integral_mono_ae (hj.2.1.const_mul _) hi.2.1
    (hpoint.mono fun _ hω => hω.1)
  have hhi := integral_mono_ae hi.2.1 (hj.2.1.const_mul _)
    (hpoint.mono fun _ hω => hω.2)
  simp_all [integral_const_mul]

omit hA hp

include hR hT hsep

theorem reflected_reinserted_inner_kernel_mass_squeeze {A : TwoSidedPath} {N : Measure ℂ} (hR₁ : R < 1) (hz : 0 < ‖z‖) :
    let η := Real.exp (-T)
    let J := ∫⁻ x in {x  | 0 < ‖x‖ ∧ ‖x‖ < η},
      ENNReal.ofReal (‖x‖^(-(γ*α₁)))*ENNReal.ofReal (reflected_global_reinsertionWeight γ A x) ∂N
    let I := ∫⁻ x in {x  | 0 < ‖x‖ ∧ ‖x‖ < η},
      ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)*
        ENNReal.ofReal (reflected_global_reinsertionWeight γ A x) ∂N
    ENNReal.ofReal ((1-R)^(γ^2/2)*(1-η)⁻¹^(-|γ*α₂|))*
      (ENNReal.ofReal (‖z‖^(γ^2/2))*J) ≤ I ∧
    I ≤ ENNReal.ofReal ((1+R)^(γ^2/2)*(1-η)⁻¹^|γ*α₂|)*
      (ENNReal.ofReal (‖z‖^(γ^2/2))*J) := by
  let E := {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-T)}
  have hE : MeasurableSet E := (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)
  have hb (x : ℂ) (hx : x ∈ E) := reflected_inner_kernel_squeeze (γ := γ) R α₁ α₂ α₃ hR hR₁ (by positivity) hT hz hx.1 (hx.2.le.trans hsep) hx.2.le
  constructor
  · rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hE] with x hx
    simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ (1-R)^(γ^2/2)), ENNReal.ofReal_mul (by positivity : 0 ≤ (1-Real.exp _)⁻¹^(-|γ*α₂|)), ENNReal.ofReal_mul (Real.rpow_nonneg hz.le _), mul_assoc] using
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (hb x hx).1) _
  · rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hE] with x hx
    simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ (1+R)^(γ^2/2)), ENNReal.ofReal_mul (by positivity : 0 ≤ (1-Real.exp _)⁻¹^|γ*α₂|), ENNReal.ofReal_mul (Real.rpow_nonneg hz.le _), mul_assoc] using
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (hb x hx).2) _

include hN hX hc hγ hγ₂ hM hi heq hr hz hp hcont hα₁ hα₂ hz0 hα₃ in
theorem reflected_source_copied_kernel_inverse_squeeze (hfin : ∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤) (hz1 : z ≠ 1) (hzn : ‖z‖ ≤ 1) (hr1 : ‖z‖^(1-ξ) ≤ 1) (hR1 : R < 1) :
    let η := Real.exp (-T)
    let cLo := (1-R)^(γ^2/2)*(1-η)⁻¹^(-|γ*α₂|)
    let cHi := (1+R)^(γ^2/2)*(1-η)⁻¹^|γ*α₂|
    let D := (∫⁻ ω , (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω.1) z ξ+
      ENNReal.ofReal (‖z‖^(γ^2/2))* ∫⁻ x in reflected_innerRegion η,
        ENNReal.ofReal (‖x‖^(-(γ*α₁)))*
          ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc ω.1) x) ∂N ω.2 )^(-p) ∂P.prod P).toReal-
      (∫⁻ ω, gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ^(-p) ∂P).toReal
    let E := (reflected_copied_separatedMoment P Xc N γ α₁ α₂ α₃ z η (‖z‖^(1-ξ)) p).toReal-
      (∫⁻ ω, gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ^(-p) ∂P).toReal
    max 1 cHi*D ≤ E ∧ E ≤ min 1 cLo*D := by
  let _  := hX.1
  let η := Real.exp (-(T : ℝ))
  let U := reflected_innerRegion η
  let A := fun ω => gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ
  let I := fun ω : Ω × Ω => ∫⁻ x in U,
    ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)*
      ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc ω.1) x) ∂N ω.2
  let J := fun ω : Ω × Ω => ENNReal.ofReal (‖z‖^(γ^2/2))* ∫⁻ x in U,
    ENNReal.ofReal (‖x‖^(-(γ*α₁)))*
      ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc ω.1) x) ∂N ω.2 
  let cLo := (1-R)^(γ^2/2)*(1-η)⁻¹^(-|γ*α₂|)
  let cHi := (1+R)^(γ^2/2)*(1-η)⁻¹^|γ*α₂|
  have hcLo : 0 < cLo := mul_pos (by positivity)
    (by positivity)
  have hcHi : 0 < cHi := mul_pos (by positivity)
    (by positivity)
  have hA  :=
    (reflected_outerMass_measure_measurable γ α₁ α₂ α₃ z ξ).comp_aemeasurable
      (equatorGFF_GMC_aemeasurable     hX hγ hγ₂ hM)
  have hU : MeasurableSet U := (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)
  have hU0 : U ⊆ ({0})ᶜ := fun x hx => norm_pos_iff.mp hx.1
  have hAr := originRadialPath_aemeasurable    hc hcont
  have hI : AEMeasurable I _ := reflected_copied_region_mass_aemeasurable    γ hN hfin hU hU0 (gammaHalfKernel_measurable ..).ennreal_ofReal hAr
  have hJ : AEMeasurable J _ :=
    (measurable_const : Measurable _).aemeasurable.mul
      (reflected_copied_region_mass_aemeasurable (P := P) (N := N) (U := U) γ hN hfin hU hU0 (by fun_prop) hAr)
  have hbase :  ∫⁻ ω , A ω.1^(-p) ∂P.prod P  = ∫⁻ ω, A ω^(-p) ∂P := by
    have hf : AEMeasurable (fun ω => A ω^(-p)) ((P.prod P).map Prod.fst) := by
      measurability
    have he := lintegral_map' hf
      measurable_fst.aemeasurable
    simp_all
  obtain ⟨C,_,hC⟩ := reflected_outerMass_inverse_moment_uniform     hX hγ hγ₂ hM p hp.le α₁ α₂ α₃
  have hAfs : ∀ᵐ ω ∂P, 0 < A ω ∧ A ω ≠ ⊤ :=
    (reflected_source_outerMass_positive_finite_ae     hX hγ α₁ hM α₂ α₃ hα₂ z hα₃ hγ₂ ξ hα₁ hz0 hz1 hzn hr1).mono fun _ hω => ⟨hω.1,hω.2.ne⟩
  have hs := reflected_kernel_inverse_expectation_squeeze (P := P.prod P) (A := fun ω  => A ω.1) (J := J) (I := I) (p := p) (cLo := cLo) (cHi := cHi) (hA.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving) hp hJ hI hcLo hcHi ((measurePreserving_fst  ).quasiMeasurePreserving.ae hAfs) (Filter.Eventually.of_forall fun ω => reflected_reinserted_inner_kernel_mass_squeeze (R := R) (z := z) (T := T) γ α₁ α₂ α₃ hR hT hsep hR1 (norm_pos_iff.mpr hz0)) (by
      grind [ENNReal.ofReal_lt_top])
  rw [hbase] at hs
  have he := reflected_copied_separatedMoment_source        hX hc γ hγ hγ₂ hM α₁ hN α₂ hi α₃ heq hr hz hcont hfin η p
  simp_rw [add_comm] at he
  grind

omit hR hT hsep

/-- Reinsertion written in terms of the two path halves, without a continuity condition at
zero; this makes it a measurable observable on the whole stopped-past carrier. -/
def reflectedPastPlaneWeight (γ : ℝ) (p : BrownianPath × BrownianPath) (x : ℂ) : ℝ :=
  if ‖x‖ = 0 then 0 else Real.exp (γ*(if 0 ≤ -Real.log ‖x‖ then p.1 (Real.toNNReal (-Real.log ‖x‖))
    else p.2 (Real.toNNReal (Real.log ‖x‖)))-γ*Q γ*|Real.log ‖x‖|)

def reflectedPastOuterMassCode (γ α₁ α₂ α₃ r : ℝ) (z : ℂ)
    (p : (BrownianPath × BrownianPath) × Measure ℂ) : ℝ≥0∞ :=
  reflectedPuncturedMassCode (fun q : (BrownianPath × BrownianPath) × ℂ =>
    (reflected_outerRegion r).indicator (fun x => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)*
      ENNReal.ofReal (reflectedPastPlaneWeight γ q.1 x)) q.2) p

/-- On the retained exterior, stopping the inward path at the restart leaves its mass
unchanged, including the complete exterior half of the radial path. -/
theorem reflected_pastOuterMassCode_eq {r : ℝ} (hr : 0 < r) (hT : Real.exp (-T) ≤ r) (hfin : ∀ K, IsCompact K → K ⊆ ({0})ᶜ → μ K < ⊤) :
    reflectedPastOuterMassCode γ α₁ α₂ α₃ r z
      ((stopBrownianPath (radialPositiveHalf a) T,radialNegativeHalf a),μ) =
      ∫⁻ x in reflected_outerRegion r, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)*
        ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂μ := by
  have hU : MeasurableSet (reflected_outerRegion r) :=
    (measurableSet_lt measurable_const measurable_norm).inter (by measurability)
  have hU0 : reflected_outerRegion r ⊆ ({0})ᶜ := by
    intro x hx
    have hn  := hr.trans hx.1
    simp_all
  rw [reflectedPastOuterMassCode,reflected_puncturedMassCode_eq hfin]
  dsimp
  rw [setLIntegral_indicator hU,inter_eq_left.mpr hU0]
  apply setLIntegral_congr_fun hU
  intro x hx
  have hl := Real.log_le_log (by positivity) (hT.trans hx.1.le)
  rw [Real.log_exp] at hl
  beta_reduce
  rw [show reflectedPastPlaneWeight γ _ x = reflected_global_reinsertionWeight γ a x by
      have hx : -Real.log _ ≤ (T : ℝ) := (by linarith)
      by_cases hx0 : ‖x‖ = 0
      · simp_all
      rw [reflectedPastPlaneWeight,reflected_global_reinsertionWeight,ite_eq_right hx0,ite_eq_right hx0]
      congr 3
      by_cases hl : 0 ≤ -Real.log ‖x‖
      · rw [ite_eq_left hl]
        change a (min (Real.toNNReal (-Real.log ‖x‖)) T : ℝ) = a _
        simp_all
      · rw [ite_eq_right hl]
        have hh : 0 ≤ Real.log _ := (le_of_lt (by linarith))
        change a (-(Real.toNNReal (Real.log ‖x‖) : ℝ)) = a _
        rw [Real.coe_toNNReal _ hh]]

theorem reflected_translated_polar_aemeasurable [IsProbabilityMeasure P] {D : Ω → BrownianPath} (hD : AEMeasurable D P) {Z : Ω → Measure ℝ} (hZ : AEMeasurable Z P) (hfin : ∀ᵐ ω ∂P, ∀ a b , Z ω (Icc a b) < ⊤) {ν : ℝ} (T : ℝ) : AEMeasurable (fun ω  => ∫⁻ t,
      (if 0 < t then ENNReal.ofReal (Real.exp (γ*(D ω.1 (Real.toNNReal t)-ν*t))) else 0)
        ∂(Z ω.2).map (fun s => s-T)) (P.prod P) := by
  let W := fun ω => locallyFiniteTranslation (-T,Z ω)
  have hW : AEMeasurable W P := measurable_locallyFiniteTranslation.comp_aemeasurable
    (aemeasurable_const.prodMk hZ)
  have he : W =ᵐ[P]  fun ω => (Z ω).map fun s => s-T  := by
    filter_upwards [hfin] with ω hω
    simpa only [sub_eq_add_neg] using locallyFiniteTranslation_eq_map _ _
      fun n => hω ..
  have hWf : ∀ᵐ ω ∂P, ∀ a b : ℝ, W ω (Icc a b) < ⊤ := by
    filter_upwards [he,hfin] with ω hω hf a b
    rw [hω,Measure.map_apply (by fun_prop) measurableSet_Icc]
    simp_all
  have hc := (reflected_measurable_inwardPolarMassCode γ ν).comp_aemeasurable
    ((hD.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving).prodMk
      (hW.comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving))
  apply hc.congr
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae he,
    measurePreserving_snd.quasiMeasurePreserving.ae hWf] with ω heω hfω
  grind [reflected_inwardPolarMassCode_eq]

include hN hX hc hγ hγ₂ hM hi heq hα₁ hL hData hQν

include hr hz hz0 in
theorem reflected_source_copied_radial_joint_law (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2)) (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2)) (hfin : ∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤) {h : ℝ} (hcoord : T = -Real.log ‖z‖+h) (hT : Real.exp (-T) ≤ ‖z‖^(1-ξ)) :
    let Y := fun ω => (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ,
      reflected_radial_scale γ (Q γ-α₁) h Xc z ω)
    let F := fun p  => (p.1.1,ENNReal.ofReal p.1.2*p.2)
    (P.prod P).map (fun ω  =>
      (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω.1) z ξ,
        ENNReal.ofReal (‖z‖^(γ^2/2))*(∫⁻ x in {x  | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-T)},
          ENNReal.ofReal (‖x‖^(-(γ*α₁)))*
            ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc ω.1) x) ∂N ω.2))) =
      ((P.map Y).prod (((brownianMaximumReferenceLaw (Q γ-α₁)).prod P).map
        (fun q => ENNReal.ofReal (Real.exp (γ*q.1))*twoSidedReflectionCutMass γ q.1 B
          (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) q.2))).map F := by
  let _  := hX.1
  let A := originRadialPath Xc
  let Z := fun ω => lateralProjectedGMC γ (A ω) (M ω)
  let D := fun ω => brownianShiftPath T (radialPositiveHalf (A ω))
  let Y := fun ω => (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ,
    reflected_radial_scale γ (Q γ-α₁) h Xc z ω)
  let I := fun ω : Ω × Ω => ∫⁻ t,
     if 0 < t then ENNReal.ofReal (Real.exp (γ*(D ω.1 (Real.toNNReal t)-(Q γ-α₁)*t))) else 0 
      ∂(Z ω.2).map fun s => s-(T : ℝ)
  let F := fun p : (ℝ≥0∞ × ℝ) × ℝ≥0∞ => (p.1.1,ENNReal.ofReal p.1.2*p.2)
  have hF : Measurable F := (measurable_fst.comp measurable_fst).prodMk
    (by fun_prop)
  have hA := originRadialPath_aemeasurable (P := P) (X := X) (Xc := Xc) hc hcont
  have hD : AEMeasurable D P :=
    (continuous_brownianShiftPath.measurable.comp
      (measurable_const.prodMk continuous_radialPositiveHalf.measurable)).comp_aemeasurable hA
  have hI : AEMeasurable I _ := reflected_translated_polar_aemeasurable (P := P) (D := D) (Z := Z) γ hD hL.2.2.2.1 hL.2.2.2.2.1 T
  have ho := (reflected_outerMass_measure_measurable γ α₁ α₂ α₃ z ξ).comp_aemeasurable
    (equatorGFF_GMC_aemeasurable (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ₂ hM)
  have ht := (hc.2.1 0 (-Real.log ‖z‖+h)).aemeasurable
  have hb : AEMeasurable (reflected_radial_scale γ (Q γ-α₁) h Xc z) P :=
    ((ht.const_mul γ).sub aemeasurable_const).sub aemeasurable_const |>.exp
  have hpack := ((ho.prodMk hb).comp_quasiMeasurePreserving
    measurePreserving_fst.quasiMeasurePreserving).prodMk hI
  change AEMeasurable (fun ω : _ => (Y ω.1,I ω)) _ at hpack
  have he : ∀ᵐ ω  ∂P.prod P, ENNReal.ofReal (‖z‖^(γ^2/2))*(∫⁻ x in {x  | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-(T : ℝ))}, ENNReal.ofReal (‖x‖^(-(γ*α₁)))* ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc ω.1) x) ∂N ω.2) = ENNReal.ofReal (reflected_radial_scale γ (Q γ-α₁) h Xc z ω.1)* ∫⁻ u, (if 0 < u then ENNReal.ofReal (Real.exp (γ*(brownianShiftPath T (radialPositiveHalf (originRadialPath Xc ω.1)) (Real.toNNReal u)- (Q γ-α₁)*u))) else 0) ∂(lateralProjectedGMC γ (originRadialPath Xc ω.2) (M ω.2)).map (fun s => s-(T : ℝ)) := by
      have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (originRadialPath_eval_ae hcont),
        measurePreserving_snd.quasiMeasurePreserving.ae
          (show ∀ᵐ ω ∂P, ∀ a : TwoSidedPath, ∀ T : ℝ≥0, (∫⁻ x in {x  | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-(T : ℝ))}, ENNReal.ofReal (‖x‖ ^ (-(γ * α₁))) * ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂N ω) = ENNReal.ofReal (Real.exp (γ * (a T - (Q γ - α₁) * T))) * ∫⁻ u, (if 0 < u then ENNReal.ofReal (Real.exp (γ * (brownianShiftPath T (radialPositiveHalf a) (Real.toNNReal u) - (Q γ - α₁) * u))) else 0) ∂(lateralProjectedGMC γ ((originRadialPath Xc) ω) (M ω)).map (fun s => s - (T : ℝ)) by
          filter_upwards [reflected_removed_carrier_projection (P := P) (A := originRadialPath Xc) (M := M) (N := N) γ heq] with ω hω a T
          rw [show (∫⁻ x in {x  | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-(T : ℝ))}, ENNReal.ofReal (‖x‖ ^ (-(γ * α₁))) * ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂((N ω) : Measure ℂ)) = ∫⁻ s in Set.Ioi (T : ℝ), ENNReal.ofReal (Real.exp (γ * (a s - (Q γ - α₁) * s))) ∂((N ω) : Measure ℂ).map (fun x => -Real.log ‖x‖) by
              have hW : Measurable  fun x => ENNReal.ofReal (reflected_global_reinsertionWeight γ a x)  :=
                ((reflected_global_reinsertionWeight_measurable γ).comp
                  (measurable_const.prodMk measurable_id)).ennreal_ofReal
              have hi := reflected_inner_radial_polar (γ := γ) a T α₁ (((N ω) : Measure ℂ).withDensity fun x => ENNReal.ofReal (reflected_global_reinsertionWeight γ a x))
              rw [reflected_reinserted_lateral_projection (N := ((N ω) : Measure ℂ)) a γ hω.1] at hi
              have hf : Measurable  fun x : ℂ => ENNReal.ofReal (‖x‖ ^ (-(γ * α₁)))  := by fun_prop
              have hU : MeasurableSet {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-(T : ℝ))} :=
                (measurableSet_lt measurable_const measurable_norm).inter
                  (measurableSet_lt measurable_norm measurable_const)
              grind [setLIntegral_withDensity_eq_setLIntegral_mul, Pi.mul_apply], hω.2]
          apply reflected_inner_polar_restart <;> assumption)] with ω hev hi
      rw [hi (originRadialPath Xc ω.1) T,← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
      have hs : ‖z‖^(γ^2/2)*Real.exp (γ*(originRadialPath Xc ω.1 T-(Q γ-α₁)*(T : ℝ))) =
          reflected_radial_scale γ (Q γ-α₁) h Xc z ω.1 := by
        rw [hev (T : ℝ),Real.rpow_def_of_pos hn,← Real.exp_add]
        unfold reflected_radial_scale
        grind
      grind
  have hp : (fun ω  =>
      (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω.1) z ξ,
        ENNReal.ofReal (‖z‖^(γ^2/2))* ∫⁻ x in {x  | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-T)},
          ENNReal.ofReal (‖x‖^(-(γ*α₁)))*
            ENNReal.ofReal (reflected_global_reinsertionWeight γ (A ω.1) x) ∂N ω.2 )) =ᵐ[P.prod P]
      F ∘  fun ω : Ω × Ω => (Y ω.1,I ω)  := by
    filter_upwards [he] with ω hω
    grind
  rw [Measure.map_congr hp,← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hpack]
  exact congrArg _ (by
      let A := originRadialPath Xc
      let Z := fun ω => lateralProjectedGMC γ (A ω) (M ω)
      have hA := originRadialPath_aemeasurable (P := P) (X := X) (Xc := Xc) hc hcont
      have hs : Measurable (fun a : TwoSidedPath => brownianShiftPath T (radialPositiveHalf a)) :=
        continuous_brownianShiftPath.measurable.comp (measurable_const.prodMk continuous_radialPositiveHalf.measurable)
      have hB₀ := (originRadialPath_isBrownian (P := P) (X := X) (Xc := Xc) hX hc hcont).1
      have hh := reflected_copied_translated_williams_joint_law (P := P) (D := fun ω => brownianShiftPath T (radialPositiveHalf (A ω))) (γ := γ) (Z := Z) (Qν := Qν) (hs.comp_aemeasurable hA) (Q γ-α₁) (by
          fun_prop) (by
          rw [reflected_restarted_radial_path_law (P := P) (A := A) hA hB₀ T]
          apply radialPositiveHalf_map_isBrownian <;> assumption) hL ((lateralProjectedGMC_indep (P := P) (X := X) (Xc := Xc) (M := M) hX hc γ hm hcont hγ hγ₂ hM).comp₀ hA
                                                                                     hL.2.2.2.1 hs.aemeasurable measurable_id.aemeasurable) (show IndepFun (fun ω => brownianShiftPath T (radialPositiveHalf (originRadialPath Xc ω))) (fun ω => (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ, reflected_radial_scale γ ((Q γ - α₁) : ℝ) h Xc z ω)) P by
          let A := originRadialPath Xc
          exact ((reflected_radial_future_indep_full_past_lateral (P := P) (A := A) (N := N) (by fun_prop) (by grind) (originRadialPath_halves_indep (P := P) (X := X) (Xc := Xc) hX hc hcont) hN.aemeasurable hi T).comp measurable_id ((show Measurable (reflectedPastOuterMassCode γ α₁ α₂ α₃ (‖z‖^(1-ξ)) z) by
              apply reflected_puncturedMassCode_measurable
              have hU : MeasurableSet (reflected_outerRegion (‖z‖^(1-ξ))) :=
                (measurableSet_lt measurable_const measurable_norm).inter (by measurability)
              have hF := ((gammaHalfKernel_measurable γ z α₁ α₂ α₃).comp measurable_snd).ennreal_ofReal.mul
                (show Measurable (fun p : (BrownianPath × BrownianPath) × ℂ => reflectedPastPlaneWeight γ p.1 p.2) by
                  classical
                  have hl : Measurable (fun p : (BrownianPath × BrownianPath) × ℂ => Real.log ‖p.2‖) :=
                    Real.measurable_log.comp (measurable_norm.comp measurable_snd)
                  have hp := continuous_eval.measurable.comp
                    (measurable_fst.fst.prodMk (continuous_real_toNNReal.measurable.comp hl.neg))
                  have hn := continuous_eval.measurable.comp
                    (measurable_fst.snd.prodMk (continuous_real_toNNReal.measurable.comp hl))
                  have he : Measurable (fun p : (BrownianPath × BrownianPath) × ℂ =>
                      if 0 ≤ -Real.log ‖p.2‖ then p.1.1 (Real.toNNReal (-Real.log ‖p.2‖))
                      else p.1.2 (Real.toNNReal (Real.log ‖p.2‖))) := Measurable.ite (measurableSet_le (measurable_const (a := (0 : ℝ))) hl.neg) hp hn
                  exact Measurable.ite (measurableSet_eq_fun (measurable_norm.comp measurable_snd) measurable_const)
                    measurable_const ((he.const_mul γ).sub
                      ((continuous_abs.measurable.comp hl).const_mul (γ*Q γ))).exp).ennreal_ofReal
              exact Measurable.ite (hU.preimage measurable_snd) hF measurable_const).prodMk
                              ((((ContinuousMap.measurable_eval T).comp measurable_fst.fst).const_mul γ).sub_const
                                (γ*((Q γ - α₁) : ℝ)*T) |>.sub_const (γ^2/2* -Real.log ‖z‖ ) |>.exp))).congr (ae_of_all P fun _ => rfl) (by
              filter_upwards [ (show ∀ᵐ ω ∂P, reflectedPastOuterMassCode γ α₁ α₂ α₃ (‖z‖^(1-ξ)) z ((stopBrownianPath (radialPositiveHalf (A ω)) T,radialNegativeHalf (A ω)),N ω) = gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ by
                  let U := reflected_outerRegion (‖z‖^(1-ξ))
                  let F := fun x : ℂ => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)
                  have hU : MeasurableSet U := (measurableSet_lt measurable_const measurable_norm).inter
                    (measurableSet_insert.mpr (measurableSet_singleton _) : MeasurableSet _).compl
                  have hU0 : U ⊆ ({0} : Set ℂ)ᶜ := by
                    intro x hx
                    have hn := hr.trans hx.1
                    simp_all
                  have hF : Measurable F := (gammaHalfKernel_measurable γ z α₁ α₂ α₃).ennreal_ofReal
                  filter_upwards [heq,reflected_source_outerMass_eq_comparison_region (P := P) (X := X) (γ := γ) (M := M) (ξ := ξ) (z := z) hX hγ hγ₂ hM α₁ α₂ α₃ hz] with ω hω ho
                  rw [reflected_pastOuterMassCode_eq (z := z) (T := T) γ α₁ α₂ α₃ hr hT (hfin ω)]
                  have hW : Measurable  fun x : ℂ => ENNReal.ofReal (reflected_global_reinsertionWeight γ (A ω) x)  :=
                    ((reflected_global_reinsertionWeight_measurable γ).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
                  rw [ho]
                  change  ∫⁻ x in U, F x*ENNReal.ofReal _ ∂N ω  =
                    ∫⁻ x in U, F x ∂_
                  rw [funext fun _ => mul_comm _ _]
                  have hw := setLIntegral_withDensity_eq_setLIntegral_mul (N ω) hW hF hU
                  simp at hw
                  rw [← hw, hω,reflected_global_reinsertion_measure,Measure.restrict_restrict hU,Set.inter_eq_left.mpr hU0]) ,originRadialPath_eval_ae hcont] with ω hω hev
              apply Prod.ext hω
              change Real.exp (γ* stopBrownianPath _ T T -_-_) = _
              rw [show stopBrownianPath _ T T = A ω T by
                  change A ω (min (T : ℝ) (T : ℝ)) = A ω _
                  simp]
              dsimp only [reflected_radial_scale]
              grind)).symm (sub_pos.mpr hα₁) hQν T
      grind [williams_source_input_law])

include hp hcont hα₂ hα₃

theorem reflected_source_williams_kernel_squeeze (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2)) (hfin : ∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤) {h : ℝ} (hξ : 0 < ξ) (hξ1 : ξ < 1) (hh : 0 < h) :
    let W := fun z  => ∫ v ,
      ((gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
        reflected_radial_scale γ (Q γ-α₁) h Xc z v.1*Real.exp (γ*v.2.1)*
          (twoSidedReflectionCutMass γ v.2.1 B
            (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) v.2.2).toReal)^(-p)-
        (gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal^(-p)
      ∂P.prod ((brownianMaximumReferenceLaw (Q γ-α₁)).prod P)
    let E := fun z  => gammaHalfMoment P M γ α₁ α₂ α₃ p z-
      (reflected_copied_separatedMoment P Xc N γ α₁ α₂ α₃ z
        (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ)) p).toReal
    ∀ᶠ z  in 𝓝[≠] 0,
      max 1 ((1+Real.exp (-h))^(γ^2/2)*(1-Real.exp (-h)*‖z‖)⁻¹^|γ*α₂|)*W z+E z ≤
        gammaHalfMoment P M γ α₁ α₂ α₃ p z-gammaHalfOuterMoment P M γ α₁ α₂ α₃ p z ξ ∧
      gammaHalfMoment P M γ α₁ α₂ α₃ p z-gammaHalfOuterMoment P M γ α₁ α₂ α₃ p z ξ ≤
        min 1 ((1-Real.exp (-h))^(γ^2/2)*(1-Real.exp (-h)*‖z‖)⁻¹^(-|γ*α₂|))*W z+E z := by
  let R := Real.exp (-h)
  have hR : 0 < R := Real.exp_pos _
  have hR1  := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  filter_upwards [reflected_outer_cutoff_geometry   hξ hξ1 zero_lt_one,self_mem_nhdsWithin]
    with z hz hz0
  have hn  := norm_pos_iff.mpr hz0
  have hzr : ‖z‖ < ‖z‖^(1-ξ) := by linarith
  have hzn  := hzr.trans_le hz.2.2.2.2.le
  have hz1 : z ≠ 1 := by intro he; simp [he] at hzn
  let T := Real.toNNReal (-Real.log ‖z‖+h)
  have hcoord  := Real.coe_toNNReal _
    (add_nonneg (neg_nonneg.mpr (Real.log_nonpos hn.le hzn.le)) hh.le)
  have hη : Real.exp (-T) = R*‖z‖ := by
    grind [neg_add, Real.exp_add, Real.exp_log]
  have hη1 : Real.exp (-T) < 1 := by
    nlinarith
  have hTr : Real.exp (-T) ≤ ‖z‖^(1-ξ) := by
    nlinarith
  have hk := reflected_source_copied_kernel_inverse_squeeze          (T := T) hX hc hcont γ hγ hγ₂ hM α₁ hN α₂ hi α₃ heq hα₁ hp hα₂ hR.le hz0 hα₃ hz.1 hη1 hzr hη.le hfin hz1 hzn.le hz.2.2.2.2.le hR1
  have hw : (∫⁻ ω , (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω.1) z ξ+ ENNReal.ofReal (‖z‖^(γ^2/2))*(∫⁻ x in {x  | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-(T : ℝ))}, ENNReal.ofReal (‖x‖^(-(γ*α₁)))* ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc ω.1) x) ∂N ω.2))^(-p) ∂P.prod P).toReal- (∫⁻ ω, gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ^(-p) ∂P).toReal = ∫ v , ((gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+ reflected_radial_scale γ (Q γ-α₁) h Xc z v.1*Real.exp (γ*v.2.1)* (twoSidedReflectionCutMass γ v.2.1 B (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) v.2.2).toReal)^(-p)- (gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal^(-p) ∂P.prod ((brownianMaximumReferenceLaw (Q γ-α₁)).prod P) := by
      let _ : IsProbabilityMeasure P := hX.1
      let ν := Q γ-α₁
      let _ : IsProbabilityMeasure (brownianMaximumReferenceLaw ν) :=
        isProbabilityMeasure_brownianMaximumReferenceLaw (sub_pos.mpr hα₁)
      let μ := (brownianMaximumReferenceLaw ν).prod P
      let A := fun ω => gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ
      let b := reflected_radial_scale γ ν h Xc z
      let Z := fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)
      let J := fun v : ℝ × Ω => ENNReal.ofReal (Real.exp (γ*v.1))*twoSidedReflectionCutMass γ v.1 B Z v.2
      obtain ⟨C,_,hC⟩ := reflected_outerMass_inverse_moment_uniform    (M := M) hX hγ hγ₂ hM p hp.le α₁ α₂ α₃
      rw [show (∫⁻ ω , (gammaHalfOuterMass γ α₁ α₂ α₃ _ z ξ+ ENNReal.ofReal _*(∫⁻ x in {x  | 0 < ‖x‖ ∧ ‖x‖ < Real.exp _}, ENNReal.ofReal _* ENNReal.ofReal _ ∂N ω.2))^(-p) ∂P.prod P) = ∫⁻ v , (gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ+ ENNReal.ofReal (reflected_radial_scale γ (Q γ-α₁) h Xc z v.1)* (ENNReal.ofReal (Real.exp (γ*v.2.1))*twoSidedReflectionCutMass γ v.2.1 B (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) v.2.2))^(-p) ∂P.prod ((brownianMaximumReferenceLaw (Q γ-α₁)).prod P) by
          let _  := hX.1
          let ν := Q γ-α₁
          let μ := (brownianMaximumReferenceLaw ν).prod P
          let _  :=
            isProbabilityMeasure_brownianMaximumReferenceLaw (sub_pos.mpr hα₁)
          let Y := fun ω => (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ,
            reflected_radial_scale γ ν h Xc z ω)
          let Z := fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)
          let J := fun v : ℝ × Ω => ENNReal.ofReal (Real.exp (γ*v.1))*twoSidedReflectionCutMass γ v.1 B Z v.2
          let F := fun q : (ℝ≥0∞ × ℝ) × ℝ≥0∞ => (q.1.1,ENNReal.ofReal q.1.2*q.2)
          have hF : Measurable F := (measurable_fst.comp measurable_fst).prodMk
            (by fun_prop)
          have ho : AEMeasurable (fun ω => gammaHalfOuterMass γ α₁ α₂ α₃ _ z ξ) P :=
            (reflected_outerMass_measure_measurable γ α₁ α₂ α₃ z ξ).comp_aemeasurable
              (equatorGFF_GMC_aemeasurable (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ₂ hM)
          have hb : AEMeasurable (reflected_radial_scale γ ν h Xc z) P :=
            (((hc.2.1 0 _).aemeasurable.const_mul γ).sub aemeasurable_const).sub aemeasurable_const |>.exp
          have hY  := ho.prodMk hb
          have hJ : AEMeasurable J μ :=
            (((measurable_fst.const_mul γ).exp.ennreal_ofReal).aemeasurable).mul (actual_cut_mass_joint_aemeasurable (P := P) (B := B) (Z := Z) γ (conditionedPair_aemeasurable (P := P) (B := B) (ν := ν) hData.1) hL.2.2.2.1 hL.2.2.2.2.1)
          have hpack : AEMeasurable (fun v : Ω × _ => (Y v.1,J v.2)) _ :=
            (hY.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving).prodMk
              (hJ.comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving)
          have hlaw := reflected_source_copied_radial_joint_law (P := P) (X := X) (Xc := Xc) (M := M) (N := N) (ξ := ξ) (h := h) (B := B) (Qν := Qν) (z := z) (T := T) hX hc γ hγ hγ₂ hM α₁ hN α₂ hi α₃ heq hα₁ hL hData hz0 hQν hz.1 hzr hm hcont hfin hcoord hTr
          change _ = ((P.map Y).prod _).map F at hlaw
          rw [← show (P.prod μ).map _ = (P.map Y).prod _ by
              have hf : ∀ᵐ ω  ∂P.prod μ, _ :=
                measurePreserving_fst.quasiMeasurePreserving.ae hY.ae_eq_mk
              have hg : ∀ᵐ ω  ∂P.prod μ, _ :=
                measurePreserving_snd.quasiMeasurePreserving.ae hJ.ae_eq_mk
              have he : (fun ω  => (Y ω.1,J ω.2)) =ᵐ[P.prod μ]
                  Prod.map (hY.mk Y) (hJ.mk J) := by
                filter_upwards [hf,hg] with ω hω hω'
                grind
              rw [Measure.map_congr he,← Measure.map_prod_map P μ hY.measurable_mk hJ.measurable_mk,
                ← Measure.map_congr hY.ae_eq_mk,← Measure.map_congr hJ.ae_eq_mk],AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hpack] at hlaw
          let U := {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-(T : ℝ))}
          have hK : Measurable (fun x : ℂ => ENNReal.ofReal (‖x‖^(-(γ*α₁)))) := by fun_prop
          have hactual := (ho.comp_quasiMeasurePreserving
            (measurePreserving_fst (μ := P) (ν := P)).quasiMeasurePreserving).prodMk
            ((measurable_const : Measurable fun _ : Ω × Ω => ENNReal.ofReal (‖z‖^(γ^2/2))).aemeasurable.mul (reflected_copied_region_mass_aemeasurable (P := P) (N := N) (U := U) γ hN hfin ((measurableSet_lt measurable_const measurable_norm).inter
                                                                                                                                      (measurableSet_lt measurable_norm measurable_const)) (by
                                                                                                      intro x hx
                                                                                                      exact norm_pos_iff.mp hx.1) hK (originRadialPath_aemeasurable (P := P) (X := X) (Xc := Xc) hc hcont)))
          dsimp at hactual
          have hG : Measurable (fun v : ℝ≥0∞ × ℝ≥0∞ => (v.1+v.2)^(-p)) := by fun_prop
          have hiLeft := lintegral_map' hG.aemeasurable hactual
          have hiRight := lintegral_map' hG.aemeasurable (hF.comp_aemeasurable hpack)
          grind]
      simpa only [J, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_assoc] using (reflected_product_inverse_increment_expectation (P := P) (R := μ) (A := A) (b := b) (T := J) (p := p) ((reflected_outerMass_measure_measurable γ α₁ α₂ α₃ z ξ).comp_aemeasurable
                                                                                        (equatorGFF_GMC_aemeasurable (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ₂ hM)) ((((hc.2.1 0 _).aemeasurable.const_mul γ).sub aemeasurable_const).sub aemeasurable_const |>.exp) ((((measurable_fst.const_mul γ).exp.ennreal_ofReal).aemeasurable).mul (actual_cut_mass_joint_aemeasurable (P := P) (B := B) (Z := Z) γ (conditionedPair_aemeasurable (P := P) (B := B) (ν := ν) hData.1) hL.2.2.2.1 hL.2.2.2.2.1)) ((reflected_source_outerMass_positive_finite_ae (P := P) (X := X) (γ := γ) (M := M) hX hγ α₁ hM α₂ α₃ hα₂ z hα₃ hγ₂ ξ hα₁ hz0 hz1 hzn.le hz.2.2.2.2.le).mono fun _ hω => hω.2.ne) (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) (by
                   filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae
                     (reflected_reflection_mass_positive_finite_ae (P := P) (α := α₁) (B := B) (Z := Z) γ hγ hγ₂ hα₁ hData)] with v hv
                   exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
                     (ne_top_of_le_ne_top hv.2.ne (twoSidedReflectionCutMass_le_mass B Z v.2 γ v.1))) hp.le (lt_of_le_of_lt (hC z ξ hzn.le hz.2.2.2.2.le) ENNReal.ofReal_lt_top)).2.2
  dsimp only at hk
  change (∫⁻ ω , (_+
    _* ∫⁻ x in reflected_innerRegion _,
      _ ∂_ )^_ ∂_).toReal-
      _ = _ at hw
  rw [hw,hη] at hk
  dsimp only [R] at hk
  let C := (reflected_copied_separatedMoment P Xc N γ α₁ α₂ α₃ z
    (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ)) p).toReal
  let O := (∫⁻ ω, gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ^(-p) ∂P).toReal
  let F := gammaHalfMoment P M γ α₁ α₂ α₃ p z
  change _+(F-C) ≤ F-O ∧
    F-O ≤ _+(F-C)
  grind

end DOZZ.Proofs
