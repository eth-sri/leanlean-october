module

public import DOZZ.Brownian.Barrier.FirstPassage
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.FourPoint.FourPointSExp
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace Topology
open scoped NNReal ENNReal

namespace DOZZ.Proofs

variable {Ω : Type*} (p : BrownianPath) (ν : ℝ) [MeasurableSpace Ω] {t x y a : ℝ} {P : Measure Ω}
  (s : ℝ≥0) {b : ℝ} (c : ℝ) {B : ℝ≥0 → Ω → ℝ} {β : ℝ} (T : ℝ≥0) (ha : 0 < a) (hb : 0 < b)
  (r : ℝ≥0) (hβ : 0 < β) (ht : 0 < t) (hsr : s ≤ r) (hx : 0 < x) (hB : IsBrownianReal B P)
  (hy : 0 < y) (hT : T ≠ 0) (A : Set Ω) (hab : a ≤ b)

/-- Countably many dense evaluations detect almost-everywhere measurability of continuous paths. -/
theorem aemeasurable_brownianPath_of_eval {X : Ω → BrownianPath} (hX : ∀ t, AEMeasurable (fun ω => X ω t) P) : AEMeasurable X P := by
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense  ℝ≥0 
  let _ := hDc.to_subtype
  let E : BrownianPath →  D → ℝ  := fun p t => p t.1
  have hmE : Measurable E := Measurable.of_eval  fun t => ContinuousMap.measurable_eval t.1 
  have hinj : Function.Injective E := by
    intro p q hpq
    apply ContinuousMap.ext
    have he : (fun t  => p t) =  fun t  => q t  :=
      hDd.denseRange_val.equalizer p.continuous q.continuous hpq
    grind
  have hE := hmE.measurableEmbedding hinj
  apply hE.aemeasurable_comp_iff.mp
  exact AEMeasurable.of_eval fun t => hX t.1

/-- Pack a sample path into `BrownianPath`, using the zero path off the continuous samples. -/
def brownianContinuousPath {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (ω : Ω) : BrownianPath := ContinuousMap.mkD (fun t => B t ω) 0

include hB

/-- The packed continuous path agrees at every time on one common almost-everywhere event. -/
theorem brownianContinuousPath_eval_ae :
    ∀ᵐ ω ∂P, ∀ t, brownianContinuousPath B ω t = B t ω := by
  filter_upwards [hB.cont] with ω hω t
  exact ContinuousMap.mkD_apply_of_continuous hω

/-- No pointwise measurability premise is needed to push an arbitrary Brownian motion onto paths. -/
theorem aemeasurable_brownianContinuousPath :
    AEMeasurable (brownianContinuousPath B) P := by
  apply aemeasurable_brownianPath_of_eval
  intro t
  exact (hB.hasLaw_eval t).aemeasurable.congr
    ((brownianContinuousPath_eval_ae hB).mono fun ω hω => (hω t).symm)

/-- The actual continuous-path pushforward of an arbitrary Brownian motion is Brownian. -/
theorem brownianContinuousPath_isBrownian :
    IsBrownianReal (fun t p => p t) (P.map (brownianContinuousPath B)) := by
  refine ⟨⟨?_⟩,ae_of_all _ fun p => p.continuous⟩
  intro I
  have he : (fun ω => I.restrict fun t => brownianContinuousPath B ω t) =ᵐ[P]
       fun ω => I.restrict fun t => B t ω  := by
    filter_upwards [brownianContinuousPath_eval_ae hB] with ω hω
    grind
  exact ⟨((Finset.measurable_restrict I).comp
    (Measurable.of_eval ContinuousMap.measurable_eval)).aemeasurable,(AEMeasurable.map_map_of_aemeasurable  ((Finset.measurable_restrict I).comp
                                                                                                               (Measurable.of_eval ContinuousMap.measurable_eval)).aemeasurable (aemeasurable_brownianContinuousPath hB)).trans ((Measure.map_congr he).trans (hB.hasLaw I).map_eq)⟩

include hβ hT in
/-- The running-maximum reflection principle on an arbitrary sample space. -/
theorem brownian_runningMaximum_reflection :
    P {ω | ∃ u ≤ T, β ≤ B u ω} = 2*P {ω | β < B T ω} := by
  let X := brownianContinuousPath B
  have hm  := aemeasurable_brownianContinuousPath hB
  rw [show P _ = (P.map X) _ by
      rw [Measure.map_apply_of_aemeasurable hm
        ((brownianRawFiltration ..).le T _
          (measurableSet_brownianPath_crossing β T))]
      apply measure_congr
      filter_upwards [brownianContinuousPath_eval_ae hB] with ω hω
      grind,brownianPath_runningMaximum_reflection β T hβ hT (brownianContinuousPath_isBrownian hB),show (P.map X) _ = P {ω | β < B T ω} by
      rw [Measure.map_apply_of_aemeasurable hm
        (measurableSet_lt measurable_const (ContinuousMap.measurable_eval T))]
      apply measure_congr
      filter_upwards [brownianContinuousPath_eval_ae hB] with ω hω
      grind]

omit hB

/-- Positive reciprocal offsets exhaust a strict real inequality. -/
theorem lt_iff_exists_reciprocal_offset :
    a < b ↔ ∃ n : ℕ, a+1/(n+1) ≤ b := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
    grind
  · rintro ⟨n,hn⟩
    have hp : 0 < 1/((n : ℝ)+1) := by positivity
    linarith

include hβ hT

/-- The strict crossing version of the continuous-path running-maximum reflection principle. -/
theorem brownianPath_strict_runningMaximum_reflection {P : Measure BrownianPath} (hB : IsBrownianReal (fun t p => p t) P) :
    P {p | ∃ u ≤ T, β < p u} = 2*P {p | β < p T} := by
  let b (n : ℕ) := β+1/(n+1)
  have hb : Antitone b := antitone_const.add (by
      intro n m hnm
      apply one_div_le_one_div_of_le
      · positivity
      gcongr)
  have ht : Monotone  fun n  => {p : BrownianPath | _ < p T}  := fun n m hnm p h => (hb hnm).trans_lt h
  rw [show {p : BrownianPath | ∃ u ≤ T, β < p u} =
      ⋃ n, {p | ∃ u ≤ T, b n ≤ p u} by
      ext p
      simp
      constructor
      · rintro ⟨u,hu,hβu⟩
        obtain ⟨n,hn⟩ := (lt_iff_exists_reciprocal_offset (a := β)).mp hβu
        grind
      · rintro ⟨n,u,hu,hn⟩
        exact ⟨u,hu,(lt_iff_exists_reciprocal_offset ).mpr ⟨n,hn⟩⟩,(show Monotone _ by
      intro n m hnm p
      rintro ⟨u,hu,h⟩
      exact ⟨u,hu,(hb hnm).trans h⟩).measure_iUnion,show {p : BrownianPath | β < p T} = ⋃ n, {p | b n < p T} by
      ext p
      simp
      constructor
      · intro h
        obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
        grind
      · rintro ⟨n,hn⟩
        have hp : 0 < 1/((n : ℝ)+1) := by positivity
        linarith,ht.measure_iUnion,ENNReal.mul_iSup]
  apply iSup_congr
  intro n
  exact brownianPath_runningMaximum_reflection _ T (by positivity) hT hB

/-- The barrier probability equals the probability that the terminal normal lies in a symmetric interval. -/
theorem brownianPath_barrier_probability_interval {P : Measure BrownianPath} (hB : IsBrownianReal (fun t p => p t) P) :
    P {p | ∀ u , u ≤ T → p u ≤ β} = P {p | p T ∈ Icc (-β) β} := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  rw [show {p : BrownianPath | p T ∈ Icc _ β} =
      ({p | p T < -β} ∪ {p | β < p T})ᶜ by
      ext p
      simp,measure_compl
    ((measurableSet_lt (ContinuousMap.measurable_eval T) measurable_const).union
      (measurableSet_lt measurable_const (ContinuousMap.measurable_eval T))) (measure_ne_top _ _),
    measure_univ,measure_union (by grind) (measurableSet_lt measurable_const (ContinuousMap.measurable_eval T)),
    show P {p | p T < -β} = P {p | β < p T} by
      have he := Measure.map_apply (μ := P) measurable_neg (measurableSet_lt (ContinuousMap.measurable_eval T) (measurable_const (a := -β)))
      rw [brownianPath_neg_map hB] at he
      simp_all,← two_mul]
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  rw [show {p : BrownianPath | ∀ u : ℝ≥0, u ≤ T → p u ≤ β} =
      {p : BrownianPath | ∃ u ≤ T, β < p u}ᶜ by
      ext p
      simp,measure_compl
    ((brownianRawFiltration _ ContinuousMap.measurable_eval).le T _
      (measurableSet_brownianPath_strict_crossing β T)) (by simp),
    measure_univ,brownianPath_strict_runningMaximum_reflection T hβ hT hB]

omit hβ hT

/-- The normalization from the two half-normal integrals equals the coefficient of
`DOZZ.brownian_zeroDrift_barrier_bound`. -/
theorem brownian_gaussian_normalization :
    2*(Real.sqrt (2*Real.pi))⁻¹ = Real.sqrt (2/Real.pi) := by
  grind [Real.sqrt_div, Real.sqrt_mul]

/-- The centered standard Gaussian mass of a symmetric interval is the half-normal integral. -/
theorem gaussianReal_symmetric_interval (ha : 0 ≤ a) :
    gaussianReal 0 1 (Icc (-a) a) =
      ENNReal.ofReal (Real.sqrt (2/Real.pi)*∫ x in Icc 0 a, Real.exp (-x^2/2)) := by
  let f (x : ℝ) := Real.exp (-x^2/2)
  have hf : Continuous f := by fun_prop
  rw [gaussianReal_apply_eq_integral 0 (by positivity), show gaussianPDFReal 0 1 = fun x => (Real.sqrt (2*Real.pi))⁻¹*f x by
      funext x
      simp [gaussianPDFReal, f],integral_const_mul,show  ∫ x in Icc _ a, f x  = 2*∫ x in Icc (0 : ℝ) a, f x by
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith),
        ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ 0)
          (hf.intervalIntegrable 0 a),show  ∫ x in (-a)..0, f x  = ∫ x in (0 : ℝ)..a, f x by simpa only [f,neg_sq,neg_zero] using (intervalIntegral.integral_comp_neg (f := f) (a := (0 : ℝ)) (b := a)).symm,two_mul,
        integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ha]]
  grind [brownian_gaussian_normalization]

include hT

/-- The normal interval probability in the integral normalization of
`DOZZ.brownian_zeroDrift_barrier_bound`. -/
theorem gaussianReal_barrier_integral (hβ : 0 ≤ β) :
    gaussianReal 0 T (Icc (-β) β) =
      ENNReal.ofReal (Real.sqrt (2/Real.pi)*
        ∫ x in Icc 0 (β/Real.sqrt T), Real.exp (-x^2/2)) := by
  rw [show gaussianReal 0 T _ = gaussianReal 0 1 (Icc (-(β/Real.sqrt T)) (β/Real.sqrt T)) by
      have hs  := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT))
      have he := gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt (T : ℝ))
      simp at he
      rw [← he,Measure.map_apply (show Measurable  fun x  => _*x  from measurable_const.mul measurable_id) measurableSet_Icc]
      congr 1
      ext x
      simp [mul_comm .., ← div_le_iff₀ hs, ← le_div_iff₀ hs, neg_div]]
  apply gaussianReal_symmetric_interval <;> positivity

include hβ

/-- The running maximum has no positive atom; the closed and open reflection tails agree. -/
theorem brownianPath_runningMaximum_atom_zero {P : Measure BrownianPath} (hB : IsBrownianReal (fun t p => p t) P) :
    P {p | (⨆ u : Iic T, p u) = β} = 0 := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let M (p : BrownianPath) := ⨆ u : Iic T, p u
  rw [show {p : BrownianPath | M p = β} = {p | β ≤ M p} \ {p | β < M p} by
      ext p
      grind,measure_sdiff (by grind) (measurableSet_lt measurable_const ((measurable_brownianPath_runningMaximum T).mono
                                                                  ((brownianRawFiltration _ ContinuousMap.measurable_eval).le T) le_rfl)).nullMeasurableSet
    (by simp),show P _ = P {p | β < M p} by
      rw [show {p  | β ≤ M p} = {p | ∃ u ≤ T, β ≤ p u} by
          ext p
          constructor
          · intro h
            obtain ⟨u,hu⟩ := brownianPath_runningMaximum_attained p T
            grind
          · rintro ⟨u,hu,h⟩
            exact h.trans (le_ciSup (brownianPath_Iic_bddAbove ..) ⟨u,hu⟩),show {p  | β < M p} = {p | ∃ u ≤ T, β < p u} by
          ext p
          exact brownianPath_runningMaximum_gt_iff ..,brownianPath_runningMaximum_reflection β T hβ hT hB,
        brownianPath_strict_runningMaximum_reflection T hβ hT hB],tsub_self]

omit hT

include ht

/-- Proof of `DOZZ.brownian_zeroDrift_barrier_bound`. -/
theorem brownian_zeroDrift_barrier_bound (hB : ProbabilityTheory.IsBrownianReal B P) :
    P {ω | ∀ u : ℝ≥0, u ≤ t → B u ω ≤ β} =
        ENNReal.ofReal (Real.sqrt (2 / Real.pi) *
          ∫ u in Set.Icc 0 (β / Real.sqrt t), Real.exp (-u ^ 2 / 2)) ∧
      P {ω | ∀ u : ℝ≥0, u ≤ t → B u ω ≤ β} ≤
        ENNReal.ofReal (Real.sqrt (2 / Real.pi) * β / Real.sqrt t) := by
  let T : ℝ≥0 := ⟨t,ht.le⟩
  have hT : T ≠ 0 := by
    intro he
    have ht0 : t = 0 := congrArg (fun x : ℝ≥0 => (x : ℝ)) he
    grind
  have he : P {ω | ∀ u : ℝ≥0, u ≤ t → B u ω ≤ β} =
      ENNReal.ofReal (Real.sqrt (2/Real.pi)*
        ∫ x in Icc (0 : ℝ) (β/Real.sqrt t), Real.exp (-x^2/2)) := by
    rw [show {ω | ∀ u : ℝ≥0, u ≤ t → B .. ≤ β} =
      {ω | ∀ u : ℝ≥0, u ≤ T → B .. ≤ β} by rfl,show P _ = gaussianReal 0 T (Icc (-β) β) by
        rw [show P _ =
            (P.map _) _ by
            rw [Measure.map_apply_of_aemeasurable (aemeasurable_brownianContinuousPath hB)
              ((brownianRawFiltration ..).le T _
                (measurableSet_brownianPath_barrier β T))]
            apply measure_congr
            filter_upwards [brownianContinuousPath_eval_ae hB] with ω hω
            grind,brownianPath_barrier_probability_interval T hβ hT (brownianContinuousPath_isBrownian hB)]
        exact ((brownianContinuousPath_isBrownian hB).hasLaw_eval T).measure_eq measurableSet_Icc]
    exact gaussianReal_barrier_integral T hT hβ.le
  refine ⟨he,?_⟩
  rw [he]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left (by
      have ha : 0 ≤  β / √t  :=  by positivity 
      calc
        _ ≤ ∫ x in Icc (0 : ℝ) ( β / √t  : ℝ), (1 : ℝ) := by
          apply setIntegral_mono_on  (show Continuous _ by fun_prop).integrableOn_Icc  (integrableOn_const (measure_Icc_lt_top   ).ne) measurableSet_Icc
          intro x hx
          rw [Real.exp_le_one_iff]
          nlinarith
        _ = ( β / √t  : ℝ) := by simp [ha]) (Real.sqrt_nonneg _)).trans_eq (by ring)

omit hβ ht

/-- Every linear combination of a Brownian value and a later independent increment has its Gaussian law. -/
theorem brownian_twoTime_linear_hasLaw (hB : IsPreBrownianReal B P) (d : ℝ≥0) :
    HasLaw (fun ω => a*B s ω+b*(B (s+d) ω-B s ω))
      (gaussianReal 0 (NNReal.mk (a^2) (sq_nonneg _)*s+NNReal.mk (b^2) (sq_nonneg _)*d)) P := by
  have hx := gaussianReal_const_mul (hB.hasLaw_eval s) a
  have hy := gaussianReal_const_mul ((hB.shift s).hasLaw_eval d) b
  simp at hx hy
  refine ⟨hx.aemeasurable.add hy.aemeasurable,?_⟩
  simpa only [Pi.add_def, zero_add] using  gaussianReal_add_gaussianReal_of_indepFun (by
                                                exact ((hB.indepFun_shift s).comp (measurable_pi_apply d)
                                                   (measurable_pi_apply (⟨s,le_rfl⟩ : Iic s))).symm.comp
                                                          (by fun_prop) (by fun_prop)) hx hy

/-- A measurable exponential test bounds any event on which its exponent has a lower bound. -/
theorem brownian_exp_event_bound [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Integrable (fun ω => Real.exp (X ω)) P) (hA : ∀ ω ∈ A, c ≤ X ω) :
    P A ≤ ENNReal.ofReal (Real.exp (-c)*(∫ ω, Real.exp (X ω) ∂P)) := by
  calc
    _ ≤ ENNReal.ofReal (P.real {ω | c ≤ X ω}) := (measure_mono hA).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      simpa only [mgf,one_mul,neg_mul] using  measure_ge_le_exp_mul_mgf (μ := P) (X := X) (t := 1) c (by norm_num)
                                  (by simpa using hX)

include hsr

/-- The exponential moment of a weighted value at two ordered times. -/
theorem brownian_weighted_twoTime_exp_integral (hB : IsPreBrownianReal B P) :
     ∫ ω, Real.exp (a*B s ω+b*B r ω) ∂P  =
      Real.exp (((a+b)^2*s+b^2*(r-s))/2) := by
  have he ω : a*B s ω+b*B r ω =
      (a+b)*B s ω+b*(B (s+(r-s)) ω-B s ω) := by
    rw [add_tsub_cancel_of_le hsr]
    ring
  simp_rw [he]
  rw [show  ∫ ω, Real.exp _ ∂P  = Real.exp _ by simpa only [mgf, one_mul, one_pow, mul_one, zero_add, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk] using  mgf_gaussianReal (brownian_twoTime_linear_hasLaw (a := ( a + b  : ℝ)) (b := b) s hB _) 1,NNReal.coe_sub hsr]

/-- Integrability of the weighted two-time exponential. -/
theorem brownian_weighted_twoTime_exp_integrable (hB : IsPreBrownianReal B P) :
    Integrable (fun ω => Real.exp (a*B s ω+b*B r ω)) P := by
  rw [show (fun ω => Real.exp _) =
       fun ω => Real.exp ((a+b)*B ..+b*(B (s+(r-s)) ω-B ..))  by
      funext ω
      rw [add_tsub_cancel_of_le hsr]
      ring_nf]
  simpa only [one_mul,Function.comp_def] using  (brownian_twoTime_linear_hasLaw   s hB _).integrable_comp
                                       (integrable_exp_mul_gaussianReal 
                                          1)

omit hsr

/-- An endpoint alone gives the constant-drift Gaussian Chernoff estimate. -/
theorem brownian_terminal_event_bound (hB : IsPreBrownianReal B P) (hA : ∀ ω ∈ A, a*B r ω ≤ c) :
    P A ≤ ENNReal.ofReal (Real.exp (c+a^2*r/2)) := by
  have he : P A ≤ ENNReal.ofReal (Real.exp (c+(((0 : ℝ)+a)^2*(0 : ℝ≥0)+a^2*(r-(0 : ℝ≥0)))/2)) := by
      let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
      have he := brownian_exp_event_bound (-c) A (brownian_weighted_twoTime_exp_integrable (a :=  -(0 : ℝ) ) (b := -a) _ r zero_le hB) fun ω hω => by grind
      rw [brownian_weighted_twoTime_exp_integral _ r zero_le hB,← Real.exp_add] at he
      grind
  grind

/-- Add a deterministic linear drift to a literal continuous Brownian path. -/
def brownianDriftPath (δ : ℝ) (p : BrownianPath) : BrownianPath :=
  ⟨fun t => p t+δ*(t : ℝ),p.continuous.add (continuous_const.mul NNReal.continuous_coe)⟩

/-- Drift translation is jointly continuous in the path and in its scalar drift. -/
theorem continuous_brownianDriftPath :
    Continuous  fun z : ℝ × BrownianPath => brownianDriftPath z.1 z.2  := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun z : (ℝ × BrownianPath) × _ => z.1.2 z.2+_
  fun_prop

/-- The capped hit of a linearly drifted path is a genuine raw Brownian stopping time. -/
theorem cappedBrownianDriftFirstPassage_isStoppingTime (δ : ℝ) :
    IsStoppingTime (brownianRawFiltration (fun t p => p t)
      (fun t => ContinuousMap.measurable_eval t))
      (fun p => (cappedBrownianFirstPassage β T (brownianDriftPath δ p))) := fun s => (cappedBrownianFirstPassage_isStoppingTime β T s).preimage
                                                                                                (by
      rw [measurable_iff_comap_le]
      change MeasurableSpace.comap _
        (⨆ t , ⨆ _, MeasurableSpace.comap (fun p : BrownianPath => _) inferInstance) ≤ _
      rw [MeasurableSpace.comap_iSup]
      apply iSup_le
      intro t
      rw [MeasurableSpace.comap_iSup]
      apply iSup_le
      intro ht
      rw [MeasurableSpace.comap_comp]
      exact ((show Measurable[brownianRawFiltration _
           ContinuousMap.measurable_eval  s] _ by
          apply Measurable.of_comap_le
          exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)).add_const _).comap_le)

/-- A strict crossing at any earlier time forces the capped first hit before the terminal horizon. -/
theorem cappedBrownianFirstPassage_lt_of_strict_crossing (h0 : p 0 < x) {u : ℝ≥0} (hu : u ≤ T) (hx : x < p u) :
    cappedBrownianFirstPassage x T p < T := by
  obtain ⟨v,hv,hpv⟩ := intermediate_value_Icc  
     zero_le p.continuous.continuousOn ⟨h0.le,hx.le⟩
  have hτv : cappedBrownianFirstPassage x T p ≤ v :=
    csInf_le  (OrderBot.bddBelow _)
      (Or.inl ⟨hv.2.trans hu,by linarith⟩)
  grind

/-- The entire-time crossing event is a countable increasing union of finite-horizon crossings. -/
theorem brownianPath_drift_crossing_eq_iUnion (δ x : ℝ) :
    {p : BrownianPath | ∃ t , x < p t+δ*t} =
      ⋃ n : ℕ, {p | ∃ t ≤ (n : ℝ≥0), x < p t+δ*t} := by
  ext p
  simp
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨n,hn⟩ := exists_nat_ge (t : ℝ)
    tauto
  grind

/-- The compact crossing event is jointly measurable in its level and continuous path. -/
theorem measurableSet_brownianPath_joint_crossing :
    MeasurableSet {z : ℝ × BrownianPath | ∃ u ≤ T, z.1 ≤ z.2 u} := by
  rw [show {z : ℝ × BrownianPath | ∃ u ≤ T, z.1 ≤ z.2 u} =
      {z | z.1 ≤ ⨆ u : Iic T, z.2 u} by
      ext z
      constructor
      · rintro ⟨u,hu,h⟩
        exact h.trans (le_ciSup (brownianPath_Iic_bddAbove z.2 T) ⟨u,hu⟩)
      · intro h
        obtain ⟨u,hu⟩ := brownianPath_runningMaximum_attained z.2 T
        grind]
  exact measurableSet_le measurable_fst (((measurable_brownianPath_runningMaximum T).mono
                                            ((brownianRawFiltration ..).le T) le_rfl).comp measurable_snd)

/-- Ever reaching an upper level is jointly measurable in that level and the entire path. -/
theorem measurableSet_brownianPath_joint_hit :
    MeasurableSet {z : ℝ × BrownianPath | ∃ u , z.1 ≤ z.2 u} := by
  rw [show {z : ℝ × BrownianPath | ∃ u : ℝ≥0, z.1 ≤ z.2 u} = ⋃ n : ℕ, {z | ∃ u ≤ (n : ℝ≥0), z.1 ≤ z.2 u} by
      ext z
      simp
      constructor
      · rintro ⟨u,hu⟩
        obtain ⟨n,hn⟩ := exists_nat_ge (u : ℝ)
        tauto
      grind]
  exact MeasurableSet.iUnion fun n => measurableSet_brownianPath_joint_crossing n

/-- A nonempty upper hitting set contains the literal first-passage time. -/
theorem firstPassageTime_mem (h : ∃ u , c ≤ p u) : c ≤ p (firstPassageTime p c) := (isClosed_le continuous_const p.continuous).csInf_mem h (OrderBot.bddBelow _)

/-- The infimum convention adds the no-hit event to every finite sublevel. -/
theorem firstPassageTime_le_iff :
    firstPassageTime p c ≤ s ↔ (¬∃ u , c ≤ p u) ∨ ∃ u ≤ s, c ≤ p u := by
  by_cases hh : ∃ u , c ≤ p u
  · constructor
    · grind [firstPassageTime_mem]
    · rintro (hn | ⟨u,hu,hcu⟩)
      · grind
      · exact (csInf_le (s := {u  | c ≤ p u}) (OrderBot.bddBelow _) hcu).trans hu
  · rw [firstPassageTime,show {u  | c ≤ p u} = ∅ by grind]
    simp_all

/-- The literal first-passage time is jointly measurable, including its no-hit value zero. -/
theorem measurable_firstPassageTime_joint :
    Measurable  fun z : ℝ × BrownianPath => firstPassageTime z.2 z.1  := by
  apply measurable_of_Iic
  intro s
  rw [show (fun z  => firstPassageTime z.2 z.1) ⁻¹' Iic s =
      {z : ℝ × BrownianPath | ∃ u : ℝ≥0, z.1 ≤ z.2 u}ᶜ ∪
        {z : ℝ × BrownianPath | ∃ u ≤ s, z.1 ≤ z.2 u} by
      ext z
      simp [firstPassageTime_le_iff]]
  exact measurableSet_brownianPath_joint_hit.compl.union
    (measurableSet_brownianPath_joint_crossing s)

/-- A fixed-level first-passage time is measurable for the full continuous-path sigma algebra. -/
theorem measurable_firstPassageTime : Measurable  fun p => firstPassageTime p c  :=
  measurable_firstPassageTime_joint.comp (measurable_const.prodMk measurable_id)

/-- Stop and hold is jointly continuous in its lifetime and input continuous path. -/
theorem continuous_stopBrownianPath :
    Continuous  fun z : ℝ≥0 × BrownianPath => stopBrownianPath z.2 z.1  := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun z : (_ × BrownianPath) × _ => z.1.2 _
  fun_prop

/-- The drift map `DOZZ.driftedBrownianPath` is jointly continuous. -/
theorem continuous_driftedBrownianPath :
    Continuous  fun z : ℝ × BrownianPath => driftedBrownianPath z.1 z.2  := continuous_brownianDriftPath

/-- The positive-drift first-hit segment is jointly measurable in its level and actual input path. -/
theorem measurable_positiveDriftFirstHitSegment_joint :
    Measurable  fun z : ℝ × BrownianPath => positiveDriftFirstHitSegment ν z.1 z.2  := by
  let U (z : ℝ × BrownianPath) := driftedBrownianPath ν z.2
  have hmU : Measurable U := continuous_driftedBrownianPath.measurable.comp
    (measurable_const.prodMk measurable_snd)
  have hmτ := measurable_firstPassageTime_joint.comp (measurable_fst.prodMk hmU)
  exact hmτ.prodMk (continuous_stopBrownianPath.measurable.comp (hmτ.prodMk hmU))

/-- Every positive-drift first-hit segment is measurable without a finiteness premise. -/
theorem measurable_positiveDriftFirstHitSegment :
    Measurable (positiveDriftFirstHitSegment ν c) :=
  (measurable_positiveDriftFirstHitSegment_joint ν).comp (measurable_const.prodMk measurable_id)

/-- Lifetime reversal and recentering are jointly continuous on the actual path carriers. -/
theorem continuous_brownianPath_reverse_recenter :
    Continuous  fun z : (ℝ≥0 × ℝ) × BrownianPath =>
      (⟨fun t => z.2 (z.1.1-min t z.1.1)-z.1.2,by fun_prop⟩ : BrownianPath)  := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun z : ((_ × ℝ) × BrownianPath) × _ =>
   _-z.1.1.2
  fun_prop

/-- The reversed positive first-hit segment has its literal lifetime-marked measurable law. -/
theorem measurable_reversedPositiveFirstHitSegment :
    Measurable (reversedPositiveFirstHitSegment ν c) := by
  have hmU : Measurable (driftedBrownianPath ν) :=
    continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)
  have hmτ := (measurable_firstPassageTime c).comp hmU
  exact hmτ.prodMk (continuous_brownianPath_reverse_recenter.measurable.comp
    ((hmτ.prodMk measurable_const).prodMk hmU))

/-- Translation without recentering is continuous on the whole continuous-path carrier. -/
def brownianTranslatePath (s : ℝ≥0) (p : BrownianPath) : BrownianPath :=
  ⟨fun t => p (s+t),p.continuous.comp (continuous_const.add continuous_id)⟩

/-- Joint continuity of literal future evaluation without recentering. -/
theorem continuous_brownianTranslatePath :
    Continuous  fun z : ℝ≥0 × BrownianPath => brownianTranslatePath z.1 z.2  := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun z : (_ × BrownianPath) × _ => z.1.2 _
  fun_prop

/-- A level-distance test encoded as a literal continuous path. -/
def brownianLevelDistancePath (c : ℝ) (p : BrownianPath) : BrownianPath :=
  ⟨fun t => -|p t+c|,(p.continuous.add continuous_const).abs.neg⟩

/-- Level-distance encoding is jointly continuous in the level and path. -/
theorem continuous_brownianLevelDistancePath :
    Continuous  fun z : ℝ × BrownianPath => brownianLevelDistancePath z.1 z.2  := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun z : _ => -_
  fun_prop

/-- Existence of a level hit on a fixed compact interval is jointly measurable in the level and path. -/
theorem measurableSet_brownianPath_compact_levelHit :
    MeasurableSet {z : ℝ × BrownianPath | ∃ u ∈ Icc s (s+T), z.2 u = -z.1} := by
  rw [show {z : ℝ × BrownianPath | ∃ u ∈ Icc s _, z.2 u = -z.1} =
      {z |  ⨆ u : Iic T, brownianLevelDistancePath z.1 _ u  = 0} by
      ext z
      let q := brownianLevelDistancePath z.1 (brownianTranslatePath s z.2)
      constructor
      · rintro ⟨u,hu,hpu⟩
        apply le_antisymm (ciSup_le  fun u => neg_nonpos.mpr (abs_nonneg _) )
        rw [← show q (u-s) = 0 by
            change -|z.2 _+z.1| = 0
            simp_all]
        exact le_ciSup (brownianPath_Iic_bddAbove ..) ⟨u-s,((tsub_le_iff_right).mpr (by grind) : u-s ≤ T)⟩
      · intro hM
        obtain ⟨u,hu⟩ := brownianPath_runningMaximum_attained q T
        refine ⟨s+u.1,⟨le_add_of_nonneg_right  zero_le ,add_le_add   le_rfl  u.2⟩,?_⟩
        have he  := hu.symm.trans hM
        change -|z.2 _+z.1| = 0 at he
        grind]
  exact measurableSet_eq_fun (((measurable_brownianPath_runningMaximum T).mono
                                 ((brownianRawFiltration ..).le T) le_rfl).comp (continuous_brownianLevelDistancePath.measurable.comp (measurable_fst.prodMk (continuous_brownianTranslatePath.measurable.comp (measurable_const.prodMk measurable_snd))))) measurable_const

/-- Visits strictly after a deterministic time are exhausted by countably many compact interval tests. -/
theorem brownianPath_levelHit_after_eq_iUnion :
    {z : ℝ × BrownianPath | ∃ u , s < u ∧ z.2 u = -z.1} =
      ⋃ j : ℕ, ⋃ n : ℕ, {z | ∃ u ∈ Icc (s+1/(j+1))
        (s+1/(j+1)+n), z.2 u = -z.1} := by
  ext z
  simp only [mem_ofPred_eq,mem_iUnion]
  constructor
  · rintro ⟨u,hu,hp⟩
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt (sub_pos.mpr (by assumption) : 0 < (u : ℝ)-(s : ℝ))
    let ε  := 1/((j : ℝ≥0)+1)
    have hε : (ε : ℝ) < (u : ℝ)-(s : ℝ) := by assumption
    obtain ⟨n,hn⟩ := exists_nat_ge (u : ℝ)
    exact ⟨j,n,u,⟨by
        have he : (s : ℝ)+(ε : ℝ) ≤ (u : ℝ) := by linarith
        assumption,(show u ≤ (n : ℝ≥0) by assumption).trans (le_add_of_nonneg_left zero_le)⟩,hp⟩
  · rintro ⟨j,n,u,hu,hp⟩
    have hε : (0 : ℝ≥0) < 1/(j+1) := by positivity
    grind

/-- Future level visits are measurable, without treating a last exit as a stopping time. -/
theorem measurableSet_brownianPath_levelHit_after :
    MeasurableSet {z : ℝ × BrownianPath | ∃ u , s < u ∧ z.2 u = -z.1} := by
  rw [brownianPath_levelHit_after_eq_iUnion]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun n =>
  measurableSet_brownianPath_compact_levelHit ..

/-- Boundedness of the full level-hit set is a countable exhaustion property. -/
theorem brownianPath_levelHits_bddAbove_iff :
    BddAbove {u  | p u = -c} ↔
      ∃ n : ℕ, ¬∃ u : ℝ≥0, n < u ∧ p u = -c := by
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨n,hn⟩ := exists_nat_ge b
    refine ⟨n,?_⟩
    rintro ⟨u,hu,hpu⟩
    exact ((hb hpu).trans (by assumption)).not_gt hu
  · rintro ⟨n,hn⟩
    refine ⟨n,?_⟩
    intro u hpu
    grind

/-- Boundedness of level-hit times is jointly measurable in the level and actual continuous path. -/
theorem measurableSet_brownianPath_levelHits_bddAbove :
    MeasurableSet {z : ℝ × BrownianPath | BddAbove {u  | z.2 u = -z.1}} := by
  rw [show {z : ℝ × BrownianPath | BddAbove _} =
      ⋃ n : ℕ, {z : ℝ × BrownianPath | ∃ u : ℝ≥0, n < u ∧ z.2 u = -z.1}ᶜ by
      ext z
      simp [brownianPath_levelHits_bddAbove_iff]]
  exact MeasurableSet.iUnion fun n => (measurableSet_brownianPath_levelHit_after n).compl

/-- The full last-exit convention is measurable, including its value for an unbounded hit set. -/
theorem measurable_negativeLastExitTime_joint :
    Measurable  fun z : ℝ × BrownianPath => negativeLastExitTime z.2 z.1  := by
  apply measurable_of_Iic
  intro s
  rw [show (fun z  => negativeLastExitTime z.2 z.1) ⁻¹' Iic s =
      {z : ℝ × BrownianPath | BddAbove {u : ℝ≥0 | z.2 u = -z.1}}ᶜ ∪
      {z : ℝ × BrownianPath | ∃ u : ℝ≥0, s < u ∧ z.2 u = -z.1}ᶜ by
      ext z
      simp only [mem_preimage,mem_Iic,mem_union,mem_compl_iff,mem_ofPred_eq]
      by_cases hb : BddAbove {u : ℝ≥0 | z.2 u = -z.1}
      · simp only [hb,not_true_eq_false,false_or]
        constructor
        · intro hs
          rintro ⟨u,hu,hpu⟩
          exact ((le_csSup hb hpu).trans hs).not_gt hu
        · intro hn
          by_cases hh : ({u  | z.2 u = -z.1}).Nonempty
          · apply csSup_le <;> grind
          simp [negativeLastExitTime, Set.not_nonempty_iff_eq_empty.mp hh]
      simp_all [negativeLastExitTime]]
  exact measurableSet_brownianPath_levelHits_bddAbove.compl.union
    (measurableSet_brownianPath_levelHit_after s).compl

/-- Every literal conditioned last-exit segment is measurable on the actual path carrier. -/
theorem measurable_negativeConditionedLastExitSegment :
    Measurable (negativeConditionedLastExitSegment c) := by
  have hmτ : Measurable  fun p : BrownianPath => negativeLastExitTime p c  :=
    measurable_negativeLastExitTime_joint.comp ((measurable_const (a := c)).prodMk measurable_id)
  exact hmτ.prodMk (continuous_stopBrownianPath.measurable.comp (hmτ.prodMk measurable_id))

/-- Once a hit occurs before the cap, the capped and uncapped first-passage times are literally
equal. -/
theorem firstPassageTime_eq_capped_of_hit (h : ∃ u ≤ T, c ≤ p u) : firstPassageTime p c = cappedBrownianFirstPassage c T p := by
  obtain ⟨u,hu,hcu⟩ := h
  have hτu : firstPassageTime p c ≤ u :=
    csInf_le (s := {u  | c ≤ p u}) (OrderBot.bddBelow _) hcu
  apply le_antisymm
  · rcases cappedBrownianFirstPassage_mem p c T with hv | he
    · exact csInf_le  (OrderBot.bddBelow _) hv.2
    grind
  · exact csInf_le 
      (OrderBot.bddBelow _) (Or.inl ⟨hτu.trans hu,firstPassageTime_mem p c ⟨u,hcu⟩⟩)

/-- The literal lifetime-marked first-hit kernel is measurable for every nonnegative measurable test. -/
theorem measurable_positiveFirstHit_kernel (P : Measure BrownianPath) [SFinite P] {F : ℝ × StoppedBrownianPath → ℝ≥0∞} (hF : Measurable F) :
    Measurable  fun m  => ∫⁻ u, F (m,u) ∂P.map (positiveDriftFirstHitSegment ν m)  := by
  convert (hF.comp (measurable_fst.prodMk (measurable_positiveDriftFirstHitSegment_joint ν))).lintegral_prod_right' (ν := P) using 1
  funext m
  exact lintegral_map (by fun_prop)
    (measurable_positiveDriftFirstHitSegment ..)

/-- The logarithmic derivative of the hyperbolic factor `sinh (a*y)` in the transition kernel. -/
def conditionedKernelScore (a y : ℝ) : ℝ :=
  a * Real.cosh (a * y) / Real.sinh (a * y)

include ha in
/-- For a positive kernel parameter, its hyperbolic score strictly decreases with the state. -/
theorem conditionedKernelScore_strictAntiOn_state :
    StrictAntiOn (conditionedKernelScore a) (Set.Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · apply (show Continuous _ by fun_prop).continuousOn.div (by fun_prop)
    intro y hy
    exact (Real.sinh_pos_iff.mpr (mul_pos ha hy)).ne'
  · intro y hy
    have hy' : 0 < y := by simpa using hy
    rw [(show HasDerivAt _ (-a ^ 2 / Real.sinh (a * y) ^ 2) y by
        have harg : HasDerivAt (fun z  => a * z) a y :=
          by simpa using (hasDerivAt_id y).const_mul a
        have hcosh := (Real.hasDerivAt_cosh _).comp y harg
        have hquot := ((show HasDerivAt .. by assumption).const_mul a).div ((Real.hasDerivAt_sinh _).comp y harg) (Real.sinh_pos_iff.mpr (by positivity)).ne'
        have hquot' : HasDerivAt (fun z  =>
            a * Real.cosh (a * z) / Real.sinh (a * z))
            ((a * (Real.sinh (a * y) * a) * Real.sinh (a * y) -
                a * Real.cosh (a * y) * (Real.cosh (a * y) * a)) /
              Real.sinh (a * y) ^ 2) y := by
          assumption
        have htrig : Real.sinh (a * y) ^ 2 - Real.cosh (a * y) ^ 2 = -1 := by
          grind [Real.cosh_sq_sub_sinh_sq]
        change HasDerivAt (fun z : ℝ =>
          _ / _)
            _ y
        grind).deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos ha))
      (by positivity)

/-- The derivative of `a ↦ a coth (a*y)` in the positive parameter regime. -/
def conditionedKernelScoreParameterSlope (a y : ℝ) : ℝ :=
  (Real.sinh (a * y) * Real.cosh (a * y) - a * y) / Real.sinh (a * y) ^ 2

include hy

/-- The conditioned-kernel score has the continuous zero-parameter limit `1/y`. -/
theorem conditionedKernelScore_tendsto_zero_parameter :
    Tendsto (fun a  => conditionedKernelScore a y)
      (𝓝[≠] 0) (𝓝 (1 / y)) := by
  have hxy : Tendsto (fun a  => a * y) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa using ((show Continuous (fun a  => a * y) by fun_prop).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  exact (show Tendsto
      .. by
      simpa using (((show Tendsto (fun a  => Real.cosh (a * y))
        _ (𝓝 1) by simpa [Function.comp_def] using ((Real.continuous_cosh.tendsto _).comp hxy)).div ((Asymptotics.isEquivalent_iff_tendsto_one (by
                                 filter_upwards [self_mem_nhdsWithin] with a ha
                                 grind)).mp
                                 (Real.isEquivalent_sinh.comp_tendsto hxy)) (by norm_num)).mul_const _)).congr' (show (fun a : ℝ => conditionedKernelScore ..) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun a => Real.cosh _ / (Real.sinh _ / (a * y)) * (1 / y)) by
      filter_upwards [self_mem_nhdsWithin] with a ha
      dsimp [conditionedKernelScore]
      field_simp).symm

include ha hab

/-- Increasing the positive parameter increases the score by at most the parameter increment. -/
theorem conditionedKernelScore_increment_bounds :
    0 ≤ conditionedKernelScore b y - conditionedKernelScore a y ∧
      conditionedKernelScore b y - conditionedKernelScore a y ≤ b - a := by
  by_cases hEq : a = b
  · grind
  have hablt  := lt_of_le_of_ne hab hEq
  let f (x : ℝ) := conditionedKernelScore x y
  let f' (x : ℝ) := conditionedKernelScoreParameterSlope x y
  obtain ⟨x, hx, hmean⟩ :=
    exists_hasDerivAt_eq_slope f f' hablt (by
      intro x hx
      have hxpos  := lt_of_lt_of_le ha hx.1
      have hsne  :=
        Real.sinh_ne_zero.mpr (mul_ne_zero hxpos.ne' hy.ne')
      have hden : ContinuousAt (fun z  => Real.sinh (z * y)) x := by fun_prop
      have hcont := (show ContinuousAt (fun z  => z * Real.cosh (z * y)) x by fun_prop).div hden hsne
      exact hcont.continuousWithinAt) (by
      intro x hx
      have harg : HasDerivAt (fun x  => x * y) y x := by
        simpa using (hasDerivAt_id x).mul_const y
      have hcosh := (Real.hasDerivAt_cosh _).comp x harg
      have hsinh := (Real.hasDerivAt_sinh _).comp x harg
      have hcosh' : HasDerivAt (fun x  => Real.cosh (x * y))
          (Real.sinh (x * y) * y) x := by
        assumption
      have hsinh' : HasDerivAt (fun x  => Real.sinh (x * y))
          (Real.cosh (x * y) * y) x := by
        assumption
      have hnum := (hasDerivAt_id x).mul hcosh'
      have hsinh_pos  :=
        Real.sinh_pos_iff.mpr (mul_pos (lt_trans ha hx.1) hy)
      have hquot := hnum.div hsinh' hsinh_pos.ne'
      have hquot' : HasDerivAt (fun x  =>
          x * Real.cosh (x * y) / Real.sinh (x * y))
          (((Real.cosh (x * y) + x * (Real.sinh (x * y) * y)) * Real.sinh (x * y) -
            x * Real.cosh (x * y) * (Real.cosh (x * y) * y)) /
            Real.sinh (x * y) ^ 2) x := by
        convert hquot using 1
        · rfl
        simp
      have htrig  :=
        Real.cosh_sq_sub_sinh_sq (x * y)
      have hderiv :
          ((Real.cosh (x * y) + x * (Real.sinh (x * y) * y)) * Real.sinh (x * y) -
            x * Real.cosh (x * y) * (Real.cosh (x * y) * y)) /
            Real.sinh (x * y) ^ 2 =
          conditionedKernelScoreParameterSlope x y := by
        dsimp [conditionedKernelScoreParameterSlope]
        grind
      change HasDerivAt (fun x : ℝ => _ / _)
        _ x
      grind)
  have hbounds : 0 ≤ conditionedKernelScoreParameterSlope x y ∧ conditionedKernelScoreParameterSlope x y ≤ 1 := by
      let u  := x * y
      have hu  := mul_pos (lt_trans ha hx.1) hy
      have hcosh  := Real.one_le_cosh u
      have hself  := Real.self_le_sinh_iff.mpr hu.le
      have hlow : 0 ≤ Real.sinh u * Real.cosh u - u := by
        nlinarith
      have hexp : 1 - Real.exp (-2 * u) ≤ 2 * u := by
        grind [Real.add_one_le_exp]
      constructor
      · dsimp [conditionedKernelScoreParameterSlope]
        positivity
      · exact (div_le_one (by positivity)).2 (by
            have hcs  := Real.cosh_sub_sinh u
            have hprod : Real.sinh u * Real.exp (-u) = (1 - Real.exp (-2 * u)) / 2 := by
              rw [Real.sinh_eq]
              calc
                _ =
                    (Real.exp u * Real.exp (-u) - Real.exp (-u) * Real.exp (-u)) / 2 := by ring
                _ = (Real.exp (u + -u) - Real.exp (-u + -u)) / 2 := by
                  grind [Real.exp_add]
                _ = _ := by
                  grind [Real.exp_zero]
            nlinarith)
  have hquotLo : 0 ≤ (conditionedKernelScore b y - conditionedKernelScore a y) / (b - a) := by
    linarith
  have hquotHi : (conditionedKernelScore b y - conditionedKernelScore a y) / (b - a) ≤ 1 := by
    linarith
  have hdiffLo : 0 ≤ conditionedKernelScore b y - conditionedKernelScore a y := by
    rcases (div_nonneg_iff.mp hquotLo) with ⟨hn, _⟩ | ⟨_, hd⟩
    · assumption
    linarith
  have hdiffHi : conditionedKernelScore b y - conditionedKernelScore a y ≤ b - a :=
    by simpa using (div_le_iff₀ (sub_pos.mpr hablt)).mp hquotHi
  grind

/-- Combining state antitonicity with the one-Lipschitz parameter bound controls a mixed
parameter-and-state increment. This is the score estimate in the shifted-density comparison for
the upper quantile bound. -/
theorem conditionedKernelScore_mixed_increment_upper {z : ℝ} (hyz : y ≤ z) :
    conditionedKernelScore b z - conditionedKernelScore a y ≤ b - a := by
  have hstate : conditionedKernelScore b z ≤ conditionedKernelScore b y := by
    by_cases hyz' : y = z
    · grind
    · exact ((conditionedKernelScore_strictAntiOn_state (by linarith))
        (Set.mem_Ioi.mpr hy) (Set.mem_Ioi.mpr (by linarith)) (lt_of_le_of_ne hyz hyz')).le
  have hparam := conditionedKernelScore_increment_bounds ha hy hab
  linarith

omit ha hy hab

include hx

theorem conditionedH_pos_of_pos (hν : 0 < ν) :
    0 < conditionedH ν x := by
  simp_all [conditionedH, hν.ne']

include ht hy in
theorem brownianHeatDensity_sub_pos :
    0 < brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x) := by
  have hsq : (y - x) ^ 2 < (y + x) ^ 2 := by
    nlinarith
  have harg : - (y + x) ^ 2  / (2 * t) < - (y - x) ^ 2  / (2 * t) := by
    gcongr
  have hexp := Real.exp_lt_exp.mpr harg
  have hden : 0 < Real.sqrt (2 * Real.pi * t) := by positivity
  have hdiv := (div_lt_div_iff_of_pos_right hden).2 hexp
  grind [brownianHeatDensity]

omit hx

theorem one_sub_exp_neg_two_mul_eq_two_exp_neg_mul_sinh {z : ℝ} :
    1 - Real.exp (-2 * z) = 2 * Real.exp (-z) * Real.sinh z := by
  calc
    _ =
        Real.exp ( -z  + z) - Real.exp ( -z  +  -z ) := by
          rw [show (1 : ℝ) = Real.exp ( -z  + z) by
            simp,
            show Real.exp (-2 * z) = Real.exp ( -z  +  -z ) by ring_nf]
    _ = Real.exp (-z) * (Real.exp z - Real.exp (-z)) := by
          grind [Real.exp_add]
    _ = _ := by
          rw [Real.sinh_eq]
          ring

/-- The hyperbolic likelihood ratio for two positive drift parameters. -/
def conditionedKernelParameterRatio (a b y : ℝ) : ℝ :=
  Real.sinh (b * y) / Real.sinh (a * y)

include ha hy hb in
/-- The state derivative of the hyperbolic likelihood ratio is the ratio times the score
increment. -/
theorem hasDerivAt_conditionedKernelParameterRatio :
    HasDerivAt (conditionedKernelParameterRatio a b)
      (conditionedKernelParameterRatio a b y *
        (conditionedKernelScore b y - conditionedKernelScore a y)) y := by
  have hquot := ((Real.hasDerivAt_sinh (b * y)).comp y (by simpa only [id_eq, mul_one] using (hasDerivAt_id y).const_mul b)).div ((Real.hasDerivAt_sinh (a * y)).comp y (by simpa only [id_eq, mul_one] using (hasDerivAt_id y).const_mul a)) (Real.sinh_pos_iff.mpr (by positivity)).ne'
  have hquot' : HasDerivAt (fun z  => Real.sinh (b * z) / Real.sinh (a * z))
      ((Real.cosh (b * y) * b * Real.sinh (a * y) -
          Real.sinh (b * y) * (Real.cosh (a * y) * a)) /
        Real.sinh (a * y) ^ 2) y := by
    assumption
  have halgebra :
      (Real.cosh (b * y) * b * Real.sinh (a * y) -
          Real.sinh (b * y) * (Real.cosh (a * y) * a)) /
        Real.sinh (a * y) ^ 2 =
      conditionedKernelParameterRatio a b y *
        (conditionedKernelScore b y - conditionedKernelScore a y) := by
    dsimp [conditionedKernelParameterRatio, conditionedKernelScore]
    field_simp
  change HasDerivAt (fun z : ℝ =>
      _ / _)
    _ y
  grind

include ha hab in
/-- Increasing the drift parameter makes the hyperbolic likelihood ratio nondecreasing in the
state. -/
theorem conditionedKernelParameterRatio_monotoneOn_state :
    MonotoneOn (conditionedKernelParameterRatio a b) (Set.Ioi 0) := by
  have hb  := lt_of_lt_of_le ha hab
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) (by
      apply (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousOn.div
        (by fun_prop)
      intro y hy
      exact (Real.sinh_pos_iff.mpr (mul_pos ha (by assumption))).ne') ?_ ?_
  · intro y hy
    exact (hasDerivAt_conditionedKernelParameterRatio ha hb (by simpa using hy)).differentiableAt.differentiableWithinAt
  · intro y hy
    have hy' : 0 < y := by simpa using hy
    rw [(hasDerivAt_conditionedKernelParameterRatio ha hb hy').deriv]
    have hratio : 0 < conditionedKernelParameterRatio a b y := by
      simp only [conditionedKernelParameterRatio]
      positivity
    have hscore := conditionedKernelScore_increment_bounds ha hy' hab
    simp_all

/-- The likelihood-ratio factor that appears when comparing a positive drift with zero drift. -/
def conditionedKernelZeroParameterRatio (b y : ℝ) : ℝ :=
  Real.sinh (b * y) / (b * y)

include hy hb

theorem conditionedKernelScore_ge_reciprocal :
    1 / y ≤ conditionedKernelScore b y := le_of_tendsto ((conditionedKernelScore_tendsto_zero_parameter hy).mono_left (nhdsWithin_mono 0 (by simp)) : Tendsto (fun a  => conditionedKernelScore a y)
                                        (𝓝[Set.Ioi 0] (0 : ℝ)) (𝓝 (1 / y))) (by
                                        filter_upwards [(Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hb)), self_mem_nhdsWithin] with a hab ha
                                        have h := conditionedKernelScore_increment_bounds (by assumption) hy hab.le
                                        linarith)

/-- At the zero-parameter endpoint, the score increment from its limiting value `1/y` is
nonnegative and at most the parameter itself. -/
theorem conditionedKernelScore_zero_increment_bounds :
    0 ≤ conditionedKernelScore b y - 1 / y ∧
      conditionedKernelScore b y - 1 / y ≤ b := by
  have hlo := conditionedKernelScore_ge_reciprocal hb hy
  have hlim' : Tendsto _
      (𝓝[Set.Ioi 0] (0 : ℝ)) _ :=
    (conditionedKernelScore_tendsto_zero_parameter hy).mono_left (nhdsWithin_mono 0 (by simp))
  have hsmall : ∀ᶠ a  in 𝓝[Set.Ioi 0] _, a < b := Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hb)
  exact ⟨by linarith,
    le_of_tendsto (tendsto_const_nhds.sub hlim') (by
      filter_upwards [hsmall, self_mem_nhdsWithin] with a hab ha
      have h := conditionedKernelScore_increment_bounds (by assumption) hy hab.le
      grind)⟩

theorem hasDerivAt_conditionedKernelZeroParameterRatio :
    HasDerivAt (conditionedKernelZeroParameterRatio b)
      (conditionedKernelZeroParameterRatio b y *
        (conditionedKernelScore b y - 1 / y)) y := by
  have harg : HasDerivAt (fun z  => b * z) b y := by
    simpa using (hasDerivAt_id y).const_mul b
  have hquot := ((Real.hasDerivAt_sinh (b * y)).comp y harg).div harg (by positivity)
  have hquot' : HasDerivAt (fun z  => Real.sinh (b * z) / (b * z))
      ((Real.cosh (b * y) * b * (b * y) - Real.sinh (b * y) * b) /
        (b * y) ^ 2) y := by
    assumption
  have halg :
      (Real.cosh (b * y) * b * (b * y) - Real.sinh (b * y) * b) /
        (b * y) ^ 2 =
      conditionedKernelZeroParameterRatio b y *
        (conditionedKernelScore b y - 1 / y) := by
    dsimp [conditionedKernelZeroParameterRatio, conditionedKernelScore]
    field_simp
  change HasDerivAt (fun z : ℝ => _ / _)
    _ y
  grind

omit hy

/-- The zero-parameter likelihood ratio is nondecreasing in the endpoint. Its logarithmic
derivative is the positive-parameter score minus its zero-drift limit `1/y`. -/
theorem conditionedKernelZeroParameterRatio_monotoneOn_state :
    MonotoneOn (conditionedKernelZeroParameterRatio b) (Set.Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) (by
      apply (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousOn.div
        (by fun_prop)
      intro y hy
      apply mul_ne_zero <;> grind ) ?_ ?_
  · intro y hy
    exact (hasDerivAt_conditionedKernelZeroParameterRatio hb (by simpa using hy)).differentiableAt.differentiableWithinAt
  · intro y hy
    have hy' : 0 < y := by simpa using hy
    rw [(hasDerivAt_conditionedKernelZeroParameterRatio hb hy').deriv]
    exact mul_nonneg (le_of_lt (by
        simp only [conditionedKernelZeroParameterRatio]
        positivity))
      (sub_nonneg.mpr (conditionedKernelScore_ge_reciprocal hb hy'))

omit hb

include ht in
/-- The Brownian heat density is integrable for every positive time. -/
theorem integrable_brownianHeatDensity :
    Integrable (brownianHeatDensity t) volume := by
  have hcoef : 0 < 1 / (2 * t) := by positivity
  have hbase  := integrable_exp_neg_mul_sq hcoef
  have hmul := hbase.mul_const  (Real.sqrt (2 * Real.pi * t))⁻¹ 
  refine hmul.congr ?_
  filter_upwards [] with x
  change _ * _ =
     if 0 < t then Real.exp (_ / (2 * t)) / Real.sqrt (2 * Real.pi * t)
      else 0 
  grind

theorem volume_map_add_right :
    volume.map (fun x  => x + a) = volume :=
  Measure.IsAddRightInvariant.map_add_right_eq_self a

include ht in
/-- A reflected pair of translates of a normalized even density has total half-line mass one. -/
theorem integral_brownianHeatDensity_halfline_pair :
     ∫ y in Set.Ioi 0, brownianHeatDensity t (y - a) ∂volume  +
      ∫ y in Set.Ioi 0, brownianHeatDensity t (y + a) ∂volume = 1 := by
  have hreflect :
       ∫ y in Set.Ioi 0, brownianHeatDensity t (y + a) ∂volume  =
        ∫ y in Set.Iic 0, brownianHeatDensity t (y - a) ∂volume := by
    calc
      _ =
          ∫ y in Set.Ioi 0, brownianHeatDensity t (-(y + a)) ∂volume := by
            grind [brownianHeatDensity]
      _ = _ := by
            simpa [sub_eq_add_neg, add_comm] using
               integral_comp_neg_Ioi (f := fun y : ℝ => brownianHeatDensity t (y - a)) 0 
  have hsplit := integral_add_compl (μ := (volume : Measure ℝ))
    (f := fun y : ℝ => brownianHeatDensity t (y - a))
    (s := Set.Iic 0) measurableSet_Iic (by
      have hmap  :=
        volume_map_add_right (a := -a)
      have hmapInt : Integrable (brownianHeatDensity t)
          ((volume : Measure ℝ).map fun y : ℝ => y + -a) := by
        rw [hmap]
        exact integrable_brownianHeatDensity ht
      exact (Homeomorph.addRight _).isClosedEmbedding.measurableEmbedding.integrable_map_iff.mp hmapInt)
  calc
     _ =
         ∫ y in Set.Ioi 0, brownianHeatDensity t (y - a) ∂volume  +
          ∫ y in Set.Iic 0, brownianHeatDensity t (y - a) ∂volume := by
            grind
    _ = ∫ y , brownianHeatDensity t (y - a) := (add_comm _ _).trans (by simp_all)
    _ = 1 := by
          let e  := (Homeomorph.addRight (-a)).toMeasurableEquiv
          calc
            _ =
                ∫ y , brownianHeatDensity t y ∂ volume.map e  := by
                  symm
                  exact (Homeomorph.addRight _).isClosedEmbedding.measurableEmbedding.integral_map _
            _ = 1 := Eq.trans (by
                  rw [show volume.map e = volume by
                    exact volume_map_add_right]) (by
              rw [show  brownianHeatDensity t  =
                   fun x => Real.exp (-(1 / (2 * t)) * x ^ 2) * (Real.sqrt (2 * Real.pi * t))⁻¹  by
                  funext x
                  change (if 0 < t then _
                      else 0) = _
                  grind, integral_mul_const, integral_gaussian]
              field_simp)

def conditionedEvalRect (I : Finset ℝ≥0) (S : ℝ≥0 → Set ℝ) : Set BrownianPath :=
  {p | ∀ t ∈ I, p t ∈ S t}

def conditionedEvalRectangles : Set (Set BrownianPath) :=
  {A | ∃ I : Finset ℝ≥0, ∃ S : ℝ≥0 → Set ℝ,
    (∀ t, MeasurableSet (S t)) ∧ A = conditionedEvalRect I S}

theorem conditionedEvalRect_measure_eq_of_pos {P Q : Measure BrownianPath} (hP : IsNegativeConditionedBrownianLaw ν P) (hQ : IsNegativeConditionedBrownianLaw ν Q) (I : Finset ℝ≥0) (hI : ∀ t ∈ I, t ≠ 0) {S : ℝ≥0 → Set ℝ} (hS : ∀ t, MeasurableSet (S t)) :
    P (conditionedEvalRect I S) = Q (conditionedEvalRect I S) := by
  classical
  by_cases hIempty : I = ∅
  · simp [conditionedEvalRect, hIempty, hP.2.1.measure_univ, hQ.2.1.measure_univ]
  · have hn  := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hIempty)
    let e  := I.orderIsoOfFin rfl
    let times (i : Fin I.card) := (e i).val
    have htime i : 0 <  times i  := by
      have hi := hI _ (e i).property
      positivity
    have fddP := hP.2.2.2 I.card hn times htime e.strictMono
    have fddQ := hQ.2.2.2 I.card hn times htime e.strictMono
    let A : Set (Fin I.card → ℝ) := ⋂ i, {x | x i ∈ S (times i)}
    have hA : MeasurableSet A := by
      measurability
    let f : BrownianPath → Fin I.card → ℝ := fun p i => p (times i)
    have hf : Measurable f := measurable_pi_iff.mpr fun i => ContinuousMap.measurable_eval _
    have hpre : f ⁻¹' A = conditionedEvalRect I S := by
      ext p
      simp only [Set.mem_preimage, A, conditionedEvalRect, f, Set.mem_ofPred_eq,
        Set.mem_iInter]
      constructor
      · intro h t ht
        let i  := e.symm ⟨t, ht⟩
        simpa [times, i] using  h i 
      grind
    calc
      _ = (P.map f) A := Eq.trans (by grind) (Measure.map_apply hf hA).symm
      _ = (Q.map f) A := by grind
      _ = _ := (Measure.map_apply hf hA).trans (by grind)

/-- Two conditioned entrance laws with the same parameter coincide as measures on continuous
paths. The value at zero and the positive-time entrance FDDs generate the path sigma algebra. -/
theorem isNegativeConditionedBrownianLaw_eq {P Q : Measure BrownianPath} (hP : IsNegativeConditionedBrownianLaw ν P) (hQ : IsNegativeConditionedBrownianLaw ν Q) : P = Q := by
  classical
  have  := hP.2.1
  have  := hQ.2.1
  refine ext_of_generate_finite conditionedEvalRectangles (by
      apply le_antisymm
      · rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
        apply iSup_le
        intro t
        rw [MeasurableSpace.le_def]
        intro s hs
        rcases hs with ⟨u, hu, rfl⟩
        refine MeasurableSpace.measurableSet_generateFrom ⟨{t}, fun _ => u,  fun _ => hu , ?_⟩
        ext p
        simp [conditionedEvalRect]
      · apply MeasurableSpace.generateFrom_le
        intro A hA
        rcases hA with ⟨I, S, hS, rfl⟩
        rw [show conditionedEvalRect I S = ⋂ t : {t : ℝ≥0 // t ∈ I},
            {p : BrownianPath | p t.val ∈ S t.val} by
            ext p
            simp [conditionedEvalRect]]
        apply MeasurableSet.iInter
        intro t
        exact MeasurableSet.preimage (hS t.val) (ContinuousMap.measurable_eval t.val))
    (by
      classical
      intro A hA B hB
      rcases hA with ⟨I, S, hS, rfl⟩
      rcases hB with ⟨J, T, hT, rfl⟩
      intro _hne
      let R (t : ℝ≥0) := (if t ∈ I then S t else Set.univ) ∩  if t ∈ J then T t else Set.univ 
      refine ⟨I ∪ J, R, ?_, ?_⟩
      · measurability
      ext p
      simp only [Set.mem_inter_iff, conditionedEvalRect, Set.mem_ofPred_eq, R]
      grind) ?_ ?_
  · intro A hA
    rcases hA with ⟨I, S, hS, rfl⟩
    classical
    by_cases h0 : (0 : ℝ≥0) ∈ I
    · let J := I.erase 0
      have hJ := conditionedEvalRect_measure_eq_of_pos _ hP hQ J (by grind) hS
      by_cases hval : (0 : ℝ) ∈ S 0
      · have hPae :  conditionedEvalRect I S  =ᵐ[P]
            conditionedEvalRect J S := by
          filter_upwards [hP.2.2.1] with p hp0
          apply propext
          grind [conditionedEvalRect]
        have hQae :  conditionedEvalRect I S  =ᵐ[Q]
            conditionedEvalRect J S := by
          filter_upwards [hQ.2.2.1] with p hp0
          apply propext
          grind [conditionedEvalRect]
        grind [measure_congr]
      · have hPzero : P (conditionedEvalRect I S) = 0 := by
          rw [measure_eq_zero_iff_ae_notMem]
          filter_upwards [hP.2.2.1] with p hp0
          intro hp
          have hmem := hp 0 h0
          grind
        have hQzero : Q (conditionedEvalRect I S) = 0 := by
          rw [measure_eq_zero_iff_ae_notMem]
          filter_upwards [hQ.2.2.1] with p hp0
          intro hp
          have hmem := hp 0 h0
          grind
        grind
    grind [conditionedEvalRect_measure_eq_of_pos]
  simp

end DOZZ.Proofs
