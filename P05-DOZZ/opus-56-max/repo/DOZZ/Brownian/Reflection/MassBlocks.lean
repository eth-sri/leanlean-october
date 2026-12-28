module

public import DOZZ.Brownian.ReflectionJointInputLaw
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import DOZZ.GMC.Construction.GMCRootedIdentity
public import DOZZ.GMC.Construction.GMCIntensityAdapter
public import DOZZ.Brownian.Barrier.FirstPassage
public import DOZZ.Brownian.ReflectionRLimit
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace DOZZ.Proofs

variable {ι Ω : Type*} {l : Filter ι} [MeasurableSpace Ω] {a b : ℝ≥0∞} {P : Measure Ω} (γ : ℝ)
  (hγ : 0 ≤ γ) {q : ℝ} (hq0 : 0 < q) {B : Ω → BrownianPath × BrownianPath} (ha : 0 < a)
  {Z : Ω → Measure ℝ} {u : ℝ} {L : ℝ≥0∞} (n : ℝ≥0) {ν : ℝ} {e : ι → ℝ} (hZ : AEMeasurable Z P)
  {g : ℕ → ℝ≥0∞} (he : Tendsto e l (𝓝 0)) (hB : IsTwoSidedConditionedBrownianProcess P B ν)

include hB

/-- A conditioned two-sided process lives on a probability space. -/
theorem isProbabilityMeasure_of_twoSidedConditioned : IsProbabilityMeasure P :=
  (Measure.isProbabilityMeasure_map_iff hB.1.1).1 hB.1.2.2.1

/-- The path pair of a conditioned two-sided process is almost everywhere measurable. -/
theorem aemeasurable_of_twoSidedConditioned : AEMeasurable B P :=
  (hB.1.1.prodMk hB.2.1.1).congr (by simp)

omit hB

/-- Equal joint input laws give equal expectations of every a.e.-measurable input functional. -/
theorem lintegral_reflectionInput_eq_of_law {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {pair : Ω → (BrownianPath × BrownianPath) × Measure ℝ} {pair' : Ω' → (BrownianPath × BrownianPath) × Measure ℝ} (hpair : AEMeasurable pair P) (hpair' : AEMeasurable pair' P') (hLaw : P.map pair = P'.map pair') {F : (BrownianPath × BrownianPath) × Measure ℝ → ℝ≥0∞} (hF : AEMeasurable F (P.map pair)) :
     ∫⁻ ω, F (pair ω) ∂P  = ∫⁻ ω, F (pair' ω) ∂P' := by
  rw [← lintegral_map' hF hpair, ← lintegral_map' (hLaw ▸ hF) hpair', hLaw]

/-- The joined two-sided value is a measurable function of the signed time. -/
theorem measurable_twoSidedConditionedValue {Ω : Type*}
    (B : Ω → BrownianPath × BrownianPath) (ω : Ω) :
    Measurable (twoSidedConditionedValue B ω) := by
  have h1  :=
    (B ω).1.continuous.comp continuous_real_toNNReal
  rw [show twoSidedConditionedValue B ω = fun s =>
      if 0 ≤ s then (B ω).1 (Real.toNNReal s) else (B ω).2 (Real.toNNReal (-s)) by
      funext s
      unfold twoSidedConditionedValue
      by_cases hs : 0 ≤ s
      · simp only [hs, dite_true, ite_true, Real.toNNReal_of_nonneg hs]
        rfl
      · have hs' : 0 ≤ -s := by linarith
        simp only [hs, dite_false, ite_false, Real.toNNReal_of_nonneg hs']
        rfl]
  exact Measurable.ite (by measurability) h1.measurable
    (by fun_prop)

/-- A nonzero lateral measure gives a strictly positive reflection mass. -/
theorem twoSidedReflectionMass_pos_of_ne_zero {Ω : Type*} {γ : ℝ} {B : Ω → BrownianPath × BrownianPath} {Z : Ω → Measure ℝ} {ω : Ω} (hZ : Z ω ≠ 0) :
    0 < twoSidedReflectionMass γ B Z ω := by
  unfold twoSidedReflectionMass
  rw [lintegral_pos_iff_support (show Measurable  fun s => ENNReal.ofReal (Real.exp (γ * _))  from ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
                                   (measurable_const.mul (measurable_twoSidedConditionedValue ..))))]
  have hsupp : Function.support
      (fun s => ENNReal.ofReal (Real.exp (γ * twoSidedConditionedValue B ω s))) = univ := by
    ext s
    simp [Real.exp_pos]
  simp_all

/-- A power of order `t ≤ u` is controlled by `1 + x ^ u`. -/
theorem ennreal_rpow_le_one_add_rpow {x : ℝ≥0∞} {t : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) :
    x ^ t ≤ 1 + x ^ u := by
  rcases le_or_gt x 1 with hx | hx
  · exact (ENNReal.rpow_le_one hx ht).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le hx.le htu).trans le_add_self

include ha he

/-- A positive finite base raised to a vanishing exponent tends to one. -/
theorem tendsto_ennreal_rpow_nhds_one (ha' : a < ⊤) :
    Tendsto (fun i => a ^ e i) l (𝓝 1) := by
  have hreal  := ENNReal.toReal_pos ha.ne' ha'.ne
  rw [show (fun i => a ^ e i) = fun i => ENNReal.ofReal (a.toReal ^ e i) by
      simp [← ENNReal.ofReal_rpow_of_pos hreal, ENNReal.ofReal_toReal ha'.ne]]
  have hc  :=
    (Real.continuousAt_const_rpow hreal.ne').tendsto.comp he
  rw [Real.rpow_zero] at hc
  have h := (ENNReal.continuous_ofReal.tendsto 1).comp hc
  rw [ENNReal.ofReal_one] at h
  assumption

/-- Powers of order `e i → 0` of quantities squeezed between two positive finite bounds tend to
one. -/
theorem tendsto_ennreal_rpow_of_squeeze (hb : b < ⊤) {f : ι → ℝ≥0∞} (he0 : ∀ᶠ i in l, 0 ≤ e i) (hf : ∀ᶠ i in l, a ≤ f i ∧ f i ≤ b) :
    Tendsto (fun i => f i ^ e i) l (𝓝 1) := by
  rcases l.eq_or_neBot with hl | hl
  · simp_all
  obtain ⟨i, hi⟩ := (hf.mono fun i hi => hi.1.trans hi.2).exists
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_ennreal_rpow_nhds_one ha he (lt_of_le_of_lt hi hb))
    (tendsto_ennreal_rpow_nhds_one (ha.trans_le hi) he hb)
  · filter_upwards [he0, hf] with i hi0 hfi
    exact ENNReal.rpow_le_rpow hfi.1 hi0
  · filter_upwards [he0, hf] with i hi0 hfi
    exact ENNReal.rpow_le_rpow hfi.2 hi0

omit ha he

/-- On an ordered coupling transplanted next to a lateral measure, small-power reflection moments
tend to one at the zero-drift endpoint. The inputs are one positive moment at zero drift and
almost-sure nonvanishing of the lateral measure; the domination is `1 + J_0 ^ u`. -/
theorem coupling_zeroDrift_rpow_tendsto_one {Ωc : Type*} [MeasurableSpace Ωc] {Pc : Measure Ωc} [IsProbabilityMeasure Pc] {Bc : ℝ → Ωc → BrownianPath × BrownianPath} (hcoup : IsOrderedTwoSidedConditionedCoupling Pc Bc) (hγ : 0 < γ) (hZ : IsLateralGMCOf P γ Z) (hZpos : ∀ᵐ ω ∂P, Z ω ≠ 0) (hu : 0 < u) (hmom : (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ (fun ω  => Bc 0 ω.1)
      (fun ω => Z ω.2) ω) u ∂(Pc.prod P)) < ⊤) {e : ℝ → ℝ} (he : Tendsto e (𝓝[>] 0) (𝓝 0)) (he0 : ∀ ν, 0 < ν → 0 ≤ e ν) :
    Tendsto (fun ν => ∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ
      (fun ω  => Bc ν ω.1) (fun ω => Z ω.2) ω) (e ν) ∂(Pc.prod P))
      (𝓝[>] 0) (𝓝 1) := by
  have hP  := hZ.2.2.1
  let J (ν : ℝ) (ω : Ωc × Ω) := twoSidedReflectionMass γ (fun ω  => Bc ν ω.1) (fun ω => Z ω.2) ω
  have hfst := (measurePreserving_fst (μ := Pc) (ν := P)).quasiMeasurePreserving
  have hsnd := (measurePreserving_snd (μ := Pc) (ν := P)).quasiMeasurePreserving
  -- the coupling order, read on the product carrier
  have hord : ∀ᵐ ω ∂(Pc.prod P), ∀ ν ν' : ℝ, 0 ≤ ν → ν ≤ ν' → J ν' ω ≤ J ν ω := by
    filter_upwards [hfst.ae (hcoup.2.mono fun x hx => hx.1)] with ω hω ν ν' hν hνν'
    apply lintegral_mono
    intro s
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hγ.le
    unfold twoSidedConditionedValue
    grind
  -- measurability of every reflection mass with nonnegative drift
  have hJm (ν : ℝ) : 0 ≤ ν → AEMeasurable (J ν) (Pc.prod P) := by
    intro hν
    have hpair  :=
      ((aemeasurable_of_twoSidedConditioned (hcoup.1 ν hν)).comp_quasiMeasurePreserving hfst).prodMk
        (hZ.2.2.2.1.comp_quasiMeasurePreserving hsnd)
    exact (aemeasurable_reflectionMassInput_map_of_locallyFinite   γ hpair (by
        have h : ∀ᵐ ω ∂P, LocallyFiniteOnTranslationWindows (Z ω) := by
          filter_upwards [hZ.2.2.2.2.1] with ω hω
          intro n
          bound
        exact hsnd.ae (p := fun x => LocallyFiniteOnTranslationWindows _) h)).comp_aemeasurable hpair
  -- finiteness at zero drift and positivity at drift one
  have hfin : ∀ᵐ ω ∂(Pc.prod P), J 0 ω < ⊤ := by
    filter_upwards [ae_lt_top' ((ENNReal.continuous_rpow_const.measurable).comp_aemeasurable (hJm 0 le_rfl)) hmom.ne] with ω hω
    exact lt_top_iff_ne_top.mpr fun htop => by
      simp_all
  have hIoo : ∀ᶠ ν in 𝓝[>] (0 : ℝ), ν ∈ Ioo _ 1 :=
    Ioo_mem_nhdsGT (by positivity)
  have hsmall : ∀ᶠ ν in _, 0 < ν ∧ ν < 1 ∧ e ν ≤ u :=
    (hIoo.and (he.eventually (eventually_le_nhds hu))).mono fun ν hν =>
      ⟨hν.1.1, hν.1.2, hν.2⟩
  have hlim := tendsto_lintegral_filter_of_dominated_convergence'
      
     _
    (hsmall.mono fun ν hν =>
      (ENNReal.continuous_rpow_const.measurable).comp_aemeasurable (hJm ν hν.1.le))
    (hsmall.mono fun ν hν => by
      filter_upwards [hord] with ω hω
      exact (ENNReal.rpow_le_rpow (hω 0 ν le_rfl hν.1.le) (he0 ν hν.1)).trans
        (ennreal_rpow_le_one_add_rpow (he0 ν hν.1) hν.2.2))
    (by
      rw [lintegral_add_left measurable_const]
      simp only [lintegral_const, measure_univ, mul_one]
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hmom.ne⟩)
    (by
      filter_upwards [hord, hfin, (by
          filter_upwards [hsnd.ae hZpos] with ω hω
          exact twoSidedReflectionMass_pos_of_ne_zero (γ := γ) (B := fun ω  => Bc 1 ω.1) (Z := fun ω => Z ω.2) (ω := ω) hω)] with ω hω h0 h1
      apply tendsto_ennreal_rpow_of_squeeze h1 he h0 (eventually_nhdsWithin_of_forall fun ν => he0 ν)
      filter_upwards [hsmall] with ν hν
      exact ⟨hω ν 1 hν.1.le hν.2.1.le, hω 0 ν le_rfl hν.1.le⟩)
  aesop

/-- Reflection of a measure on the line is a measurable operation. -/
theorem measurable_measure_map_neg :
    Measurable  fun μ : Measure ℝ => μ.map  fun s  => -s   :=
  Measure.measurable_map _ measurable_neg

/-- Interval masses of the reflected measure. -/
theorem measure_map_neg_Ioc (μ : Measure ℝ) (a b : ℝ) :
    (μ.map  fun s  => -s ) (Ioc a b) = μ (Ico (-b) (-a)) := by
  simp [Measure.map_apply measurable_neg measurableSet_Ioc]

/-- At the origin the two-sided value is the first entrance path at time zero. -/
theorem twoSidedConditionedValue_zero {Ω : Type*} (B : Ω → BrownianPath × BrownianPath)
    (ω : Ω) :
    twoSidedConditionedValue B ω 0 = (B ω).1 0 := by
  simp only [twoSidedConditionedValue, le_refl, dite_true]
  rfl

include hZ

/-- A half-line block is almost everywhere measurable as soon as the path and measure are, and the
measure is almost surely finite on bounded intervals. -/
theorem positiveLateralBlock_aemeasurable_of_finite {B : Ω → BrownianPath} (hB : AEMeasurable B P) (hfin : ∀ᵐ ω ∂P, ∀ a b , Z ω (Ioc a b) < ⊤) :
    AEMeasurable (fun ω => positiveLateralBlock γ n (B ω) (Z ω)) P := by
  let I  := Ioc (n : ℝ) ((n : ℝ) + 1)
  let f (z : BrownianPath × ℝ) := ENNReal.ofReal (Real.exp (γ * z.1 (Real.toNNReal z.2)))
  have hf : Measurable f := by
    fun_prop
  apply ((measurable_lintegral_finiteMeasure_parameter hf).comp_aemeasurable (hB.prodMk ((measurable_finiteRestrictionOnSet measurableSet_Ioc).comp_aemeasurable hZ))).congr
  filter_upwards [hfin] with ω hω
  have hI : Z ω I < ⊤ := hω ..
  change  ∫⁻ s, f (B ω, s) ∂(finiteRestrictionOnSet I _ : Measure ℝ)  = _
  rw [show (finiteRestrictionOnSet .. : Measure ℝ) = (Z ω).restrict I by simp [finiteRestrictionOnSet, hI]]
  rfl

/-- The same for the whole half-line mass. -/
theorem positiveLateralMass_aemeasurable_of_finite {B : Ω → BrownianPath} (hB : AEMeasurable B P) (hfin : ∀ᵐ ω ∂P, ∀ a b , Z ω (Ioc a b) < ⊤) :
    AEMeasurable (fun ω => positiveLateralMass γ (B ω) (Z ω)) P := by
  have hm : AEMeasurable (fun ω => ∑' n : ℕ, _) P :=
    AEMeasurable.tsum fun n  =>
     positiveLateralBlock_aemeasurable_of_finite γ n hZ hB hfin
  exact hm.congr (ae_of_all _ fun ω => (positiveLateralMass_eq_tsum_blocks ..).symm)

omit hZ

include hq0 in
/-- Countable subadditivity of `x ↦ x ^ q` for `0 < q ≤ 1`. -/
theorem ennreal_tsum_rpow_le {a : ι → ℝ≥0∞} (hq1 : q ≤ 1) :
    (∑' i, a i) ^ q ≤ ∑' i, a i ^ q := by
  calc _ ≤ ((∑' i, a i ^ q) ^ (1 / q)) ^ q := ENNReal.rpow_le_rpow (by
      rw [ENNReal.tsum_eq_iSup_sum]
      refine iSup_le fun s => ?_
      exact Eq.trans_le (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]) (ENNReal.rpow_le_rpow ((show (∑ i ∈ s, a i) ^ q ≤ ∑ i ∈ s, a i ^ q by
          classical
          induction s using Finset.induction_on with
          | empty => simp [ENNReal.zero_rpow_of_pos hq0]
          | @insert i s hi ih =>
            rw [Finset.sum_insert hi, Finset.sum_insert hi]
            exact (ENNReal.rpow_add_le_add_rpow _ _ hq0.le hq1).trans (add_le_add le_rfl ih)).trans (ENNReal.sum_le_tsum s)) (one_div_nonneg.mpr hq0.le))) hq0.le
    _ = ∑' i, a i ^ q := by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]

/-- A sum of three terms raised to a nonnegative power. -/
theorem ennreal_add3_rpow_le {c : ℝ≥0∞} (hq : 0 ≤ q) :
    (a + b + c) ^ q ≤ 3 ^ q * (a ^ q + b ^ q + c ^ q) := by
  let m := max a (max b c)
  calc (a + b + c) ^ q ≤ 3 ^ q * m ^ q := (ENNReal.rpow_le_rpow ((add_le_add (add_le_add (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))) ((le_max_right _ _).trans (le_max_right _ _))).trans_eq (by ring)) hq).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hq)
    _ ≤ 3 ^ q * (a ^ q + b ^ q + c ^ q) := mul_le_mul_right (by
      rcases le_total b c with hbc | hbc
      · rcases le_total a c with hac | hac
        · aesop
        simp [show m = a by grind, add_assoc]
      · rcases le_total a b with hab | hab
        · rw [show m = b by grind]
          exact le_add_self.trans le_self_add
        simp [show m = a by grind, add_assoc]) _

/-- Hölder separates the block envelope into a one-time exponential moment and a unit-increment
exponential moment, with conjugate exponents `r` and `r / (r - 1)`. -/
theorem positiveBlockEnvelope_lintegral_le (Q : Measure BrownianPath) {θ r : ℝ} (hθ : 0 ≤ θ) (hr : 1 < r) :
     ∫⁻ p, positiveBlockEnvelope θ n p ∂Q  ≤
      (∫⁻ p, ENNReal.ofReal (Real.exp (r * θ * p n)) ∂Q) ^ (1 / r) *
        (∫⁻ p, ENNReal.ofReal (Real.exp (r / (r - 1) * θ *
          brownianUnitNorm (brownianShiftPath n p))) ∂Q) ^ ((r - 1) / r) := by
  have hr1  := sub_pos.mpr hr
  have hsplit (p : BrownianPath) : positiveBlockEnvelope θ n p =
       ENNReal.ofReal (Real.exp (r * θ * p n))  ^ (1 / r) *
         ENNReal.ofReal (Real.exp (r / (r - 1) * θ *
          brownianUnitNorm (brownianShiftPath n p)))  ^ ((r - 1) / r) := by
    rw [ennreal_exp_rpow, ennreal_exp_rpow, ← ENNReal.ofReal_mul (by positivity),
      ← Real.exp_add, positiveBlockEnvelope, abs_of_nonneg hθ]
    field_simp
  exact (lintegral_congr hsplit).trans_le (ENNReal.lintegral_mul_norm_pow_le (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
                                            (measurable_const.mul (ContinuousMap.measurable_eval n)))).aemeasurable (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
                                                (continuous_brownianUnitNorm.comp (continuous_brownianShiftPath.comp (continuous_const.prodMk continuous_id))).measurable))).aemeasurable (one_div_nonneg.mpr (lt_trans zero_lt_one hr).le)
   (by positivity) (by grind))

/-- The block sum controlling a half-line moment of order `q`, by subadditivity for `q ≤ 1` and
by infinite Minkowski for `q > 1`. -/
def halfLineBlockBound (q : ℝ) (L : ℝ≥0∞) (g : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  if q ≤ 1 then L * ∑' n, g n else (∑' n, (g n * L) ^ (1 / q)) ^ q

include hq0

include hZ hγ in
/-- Half-line moments from block envelopes, for every positive order. -/
theorem positiveLateralMass_rpow_lintegral_le_blockBound {B : Ω → BrownianPath} (hB : AEMeasurable B P) (hfin : ∀ᵐ ω ∂P, ∀ a b , Z ω (Ioc a b) < ⊤) (hi : IndepFun B Z P) (hL : ∀ n : ℕ,  ∫⁻ ω,  Z ω (Ioc n (n + 1))  ^ q ∂P  ≤ L) (hg : ∀ n : ℕ,  ∫⁻ ω, positiveBlockEnvelope (q * γ) n (B ω) ∂P  ≤ g n) :
     ∫⁻ ω,  positiveLateralMass γ (B ω) (Z ω)  ^ q ∂P  ≤ halfLineBlockBound q L g := by
  unfold halfLineBlockBound
  split_ifs with hq1
  · calc  ∫⁻ ω,  positiveLateralMass γ (B ω) (Z ω)  ^ q ∂P  ≤ ∑' n : ℕ, ∫⁻ ω,  positiveLateralBlock γ n (B ω) (Z ω)  ^ q ∂P := LE.le.trans_eq (by
            apply lintegral_mono
            intro ω
            grind [positiveLateralMass_eq_tsum_blocks, ennreal_tsum_rpow_le]) (lintegral_tsum fun n => (ENNReal.continuous_rpow_const.measurable).comp_aemeasurable
            (positiveLateralBlock_aemeasurable_of_finite γ n hZ hB hfin))
      _ ≤ ∑' n : ℕ, g n * L := by
          apply ENNReal.tsum_le_tsum
          intro n
          refine (positiveLateralBlock_moment_le_independent_envelope γ q hγ hq0.le n hB hZ hi).trans (mul_le_mul' (hg n) ?_)
          bound
      _ = _ := by rw [ENNReal.tsum_mul_right, mul_comm]
  · have hq1 :=  le_of_lt (not_le.mp hq1) 
    have hq0  := lt_of_lt_of_le zero_lt_one hq1
    exact (Eq.trans_le (by simp only [positiveLateralMass_eq_tsum_blocks]) (lintegral_tsum_rpow_le_root_moments_power  _ q hq1 fun n => positiveLateralBlock_aemeasurable_of_finite γ n hZ hB hfin)).trans (ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun n => ENNReal.rpow_le_rpow ((show ∀ n : ℕ,  ∫⁻ ω,  positiveLateralBlock γ n _ _  ^ q ∂P  ≤ g n * L by
                                  intro n
                                  refine (positiveLateralBlock_moment_le_independent_envelope γ q hγ hq0.le n hB hZ hi).trans (mul_le_mul' (hg n) ?_)
                                  bound) n) (one_div_nonneg.mpr hq0.le)) hq0.le)

/-- The block bound is finite when the lateral bound is finite and the envelopes are summable
(order at most one), or their `q`th roots are summable (order above one). -/
theorem halfLineBlockBound_lt_top (hL : L < ⊤) (hg : q ≤ 1 → ∑' n, g n < ⊤) (hgroot : 1 < q → ∑' n, g n ^ (1 / q) < ⊤) :
    halfLineBlockBound q L g < ⊤ := by
  unfold halfLineBlockBound
  split_ifs with hq1
  · apply ENNReal.mul_lt_top <;> grind
  · apply ENNReal.rpow_lt_top_of_nonneg hq0.le
    have hsplit n : _ = g n ^ (1 / q) * L ^ (1 / q) := ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le)
    simp_rw [hsplit, ENNReal.tsum_mul_right]
    exact (ENNReal.mul_lt_top (hgroot (lt_of_not_ge hq1))
      (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq0.le) hL.ne)).ne

include hγ

/-- Two-sided reflection moments from half-line envelopes of the two paths. -/
theorem twoSidedReflectionMass_rpow_lintegral_le_blockBound (hB : AEMeasurable B P) (hZm : AEMeasurable Z P) (hZfin : ∀ᵐ ω ∂P, ∀ a b , Z ω (Icc a b) < ⊤) (hZ0 : ∀ᵐ ω ∂P, Z ω {0} = 0) (hInd : IndepFun B Z P) (hL : ∀ a ,  ∫⁻ ω,  Z ω (Icc a (a + 1))  ^ q ∂P  ≤ L) (hg₁ : ∀ n : ℕ,  ∫⁻ ω, positiveBlockEnvelope (q * γ) n (B ω).1 ∂P  ≤ g n) (hg₂ : ∀ n : ℕ,  ∫⁻ ω, positiveBlockEnvelope (q * γ) n (B ω).2 ∂P  ≤ g n) :
     ∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ B Z ω) q ∂P  ≤
      3 ^ q * (halfLineBlockBound q L g + halfLineBlockBound q L g) := by
  let Z' (ω : Ω) := (Z ω).map fun s  => -s
  have hB₁  := measurable_fst.comp_aemeasurable hB
  have hfin₁ : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Ioc a b) < ⊤ := by
    filter_upwards [hZfin] with ω hω a b
    exact lt_of_le_of_lt (measure_mono Ioc_subset_Icc_self) (hω ..)
  calc _
      ≤ ∫⁻ ω, 3 ^ q * ( positiveLateralMass γ (B ω).1 (Z ω)  ^ q +
           positiveLateralMass γ (B ω).2 (Z' ω)  ^ q) ∂P := by
        apply lintegral_mono_ae
        filter_upwards [hZ0] with ω hω
        rw [show ∀ (γ : ℝ) (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ) (ω : Ω), twoSidedReflectionMass γ B Z ω = ENNReal.ofReal _ * Z ω _ + positiveLateralMass γ (B ω).1 _ + positiveLateralMass γ _ _ by
            intro γ B Z ω
            let f (s : ℝ) := ENNReal.ofReal (Real.exp (γ * twoSidedConditionedValue B ω s))
            calc _ = ∫⁻ s in univ, f s ∂ Z ω  := by
                  rw [Measure.restrict_univ]
                  rfl
              _ = ∫⁻ s in Iio 0 ∪ ({0} ∪ Ioi 0), f s ∂ Z ω  := by simp
              _ = ∫⁻ s in Iio 0, f s ∂ Z ω  + (∫⁻ s in {0}, f s ∂ Z ω  + ∫⁻ s in Ioi 0, f s ∂ Z ω ) := by
                  rw [lintegral_union (by measurability) (by simp),
                    lintegral_union measurableSet_Ioi (by simp)]
              _ = _ := by
                  rw [show ∫⁻ s in Iio 0, f s ∂ Z ω  =
                positiveLateralMass γ (B ω).2 ((Z ω).map fun s : ℝ => -s) by
                      unfold positiveLateralMass
                      rw [setLIntegral_map measurableSet_Ioi (by fun_prop)
                        measurable_neg, show (fun s : ℝ => -s) ⁻¹' Ioi (0 : ℝ) = Iio 0 by simp]
                      refine setLIntegral_congr_fun measurableSet_Iio ?_
                      intro x hx
                      simp only [f, show twoSidedConditionedValue B ω x = (B ω).2 (Real.toNNReal (-x)) by
                          have h  := not_le.mpr (mem_Iio.mp hx)
                          have h' : 0 ≤ -x := by linarith
                          simp only [twoSidedConditionedValue, h, dite_false, Real.toNNReal_of_nonneg h']
                          rfl], show ∫⁻ s in {0}, f s ∂ Z ω  =
                ENNReal.ofReal (Real.exp (γ * (B ω).1 0)) * Z ω {0} by
                      grind [lintegral_singleton, twoSidedConditionedValue_zero], show ∫⁻ s in Ioi 0, f s ∂ Z ω  = positiveLateralMass γ (B ω).1 .. by
                      unfold positiveLateralMass
                      refine setLIntegral_congr_fun measurableSet_Ioi ?_
                      intro x hx
                      simp only [f, show twoSidedConditionedValue B ω x = (B ω).1 (Real.toNNReal x) by
                          have h  := (mem_Ioi.mp hx).le
                          simp only [twoSidedConditionedValue, h, dite_true, Real.toNNReal_of_nonneg h]
                          rfl]]
                  ac_rfl, hω, mul_zero, zero_add]
        calc (positiveLateralMass γ (B ω).1 (Z ω) + positiveLateralMass γ (B ω).2 (Z' ω)) ^ q
            = (0 + positiveLateralMass γ (B ω).1 (Z ω) +
                positiveLateralMass γ (B ω).2 (Z' ω)) ^ q := by simp
          _ ≤ _ := (ennreal_add3_rpow_le hq0.le).trans_eq (by simp_all)
    _ ≤ _ := Eq.trans_le (by
          rw [lintegral_const_mul' _ _ (by simp)]
          congr 1
          exact lintegral_add_left' ((ENNReal.continuous_rpow_const.measurable).comp_aemeasurable
            (positiveLateralMass_aemeasurable_of_finite   γ hZm hB₁ hfin₁)) _) (mul_le_mul_right (add_le_add (positiveLateralMass_rpow_lintegral_le_blockBound       γ hγ hq0 hZm hB₁ hfin₁ (hInd.comp measurable_fst measurable_id) (by
                              intro n
                              refine le_trans (lintegral_mono fun ω => ?_) (hL n)
                              grind [ENNReal.rpow_le_rpow, measure_mono]) hg₁) (positiveLateralMass_rpow_lintegral_le_blockBound    (Z := Z') (L := L) (g := g) γ hγ hq0 (measurable_measure_map_neg.comp_aemeasurable hZm) (measurable_snd.comp_aemeasurable hB) (by
                                  filter_upwards [hZfin] with ω hω a b
                                  rw [measure_map_neg_Ioc]
                                  exact lt_of_le_of_lt (measure_mono Ico_subset_Icc_self) (hω ..)) (hInd.comp measurable_snd measurable_measure_map_neg) (by
                                  intro n
                                  refine le_trans (lintegral_mono fun ω => ?_) (hL (-(n + 1)))
                                  grind [measure_map_neg_Ioc, ENNReal.rpow_le_rpow, measure_mono]) hg₂)) _)

end DOZZ.Proofs
