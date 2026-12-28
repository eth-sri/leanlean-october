module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import DOZZ.Brownian.Reflection.Moments
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Brownian.Reflection.PositiveFinite
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import DOZZ.Brownian.ConditionedFDDUniqueness
import Mathlib.Topology.Hom.ContinuousEval
import DOZZ.Brownian.LastExitShiftLaw
import DOZZ.Brownian.LateralTranslation
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import DOZZ.Brownian.Reflection.MassBlocks
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.FourPoint.FourPointSExp

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace DOZZ.Proofs

variable {Ω : Type*} {x d : ℝ≥0∞} (hx0 : 0 < x) (hx : x < ⊤) {w : ℝ}
  (B : Ω → BrownianPath × BrownianPath) {q : ℝ} (hd : d < ⊤) (Z : Ω → Measure ℝ) {p : ℝ}
  (hp : 0 < p) (ω : Ω)

include hx0 hx hd hp

/-- Concavity increment for subunit powers: `(x + d)^p ≤ x^p + p d x^{p-1}`. -/
theorem ennreal_rpow_add_le_of_le_one (hp1 : p ≤ 1) :
    (x + d) ^ p ≤ x ^ p + ENNReal.ofReal p * d * x ^ (p - 1) := by
  obtain ⟨a, ha, rfl⟩ : ∃ a , 0 < a ∧ x = ENNReal.ofReal a :=
    ⟨x.toReal, ENNReal.toReal_pos hx0.ne' hx.ne, (ENNReal.ofReal_toReal hx.ne).symm⟩
  obtain ⟨e, he, rfl⟩ : ∃ e , 0 ≤ e ∧ d = ENNReal.ofReal e :=
    ⟨d.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hd.ne).symm⟩
  rw [show (ENNReal.ofReal a + ENNReal.ofReal e) ^ p = ENNReal.ofReal _ by
      rw [← ENNReal.ofReal_add ha.le he]
      exact ENNReal.ofReal_rpow_of_pos (by positivity), show ENNReal.ofReal a ^ p + ENNReal.ofReal p * ENNReal.ofReal e * ENNReal.ofReal a ^ (p - 1)
      = ENNReal.ofReal (a ^ p + p * e * a ^ (p - 1)) by
      grind [ENNReal.ofReal_add, Real.rpow_nonneg, mul_nonneg, ENNReal.ofReal_mul, ENNReal.ofReal_rpow_of_pos]]
  apply ENNReal.ofReal_le_ofReal
  linarith [real_rpow_add_increment_le_subunit ha he hp hp1]

omit hp

/-- Convexity increment for superunit powers: `(x + d)^p ≤ x^p + p d (x + d)^{p-1}`. -/
theorem ennreal_rpow_add_le_of_one_le (hp1 : 1 ≤ p) :
    (x + d) ^ p ≤ x ^ p + ENNReal.ofReal p * d * (x + d) ^ (p - 1) := by
  obtain ⟨a, ha', rfl⟩ : ∃ a , 0 < a ∧ x = ENNReal.ofReal a :=
    ⟨x.toReal, ENNReal.toReal_pos hx0.ne' hx.ne, (ENNReal.ofReal_toReal hx.ne).symm⟩
  obtain ⟨e, he, rfl⟩ : ∃ e , 0 ≤ e ∧ d = ENNReal.ofReal e :=
    ⟨d.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hd.ne).symm⟩
  have hp0 : 0 ≤ p := by positivity
  rw [show (ENNReal.ofReal a + ENNReal.ofReal e) ^ p = ENNReal.ofReal _ by
      rw [← ENNReal.ofReal_add ha'.le he]
      exact ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0, show ENNReal.ofReal a ^ p + ENNReal.ofReal p * ENNReal.ofReal e *
        (ENNReal.ofReal a + ENNReal.ofReal e) ^ (p - 1)
      = ENNReal.ofReal (a ^ p + p * e * (a + e) ^ (p - 1)) by
      rw [← ENNReal.ofReal_add ha'.le he,
        ENNReal.ofReal_add (by positivity)
          (mul_nonneg (mul_nonneg hp0 he) (Real.rpow_nonneg (by positivity) _)),
        ENNReal.ofReal_mul (mul_nonneg hp0 he), ENNReal.ofReal_mul hp0,
        ENNReal.ofReal_rpow_of_nonneg ha'.le hp0, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]]
  apply ENNReal.ofReal_le_ofReal
  linarith [ show (a + e) ^ p - a ^ p ≤ p * e * (a + e) ^ (p - 1) by
      let y := a + e
      let t := e / y
      have hy : 0 < y := by positivity
      have htx : t ≤ 1 := by
        bound
      have hs : -1 ≤ -t := by linarith
      have hxform : a = y * (1 - t) := by
        grind
      have hbern := one_add_mul_self_le_rpow_one_add  hs hp1
      have hbern' : 1 - p * t ≤ (1 - t) ^ p := by
        grind
      have hsub : _ - a ^ p ≤ y ^ p - _ * (1 - _) :=
        sub_le_sub_left (by
          rw [show a ^ p = y ^ p * (1 - t) ^ p by grind [Real.mul_rpow]]
          gcongr) _
      exact Eq.trans_le (by rfl) (hsub.trans_eq (by
    rw [Real.rpow_sub hy ..]
    dsimp [t]
    field_simp
    simp)) ]

omit hx0 hx hd

/-- The retained cut mass never exceeds the full mass. -/
theorem twoSidedReflectionCutMass_le_mass (γ c : ℝ) :
    twoSidedReflectionCutMass γ c B Z ω ≤ twoSidedReflectionMass γ B Z ω := by
  refine lintegral_mono fun s => ?_
  beta_reduce
  split_ifs
  · simp
  positivity

/-- The retained cut mass contains the initial positive unit block. -/
theorem initialUnitBlockMass_le_cutMass (γ c : ℝ) :
    initialUnitBlockMass γ (B ω).1 (Z ω) ≤ twoSidedReflectionCutMass γ c B Z ω := by
  refine lintegral_mono fun t => ?_
  beta_reduce
  by_cases ht : 0 ≤ t ∧ t ≤ 1
  · simp only [ht, (neg_nonpos.mpr (NNReal.coe_nonneg _)).trans ht.1, and_self, dite_true, ite_true, twoSidedConditionedValue]
    simp
  · simp [ht]

/-- The joined value of a pair of entrance paths is jointly measurable in the pair and the signed
time. -/
theorem measurable_uncurry_reflectionPairValue :
    Measurable (Function.uncurry reflectionPairValue) := by
  classical
  let pos (z : (BrownianPath × BrownianPath) × ℝ) := z.1.1 ⟨max z.2 0, by positivity⟩
  let neg (z : (BrownianPath × BrownianPath) × ℝ) := z.1.2 ⟨max (-z.2) 0, by positivity⟩
  have hpos : Measurable pos := by
    fun_prop
  have hneg : Measurable neg := by
    fun_prop
  convert  Measurable.ite (measurableSet_le measurable_const measurable_snd) hpos hneg  using 1
  funext z
  change (if hs : 0 ≤ z.2 then z.1.1 _ else z.1.2 ⟨-z.2, by linarith⟩) =
     if 0 ≤ z.2 then _ else _ 
  grind

/-- The cut integrand: the exponential of the joined value, kept only to the right of `-L`, where
`L` is the last exit time of the negative-side path from `-c`. -/
def reflectionCutIntegrand (γ c : ℝ)
    (z : (BrownianPath × BrownianPath) × ℝ) : ℝ≥0∞ :=
  if -((negativeLastExitTime z.1.2 c : ℝ)) ≤ z.2 then
    ENNReal.ofReal (Real.exp (γ * reflectionPairValue z.1 z.2)) else 0

/-- The contribution of one finite translation shell to the cut mass. -/
def reflectionCutShell (γ c : ℝ) (n : ℕ)
    (z : (BrownianPath × BrownianPath) × Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ s, reflectionCutIntegrand γ c (z.1, s) ∂
    (finiteRestrictionOnSet (translationShell n) z.2 : Measure ℝ)

/-- Integrating against a measure that is finite on every translation shell is the sum of the
integrals against the finite restrictions to the shells. -/
theorem lintegral_eq_tsum_finiteRestrictionOnSet_translationShell (f : ℝ → ℝ≥0∞) {μ : Measure ℝ} (hfin : ∀ n , μ (translationShell n) < ⊤) :
    ∫⁻ s, f s ∂μ =
      ∑' n , ∫⁻ s, f s ∂ finiteRestrictionOnSet (translationShell n) μ  := by
  have hshell n :  finiteRestrictionOnSet (translationShell n) μ  =
      μ.restrict (translationShell n) := by
    simp [finiteRestrictionOnSet, hfin n]
  have hdecomp : Measure.sum (fun n => μ.restrict (translationShell n)) = μ := by
    rw [← Measure.restrict_iUnion translationShell_pairwise_disjoint
      measurableSet_translationShell, translationShell_iUnion,
      Measure.restrict_univ]
  calc _
      = ∫⁻ s, f s ∂Measure.sum  fun n => μ.restrict (translationShell n)  := by
        grind
    _ = _ := (lintegral_sum_measure f _).trans (tsum_congr fun n => by grind)

/-- The cut mass is almost everywhere measurable for a.e.-measurable inputs whose lateral
measure is almost surely finite on bounded intervals. -/
theorem twoSidedReflectionCutMass_aemeasurable [MeasurableSpace Ω] {P : Measure Ω} (γ c : ℝ) (hB : AEMeasurable B P) (hZ : AEMeasurable Z P) (hfin : ∀ᵐ ω ∂P, ∀ a b , Z ω (Icc a b) < ⊤) :
    AEMeasurable (fun ω => twoSidedReflectionCutMass γ c B Z ω) P := by
  have hpair : AEMeasurable _ P := hB.prodMk hZ
  have hsum : AEMeasurable
      (fun ω => ∑' n , reflectionCutShell γ c n _) P :=
    AEMeasurable.tsum fun n =>
      (show Measurable (reflectionCutShell γ c n) by
      have hInt := measurable_lintegral_finiteMeasure_parameter
        (f := reflectionCutIntegrand γ c) (Measurable.ite (measurableSet_le (measurable_negativeLastExitTime_joint.comp
                                                                               (measurable_const.prodMk (measurable_snd.comp measurable_fst))).coe_nnreal_real.neg measurable_snd)
                                       (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_uncurry_reflectionPairValue)))
                                       measurable_const)
      have hrest : Measurable  fun z : (BrownianPath × BrownianPath) × Measure ℝ =>
          finiteRestrictionOnSet (translationShell n) z.2  :=
        (measurable_finiteRestrictionOnSet (measurableSet_translationShell n)).comp
          measurable_snd
      have hpair  :=
        measurable_fst.prodMk hrest
      exact hInt.comp hpair).comp_aemeasurable hpair
  refine hsum.congr ?_
  filter_upwards [hfin] with ω hω
  have hshell n  :=
    lt_of_le_of_lt (measure_mono (translationShell_subset_window n)) (hω ..)
  exact (lintegral_eq_tsum_finiteRestrictionOnSet_translationShell _ hshell).symm

/-- The discarded post-last-exit half-line mass has the moments of the entrance half-line mass of
the negative-side path. -/
theorem postLastExit_entranceMass_rpow_lintegral_eq [MeasurableSpace Ω] {P : Measure Ω} {ν γ c : ℝ} (hB : IsNegativeConditionedBrownianProcess P (fun ω => (B ω).2) ν) (hν : 0 < ν) (hc : 0 < c) (hZ : IsLateralGMCOf P γ Z) (hInd : IndepFun B Z P) :
     ∫⁻ ω,  positiveLateralMass γ (negativeConditionedPostLastExitPath c (B ω).2)
        (lastExitReflectedMeasure c B Z ω)  ^ q ∂P  =
      ∫⁻ ω,  positiveLateralMass γ (B ω).2 (Z ω)  ^ q ∂P := by
  have hlaw : P.map (fun ω => (negativeConditionedPostLastExitPath c (B ω).2, lastExitReflectedMeasure c B Z ω)) = P.map  fun ω => ((B ω).2, Z ω)  := by
      let D (ω : Ω) := (B ω).2
      let U (ω : Ω) := negativeConditionedPostLastExitPath c (D ω)
      let M  :=  lastExitReflectedMeasure c B Z 
      let  := hZ.2.2.1
      have hU : AEMeasurable U P := (measurable_negativeConditionedPostLastExitPath c).comp_aemeasurable hB.1
      have hUlaw : P.map U = P.map D := by
        change P.map (negativeConditionedPostLastExitPath c ∘ D) = _
        exact (AEMeasurable.map_map_of_aemeasurable
              (measurable_negativeConditionedPostLastExitPath c).aemeasurable hB.1).symm.trans (negativeConditioned_postLastExit_law hν hB.2 hc).2
      have hIndDZ : IndepFun D Z P := hInd.comp measurable_snd measurable_id
      have hTrans := lastExitReflectedMeasure_law_independent c hB.1 hZ hIndDZ
      have hM : AEMeasurable M P := hTrans.1
      have hUIndM : IndepFun U M P :=
        hTrans.2.2.comp (measurable_negativeConditionedPostLastExitPath c) measurable_id
      have hPairUM  :=
        (indepFun_iff_map_prod_eq_prod_map_map hU hM).1 hUIndM
      have hPairDZ  :=
        (indepFun_iff_map_prod_eq_prod_map_map hB.1 hZ.2.2.2.1).1 hIndDZ
      grind
  let pair₂ (ω : Ω) := ((B ω).2, Z ω)
  let F (z : BrownianPath × Measure ℝ) := positiveLateralMass γ z.1 z.2  ^ q
  have hpair₂ : AEMeasurable pair₂ P := hB.1.prodMk hZ.2.2.2.1
  have hF : AEMeasurable F _ :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
      (positiveLateralMass_aemeasurable_of_finite γ measurable_snd.aemeasurable measurable_fst.aemeasurable (by
      filter_upwards [ by
          refine (ae_map_iff hpair₂ (measurableSet_locallyFiniteOnTranslationWindows.preimage measurable_snd)).mpr ?_
          filter_upwards [hZ.2.2.2.2.1] with ω hω n
          exact hω .. ] with z hz a b
      obtain ⟨n, hn⟩ := exists_nat_ge (max |a| |b|)
      refine lt_of_le_of_lt (measure_mono ?_) (hz n)
      intro x hx
      constructor
      · grind
      grind))
  exact (rfl.trans (lintegral_map' (by measurability) (((measurable_negativeConditionedPostLastExitPath c).comp_aemeasurable hB.1).prodMk
                                                        (lastExitReflectedMeasure_law_independent c hB.1 hZ (hInd.comp measurable_snd measurable_id)).1)).symm).trans (Eq.trans (by grind) ((lintegral_map' hF hpair₂).trans rfl))

/-- The discarded post-last-exit mass, as a function of the sample. -/
def lastCutDiscardMass {Ω : Type*} (γ c : ℝ) (B : Ω → BrownianPath × BrownianPath)
    (Z : Ω → Measure ℝ) (ω : Ω) : ℝ≥0∞ :=
  positiveLateralMass γ (negativeConditionedPostLastExitPath c (B ω).2)
    (lastExitReflectedMeasure c B Z ω)

/-- The full mass is the retained cut mass plus `exp(-γ c)` times the discarded mass. -/
theorem twoSidedReflectionMass_eq_cut_add_discard (γ c : ℝ) :
    twoSidedReflectionMass γ B Z ω = twoSidedReflectionCutMass γ c B Z ω +
      ENNReal.ofReal (Real.exp (-γ * c)) * lastCutDiscardMass γ c B Z ω := by
  rw [show twoSidedReflectionMass .. = twoSidedReflectionCutMass γ c B Z ω + twoSidedReflectionTailMass γ c B Z ω by
      let b := - (negativeLastExitTime (B ω).2 c : ℝ) 
      let f (s : ℝ) := ENNReal.ofReal (Real.exp (γ * twoSidedConditionedValue B ω s))
      have hcut : twoSidedReflectionCutMass γ c B Z ω = ∫⁻ s in Ici b, f s ∂Z ω := by
        rw [← lintegral_indicator measurableSet_Ici]
        rfl
      have htail : twoSidedReflectionTailMass γ c B Z ω = ∫⁻ s in (Ici b)ᶜ, f s ∂Z ω := by
        rw [show (Ici b)ᶜ = Iio b by simp]
        rfl
      calc
        _ = ∫⁻ s in Ici b, f s ∂Z ω + ∫⁻ s in (Ici b)ᶜ, f s ∂Z ω := rfl.trans (lintegral_add_compl f measurableSet_Ici).symm
        _ = twoSidedReflectionCutMass .. + twoSidedReflectionTailMass .. := by
          grind,
    show twoSidedReflectionTailMass .. = ENNReal.ofReal _ * positiveLateralMass γ _ (lastExitReflectedMeasure ..) by
      let τ  := (negativeLastExitTime (B ω).2 c : ℝ)
      let g (s : ℝ) := -s - τ
      let φ (u : ℝ) := ENNReal.ofReal (Real.exp (γ *  negativeConditionedPostLastExitPath c (B ω).2
                         (Real.toNNReal u) ))
      have hφ : Measurable φ := by
        fun_prop
      have hpre : g ⁻¹' Ioi (0 : ℝ) = Iio (-τ) := by
        grind
      have hval s (hs : s ∈ Iio (-τ)) :
          ENNReal.ofReal (Real.exp (γ * twoSidedConditionedValue B ω s)) =
            ENNReal.ofReal (Real.exp (-γ * c)) * φ (g s) := by
        have hs0 : s < 0 := by
          have hτ : 0 ≤ τ := by positivity
          grind
        have htime : τ + Real.toNNReal (g s) = -s := by
          grind [Real.coe_toNNReal]
        have harg : negativeLastExitTime (B ω).2 c + Real.toNNReal (g s) =
            (⟨-s, by linarith⟩ : ℝ≥0) := by
          apply Subtype.ext
          assumption
        rw [show twoSidedConditionedValue B ω s = (B ω).2 ⟨-s, by linarith⟩ by grind [twoSidedConditionedValue]]
        change ENNReal.ofReal _ =
          ENNReal.ofReal _ *
            ENNReal.ofReal _
        rw [show negativeConditionedPostLastExitPath c (B ω).2 (Real.toNNReal (g s)) =
            (B ω).2 ⟨-s, by linarith⟩ + c by
            change (B ω).2 _ + c = _
            grind]
        have hexp : Real.exp (γ *  (B ω).2 ⟨-s, by linarith⟩ ) =
            Real.exp (-γ * c) * Real.exp (γ * ((B ω).2 ⟨-s, by linarith⟩ + c)) := by
          rw [show γ * (B ω).2 ⟨-s, by linarith⟩ =
             -γ * c  + γ * ((B ω).2 ⟨-s, by linarith⟩ + c) by ring, Real.exp_add]
        grind [ENNReal.ofReal_mul, Real.exp_nonneg]
      have hmap : ∫⁻ u in Ioi (0 : ℝ), _ ∂(Z ω).map g =
          ∫⁻ s in Iio (-τ), φ (g s) ∂Z ω := (setLIntegral_map measurableSet_Ioi hφ (by fun_prop)).trans (by grind)
      change ∫⁻ s in Iio _,
          ENNReal.ofReal _ ∂Z ω = _
      calc
        _ = ∫⁻ s in Iio (-τ),
            ENNReal.ofReal _ * φ _ ∂Z ω := by
              apply setLIntegral_congr_fun measurableSet_Iio
              assumption
        _ = ENNReal.ofReal (Real.exp (-γ * c)) *
            ∫⁻ s in Iio (-τ), φ (g s) ∂Z ω := by
              calc
                _ = ∫⁻ s, ENNReal.ofReal (Real.exp (-γ * c)) *
                    (Iio (-τ)).indicator (φ ∘ g) s ∂Z ω := by
                      rw [← lintegral_indicator measurableSet_Iio]
                      apply lintegral_congr
                      intro s
                      by_cases hs : s ∈ Iio (-τ) <;> simp [hs]
                _ = _ := (lintegral_const_mul _ ((hφ.comp (by fun_prop)).indicator measurableSet_Iio)).trans (by simp)
        _ = ENNReal.ofReal (Real.exp (-γ * c)) *
            ∫⁻ u in Ioi (0 : ℝ), φ u ∂(Z ω).map g := by
              grind
        _ = _ := by
              rfl]
  rfl

include hp in
/-- One-step moment increment across the last cut, for a single order `p`, from three moment
bounds: the discarded mass at order `r`, the retained mass at the negative order `(p-1) r'`
(subunit `p`) and the full mass at order `(p-1) r'` (superunit `p`). -/
theorem lastCut_moment_le_add [MeasurableSpace Ω] {P : Measure Ω} {k : ℝ≥0∞} (hk : k < ⊤) {J Jc D : Ω → ℝ≥0∞} (hJ : AEMeasurable J P) (hJc : AEMeasurable Jc P) (hD : AEMeasurable D P) (hsplit : ∀ᵐ ω ∂P, J ω = Jc ω + k * D ω) (hJcpos : ∀ᵐ ω ∂P, 0 < Jc ω) (hJfin : ∀ᵐ ω ∂P, J ω < ⊤) (hDfin : ∀ᵐ ω ∂P, D ω < ⊤) {r : ℝ} (hr : 1 < r) :
     ∫⁻ ω, J ω ^ p ∂P  ≤  ∫⁻ ω, Jc ω ^ p ∂P  +
      ENNReal.ofReal p * k * ((∫⁻ ω, D ω ^ r ∂P) ^ (1 / r) *
        (∫⁻ ω, (if p ≤ 1 then Jc ω else J ω) ^ ((p - 1) * (r / (r - 1))) ∂P) ^
          (1 / (r / (r - 1)))) := by
  set G : Ω → ℝ≥0∞ := fun ω => if p ≤ 1 then Jc ω else J ω with hG
  have hGm : AEMeasurable G P := by
    measurability
  have hpoint : ∀ᵐ ω ∂P, J ω ^ p ≤ Jc ω ^ p + ENNReal.ofReal p * k * (D ω * G ω ^ (p - 1)) := by
    filter_upwards [hsplit, hJcpos, hJfin, hDfin] with ω hs hpos hfin hdfin
    have hJcfin : Jc ω < ⊤ := lt_of_le_of_lt (by simp_all) hfin
    have hkd  := ENNReal.mul_lt_top hk hdfin
    by_cases hp1 : p ≤ 1
    · have h := ennreal_rpow_add_le_of_le_one hpos hJcfin hkd hp hp1
      have hGJ : G ω = Jc ω := by grind
      exact Eq.trans_le (by grind) (h.trans_eq (by
rw [hGJ]
ring))
    · have h := ennreal_rpow_add_le_of_one_le hpos hJcfin hkd (le_of_lt (not_le.mp hp1))
      have hGJ : G ω = J ω := by grind
      exact Eq.trans_le (by grind) (h.trans_eq (by
rw [hGJ, ← hs]
ring))
  exact ((lintegral_mono_ae hpoint).trans_eq (by
have hDG : AEMeasurable (fun ω => _ * G ω ^ (p - 1)) P := hD.mul (hGm.pow_const _)
rw [lintegral_add_left' (hJc.pow_const p), lintegral_const_mul'' _ hDG])).trans (by
          gcongr
          have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P ((Real.holderConjugate_iff_eq_conjExponent hr).mpr rfl) hD (hGm.pow_const (p - 1))
          simp_all [← ENNReal.rpow_mul])

/-- Negative powers of order `w ≤ w₀` are controlled by `1 + x^(-w₀)`. -/
theorem ennreal_rpow_neg_le_one_add {w₀ : ℝ} (hw : 0 ≤ w) (hww₀ : w ≤ w₀) :
    x ^ (-w) ≤ 1 + x ^ (-w₀) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ← ENNReal.inv_rpow, ← ENNReal.inv_rpow]
  exact ennreal_rpow_le_one_add_rpow hw hww₀

/-- A finite negative moment forces almost-sure positivity. -/
theorem ae_pos_of_lintegral_rpow_neg_lt_top [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P) (hw : 0 < w) (h :  ∫⁻ ω, X ω ^ (-w) ∂P  < ⊤) : ∀ᵐ ω ∂P, 0 < X ω := by
  filter_upwards [ae_lt_top' (hX.pow_const _) h.ne] with ω hω
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0∞) ≤ X ω) with h0 | hpos
  · grind [ENNReal.zero_rpow_of_neg]
  assumption

/-- A finite positive moment forces almost-sure finiteness. -/
theorem ae_lt_top_of_lintegral_rpow_lt_top [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P) (hq : 0 < q) (h :  ∫⁻ ω, X ω ^ q ∂P  < ⊤) : ∀ᵐ ω ∂P, X ω < ⊤ := by
  filter_upwards [ae_lt_top' (hX.pow_const _) h.ne] with ω hω
  exact lt_top_iff_ne_top.mpr fun htop => by
    simp_all

end DOZZ.Proofs
