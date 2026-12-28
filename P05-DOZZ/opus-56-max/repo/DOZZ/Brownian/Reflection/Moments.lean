module

public import DOZZ.Brownian.Reflection.MassBlocks
public import DOZZ.Brownian.Reflection.Entrance
public import DOZZ.Brownian.LateralUnitBlock.LateralInverse
public import DOZZ.Brownian.Coupling.GridIdentification
public import DOZZ.Brownian.ReflectionRLimit
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
import DOZZ.Brownian.Coupling.CountableLimit
import DOZZ.Brownian.Coupling.GridConvergence
import DOZZ.Brownian.Coupling.RadialTiltDensity
import DOZZ.Brownian.Coupling.RationalExtension
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Brownian.ReflectionJointInputLaw
import DOZZ.GMC.Construction.GMCIntensityAdapter
import DOZZ.GMC.Construction.GMCRootedIdentity
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Rat.Denumerable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.UniformSpace.UniformEmbedding
public import DOZZ.Brownian.Barrier.FirstPassage
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {θ : ℝ} {P : Measure Ω} {γ ν₁ r : ℝ} (ν₀ ν₂ : ℝ) {q : ℝ}
  (hγ : 0 < γ) (C : ℝ≥0∞) {e : ℝ} (hq0 : 0 < q) {X : Ω → BrownianPath} (hθ : 0 < θ) (hν₁ : 0 < ν₁)
  {Z : Ω → Measure ℝ} (hZm : AEMeasurable Z P) (hr : 1 < r) (hX : AEMeasurable X P)
  (hZ : IsLateralGMCOf P γ Z) (hZfin : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Icc a b) < ⊤) {L : ℝ≥0∞}
  (hL : L < ⊤)

include hθ hr

/-- Polynomial block envelopes for conditioned entrance laws with bounded drift. -/
theorem negativeConditioned_blockEnvelope_le_poly :
    ∃ K , 1 ≤ K ∧ ∃ C , C < ⊤ ∧ ∀ ν , ν ≤ ν₀ → ∀ Q ,
      IsNegativeConditionedBrownianLaw ν Q → ∀ n : ℕ,
         ∫⁻ p, positiveBlockEnvelope θ n p ∂Q  ≤
          ENNReal.ofReal (K * (n + 1) ^ (-(3 / 2 : ℝ))) ^ (1 / r) * C ^ ((r - 1) / r) := by
  have hr0  := lt_trans zero_lt_one hr
  obtain ⟨K, hK, hKbound⟩ :=  show ∃ K , 1 ≤ K ∧ ∀ ν : ℝ, ∀ Q : Measure BrownianPath, IsNegativeConditionedBrownianLaw ν Q → ∀ n : ℕ,  ∫⁻ p, ENNReal.ofReal (Real.exp ( r * θ  * p (n : ℝ≥0))) ∂Q  ≤ ENNReal.ofReal (K * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) by
      have ha :=  mul_pos hr0 hθ 
      set K₀ : ℝ := Real.sqrt _ * (2 / (r * θ) ^ 3) with hK₀
      refine ⟨max 1 (2 ^ (3 / 2 : ℝ) * K₀), le_max_left .., ?_⟩
      intro ν Q hQ n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · refine (isNegativeConditionedBrownianLaw_exp_eval_le_one ha.le hQ).trans ?_
        norm_num
      · refine (isNegativeConditionedBrownianLaw_exp_eval_le (t := n) ha (by positivity) hQ).trans ?_
        apply ENNReal.ofReal_le_ofReal
        calc _ ≤ _ := (mul_le_mul_of_nonneg_left (show (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 ^ (3 / 2 : ℝ) * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) by
            have hn0 : (0 : ℝ) < n := by positivity
            have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
            have hle : (n : ℝ) + 1 ≤ 2 * n := by linarith
            rw [Real.rpow_neg hn0.le, Real.rpow_neg (by linarith)]
            have hmono : ((n : ℝ) + 1) ^ (3 / 2 : ℝ) ≤ 2 ^ (3 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
              rw [← Real.mul_rpow (by norm_num) hn0.le]
              gcongr
            rw [← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _), inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hn0 _)]
            assumption) (by positivity)).trans_eq (by ring)
          _ ≤ _ :=
              mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (by positivity) _) 
  obtain ⟨C, hC, hCbound⟩ := isNegativeConditionedBrownianLaw_unitIncrement_exp_le
    (r / (r - 1) * θ) ν₀ (by positivity)
  refine ⟨K, hK, C, hC, ?_⟩
  intro ν hν Q hQ n
  refine (positiveBlockEnvelope_lintegral_le n Q hθ.le hr).trans ?_
  exact mul_le_mul' (ENNReal.rpow_le_rpow (hKbound ν Q hQ n) (one_div_nonneg.mpr hr0.le))
    (ENNReal.rpow_le_rpow (hCbound ν hν Q hQ n) (by positivity))

include hν₁

/-- Exponential block envelopes for conditioned entrance laws with drift in a compact range
bounded away from zero. -/
theorem negativeConditioned_blockEnvelope_le_exp :
    ∃ K c , 0 ≤ K ∧ 0 < c ∧ ∃ C , C < ⊤ ∧ ∀ ν , ν₁ ≤ ν → ν ≤ ν₂ →
      ∀ Q , IsNegativeConditionedBrownianLaw ν Q → ∀ n : ℕ,
         ∫⁻ p, positiveBlockEnvelope θ n p ∂Q  ≤
          ENNReal.ofReal (K * Real.exp (-c * n)) ^ (1 / r) * C ^ ((r - 1) / r) := by
  have hr0  := lt_trans zero_lt_one hr
  have hr1  := sub_pos.mpr hr
  obtain ⟨K, c, hK, hc, hKbound⟩ :=
    isNegativeConditionedBrownianLaw_exp_eval_le_exp (mul_pos hr0 hθ) hν₁
  obtain ⟨C, hC, hCbound⟩ := isNegativeConditionedBrownianLaw_unitIncrement_exp_le
    (r / (r - 1) * θ) ν₂ (mul_nonneg (div_nonneg hr0.le hr1.le) hθ.le)
  refine ⟨K, c, hK, hc, C, hC, ?_⟩
  intro ν hν₁ν hνν₂ Q hQ n
  refine (positiveBlockEnvelope_lintegral_le n Q hθ.le hr).trans ?_
  exact mul_le_mul' (ENNReal.rpow_le_rpow (hKbound ν hν₁ν hνν₂ Q hQ n)
      (one_div_nonneg.mpr hr0.le))
    (ENNReal.rpow_le_rpow (hCbound ν hνν₂ Q hQ n) (div_nonneg hr1.le hr0.le))

omit hθ hr hν₁

/-- Roots of exponential envelopes are summable. -/
theorem ennreal_tsum_exp_envelope_lt_top {K c : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hC : C < ⊤) (hr : 0 < r) (he : 0 ≤ e) :
    ∑' n : ℕ, ENNReal.ofReal (K * Real.exp (-c * n)) ^ (1 / r) * C ^ e < ⊤ := by
  rw [ENNReal.tsum_mul_right]
  refine ENNReal.mul_lt_top ?_ (ENNReal.rpow_lt_top_of_nonneg he hC.ne)
  simp_rw [show ∀ n : ℕ, ENNReal.ofReal (K * Real.exp (-c * n)) ^ (1 / r) =
      ENNReal.ofReal (K ^ (1 / r) * Real.exp (-(c / r)) ^ n) by
      intro n
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity)
        (one_div_nonneg.mpr hr.le), Real.mul_rpow hK (by positivity),
        ← Real.exp_mul, ← Real.exp_nat_mul]
      ring_nf]
  exact ((summable_geometric_of_lt_one (by positivity) (Real.exp_lt_one_iff.mpr (by
                         simp_all))).mul_left _).tsum_ofReal_lt_top

/-- Roots of Hölder exponential envelopes are again exponential envelopes. -/
theorem exp_envelope_rpow_eq (K c : ℝ) (hr : 0 < r) (hq : 0 < q) (n : ℕ) :
    (ENNReal.ofReal (K * Real.exp (-c * n)) ^ (1 / r) * C ^ e) ^ (1 / q) =
      ENNReal.ofReal (K * Real.exp (-c * n)) ^ (1 / (r * q)) * C ^ (e / q) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq.le), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  ring_nf

include hX in
/-- The pushed-forward envelope expectation of a path coordinate. -/
theorem lintegral_positiveBlockEnvelope_comp {n : ℝ≥0} :
     ∫⁻ ω, positiveBlockEnvelope θ n (X ω) ∂P  = ∫⁻ p, positiveBlockEnvelope θ n p ∂P.map X :=
  (lintegral_map' (measurable_positiveBlockEnvelope θ n).aemeasurable hX).symm

/-- A lateral measure has uniformly bounded closed unit-window moments at every nonnegative
subcritical order. -/
theorem lateralGMC_Icc_unit_moment_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ q : ℝ) (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z) (a : ℝ) :
     ∫⁻ ω,  Z ω (Icc a (a + 1))  ^ q ∂P  ≤ ∫⁻ ω,  Z ω (Ioc 0 1)  ^ q ∂P := by
  rw [lateralGMC_Icc_moment_eq_Ioc a _ q hZ (by linarith)]
  have h := lateralGMC_interval_moment_translation_eq 0 1 q hZ a
  grind

include hγ hq0 hZm hZfin hL

/-- One subunit moment of the two-sided reflection mass is bounded uniformly over all drifts
`ν ≤ ν₀`. The lateral measure enters only through measurability, local finiteness, a null origin
and a uniform bound for its closed unit-window moments. -/
theorem twoSidedReflectionMass_rpow_lintegral_le_zeroDrift (hq1 : q ≤ 1) (hZ0 : ∀ᵐ ω ∂P, Z ω {0} = 0) (hLb : ∀ a ,  ∫⁻ ω,  Z ω (Icc a (a + 1))  ^ q ∂P  ≤ L) :
    ∃ C , C < ⊤ ∧ ∀ ν , ν ≤ ν₀ → ∀ B ,
      IsTwoSidedConditionedBrownianProcess P B ν → IndepFun B Z P →
         ∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ B Z ω) q ∂P  ≤ C := by
  set r : ℝ := 5 / 4 with hr
  obtain ⟨K, hK, C, hC, henv⟩ :=
    negativeConditioned_blockEnvelope_le_poly (r := r) ν₀ (mul_pos hq0 hγ) (by grind)
  let g (n : ℕ) := ENNReal.ofReal (K * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) ^ (1 / r) * C ^ ((r - 1) / r)
  have hS : halfLineBlockBound q L g < ⊤ := by
    refine halfLineBlockBound_lt_top hq0 hL (fun _ => ?_) fun h => absurd hq1 (not_le.mpr h)
    have hK : 0 ≤ K :=  by linarith 
    have hr : 0 < r :=  by positivity 
    have he : 0 ≤  (r - 1) / r  :=  by positivity 
    have hdecay : 1 < 3 / 2 * (1 / r) :=  by linarith 
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_lt_top ?_ (ENNReal.rpow_lt_top_of_nonneg he hC.ne)
    simp_rw [show ∀ n : ℕ, ENNReal.ofReal (K * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) ^ (1 / r) =
        ENNReal.ofReal (K ^ (1 / r) * ((n : ℝ) + 1) ^ (-(3 / 2 * (1 / r)))) by
        intro n
        rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hK (Real.rpow_nonneg (by positivity) _))
          (one_div_nonneg.mpr hr.le), Real.mul_rpow hK (Real.rpow_nonneg (by positivity) _),
          ← Real.rpow_mul (by positivity)]
        ring_nf]
    exact (show Summable _ by
        refine (((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hdecay)).mul_left ( K ^ (1 / r)  : ℝ)).congr fun n => ?_
        grind [Real.rpow_neg]).tsum_ofReal_lt_top
  refine ⟨3 ^ q * (halfLineBlockBound .. + halfLineBlockBound ..),
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq0.le (by norm_num))
      (ENNReal.add_lt_top.mpr ⟨hS, hS⟩), ?_⟩
  intro ν hν B hB hInd
  exact twoSidedReflectionMass_rpow_lintegral_le_blockBound γ hγ.le hq0 (aemeasurable_of_twoSidedConditioned hB) hZm hZfin hZ0 hInd hLb (by
      intro n
      rw [lintegral_positiveBlockEnvelope_comp hB.1.1]
      exact henv ν hν _ hB.1.2 n) (by
      intro n
      rw [lintegral_positiveBlockEnvelope_comp hB.2.1.1]
      exact henv ν hν _ hB.2.1.2 n)

omit hZfin

include hν₁

/-- Half-line moments at the top order of a compact range, uniformly over a compact range of
positive drifts, for an arbitrary measure whose closed unit-window moments are bounded. -/
theorem positiveLateralMass_rpow_lintegral_le_compact_drift (hfin : ∀ᵐ ω ∂P, ∀ a b , Z ω (Ioc a b) < ⊤) (hLb : ∀ n : ℕ,  ∫⁻ ω,  Z ω (Ioc n (n + 1))  ^ q ∂P  ≤ L) :
    ∃ C , C < ⊤ ∧ ∀ ν , ν₁ ≤ ν → ν ≤ ν₂ → ∀ X ,
      IsNegativeConditionedBrownianProcess P X ν → IndepFun X Z P →
         ∫⁻ ω,  positiveLateralMass γ (X ω) (Z ω)  ^ q ∂P  ≤ C := by
  set r : ℝ := 5 / 4 with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨K, c, hK, hc, C, hC, henv⟩ :=
    negativeConditioned_blockEnvelope_le_exp (r := r) ν₂ (mul_pos hq0 hγ) hν₁ (by grind)
  let g (n : ℕ) := ENNReal.ofReal (K * Real.exp (-c * n)) ^ (1 / r) * C ^ ((r - 1) / r)
  refine ⟨halfLineBlockBound q L g, by
      refine halfLineBlockBound_lt_top hq0 hL (fun _ => (ennreal_tsum_exp_envelope_lt_top C hK hc hC hr0 (by positivity))) fun _ => ?_
      · simp_rw [g, exp_envelope_rpow_eq  C K c hr0 hq0]
        exact ennreal_tsum_exp_envelope_lt_top C hK hc hC (mul_pos hr0 hq0) (div_nonneg (by positivity) hq0.le), ?_⟩
  intro ν hν₁ν hνν₂ X hX hInd
  apply positiveLateralMass_rpow_lintegral_le_blockBound γ hγ.le hq0 hZm hX.1 hfin hInd hLb
  intro n
  rw [lintegral_positiveBlockEnvelope_comp hX.1]
  exact henv ν hν₁ν hνν₂ _ hX.2 n

omit hZm hL

include hZ

/-- Two-sided reflection moments of every order in `[0, q]`, uniformly over a compact range of
positive drifts, for a lateral measure with `q < 4/γ²`. -/
theorem twoSidedReflectionMass_rpow_lintegral_le_compact (hq : q < 4 / γ ^ 2) :
    ∃ C , C < ⊤ ∧ ∀ ν , ν₁ ≤ ν → ν ≤ ν₂ → ∀ s , 0 ≤ s → s ≤ q →
      ∀ B , IsTwoSidedConditionedBrownianProcess P B ν →
        IndepFun B Z P →  ∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ B Z ω) s ∂P  ≤ C := by
  have hP  := hZ.2.2.1
  set r : ℝ := 5 / 4 with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨K, c, hK, hc, C, hC, henv⟩ :=
    negativeConditioned_blockEnvelope_le_exp (r := r) ν₂ (mul_pos hq0 hγ) hν₁ (by grind)
  let g (n : ℕ) := ENNReal.ofReal (K * Real.exp (-c * n)) ^ (1 / r) * C ^ ((r - 1) / r)
  let L  := ∫⁻ ω, (Z ω (Ioc 0 1)) ^ q ∂P
  have hS : halfLineBlockBound q L g < ⊤ := by
    refine halfLineBlockBound_lt_top hq0 (lateralGMC_interval_nonnegative_moment_finite 0 1 hZ hq0.le hq) (fun _ => (ennreal_tsum_exp_envelope_lt_top C hK hc hC hr0 (by positivity))) fun _ => ?_
    · simp_rw [g, exp_envelope_rpow_eq  C K c hr0 hq0]
      exact ennreal_tsum_exp_envelope_lt_top C hK hc hC (mul_pos hr0 hq0) (div_nonneg (by positivity) hq0.le)
  let Ctop  := 3 ^ q * (halfLineBlockBound q L g + halfLineBlockBound q L g)
  refine ⟨1 + Ctop, ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq0.le (by norm_num))
                                          (ENNReal.add_lt_top.mpr ⟨hS, hS⟩)⟩, ?_⟩
  intro ν hν₁ν hνν₂ s hs0 hsq B hB hInd
  calc _ ≤ 1 + ∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ B Z ω) q ∂P := (lintegral_mono fun ω => ennreal_rpow_le_one_add_rpow hs0 hsq).trans_eq (by simp)
    _ ≤ _ := add_le_add le_rfl (by
      apply twoSidedReflectionMass_rpow_lintegral_le_blockBound γ hγ.le hq0 (aemeasurable_of_twoSidedConditioned hB) hZ.2.2.2.1 hZ.2.2.2.2.1 (lateralGMC_singleton_ae 0 hZ) hInd (lateralGMC_Icc_unit_moment_le P γ q Z hZ)
      · intro n
        rw [lintegral_positiveBlockEnvelope_comp hB.1.1]
        exact henv ν hν₁ν hνν₂ _ hB.1.2 n
      · intro n
        rw [lintegral_positiveBlockEnvelope_comp hB.2.1.1]
        exact henv ν hν₁ν hνν₂ _ hB.2.1.2 n)

omit hν₁ hγ hq0 hZ

/-- A lateral measure has closed unit-window moments of order at most one bounded by the
corresponding power of its intensity. -/
theorem lateralGMC_Icc_unit_moment_le_intensity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ q : ℝ) (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (a : ℝ) :
     ∫⁻ ω,  Z ω (Icc a (a + 1))  ^ q ∂P  ≤ ENNReal.ofReal (2 * Real.pi) ^ q := by
  refine (show  ∫⁻ ω, ( fun ω => (Z ω) _  : Ω → ℝ≥0∞) ω ^ q ∂P  ≤ (∫⁻ ω, ( fun ω => (Z ω) _  : Ω → ℝ≥0∞) ω ∂P) ^ q by
      simpa [hZ.2.2.1.measure_univ] using  ENNReal.lintegral_mul_norm_pow_le
                                                    ((Measure.measurable_coe measurableSet_Icc).comp_aemeasurable hZ.2.2.2.1 : AEMeasurable _ P) (measurable_const.aemeasurable : AEMeasurable (fun _ : Ω => (1 : ℝ≥0∞)) P)
                                                    hq0 (by linarith) (by linarith : q + (1 - q) = 1) ).trans ?_
  apply ENNReal.rpow_le_rpow _ hq0
  rw [show  ∫⁻ ω, Z ω _ ∂P  = ∫⁻ ω, Z ω _ ∂P by
      apply lintegral_congr_ae
      filter_upwards [lateralGMC_Icc_eq_Ioc_ae a (a + 1) hZ (by linarith)] with ω hω
      assumption, hZ.2.2.2.2.2.2.2.1 a _ (by linarith)]
  simp

/-- Independence is preserved by precomposition with a measure-preserving map. -/
theorem indepFun_comp_measurePreserving {Ω' β β' : Type*} [MeasurableSpace Ω'] [MeasurableSpace β] [MeasurableSpace β'] {μ : Measure Ω} {ν : Measure Ω'} {φ : Ω' → Ω} (hφ : MeasurePreserving φ ν μ) {f : Ω → β} {g : Ω → β'} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (h : IndepFun f g μ) :
    IndepFun (fun x => f (φ x)) (fun x => g (φ x)) ν := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s t hs ht
  have hfs  := hf.nullMeasurableSet_preimage hs
  have hgt  := hg.nullMeasurableSet_preimage ht
  have h1 := hφ.measure_preimage (hfs.inter hgt)
  have h2 := hφ.measure_preimage hfs
  have h3 := hφ.measure_preimage hgt
  simp at h1
  change ν (φ ⁻¹'  f ⁻¹' s  ∩ φ ⁻¹'  g ⁻¹' t ) =
    ν (φ ⁻¹'  f ⁻¹' s ) * ν (φ ⁻¹'  g ⁻¹' t )
  grind

include hν₁ hγ hZ in
/-- Small-power reflection moments tend to one at the zero-drift endpoint, for any exponent
`e(ν) ↓ 0`, on the given probability space. The drift laws and independence are required only for
`0 < ν < ν₁`; the lateral measure must be almost surely nonzero. -/
theorem twoSidedReflectionMass_rpow_tendsto_one_of_ne_zero (B : ℝ → Ω → BrownianPath × BrownianPath) (hB : ∀ ν , 0 < ν → ν < ν₁ → IsTwoSidedConditionedBrownianProcess P (B ν) ν) (hInd : ∀ ν , 0 < ν → ν < ν₁ → IndepFun (B ν) Z P) (hZpos : ∀ᵐ ω ∂P, Z ω ≠ 0) {e : ℝ → ℝ} (he : Tendsto e (𝓝[>] 0) (𝓝 0)) (he0 : ∀ ν , 0 < ν → 0 ≤ e ν) :
    Tendsto (fun ν  =>
      (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ (B ν) Z ω) (e ν) ∂P).toReal)
      (𝓝[>] 0) (𝓝 1) := by
  have hP  := hZ.2.2.1
  obtain ⟨Ωc, _, Pc, Bc, hPc, hcoup⟩ := (show ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ → Ω → BrownianPath × BrownianPath), IsProbabilityMeasure P ∧ IsOrderedTwoSidedConditionedCoupling P B from ⟨(ℚ → BrownianPath) × (ℚ → BrownianPath), inferInstance, orderedWienerCouplingMeasure,
                                    realDriftCouplingOfRationalPaths, inferInstance, by
      refine ⟨?_, ae_of_all _ realDriftCouplingOfRationalPaths_order_and_limit⟩
      intro a ha
      exact independentEntranceCopies_twoSided (F := fun a F => orderedRationalPathExtension F a) ⟨(measurable_orderedRationalPathExtension_at a).aemeasurable, by
          have hgood : ∀ᵐ F ∂(orderedRationalWienerProbability : Measure _), F ∈ negativeEntranceOrderSet (_ : ℚ → ℝ) := (Classical.choose_spec exists_ordered_rational_radial_family).2
          have hrational := orderedRationalWienerProbability_marginal
          have hradial := negativeRogersPitmanWienerProbability_isConditioned
          have h := congrArg (fun R : ProbabilityMeasure BrownianPath => (R : Measure BrownianPath))
            (orderedRationalPathExtension_map_eq_radial a hgood hrational ha)
          simp_all⟩⟩)
  have hfacts : AEMeasurable (fun ω : Ωc × Ω => Z ω.2) (Pc.prod P) ∧ (∀ᵐ ω ∂(Pc.prod P), ∀ a b : ℝ, Z ω.2 (Icc a b) < ⊤) ∧ (∀ᵐ ω ∂(Pc.prod P), Z ω.2 {0} = 0) ∧ ∀ a : ℝ, (∫⁻ ω, (Z ω.2 (Icc a (a + 1))) ^ ((1 / 2) : ℝ) ∂(Pc.prod P)) ≤ ENNReal.ofReal (2 * Real.pi) ^ ((1 / 2) : ℝ) := by
      have hP  := hZ.2.2.1
      have hsnd := (measurePreserving_snd (μ := Pc) (ν := P))
      refine ⟨hZ.2.2.2.1.comp_quasiMeasurePreserving hsnd.quasiMeasurePreserving,
        hsnd.quasiMeasurePreserving.ae (p := fun x => ∀ a b : ℝ, Z x _ < ⊤)
          hZ.2.2.2.2.1,
        hsnd.quasiMeasurePreserving.ae (p := fun x => Z x _ = 0)
          (lateralGMC_singleton_ae 0 hZ), fun a => ?_⟩
      have hm : AEMeasurable (fun x : Ω => (Z x (Icc a (a + 1))) ^ ((1 / 2) : ℝ)) P :=
        ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
          ((Measure.measurable_coe measurableSet_Icc).comp_aemeasurable hZ.2.2.2.1)
      rw [show (∫⁻ ω, (Z ω.2 _) ^ ((1 / 2) : ℝ) ∂(Pc.prod P)) =
          ∫⁻ x, (Z x (Icc a (a + 1))) ^ ((1 / 2) : ℝ) ∂P by
          grind [hsnd.map_eq, lintegral_map', measurable_snd.aemeasurable]]
      exact lateralGMC_Icc_unit_moment_le_intensity P γ _ Z hZ (by norm_num) (by norm_num) a
  -- one subunit moment of the coupled zero-drift mass on the product carrier
  obtain ⟨C, hC, hCbound⟩ := twoSidedReflectionMass_rpow_lintegral_le_zeroDrift 0 hγ (by norm_num) hfacts.1 hfacts.2.1 (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) (by norm_num) hfacts.2.2.1 hfacts.2.2.2
  rw [show (1 : ℝ) = (1 : ℝ≥0∞).toReal by simp]
  exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ((coupling_zeroDrift_rpow_tendsto_one γ hcoup hγ hZ hZpos (by norm_num) (lt_of_le_of_lt (hCbound 0 le_rfl _ (by
                                                      have h := hcoup.1 0 le_rfl
                                                      have hfst := (measurePreserving_fst (μ := Pc) (ν := P))
                                                      have hlaw (X : Ωc → BrownianPath) (hX : AEMeasurable X Pc) :
                                                          (Pc.prod P).map (fun ω  => X ω.1) = Pc.map X := by
                                                        have h' := AEMeasurable.map_map_of_aemeasurable
                                                          (by rw [hfst.map_eq]; assumption) measurable_fst.aemeasurable  
                                                        rw [hfst.map_eq] at h'
                                                        exact h'.symm
                                                      refine ⟨⟨h.1.1.comp_quasiMeasurePreserving hfst.quasiMeasurePreserving, ?_⟩,
                                                        ⟨h.2.1.1.comp_quasiMeasurePreserving hfst.quasiMeasurePreserving, ?_⟩, indepFun_comp_measurePreserving hfst h.1.1 h.2.1.1 h.2.2⟩
                                                      · rw [hlaw _ h.1.1]
                                                        exact h.1.2
                                                      · rw [hlaw _ h.2.1.1]
                                                        exact h.2.1.2) (indepFun_prod₀ (aemeasurable_of_twoSidedConditioned (hcoup.1 0 le_rfl)) hZ.2.2.2.1)) hC) he he0).congr' (by
                                                filter_upwards [Ioo_mem_nhdsGT hν₁] with ν hν
                                                exact (show (∫⁻ ω, ENNReal.rpow .. ∂P) = ∫⁻ ω, ENNReal.rpow .. ∂(Pc.prod P) by
                                                    have hB := (hB ν hν.1 hν.2)
                                                    have hBc := (hcoup.1 ν hν.1.le)
                                                    have := isProbabilityMeasure_of_twoSidedConditioned hB
                                                    have := isProbabilityMeasure_of_twoSidedConditioned hBc
                                                    have hZm  := hZ.2.2.2.1
                                                    have hpair  := (aemeasurable_of_twoSidedConditioned hB).prodMk hZm
                                                    exact lintegral_reflectionInput_eq_of_law hpair (((aemeasurable_of_twoSidedConditioned hBc).comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving).prodMk
                                                                                                                                (hZm.comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving)) (by
                                                        have hBcm := aemeasurable_of_twoSidedConditioned hBc
                                                        have hBlaw  := twoSidedConditionedPathPair_law_eq ν hB hBc
                                                        have hBcfst : AEMeasurable (fun ω : Ωc × Ω => (Bc ν) ω.1) (Pc.prod P) :=
                                                          hBcm.comp_quasiMeasurePreserving (measurePreserving_fst.quasiMeasurePreserving)
                                                        have hZsnd : AEMeasurable (fun ω : Ωc × Ω => Z ω.2) (Pc.prod P) :=
                                                          hZm.comp_quasiMeasurePreserving (measurePreserving_snd.quasiMeasurePreserving)
                                                        have hLeft  :=
                                                          (indepFun_iff_map_prod_eq_prod_map_map (aemeasurable_of_twoSidedConditioned hB) hZm).1 (hInd ν hν.1 hν.2)
                                                        have hRight  :=
                                                          (indepFun_iff_map_prod_eq_prod_map_map hBcfst hZsnd).1 (indepFun_prod₀ hBcm hZm)
                                                        have hfst : (Pc.prod P).map (fun ω : Ωc × Ω => (Bc ν) ω.1) = Pc.map (Bc ν) := by
                                                          have h := AEMeasurable.map_map_of_aemeasurable
                                                            (by measurability) measurable_fst.aemeasurable
                                                            (μ := Pc.prod P) (g := (Bc ν)) (f := Prod.fst)
                                                          rw [measurePreserving_fst.map_eq] at h
                                                          exact h.symm
                                                        have hsnd : (Pc.prod P).map (fun ω : Ωc × Ω => Z ω.2) = P.map Z := by
                                                          have h := AEMeasurable.map_map_of_aemeasurable
                                                            (by measurability) measurable_snd.aemeasurable
                                                            (μ := Pc.prod P) (g := Z) (f := Prod.snd)
                                                          rw [measurePreserving_snd.map_eq] at h
                                                          exact h.symm
                                                        grind) (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable (aemeasurable_reflectionMassInput_map_of_locallyFinite γ hpair (by
                                                                                                         filter_upwards [hZ.2.2.2.2.1] with ω hω
                                                                                                         intro n
                                                                                                         bound)))).symm))

/-- The initial positive unit block of the reflection mass, as written in the statement
`DOZZ.conditionedMass_zeroDrift_uniform_moments`. -/
def initialUnitBlockMass (γ : ℝ) (p : BrownianPath) (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal
    (if h : 0 ≤ t ∧ t ≤ 1 then Real.exp (γ * p ⟨t, h.1⟩) else 0) ∂μ

/-- The initial block is at least the oscillation-attenuated lateral unit mass. -/
theorem initialUnitBlockMass_ge (hγ : 0 ≤ γ) (p : BrownianPath) (μ : Measure ℝ) :
    ENNReal.ofReal (Real.exp (γ * (p 0 - brownianUnitNorm (brownianShiftPath 0 p)))) *
        μ (Icc 0 1) ≤ initialUnitBlockMass γ p μ := by
  rw [← lintegral_indicator_const measurableSet_Icc]
  apply lintegral_mono
  intro t
  beta_reduce
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem ht]
    have h : 0 ≤ t ∧ t ≤ 1 := ht
    simp only [h.1, h.2, and_self, dite_true]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hγ
    let s : ℝ≥0 := ⟨t, h.1⟩
    have hn := ((brownianShiftPath 0 p).restrict (Icc 0 (1 : ℝ≥0))).norm_coe_le_norm
      ⟨s, ⟨bot_le, by bound⟩⟩
    change |p (_ + s) - _| ≤ brownianUnitNorm _ at hn
    grind [zero_add]
  simp_all

include hX in
/-- The initial block is measurable along an a.e.-measurable path and lateral measure that is
a.s. finite on bounded intervals. -/
theorem initialUnitBlockMass_aemeasurable (hZ : AEMeasurable Z P) (hfin : ∀ᵐ ω ∂P, ∀ a b , Z ω (Icc a b) < ⊤) :
    AEMeasurable (fun ω => initialUnitBlockMass γ (X ω) (Z ω)) P := by
  let I : Set ℝ := Icc 0 1
  let f : BrownianPath × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal
    (if 0 ≤ z.2 ∧ z.2 ≤ 1 then Real.exp (γ * z.1 (Real.toNNReal z.2)) else 0)
  have hf : Measurable f := by
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.ite
    · measurability
    · fun_prop
    fun_prop
  have hk := measurable_lintegral_finiteMeasure_parameter hf
  have hr : Measurable  fun μ : _ => finiteRestrictionOnSet I μ  :=
    measurable_finiteRestrictionOnSet measurableSet_Icc
  have hp : AEMeasurable (fun ω => (_, finiteRestrictionOnSet ..)) P :=
    hX.prodMk (hr.comp_aemeasurable hZ)
  apply (hk.comp_aemeasurable hp).congr
  filter_upwards [hfin] with ω hω
  have hI : Z ω I < ⊤ := hω ..
  have he : (finiteRestrictionOnSet I (Z ω) : Measure ℝ) = (Z ω).restrict I := by
    simp [finiteRestrictionOnSet, hI]
  change  ∫⁻ s, f (X ω, s) ∂(finiteRestrictionOnSet .. : Measure ℝ)  = _
  rw [he, initialUnitBlockMass, ← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ I
  · rw [indicator_of_mem ht]
    simp only [f, ht.1, ht.2, and_self, ite_true, dite_true, Real.toNNReal_of_nonneg ht.1]
    rfl
  · rw [indicator_of_notMem ht]
    have h : ¬ (0 ≤ t ∧ t ≤ 1) := ht
    simp [h]

include hγ hZm hZfin

/-- Inverse moments of the initial block, uniformly over bounded drifts, from the lateral inverse
unit moment. -/
theorem initialUnitBlockMass_inverse_moment_le {v : ℝ} (hv : 0 < v) :
    ∃ C , C < ⊤ ∧ ∀ ν , ν ≤ ν₀ → ∀ X ,
      IsNegativeConditionedBrownianProcess P X ν → IndepFun X Z P →
         ∫⁻ ω, ENNReal.rpow (initialUnitBlockMass γ (X ω) (Z ω)) (-v) ∂P  ≤
          C * ∫⁻ ω,  Z ω (Icc 0 1)  ^ (-v) ∂P := by
  obtain ⟨C, hC, hCbound⟩ :=
    isNegativeConditionedBrownianLaw_unitIncrement_exp_le (v * γ) ν₀ (by positivity)
  refine ⟨C, hC, ?_⟩
  intro ν hν X hX hInd
  let f (p : BrownianPath) := ENNReal.ofReal (Real.exp (v * γ * brownianUnitNorm (brownianShiftPath 0 p)))
  let g (μ : Measure ℝ) :=  μ (Icc 0 1)  ^ (-v)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_const.mul (continuous_brownianUnitNorm.comp (continuous_brownianShiftPath.comp (continuous_const.prodMk continuous_id))).measurable))
  have hg : Measurable g := ENNReal.continuous_rpow_const.measurable.comp
    (Measure.measurable_coe measurableSet_Icc)
  calc _ ≤ (∫⁻ ω, f (X ω) ∂P) *  ∫⁻ ω, g (Z ω) ∂P  := LE.le.trans_eq (by
          apply lintegral_mono_ae
          filter_upwards [ ae_of_ae_map hX.1 hX.2.2.2.1 , hZfin] with ω h0 hω
          have hlow := initialUnitBlockMass_ge hγ.le (X ω) (Z ω)
          rw [h0, zero_sub] at hlow
          have h := ennreal_rpow_antitone_nonpos (-v) hlow (by linarith)
          rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (hω ..).ne, ennreal_exp_rpow, show γ * -brownianUnitNorm _ * -v =
              v * γ * brownianUnitNorm _ by ring] at h
          assumption) (lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
                                        (hf.comp_aemeasurable hX.1) (hg.comp_aemeasurable hZm) (hInd.comp hf hg))
    _ ≤ C * ∫⁻ ω,  Z ω (Icc 0 1)  ^ (-v) ∂P := mul_le_mul_left (by
      rw [← lintegral_map' hf.aemeasurable hX.1]
      exact hCbound ν hν _ hX.2 0) _

end DOZZ.Proofs
