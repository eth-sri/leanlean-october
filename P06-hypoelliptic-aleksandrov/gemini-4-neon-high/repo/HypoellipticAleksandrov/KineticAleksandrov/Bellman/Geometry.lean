module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open Real

section
open MeasureTheory Set
/-- Absolute continuity on every compact interval gives global continuity of the
representative. -/
theorem bellman_locallyAC_continuous {h : ℝ → ℝ}
    (hh : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval h a b) : Continuous h := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have hle : y - 1 ≤ y + 1 := by linarith
  have hc : ContinuousOn h (Icc (y - 1) (y + 1)) := by
    simpa only [uIcc_of_le hle] using (hh (y - 1) (y + 1) hle).continuousOn
  exact hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- A continuous angular representative that is nonnegative almost everywhere is nonnegative. -/
theorem bellman_continuous_nonneg_of_ae {h : ℝ → ℝ} (hh : Continuous h)
    (hn : ∀ᵐ y ∂volume, 0 ≤ h y) : ∀ y : ℝ, 0 ≤ h y := by
  have hc : IsClosed {y : ℝ | 0 ≤ h y} := isClosed_le continuous_const hh
  have he : {y : ℝ | 0 ≤ h y} =ᵐ[volume] univ := by
    filter_upwards [hn] with y hy
    exact propext ⟨fun _ => trivial, fun _ => hy⟩
  have hs := (hc.ae_eq_univ_iff_eq (μ := volume)).mp he
  intro y
  have hy : y ∈ {y : ℝ | 0 ≤ h y} := by rw [hs]; trivial
  exact hy

/-- Almost everywhere ellipticity gives nonnegativity of the continuous angular density. -/
theorem bellmanAngularDensity_nonneg {f h : ℝ → ℝ}
    (hh : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval h a b)
    (hf : ∀ᵐ y ∂volume, 0 ≤ f y) (hfh : ∀ᵐ y ∂volume, f y ≤ h y) :
    ∀ y : ℝ, 0 ≤ h y := by
  apply bellman_continuous_nonneg_of_ae (bellman_locallyAC_continuous hh)
  filter_upwards [hf, hfh] with y hy hfy
  exact hy.trans hfy
end

section
open MeasureTheory Measure Set
/-- The first-coordinate marginal with the second coordinate restricted to B. -/
def bellmanFirstSlice (ρ : Measure (ℝ × ℝ)) (B : Set ℝ) : Measure ℝ :=
  Measure.map Prod.fst (ρ.restrict (univ ×ˢ B))

/-- The angular section obtained by restricting log radius to the unit interval. -/
def bellmanUnitSection (ρ : Measure (ℝ × ℝ)) : Measure ℝ :=
  Measure.map Prod.snd (ρ.restrict (Ioc (0 : ℝ) 1 ×ˢ univ))

/-- The first slice evaluates a rectangle of the original measure. -/
theorem bellmanFirstSlice_apply (ρ : Measure (ℝ × ℝ)) {A B : Set ℝ}
    (hA : MeasurableSet A) :
    bellmanFirstSlice ρ B A = ρ (A ×ˢ B) := by
  rw [bellmanFirstSlice, Measure.map_apply measurable_fst hA,
    Measure.restrict_apply (measurable_fst hA)]
  congr 1
  ext q
  simp

/-- The unit section evaluates the unit-radius rectangle of the original measure. -/
theorem bellmanUnitSection_apply (ρ : Measure (ℝ × ℝ)) {B : Set ℝ}
    (hB : MeasurableSet B) :
    bellmanUnitSection ρ B = ρ (Ioc (0 : ℝ) 1 ×ˢ B) := by
  rw [bellmanUnitSection, Measure.map_apply measurable_snd hB,
    Measure.restrict_apply (measurable_snd hB)]
  congr 1
  ext q
  simp
  tauto

/-- A compact angular slice has finite mass on compact radial sets. -/
theorem bellmanFirstSlice_finiteOnCompacts (ρ : Measure (ℝ × ℝ))
    [IsFiniteMeasureOnCompacts ρ] {B : Set ℝ} (hB : IsCompact B) :
    IsFiniteMeasureOnCompacts (bellmanFirstSlice ρ B) where
  lt_top_of_isCompact A hA := by
    rw [bellmanFirstSlice_apply ρ hA.measurableSet]
    exact (hA.prod hB).measure_lt_top

/-- The unit-radius angular section is locally finite. -/
theorem bellmanUnitSection_finiteOnCompacts (ρ : Measure (ℝ × ℝ))
    [IsFiniteMeasureOnCompacts ρ] : IsFiniteMeasureOnCompacts (bellmanUnitSection ρ) where
  lt_top_of_isCompact B hB := by
    rw [bellmanUnitSection_apply ρ hB.measurableSet]
    exact lt_of_le_of_lt (measure_mono (prod_mono Ioc_subset_Icc_self Subset.rfl))
      (isCompact_Icc.prod hB).measure_lt_top

/-- Translating only the first coordinate commutes with restricting the angular coordinate. -/
theorem bellmanFirstSlice_invariant (ρ : Measure (ℝ × ℝ))
    (hρ : ∀ a : ℝ, Measure.map (fun q : ℝ × ℝ => (a + q.1, q.2)) ρ = ρ)
    {B : Set ℝ} (hB : MeasurableSet B) : IsAddLeftInvariant (bellmanFirstSlice ρ B) := by
  constructor
  intro a
  let τ : ℝ × ℝ → ℝ × ℝ := fun q => (a + q.1, q.2)
  have ht : Measurable τ := by fun_prop
  have hpre : τ ⁻¹' (univ ×ˢ B) = univ ×ˢ B := by
    ext q
    simp only [mem_preimage, mem_prod, mem_univ, true_and, τ]
  have hm : Measure.map τ (ρ.restrict (univ ×ˢ B)) = ρ.restrict (univ ×ˢ B) := by
    calc
      _ = (Measure.map τ ρ).restrict (univ ×ˢ B) := by
        rw [Measure.restrict_map ht (MeasurableSet.univ.prod hB), hpre]
      _ = _ := by rw [hρ a]
  change Measure.map (fun x : ℝ => a + x)
    (Measure.map Prod.fst (ρ.restrict (univ ×ˢ B))) = _
  rw [Measure.map_map (by fun_prop) measurable_fst]
  calc
    _ = Measure.map Prod.fst (Measure.map τ (ρ.restrict (univ ×ˢ B))) := by
      rw [Measure.map_map measurable_fst ht]
      rfl
    _ = _ := by rw [hm]; rfl

/-- Haar uniqueness determines every rectangle with compact angular side. -/
theorem bellman_translation_rectangle (ρ : Measure (ℝ × ℝ))
    [IsFiniteMeasureOnCompacts ρ]
    (hρ : ∀ a : ℝ, Measure.map (fun q : ℝ × ℝ => (a + q.1, q.2)) ρ = ρ)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : IsCompact B) :
    ρ (A ×ˢ B) = volume A * bellmanUnitSection ρ B := by
  let ν := bellmanFirstSlice ρ B
  let : IsFiniteMeasureOnCompacts ν := bellmanFirstSlice_finiteOnCompacts ρ hB
  let : IsAddLeftInvariant ν := bellmanFirstSlice_invariant ρ hρ hB.measurableSet
  have he :=
    isAddLeftInvariant_eq_smul ν volume
  have hc : addHaarScalarFactor ν volume = bellmanUnitSection ρ B := by
    have h := congrArg (fun m : Measure ℝ => m (Ioc (0 : ℝ) 1)) he
    rw [Measure.smul_apply, volume_Ioc] at h
    norm_num at h
    rw [bellmanUnitSection_apply ρ hB.measurableSet]
    exact (bellmanFirstSlice_apply ρ measurableSet_Ioc).symm.trans h
      |>.symm
  rw [← bellmanFirstSlice_apply ρ hA]
  change ν A = _
  rw [he, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, hc, mul_comm]
end

section
open MeasureTheory Set
/-- Closed bounded intervals form finite spanning sets for a locally finite real measure. -/
theorem bellman_finiteSpanning_closedIntervals (μ : Measure ℝ)
    [IsFiniteMeasureOnCompacts μ] :
    Nonempty (μ.FiniteSpanningSetsIn {S | ∃ a b : ℝ, a ≤ b ∧ Icc a b = S}) := by
  refine ⟨{
    set := fun n => Icc (-(n : ℝ)) (n : ℝ)
    set_mem := fun n => ⟨_, _, neg_le_self (Nat.cast_nonneg n), rfl⟩
    finite := fun _ => isCompact_Icc.measure_lt_top
    spanning := ?_ }⟩
  ext x
  simp
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  exact ⟨n, by linarith only [neg_abs_le x, hn], by linarith only [le_abs_self x, hn]⟩

/-- Radial translation invariance forces a product with the unit-radius angular section. -/
theorem bellman_translation_factorization (ρ : Measure (ℝ × ℝ))
    [IsFiniteMeasureOnCompacts ρ]
    (hρ : ∀ a : ℝ, Measure.map (fun q : ℝ × ℝ => (a + q.1, q.2)) ρ = ρ) :
    ρ = (volume : Measure ℝ).prod (bellmanUnitSection ρ) := by
  let F := bellmanUnitSection ρ
  let : IsFiniteMeasureOnCompacts F := bellmanUnitSection_finiteOnCompacts ρ
  let C : Set (Set ℝ) := {S | ∃ a b : ℝ, a ≤ b ∧ Icc a b = S}
  have hgen :=
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Icc ℝ)).symm
  have hpi : IsPiSystem C := isPiSystem_Icc id id
  obtain ⟨hvol⟩ := bellman_finiteSpanning_closedIntervals (volume : Measure ℝ)
  obtain ⟨hF⟩ := bellman_finiteSpanning_closedIntervals F
  apply Eq.symm
  apply Measure.prod_eq_generateFrom hgen hgen hpi hpi hvol hF
  rintro A ⟨a, b, hab, rfl⟩ B ⟨c, d, hcd, rfl⟩
  exact bellman_translation_rectangle ρ hρ measurableSet_Icc isCompact_Icc

/-- Radial integration by parts produces the source coefficient β-2. -/
theorem bellmanAngularRadial_integrationByParts (β a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (ζ : ℝ → ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hza : ζ a = 0) (hzb : ζ b = 0) :
    (∫ s in a..b, s ^ (2 - β) * deriv ζ s) =
      (β - 2) * (∫ s in a..b, s ^ (1 - β) * ζ s) := by
  have hp : ∀ s ∈ uIcc a b, 0 < s := by
    intro s hs
    rw [uIcc_of_le hab] at hs
    exact ha.trans_le hs.1
  have hw : ContDiffOn ℝ 1 (fun s : ℝ => s ^ (2 - β)) (uIcc a b) :=
    contDiffOn_id.rpow_const_of_ne fun s hs => (hp s hs).ne'
  have hac := hw.absolutelyContinuousOnInterval
  have hz : AbsolutelyContinuousOnInterval ζ a b :=
    ContDiffOn.absolutelyContinuousOnInterval
      (hζ.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffOn
  have he := hac.integral_mul_deriv_eq_deriv_mul hz
  rw [hza, hzb, mul_zero, mul_zero, sub_self, zero_sub] at he
  have hd : (∫ s in a..b, deriv (fun z : ℝ => z ^ (2 - β)) s * ζ s) =
      (2 - β) * (∫ s in a..b, s ^ (1 - β) * ζ s) := by
    calc
      _ = ∫ s in a..b, (2 - β) * (s ^ (1 - β) * ζ s) := by
        apply intervalIntegral.integral_congr
        intro s hs
        change deriv (fun z : ℝ => z ^ (2 - β)) s * ζ s =
          (2 - β) * (s ^ (1 - β) * ζ s)
        have hspos := hp s hs
        rw [(hasDerivAt_rpow_const (p := 2 - β) (Or.inl hspos.ne')).deriv]
        have hex : (2 - β) - 1 = 1 - β := by ring
        rw [hex]
        ring
      _ = _ := intervalIntegral.integral_const_mul _ _
  rw [hd] at he
  linear_combination he

section
variable (f : ℝ → ℝ) (y : ℝ)
include f y

/-- The oriented first angular moment from the source. -/
def bellmanAngularFirstMoment : ℝ := ∫ z in 0..y, z * f z

/-- The oriented second angular moment from the source. -/
def bellmanAngularSecondMoment : ℝ := ∫ z in 0..y, z ^ 2 * f z

end

/-- Local absolute continuity on ordered intervals also applies to oriented intervals. -/
theorem bellman_locallyAC_oriented {g : ℝ → ℝ}
    (hg : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval g a b) (a b : ℝ) :
    AbsolutelyContinuousOnInterval g a b := by
  rcases le_total a b with h | h
  · exact hg a b h
  · exact (hg b a h).symm

/-- Locally integrable angular densities have integrable polynomial moments on every interval. -/
theorem bellmanAngularMoment_intervalIntegrable {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (a b : ℝ) (n : ℕ) :
    IntervalIntegrable (fun z => z ^ n * f z) volume a b := by
  apply (intervalIntegrable_iff').mpr
  exact (hf.integrableOn_isCompact isCompact_uIcc).continuousOn_mul
    (by fun_prop) isCompact_uIcc

/-- Integrating the flux derivative gives its first-moment formula. -/
theorem bellmanAngularFlux_integrated (β : ℝ) (f J : ℝ → ℝ)
    (hJ : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval J a b)
    (hdJ : ∀ᵐ y ∂volume, deriv J y = -(β - 2) / 3 * y * f y) (y : ℝ) :
    J y = J 0 - ((β - 2) / 3) * bellmanAngularFirstMoment f y := by
  have he := (bellman_locallyAC_oriented hJ 0 y).integral_deriv_eq_sub
  have hc : (∫ z in 0..y, deriv J z) =
      -((β - 2) / 3) * bellmanAngularFirstMoment f y := by
    calc
      _ = ∫ z in 0..y, -((β - 2) / 3) * (z * f z) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hdJ] with z hz
        intro _
        rw [hz]
        ring
      _ = _ := by rw [intervalIntegral.integral_const_mul]; rfl
  rw [hc] at he
  linarith

/-- Two source interval integrations yield the exact angular identity. -/
theorem bellmanAngularDensity_integrated (β : ℝ) (f h J : ℝ → ℝ)
    (hf : LocallyIntegrable f volume)
    (hh : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval h a b)
    (hJ : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval J a b)
    (hdh : ∀ᵐ y ∂volume, deriv h y = J y - y ^ 2 * f y / 3)
    (hdJ : ∀ᵐ y ∂volume, deriv J y = -(β - 2) / 3 * y * f y) :
    ∀ y : ℝ, h y = h 0 + J 0 * y - ((β - 2) / 3) * y *
      bellmanAngularFirstMoment f y + ((β - 3) / 3) * bellmanAngularSecondMoment f y := by
  intro y
  have hJa := bellman_locallyAC_oriented hJ 0 y
  have hha := bellman_locallyAC_oriented hh 0 y
  have hid : AbsolutelyContinuousOnInterval (fun z : ℝ => z) 0 y :=
    (contDiff_id : ContDiff ℝ 1 (fun z : ℝ => z)).contDiffOn.absolutelyContinuousOnInterval
  have hip := hJa.integral_mul_deriv_eq_deriv_mul hid
  simp only [deriv_id'', mul_one, mul_zero, sub_zero] at hip
  have hm : (∫ z in 0..y, deriv J z * z) =
      -((β - 2) / 3) * bellmanAngularSecondMoment f y := by
    calc
      _ = ∫ z in 0..y, -((β - 2) / 3) * (z ^ 2 * f z) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hdJ] with z hz
        intro _
        rw [hz]
        ring
      _ = _ := by rw [intervalIntegral.integral_const_mul]; rfl
  rw [hm, bellmanAngularFlux_integrated β f J hJ hdJ y] at hip
  have hjInt : IntervalIntegrable J volume 0 y := hJa.continuousOn.intervalIntegrable
  have hmInt := bellmanAngularMoment_intervalIntegrable hf 0 y 2
  have hhe := hha.integral_deriv_eq_sub
  have hhInt : (∫ z in 0..y, deriv h z) =
      (∫ z in 0..y, J z) - bellmanAngularSecondMoment f y / 3 := by
    calc
      _ = ∫ z in 0..y, J z - (z ^ 2 * f z) / 3 := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hdh] with z hz
        intro _
        exact hz
      _ = _ := by
        rw [intervalIntegral.integral_sub hjInt (hmInt.div_const 3),
          intervalIntegral.integral_div]
        rfl
  rw [hhInt, hip] at hhe
  linear_combination -hhe

/-- The second angular moment is nonnegative on positive oriented intervals. -/
theorem bellmanAngularSecondMoment_nonneg {f : ℝ → ℝ}
    (hf : ∀ᵐ z ∂volume, 0 ≤ f z) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ bellmanAngularSecondMoment f y := by
  apply intervalIntegral.integral_nonneg_of_ae hy
  filter_upwards [hf] with z hz
  exact mul_nonneg (sq_nonneg z) hz

/-- On the positive half-line the second moment is bounded by y times the first moment. -/
theorem bellmanAngularSecondMoment_le {f : ℝ → ℝ}
    (hi : LocallyIntegrable f volume) (hf : ∀ᵐ z ∂volume, 0 ≤ f z)
    {y : ℝ} (hy : 0 ≤ y) :
    bellmanAngularSecondMoment f y ≤ y * bellmanAngularFirstMoment f y := by
  rw [bellmanAngularSecondMoment, bellmanAngularFirstMoment,
    ← intervalIntegral.integral_const_mul]
  have hfirst : IntervalIntegrable (fun z => z * f z) volume 0 y := by
    simpa only [pow_one] using bellmanAngularMoment_intervalIntegrable hi 0 y 1
  apply intervalIntegral.integral_mono_ae_restrict hy
    (bellmanAngularMoment_intervalIntegrable hi 0 y 2) (hfirst.const_mul y)
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [hf] with z hz
  intro hzy
  nlinarith [mul_nonneg (sub_nonneg.mpr hzy.2) (mul_nonneg hzy.1 hz)]

/-- The integrated angular identity bounds the positive first moment using nonnegative h. -/
theorem bellmanAngularFirstMoment_bound (β : ℝ) (f h J : ℝ → ℝ)
    (hβ : 3 ≤ β) (hi : LocallyIntegrable f volume)
    (hf : ∀ᵐ z ∂volume, 0 ≤ f z) (hh : ∀ y : ℝ, 0 ≤ h y)
    (he : ∀ y : ℝ, h y = h 0 + J 0 * y - ((β - 2) / 3) * y *
      bellmanAngularFirstMoment f y + ((β - 3) / 3) * bellmanAngularSecondMoment f y)
    {y : ℝ} (hy : 0 < y) :
    bellmanAngularFirstMoment f y ≤ 3 * (h 0 / y + J 0) := by
  have hm := bellmanAngularSecondMoment_le hi hf hy.le
  have hp : 0 ≤ (β - 3) / 3 := by linarith
  have hb := mul_le_mul_of_nonneg_left hm hp
  have hn := hh y
  rw [he y] at hn
  apply le_of_mul_le_mul_right (a := y) _ hy
  have heq : (3 * (h 0 / y + J 0)) * y = 3 * (h 0 + J 0 * y) := by
    field_simp [hy.ne']
  rw [heq]
  nlinarith
end

section
open MeasureTheory Set Filter
open scoped Topology
/-- A nonnegative angular solution of degree at least three has finite positive first moment. -/
theorem bellmanAngularFirstMoment_integrable (β : ℝ) (f h J : ℝ → ℝ)
    (hβ : 3 ≤ β) (hi : LocallyIntegrable f volume)
    (hf : ∀ᵐ z ∂volume, 0 ≤ f z) (hh : ∀ y : ℝ, 0 ≤ h y)
    (he : ∀ y : ℝ, h y = h 0 + J 0 * y - ((β - 2) / 3) * y *
      bellmanAngularFirstMoment f y + ((β - 3) / 3) * bellmanAngularSecondMoment f y) :
    IntegrableOn (fun z => z * f z) (Ioi 0) volume := by
  apply integrableOn_Ioi_of_intervalIntegral_norm_bounded (3 * (h 0 + J 0)) 0
    (b := fun y : ℝ => y) (l := atTop)
  · intro y
    simpa only [pow_one] using (bellmanAngularMoment_intervalIntegrable hi 0 y 1).1
  · exact tendsto_id
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have hyp : 0 < y := by linarith
    have hb := bellmanAngularFirstMoment_bound β f h J hβ hi hf hh he hyp
    have hh0 := hh 0
    have hdiv : h 0 / y ≤ h 0 := by
      apply (div_le_iff₀ hyp).mpr
      nlinarith
    have hn : (∫ z in 0..y, ‖z * f z‖) = bellmanAngularFirstMoment f y := by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le hyp.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hf] with z hz hfz
      rw [norm_eq_abs, abs_of_nonneg (mul_nonneg hz.1.le hfz)]
    rw [hn]
    linarith

/-- The first angular moment converges to the full positive first-moment integral. -/
theorem bellmanAngularFirstMoment_tendsto (f : ℝ → ℝ)
    (hi : IntegrableOn (fun z => z * f z) (Ioi 0) volume) :
    Tendsto (bellmanAngularFirstMoment f) atTop (𝓝 (∫ z in Ioi 0, z * f z)) :=
  intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id

/-- The full positive first moment is nonnegative for a nonnegative density. -/
theorem bellmanAngularFirstMoment_total_nonneg (f : ℝ → ℝ)
    (hf : ∀ᵐ z ∂volume, 0 ≤ f z) : 0 ≤ ∫ z in Ioi 0, z * f z := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hf] with z hz hfz
  exact mul_nonneg hz.le hfz
end

section
open Set
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- The strictly positive cone in the uniform continuous-function space. -/
def bellmanPositiveCone : Set C(X, ℝ) := {f | ∀ x, 0 < f x}

/-- Strict positivity is open in the uniform topology on a compact domain. -/
theorem bellmanPositiveCone_isOpen : IsOpen (bellmanPositiveCone (X := X)) := by
  simpa only [bellmanPositiveCone, mapsTo_univ_iff, mem_Ioi] using
    ContinuousMap.isOpen_setOfPred_mapsTo (X := X) (Y := ℝ) isCompact_univ isOpen_Ioi

omit [CompactSpace X] in
/-- The strictly positive cone is convex. -/
theorem bellmanPositiveCone_convex : Convex ℝ (bellmanPositiveCone (X := X)) := by
  intro f hf g hg a b ha hb hab x
  change 0 < a * f x + b * g x
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb' : b = 1 := by linarith only [hab]
    simpa only [zero_mul, zero_add, hb', one_mul] using hg x
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hf x)) (mul_nonneg hb (hg x).le)

/-- A subspace avoiding strict positivity has a normalized positive continuous separator. -/
theorem exists_bellman_positive_functional (S : Submodule ℝ C(X, ℝ))
    (hno : Disjoint (bellmanPositiveCone (X := X)) (S : Set C(X, ℝ))) :
    ∃ L : C(X, ℝ) →L[ℝ] ℝ,
      L 1 = 1 ∧ (∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ L f) ∧
      ∀ f ∈ S, L f = 0 := by
  have hd : Disjoint (bellmanPositiveCone (X := X))
      (S.topologicalClosure : Set C(X, ℝ)) :=
    hno.closure_right bellmanPositiveCone_isOpen
  obtain ⟨l, u, hl, hu⟩ := geometric_hahn_banach_open bellmanPositiveCone_convex
    bellmanPositiveCone_isOpen S.topologicalClosure.convex hd
  have hu0 : u ≤ 0 := by simpa only [map_zero] using hu 0 S.topologicalClosure.zero_mem
  have hz : ∀ f ∈ S.topologicalClosure, l f = 0 := by
    intro f hf
    by_contra hn
    have hc := hu (((u - 1) / l f) • f) (S.topologicalClosure.smul_mem _ hf)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at hc
    linarith only [hc]
  let g := -l
  have hgp : ∀ f ∈ bellmanPositiveCone, 0 < g f := by
    intro f hf
    change 0 < -l f
    linarith only [hl f hf, hu0]
  have hg1 := hgp 1 (fun _ => zero_lt_one)
  have hgn : ∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ g f := by
    intro f hf
    by_contra hn
    have hneg := lt_of_not_ge hn
    let c := (g 1 + 1) / (-g f)
    have hc : 0 < c := div_pos (by linarith only [hg1]) (neg_pos.mpr hneg)
    have hp : 1 + c • f ∈ bellmanPositiveCone := by
      intro x
      change 0 < 1 + c * f x
      exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc.le (hf x))
    have h := hgp (1 + c • f) hp
    rw [map_add, map_smul, smul_eq_mul] at h
    have he : c * g f = -(g 1 + 1) := by
      dsimp [c]
      field_simp [hneg.ne]
    rw [he] at h
    linarith only [h]
  refine ⟨(g 1)⁻¹ • g, ?_, ?_, ?_⟩
  · simp only [smul_apply, smul_eq_mul, inv_mul_cancel₀ hg1.ne']
  · intro f hf
    exact mul_nonneg (inv_nonneg.mpr hg1.le) (hgn f hf)
  · intro f hf
    have he := hz f (S.le_topologicalClosure hf)
    simp only [smul_apply, smul_eq_mul, g, neg_apply, he, neg_zero, mul_zero]
end

section
open Set MeasureTheory
open scoped CompactlySupported
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

/-- A normalized positive continuous functional has a probability representing it. -/
theorem exists_bellman_functional_probability (L : C(X, ℝ) →L[ℝ] ℝ)
    (h1 : L 1 = 1) (hpos : ∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ L f) :
    ∃ mu : Measure X, IsProbabilityMeasure mu ∧
      ∀ f : C(X, ℝ), ∫ x, f x ∂mu = L f := by
  let ell : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f => L f.toContinuousMap
      map_add' := fun f g => by
        exact map_add L _ _
      map_smul' := fun c f => by
        exact map_smul L _ _
      monotone' := fun f g hfg => by
        have hp := hpos (g.toContinuousMap - f.toContinuousMap)
          (fun x => sub_nonneg.mpr (hfg x))
        rw [map_sub] at hp
        exact sub_nonneg.mp hp }
  let mu := RealRMK.rieszMeasure ell
  have ht (f : C(X, ℝ)) : ∫ x, f x ∂mu = L f := by
    let fc : C_c(X, ℝ) := ⟨f, HasCompactSupport.of_compactSpace f⟩
    exact RealRMK.integral_rieszMeasure ell fc
  have hmass : mu.real univ = 1 := by
    simpa using (ht 1).trans h1
  exact ⟨mu, isProbabilityMeasure_iff_real.mpr hmass, ht⟩

/-- A continuous subspace avoiding strict positivity has an annihilating probability. -/
theorem exists_bellman_subspace_probability (S : Submodule ℝ C(X, ℝ))
    (hno : Disjoint (bellmanPositiveCone (X := X)) (S : Set C(X, ℝ))) :
    ∃ mu : Measure X, IsProbabilityMeasure mu ∧
      ∀ f ∈ S, ∫ x, f x ∂mu = 0 := by
  obtain ⟨L, h1, hpos, hS⟩ := exists_bellman_positive_functional S hno
  obtain ⟨mu, hmu, ht⟩ := exists_bellman_functional_probability L h1 hpos
  exact ⟨mu, hmu, fun f hf => (ht f).trans (hS f hf)⟩
end

section
open Set MeasureTheory
/-- The real position-velocity plane with its origin removed. No time coordinate is present. -/
abbrev BellmanPuncturedPlane := {q : ℝ × ℝ // q ≠ (0, 0)}

/-- The source's kinetic dilation, defined only for strictly positive scales. -/
def bellmanDilation (r : ℝ) (hr : 0 < r) :
    BellmanPuncturedPlane → BellmanPuncturedPlane := fun q =>
  ⟨(r ^ 3 * q.1.1, r * q.1.2), by
    intro h
    have hx := congrArg Prod.fst h
    have hv := congrArg Prod.snd h
    apply q.2
    apply Prod.ext
    · exact (mul_eq_zero.mp hx).resolve_left (pow_ne_zero 3 hr.ne')
    · exact (mul_eq_zero.mp hv).resolve_left hr.ne'⟩

/-- Literal measure-scaling meaning of density degree; no density is assumed to exist. -/
def HasBellmanDensityDegree (β : ℝ) (μ : Measure BellmanPuncturedPlane) : Prop :=
  ∀ (r : ℝ) (hr : 0 < r) (E : Set BellmanPuncturedPlane), MeasurableSet E →
    μ (bellmanDilation r hr '' E) = ENNReal.ofReal (r ^ (4 - β)) * μ E

/-- The stationary adjoint equation on the punctured plane, tested against smooth
compactly supported functions whose support avoids the origin. Both signs are positive
in the weak identity, corresponding to -∂X(vμ) + ∂vvη = 0. -/
def IsBellmanStationaryAdjointPair
    (μ η : Measure BellmanPuncturedPlane) : Prop :=
  ∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ {q : ℝ × ℝ | q ≠ (0, 0)} →
      (∫ q, q.1.2 * fderiv ℝ φ q.1 (1, 0) ∂μ) +
        (∫ q, fderiv ℝ (fun z => fderiv ℝ φ z (0, 1)) q.1 (0, 1) ∂η) = 0

/-- The exact admissible degrees after normalizing the ellipticity interval to [1, ratio].
Positive Radon measures mean nonnegative Borel measures, inner regular and finite on
compact sets, on the actual punctured plane. The pair, not its density, is nonzero. -/
def bellmanAdmissibleDegrees (ratio : ℝ) : Set ℝ :=
  {β | ∃ μ η : Measure BellmanPuncturedPlane,
    IsFiniteMeasureOnCompacts μ ∧ Measure.InnerRegular μ ∧
    IsFiniteMeasureOnCompacts η ∧ Measure.InnerRegular η ∧
    (μ ≠ 0 ∨ η ≠ 0) ∧ μ ≤ η ∧ η ≤ ENNReal.ofReal ratio • μ ∧
    IsBellmanStationaryAdjointPair μ η ∧
    HasBellmanDensityDegree β μ ∧ HasBellmanDensityDegree β η}
end

/-- The anisotropic position-velocity dilation on the ambient plane. -/
def bellmanPlaneDilation (r : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (r ^ 3 * q.1, r * q.2)

section
variable (q : ℝ × ℝ)

/-- The polynomial whose sixth root is the source gauge. -/
def bellmanGaugePower : ℝ := q.1 ^ 2 + q.2 ^ 6

/-- The source gauge, with homogeneous dimension four. -/
def bellmanGauge : ℝ := bellmanGaugePower q ^ (1 / 6 : ℝ)

/-- The gauge polynomial is nonnegative. -/
theorem bellmanGaugePower_nonneg : 0 ≤ bellmanGaugePower q :=
  add_nonneg (sq_nonneg q.1) (Even.pow_nonneg (by decide : Even 6) q.2)

/-- The gauge polynomial vanishes precisely at the origin. -/
theorem bellmanGaugePower_eq_zero_iff :
    bellmanGaugePower q = 0 ↔ q = (0, 0) := by
  constructor
  · intro h
    change q.1 ^ 2 + q.2 ^ 6 = 0 at h
    have hx := le_antisymm
      (by nlinarith only [h, Even.pow_nonneg (by decide : Even 6) q.2]) (sq_nonneg q.1)
    have hv : q.2 ^ 6 = 0 := by
      change q.1 ^ 2 + q.2 ^ 6 = 0 at h
      rw [hx, zero_add] at h
      exact h
    exact Prod.ext ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hx)
      ((pow_eq_zero_iff (by decide : (6 : ℕ) ≠ 0)).mp hv)
  · rintro rfl
    norm_num [bellmanGaugePower]

end

section
variable (r : ℝ)

/-- The gauge polynomial scales with degree six. -/
theorem bellmanGaugePower_dilation (q : ℝ × ℝ) :
    bellmanGaugePower (bellmanPlaneDilation r q) = r ^ 6 * bellmanGaugePower q := by
  dsimp [bellmanGaugePower, bellmanPlaneDilation]
  ring

/-- The gauge has degree one under positive kinetic dilation. -/
theorem bellmanGauge_dilation (hr : 0 < r) (q : ℝ × ℝ) :
    bellmanGauge (bellmanPlaneDilation r q) = r * bellmanGauge q := by
  rw [bellmanGauge, bellmanGaugePower_dilation,
    mul_rpow (pow_nonneg hr.le 6) (bellmanGaugePower_nonneg q)]
  have h : (r ^ 6) ^ (1 / 6 : ℝ) = r := by
    convert pow_rpow_inv_natCast hr.le (by decide : (6 : ℕ) ≠ 0) using 1
    norm_num
  rw [h]
  rfl

/-- Positive dilation preserves the punctured plane. -/
theorem bellmanPlaneDilation_ne_zero (hr : 0 < r) (q : ℝ × ℝ)
    (hq : q ≠ (0, 0)) : bellmanPlaneDilation r q ≠ (0, 0) := by
  intro h
  apply hq
  have hx := congrArg Prod.fst h
  have hv := congrArg Prod.snd h
  exact Prod.ext ((mul_eq_zero.mp hx).resolve_left (pow_ne_zero 3 hr.ne'))
    ((mul_eq_zero.mp hv).resolve_left hr.ne')

end

/-- Kinetic dilations compose multiplicatively. -/
theorem bellmanPlaneDilation_comp (r s : ℝ) (q : ℝ × ℝ) :
    bellmanPlaneDilation r (bellmanPlaneDilation s q) = bellmanPlaneDilation (r * s) q := by
  apply Prod.ext <;> dsimp [bellmanPlaneDilation] <;> ring

end HypoellipticAleksandrov.KineticAleksandrov
