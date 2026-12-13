module

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Order.Monotone
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.Normed.Ring.InfiniteSum

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

variable {X Y : Type*}

section
open MeasureTheory Set TopologicalSpace
open scoped CompactlySupported ENNReal
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X]

omit [SecondCountableTopology X] [PseudoMetrizableSpace X] in
/-- A positive contraction functional has a Riesz measure of total mass at most one. -/
theorem boundaryFunctional_rieszMeasure_mass (ℓ : C_c(X, ℝ) →ₚ[ℝ] ℝ)
    (hbd : ∀ (f : C_c(X, ℝ)) (c : ℝ), 0 ≤ c → (∀ x, |f x| ≤ c) → |ℓ f| ≤ c) :
    RealRMK.rieszMeasure ℓ univ ≤ 1 := by
  have hreg := RealRMK.regular_rieszMeasure ℓ
  rw [(MeasureTheory.Measure.Regular.innerRegular).measure_eq_iSup isOpen_univ]
  refine iSup_le fun K => iSup_le fun _ => iSup_le fun hKc => ?_
  obtain ⟨f, hf1, hfc, -, hf01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hKc isOpen_univ (subset_univ K)
  let g : C_c(X, ℝ) := ⟨f, hfc⟩
  have hg : ∀ x, 0 ≤ g x := fun x => (hf01 x).1
  refine (RealRMK.rieszMeasure_le_of_eq_one ℓ hg hKc fun x hx => hf1 hx).trans ?_
  have hb := hbd g 1 zero_le_one fun x => by
    rw [abs_of_nonneg (hg x)]
    exact (hf01 x).2
  calc ENNReal.ofReal (ℓ g) ≤ ENNReal.ofReal 1 :=
      ENNReal.ofReal_le_ofReal (le_of_abs_le hb)
    _ = 1 := ENNReal.ofReal_one

/-- Full compact-test characterization determines exactly one subprobability measure. -/
theorem existsUnique_boundaryFunctional_measure (ℓ : C_c(X, ℝ) →ₚ[ℝ] ℝ)
    (hbd : ∀ (f : C_c(X, ℝ)) (c : ℝ), 0 ≤ c → (∀ x, |f x| ≤ c) → |ℓ f| ≤ c) :
    ∃! μ : Measure X, μ univ ≤ 1 ∧ ∀ f : C_c(X, ℝ), ∫ x, f x ∂μ = ℓ f := by
  refine ⟨RealRMK.rieszMeasure ℓ,
    ⟨boundaryFunctional_rieszMeasure_mass ℓ hbd,
      fun f => RealRMK.integral_rieszMeasure ℓ f⟩,
    ?_⟩
  intro μ hμ
  let : IsFiniteMeasure μ := ⟨hμ.1.trans_lt (by simp)⟩
  exact Measure.ext_of_integral_eq_on_compactlySupported fun f => by
    rw [hμ.2 f, RealRMK.integral_rieszMeasure]
end

/-- Regularized absolute value with squared regularization parameter. -/
def velocityConvexProfile (R v : ℝ) : ℝ := Real.sqrt (R + v ^ 2)

section
variable {R : ℝ} (hR : 0 < R)
include hR

/-- First derivative of the convex profile. -/
theorem velocityConvexProfile_hasDerivAt (v : ℝ) :
    HasDerivAt (velocityConvexProfile R) (v / Real.sqrt (R + v ^ 2)) v := by
  have hd : HasDerivAt (fun w : ℝ => R + w ^ 2) (2 * v) v := by
    have hpow : HasDerivAt (fun w : ℝ => w ^ 2) (2 * v) v := by
      simpa using hasDerivAt_pow 2 v
    exact hpow.const_add R
  have h := hd.sqrt
    (ne_of_gt (add_pos_of_pos_of_nonneg hR (sq_nonneg v)))
  convert h using 1
  · rfl
  · field_simp

/-- The total first derivative agrees with the explicit smooth formula. -/
theorem velocityConvexProfile_deriv :
    deriv (velocityConvexProfile R) = fun v => v / Real.sqrt (R + v ^ 2) := by
  funext v
  exact (velocityConvexProfile_hasDerivAt hR v).deriv

/-- Second derivative of the convex profile. -/
theorem velocityConvexProfile_second_deriv (v : ℝ) :
    deriv (deriv (velocityConvexProfile R)) v =
      R / Real.sqrt (R + v ^ 2) ^ 3 := by
  rw [velocityConvexProfile_deriv hR]
  have hp := add_pos_of_pos_of_nonneg hR (sq_nonneg v)
  have hs := ne_of_gt (Real.sqrt_pos.2 hp)
  have hd := (hasDerivAt_id v).div (velocityConvexProfile_hasDerivAt hR v) hs
  change deriv (id / velocityConvexProfile R) v = _
  rw [hd.deriv]
  dsimp only [velocityConvexProfile, id_eq]
  have hsq := Real.sq_sqrt hp.le
  field_simp
  nlinarith

end

/-- The second derivative controls the entire velocity band with a uniform constant. -/
theorem velocityConvexProfile_band_lower {r v : ℝ} (hr : 0 < r)
    (hv : |v| ≤ 3 * r) :
    1 / (64 * r) ≤ r ^ 2 / Real.sqrt (r ^ 2 + v ^ 2) ^ 3 := by
  have hp := add_pos_of_pos_of_nonneg (sq_pos_of_pos hr)
    (sq_nonneg v)
  have hs := Real.sqrt_pos.2 hp
  have hsq := Real.sq_sqrt hp.le
  have hv2 : v ^ 2 ≤ 9 * r ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg v) hv 2
    rw [sq_abs] at h
    nlinarith only [h]
  have hb : Real.sqrt (r ^ 2 + v ^ 2) ≤ 4 * r := by
    nlinarith
  have hc : Real.sqrt (r ^ 2 + v ^ 2) ^ 3 ≤ 64 * r ^ 3 := by nlinarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith

/-- Increasing the squared regularization by `h` changes the profile by at most `sqrt h`.
This bound is independent of the velocity. -/
theorem velocityConvexProfile_increment {R h : ℝ} (hR : 0 ≤ R) (hh : 0 ≤ h)
    (v : ℝ) :
    0 ≤ velocityConvexProfile (R + h) v - velocityConvexProfile R v ∧
      velocityConvexProfile (R + h) v - velocityConvexProfile R v ≤ Real.sqrt h := by
  have ha := add_nonneg hR (sq_nonneg v)
  have hb : 0 ≤ R + h + v ^ 2 := by linarith
  have hs := Real.sqrt_nonneg (R + v ^ 2)
  have ht := Real.sqrt_nonneg (R + h + v ^ 2)
  have hu := Real.sqrt_nonneg h
  have hx := Real.sq_sqrt ha
  have hy := Real.sq_sqrt hb
  have hz := Real.sq_sqrt hh
  have hm : Real.sqrt (R + v ^ 2) ≤ Real.sqrt (R + h + v ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  unfold velocityConvexProfile
  constructor
  · linarith
  · nlinarith [mul_nonneg hs hu]

section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
/-- The actual measure bind obeys Bochner Fubini for an integrable real test. -/
theorem nested_integral_bind [MeasurableSpace X] [MeasurableSpace Y]
    (nu : Measure X) [IsFiniteMeasure nu] (k : X → Measure Y) (hk : Measurable k)
    (f : Y → ℝ) (hf : Integrable f (nu.bind k)) :
    (∫ y, f y ∂nu.bind k) = ∫ x, ∫ y, f y ∂k x ∂nu := by
  let K : Kernel X Y := ⟨k, hk⟩
  have heq : (K ∘ₖ Kernel.const Unit nu) () = nu.bind k := by rfl
  have hi := heq.symm ▸ hf
  have h := Kernel.integral_comp hi
  rw [heq] at h
  exact h

/-- Mapping starting points before an actual measurable mixture equals precomposing its family. -/
theorem nested_bind_map {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (nu : Measure X) (f : X → Y) (hf : Measurable f)
    (k : Y → Measure Z) (hk : Measurable k) :
    (nu.map f).bind k = nu.bind (k ∘ f) := by
  ext B hB
  rw [Measure.bind_apply hB hk.aemeasurable,
    Measure.bind_apply hB (hk.comp hf).aemeasurable]
  exact lintegral_map' ((Measure.measurable_coe hB).comp hk).aemeasurable hf.aemeasurable

/-- Restricting an actual measurable measure family remains measurable. -/
theorem nested_measurable_family_restrict [MeasurableSpace X] [MeasurableSpace Y]
    (k : X → Measure Y) (hk : Measurable k) (S : Set Y) (hS : MeasurableSet S) :
    Measurable (fun x => (k x).restrict S) := by
  apply Measure.measurable_measure.mpr
  intro B hB
  have heq : (fun x => (k x).restrict S B) = fun x => k x (B ∩ S) :=
    funext (fun x => Measure.restrict_apply hB)
  rw [heq]
  exact (Measure.measurable_coe (hB.inter hS)).comp hk

/-- Restriction commutes with the actual measurable measure integral. -/
theorem nested_bind_restrict [MeasurableSpace X] [MeasurableSpace Y]
    (nu : Measure X) (k : X → Measure Y) (hk : Measurable k)
    (S : Set Y) (hS : MeasurableSet S) :
    (nu.bind k).restrict S = nu.bind (fun x => (k x).restrict S) := by
  ext B hB
  rw [Measure.restrict_apply hB, Measure.bind_apply (hB.inter hS) hk.aemeasurable,
    Measure.bind_apply hB (nested_measurable_family_restrict k hk S hS).aemeasurable]
  exact lintegral_congr_ae (Filter.Eventually.of_forall
    (fun x => (Measure.restrict_apply hB).symm))

/-- Subtype pullback of a measurable physical family remains measurable on a Borel carrier. -/
theorem nested_measurable_family_comap [MeasurableSpace X] [MeasurableSpace Y]
    (k : X → Measure Y) (hk : Measurable k) (S : Set Y) (hS : MeasurableSet S) :
    Measurable (fun x => (k x).comap (Subtype.val : S → Y)) := by
  apply Measure.measurable_measure.mpr
  intro B hB
  have heq := funext (fun x =>
        (MeasurableEmbedding.subtype_coe hS).comap_apply (k x) B)
  rw [heq]
  exact (Measure.measurable_coe
    ((MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr hB)).comp hk

/-- Subtype pullback commutes with genuine measurable mixtures on a Borel carrier. -/
theorem nested_comap_bind [MeasurableSpace X] [MeasurableSpace Y]
    (nu : Measure X) (k : X → Measure Y) (hk : Measurable k)
    (S : Set Y) (hS : MeasurableSet S) :
    (nu.bind k).comap (Subtype.val : S → Y) =
      nu.bind (fun x => (k x).comap (Subtype.val : S → Y)) := by
  ext B hB
  rw [(MeasurableEmbedding.subtype_coe hS).comap_apply]
  rw [Measure.bind_apply ((MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr hB)
    hk.aemeasurable, Measure.bind_apply hB
      (nested_measurable_family_comap k hk S hS).aemeasurable]
  exact lintegral_congr_ae (Filter.Eventually.of_forall (fun x =>
    ((MeasurableEmbedding.subtype_coe hS).comap_apply (k x) B).symm))

/-- Sums of actual measurable measure families are measurable. -/
theorem nested_measurable_family_add [MeasurableSpace X] [MeasurableSpace Y]
    (k l : X → Measure Y) (hk : Measurable k) (hl : Measurable l) :
    Measurable (fun x => k x + l x) := by fun_prop

/-- Actual measure mixtures distribute over sums of measurable measure families. -/
theorem nested_bind_add [MeasurableSpace X] [MeasurableSpace Y]
    (nu : Measure X) (k l : X → Measure Y) (hk : Measurable k) (hl : Measurable l) :
    nu.bind (fun x => k x + l x) = nu.bind k + nu.bind l := by
  ext B hB
  rw [Measure.bind_apply hB (nested_measurable_family_add k l hk hl).aemeasurable,
    Measure.add_apply, Measure.bind_apply hB hk.aemeasurable,
    Measure.bind_apply hB hl.aemeasurable]
  simp
  exact lintegral_add_left ((Measure.measurable_coe hB).comp hk) _
end

section
open Set MeasureTheory Filter
open scoped ENNReal
/-- The positive extended Lq norm, before converting a finite density to real values. -/
def positionPositiveNorm {X : Type*} [MeasurableSpace X]
    (m : Measure X) (q : ℝ) (f : X → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x, f x ^ q ∂m) ^ (1 / q)

/-- Positive real powers commute with arbitrary indexed suprema in ENNReal. -/
theorem position_rpow_iSup {ι : Sort*} (a : ι → ℝ≥0∞) (q : ℝ) (hq : 0 < q) :
    (⨆ i, a i) ^ q = ⨆ i, a i ^ q :=
  Monotone.map_iSup_of_continuousAt (ENNReal.continuous_rpow_const (y := q)).continuousAt
    (fun _ _ h => ENNReal.rpow_le_rpow h hq.le)
    (ENNReal.zero_rpow_of_pos hq)

/-- The extended positive Lq norm satisfies the finite triangle inequality. -/
theorem positionPositiveNorm_add {X : Type*} [MeasurableSpace X]
    (m : Measure X) (q : ℝ) (hq : 1 ≤ q) (f g : X → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g) :
    positionPositiveNorm m q (f + g) ≤
      positionPositiveNorm m q f + positionPositiveNorm m q g :=
  ENNReal.lintegral_Lp_add_le hf.aemeasurable hg.aemeasurable hq

/-- The extended positive Lq norm satisfies the finite-sum triangle inequality. -/
theorem positionPositiveNorm_finsetSum {X ι : Type*} [MeasurableSpace X]
    (m : Measure X) (q : ℝ) (hq : 1 ≤ q) (f : ι → X → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) (S : Finset ι) :
    positionPositiveNorm m q (fun x => ∑ i ∈ S, f i x) ≤
      ∑ i ∈ S, positionPositiveNorm m q (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, positionPositiveNorm,
      ENNReal.zero_rpow_of_pos (by linarith : 0 < q), lintegral_zero,
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr (by linarith : 0 < q)), le_refl]
  | @insert i S hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (positionPositiveNorm_add m q hq _ _ (hf i)
      (Finset.measurable_sum S (fun j _ => hf j))).trans (add_le_add le_rfl ih)

/-- Countably many positive densities obey Minkowski without an integrability side premise. -/
theorem positionPositiveNorm_tsum {X ι : Type*} [MeasurableSpace X] [Countable ι]
    (m : Measure X) (q : ℝ) (hq : 1 ≤ q) (f : ι → X → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    positionPositiveNorm m q (fun x => ∑' i, f i x) ≤
      ∑' i, positionPositiveNorm m q (f i) := by
  classical
  have hq0 : 0 < q := by linarith
  have hm (S : Finset ι) :=
    (Finset.measurable_sum S (fun i _ => hf i)).pow_const q
  have hd : Directed (· ≤ ·) (fun S : Finset ι => fun x => (∑ i ∈ S, f i x) ^ q) := by
    intro S T
    refine ⟨S ∪ T, ?_, ?_⟩
    · intro x
      exact ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset_of_nonneg
        Finset.subset_union_left (fun _ _ _ => zero_le)) hq0.le
    · intro x
      exact ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset_of_nonneg
        Finset.subset_union_right (fun _ _ _ => zero_le)) hq0.le
  have he : positionPositiveNorm m q (fun x => ∑' i, f i x) =
      ⨆ S : Finset ι, positionPositiveNorm m q (fun x => ∑ i ∈ S, f i x) := by
    unfold positionPositiveNorm
    simp_rw [ENNReal.tsum_eq_iSup_sum, position_rpow_iSup _ q hq0]
    rw [lintegral_iSup_directed_of_measurable hm hd,
      position_rpow_iSup _ (1 / q) (one_div_pos.mpr hq0)]
  rw [he]
  refine iSup_le (fun S => (positionPositiveNorm_finsetSum m q hq f hf S).trans ?_)
  exact ENNReal.sum_le_tsum S
end

section
open MeasureTheory
open scoped ENNReal
/-- Holder bounds the q-power of a finite positive integral by its mass and power integral. -/
theorem position_integral_rpow_le {X : Type*} [MeasurableSpace X]
    (nu : Measure X) (f : X → ℝ≥0∞) (hf : Measurable f) (q : ℝ) (hq : 1 < q) :
    (∫⁻ x, f x ∂nu) ^ q ≤ (nu Set.univ) ^ (q - 1) * ∫⁻ x, f x ^ q ∂nu := by
  have hc : q.HolderConjugate (q / (q - 1)) := Real.holderConjugate_iff.mpr
    ⟨hq, by field_simp; ring⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq nu hc hf.aemeasurable
    (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
  have he : q / (q / (q - 1)) = q - 1 := by
    field_simp
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
    one_mul] at h
  apply (ENNReal.rpow_le_rpow h (by linarith)).trans_eq
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul,
    one_div_mul_cancel (by linarith : q ≠ 0), ENNReal.rpow_one,
    ← ENNReal.rpow_mul, div_mul_eq_mul_div, one_mul, he, mul_comm]

/-- Positive powers combine with one additional factor, including zero and infinity. -/
theorem position_rpow_sub_one_mul (x : ℝ≥0∞) (q : ℝ) (hq : 1 ≤ q) :
    x ^ (q - 1) * x = x ^ q := by
  calc
    _ = x ^ (q - 1) * x ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
    _ = x ^ ((q - 1) + 1) :=
      (ENNReal.rpow_add_of_nonneg (q - 1) 1 (by linarith) (by norm_num)).symm
    _ = x ^ q := by rw [sub_add_cancel]
end

section
open Set MeasureTheory
open scoped ENNReal
/-- Weighted positive sums satisfy the q-power form of Holder's inequality. -/
theorem position_weighted_tsum_rpow_le {ι : Type*} [Countable ι]
    (w a : ι → ℝ≥0∞) (q : ℝ) (hq : 1 < q) :
    (∑' i, w i * a i) ^ q ≤ (∑' i, w i) ^ (q - 1) * ∑' i, w i * a i ^ q := by
  let : MeasurableSpace ι := ⊤
  have hm (f : ι → ℝ≥0∞) : Measurable f := measurable_from_top
  have h := position_integral_rpow_le (Measure.count.withDensity w) a (hm a) q hq
  have hw : (Measure.count.withDensity w) univ = ∑' i, w i := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count]
  rw [hw, lintegral_withDensity_eq_lintegral_mul _ (hm w) (hm a),
    lintegral_withDensity_eq_lintegral_mul _ (hm w) ((hm a).pow_const q),
    lintegral_count, lintegral_count] at h
  exact h

/-- Translation-invariant positive convolution is bounded on the q-power counting norm. -/
theorem position_two_index_young {ι : Type*} [AddCommGroup ι] [Countable ι]
    (w a : ι → ℝ≥0∞) (q : ℝ) (hq : 1 < q) :
    (∑' g, (∑' h, w h * a (g - h)) ^ q) ≤
      (∑' h, w h) ^ q * ∑' g, a g ^ q := by
  calc
    _ ≤ ∑' g, (∑' h, w h) ^ (q - 1) * ∑' h, w h * a (g - h) ^ q :=
      ENNReal.tsum_le_tsum (fun g => position_weighted_tsum_rpow_le w
        (fun h => a (g - h)) q hq)
    _ = (∑' h, w h) ^ (q - 1) * ∑' h, w h * ∑' g, a (g - h) ^ q := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
      congr 1
      apply tsum_congr
      intro h
      exact ENNReal.tsum_mul_left
    _ = (∑' h, w h) ^ (q - 1) * ((∑' h, w h) * ∑' g, a g ^ q) := by
      have hshift (h : ι) : (∑' g, a (g - h) ^ q) = ∑' g, a g ^ q :=
        (Equiv.subRight h).tsum_eq (fun g => a g ^ q)
      simp_rw [hshift]
      rw [ENNReal.tsum_mul_right]
    _ = (∑' h, w h) ^ q * ∑' g, a g ^ q := by
      rw [← mul_assoc, position_rpow_sub_one_mul _ q hq.le]
end

section
open scoped ENNReal
/-- A product exponential majorant on the literal two-index lattice. -/
def positionYoungKernel (d : ℝ) (z : ℤ × ℤ) : ℝ :=
  Real.exp (-d * |(z.1 : ℝ)|) * Real.exp (-d * |(z.2 : ℝ)|)

/-- Finite-speed overlap is majorized by a separable exponential kernel. -/
theorem position_overlap_majorant (c h k : ℝ) (hc : 0 < c) (hh : 0 ≤ h)
    (hk : |k| ≤ 5 * (h + 1)) :
    Real.exp (-c * max (h - 1) 0) ≤
      Real.exp (2 * c) * (Real.exp (-(c / 12) * |h|) * Real.exp (-(c / 12) * |k|)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [abs_of_nonneg hh]
  have hm := le_max_left (h - 1) 0
  have hm0 := le_max_right (h - 1) 0
  nlinarith

section
variable (d : ℝ) (hd : 0 < d)
include hd

/-- Exponential absolute-value tails on the integer grid are summable. -/
theorem position_exp_abs_summable :
    Summable (fun k : ℤ => Real.exp (-d * |(k : ℝ)|)) := by
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor
  · have h := (Real.summable_exp_nat_mul_iff).mpr (show -d < 0 by linarith)
    simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), mul_comm]
      using h
  · have h := (Real.summable_exp_nat_mul_iff).mpr (show -d < 0 by linarith)
    simpa only [Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), mul_comm] using h

/-- The two-index majorant has finite real l1 mass. -/
theorem positionYoungKernel_summable :
    Summable (positionYoungKernel d) := by
  exact (position_exp_abs_summable d hd).mul_of_nonneg
    (position_exp_abs_summable d hd) (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le)
end

end

/-- The quadratic weight gives a uniform constant after its exact radius cancellation. -/
theorem positionStart_slab_arithmetic (r C n F I : ℝ) (hr : 0 < r) (hC : 0 ≤ C)
    (hF : 0 ≤ F) (hI : 0 ≤ I)
    (h : 5 * r ^ 2 / 16 * n ≤ 9 * r ^ 2 / 16 * F + C * I) :
    n ≤ (9 / 5 + 16 * C / 5) * (F + r ^ (-2 : ℤ) * I) := by
  have hw : 0 < 5 * r ^ 2 / 16 := by positivity
  have he : 5 * r ^ 2 / 16 * (9 / 5 * F + (16 * C / 5) * r ^ (-2 : ℤ) * I) =
      9 * r ^ 2 / 16 * F + C * I := by
    rw [zpow_neg, zpow_ofNat]
    field_simp [hr.ne']
  have hn : n ≤ 9 / 5 * F + (16 * C / 5) * r ^ (-2 : ℤ) * I :=
    le_of_mul_le_mul_left (h.trans_eq he.symm) hw
  have hpos : 0 ≤ r ^ (-2 : ℤ) * I := mul_nonneg (zpow_nonneg hr.le _) hI
  calc
    n ≤ 9 / 5 * F + (16 * C / 5) * r ^ (-2 : ℤ) * I := hn
    _ ≤ (9 / 5 + 16 * C / 5) * F +
        (9 / 5 + 16 * C / 5) * (r ^ (-2 : ℤ) * I) := by
      rw [mul_assoc]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (by linarith only [hC]) hF)
        (mul_le_mul_of_nonneg_right (by linarith) hpos)
    _ = _ := by ring

/-- A numerical radius factor making the Holder error at most half the positive height. -/
def returnHolderRadiusFactor (alpha D : ℝ) : ℝ := (1 / (2 * (D + 1))) ^ (1 / alpha)

/-- The fixed radius factor is positive and at most one. -/
theorem returnHolderRadiusFactor_bounds (alpha D : ℝ) (ha : 0 < alpha) (hD : 0 < D) :
    0 < returnHolderRadiusFactor alpha D ∧ returnHolderRadiusFactor alpha D ≤ 1 := by
  have hb : 0 < 1 / (2 * (D + 1)) := by positivity
  have hb1 : 1 / (2 * (D + 1)) ≤ 1 := by
    apply (div_le_one (by positivity : 0 < 2 * (D + 1))).mpr
    linarith
  exact ⟨Real.rpow_pos_of_pos hb _, Real.rpow_le_one hb.le hb1 (by positivity)⟩

/-- A value-relative radius makes the absolute modulus smaller than half that value. -/
theorem return_holder_radius (alpha D h value M : ℝ)
    (ha : 0 < alpha) (hD : 0 < D) (hh : 0 < h)
    (hvalue : 0 < value) (hM : 0 < M) (hvalueM : value ≤ M) :
    let ell := returnHolderRadiusFactor alpha D * h * (value / M) ^ (1 / alpha)
    0 < ell ∧ ell ≤ h ∧ D * M * (ell / h) ^ alpha ≤ value / 2 := by
  let δ := returnHolderRadiusFactor alpha D
  have hδ := returnHolderRadiusFactor_bounds alpha D ha hD
  have hratio := div_pos hvalue hM
  have hratio1 := (div_le_one hM).mpr hvalueM
  have hroot : 0 < (value / M) ^ (1 / alpha) := Real.rpow_pos_of_pos hratio _
  have hroot1 : (value / M) ^ (1 / alpha) ≤ 1 :=
    Real.rpow_le_one hratio.le hratio1 (by positivity)
  have hδpower : δ ^ alpha = 1 / (2 * (D + 1)) := by
    dsimp [δ, returnHolderRadiusFactor]
    rw [← Real.rpow_mul (by positivity : 0 ≤ 1 / (2 * (D + 1))), one_div_mul_cancel ha.ne', Real.rpow_one]
  have hpower : (δ * h * (value / M) ^ (1 / alpha) / h) ^ alpha =
      (1 / (2 * (D + 1))) * (value / M) := by
    have he : δ * h * (value / M) ^ (1 / alpha) / h =
        δ * (value / M) ^ (1 / alpha) := by field_simp
    rw [he, Real.mul_rpow hδ.1.le hroot.le, hδpower,
      ← Real.rpow_mul hratio.le, one_div_mul_cancel ha.ne', Real.rpow_one]
  refine ⟨mul_pos (mul_pos hδ.1 hh) hroot, ?_, ?_⟩
  · have hprod := mul_le_mul hδ.2 hroot1 hroot.le zero_le_one
    have he := mul_le_mul_of_nonneg_right hprod hh.le
    dsimp only [δ] at *
    nlinarith
  · change D * M * (δ * h * (value / M) ^ (1 / alpha) / h) ^ alpha ≤ value / 2
    rw [hpower]
    have he : D * M * (1 / (2 * (D + 1)) * (value / M)) =
        (D / (2 * (D + 1))) * value := by field_simp
    rw [he]
    have hcoef : D / (2 * (D + 1)) ≤ 1 / 2 := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * (D + 1))).mpr
      linarith
    exact (mul_le_mul_of_nonneg_right hcoef hvalue.le).trans_eq (by ring)

/-- The height-relative radius produces the source nonlinear height expression. -/
theorem return_holder_height_factor (alpha beta c δ h value M : ℝ)
    (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hvalue : 0 < value) (hM : 0 < M) :
    c * (δ * h * (value / M) ^ (1 / alpha)) ^ beta * (value / 2) =
      (c * δ ^ beta / 2) * h ^ beta * value ^ (1 + beta / alpha) * M ^ (-beta / alpha) := by
  rw [Real.mul_rpow (mul_nonneg hδ hh) (Real.rpow_nonneg (div_nonneg hvalue.le hM.le) _),
    Real.mul_rpow hδ hh, ← Real.rpow_mul (div_nonneg hvalue.le hM.le)]
  have he : 1 / alpha * beta = beta / alpha := by ring
  rw [he, Real.div_rpow hvalue.le hM.le, Real.rpow_add hvalue,
    Real.rpow_one, neg_div, Real.rpow_neg hM.le]
  ring

/-- A nonlinear height comparison implies a linear absorption bound. -/
theorem return_height_absorption (beta gamma c eps d Ma Mb U : ℝ)
    (hgamma : 0 < gamma) (hc : 0 < c) (heps : 0 < eps) (hd : 0 < d)
    (hMa : 0 ≤ Ma) (hMb : Ma ≤ Mb) (hU : 0 ≤ U)
    (hheight : 0 < Mb → c * d ^ beta * Ma ^ (1 + gamma) * Mb ^ (-gamma) ≤ U) :
    Ma ≤ eps * Mb + (c * eps ^ gamma)⁻¹ * d ^ (-beta) * U := by
  have hMb0 := hMa.trans hMb
  have herr0 : 0 ≤ (c * eps ^ gamma)⁻¹ * d ^ (-beta) * U := by positivity
  by_cases hsmall : Ma ≤ eps * Mb
  · exact hsmall.trans (le_add_of_nonneg_right herr0)
  have hlarge := lt_of_not_ge hsmall
  have hMapos := (mul_nonneg heps.le hMb0).trans_lt hlarge
  have hMbpos := hMapos.trans_le hMb
  have hpow := Real.rpow_le_rpow (mul_nonneg hMb0 heps.le)
    (by nlinarith : Mb * eps ≤ Ma) hgamma.le
  rw [Real.mul_rpow hMb0 heps.le] at hpow
  have hinv : Mb ^ gamma * Mb ^ (-gamma) = 1 := by
    rw [← Real.rpow_add hMbpos, add_neg_cancel, Real.rpow_zero]
  have hmul := mul_le_mul_of_nonneg_right hpow
    (mul_nonneg hMa (Real.rpow_nonneg hMb0 (-gamma)))
  have hlower : eps ^ gamma * Ma ≤ Ma ^ (1 + gamma) * Mb ^ (-gamma) := by
    rw [Real.rpow_add hMapos, Real.rpow_one]
    calc
      _ = (eps ^ gamma * Ma) * (Mb ^ gamma * Mb ^ (-gamma)) := by rw [hinv, mul_one]
      _ = (Mb ^ gamma * eps ^ gamma) * (Ma * Mb ^ (-gamma)) := by ring
      _ ≤ _ := hmul
      _ = _ := by ring
  have hineq := (mul_le_mul_of_nonneg_left hlower
    (mul_nonneg hc.le (Real.rpow_nonneg hd.le beta))).trans
    (by simpa only [mul_assoc] using hheight hMbpos)
  have hden : 0 < c * d ^ beta * eps ^ gamma := by positivity
  have hbound : Ma ≤ U / (c * d ^ beta * eps ^ gamma) := by
    apply (le_div_iff₀ hden).mpr
    nlinarith [hineq]
  have he : U / (c * d ^ beta * eps ^ gamma) =
      (c * eps ^ gamma)⁻¹ * d ^ (-beta) * U := by
    rw [Real.rpow_neg hd.le]
    field_simp
  rw [he] at hbound
  exact hbound.trans (le_add_of_nonneg_left (mul_nonneg heps.le hMb0))

section
open Filter Finset
open scoped Topology
/-- Iterated substitution in a nonnegative-coefficient recurrence. -/
theorem return_recurrence_substitution (f : ℕ → ℝ) (q r B : ℝ)
    (hq : 0 ≤ q) (hstep : ∀ n, f n ≤ q * f (n + 1) + B * r ^ n)
    (n N : ℕ) :
    f n ≤ q ^ N * f (n + N) + B * r ^ n * ∑ j ∈ range N, (q * r) ^ j := by
  induction N generalizing n with
  | zero => simp
  | succ N ih =>
    have htail := mul_le_mul_of_nonneg_left (ih (n + 1)) hq
    apply (hstep n).trans
    apply (add_le_add htail (le_refl (B * r ^ n))).trans_eq
    rw [geom_sum_succ, pow_succ]
    simp only [pow_succ]
    have hindex : n + 1 + N = n + (N + 1) := by omega
    rw [hindex]
    ring

/-- A bounded sequence loses the terminal supremum when the absorption ratio is small. -/
theorem return_recurrence_bound (f : ℕ → ℝ) (q r B M : ℝ)
    (hq : 0 ≤ q) (hq1 : q < 1) (hr : 0 ≤ r) (hqr : q * r < 1)
    (hB : 0 ≤ B) (hbounded : ∀ n, f n ≤ M)
    (hstep : ∀ n, f n ≤ q * f (n + 1) + B * r ^ n) :
    f 0 ≤ B / (1 - q * r) := by
  have hsum (N : ℕ) : (∑ j ∈ range N, (q * r) ^ j) ≤ 1 / (1 - q * r) := by
    simpa using
      (geom_sum_Ico_le_of_lt_one (m := 0) (n := N) (mul_nonneg hq hr) hqr)
  have hN (N : ℕ) : f 0 ≤ q ^ N * M + B / (1 - q * r) := by
    have h := return_recurrence_substitution f q r B hq hstep 0 N
    simp at h
    apply h.trans
    exact (add_le_add
      (mul_le_mul_of_nonneg_left (hbounded N) (pow_nonneg hq N))
      (mul_le_mul_of_nonneg_left (hsum N) hB)).trans_eq (by ring)
  have ht : Tendsto (fun N : ℕ => q ^ N * M + B / (1 - q * r)) atTop
      (𝓝 (B / (1 - q * r))) := by
    simpa using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const M).add_const
        (B / (1 - q * r))
  exact ge_of_tendsto ht (Eventually.of_forall hN)
end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
