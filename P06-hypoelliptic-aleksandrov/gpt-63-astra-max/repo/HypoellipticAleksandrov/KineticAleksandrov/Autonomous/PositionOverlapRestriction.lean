module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionVisitsStatement
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.Topology.Order.Monotone
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Extended positive Lq triangle inequalities for countable mixtures -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory Filter
open scoped ENNReal

/-- The positive extended Lq norm, before converting a finite density to real values. -/
def positionPositiveNorm {X : Type*} [MeasurableSpace X]
    (m : Measure X) (q : ℝ) (f : X → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x, f x ^ q ∂m) ^ (1 / q)

/-- Positive real powers commute with arbitrary indexed suprema in ENNReal. -/
theorem position_rpow_iSup {ι} (a : ι → ℝ≥0∞) (q : ℝ) (hq : 0 < q) :
    (⨆ i, a i) ^ q = ⨆ i, a i ^ q :=
  Monotone.map_iSup_of_continuousAt (ENNReal.continuous_rpow_const (y := q)).continuousAt
    (fun _ _ h => ENNReal.rpow_le_rpow h hq.le)
    (ENNReal.zero_rpow_of_pos hq)

section
variable {X ι : Type*} [MeasurableSpace X]

/-- Countably many positive densities obey Minkowski without an integrability side premise. -/
theorem positionPositiveNorm_tsum [Countable ι]
    m q (hq : 1 ≤ q) (f : ι → X → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    positionPositiveNorm m q (fun x => ∑' i, f i x) ≤
      ∑' i, positionPositiveNorm m q (f i) := by
  classical
  have hq0 : 0 < q := by linarith
  have hm S :=
    (Finset.measurable_sum S (fun i _ => hf i)).pow_const q
  have hd : Directed (· ≤ ·) (fun S => fun x => (∑ i ∈ S, f i x) ^ q) := by
    intro S T
    refine ⟨S ∪ T, ?_, ?_⟩
    · intro x
      exact ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset_of_nonneg
        Finset.subset_union_left (fun _ _ _ => zero_le)) hq0.le
    · intro x
      exact ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset_of_nonneg
        Finset.subset_union_right (fun _ _ _ => zero_le)) hq0.le
  have he : positionPositiveNorm m q (∑' i, f i ·) =
      ⨆ S : Finset ι, positionPositiveNorm m q (∑ i ∈ S, f i ·) := by
    unfold positionPositiveNorm
    simp_rw [ENNReal.tsum_eq_iSup_sum, position_rpow_iSup _ q hq0]
    rw [lintegral_iSup_directed_of_measurable hm hd,
      position_rpow_iSup _ (1 / q) (one_div_pos.mpr hq0)]
  rw [he]
  refine iSup_le (fun S => (show positionPositiveNorm m q (∑ i ∈ S, f i ·) ≤ ∑ i ∈ S, positionPositiveNorm m q (f i) from by
      classical
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, positionPositiveNorm,
          ENNReal.zero_rpow_of_pos (by linarith : 0 < q), lintegral_zero,
          ENNReal.zero_rpow_of_pos (one_div_pos.mpr (by linarith : 0 < q)), le_refl]
      | @insert i S hi ih =>
        simp_rw [Finset.sum_insert hi]
        exact (ENNReal.lintegral_Lp_add_le (hf i).aemeasurable (Finset.measurable_sum S (fun j _ => hf j)).aemeasurable hq).trans (add_le_add le_rfl ih)).trans ?_)
  exact ENNReal.sum_le_tsum S

end

/-! # Holder control of a finite positive mixture with a uniform Lq bound -/

/-- Holder bounds the q-power of a finite positive integral by its mass and power integral. -/
theorem position_integral_rpow_le {X} [MeasurableSpace X]
    (nu : Measure X) f (hf : Measurable f) (q : ℝ) (hq : 1 < q) :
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
    _ = x ^ (q - 1) * x ^ (1 : ℝ) := by simp
    _ = x ^ (q - 1 + 1) :=
      (ENNReal.rpow_add_of_nonneg (q - 1) 1 (by linarith) (by norm_num)).symm
    _ = x ^ q := by simp

/-! # The two-index positive Young inequality

Apply this with the additive group `ℤ × ℤ` and the exponential finite-speed
kernel. The counting measure proof retains infinite sums throughout.
-/

/-- Translation-invariant positive convolution is bounded on the q-power counting norm. -/
theorem position_two_index_young {ι} [AddCommGroup ι] [Countable ι]
    (w a : ι → ℝ≥0∞) (q : ℝ) (hq : 1 < q) :
    (∑' g, (∑' h, w h * a (g - h)) ^ q) ≤
      (∑' h, w h) ^ q * ∑' g, a g ^ q := by
  calc
    _ ≤ ∑' g, (∑' h, w h) ^ (q - 1) * ∑' h, w h * a (g - h) ^ q :=
      ENNReal.tsum_le_tsum (fun g => by
          let a₀ := fun h => a (g - h)
          let : MeasurableSpace ι := ⊤
          have hm (f : ι → ℝ≥0∞) : Measurable f := measurable_from_top
          have h := position_integral_rpow_le (Measure.count.withDensity w) a₀ (hm a₀) q hq
          have hw : (Measure.count.withDensity w) univ = ∑' i, w i := by
            rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count]
          rw [hw, lintegral_withDensity_eq_lintegral_mul _ (hm w) (hm a₀),
            lintegral_withDensity_eq_lintegral_mul _ (hm w) ((hm a₀).pow_const q),
            lintegral_count, lintegral_count] at h
          exact h)
    _ = (∑' h, w h) ^ (q - 1) * ∑' h, w h * ∑' g, a (g - h) ^ q := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
      congr 1
      apply tsum_congr
      intro h
      exact ENNReal.tsum_mul_left
    _ = (∑' h, w h) ^ (q - 1) * ((∑' h, w h) * ∑' g, a g ^ q) := by
      have hshift h : (∑' g, a (g - h) ^ q) = ∑' g, a g ^ q := (Equiv.subRight h).tsum_eq (a · ^ q)
      simp_rw [hshift]
      rw [ENNReal.tsum_mul_right]
    _ = (∑' h, w h) ^ q * ∑' g, a g ^ q := by
      rw [← mul_assoc, position_rpow_sub_one_mul _ q hq.le]

/-! # A summable two-index majorant for finite-speed exponential overlap

The source kernel has linear position support and exponential delay decay.
A product of exponential absolute-value sequences majorizes it and makes
its finite l1 norm explicit without introducing any analytic assumption.
-/

/-- A product exponential majorant on the literal two-index lattice. -/
def positionYoungKernel (d : ℝ) (z : ℤ × ℤ) : ℝ :=
  Real.exp (-d * |(z.1 : ℝ)|) * Real.exp (-d * |(z.2 : ℝ)|)

/-- Finite-speed overlap is majorized by a separable exponential kernel. -/
theorem position_overlap_majorant c h k (hc : 0 < c) (hh : 0 ≤ h)
    (hk : |k| ≤ 5 * (h + 1)) :
    Real.exp (-c * max (h - 1) 0) ≤
      Real.exp (2 * c) * (Real.exp (-(c / 12) * |h|) * Real.exp (-(c / 12) * |k|)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [abs_of_nonneg hh]
  nlinarith only [hc, hh, hk, le_max_left (h - 1) 0, le_max_right (h - 1) 0]

/-- Exponential absolute-value tails on the integer grid are summable. -/
theorem position_exp_abs_summable d (hd : 0 < d) :
    Summable (fun k : ℤ => Real.exp (-d * |(k : ℝ)|)) := by
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor
  · simpa [Int.cast_natCast, abs_of_nonneg, mul_comm]
      using (Real.summable_exp_nat_mul_iff).mpr (show -d < 0 by linarith)
  · simpa [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg, mul_comm] using
        (Real.summable_exp_nat_mul_iff).mpr (show -d < 0 by linarith)

/-- The two-index majorant has finite real l1 mass. -/
theorem positionYoungKernel_summable d (hd : 0 < d) :
    Summable (positionYoungKernel d) := (position_exp_abs_summable d hd).mul_of_nonneg
    (position_exp_abs_summable d hd) (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le)

open ProbabilityTheory

/-! # Jointly measurable densities for finite Green kernels

The finite equivalent reference measure is only a Radon–Nikodym construction
instrument. All resulting densities represent the original reference measure.
-/

/-- The joint extended density of a finite kernel relative to a sigma-finite reference. -/
def positionKernelDensity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (k : Kernel X Y) (m : Measure Y) [SigmaFinite m] : X → Y → ℝ≥0∞ :=
  fun x y => m.toFinite.rnDeriv m y * k.rnDeriv (Kernel.const X m.toFinite) x y

section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace.CountableOrCountablyGenerated X Y] (k : Kernel X Y)

/-- This chosen kernel density is jointly measurable. -/
theorem measurable_positionKernelDensity m [SigmaFinite m] :
    Measurable (fun p : X × Y => positionKernelDensity k m p.1 p.2) :=
  ((Measure.measurable_rnDeriv m.toFinite m).comp measurable_snd).mul
    (Kernel.measurable_rnDeriv k (Kernel.const X m.toFinite))

/-- Absolute continuity identifies the joint density with each actual kernel measure. -/
theorem withDensity_positionKernelDensity [IsFiniteKernel k] m [SigmaFinite m]
    x (hx : k x ≪ m) :
    m.withDensity (positionKernelDensity k m x) = k x := by
  let eta := Kernel.const X m.toFinite
  have hk := Kernel.withDensity_rnDeriv_eq (η := eta)
    (hx.trans (absolutelyContinuous_toFinite m))
  rw [Kernel.withDensity_apply _ (Kernel.measurable_rnDeriv k eta)] at hk
  change m.withDensity (m.toFinite.rnDeriv m * k.rnDeriv eta x) = k x
  rw [withDensity_mul m (Measure.measurable_rnDeriv m.toFinite m)
    (Kernel.measurable_rnDeriv_right k eta x),
    Measure.withDensity_rnDeriv_eq m.toFinite m (toFinite_absolutelyContinuous m)]
  exact hk

end

open scoped Classical

/-! # Canonical active Green kernels and their actual jointly measurable densities -/

/-- The literal coordinate product makes physical spacetime second countable. -/
instance positionPoint_secondCountableTopology : SecondCountableTopology Point :=
  (HypoellipticAleksandrov.KineticPoint.homeomorphProd 1).secondCountableTopology

/-- The active Green kernel agrees with the canonical Green at every valid starting velocity. -/
theorem enlargedActiveGreenKernel_apply
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c e he :
    enlargedActiveGreenKernel hlam hLam A c e =
      stripGreen hlam hLam A c.activeInterval ⊤ (densityClockPole c e he) := by
  change (if hp : e.velocity 0 ∈ c.active then
    stripGreen hlam hLam A c.activeInterval ⊤ (densityClockPole c e hp) else 0) = _
  rw [dite_eq_left]

/-- Uniform quadratic mass makes the all-time physical active family a finite kernel. -/
instance enlargedActiveGreenKernel_isFiniteKernel
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) :
    IsFiniteKernel (enlargedActiveGreenKernel hlam hLam A c) := by
  refine ⟨ENNReal.ofReal ((3 * c.r / 2) ^ 2 / (2 * lam)), ENNReal.ofReal_lt_top, ?_⟩
  intro e
  by_cases he : e.velocity 0 ∈ c.active
  · rw [enlargedActiveGreenKernel_apply hlam hLam A c e he]
    apply (stripGreen_quadratic_mass hlam hLam A c.activeInterval ⊤ _).trans
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_iff_of_pos_right (by linarith : 0 < 2 * lam)).2
    change (e.velocity 0 - (c.vbar - 3 * c.r / 4)) *
      (c.vbar + 3 * c.r / 4 - e.velocity 0) ≤ (3 * c.r / 2) ^ 2
    nlinarith only [sq_nonneg (e.velocity 0 - c.vbar), sq_nonneg c.r]
  · change (if hp : e.velocity 0 ∈ c.active then
      stripGreen hlam hLam A c.activeInterval ⊤ (densityClockPole c e hp)
      else 0) univ ≤ _
    rw [dite_eq_right he]
    exact zero_le

section
variable {lam Lam : ℝ}

/-- The actual joint extended density of the all-time active Green kernel. -/
def positionActiveDensity (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) : Point → Point → ℝ≥0∞ := by
  letI := density_volume_sigmaFinite
  exact positionKernelDensity (enlargedActiveGreenKernel hlam hLam A c) volume

/-- The active density is jointly measurable in the physical starting and observed points. -/
theorem measurable_positionActiveDensity hlam hLam
    (A : SmoothAutonomous lam Lam) c :
    Measurable (fun p : Point × Point =>
      positionActiveDensity hlam hLam A c p.1 p.2) := by
  have : SigmaFinite (volume : Measure Point) := density_volume_sigmaFinite
  exact measurable_positionKernelDensity
    (enlargedActiveGreenKernel hlam hLam A c) volume

end

/-- The jointly measurable density represents the same canonical active kernel. -/
theorem withDensity_positionActiveDensity (hpush : PushforwardStatement)
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c e :
    volume.withDensity (positionActiveDensity hlam hLam A c e) =
      enlargedActiveGreenKernel hlam hLam A c e := by
  have : SigmaFinite (volume : Measure Point) := density_volume_sigmaFinite
  exact withDensity_positionKernelDensity
    (enlargedActiveGreenKernel hlam hLam A c) volume e
    (by
      by_cases he : e.velocity 0 ∈ c.active
      · obtain ⟨C, _, hd⟩ := (hpush lam Lam hlam hLam).2 (5 / 4) (by norm_num)
        obtain ⟨G, _, _, hG, _, _⟩ := hd A c e he
        rw [enlargedActiveGreenKernel_apply hlam hLam A c e he, hG]
        exact (withDensity_absolutelyContinuous _ _).trans
          Measure.restrict_le_self.absolutelyContinuous
      · change (if hp : e.velocity 0 ∈ c.active then
          stripGreen hlam hLam A c.activeInterval ⊤ (densityClockPole c e hp)
          else 0) ≪ volume
        rw [dite_eq_right he]
        intro B _
        rfl)

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

/-! # Actual densities of finite mixtures of active Green measures -/

section
variable {lam Lam : ℝ}

/-- Integrating the canonical joint density against a physical starting measure. -/
def positionMixtureDensity (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (nu : Measure Point) : Point → ℝ≥0∞ :=
  fun z => ∫⁻ e, positionActiveDensity hlam hLam A c e z ∂nu

/-- The actual density of a finite starting mixture is measurable. -/
theorem measurable_positionMixtureDensity hlam hLam
    (A : SmoothAutonomous lam Lam) c nu [SFinite nu] :
    Measurable (positionMixtureDensity hlam hLam A c nu) := (measurable_positionActiveDensity hlam hLam A c).lintegral_prod_left'

end

/-- Fubini identifies the actual Green mixture with its integrated joint density. -/
theorem withDensity_positionMixtureDensity (hpush : PushforwardStatement)
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c nu [SFinite nu] :
    volume.withDensity (positionMixtureDensity hlam hLam A c nu) =
      enlargedActiveGreen hlam hLam A c nu := by
  have : SigmaFinite (volume : Measure Point) := density_volume_sigmaFinite
  ext B hB
  change _ =
    (nu.bind (enlargedActiveGreenKernel hlam hLam A c)) B
  rw [withDensity_apply _ hB, Measure.bind_apply hB (Kernel.aemeasurable _)]
  unfold positionMixtureDensity
  rw [← lintegral_lintegral_swap (μ := nu) (ν := volume.restrict B)
    (f := positionActiveDensity hlam hLam A c)
    (measurable_positionActiveDensity hlam hLam A c).aemeasurable]
  apply lintegral_congr
  intro e
  rw [← withDensity_apply _ hB, withDensity_positionActiveDensity hpush hlam hLam]

/-- A positive mixture inherits a uniform pole bound, with its total starting mass. -/
theorem positionPositiveNorm_mixture_le {X Y}
    [MeasurableSpace X] [MeasurableSpace Y]
    (nu : Measure X) [IsFiniteMeasure nu] (m : Measure Y) [SFinite m]
    F (hF : Measurable (Function.uncurry F))
    q (hq : 1 < q) K
    (hK : ∀ᵐ x ∂nu, positionPositiveNorm m q (F x) ≤ K) :
    positionPositiveNorm m q (fun y => ∫⁻ x, F x y ∂nu) ≤ nu univ * K := by
  have hpow : ∀ᵐ x ∂nu, (∫⁻ y, F x y ^ q ∂m) ≤ K ^ q := by
    filter_upwards [hK] with x hx
    simpa only [positionPositiveNorm, ← ENNReal.rpow_mul,
      one_div_mul_cancel (by linarith : q ≠ 0), ENNReal.rpow_one] using
        ENNReal.rpow_le_rpow hx (by linarith : 0 ≤ q)
  apply (ENNReal.rpow_le_rpow (by
    calc
      _ ≤ ∫⁻ y, nu univ ^ (q - 1) * (∫⁻ x, F x y ^ q ∂nu) ∂m := by
        apply lintegral_mono
        intro y
        exact position_integral_rpow_le nu _ (hF.comp (measurable_id.prodMk measurable_const))
          q hq
      _ = nu univ ^ (q - 1) * ∫⁻ x, ∫⁻ y, F x y ^ q ∂m ∂nu := by
        have hm : Measurable (∫⁻ x, F x · ^ q ∂nu) :=
          (hF.pow_const q).lintegral_prod_left'
        rw [lintegral_const_mul _ hm]
        exact congrArg (nu univ ^ (q - 1) * ·)
          (lintegral_lintegral_swap (μ := nu) (ν := m)
            (f := fun x y => F x y ^ q) (hF.pow_const q).aemeasurable).symm
      _ ≤ nu univ ^ (q - 1) * (nu univ * K ^ q) := by
        gcongr
        simpa [lintegral_const, mul_comm] using lintegral_mono_ae hpow
      _ = (nu univ * K) ^ q := by
        rw [← mul_assoc, position_rpow_sub_one_mul _ q hq.le,
          ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ q)]) (one_div_nonneg.mpr (by linarith))).trans_eq
  rw [← ENNReal.rpow_mul, mul_one_div_cancel (by linarith : q ≠ 0), ENNReal.rpow_one]

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory
open scoped Classical

/-! # Coverage and separation of the literal time-position grid -/

/-- Each time bin lies between its two literal grid endpoints. -/
theorem enlargedTimeBin_bounds r s t j
    (ht : t ∈ enlargedTimeBin r s j) :
    s + j * r ^ 2 ≤ t ∧ t ≤ s + (j + 1) * r ^ 2 := by
  by_cases hj : j = 0
  · subst j
    simpa [enlargedTimeBin] using ht
  · have ht' := by
      simpa [enlargedTimeBin, hj] using ht
    exact ⟨ht'.1.le, ht'.2⟩

/-- A later noninitial bin excludes its lower time endpoint. -/
theorem enlargedTimeBin_lower_strict r s t j (hj : j ≠ 0)
    (ht : t ∈ enlargedTimeBin r s j) : s + j * r ^ 2 < t := by
  have ht' := by
    simpa [enlargedTimeBin, hj] using ht
  exact ht'.1

/-- Distinct time bins are disjoint, including the initial atom convention. -/
theorem enlargedTimeBin_disjoint r s (_hr : 0 < r) :
    Pairwise (fun i j => Disjoint (enlargedTimeBin r s i) (enlargedTimeBin r s j)) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · grind
  apply disjoint_left.mpr
  intro t hi hj
  have hc : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
  nlinarith only [(enlargedTimeBin_bounds r s t i hi).2, enlargedTimeBin_lower_strict r s t j (by omega) hj, hc, sq_nonneg r]

/-- The half-open position grid covers every real position. -/
theorem enlargedPositionCell_covers r x y (hr : 0 < r) :
    ∃ k, y ∈ enlargedPositionCell r x k := by
  let u := (y - x) / r ^ 3
  refine ⟨⌊u⌋, ?_⟩
  have hr3 : 0 < r ^ 3 := pow_pos hr _
  have hl := (le_div_iff₀ hr3).mp (Int.floor_le u)
  have hu := (div_lt_iff₀ hr3).mp (Int.lt_floor_add_one u)
  constructor <;> linarith

/-- Distinct half-open position cells are disjoint. -/
theorem enlargedPositionCell_disjoint r x (hr : 0 < r) :
    Pairwise (fun k l => Disjoint (enlargedPositionCell r x k) (enlargedPositionCell r x l)) := by
  intro k l hkl
  wlog hlt : k < l generalizing k l
  · grind
  apply disjoint_left.mpr
  intro y hk hl
  have hc : (k : ℝ) + 1 ≤ l := by exact_mod_cast hlt
  nlinarith only [hk.2, hl.1, hc, (pow_pos hr 3).le]

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory

/-! # Finite-speed support on the source's time-position cells -/

/-- Strict future support forces the source time-bin index to precede the output index. -/
theorem positionOverlap_time_index
    (c : Clock) (s x : ℝ) (j i : ℕ) (k ell : ℤ) (e z : Point) (he : e ∈ enlargedStartCell c s x j k) (hz : z ∈ enlargedStartCell c s x i ell) (ht : e.time < z.time) : j ≤ i := by
  by_contra hji
  have hcast : (i : ℝ) + 1 ≤ j := by exact_mod_cast lt_of_not_ge hji
  nlinarith only [enlargedTimeBin_lower_strict c.r s e.time j (by omega) he.1, (enlargedTimeBin_bounds c.r s z.time i hz.1).2, hcast, sq_nonneg c.r, ht]

open Filter
open scoped ENNReal

/-! # Transferring source real density bounds to the canonical positive density -/

/-- A chosen positive density has no greater norm than any nonnegative representative. -/
theorem positionPositiveNorm_of_density_le {X} [MeasurableSpace X]
    m [SigmaFinite m] F (hF : Measurable F)
    (S E : Set X) (hS : MeasurableSet S) G
    (hG : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hd : m.withDensity F = (m.restrict S).withDensity (fun x => ENNReal.ofReal (G x)))
    q K (hq : 0 < q) (hK : 0 ≤ K)
    (hp : MemLp G (ENNReal.ofReal q) (m.restrict E))
    (hn : (eLpNorm G (ENNReal.ofReal q) (m.restrict E)).toReal ≤ K) :
    positionPositiveNorm (m.restrict E) q F ≤ ENNReal.ofReal K := by
  have he := (withDensity_eq_iff_of_sigmaFinite hF.aemeasurable
    (hG.ennreal_ofReal.indicator hS).aemeasurable).mp (by
      rwa [withDensity_indicator])
  have hle : ∀ᵐ x ∂m.restrict E, F x ≤ ENNReal.ofReal (G x) := by
    filter_upwards [ae_restrict_of_ae he] with x hx
    rw [hx]
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS]
    · rw [indicator_of_notMem hxS]
      exact zero_le
  have hnorm : positionPositiveNorm (m.restrict E) q F ≤
      eLpNorm G (ENNReal.ofReal q) (m.restrict E) := by
    rw [eLpNorm_eq_eLpNorm' (by positivity) ENNReal.ofReal_ne_top
      hp.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le,
      eLpNorm'_eq_lintegral_enorm]
    apply ENNReal.rpow_le_rpow _ (one_div_nonneg.mpr hq.le)
    apply lintegral_mono_ae
    filter_upwards [hle] with x hx
    have he : ‖G x‖ₑ = ENNReal.ofReal (G x) := by
      simp [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hG0 x)]
    rw [he]
    exact ENNReal.rpow_le_rpow hx hq.le
  exact hnorm.trans ((ENNReal.le_ofReal_iff_toReal_le hp.ne hK).2 hn)

/-- The canonical active density obeys precisely the source restarted tail estimate. -/
theorem positionActiveDensity_tail (hpush : PushforwardStatement)
    (htail : RestartTailStatement)
    {lam Lam} hlam hLam
    q (hq : 1 < q ∧ q < 3 / 2) :
    ∃ C c₀, 0 < C ∧ 0 < c₀ ∧ ∀ (A : SmoothAutonomous lam Lam)
      c e (_he : e.velocity 0 ∈ c.active) t,
      0 ≤ t →
      positionPositiveNorm
        (volume.restrict {p | e.time + t ≤ p.time ∧ p.velocity 0 ∈ c.active}) q
        (positionActiveDensity hlam hLam A c e) ≤
          ENNReal.ofReal (C * Real.exp (-c₀ * t / c.r ^ 2) * c.r ^ (6 / q - 4)) := by
  have : SigmaFinite (volume : Measure Point) := density_volume_sigmaFinite
  obtain ⟨C, c₀, hC, hc, hd⟩ := htail lam Lam hlam hLam q hq
  refine ⟨C, c₀, hC, hc, ?_⟩
  intro A c e he t ht
  obtain ⟨G, hG, hGt⟩ := hd A c e he
  apply positionPositiveNorm_of_density_le volume _
    ((measurable_positionActiveDensity hlam hLam A c).comp
      (measurable_const.prodMk measurable_id)) (densityClockStrip c e) _
      ((isOpen_lt continuous_const continuous_time).measurableSet.inter
          (isOpen_Ioo.measurableSet.preimage
            ((continuous_apply 0).comp continuous_velocity).measurable))
      G hG.1 hG.2.1 ((withDensity_positionActiveDensity hpush hlam hLam A c e).trans
        ((enlargedActiveGreenKernel_apply hlam hLam A c e he).trans hG.2.2)) q _ (by linarith [hq.1])
      (mul_nonneg (mul_nonneg hC.le (Real.exp_pos _).le)
        (Real.rpow_nonneg c.positive.le _))
      (hGt t ht).1 (hGt t ht).2

/-! # Canonical positive densities retain the actual physical finite-speed support -/

/-- Every nonzero canonical active density value lies in its strict future finite-speed cone. -/
theorem positionActiveDensity_support (hpush : PushforwardStatement)
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c (hc : |c.vbar| = 2 * c.r)
    e (he : e.velocity 0 ∈ c.active) :
    ∀ᵐ z ∂volume,
      positionActiveDensity hlam hLam A c e z ≠ 0 →
        e.time < z.time ∧ z.velocity 0 ∈ c.active ∧
          |z.position 0 - e.position 0| ≤ 3 * c.r * (z.time - e.time) := by
  have hm : Measurable (positionActiveDensity hlam hLam A c e) :=
    (measurable_positionActiveDensity hlam hLam A c).comp
      (measurable_const.prodMk measurable_id)
  apply (ae_withDensity_iff hm).mp
  rw [withDensity_positionActiveDensity hpush hlam hLam,
    enlargedActiveGreenKernel_apply hlam hLam A c e he]
  obtain ⟨C, _, hd⟩ := (hpush lam Lam hlam hLam).2 (5 / 4) (by norm_num)
  obtain ⟨G, _, _, hG, _, _⟩ := hd A c e he
  have hcone : ∀ᵐ z ∂stripGreen hlam hLam A c.activeInterval ⊤
      (densityClockPole c e he),
      |z.position 0 - e.position 0| ≤
        max |c.activeInterval.lo| |c.activeInterval.hi| * (z.time - e.time) := by
    rw [ae_iff]
    simpa [densityClockPole] using strip_cone hlam hLam A c.activeInterval ⊤
      (densityClockPole c e he)
  filter_upwards [by
    rw [hG]
    exact (ae_restrict_mem ((isOpen_lt continuous_const continuous_time).measurableSet.inter
      (isOpen_Ioo.measurableSet.preimage
        ((continuous_apply 0).comp continuous_velocity).measurable))).filter_mono (withDensity_absolutelyContinuous _ _).ae_le, hcone] with z hz hcZ
  exact ⟨hz.1, hz.2, hcZ.trans
    (mul_le_mul_of_nonneg_right (by
        apply max_le
        · have h := abs_sub c.vbar (3 * c.r / 4)
          rw [hc, abs_of_nonneg (by linarith [c.positive] : 0 ≤ 3 * c.r / 4)] at h
          change |c.vbar - 3 * c.r / 4| ≤ _
          linarith only [h, c.positive]
        · have h := abs_add_le c.vbar (3 * c.r / 4)
          rw [hc, abs_of_nonneg (by linarith [c.positive] : 0 ≤ 3 * c.r / 4)] at h
          change |c.vbar + 3 * c.r / 4| ≤ _
          linarith only [h, c.positive]) (sub_nonneg.mpr hz.1.le))⟩

/-! # Localized positive norms with actual support and restarted tails -/

/-- Support inside a larger observation set transfers the positive Lq norm bound. -/
theorem positionPositiveNorm_restrict_le {X} [MeasurableSpace X]
    (m : Measure X) F q (hq : 0 < q)
    E T (hE : MeasurableSet E) (hT : MeasurableSet T)
    (hs : ∀ᵐ x ∂m, x ∈ E → F x ≠ 0 → x ∈ T) :
    positionPositiveNorm (m.restrict E) q F ≤ positionPositiveNorm (m.restrict T) q F := by
  apply ENNReal.rpow_le_rpow _ (one_div_nonneg.mpr hq.le)
  rw [← lintegral_indicator hE, ← lintegral_indicator hT]
  apply lintegral_mono_ae
  filter_upwards [hs] with x hx
  by_cases he : x ∈ E
  · rw [indicator_of_mem he]
    by_cases hf : F x = 0
    · rw [hf, ENNReal.zero_rpow_of_pos hq]
      exact zero_le
    · rw [indicator_of_mem (hx he hf)]
  · rw [indicator_of_notMem he]
    exact zero_le

/-- The elapsed tail used on output bin `i` after source bin `j`. -/
def positionOverlapDelay (i j : ℕ) : ℝ := max ((i : ℝ) - (j : ℝ) - 1) 0

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
