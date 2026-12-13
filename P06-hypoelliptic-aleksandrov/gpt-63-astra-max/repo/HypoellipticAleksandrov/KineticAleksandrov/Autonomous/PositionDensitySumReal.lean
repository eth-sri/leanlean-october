module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionOverlapRestriction
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! # Gluing local density bounds through a countable measurable cover -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory Filter
open scoped ENNReal

section
variable {X : Type*} [MeasurableSpace X]

variable (m : Measure X)

/-- A local density dominates the same restriction of any global nonnegative density. -/
theorem density_local_norm_le [SigmaFinite m] g f
    (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (_hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    S (hS : MeasurableSet S) p
    (hle : (m.withDensity (fun x => ENNReal.ofReal (g x))).restrict S ≤
      m.withDensity (fun x => ENNReal.ofReal (f x))) :
    eLpNorm g p (m.restrict S) ≤ eLpNorm f p m := by
  have hle' : (m.restrict S).withDensity (fun x => ENNReal.ofReal (g x)) ≤
      (m.restrict S).withDensity (fun x => ENNReal.ofReal (f x)) := by
    rw [← restrict_withDensity hS, ← restrict_withDensity hS]
    simpa [Measure.restrict_restrict hS, inter_self] using
      Measure.restrict_mono_measure hle S
  have hgf : ∀ᵐ x ∂m.restrict S, ENNReal.ofReal (g x) ≤ ENNReal.ofReal (f x) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀
      hgm.ennreal_ofReal.aemeasurable.restrict
    intro E hE _
    have h := Measure.le_iff.1 hle' E hE
    rwa [withDensity_apply, withDensity_apply] at h
  refine (eLpNorm_mono_ae hgm.aestronglyMeasurable.restrict ?_).trans
    (eLpNorm_restrict_le f p m S)
  filter_upwards [hgf] with x hx
  simpa [Real.norm_eq_abs, abs_of_nonneg (hg0 x), abs_of_nonneg (hf0 x)]
    using (ENNReal.ofReal_le_ofReal_iff (hf0 x)).mp hx

/-- A source real norm bound gives the equivalent bound for its q-power integral. -/
theorem density_power_integral_le (f : X → ℝ) q K (hq : 0 < q) (hK : 0 ≤ K)
    (hf : MemLp f (ENNReal.ofReal q) m)
    (hn : (eLpNorm f (ENNReal.ofReal q) m).toReal ≤ K ^ (1 / q)) :
    ∫⁻ x, ‖f x‖ₑ ^ q ∂m ≤ ENNReal.ofReal K := by
  have hnorm :=
    (ENNReal.le_ofReal_iff_toReal_le hf.ne (Real.rpow_nonneg hK _)).2 hn
  have he : ∫⁻ x, ‖f x‖ₑ ^ q ∂m = eLpNorm f (ENNReal.ofReal q) m ^ q := by
    rw [eLpNorm_eq_eLpNorm' (by positivity) ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]
    exact lintegral_rpow_enorm_eq_rpow_eLpNorm' hq
  rw [he]
  calc
    _ ≤ ENNReal.ofReal (K ^ (1 / q)) ^ q := ENNReal.rpow_le_rpow hnorm hq.le
    _ = ENNReal.ofReal K := by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hK _) hq.le,
        ← Real.rpow_mul hK, one_div_mul_cancel hq.ne', Real.rpow_one]

end

/-- Local densities on a countable cover glue, with a bound by the sum of power integrals. -/
theorem density_of_countable_cover {X ι} [MeasurableSpace X] [Countable ι]
    (m ν : Measure X) [SigmaFinite m] [IsFiniteMeasure ν]
    (S : ι → Set X) (hS : ∀ i, MeasurableSet (S i))
    (hcover : ν (⋃ i, S i)ᶜ = 0)
    (f : ι → X → ℝ) (hfm : ∀ i, Measurable (f i)) (hf0 : ∀ i x, 0 ≤ f i x)
    (q : ℝ) (hq : 0 < q)
    (hle : ∀ i, ν.restrict (S i) ≤ m.withDensity (fun x => ENNReal.ofReal (f i x))) :
    ∃ g, Measurable g ∧ (∀ x, 0 ≤ g x) ∧
      ν = m.withDensity (fun x => ENNReal.ofReal (g x)) ∧
      (∫⁻ x, ‖g x‖ₑ ^ q ∂m) ≤ ∑' i, ∫⁻ x, ‖f i x‖ₑ ^ q ∂m := by
  have hac : ν ≪ m := by
    intro E hE
    apply measure_mono_null (t := (E ∩ ⋃ i, S i) ∪ (⋃ i, S i)ᶜ)
    · grind
    · refine measure_union_null ?_ hcover
      rw [inter_iUnion]
      refine measure_iUnion_null ?_
      intro i
      simpa only [Measure.restrict_apply' (hS i)] using
        ((hle i).absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)) hE
  let g := fun x => (ν.rnDeriv m x).toReal
  have hgm := (Measure.measurable_rnDeriv ν m).ennreal_toReal
  have hg0 : ∀ x, 0 ≤ g x := fun _ => ENNReal.toReal_nonneg
  have hgd : ν = m.withDensity (fun x => ENNReal.ofReal (g x)) := by
    rw [← Measure.withDensity_rnDeriv_eq ν m hac]
    apply withDensity_congr_ae
    filter_upwards [Measure.rnDeriv_lt_top ν m] with x hx
    exact (ENNReal.ofReal_toReal hx.ne).symm
  have hout : ∀ᵐ x ∂m.restrict (⋃ i, S i)ᶜ, g x = 0 := by
    have hz : ∫⁻ x in (⋃ i, S i)ᶜ, ENNReal.ofReal (g x) ∂m = 0 := by
      rw [← withDensity_apply _ (MeasurableSet.iUnion hS).compl, ← hgd, hcover]
    have hz' := (lintegral_eq_zero_iff' hgm.ennreal_ofReal.aemeasurable.restrict).mp hz
    filter_upwards [hz'] with x hx
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (hg0 x)
  have hpout : ∫⁻ x in (⋃ i, S i)ᶜ, ‖g x‖ₑ ^ q ∂m = 0 := by
    rw [← lintegral_zero (μ := m.restrict (⋃ i, S i)ᶜ)]
    apply lintegral_congr_ae
    filter_upwards [hout] with x hx
    simp [hx, enorm_zero, ENNReal.zero_rpow_of_pos hq]
  refine ⟨g, hgm, hg0, hgd, ?_⟩
  have hint : ∫⁻ x, ‖g x‖ₑ ^ q ∂m = ∫⁻ x in ⋃ i, S i, ‖g x‖ₑ ^ q ∂m := by
    rw [← lintegral_add_compl _ (MeasurableSet.iUnion hS), hpout, add_zero]
  rw [hint]
  apply (lintegral_iUnion_le S _).trans
  apply ENNReal.tsum_le_tsum
  intro i
  have hn := density_local_norm_le m g (f i) hgm hg0 (hfm i) (hf0 i)
    (S i) (hS i) (ENNReal.ofReal q) (hgd ▸ hle i)
  rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' hq,
    lintegral_rpow_enorm_eq_rpow_eLpNorm' hq]
  have he (u : X → ℝ) (μ : Measure X) (hu : AEStronglyMeasurable u μ) :
      eLpNorm u (ENNReal.ofReal q) μ = eLpNorm' u q μ := by
    rw [eLpNorm_eq_eLpNorm' (by positivity) ENNReal.ofReal_ne_top hu,
      ENNReal.toReal_ofReal hq.le]
  rw [he g _ (hgm.aestronglyMeasurable), he (f i) _ ((hfm i).aestronglyMeasurable)] at hn
  exact ENNReal.rpow_le_rpow hn hq.le

/-! # The literal signed geometric core cover used below exponent four -/

/-- The source geometric centre magnitudes, 8R(7/8)^j. -/
def geometricCoreScale (R : ℝ) (j : ℕ) : ℝ := 8 * R * (7 / 8 : ℝ) ^ j

/-- Every source centre magnitude is positive. -/
theorem geometricCoreScale_pos R (hR : 0 < R) j :
    0 < geometricCoreScale R j := by unfold geometricCoreScale; positivity

/-- The source positive and negative clock data have radius half the centre magnitude. -/
def geometricCoreClock (R : ℝ) (hR : 0 < R) (j : ℕ) (positive : Bool) : Clock where
  vbar := if positive then geometricCoreScale R j else -geometricCoreScale R j
  r := geometricCoreScale R j / 2
  nonzero := by split <;> have h := geometricCoreScale_pos R hR j <;> linarith
  positive := by have h := geometricCoreScale_pos R hR j; positivity
  radius := by
    have h := geometricCoreScale_pos R hR j
    split <;> simp only [abs_of_pos h, abs_neg] <;> linarith

/-- Every geometric band radius is at most 4R, hence within the allowed 6R. -/
theorem geometricCoreClock_radius R hR j s :
    (geometricCoreClock R hR j s).r ≤ 6 * R := by
  have hj : (7 / 8 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  change 8 * R * (7 / 8 : ℝ) ^ j / 2 ≤ _
  nlinarith

/-- The actual closed cores cover both signs of every nonzero velocity up to 9R. -/
theorem geometricCoreClock_covers R v hR (hv : v ≠ 0)
    (hupper : |v| ≤ 9 * R) :
    ∃ j, ∃ s, v ∈ (geometricCoreClock R hR j s).core := by
  obtain ⟨j, hl, hu⟩ :
    ∃ j, geometricCoreScale R j * (7 / 8) ≤ (|v|) ∧
    (|v|) ≤ geometricCoreScale R j * (9 / 8) := by
    let v₀ := |v|
    have hex : ∃ j, geometricCoreScale R j * (7 / 8) ≤ v₀ := by
      obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < v₀ / (8 * R) by positivity)
        (show (7 / 8 : ℝ) < 1 by norm_num)
      refine ⟨j, ?_⟩
      have hj' : 8 * R * (7 / 8 : ℝ) ^ j < v₀ :=
        by
        simpa [mul_comm] using
          (lt_div_iff₀ (by positivity : 0 < 8 * R)).mp hj
      have hp := pow_nonneg (show (0 : ℝ) ≤ 7 / 8 by norm_num) j
      unfold geometricCoreScale
      nlinarith
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    cases hn : Nat.find hex with
    | zero => simp [geometricCoreScale]; linarith
    | succ j =>
      have hj : ¬geometricCoreScale R j * (7 / 8) ≤ v₀ :=
        Nat.find_min hex (by omega)
      have hp := geometricCoreScale_pos R hR (j + 1)
      have he : geometricCoreScale R (j + 1) = geometricCoreScale R j * (7 / 8) := by
        simp [geometricCoreScale]; ring
      linarith
  refine ⟨j, ?_⟩
  rcases lt_or_gt_of_ne hv with hneg | hpos
  · refine ⟨false, ?_⟩
    rw [abs_of_neg hneg] at hl hu
    change -geometricCoreScale R j - geometricCoreScale R j / 2 / 4 ≤ v ∧
      v ≤ -geometricCoreScale R j + geometricCoreScale R j / 2 / 4
    constructor <;> linarith
  · refine ⟨true, ?_⟩
    rw [abs_of_pos hpos] at hl hu
    change geometricCoreScale R j - geometricCoreScale R j / 2 / 4 ≤ v ∧
      v ≤ geometricCoreScale R j + geometricCoreScale R j / 2 / 4
    constructor <;> linarith

/-- The characterized Bellman degree forces exactly the positive geometric exponent. -/
theorem belowFour_exponent_range (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    alpha q
    (ha : bellmanAdjointExponent (Lam / lam) ((le_div_iff₀ hlam).2
      (by simpa only [one_mul] using hLam)) - 2 < alpha ∧ alpha < 1)
    (hq : 1 < q ∧ q < (4 - (1 - alpha)) / (3 - (1 - alpha))) :
    0 < alpha ∧ q < 3 / 2 ∧ 0 < 4 - 3 * q + (1 - alpha) * (q - 1) := by
  have ha0 : 0 < alpha := by linarith [(bellmanAdjointExponent_range (Lam / lam) ((le_div_iff₀ hlam).2
    (by simpa using hLam))).1, ha.1]
  have hq' := (lt_div_iff₀ (by linarith)).mp hq.2
  refine ⟨ha0, ?_, ?_⟩ <;> nlinarith [ha.2]

/-! # Summation and scaling of the improved geometric band bounds -/

/-- The positive geometric power appearing in the source cover. -/
def geometricBandPower (delta : ℝ) (j : ℕ) : ℝ :=
  (4 * (7 / 8 : ℝ) ^ j) ^ delta

/-- The geometric band powers are summable exactly in the positive-exponent regime. -/
theorem geometricBandPower_summable delta (hd : 0 < delta) :
    Summable (geometricBandPower delta) := by
  have he j : geometricBandPower delta j =
      (4 : ℝ) ^ delta * ((7 / 8 : ℝ) ^ delta) ^ j := by
    unfold geometricBandPower
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), mul_comm (j : ℝ) delta,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  rw [funext he]
  apply Summable.mul_left
  apply summable_geometric_of_lt_one
  · positivity
  · exact Real.rpow_lt_one (by norm_num) (by norm_num) hd

/-- The geometric band sum is strictly positive. -/
theorem geometricBandPower_tsum_pos delta (hd : 0 < delta) :
    0 < ∑' j, geometricBandPower delta j := (geometricBandPower_summable delta hd).tsum_pos
    (fun j => by unfold geometricBandPower; positivity) 0
    (by unfold geometricBandPower; positivity)

/-- Sum both velocity signs, retaining the source uniform power of R. -/
theorem geometricBandPower_sum (C R delta k : ℝ) (hC : 0 ≤ C) (hR : 0 < R)
    (hd : 0 < delta) :
    (∑' i : Bool × ℕ, ENNReal.ofReal (C * R ^ k * geometricBandPower delta i.2)) =
      ENNReal.ofReal (2 * C * (∑' j, geometricBandPower delta j) * R ^ k) := by
  have hn j : 0 ≤ C * R ^ k * geometricBandPower delta j := by
    unfold geometricBandPower; positivity
  rw [ENNReal.tsum_prod']
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_bool, two_nsmul]
  rw [← ENNReal.ofReal_tsum_of_nonneg hn ((geometricBandPower_summable delta hd).mul_left (C * R ^ k)), ← ENNReal.ofReal_add (tsum_nonneg hn)
    (tsum_nonneg hn), tsum_mul_left]
  congr 1
  ring

/-- A finite q-power integral bound yields the source real Lq norm bound. -/
theorem density_norm_of_power_bound {X} [MeasurableSpace X]
    (m : Measure X) (g : X → ℝ) (hgm : Measurable g)
    q K (hq : 0 < q) (hK : 0 ≤ K)
    (hint : ∫⁻ x, ‖g x‖ₑ ^ q ∂m ≤ ENNReal.ofReal K) :
    MemLp g (ENNReal.ofReal q) m ∧
      (eLpNorm g (ENNReal.ofReal q) m).toReal ≤ K ^ (1 / q) := by
  have he : eLpNorm g (ENNReal.ofReal q) m =
      (∫⁻ x, ‖g x‖ₑ ^ q ∂m) ^ (1 / q) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top
      hgm.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]
  have hn : eLpNorm g (ENNReal.ofReal q) m ≤ ENNReal.ofReal (K ^ (1 / q)) := by
    rw [he]
    exact (ENNReal.rpow_le_rpow hint (by positivity)).trans_eq
      (ENNReal.ofReal_rpow_of_nonneg hK (by positivity))
  refine ⟨hn.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans_eq
    (ENNReal.toReal_ofReal (Real.rpow_nonneg hK _))

/-! # Canonical decomposition into disjoint time-position starting cells -/

/-- The two-index source cells form a pairwise disjoint grid. -/
theorem enlargedStartCell_pairwiseDisjoint c s x :
    Pairwise (fun a b : ℕ × ℤ =>
      Disjoint (enlargedStartCell c s x a.1 a.2) (enlargedStartCell c s x b.1 b.2)) := by
  intro a b hab
  apply disjoint_left.mpr
  intro p ha hb
  by_cases ht : a.1 = b.1
  · exact disjoint_left.mp (enlargedPositionCell_disjoint c.r x c.positive (fun hk => hab (Prod.ext ht hk))) ha.2 hb.2
  · exact disjoint_left.mp (enlargedTimeBin_disjoint c.r s c.positive ht) ha.1 hb.1

/-- The time-position grid covers all starting points on and after its time origin. -/
theorem enlargedStartCell_iUnion c s x :
    (⋃ a : ℕ × ℤ, enlargedStartCell c s x a.1 a.2) = {p | s ≤ p.time} := by
  ext p
  constructor
  · intro hp
    obtain ⟨a, ha⟩ := mem_iUnion.mp hp
    exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg c.r))).trans
      (enlargedTimeBin_bounds c.r s p.time a.1 ha.1).1
  · intro hp
    have hr2 := sq_pos_of_pos c.positive
    have hex : ∃ n : ℕ, p.time ≤ s + ((n : ℝ) + 1) * c.r ^ 2 := by
      obtain ⟨n, hn⟩ := exists_nat_gt ((p.time - s) / c.r ^ 2)
      refine ⟨n, ?_⟩
      have h := (div_lt_iff₀ hr2).mp hn
      linarith
    let j := Nat.find hex
    have hu : p.time ≤ s + ((j : ℝ) + 1) * c.r ^ 2 := Nat.find_spec hex
    have hj : p.time ∈ enlargedTimeBin c.r s j := by
      by_cases hj : j = 0
      · have hu' := by simpa [hj] using hu
        simpa [enlargedTimeBin, hj] using ⟨hp, hu'⟩
      · have hn := Nat.find_min hex (Nat.pred_lt hj)
        have hc : (j.pred : ℝ) + 1 = j := by exact_mod_cast
          ((Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hj)).symm).symm
        have hl : s + j * c.r ^ 2 < p.time := by
          rw [hc] at hn
          exact not_le.mp hn
        simpa [enlargedTimeBin, hj] using ⟨hl, hu⟩
    obtain ⟨k, hk⟩ := enlargedPositionCell_covers c.r x (p.position 0) c.positive
    exact mem_iUnion.mpr ⟨(j, k), hj, hk⟩

/-- A positive starting measure after the origin is the sum of its cell restrictions. -/
theorem enlargedStartCell_measure_sum (nu : Measure Point) c s x
    (hnu : ∀ᵐ e ∂nu, s ≤ e.time) :
    nu = Measure.sum (fun a : ℕ × ℤ => nu.restrict (enlargedStartCell c s x a.1 a.2)) := by
  have he : nu.restrict (⋃ a : ℕ × ℤ, enlargedStartCell c s x a.1 a.2) = nu := by
    rw [enlargedStartCell_iUnion]
    exact Measure.restrict_eq_self_of_ae_mem hnu
  exact he.symm.trans (Measure.restrict_iUnion (enlargedStartCell_pairwiseDisjoint c s x)
    (fun a => measurableSet_enlargedStartCell c s x a.1 a.2))

open scoped Classical

/-! # Source time-position overlap convolution for canonical active Green mixtures

Source: companion paper, Section 8. Constants are selected before coefficients, clocks,
starting measures, translated grids, and output cells.
-/

/-- The literal exponential delay and finite-speed position overlap kernel. -/
def positionOverlapWeight (c₀ : ℝ) (i j : ℕ) (ell k : ℤ) : ℝ≥0∞ :=
  if j ≤ i ∧ |((ell - k : ℤ) : ℝ)| ≤ 5 * ((i : ℝ) - (j : ℝ) + 1) then
    ENNReal.ofReal (Real.exp (-c₀ * positionOverlapDelay i j)) else 0

/-- Each starting cell has its mass times the source exponential tail on an output cell. -/
theorem position_source_cell_norm
    (hpush : PushforwardStatement) (htail : RestartTailStatement) {lam Lam : ℝ} hlam hLam
    q (hq : 1 < q ∧ q < 3 / 2) :
    ∃ C c₀, 0 < C ∧ 0 < c₀ ∧ ∀ (A : SmoothAutonomous lam Lam)
      c (_hc : |c.vbar| = 2 * c.r) s x
      nu [IsFiniteMeasure nu],
      (∀ᵐ e ∂nu, e.velocity 0 ∈ c.active) →
      ∀ i j ell k,
      positionPositiveNorm (volume.restrict (enlargedOutputCell c s x i ell)) q
        (positionMixtureDensity hlam hLam A c
          (nu.restrict (enlargedStartCell c s x j k))) ≤
        ENNReal.ofReal (C * c.r ^ (6 / q - 4)) *
          positionOverlapWeight c₀ i j ell k * nu (enlargedStartCell c s x j k) := by
  have : SigmaFinite (volume : Measure Point) := density_volume_sigmaFinite
  obtain ⟨C, c₀, hC, hc₀, hd⟩ := positionActiveDensity_tail hpush htail hlam hLam q hq
  refine ⟨C, c₀, hC, hc₀, ?_⟩
  intro A c hc s x nu hfinite hnu i j ell k
  let E := enlargedOutputCell c s x i ell
  let B := enlargedStartCell c s x j k
  let F := positionActiveDensity hlam hLam A c
  have hF := measurable_positionActiveDensity hlam hLam A c
  have hq0 : 0 < q := by linarith [hq.1]
  by_cases hover : j ≤ i ∧ |((ell - k : ℤ) : ℝ)| ≤ 5 * ((i : ℝ) - j + 1)
  · let K := ENNReal.ofReal (C * Real.exp (-c₀ * positionOverlapDelay i j) *
      c.r ^ (6 / q - 4))
    have hn := positionPositiveNorm_mixture_le (nu.restrict B) (volume.restrict E)
      F hF q hq.1 K (by
        filter_upwards [ae_restrict_of_ae hnu,
          ae_restrict_mem (measurableSet_enlargedStartCell c s x j k)] with e hv he
        have h := hd A c e hv (positionOverlapDelay i j * c.r ^ 2)
          (mul_nonneg (le_max_right _ _) (sq_nonneg _))
        have hexp : -c₀ * (positionOverlapDelay i j * c.r ^ 2) / c.r ^ 2 =
            -c₀ * positionOverlapDelay i j := by field_simp [c.positive.ne']
        rw [hexp] at h
        apply LE.le.trans _ h
        apply positionPositiveNorm_restrict_le volume _ q hq0 _ _
          (measurableSet_enlargedOutputCell c s x i ell)
          ((isClosed_le continuous_const continuous_time).measurableSet.inter
            (isOpen_Ioo.measurableSet.preimage
              ((continuous_apply 0).comp continuous_velocity).measurable))
        filter_upwards [positionActiveDensity_support hpush hlam hLam A c hc e hv]
          with z hz hcell hnonzero
        have hs := hz hnonzero
        exact ⟨(show e.time + positionOverlapDelay i j * c.r ^ 2 ≤ z.time from by
            unfold positionOverlapDelay
            by_cases h : 0 ≤ (i : ℝ) - j - 1
            · rw [max_eq_left h]
              nlinarith only [(enlargedTimeBin_bounds c.r s e.time j he.1).2, (enlargedTimeBin_bounds c.r s z.time i hcell.1.1).1]
            · rw [max_eq_right (le_of_not_ge h), zero_mul, add_zero]
              exact hs.1.le), hs.2.1⟩)
    apply hn.trans_eq
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    unfold K positionOverlapWeight
    rw [ite_eq_left hover]
    rw [show C * Real.exp (-c₀ * positionOverlapDelay i j) * c.r ^ (6 / q - 4) =
      C * c.r ^ (6 / q - 4) * Real.exp (-c₀ * positionOverlapDelay i j) by ring,
      ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg c.positive.le _))]
    exact mul_comm _ _
  · have hn := positionPositiveNorm_mixture_le (nu.restrict B) (volume.restrict E)
      F hF q hq.1 0 (by
        filter_upwards [ae_restrict_of_ae hnu,
          ae_restrict_mem (measurableSet_enlargedStartCell c s x j k)] with e hv he
        have hz :
          ∀ᵐ z ∂volume.restrict (enlargedOutputCell c s x i ell),
          positionActiveDensity hlam hLam A c e z = 0 := by
          filter_upwards [ae_restrict_of_ae
            (positionActiveDensity_support hpush hlam hLam A c hc e hv),
            ae_restrict_mem (measurableSet_enlargedOutputCell c s x i ell)] with z hz hcell
          by_contra hnonzero
          have hs := hz hnonzero
          apply hover
          exact ⟨positionOverlap_time_index c s x j i k ell e z he hcell.1 hs.1,
            by
              have hcast : (j : ℝ) ≤ i := by exact_mod_cast
                (positionOverlap_time_index c s x j i k ell e z he hcell.1 hs.1)
              have hd : 1 ≤ (i : ℝ) - j + 1 := by linarith only [hcast]
              have hdt : z.time - e.time ≤ (i - j + 1) * c.r ^ 2 := by
                linarith only [(enlargedTimeBin_bounds c.r s e.time j he.1).1, (enlargedTimeBin_bounds c.r s z.time i hcell.1.1).2]
              have hs : |z.position 0 - e.position 0| ≤
                  3 * ((i : ℝ) - j + 1) * c.r ^ 3 := by
                apply hs.2.2.trans
                calc
                  _ ≤ 3 * c.r * (((i : ℝ) - j + 1) * c.r ^ 2) :=
                    mul_le_mul_of_nonneg_left hdt (by linarith [c.positive])
                  _ = _ := by ring
              have hep := he.2
              have hzp := hcell.1.2
              change x + k * c.r ^ 3 ≤ e.position 0 ∧
                _ at hep
              change x + ell * c.r ^ 3 ≤ z.position 0 ∧
                _ at hzp
              have hr3 := pow_pos c.positive 3
              have hleft : ((ell : ℝ) - k) * c.r ^ 3 ≤
                  (3 * ((i : ℝ) - j + 1) + 1) * c.r ^ 3 := by
                nlinarith only [hep.2, hzp.1, hs, le_abs_self (z.position 0 - e.position 0)]
              have hright : -((ell : ℝ) - k) * c.r ^ 3 ≤
                  (3 * ((i : ℝ) - j + 1) + 1) * c.r ^ 3 := by
                nlinarith only [hep.1, hzp.2, hs, neg_le_abs (z.position 0 - e.position 0)]
              have hl := (mul_le_mul_iff_left₀ hr3).mp hleft
              have hr := (mul_le_mul_iff_left₀ hr3).mp hright
              rw [Int.cast_sub, abs_le]
              constructor <;> linarith only [hl, hr, hd]⟩
        unfold positionPositiveNorm
        have hi : (∫⁻ z, F e z ^ q ∂volume.restrict E) = 0 := by
          rw [← lintegral_zero]
          apply lintegral_congr_ae
          filter_upwards [hz] with z hz
          simp [F, hz, ENNReal.zero_rpow_of_pos hq0]
        rw [hi, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq0)])
    change positionPositiveNorm (volume.restrict E) q
      (positionMixtureDensity hlam hLam A c (nu.restrict B)) ≤
        _ at hn
    simpa only [positionOverlapWeight, ite_eq_right hover, mul_zero, zero_mul] using hn

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory
open scoped ENNReal Classical

/-! # Embedding the source grid into the two-index integer lattice -/

/-- Include the nonnegative time-bin lattice in the full two-index group. -/
def positionIndexEmbedding (a : ℕ × ℤ) : ℤ × ℤ := ((a.1 : ℤ), a.2)

/-- The source grid embedding is injective. -/
theorem positionIndexEmbedding_injective : Function.Injective positionIndexEmbedding := by
  intro a b h
  apply Prod.ext
  · have he := congrArg Prod.fst h
    change (a.1 : ℤ) = b.1 at he
    exact_mod_cast he
  · exact congrArg (·.2) h

/-- Extend the source starting masses by zero to negative time indices. -/
def positionMassSequence (nu : Measure Point) (c : Clock) (s x : ℝ) (a : ℤ × ℤ) : ℝ≥0∞ :=
  if 0 ≤ a.1 then nu (enlargedStartCell c s x a.1.toNat a.2) else 0

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory
open scoped ENNReal

/-! # Summing the source overlap convolution on the two-index lattice -/

/-- The source overlap q-power sum is bounded by the starting-mass q-power sum. -/
theorem position_overlap_power_sum c₀ (hc₀ : 0 < c₀)
    (nu : Measure Point) c (s x q : ℝ) (hq : 1 < q) :
    (∑' b : ℕ × ℤ, (∑' a : ℕ × ℤ,
      positionOverlapWeight c₀ b.1 a.1 b.2 a.2 *
        nu (enlargedStartCell c s x a.1 a.2)) ^ q) ≤
      (ENNReal.ofReal (Real.exp (2 * c₀)) *
        ∑' h, ENNReal.ofReal (positionYoungKernel (c₀ / 12) h)) ^ q *
      ∑' a : ℕ × ℤ, nu (enlargedStartCell c s x a.1 a.2) ^ q := by
  let w := fun h => ENNReal.ofReal (positionYoungKernel (c₀ / 12) h)
  let a := positionMassSequence nu c s x
  let D := ENNReal.ofReal (Real.exp (2 * c₀))
  have hcell (b : ℕ × ℤ) := by
    calc
      _ ≤ ∑' z : ℕ × ℤ, D * w (positionIndexEmbedding b - positionIndexEmbedding z) *
          a (positionIndexEmbedding z) := by
        apply ENNReal.tsum_le_tsum
        intro z
        change _ ≤ D * w (positionIndexEmbedding b - positionIndexEmbedding z) *
          positionMassSequence nu c s x (positionIndexEmbedding z)
        exact mul_le_mul_left (show positionOverlapWeight c₀ b.1 z.1 b.2 z.2 ≤ ENNReal.ofReal (Real.exp (2 * c₀)) * ENNReal.ofReal (positionYoungKernel (c₀ / 12) (positionIndexEmbedding (b.1, b.2) - positionIndexEmbedding (z.1, z.2))) from by
            unfold positionOverlapWeight
            split
            · rename_i hover
              apply (ENNReal.ofReal_le_ofReal (position_overlap_majorant c₀ (b.1 - z.1)
                (b.2 - z.2 : ℤ) hc₀ (sub_nonneg.mpr (by exact_mod_cast hover.1)) hover.2)).trans_eq
              rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
              simp [positionYoungKernel, positionIndexEmbedding]
            · exact zero_le) _
      _ = D * ∑' z : ℕ × ℤ,
          w (positionIndexEmbedding b - positionIndexEmbedding z) *
            a (positionIndexEmbedding z) := by
        simp_rw [mul_assoc]
        rw [ENNReal.tsum_mul_left]
      _ ≤ _ := mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective
        positionIndexEmbedding_injective
        (fun h => w (positionIndexEmbedding b - h) * a h)) D
  calc
    _ ≤ ∑' b : ℕ × ℤ, (D * ∑' h, w (positionIndexEmbedding b - h) * a h) ^ q :=
      ENNReal.tsum_le_tsum (fun b => ENNReal.rpow_le_rpow (hcell b) (by linarith))
    _ = D ^ q * ∑' b : ℕ × ℤ,
        (∑' h, w (positionIndexEmbedding b - h) * a h) ^ q := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ q)]
      rw [ENNReal.tsum_mul_left]
    _ ≤ D ^ q * ∑' g, (∑' h, w (g - h) * a h) ^ q :=
      mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective
        positionIndexEmbedding_injective (fun g => (∑' h, w (g - h) * a h) ^ q)) _
    _ ≤ D ^ q * ((∑' h, w h) ^ q * ∑' g, a g ^ q) :=
      mul_le_mul_right (by
          have he g := by
            simpa using
              ((Equiv.subLeft g).tsum_eq (fun h => w (g - h) * a h)).symm
          simp_rw [he]
          exact position_two_index_young w a q hq) _
    _ = _ := by
      have positionMassSequence_power_sum :
        (∑' a : ℤ × ℤ, positionMassSequence nu c s x a ^ q) =
        ∑' a : ℕ × ℤ, nu (enlargedStartCell c s x a.1 a.2) ^ q := by
        have hq : 0 < q := by linarith
        rw [ENNReal.tsum_prod', ENNReal.tsum_prod',
          tsum_of_nat_of_neg_add_one ENNReal.summable ENNReal.summable]
        have hpos : (∑' n : ℕ, ∑' k : ℤ, positionMassSequence nu c s x (n, k) ^ q) =
            ∑' n : ℕ, ∑' k : ℤ, nu (enlargedStartCell c s x n k) ^ q := rfl
        have hneg : (∑' n : ℕ, ∑' k : ℤ,
            positionMassSequence nu c s x (-((n : ℤ) + 1), k) ^ q) = 0 := by
          have hn (n : ℕ) : ¬(0 ≤ -((n : ℤ) + 1)) := by omega
          simp only [positionMassSequence, hn, ite_false, ENNReal.zero_rpow_of_pos hq, tsum_zero]
        rw [hpos, hneg, add_zero]
      rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ q),
        positionMassSequence_power_sum]

open ProbabilityTheory Filter

/-! # Output-cell partition of the actual positive Green density -/

/-- Raising the positive norm to its exponent recovers the power integral. -/
theorem positionPositiveNorm_rpow {X} [MeasurableSpace X]
    (m : Measure X) q (hq : 0 < q) f :
    positionPositiveNorm m q f ^ q = ∫⁻ z, f z ^ q ∂m := by
  rw [positionPositiveNorm, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq.ne', ENNReal.rpow_one]

/-- The output cells partition the region after the grid origin in the active interval. -/
theorem enlargedOutputCell_iUnion c s x :
    (⋃ a : ℕ × ℤ, enlargedOutputCell c s x a.1 a.2) =
      {p | s ≤ p.time ∧ p.velocity 0 ∈ c.active} := by
  unfold enlargedOutputCell
  rw [← iUnion_inter, enlargedStartCell_iUnion]
  rfl

/-! # The source global position-density q-power estimate -/

/-- The overlap convolution gives the source global density power bound. -/
theorem position_density_power_sum (hpush : PushforwardStatement)
    (htail : RestartTailStatement)
    {lam Lam} hlam hLam
    (q : ℝ) (hq : 1 < q ∧ q < 3 / 2) :
    ∃ C, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam)
      c (_hc : |c.vbar| = 2 * c.r) s x
      nu [IsFiniteMeasure nu],
      (∀ᵐ e ∂nu, s ≤ e.time ∧ e.velocity 0 ∈ c.active) →
      (∫⁻ z, positionMixtureDensity hlam hLam A c nu z ^ q ∂volume) ≤
        ENNReal.ofReal (C * c.r ^ (6 - 4 * q)) *
          ∑' a : ℕ × ℤ, nu (enlargedStartCell c s x a.1 a.2) ^ q := by
  have : SigmaFinite (volume : Measure Point) := density_volume_sigmaFinite
  obtain ⟨C, c₀, hC, hc₀, hd⟩ := position_source_cell_norm hpush htail hlam hLam q hq
  have hd : ∀ A c (_hc : |c.vbar| = 2 * c.r) s x nu [IsFiniteMeasure nu], (∀ᵐ e ∂nu, s ≤ e.time ∧ e.velocity 0 ∈ c.active) → ∀ i ell, positionPositiveNorm (volume.restrict (enlargedOutputCell c s x i ell)) q (positionMixtureDensity hlam hLam A c nu) ≤ ENNReal.ofReal (C * c.r ^ (6 / q - 4)) * ∑' a : ℕ × ℤ, positionOverlapWeight c₀ i a.1 ell a.2 * nu (enlargedStartCell c s x a.1 a.2) := by
    intro A c hc s x nu hfinite hnu i ell
    have hv := hnu.mono (fun _ h => h.2)
    rw [(show positionMixtureDensity hlam hLam A c nu = fun z => ∑' a : ℕ × ℤ, positionMixtureDensity hlam hLam A c (nu.restrict (enlargedStartCell c s x a.1 a.2)) z from by
        calc
          _ = positionMixtureDensity hlam hLam A c
              (Measure.sum (fun a : ℕ × ℤ => nu.restrict
                (enlargedStartCell c s x a.1 a.2))) :=
            congrArg (positionMixtureDensity hlam hLam A c)
              (enlargedStartCell_measure_sum nu c s x (hnu.mono (fun _ h => h.1)))
          _ = _ := by
            funext z
            exact lintegral_sum_measure _ _)]
    apply (positionPositiveNorm_tsum (volume.restrict (enlargedOutputCell c s x i ell))
      q hq.1.le
      (fun a => positionMixtureDensity hlam hLam A c
        (nu.restrict (enlargedStartCell c s x a.1 a.2)))
      (fun a : ℕ × ℤ => measurable_positionMixtureDensity hlam hLam A c
        (nu.restrict (enlargedStartCell c s x a.1 a.2)))).trans
    calc
      _ ≤ ∑' a : ℕ × ℤ, ENNReal.ofReal (C * c.r ^ (6 / q - 4)) *
          positionOverlapWeight c₀ i a.1 ell a.2 * nu (enlargedStartCell c s x a.1 a.2) :=
        ENNReal.tsum_le_tsum (fun a => hd A c hc s x nu hv i a.1 ell a.2)
      _ = _ := by simp_rw [mul_assoc]; rw [ENNReal.tsum_mul_left]
  let W := ∑' h, positionYoungKernel (c₀ / 12) h
  have hs := positionYoungKernel_summable (c₀ / 12) (by linarith)
  have hw h : 0 ≤ positionYoungKernel (c₀ / 12) h :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hW := hs.tsum_pos (fun _ => hw _) (0, 0) (mul_pos (Real.exp_pos _) (Real.exp_pos _))
  let D := C * Real.exp (2 * c₀) * W
  have hD : 0 < D := mul_pos (mul_pos hC (Real.exp_pos _)) hW
  refine ⟨D ^ q, Real.rpow_pos_of_pos hD q, ?_⟩
  intro A c hc s x nu hfinite hnu
  have hq0 : 0 < q := by linarith [hq.1]
  have positionMixtureDensity_power_partition :
    (∫⁻ z, positionMixtureDensity hlam hLam A c nu z ^ q ∂volume) =
    ∑' a : ℕ × ℤ,
      positionPositiveNorm (volume.restrict (enlargedOutputCell c s x a.1 a.2)) q
        (positionMixtureDensity hlam hLam A c nu) ^ q := by
    let F := positionMixtureDensity hlam hLam A c nu
    let U := {z : Point | s ≤ z.time ∧ z.velocity 0 ∈ c.active}
    have hU : MeasurableSet U := (measurableSet_Ici.preimage continuous_time.measurable).inter
      (isOpen_Ioo.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable)
    have he : (∫⁻ z, F z ^ q ∂volume) = ∫⁻ z in U, F z ^ q ∂volume := by
      rw [← lintegral_indicator hU]
      apply lintegral_congr_ae
      filter_upwards [by
          apply (ae_withDensity_iff (measurable_positionMixtureDensity hlam hLam A c nu)).mp
          rw [withDensity_positionMixtureDensity hpush hlam hLam]
          apply Measure.ae_comp_of_ae_ae ((measurableSet_Ici.preimage continuous_time.measurable).inter
            (isOpen_Ioo.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable))
          filter_upwards [hnu] with e he
          rw [← withDensity_positionActiveDensity hpush hlam hLam]
          apply (ae_withDensity_iff ((measurable_positionActiveDensity hlam hLam A c).comp
            (measurable_const.prodMk measurable_id))).mpr
          filter_upwards [positionActiveDensity_support hpush hlam hLam A c hc e he.2]
            with z hz hnonzero
          exact ⟨he.1.trans (hz hnonzero).1.le, (hz hnonzero).2.1⟩]
        with z hz
      by_cases h : z ∈ U
      · simp only [indicator_of_mem h]
      · have hf : F z = 0 := by by_contra hn; exact h (hz hn)
        simp [indicator_of_notMem h, hf, ENNReal.zero_rpow_of_pos hq0]
    rw [he]
    dsimp [U]
    rw [← enlargedOutputCell_iUnion,
      lintegral_iUnion (fun a => measurableSet_enlargedOutputCell c s x a.1 a.2)
        (fun a b hab => (enlargedStartCell_pairwiseDisjoint c s x hab).mono inter_subset_left inter_subset_left)]
    apply tsum_congr
    intro a
    exact (positionPositiveNorm_rpow _ q hq0 F).symm
  rw [positionMixtureDensity_power_partition]
  calc
    _ ≤ ∑' b : ℕ × ℤ, (ENNReal.ofReal (C * c.r ^ (6 / q - 4)) *
        ∑' a : ℕ × ℤ, positionOverlapWeight c₀ b.1 a.1 b.2 a.2 *
          nu (enlargedStartCell c s x a.1 a.2)) ^ q :=
      ENNReal.tsum_le_tsum (fun b => ENNReal.rpow_le_rpow
        (hd A c hc s x nu hnu b.1 b.2) hq0.le)
    _ = ENNReal.ofReal (C * c.r ^ (6 / q - 4)) ^ q *
        ∑' b : ℕ × ℤ, (∑' a : ℕ × ℤ, positionOverlapWeight c₀ b.1 a.1 b.2 a.2 *
          nu (enlargedStartCell c s x a.1 a.2)) ^ q := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
      rw [ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal (C * c.r ^ (6 / q - 4)) ^ q *
        ((ENNReal.ofReal (Real.exp (2 * c₀)) * ENNReal.ofReal W) ^ q *
          ∑' a : ℕ × ℤ, nu (enlargedStartCell c s x a.1 a.2) ^ q) := by
      rw [← (ENNReal.ofReal_tsum_of_nonneg hw hs).symm]
      exact mul_le_mul_right (position_overlap_power_sum c₀ hc₀ nu c s x q hq.1) _
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg c.positive.le _)),
        ENNReal.ofReal_rpow_of_pos
          (mul_pos (mul_pos hC (Real.rpow_pos_of_pos c.positive _))
            (mul_pos (Real.exp_pos _) hW))]
      congr 2
      have hbase : C * c.r ^ (6 / q - 4) * (Real.exp (2 * c₀) * W) =
          D * c.r ^ (6 / q - 4) := by ring
      rw [hbase, Real.mul_rpow hD.le (Real.rpow_nonneg c.positive.le _),
        ← Real.rpow_mul c.positive.le]
      congr 2
      field_simp

/-! # Finiteness of the source starting-mass q-power sum -/

/-! # Real representatives of the actual positive Green density -/

section
variable {X : Type*} [MeasurableSpace X] (m mu : Measure X) [IsFiniteMeasure mu] (F : X → ℝ≥0∞)
  (hF : Measurable F) (hd : m.withDensity F = mu)
include hF hd

/-- The real representative has exactly the original positive density and power integral. -/
theorem position_density_real (q : ℝ) :
    Measurable (fun x => (F x).toReal) ∧ (∀ x, 0 ≤ (F x).toReal) ∧
      mu = m.withDensity (fun x => ENNReal.ofReal (F x).toReal) ∧
      (∫⁻ x, ‖(F x).toReal‖ₑ ^ q ∂m) = ∫⁻ x, F x ^ q ∂m := by
  have hf : ∀ᵐ x ∂m, F x ≠ ⊤ := by
    refine (ae_lt_top hF ?_).mono (fun _ h => h.ne)
    have he : (m.withDensity F) univ = ∫⁻ x, F x ∂m := by simp
    rw [← he, hd]
    exact measure_ne_top _ _
  refine ⟨hF.ennreal_toReal, fun _ => ENNReal.toReal_nonneg, ?_, ?_⟩
  · rw [← hd]
    apply withDensity_congr_ae
    exact hf.mono (fun _ h => (ENNReal.ofReal_toReal h).symm)
  · apply lintegral_congr_ae
    filter_upwards [hf] with x hx
    rw [Real.enorm_toReal hx]

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
