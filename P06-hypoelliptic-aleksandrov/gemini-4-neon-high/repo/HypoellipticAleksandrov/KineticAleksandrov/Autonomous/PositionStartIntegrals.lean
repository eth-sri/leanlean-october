module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EnlargedVisits
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EnlargedRecursionInitial
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ExitConeTransition
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitRecursionUnconditionalFinite
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.IntegratedVelocitySource
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ClockCalculusDirectional
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ActiveTerminalDominationPoint
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitMassCoefficientIntegral
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open Real ENNReal
open Set

variable (c : Clock) (s x : ℝ) (j i : ℕ) (k ell : ℤ) (e z : Point)

section
open MeasureTheory HypoellipticAleksandrov
open scoped ENNReal
/-- Strict clock-time support gives the source's signed spatial concentration. -/
theorem clock_signed_concentration
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active) :
    stripGreen hH hLE hlam hLam A c.activeInterval ⊤ (densityClockPole c e he)
      {z | ¬0 < sign c.vbar * (z.position 0 - e.position 0)} = 0 := by
  apply (ae_iff).mp
  filter_upwards [stripGreen_infinite_ae_future_carrier hH hLE hlam hLam A c.activeInterval
    (densityClockPole c e he),
    clock_forward_cone_infinite hH hLE hlam hLam A c (densityClockPole c e he)] with p hp hc
  have hs : 0 < (c.map e p).time := by
    have ht : e.time < p.time := hp.1
    change p.time - e.time ≤ 2 * c.r ^ 2 * (c.map e p).time at hc
    nlinarith [sq_pos_of_pos c.positive]
  change 0 < (p.position 0 - e.position 0) / (c.vbar * c.r ^ 2) at hs
  rcases lt_or_gt_of_ne c.nonzero with hv | hv
  · have hd : c.vbar * c.r ^ 2 < 0 := mul_neg_of_neg_of_pos hv (sq_pos_of_pos c.positive)
    have hx := (div_pos_iff.mp hs).resolve_left (by simp [hd.not_gt])
    simp only [sign_of_neg hv, neg_one_mul]
    exact neg_pos.mpr hx.1
  · have hd : 0 < c.vbar * c.r ^ 2 := mul_pos hv (sq_pos_of_pos c.positive)
    have hx := (div_pos_iff.mp hs).resolve_right (fun hn => (not_lt_of_ge hd.le) hn.2)
    simpa only [sign_of_pos hv, one_mul] using hx.1

/-- The clock proposition follows from the interval density estimate, with the Dirichlet
solvability hypothesis kept explicit rather than hidden in the proposition. -/
theorem pushforwardStatement_holds :
    PushforwardStatement := by
  intro hH hLE lam Lam hlam hLam
  constructor
  · intro A c e he
    exact ⟨clock_signed_concentration hH hLE hlam hLam A c e he,
      clock_green_pushforward hH hLE hlam hLam A c e he⟩
  · intro q hq
    obtain ⟨C, hC, hc⟩ := one_sign_pole_density hH hLE hlam hLam q hq.1 hq.2
    refine ⟨C, hC, ?_⟩
    intro A c e he
    obtain ⟨G, hGm, hGn, hGE, hGN, hGs⟩ := hc A c e he
    have hS : MeasurableSet (densityClockStrip c e) :=
      (isOpen_lt continuous_const continuous_time).measurableSet.inter
        (isOpen_Ioo.preimage ((continuous_apply 0).comp continuous_velocity)).measurableSet
    have hbound := (eLpNorm_mono_measure G
      (Measure.restrict_le_self (μ := (volume : Measure Point))
        (s := densityClockStrip c e))).trans hGN
    have hfinite := hbound.trans_lt (ofReal_lt_top)
    refine ⟨G, hGm, hGn, ?_, hfinite, ?_⟩
    · calc
        _ = (stripGreen hH hLE hlam hLam A c.activeInterval ⊤
            (densityClockPole c e he)).restrict (densityClockStrip c e) :=
          (Measure.restrict_eq_self_of_ae_mem hGs).symm
        _ = _ := (congrArg (fun μ : Measure Point =>
          μ.restrict (densityClockStrip c e)) hGE).trans
            (restrict_withDensity hS _)
    · exact (toReal_mono ofReal_ne_top hbound).trans_eq
        (toReal_ofReal (mul_nonneg hC.le (rpow_nonneg c.positive.le _)))
end

section
open MeasureTheory
open scoped Classical
section
variable (r s t : ℝ)

/-- Each time bin lies between its two literal grid endpoints. -/
theorem enlargedTimeBin_bounds (j : ℕ)
    (ht : t ∈ enlargedTimeBin r s j) :
    s + (j : ℝ) * r ^ 2 ≤ t ∧ t ≤ s + ((j : ℝ) + 1) * r ^ 2 := by
  by_cases hj : j = 0
  · subst j
    simpa [enlargedTimeBin] using ht
  · have ht' : s + (j : ℝ) * r ^ 2 < t ∧
        t ≤ s + ((j : ℝ) + 1) * r ^ 2 := by
      simpa [enlargedTimeBin, hj] using ht
    exact ⟨ht'.1.le, ht'.2⟩

/-- A later noninitial bin excludes its lower time endpoint. -/
theorem enlargedTimeBin_lower_strict (j : ℕ) (hj : j ≠ 0)
    (ht : t ∈ enlargedTimeBin r s j) : s + (j : ℝ) * r ^ 2 < t := by
  have ht' : s + (j : ℝ) * r ^ 2 < t ∧
      t ≤ s + ((j : ℝ) + 1) * r ^ 2 := by
    simpa [enlargedTimeBin, hj] using ht
  exact ht'.1

/-- The source time bins cover precisely the half line from their time origin. -/
theorem enlargedTimeBin_covers (hr : 0 < r) (ht : s ≤ t) :
    ∃ j : ℕ, t ∈ enlargedTimeBin r s j := by
  have hr2 := sq_pos_of_pos hr
  have hex : ∃ n : ℕ, t ≤ s + ((n : ℝ) + 1) * r ^ 2 := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((t - s) / r ^ 2)
    refine ⟨n, ?_⟩
    have h := (div_lt_iff₀ hr2).mp hn
    linarith
  let j := Nat.find hex
  have hu : t ≤ s + ((j : ℝ) + 1) * r ^ 2 := Nat.find_spec hex
  refine ⟨j, ?_⟩
  by_cases hj : j = 0
  · have hu' : t ≤ s + r ^ 2 := by simpa only [hj, Nat.cast_zero, zero_add, one_mul] using hu
    simpa [enlargedTimeBin, hj] using ⟨ht, hu'⟩
  · have hjp : j.pred < j := Nat.pred_lt hj
    have hn := Nat.find_min hex hjp
    have he := (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hj)).symm
    have hc : (j.pred : ℝ) + 1 = (j : ℝ) := by exact_mod_cast he.symm
    have hl : s + (j : ℝ) * r ^ 2 < t := by
      rw [hc] at hn
      exact not_le.mp hn
    simpa [enlargedTimeBin, hj] using ⟨hl, hu⟩

end

/-- Distinct time bins are disjoint, including the initial atom convention. -/
theorem enlargedTimeBin_disjoint (r s : ℝ) (_hr : 0 < r) :
    Pairwise (fun i j => Disjoint (enlargedTimeBin r s i) (enlargedTimeBin r s j)) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this (i := j) (j := i) hij.symm (lt_of_le_of_ne (Nat.le_of_not_gt hlt) hij.symm)).symm
  apply disjoint_left.mpr
  intro t hi hj
  have hui := (enlargedTimeBin_bounds r s t i hi).2
  have hlj := enlargedTimeBin_lower_strict r s t j (by omega) hj
  have hc : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
  nlinarith

/-- The half-open position grid covers every real position. -/
theorem enlargedPositionCell_covers (r x y : ℝ) (hr : 0 < r) :
    ∃ k : ℤ, y ∈ enlargedPositionCell r x k := by
  let u := (y - x) / r ^ 3
  refine ⟨⌊u⌋, ?_⟩
  have hr3 : 0 < r ^ 3 := pow_pos hr _
  have hl := (le_div_iff₀ hr3).mp (Int.floor_le u)
  have hu := (div_lt_iff₀ hr3).mp (Int.lt_floor_add_one u)
  change x + (⌊u⌋ : ℝ) * r ^ 3 ≤ y ∧ y < x + ((⌊u⌋ : ℝ) + 1) * r ^ 3
  constructor <;> linarith

/-- Distinct half-open position cells are disjoint. -/
theorem enlargedPositionCell_disjoint (r x : ℝ) (hr : 0 < r) :
    Pairwise (fun k l => Disjoint (enlargedPositionCell r x k) (enlargedPositionCell r x l)) := by
  intro k l hkl
  wlog hlt : k < l generalizing k l
  · exact (this (k := l) (l := k) hkl.symm (lt_of_le_of_ne (le_of_not_gt hlt) hkl.symm)).symm
  apply disjoint_left.mpr
  intro y hk hl
  change x + (k : ℝ) * r ^ 3 ≤ y ∧ y < x + ((k : ℝ) + 1) * r ^ 3 at hk
  change x + (l : ℝ) * r ^ 3 ≤ y ∧ y < x + ((l : ℝ) + 1) * r ^ 3 at hl
  have hc : (k : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast hlt
  nlinarith
end

section
open MeasureTheory
section
variable (c : Clock) (s x : ℝ) (j : ℕ)

/-- Each position-resolved visit cell is measurable. -/
theorem measurableSet_enlargedPositionVisitCell (k : ℤ) :
    MeasurableSet (enlargedStartCell c s x j k ∩
      {p | p.velocity 0 ∈ closure c.entrance}) :=
  (measurableSet_enlargedStartCell c s x j k).inter
    (isClosed_closure.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)

/-- Position cells partition the entrance-supported portion of one time bin. -/
theorem iUnion_enlargedPositionVisitCell :
    (⋃ k : ℤ, enlargedStartCell c s x j k ∩
      {p | p.velocity 0 ∈ closure c.entrance}) =
      {p | p.time ∈ enlargedTimeBin c.r s j ∧ p.velocity 0 ∈ closure c.entrance} := by
  ext p
  constructor
  · intro hp
    obtain ⟨k, hk⟩ := mem_iUnion.mp hp
    exact ⟨hk.1.1, hk.2⟩
  · intro hp
    obtain ⟨k, hk⟩ := enlargedPositionCell_covers c.r x (p.position 0) c.positive
    exact mem_iUnion.mpr ⟨k, ⟨⟨hp.1, hk⟩, hp.2⟩⟩

/-- Distinct position-resolved visit cells in one time bin are disjoint. -/
theorem pairwiseDisjoint_enlargedPositionVisitCell :
    Pairwise (fun k l : ℤ => Disjoint
      (enlargedStartCell c s x j k ∩ {p | p.velocity 0 ∈ closure c.entrance})
      (enlargedStartCell c s x j l ∩ {p | p.velocity 0 ∈ closure c.entrance})) := by
  intro k l hkl
  apply disjoint_left.mpr
  intro p hk hl
  exact disjoint_left.mp (enlargedPositionCell_disjoint c.r x c.positive hkl)
    hk.1.2 hl.1.2

end

/-- The extended masses sum to the entrance-supported time-bin mass. -/
theorem tsum_enlargedPositionVisitCell_measure (nu : Measure Point) (c : Clock)
    (s x : ℝ) (j : ℕ) :
    (∑' k : ℤ, nu (enlargedStartCell c s x j k ∩
      {p | p.velocity 0 ∈ closure c.entrance})) =
      nu {p | p.time ∈ enlargedTimeBin c.r s j ∧
        p.velocity 0 ∈ closure c.entrance} := by
  rw [← measure_iUnion (pairwiseDisjoint_enlargedPositionVisitCell c s x j)
    (measurableSet_enlargedPositionVisitCell c s x j)]
  rw [iUnion_enlargedPositionVisitCell]

/-- The real position masses sum exactly to the real time count for finite measures. -/
theorem enlargedPositionVisitMass_sum (nu : Measure Point) [IsFiniteMeasure nu]
    (c : Clock) (s x : ℝ) (j : ℕ) :
    (∑' k : ℤ, enlargedPositionVisitMass nu c s x j k) =
      enlargedTimeVisitMass nu c s j := by
  unfold enlargedPositionVisitMass enlargedTimeVisitMass
  rw [← tsum_toReal_eq]
  · rw [tsum_enlargedPositionVisitCell_measure]
  · intro k
    exact measure_ne_top nu _

section
variable (he : e ∈ enlargedStartCell c s x j k) (hz : z ∈ enlargedStartCell c s x i ell)
include he hz

/-- Strict future support forces the source time-bin index to precede the output index. -/
theorem positionOverlap_time_index (ht : e.time < z.time) : j ≤ i := by
  by_contra hji
  have hj := lt_of_not_ge hji
  have helo := enlargedTimeBin_lower_strict c.r s e.time j (by omega) he.1
  have hzup := (enlargedTimeBin_bounds c.r s z.time i hz.1).2
  have hcast : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj
  nlinarith

/-- Elapsed time on a source-output pair is bounded by the index difference plus one. -/
theorem positionOverlap_elapsed :
    z.time - e.time ≤ ((i : ℝ) - (j : ℝ) + 1) * c.r ^ 2 := by
  have helo := (enlargedTimeBin_bounds c.r s e.time j he.1).1
  have hzup := (enlargedTimeBin_bounds c.r s z.time i hz.1).2
  linarith

/-- Speed at most `3r` permits only linearly many position-cell differences. -/
theorem positionOverlap_position_index (ht : e.time < z.time)
    (hcone : |z.position 0 - e.position 0| ≤ 3 * c.r * (z.time - e.time)) :
    |((ell - k : ℤ) : ℝ)| ≤ 5 * ((i : ℝ) - (j : ℝ) + 1) := by
  have hji := positionOverlap_time_index c s x j i k ell e z he hz ht
  have hcast : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hji
  have hd : 1 ≤ (i : ℝ) - (j : ℝ) + 1 := by linarith only [hcast]
  have hdt := positionOverlap_elapsed c s x j i k ell e z he hz
  have hs : |z.position 0 - e.position 0| ≤
      3 * ((i : ℝ) - (j : ℝ) + 1) * c.r ^ 3 := by
    apply hcone.trans
    calc
      _ ≤ 3 * c.r * (((i : ℝ) - (j : ℝ) + 1) * c.r ^ 2) :=
        mul_le_mul_of_nonneg_left hdt (by linarith [c.positive])
      _ = _ := by ring
  have hep := he.2
  have hzp := hz.2
  change x + (k : ℝ) * c.r ^ 3 ≤ e.position 0 ∧
    e.position 0 < x + ((k : ℝ) + 1) * c.r ^ 3 at hep
  change x + (ell : ℝ) * c.r ^ 3 ≤ z.position 0 ∧
    z.position 0 < x + ((ell : ℝ) + 1) * c.r ^ 3 at hzp
  have hplus := le_abs_self (z.position 0 - e.position 0)
  have hminus := neg_le_abs (z.position 0 - e.position 0)
  have hr3 := pow_pos c.positive 3
  have hleft : ((ell : ℝ) - (k : ℝ)) * c.r ^ 3 ≤
      (3 * ((i : ℝ) - (j : ℝ) + 1) + 1) * c.r ^ 3 := by
    nlinarith
  have hright : -((ell : ℝ) - (k : ℝ)) * c.r ^ 3 ≤
      (3 * ((i : ℝ) - (j : ℝ) + 1) + 1) * c.r ^ 3 := by
    nlinarith
  have hl := (mul_le_mul_iff_left₀ hr3).mp hleft
  have hr := (mul_le_mul_iff_left₀ hr3).mp hright
  rw [Int.cast_sub, abs_le]
  constructor <;> linarith only [hl, hr, hd]

end

section
variable (Y r : ℝ) (hr : 0 < r)
include Y hr

/-- A translated cutoff with inner radius three quarters of the cell width. -/
def positionStartCutoff (X : ℝ) : ℝ :=
  reconstructionPositionBump (3 * r ^ 3 / 4) (by positivity) (X - Y)

/-- The position cutoff is smooth and lies between zero and one. -/
theorem positionStartCutoff_properties :
    ContDiff ℝ (⊤ : ℕ∞) (positionStartCutoff Y r hr) ∧
      (∀ X, 0 ≤ positionStartCutoff Y r hr X ∧ positionStartCutoff Y r hr X ≤ 1) :=
  ⟨(reconstructionPositionBump _ _).contDiff.comp (contDiff_id.sub contDiff_const),
    fun _ => ⟨(reconstructionPositionBump _ _).nonneg,
      (reconstructionPositionBump _ _).le_one⟩⟩

/-- It equals one within half a cell width of its centre. -/
theorem positionStartCutoff_eq_one {X : ℝ}
    (ht : |X - Y| ≤ r ^ 3 / 2) : positionStartCutoff Y r hr X = 1 := by
  apply (reconstructionPositionBump _ _).one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_eq, sub_zero]
  change |X - Y| ≤ 3 * r ^ 3 / 4
  apply abs_le.mpr
  constructor <;> linarith [pow_pos hr 3, (abs_le.mp ht).1, (abs_le.mp ht).2]

/-- Its nonzero support is confined to an interval of length three r cubed. -/
theorem positionStartCutoff_support :
    Function.support (positionStartCutoff Y r hr) ⊆
      Ioo (Y - 3 * r ^ 3 / 2) (Y + 3 * r ^ 3 / 2) := by
  intro X ht
  have hb : X - Y ∈
      Function.support (reconstructionPositionBump (3 * r ^ 3 / 4) (by positivity)) := ht
  rw [ContDiffBump.support_eq, Metric.mem_ball, dist_eq, sub_zero] at hb
  change |X - Y| < 2 * (3 * r ^ 3 / 4) at hb
  obtain ⟨hl, hu⟩ := abs_lt.mp hb
  constructor <;> linarith

end

/-- A single constant controls the derivative of every rescaled position cutoff. -/
theorem positionStartCutoff_deriv_bound : ∃ D : ℝ, 0 ≤ D ∧
    ∀ (Y r : ℝ) (hr : 0 < r) (X : ℝ),
      |deriv (positionStartCutoff Y r hr) X| ≤ D / r ^ 3 := by
  obtain ⟨D, hD, hd⟩ := reconstructionUnitBump_properties.2.2.2
  refine ⟨4 * D / 3, by positivity, ?_⟩
  intro Y r hr X
  have hs : ContDiff ℝ (⊤ : ℕ∞)
      (reconstructionPositionBump (3 * r ^ 3 / 4) (by positivity) : ℝ → ℝ) :=
    (reconstructionPositionBump _ _).contDiff
  have hc := (hs.differentiable (by norm_num) (X - Y)).hasDerivAt.comp X
    ((hasDerivAt_id X).sub_const Y)
  have he : deriv (positionStartCutoff Y r hr) X =
      deriv (reconstructionPositionBump (3 * r ^ 3 / 4) (by positivity))
        (X - Y) := by
    have hf : positionStartCutoff Y r hr = fun x =>
        reconstructionPositionBump (3 * r ^ 3 / 4) (by positivity)
          (x - Y) := rfl
    rw [hf]
    simpa only [id_eq, mul_one, Function.comp_def] using hc.deriv
  rw [he]
  have hb := reconstructionPositionBump_deriv_bound (3 * r ^ 3 / 4) (by positivity)
    D hd (X - Y)
  convert hb using 1
  field_simp

/-- The literal source cell is contained in the one region of its centred cutoff. -/
theorem positionStartCutoff_eq_one_on_cell (r x : ℝ) (hr : 0 < r) (k : ℤ) {X : ℝ}
    (hX : X ∈ enlargedPositionCell r x k) :
    positionStartCutoff (x + ((k : ℝ) + 1 / 2) * r ^ 3) r hr X = 1 := by
  apply positionStartCutoff_eq_one
  change x + (k : ℝ) * r ^ 3 ≤ X ∧ X < x + ((k : ℝ) + 1) * r ^ 3 at hX
  rw [abs_le]
  constructor <;> linarith only [hX.1, hX.2]

/-- The closed support stays within the same length-three position interval. -/
theorem positionStartCutoff_tsupport (Y r : ℝ) (hr : 0 < r) :
    tsupport (positionStartCutoff Y r hr) ⊆
      Icc (Y - 3 * r ^ 3 / 2) (Y + 3 * r ^ 3 / 2) := by
  have h := closure_mono (positionStartCutoff_support Y r hr)
  rw [closure_Ioo (by linarith [pow_pos hr 3])] at h
  exact h
end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
/-- The position-localized quadratic has exactly the source transport-diffusion operator. -/
theorem positionStartQuadratic_operator (c : Clock) (eta : ℝ → ℝ)
    (heta : ContDiff ℝ (⊤ : ℕ∞) eta) (a : ℝ → ℝ → ℝ) (p : Point) :
    forwardScalarOperator a (fun q => eta (q.position 0) * visitQuadratic c (q.velocity 0)) p =
      p.velocity 0 * deriv eta (p.position 0) * visitQuadratic c (p.velocity 0) -
        2 * a (p.position 0) (p.velocity 0) * eta (p.position 0) := by
  have hposition : deriv (fun X => eta X * visitQuadratic c (p.velocity 0))
      (p.position 0) = deriv eta (p.position 0) * visitQuadratic c (p.velocity 0) :=
    ((heta.differentiable (by norm_num) (p.position 0)).hasDerivAt.mul_const _).deriv
  have hquad (v : ℝ) : HasDerivAt (visitQuadratic c) (-2 * (v - c.vbar)) v := by
    have h := ((visitQuadratic_smooth c).differentiable (by norm_num) v).hasDerivAt
    rwa [visitQuadratic_deriv] at h
  have hfirst :=
    funext fun v => ((hquad v).const_mul (eta (p.position 0))).deriv
  have hsecond : deriv (deriv (fun v => eta (p.position 0) * visitQuadratic c v)) (p.velocity 0) =
      eta (p.position 0) * (-2) := by
    rw [hfirst]
    have hh := ((hasDerivAt_id (p.velocity 0)).sub_const c.vbar).const_mul (-2)
    simpa only [id_eq, mul_one] using (hh.const_mul (eta (p.position 0))).deriv
  rw [forwardScalarOperator, kineticPositionGradient_scalar, kineticVelocityHessian_scalar]
  simp only [kineticTimeDerivative, deriv_const, hposition, zero_add, hsecond]
  ring

/-- New starts in the chosen position cell retain the exact `5*r²/16` weight. -/
theorem positionStartQuadratic_start_lower (c : Clock) (x : ℝ) (k : ℤ) (p : Point)
    (hx : p.position 0 ∈ enlargedPositionCell c.r x k)
    (hv : p.velocity 0 ∈ closure c.entrance) :
    5 * c.r ^ 2 / 16 ≤
      positionStartCutoff (x + ((k : ℝ) + 1 / 2) * c.r ^ 3) c.r c.positive
        (p.position 0) * visitQuadratic c (p.velocity 0) := by
  rw [positionStartCutoff_eq_one_on_cell c.r x c.positive k hx, one_mul]
  exact visitQuadratic_entrance_lower c hv
end

section
open HypoellipticAleksandrov MeasureTheory
/-- The source localized quadratic has a uniform generator bound on the active interval. -/
theorem positionStartQuadratic_operator_bound {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock) (Y : ℝ) (p : Point),
      |c.vbar| = 2 * c.r → p.velocity 0 ∈ c.active →
      |forwardScalarOperator A.a
        (fun q => positionStartCutoff Y c.r c.positive (q.position 0) *
          visitQuadratic c (q.velocity 0)) p| ≤
        C * (box 4 c.r Y).indicator (fun _ => (1 : ℝ)) (p.position 0, p.velocity 0) := by
  obtain ⟨D, hD, hd⟩ := positionStartCutoff_deriv_bound
  refine ⟨2 * Lam + 27 * D / 16, by linarith, ?_⟩
  intro A c Y p hc hv
  have hr := c.positive
  let chi := positionStartCutoff Y c.r c.positive
  have hchi := (positionStartCutoff_properties Y c.r c.positive).1
  have h01 := (positionStartCutoff_properties Y c.r c.positive).2 (p.position 0)
  have hq0 := visitQuadratic_nonneg c (subset_closure hv)
  have hq := visitQuadratic_le c (p.velocity 0)
  have hva : |p.velocity 0| ≤ 3 * c.r := by
    have hh := (c.active_abs_bounds hv).2
    rw [hc] at hh
    linarith only [hh]
  have ha0 : 0 ≤ A.a (p.position 0) (p.velocity 0) :=
    hlam.le.trans (A.bounds _ _).1
  have ha := (A.bounds (p.position 0) (p.velocity 0)).2
  rw [positionStartQuadratic_operator c chi hchi]
  by_cases hp : (p.position 0, p.velocity 0) ∈ box 4 c.r Y
  · rw [indicator_of_mem hp, mul_one]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hq0, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg ha0,
      abs_of_nonneg h01.1]
    have hfirst : |p.velocity 0| * |deriv chi (p.position 0)| *
        visitQuadratic c (p.velocity 0) ≤
        (3 * c.r) * (D / c.r ^ 3) * (9 * c.r ^ 2 / 16) := by
      apply mul_le_mul (mul_le_mul hva (hd Y c.r c.positive (p.position 0))
        (abs_nonneg _) (by positivity)) hq hq0 (by positivity)
    have hsecond : 2 * A.a (p.position 0) (p.velocity 0) * chi (p.position 0) ≤
        2 * Lam := by
      have h := mul_le_mul_of_nonneg_left h01.2 (by positivity :
        0 ≤ 2 * A.a (p.position 0) (p.velocity 0))
      simp only [mul_one] at h
      exact h.trans (mul_le_mul_of_nonneg_left ha (by norm_num))
    have he : (3 * c.r) * (D / c.r ^ 3) * (9 * c.r ^ 2 / 16) = 27 * D / 16 := by
      field_simp [c.positive.ne']
      ring
    rw [he] at hfirst
    linarith
  · rw [indicator_of_notMem hp, mul_zero]
    have hnot : p.position 0 ∉ tsupport chi := by
      intro hx
      have hh := positionStartCutoff_tsupport Y c.r c.positive hx
      apply hp
      change |p.position 0 - Y| ≤ 4 * c.r ^ 3 ∧ |p.velocity 0| ≤ 4 * c.r
      constructor
      · apply abs_le.mpr
        constructor <;> linarith [hh.1, hh.2, pow_pos c.positive 3]
      · linarith [c.positive]
    rw [image_eq_zero_of_notMem_tsupport hnot, deriv_of_notMem_tsupport hnot]
    simp
end

section
open MeasureTheory HypoellipticAleksandrov
/-- The position-localized quadratic is smooth in the physical product coordinates. -/
theorem positionStartQuadratic_smooth (c : Clock) (eta : ℝ → ℝ)
    (heta : ContDiff ℝ (⊤ : ℕ∞) eta) :
    ContDiff ℝ (⊤ : ℕ∞)
      ((fun q : Point => eta (q.position 0) * visitQuadratic c (q.velocity 0)) ∘
        (KineticPoint.equivProd 1).symm) :=
  (heta.comp ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_snd.fst)).mul
    ((visitQuadratic_smooth c).comp
      ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_snd.snd))

/-- The actual position test satisfies the Green identity, with no analytic bridge premise. -/
theorem positionStartQuadratic_active_identity
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (Y T : ℝ)
    (hc : |c.vbar| = 2 * c.r)
    (e : FiniteUnionPole (visitActiveUnion c J) (T : WithTop ℝ)) :
    let f := fun q : Point => positionStartCutoff Y c.r c.positive (q.position 0) *
      visitQuadratic c (q.velocity 0)
    f e.1 = (∫ p, f p ∂finiteUnionExit hH hLE hlam hLam A (visitActiveUnion c J) T e) -
      ∫ p, forwardScalarOperator A.a f p
        ∂finiteUnionGreen hH hLE hlam hLam A (visitActiveUnion c J) T e := by
  apply visitUnion_identity_bounded_smooth hH hLE hlam hLam A (visitActiveUnion c J) T e
    (fun q => positionStartCutoff Y c.r c.positive (q.position 0) *
      visitQuadratic c (q.velocity 0))
  · exact positionStartQuadratic_smooth c _
      (positionStartCutoff_properties Y c.r c.positive).1
  · obtain ⟨C, hC, hb⟩ := positionStartQuadratic_operator_bound hlam hLam
    refine ⟨max (9 * c.r ^ 2 / 16) C, ?_⟩
    intro p hp
    have hv := ((visitActiveUnion_carrier c J).le hp).1
    have hchi := (positionStartCutoff_properties Y c.r c.positive).2 (p.position 0)
    have hquad := visitQuadratic_nonneg c (subset_closure hv)
    constructor
    · rw [abs_mul, abs_of_nonneg hchi.1, abs_of_nonneg hquad]
      exact ((mul_le_mul_of_nonneg_right hchi.2 hquad).trans
        (by simpa only [one_mul] using visitQuadratic_le c (p.velocity 0))).trans
          (le_max_left _ _)
    · apply (hb A c Y p hc hv).trans
      by_cases hbox : (p.position 0, p.velocity 0) ∈ box 4 c.r Y
      · rw [indicator_of_mem hbox, mul_one]
        exact le_max_right _ _
      · rw [indicator_of_notMem hbox, mul_zero]
        exact hC.le.trans (le_max_right _ _)

/-- Closed active support bounds the localized test by the exact quadratic maximum. -/
theorem positionStartQuadratic_integrable (c : Clock) (Y : ℝ)
    (mu : Measure Point) [IsFiniteMeasure mu]
    (hmu : ∀ᵐ p ∂mu, p.velocity 0 ∈ closure c.active) :
    Integrable (fun p => positionStartCutoff Y c.r c.positive (p.position 0) *
      visitQuadratic c (p.velocity 0)) mu := by
  have hx := (continuous_apply (0 : Fin 1)).comp continuous_position
  have hv := (continuous_apply (0 : Fin 1)).comp continuous_velocity
  have hc := ((positionStartCutoff_properties Y c.r c.positive).1.continuous.comp hx).mul
    ((visitQuadratic_smooth c).continuous.comp hv)
  apply Integrable.mono' (integrable_const (9 * c.r ^ 2 / 16))
    hc.measurable.aestronglyMeasurable
  filter_upwards [hmu] with p hp
  change ‖positionStartCutoff Y c.r c.positive (p.position 0) *
    visitQuadratic c (p.velocity 0)‖ ≤ 9 * c.r ^ 2 / 16
  rw [norm_eq_abs, abs_mul,
    abs_of_nonneg ((positionStartCutoff_properties Y c.r c.positive).2 _).1,
    abs_of_nonneg (visitQuadratic_nonneg c hp)]
  exact (mul_le_mul_of_nonneg_right
    ((positionStartCutoff_properties Y c.r c.positive).2 _).2
    (visitQuadratic_nonneg c hp)).trans (by
      simpa only [one_mul] using visitQuadratic_le c (p.velocity 0))

/-- The exact spatially localized operator is continuous. -/
theorem positionStartQuadratic_operator_continuous {lam Lam : ℝ}
    (A : SmoothAutonomous lam Lam) (c : Clock) (Y : ℝ) :
    Continuous (fun p : Point => forwardScalarOperator A.a
      (fun q => positionStartCutoff Y c.r c.positive (q.position 0) *
        visitQuadratic c (q.velocity 0)) p) := by
  let eta := positionStartCutoff Y c.r c.positive
  have he := (positionStartCutoff_properties Y c.r c.positive).1
  have hx := (continuous_apply (0 : Fin 1)).comp continuous_position
  have hv := (continuous_apply (0 : Fin 1)).comp continuous_velocity
  have hh := funext (positionStartQuadratic_operator c eta he A.a)
  rw [hh]
  exact ((hv.mul ((he.continuous_deriv (by norm_num)).comp hx)).mul
    ((visitQuadratic_smooth c).continuous.comp hv)).sub
      ((continuous_const.mul (visitCoefficient_continuous A)).mul (he.continuous.comp hx))

/-- Finite active occupation makes the exact position-localized operator integrable. -/
theorem positionStartQuadratic_operator_integrable {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
    (c : Clock) (Y : ℝ) (hc : |c.vbar| = 2 * c.r)
    (mu : Measure Point) [IsFiniteMeasure mu]
    (hmu : ∀ᵐ p ∂mu, p.velocity 0 ∈ c.active) :
    Integrable (fun p => forwardScalarOperator A.a
      (fun q => positionStartCutoff Y c.r c.positive (q.position 0) *
        visitQuadratic c (q.velocity 0)) p) mu := by
  obtain ⟨C, hC, hb⟩ := positionStartQuadratic_operator_bound hlam hLam
  apply Integrable.mono' (integrable_const C)
    (positionStartQuadratic_operator_continuous A c Y).measurable.aestronglyMeasurable
  filter_upwards [hmu] with p hp
  rw [norm_eq_abs]
  apply (hb A c Y p hc hp).trans
  by_cases hbox : (p.position 0, p.velocity 0) ∈ box 4 c.r Y
  · rw [indicator_of_mem hbox, mul_one]
  · rw [indicator_of_notMem hbox, mul_zero]
    exact hC.le
end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
