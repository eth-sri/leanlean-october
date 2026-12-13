module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionMollificationLineWeak
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.UniversalBarrier
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitMassCoefficientIntegral
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripIntervalBoundary
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

variable (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)

section
open Set BarrierRegularization
/-- The source's selected witness and its modulus are chosen before any coefficient field.
Thus both constants and the witness have only the source parameter dependencies. -/
theorem exists_bellman_barrier_with_modulus (alpha : ℝ)
    (ha : bellmanAdjointExponent (Lam / lam)
      (by apply (le_div_iff₀ hlam).2; simpa only [one_mul] using hLam) - 2 < alpha)
    (ha1 : alpha < 1) :
    ∃ phi : (ℝ × ℝ) → ℝ, ∃ c C : ℝ,
      IsBellmanHomogeneous alpha phi ∧ 0 < c ∧ 0 ≤ C ∧
      (∀ q ∈ bellmanPuncturedSet, ∀ b ∈ Icc lam Lam,
        c * bellmanGauge q ^ (alpha - 2) ≤ bellmanOperator b phi q) ∧
      ∀ z w : ℝ × ℝ,
        |bellmanOriginExtension phi z - bellmanOriginExtension phi w| ≤
          C * (|z.1 - w.1| ^ (alpha / 3) + |z.2 - w.2| ^ alpha) := by
  obtain ⟨hlo, _, hb⟩ := exists_bellman_barrier lam Lam hlam hLam
  obtain ⟨phi, c, hhom, hc, hbound⟩ := hb alpha ha ha1
  have ha0 := lt_of_le_of_lt (sub_nonneg.mpr hlo) ha
  obtain ⟨C, hC, hmod⟩ := barrier_coordinate_modulus hhom ha0 ha1
  exact ⟨phi, c, C, hhom, hc, hC, hbound, hmod⟩
end

section
variable (ratio : {r : ℝ // 1 ≤ r})
include ratio

/-- The source threshold is one plus the characterized homogeneous adjoint exponent. -/
def criticalP : ℝ :=
  1 + bellmanAdjointExponent ratio.1 ratio.2

/-- The source threshold lies in the half-open interval from three to four. -/
theorem criticalP_bounds :
    3 ≤ criticalP ratio ∧ criticalP ratio < 4 := by
  obtain ⟨hl, hu⟩ := bellmanAdjointExponent_range ratio.1 ratio.2
  unfold criticalP
  constructor <;> linarith only [hl, hu]

end

section
open HypoellipticAleksandrov MeasureTheory
/-- The homogeneous Bellman barrier has a uniform endpoint bound under the velocity restriction.
The constant precedes the coefficient field, pole, terminal time and position shift. -/
theorem deterministic_barrier_endpoint_uniform
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    {alpha : ℝ} {phi : Z → ℝ} (h : IsBellmanHomogeneous alpha phi)
    (ha : 0 < alpha) (ha1 : alpha < 1) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (z : Z) (T : NNReal) (Y : ℝ),
      |z.2| ≤ M * Real.sqrt (T : ℝ) →
      let E := fullSpaceEvolution hH hLE hlam hLam A
      Integrable (fun w : Z => bellmanOriginExtension phi (w.1 - Y, w.2) -
        bellmanOriginExtension phi (z.1 - Y, z.2)) (kernelXV E T z) ∧
      (∫ w, |bellmanOriginExtension phi (w.1 - Y, w.2) -
        bellmanOriginExtension phi (z.1 - Y, z.2)| ∂kernelXV E T z) ≤
        C * (T : ℝ) ^ (alpha / 2) := by
  obtain ⟨B, hB, hb⟩ := BarrierRegularization.barrier_coordinate_modulus h ha ha1
  exact deterministic_barrier_endpoint_uniform_of_modulus hH hLE hlam hLam
    alpha B M ha.le ha1.le hB _ (h.origin_extension_continuous ha) hb
end

/-- Choose the barrier degree before any coefficient, cylinder, or solution data. -/
theorem exists_autonomous_exponents (p : ℝ)
    (hp : criticalP ⟨Lam / lam, (le_div_iff₀ hlam).2
      (by simpa only [one_mul] using hLam)⟩ < p) :
    ∃ alpha : ℝ,
      bellmanAdjointExponent (Lam / lam) ((le_div_iff₀ hlam).2
        (by simpa only [one_mul] using hLam)) - 2 < alpha ∧
      alpha < 1 ∧ alpha < p - 3 ∧
      1 < p / (p - 1) ∧ p / (p - 1) < (4 - (1 - alpha)) / (3 - (1 - alpha)) := by
  let ratio : {r : ℝ // 1 ≤ r} :=
    ⟨Lam / lam, (le_div_iff₀ hlam).2 (by simpa only [one_mul] using hLam)⟩
  have hb := bellmanAdjointExponent_range ratio.1 ratio.2
  have hp' : 1 + bellmanAdjointExponent ratio.1 ratio.2 < p := hp
  have hinterval : bellmanAdjointExponent ratio.1 ratio.2 - 2 < min 1 (p - 3) :=
    lt_min (by linarith only [hb.2]) (by linarith only [hp'])
  obtain ⟨alpha, ha, hupper⟩ := exists_between hinterval
  have ha1 := (lt_min_iff.mp hupper).1
  have hap := (lt_min_iff.mp hupper).2
  have hapos : 0 < alpha := by linarith only [hb.1, ha]
  have hpm : 0 < p - 1 := by linarith only [hb.1, hp']
  have hden : 0 < 3 - (1 - alpha) := by linarith only [hapos]
  refine ⟨alpha, ha, ha1, hap, ?_, ?_⟩
  · exact (one_lt_div hpm).2 (by linarith)
  · apply (div_lt_div_iff₀ hpm hden).2
    nlinarith only [hap]

section
open Set MeasureTheory
/-- The source's improved density assertion for the canonical strip Green measure. -/
def BelowFourDensityStatement : Prop :=
  ∀ (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) (alpha q : ℝ),
    (bellmanAdjointExponent (Lam / lam) ((le_div_iff₀ hlam).2
      (by simpa only [one_mul] using hLam)) - 2 < alpha ∧ alpha < 1) →
    (1 < q ∧ q < (4 - (1 - alpha)) / (3 - (1 - alpha))) →
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam)
      (Z₀ : Point) (R : ℝ) (hR : 0 < R) (P : Point)
      (hP : P ∈ forwardCylinder Z₀ R hR),
      ∃ G : Point → ℝ, Measurable G ∧ (∀ z, 0 ≤ G z) ∧
        (stripGreen hH hLE hlam hLam A (capacityCylinderInterval Z₀ R hR)
          (Z₀.time + R ^ 2) (capacityCylinderPole Z₀ P R hR hP)).restrict
            (forwardCylinder Z₀ R hR) =
          (volume.restrict (forwardCylinder Z₀ R hR)).withDensity
            (fun z => ENNReal.ofReal (G z)) ∧
        MemLp G (ENNReal.ofReal q) (volume.restrict (forwardCylinder Z₀ R hR)) ∧
        (eLpNorm G (ENNReal.ofReal q)
          (volume.restrict (forwardCylinder Z₀ R hR))).toReal ≤ C * R ^ (6 / q - 4)

/-- The observation strip with the source's lower and upper time endpoints. -/
def densityObservationStrip (Z₀ : Point) (R : ℝ) (hR : 0 < R) : Set Point :=
  {z | Z₀.time < z.time ∧ z.time < Z₀.time + R ^ 2 ∧
    z.velocity 0 ∈ (capacityCylinderInterval Z₀ R hR).carrier}

/-- The improved band estimate for arbitrary starting velocities after first arrival. -/
def BelowFourBandStatement : Prop :=
  ∀ (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) (alpha q : ℝ),
    (bellmanAdjointExponent (Lam / lam) ((le_div_iff₀ hlam).2
      (by simpa only [one_mul] using hLam)) - 2 < alpha ∧ alpha < 1) →
    (1 < q ∧ q < 3 / 2) →
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock)
      (Z₀ : Point) (R : ℝ) (hR : 0 < R) (P : Point)
      (hP : P ∈ forwardCylinder Z₀ R hR),
      |c.vbar| = 2 * c.r → c.r ≤ 6 * R →
      ∃ G : Point → ℝ, Measurable G ∧ (∀ z, 0 ≤ G z) ∧
        (stripGreen hH hLE hlam hLam A (capacityCylinderInterval Z₀ R hR)
          (Z₀.time + R ^ 2) (capacityCylinderPole Z₀ P R hR hP)).restrict
            {z | z.velocity 0 ∈ c.core} =
          (volume.restrict (densityObservationStrip Z₀ R hR)).withDensity
            (fun z => ENNReal.ofReal (G z)) ∧
        MemLp G (ENNReal.ofReal q)
          (volume.restrict (densityObservationStrip Z₀ R hR)) ∧
        (eLpNorm G (ENNReal.ofReal q)
          (volume.restrict (densityObservationStrip Z₀ R hR))).toReal ≤
          (C * R ^ (6 - 4 * q) *
            (c.r / R) ^ (4 - 3 * q + (1 - alpha) * (q - 1))) ^ (1 / q)
end

section
open Set MeasureTheory Filter HypoellipticAleksandrov
open scoped ENNReal
/-- Kinetic volume is sigma finite through its literal product-coordinate equivalence. -/
theorem density_volume_sigmaFinite : SigmaFinite (volume : Measure Point) := by
  exact (KineticPoint.homeomorphProd 1).symm.measurableEmbedding.sigmaFinite_map

/-- A finite dominated measure inherits a nonnegative measurable density and its Lp norm. -/
theorem density_of_le_withDensity {X : Type*} [MeasurableSpace X]
    (m ν : Measure X) [SigmaFinite m] [IsFiniteMeasure ν]
    (f : X → ℝ) (_hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (p : ℝ≥0∞) (hfp : MemLp f p m)
    (hle : ν ≤ m.withDensity (fun x => ENNReal.ofReal (f x))) :
    ∃ g : X → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x) ∧
      ν = m.withDensity (fun x => ENNReal.ofReal (g x)) ∧
      MemLp g p m ∧ eLpNorm g p m ≤ eLpNorm f p m := by
  have hac := hle.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  let g := fun x => (ν.rnDeriv m x).toReal
  have hgm := (Measure.measurable_rnDeriv ν m).ennreal_toReal
  have hrle : ∀ᵐ x ∂m, ν.rnDeriv m x ≤ ENNReal.ofReal (f x) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀
      (Measure.measurable_rnDeriv ν m).aemeasurable
    intro E hE _
    have h := Measure.le_iff.1 hle E hE
    rw [← Measure.withDensity_rnDeriv_eq ν m hac, withDensity_apply _ hE,
      withDensity_apply _ hE] at h
    exact h
  have hgf : ∀ᵐ x ∂m, ‖g x‖ ≤ ‖f x‖ := by
    filter_upwards [hrle] with x hx
    simp only [Real.norm_eq_abs, abs_of_nonneg (hf0 x),
      abs_of_nonneg (show 0 ≤ g x from ENNReal.toReal_nonneg)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq
      (ENNReal.toReal_ofReal (hf0 x))
  have hgn := eLpNorm_mono_ae (p := p) hgm.aestronglyMeasurable hgf
  refine ⟨g, hgm, fun _ => ENNReal.toReal_nonneg, ?_,
    hgn.trans_lt hfp, hgn⟩
  rw [← Measure.withDensity_rnDeriv_eq ν m hac]
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_lt_top ν m] with x hx
  exact (ENNReal.ofReal_toReal hx.ne).symm

/-- A restricted dominated measure inherits the local norm of the dominating density. -/
theorem density_restrict_of_le_withDensity {X : Type*} [MeasurableSpace X]
    (m ν : Measure X) [SigmaFinite m] [IsFiniteMeasure ν]
    (D Q : Set X) (hD : MeasurableSet D) (hQ : MeasurableSet Q)
    (f : X → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (p : ℝ≥0∞) (hfp : MemLp f p (m.restrict D))
    (hle : ν ≤ (m.restrict D).withDensity (fun x => ENNReal.ofReal (f x))) :
    ∃ g : X → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x) ∧
      ν.restrict Q = (m.restrict Q).withDensity (fun x => ENNReal.ofReal (g x)) ∧
      MemLp g p (m.restrict Q) ∧
      eLpNorm g p (m.restrict Q) ≤ eLpNorm f p (m.restrict D) := by
  let F := D.indicator f
  have hFm := hf.indicator hD
  have hF0 : ∀ x, 0 ≤ F x := fun x => indicator_nonneg (fun _ _ => hf0 _) x
  have hFp := (memLp_indicator_iff_restrict hD).2 hfp
  have hd : m.withDensity (fun x => ENNReal.ofReal (F x)) =
      (m.restrict D).withDensity (fun x => ENNReal.ofReal (f x)) := by
    rw [← withDensity_indicator hD]
    congr 1
    ext x
    by_cases hx : x ∈ D <;> simp [F, hx]
  obtain ⟨g, hgm, hg0, hgd, hgp, hgn⟩ :=
    density_of_le_withDensity m ν F hFm hF0 p hFp (hd.symm ▸ hle)
  refine ⟨g, hgm, hg0, ?_, hgp.restrict Q, ?_⟩
  · rw [hgd, restrict_withDensity hQ]
  · exact (eLpNorm_restrict_le g p m Q).trans
      (hgn.trans_eq (eLpNorm_indicator_eq_eLpNorm_restrict hD))

/-- Every forward cylinder lies inside its literal observation strip. -/
theorem cylinder_subset_density_strip (Z₀ : Point) (R : ℝ) (hR : 0 < R) :
    forwardCylinder Z₀ R hR ⊆
      {z | Z₀.time < z.time ∧ z.time < Z₀.time + R ^ 2 ∧
        z.velocity 0 ∈ (capacityCylinderInterval Z₀ R hR).carrier} := by
  intro z hz
  exact ⟨hz.1, hz.2.1, (capacityCylinderPole Z₀ z R hR hz).2.2⟩
end

section
open Set
section
variable (R : ℝ)
include R

/-- The source geometric centre magnitudes, 8R(7/8)^j. -/
def geometricCoreScale (j : ℕ) : ℝ := 8 * R * (7 / 8 : ℝ) ^ j

/-- Every source centre magnitude is positive. -/
theorem geometricCoreScale_pos (hR : 0 < R) (j : ℕ) :
    0 < geometricCoreScale R j := by unfold geometricCoreScale; positivity

/-- The source positive and negative clock data have radius half the centre magnitude. -/
def geometricCoreClock (hR : 0 < R) (j : ℕ) (positive : Bool) : Clock where
  vbar := if positive then geometricCoreScale R j else -geometricCoreScale R j
  r := geometricCoreScale R j / 2
  nonzero := by split <;> have h := geometricCoreScale_pos R hR j <;> linarith
  positive := by have h := geometricCoreScale_pos R hR j; positivity
  radius := by
    have h := geometricCoreScale_pos R hR j
    split <;> simp only [abs_of_pos h, abs_neg] <;> linarith

/-- The source signed geometric clocks satisfy the band-centre relation. -/
theorem geometricCoreClock_center (hR : 0 < R) (j : ℕ) (s : Bool) :
    |(geometricCoreClock R hR j s).vbar| = 2 * (geometricCoreClock R hR j s).r := by
  have h := geometricCoreScale_pos R hR j
  cases s <;> simp only [geometricCoreClock, Bool.false_eq_true, ↓reduceIte,
    abs_neg, abs_of_pos h] <;> ring

/-- Every geometric band radius is at most 4R, hence within the allowed 6R. -/
theorem geometricCoreClock_radius (hR : 0 < R) (j : ℕ) (s : Bool) :
    (geometricCoreClock R hR j s).r ≤ 6 * R := by
  have hj : (7 / 8 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  change 8 * R * (7 / 8 : ℝ) ^ j / 2 ≤ 6 * R
  nlinarith

end

section
variable (R v : ℝ) (hR : 0 < R)
include hR

/-- Geometric annuli cover every positive magnitude up to 9R, including endpoints. -/
theorem geometricCoreScale_covers (hv : 0 < v)
    (hupper : v ≤ 9 * R) :
    ∃ j : ℕ, geometricCoreScale R j * (7 / 8) ≤ v ∧
      v ≤ geometricCoreScale R j * (9 / 8) := by
  have hex : ∃ j : ℕ, geometricCoreScale R j * (7 / 8) ≤ v := by
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < v / (8 * R) by positivity)
      (show (7 / 8 : ℝ) < 1 by norm_num)
    refine ⟨j, ?_⟩
    have hj' : 8 * R * (7 / 8 : ℝ) ^ j < v :=
      by
      simpa only [mul_comm] using
        (lt_div_iff₀ (by positivity : 0 < 8 * R)).mp hj
    have hp := pow_nonneg (show (0 : ℝ) ≤ 7 / 8 by norm_num) j
    unfold geometricCoreScale
    nlinarith
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases hn : Nat.find hex with
  | zero => simp only [geometricCoreScale, pow_zero, mul_one]; linarith
  | succ j =>
    have hj : ¬geometricCoreScale R j * (7 / 8) ≤ v :=
      Nat.find_min hex (by omega)
    have hp := geometricCoreScale_pos R hR (j + 1)
    have he : geometricCoreScale R (j + 1) = geometricCoreScale R j * (7 / 8) := by
      simp only [geometricCoreScale, pow_succ]; ring
    rw [he]
    linarith

/-- The actual closed cores cover both signs of every nonzero velocity up to 9R. -/
theorem geometricCoreClock_covers (hv : v ≠ 0)
    (hupper : |v| ≤ 9 * R) :
    ∃ j : ℕ, ∃ s : Bool, v ∈ (geometricCoreClock R hR j s).core := by
  obtain ⟨j, hl, hu⟩ := geometricCoreScale_covers R |v| hR (abs_pos.mpr hv) hupper
  refine ⟨j, ?_⟩
  rcases lt_or_gt_of_ne hv with hneg | hpos
  · refine ⟨false, ?_⟩
    rw [abs_of_neg hneg] at hl hu
    change -geometricCoreScale R j - (geometricCoreScale R j / 2) / 4 ≤ v ∧
      v ≤ -geometricCoreScale R j + (geometricCoreScale R j / 2) / 4
    constructor <;> linarith
  · refine ⟨true, ?_⟩
    rw [abs_of_pos hpos] at hl hu
    change geometricCoreScale R j - (geometricCoreScale R j / 2) / 4 ≤ v ∧
      v ≤ geometricCoreScale R j + (geometricCoreScale R j / 2) / 4
    constructor <;> linarith

end

/-- The characterized Bellman degree forces exactly the positive geometric exponent. -/
theorem belowFour_exponent_range
    (alpha q : ℝ)
    (ha : bellmanAdjointExponent (Lam / lam) ((le_div_iff₀ hlam).2
      (by simpa only [one_mul] using hLam)) - 2 < alpha ∧ alpha < 1)
    (hq : 1 < q ∧ q < (4 - (1 - alpha)) / (3 - (1 - alpha))) :
    0 < alpha ∧ q < 3 / 2 ∧ 0 < 4 - 3 * q + (1 - alpha) * (q - 1) := by
  have hb := bellmanAdjointExponent_range (Lam / lam) ((le_div_iff₀ hlam).2
    (by simpa only [one_mul] using hLam))
  have ha0 : 0 < alpha := by linarith [hb.1, ha.1]
  have hd : 0 < 3 - (1 - alpha) := by linarith
  have hq' := (lt_div_iff₀ hd).mp hq.2
  refine ⟨ha0, ?_, ?_⟩ <;> nlinarith [ha.2]
end

section
open Set MeasureTheory Filter
open scoped ENNReal
section
variable {X : Type*}

/-- A finite absolutely continuous measure has a nonnegative measurable real density. -/
theorem density_of_absolutelyContinuous [MeasurableSpace X]
    (m ν : Measure X) [SigmaFinite m] [IsFiniteMeasure ν] (hac : ν ≪ m) :
    ∃ g : X → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x) ∧
      ν = m.withDensity (fun x => ENNReal.ofReal (g x)) := by
  let g := fun x => (ν.rnDeriv m x).toReal
  refine ⟨g,
    (Measure.measurable_rnDeriv ν m).ennreal_toReal,
    fun _ => ENNReal.toReal_nonneg, ?_⟩
  rw [← Measure.withDensity_rnDeriv_eq ν m hac]
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_lt_top ν m] with x hx
  exact (ENNReal.ofReal_toReal hx.ne).symm

/-- A local density dominates the same restriction of any global nonnegative density. -/
theorem density_local_norm_le [MeasurableSpace X]
    (m : Measure X) [SigmaFinite m] (g f : X → ℝ)
    (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (_hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (S : Set X) (hS : MeasurableSet S) (p : ℝ≥0∞)
    (hle : (m.withDensity (fun x => ENNReal.ofReal (g x))).restrict S ≤
      m.withDensity (fun x => ENNReal.ofReal (f x))) :
    eLpNorm g p (m.restrict S) ≤ eLpNorm f p m := by
  have hle' : (m.restrict S).withDensity (fun x => ENNReal.ofReal (g x)) ≤
      (m.restrict S).withDensity (fun x => ENNReal.ofReal (f x)) := by
    rw [← restrict_withDensity hS, ← restrict_withDensity hS]
    simpa only [Measure.restrict_restrict hS, inter_self] using
      Measure.restrict_mono_measure hle S
  have hgf : ∀ᵐ x ∂m.restrict S, ENNReal.ofReal (g x) ≤ ENNReal.ofReal (f x) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀
      hgm.ennreal_ofReal.aemeasurable.restrict
    intro E hE _
    have h := Measure.le_iff.1 hle' E hE
    rwa [withDensity_apply _ hE, withDensity_apply _ hE] at h
  have hn : ∀ᵐ x ∂m.restrict S, ‖g x‖ ≤ ‖f x‖ := by
    filter_upwards [hgf] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hg0 x), abs_of_nonneg (hf0 x)]
      using (ENNReal.ofReal_le_ofReal_iff (hf0 x)).mp hx
  exact (eLpNorm_mono_ae hgm.aestronglyMeasurable.restrict hn).trans
    (eLpNorm_restrict_le f p m S)

/-- A source real norm bound gives the equivalent bound for its q-power integral. -/
theorem density_power_integral_le [MeasurableSpace X]
    (m : Measure X) (f : X → ℝ) (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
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
theorem density_of_countable_cover {X ι : Type*} [MeasurableSpace X] [Countable ι]
    (m ν : Measure X) [SigmaFinite m] [IsFiniteMeasure ν]
    (S : ι → Set X) (hS : ∀ i, MeasurableSet (S i))
    (hcover : ν (⋃ i, S i)ᶜ = 0)
    (f : ι → X → ℝ) (hfm : ∀ i, Measurable (f i)) (hf0 : ∀ i x, 0 ≤ f i x)
    (q : ℝ) (hq : 0 < q)
    (hle : ∀ i, ν.restrict (S i) ≤ m.withDensity (fun x => ENNReal.ofReal (f i x))) :
    ∃ g : X → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x) ∧
      ν = m.withDensity (fun x => ENNReal.ofReal (g x)) ∧
      (∫⁻ x, ‖g x‖ₑ ^ q ∂m) ≤ ∑' i, ∫⁻ x, ‖f i x‖ₑ ^ q ∂m := by
  have hac : ν ≪ m := by
    intro E hE
    have hz : ∀ i, ν (E ∩ S i) = 0 := by
      intro i
      have hi := (hle i).absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
      have hi0 := hi hE
      simpa only [Measure.restrict_apply' (hS i)] using hi0
    have hu : ν (E ∩ ⋃ i, S i) = 0 := by
      rw [inter_iUnion]
      exact measure_iUnion_null hz
    apply measure_mono_null (t := (E ∩ ⋃ i, S i) ∪ (⋃ i, S i)ᶜ)
    · intro x hx
      by_cases hs : x ∈ ⋃ i, S i
      · exact Or.inl ⟨hx, hs⟩
      · exact Or.inr hs
    · exact measure_union_null hu hcover
  obtain ⟨g, hgm, hg0, hgd⟩ := density_of_absolutelyContinuous m ν hac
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
    simp only [hx, enorm_zero, ENNReal.zero_rpow_of_pos hq]
  refine ⟨g, hgm, hg0, hgd, ?_⟩
  have hint : ∫⁻ x, ‖g x‖ₑ ^ q ∂m = ∫⁻ x in ⋃ i, S i, ‖g x‖ₑ ^ q ∂m := by
    rw [← lintegral_add_compl _ (MeasurableSet.iUnion hS), hpout, add_zero]
  rw [hint]
  apply (lintegral_iUnion_le S _).trans
  apply ENNReal.tsum_le_tsum
  intro i
  have hn := density_local_norm_le m g (f i) hgm hg0 (hfm i) (hf0 i)
    (S i) (hS i) (ENNReal.ofReal q) (hgd ▸ hle i)
  have hgme := hgm.aestronglyMeasurable (μ := m.restrict (S i))
  have hfme := (hfm i).aestronglyMeasurable (μ := m)
  rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' hq,
    lintegral_rpow_enorm_eq_rpow_eLpNorm' hq]
  have he (u : X → ℝ) (μ : Measure X) (hu : AEStronglyMeasurable u μ) :
      eLpNorm u (ENNReal.ofReal q) μ = eLpNorm' u q μ := by
    rw [eLpNorm_eq_eLpNorm' (by positivity) ENNReal.ofReal_ne_top hu,
      ENNReal.toReal_ofReal hq.le]
  rw [he g _ hgme, he (f i) _ hfme] at hn
  exact ENNReal.rpow_le_rpow hn hq.le
end

section
open Set MeasureTheory
open scoped ENNReal
/-- The positive geometric power appearing in the source cover. -/
def geometricBandPower (delta : ℝ) (j : ℕ) : ℝ :=
  (4 * (7 / 8 : ℝ) ^ j) ^ delta

section
variable (delta : ℝ) (hd : 0 < delta)
include hd

/-- The geometric band powers are summable exactly in the positive-exponent regime. -/
theorem geometricBandPower_summable :
    Summable (geometricBandPower delta) := by
  have he (j : ℕ) : geometricBandPower delta j =
      (4 : ℝ) ^ delta * ((7 / 8 : ℝ) ^ delta) ^ j := by
    unfold geometricBandPower
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), mul_comm (j : ℝ) delta,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hefun := funext he
  rw [hefun]
  apply Summable.mul_left
  apply summable_geometric_of_lt_one
  · positivity
  · exact Real.rpow_lt_one (by norm_num) (by norm_num) hd

/-- The geometric band sum is strictly positive. -/
theorem geometricBandPower_tsum_pos :
    0 < ∑' j, geometricBandPower delta j := by
  exact (geometricBandPower_summable delta hd).tsum_pos
    (fun j => by unfold geometricBandPower; positivity) 0
    (by unfold geometricBandPower; positivity)

end

/-- Sum both velocity signs, retaining the source uniform power of R. -/
theorem geometricBandPower_sum (C R delta k : ℝ) (hC : 0 ≤ C) (hR : 0 < R)
    (hd : 0 < delta) :
    (∑' i : Bool × ℕ, ENNReal.ofReal (C * R ^ k * geometricBandPower delta i.2)) =
      ENNReal.ofReal (2 * C * (∑' j, geometricBandPower delta j) * R ^ k) := by
  have hs := (geometricBandPower_summable delta hd).mul_left (C * R ^ k)
  have hn (j : ℕ) : 0 ≤ C * R ^ k * geometricBandPower delta j := by
    unfold geometricBandPower; positivity
  rw [ENNReal.tsum_prod']
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_bool, two_nsmul]
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hs, ← ENNReal.ofReal_add (tsum_nonneg hn)
    (tsum_nonneg hn), tsum_mul_left]
  congr 1
  ring

/-- A finite q-power integral bound yields the source real Lq norm bound. -/
theorem density_norm_of_power_bound {X : Type*} [MeasurableSpace X]
    (m : Measure X) (g : X → ℝ) (hgm : Measurable g)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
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

/-- Taking the q-th root gives exactly the homogeneous source power 6/q-4. -/
theorem geometricBandPower_root (C R delta q : ℝ) (hC : 0 ≤ C) (hR : 0 < R)
    (hd : 0 < delta) (hq : 0 < q) :
    (2 * C * (∑' j, geometricBandPower delta j) * R ^ (6 - 4 * q)) ^ (1 / q) =
      (2 * C * (∑' j, geometricBandPower delta j)) ^ (1 / q) * R ^ (6 / q - 4) := by
  have hs := (geometricBandPower_tsum_pos delta hd).le
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR.le]
  congr 2
  field_simp
end

/-- The sixth-fifths power of the core estimate has a summable positive scale power. -/
theorem preliminary_core_power_le (C R r : ℝ) (hC : 0 < C) (hR : 0 < R)
    (hr : 0 < r) (hrR : r ≤ 6 * R) :
    (C * r * (1 + R / r) ^ (5 / 6 : ℝ)) ^ (6 / 5 : ℝ) ≤
      7 * C ^ (6 / 5 : ℝ) * R ^ (6 / 5 : ℝ) * (r / R) ^ (1 / 5 : ℝ) := by
  have hnon : 0 ≤ 1 + R / r := by positivity
  have he : (C * r * (1 + R / r) ^ (5 / 6 : ℝ)) ^ (6 / 5 : ℝ) =
      C ^ (6 / 5 : ℝ) * (r ^ (1 / 5 : ℝ) * (r + R)) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hC.le hr.le, ← Real.rpow_mul hnon]
    norm_num
    have hx : r ^ (6 / 5 : ℝ) = r ^ (1 / 5 : ℝ) * r := by
      calc
        _ = r ^ ((1 / 5 : ℝ) + 1) := by norm_num
        _ = _ := by rw [Real.rpow_add hr, Real.rpow_one]
    rw [hx]
    field_simp
  have he' : 7 * C ^ (6 / 5 : ℝ) * R ^ (6 / 5 : ℝ) *
      (r / R) ^ (1 / 5 : ℝ) =
      C ^ (6 / 5 : ℝ) * r ^ (1 / 5 : ℝ) * (7 * R) := by
    rw [Real.div_rpow hr.le hR.le]
    have hx : R ^ (6 / 5 : ℝ) = R ^ (1 / 5 : ℝ) * R := by
      calc
        _ = R ^ ((1 / 5 : ℝ) + 1) := by norm_num
        _ = _ := by rw [Real.rpow_add hR, Real.rpow_one]
    rw [hx]
    field_simp
  rw [he, he']
  have hp : 0 ≤ C ^ (6 / 5 : ℝ) * r ^ (1 / 5 : ℝ) := by positivity
  have hh : r + R ≤ 7 * R := by linarith only [hrR]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh hp

/-- A real norm bound also bounds its positive power integral. -/
theorem preliminary_density_power_le {X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) (f : X → ℝ) (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (hf : MeasureTheory.MemLp f (ENNReal.ofReal q) m)
    (hn : (MeasureTheory.eLpNorm f (ENNReal.ofReal q) m).toReal ≤ K) :
    (∫⁻ x, ‖f x‖ₑ ^ q ∂m) ≤ ENNReal.ofReal (K ^ q) := by
  apply density_power_integral_le m f q (K ^ q) hq (by positivity) hf
  rwa [← Real.rpow_mul hK, mul_one_div_cancel hq.ne', Real.rpow_one]

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
