module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.CoreDensity
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.CoreDensityArithmetic
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitTimeCalculus
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EnlargedVisits
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripRestart
public import Mathlib.Probability.Kernel.RadonNikodym
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ReturnIterationCalculus
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EarlyExit
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionStartIntegrals
import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonMaximum
import Mathlib.Tactic
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open Real
open MeasureTheory Set

section
open HypoellipticAleksandrov
open scoped ENNReal
/-- The preliminary sixth-fifths density in cylinders near zero velocity. -/
theorem preliminary_near_density_of_entrance (hentrance : EntranceStatement)
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam)
      (Z₀ : Point) (R : ℝ) (hR : 0 < R) (P : Point)
      (hP : P ∈ forwardCylinder Z₀ R hR),
      |Z₀.velocity 0| ≤ 8 * R →
      enlargedDensityBound
        ((stripGreen hH hLE hlam hLam A (capacityCylinderInterval Z₀ R hR)
          (Z₀.time + R ^ 2) (capacityCylinderPole Z₀ P R hR hP)).restrict
            (forwardCylinder Z₀ R hR)) (forwardCylinder Z₀ R hR) (6 / 5) (C * R) := by
  obtain ⟨C, hC, hc⟩ := preliminary_core_density_of_entrance hentrance
    hH hLE lam Lam hlam hLam
  let total := ∑' j, geometricBandPower (1 / 5) j
  have ht : 0 < total := geometricBandPower_tsum_pos _ (by norm_num)
  let B := 7 * C ^ (6 / 5 : ℝ)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨(2 * B * total) ^ (5 / 6 : ℝ), by positivity, ?_⟩
  intro A Z₀ R hR P hP hnear
  let Q := forwardCylinder Z₀ R hR
  let D := densityObservationStrip Z₀ R hR
  let ν := stripGreen hH hLE hlam hLam A (capacityCylinderInterval Z₀ R hR)
    (Z₀.time + R ^ 2) (capacityCylinderPole Z₀ P R hR hP)
  let S : Bool × ℕ → Set Point := fun i =>
    {z | z.velocity 0 ∈ (geometricCoreClock R hR i.2 i.1).core}
  have hS (i : Bool × ℕ) : MeasurableSet (S i) :=
    (isClosed_Icc.preimage ((continuous_apply 0).comp continuous_velocity)).measurableSet
  have hQ : MeasurableSet Q := (isOpen_forwardCylinder Z₀ R hR).measurableSet
  have hQD : Q ⊆ D := cylinder_subset_density_strip Z₀ R hR
  have hlocal (i : Bool × ℕ) : ∃ f : Point → ℝ, Measurable f ∧ (∀ z, 0 ≤ f z) ∧
      (ν.restrict Q).restrict (S i) =
        (volume.restrict Q).withDensity (fun z => ENNReal.ofReal (f z)) ∧
      MemLp f (ENNReal.ofReal (6 / 5)) (volume.restrict Q) ∧
      (∫⁻ z, ‖f z‖ₑ ^ (6 / 5 : ℝ) ∂volume.restrict Q) ≤
        ENNReal.ofReal (B * R ^ (6 / 5 : ℝ) * geometricBandPower (1 / 5) i.2) := by
    classical
    by_cases hm : (Q ∩ S i).Nonempty
    · obtain ⟨z, hzQ, hzS⟩ := hm
      have hmeet : ((geometricCoreClock R hR i.2 i.1).core ∩
          (capacityCylinderInterval Z₀ R hR).carrier).Nonempty :=
        ⟨z.velocity 0, hzS, (capacityCylinderPole Z₀ z R hR hzQ).2.2⟩
      obtain ⟨f, ⟨hfm, hf0, hfd⟩, hfp, hfn⟩ := hc A
        (geometricCoreClock R hR i.2 i.1) Z₀ R hR P hP hmeet
      have heq : (ν.restrict Q).restrict (S i) =
          (volume.restrict Q).withDensity (fun z => ENNReal.ofReal (f z)) := by
        rw [Measure.restrict_comm (hS i), hfd, restrict_withDensity hQ,
          Measure.restrict_restrict hQ, inter_eq_left.mpr hQD]
      have hfpQ := hfp.mono_measure (Measure.restrict_mono_set volume hQD)
      have hfnQ := (ENNReal.toReal_mono hfp.ne
        (eLpNorm_mono_measure f (Measure.restrict_mono_set volume hQD))).trans hfn
      refine ⟨f, hfm, hf0, heq, hfpQ, ?_⟩
      have hi := preliminary_density_power_le (volume.restrict Q) f (6 / 5)
        (C * (geometricCoreClock R hR i.2 i.1).r *
          (1 + R / (geometricCoreClock R hR i.2 i.1).r) ^ (5 / 6 : ℝ))
        (by norm_num) (by
          have hr := (geometricCoreClock R hR i.2 i.1).positive
          positivity) hfpQ hfnQ
      have hb := preliminary_core_power_le C R (geometricCoreClock R hR i.2 i.1).r
        hC hR (geometricCoreClock R hR i.2 i.1).positive
        (geometricCoreClock_radius R hR i.2 i.1)
      have hr : (geometricCoreClock R hR i.2 i.1).r / R =
          4 * (7 / 8 : ℝ) ^ i.2 := by
        dsimp [geometricCoreClock, geometricCoreScale]
        field_simp [ne_of_gt hR]
        ring
      rw [hr] at hb
      exact hi.trans (ENNReal.ofReal_le_ofReal (by
        simpa only [B, geometricBandPower] using hb))
    · have he : Q ∩ S i = ∅ := not_nonempty_iff_eq_empty.mp hm
      refine ⟨0, measurable_const, fun _ => le_rfl, ?_, MemLp.zero, ?_⟩
      · rw [Measure.restrict_restrict (hS i), inter_comm, he, Measure.restrict_empty]
        simp only [Pi.zero_apply, ENNReal.ofReal_zero]
        change 0 = (volume.restrict Q).withDensity 0
        exact withDensity_zero.symm
      · simp only [Pi.zero_apply, enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num :
          (0 : ℝ) < 6 / 5), lintegral_zero, zero_le]
  choose f hfm hf0 hfd hfp hfi using hlocal
  have hcover : (ν.restrict Q) (⋃ i, S i)ᶜ = 0 := by
    rw [Measure.restrict_apply (MeasurableSet.iUnion hS).compl]
    apply measure_mono_null (t := {z | z.velocity 0 = 0})
    · intro z hz
      by_contra hv
      have hvQ := (capacityCylinderPole Z₀ z R hR hz.2).2.2
      have hab : |z.velocity 0| ≤ 9 * R := by
        have h := abs_le.mp hnear
        change Z₀.velocity 0 - R < z.velocity 0 ∧
          z.velocity 0 < Z₀.velocity 0 + R at hvQ
        apply abs_le.mpr
        constructor <;> linarith [h.1, h.2, hvQ.1, hvQ.2]
      obtain ⟨j, s, hs⟩ := geometricCoreClock_covers R (z.velocity 0) hR hv hab
      exact hz.1 (mem_iUnion.mpr ⟨(s, j), hs⟩)
    · exact cylinder_strip_velocity_slice_zero hH hLE hlam hLam A Z₀ P R hR hP 0
  have : IsFiniteMeasure ν := stripGreen_isFiniteMeasure hH hLE hlam hLam A
    (capacityCylinderInterval Z₀ R hR) (Z₀.time + R ^ 2)
    (capacityCylinderPole Z₀ P R hR hP)
  have := density_volume_sigmaFinite
  obtain ⟨g, hgm, hg0, hgd, hgi⟩ := density_of_countable_cover
    (volume.restrict Q) (ν.restrict Q) S hS hcover f hfm hf0 (6 / 5)
    (by norm_num) (fun i => (hfd i).le)
  have hi : (∫⁻ z, ‖g z‖ₑ ^ (6 / 5 : ℝ) ∂volume.restrict Q) ≤
      ENNReal.ofReal (2 * B * total * R ^ (6 / 5 : ℝ)) := by
    apply hgi.trans
    calc
      _ ≤ ∑' i : Bool × ℕ,
          ENNReal.ofReal (B * R ^ (6 / 5 : ℝ) * geometricBandPower (1 / 5) i.2) :=
        ENNReal.tsum_le_tsum hfi
      _ = _ := geometricBandPower_sum B R (1 / 5) (6 / 5) hB.le hR (by norm_num)
  obtain ⟨hgp, hgn⟩ := density_norm_of_power_bound (volume.restrict Q) g hgm
    (6 / 5) (2 * B * total * R ^ (6 / 5 : ℝ)) (by norm_num) (by positivity) hi
  refine ⟨g, ⟨hgm, hg0, hgd⟩, hgp, hgn.trans_eq ?_⟩
  rw [mul_rpow (by positivity) (by positivity), ← rpow_mul hR.le]
  norm_num
end

section
open HypoellipticAleksandrov ProbabilityTheory
open scoped Classical
section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)

/-- The two active all-time families use exactly the same canonical strip and physical poles. -/
theorem entrance_coreAllTimeGreen_eq (c : Clock) (nu : Measure Point) :
    coreAllTimeGreenMeasure hH hLE hlam hLam A c nu =
      enlargedActiveGreen hH hLE hlam hLam A c nu := by
  have hk : coreAllTimeGreenKernel hH hLE hlam hLam A c =
      enlargedActiveGreenKernel hH hLE hlam hLam A c := by
    apply Kernel.ext
    intro p
    change (if hp : p.velocity 0 ∈ c.active then
      stripGreen hH hLE hlam hLam A (visitActiveInterval c) ⊤ (coreAllTimePole c ⟨p, hp⟩)
      else 0) = (if hp : p.velocity 0 ∈ c.active then
      stripGreen hH hLE hlam hLam A c.activeInterval ⊤ (densityClockPole c p hp) else 0)
    split <;> rfl
  exact congrArg (fun K : Kernel Point Point => K ∘ₘ nu) hk

/-- The actual clipped cylinder entrance count retains closed-entrance velocity support. -/
theorem entrance_visitStartsQ_ae_closedEntrance (c : Clock) (Z0 : Point) (R : ℝ) (hR : 0 < R)
    (P : Point) (hP : P ∈ forwardCylinder Z0 R hR) :
    ∀ᵐ p ∂visitStartsQ hH hLE hlam hLam A c Z0 R hR P hP,
      p.velocity 0 ∈ closure c.entrance := by
  have hI : (visitEntranceInterval c).carrier = c.entrance := rfl
  have hS : MeasurableSet {p : Point | p.velocity 0 ∈ closure c.entrance} :=
    isClosed_closure.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable
  apply Measure.ae_sum_iff.mpr
  intro n
  cases n with
  | zero =>
    unfold visitEntrancePiece visitGamma visitInitial
    split
    · rename_i hi
      apply (ae_dirac_iff hS).mpr
      simpa only [hI] using hi
    · filter_upwards [ae_restrict_mem (measurableSet_visitBoundary Z0.time
        (Z0.time + R ^ 2) (visitEntranceInterval c) (capacityCylinderInterval Z0 R hR))]
        with p hp
      have hv := frontier_subset_closure hp.2.2.1
      simpa only [hI] using hv
  | succ n =>
    unfold visitEntrancePiece visitGamma
    filter_upwards [ae_restrict_mem (measurableSet_visitBoundary Z0.time
      (Z0.time + R ^ 2) (visitEntranceInterval c) (capacityCylinderInterval Z0 R hR))]
      with p hp
    have hv := frontier_subset_closure hp.2.2.1
    simpa only [hI] using hv

/-- The actual cylinder Green measure lies inside its literal observation strip. -/
theorem entrance_cylinderGreen_ae_observation (Z0 : Point) (R : ℝ) (hR : 0 < R)
    (P : Point) (hP : P ∈ forwardCylinder Z0 R hR) :
    ∀ᵐ p ∂stripGreen hH hLE hlam hLam A (capacityCylinderInterval Z0 R hR)
      (Z0.time + R ^ 2) (capacityCylinderPole Z0 P R hR hP),
      p ∈ densityObservationStrip Z0 R hR := by
  let H := capacityCylinderInterval Z0 R hR
  let ep := capacityCylinderPole Z0 P R hR hP
  let K := (stripEvolution hH hLE hlam hLam A H).2
  filter_upwards [reconstruction_green_ae_time_gt H K (Z0.time + R ^ 2) ep,
    stripGreenOfKernel_ae_mem_stripPast H K (Z0.time + R ^ 2) ep] with p hp hq
  exact ⟨hP.1.trans hp, hq.1, hq.2⟩
end

end

section
open ProbabilityTheory Filter
open scoped ENNReal
section
variable {X Y : Type*}

/-- The joint extended density of a finite kernel relative to a sigma-finite reference. -/
def positionKernelDensity [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (k : Kernel X Y) (m : Measure Y) [SigmaFinite m] : X → Y → ℝ≥0∞ :=
  fun x y => m.toFinite.rnDeriv m y * k.rnDeriv (Kernel.const X m.toFinite) x y

/-- This chosen kernel density is jointly measurable. -/
theorem measurable_positionKernelDensity
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (k : Kernel X Y) (m : Measure Y) [SigmaFinite m] :
    Measurable (fun p : X × Y => positionKernelDensity k m p.1 p.2) :=
  ((Measure.measurable_rnDeriv m.toFinite m).comp measurable_snd).mul
    (Kernel.measurable_rnDeriv k (Kernel.const X m.toFinite))

/-- Absolute continuity identifies the joint density with each actual kernel measure. -/
theorem withDensity_positionKernelDensity
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (k : Kernel X Y) [IsFiniteKernel k] (m : Measure Y) [SigmaFinite m]
    (x : X) (hx : k x ≪ m) :
    m.withDensity (positionKernelDensity k m x) = k x := by
  let eta := Kernel.const X m.toFinite
  have hxe : k x ≪ eta x := by
    simpa only [eta, Kernel.const_apply] using
      hx.trans (absolutelyContinuous_toFinite m)
  have hk := Kernel.withDensity_rnDeriv_eq (κ := k) (η := eta) hxe
  rw [Kernel.withDensity_apply _ (Kernel.measurable_rnDeriv k eta)] at hk
  change m.toFinite.withDensity (k.rnDeriv eta x) = k x at hk
  change m.withDensity (m.toFinite.rnDeriv m * k.rnDeriv eta x) = k x
  rw [withDensity_mul m (Measure.measurable_rnDeriv m.toFinite m)
    (Kernel.measurable_rnDeriv_right k eta x),
    Measure.withDensity_rnDeriv_eq m.toFinite m (toFinite_absolutelyContinuous m)]
  exact hk
end

end

section
open ProbabilityTheory Filter
open scoped ENNReal Classical
/-- The literal coordinate product makes physical spacetime second countable. -/
instance positionPoint_secondCountableTopology : SecondCountableTopology Point :=
  (KineticPoint.homeomorphProd 1).secondCountableTopology

/-- The active Green kernel agrees with the canonical Green at every valid starting velocity. -/
theorem enlargedActiveGreenKernel_apply
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active) :
    enlargedActiveGreenKernel hH hLE hlam hLam A c e =
      stripGreen hH hLE hlam hLam A c.activeInterval ⊤ (densityClockPole c e he) := by
  change (if hp : e.velocity 0 ∈ c.active then
    stripGreen hH hLE hlam hLam A c.activeInterval ⊤ (densityClockPole c e hp) else 0) = _
  rw [dite_eq_left he]

/-- Uniform quadratic mass makes the all-time physical active family a finite kernel. -/
instance enlargedActiveGreenKernel_isFiniteKernel
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) :
    IsFiniteKernel (enlargedActiveGreenKernel hH hLE hlam hLam A c) := by
  refine ⟨ENNReal.ofReal ((3 * c.r / 2) ^ 2 / (2 * lam)), ENNReal.ofReal_lt_top, ?_⟩
  intro e
  by_cases he : e.velocity 0 ∈ c.active
  · rw [enlargedActiveGreenKernel_apply hH hLE hlam hLam A c e he]
    apply (stripGreen_quadratic_mass hH hLE hlam hLam A c.activeInterval ⊤ _).trans
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_iff_of_pos_right (by linarith : 0 < 2 * lam)).2
    change (e.velocity 0 - (c.vbar - 3 * c.r / 4)) *
      (c.vbar + 3 * c.r / 4 - e.velocity 0) ≤ (3 * c.r / 2) ^ 2
    nlinarith only [sq_nonneg (e.velocity 0 - c.vbar), sq_nonneg c.r]
  · change (if hp : e.velocity 0 ∈ c.active then
      stripGreen hH hLE hlam hLam A c.activeInterval ⊤ (densityClockPole c e hp)
      else 0) univ ≤ _
    rw [dite_eq_right he]
    exact zero_le

/-- The pushforward predecessor supplies absolute continuity of every actual active pole. -/
theorem enlargedActiveGreenKernel_absolutelyContinuous (hpush : PushforwardStatement)
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) :
    enlargedActiveGreenKernel hH hLE hlam hLam A c e ≪ (volume : Measure Point) := by
  by_cases he : e.velocity 0 ∈ c.active
  · obtain ⟨C, _, hd⟩ := (hpush hH hLE lam Lam hlam hLam).2 (5 / 4) (by norm_num)
    obtain ⟨G, _, _, hG, _, _⟩ := hd A c e he
    rw [enlargedActiveGreenKernel_apply hH hLE hlam hLam A c e he, hG]
    exact (withDensity_absolutelyContinuous _ _).trans
      Measure.restrict_le_self.absolutelyContinuous
  · change (if hp : e.velocity 0 ∈ c.active then
      stripGreen hH hLE hlam hLam A c.activeInterval ⊤ (densityClockPole c e hp)
      else 0) ≪ volume
    rw [dite_eq_right he]
    intro B _
    rfl

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock)

/-- The actual joint extended density of the all-time active Green kernel. -/
def positionActiveDensity : Point → Point → ℝ≥0∞ := by
  letI := density_volume_sigmaFinite
  exact positionKernelDensity (enlargedActiveGreenKernel hH hLE hlam hLam A c) volume

/-- The active density is jointly measurable in the physical starting and observed points. -/
theorem measurable_positionActiveDensity :
    Measurable (fun p : Point × Point =>
      positionActiveDensity hH hLE hlam hLam A c p.1 p.2) := by
  have : SigmaFinite (volume : Measure Point) := density_volume_sigmaFinite
  exact measurable_positionKernelDensity
    (enlargedActiveGreenKernel hH hLE hlam hLam A c) (volume : Measure Point)

end

/-- The jointly measurable density represents the same canonical active kernel. -/
theorem withDensity_positionActiveDensity (hpush : PushforwardStatement)
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) :
    volume.withDensity (positionActiveDensity hH hLE hlam hLam A c e) =
      enlargedActiveGreenKernel hH hLE hlam hLam A c e := by
  have : SigmaFinite (volume : Measure Point) := density_volume_sigmaFinite
  exact withDensity_positionKernelDensity
    (enlargedActiveGreenKernel hH hLE hlam hLam A c) (volume : Measure Point) e
    (enlargedActiveGreenKernel_absolutelyContinuous hpush hH hLE hlam hLam A c e)
end

section
open ProbabilityTheory Filter
open scoped ENNReal
section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock) (nu : Measure Point)

/-- Integrating the canonical joint density against a physical starting measure. -/
def positionMixtureDensity : Point → ℝ≥0∞ :=
  fun z => ∫⁻ e, positionActiveDensity hH hLE hlam hLam A c e z ∂nu

/-- The actual density of a finite starting mixture is measurable. -/
theorem measurable_positionMixtureDensity [SFinite nu] :
    Measurable (positionMixtureDensity hH hLE hlam hLam A c nu) := by
  exact (measurable_positionActiveDensity hH hLE hlam hLam A c).lintegral_prod_left'

end

/-- Fubini identifies the actual Green mixture with its integrated joint density. -/
theorem withDensity_positionMixtureDensity (hpush : PushforwardStatement)
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (nu : Measure Point) [SFinite nu] :
    volume.withDensity (positionMixtureDensity hH hLE hlam hLam A c nu) =
      enlargedActiveGreen hH hLE hlam hLam A c nu := by
  have : SigmaFinite (volume : Measure Point) := density_volume_sigmaFinite
  ext B hB
  change (volume.withDensity (positionMixtureDensity hH hLE hlam hLam A c nu)) B =
    (nu.bind (enlargedActiveGreenKernel hH hLE hlam hLam A c)) B
  rw [withDensity_apply _ hB, Measure.bind_apply hB (Kernel.aemeasurable _)]
  unfold positionMixtureDensity
  rw [← lintegral_lintegral_swap (μ := nu) (ν := volume.restrict B)
    (f := positionActiveDensity hH hLE hlam hLam A c)
    (measurable_positionActiveDensity hH hLE hlam hLam A c).aemeasurable]
  apply lintegral_congr
  intro e
  rw [← withDensity_apply _ hB, withDensity_positionActiveDensity hpush hH hLE hlam hLam]

/-- A positive mixture inherits a uniform pole bound, with its total starting mass. -/
theorem positionPositiveNorm_mixture_le {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (nu : Measure X) [IsFiniteMeasure nu] (m : Measure Y) [SFinite m]
    (F : X → Y → ℝ≥0∞) (hF : Measurable (Function.uncurry F))
    (q : ℝ) (hq : 1 < q) (K : ℝ≥0∞)
    (hK : ∀ᵐ x ∂nu, positionPositiveNorm m q (F x) ≤ K) :
    positionPositiveNorm m q (fun y => ∫⁻ x, F x y ∂nu) ≤ nu univ * K := by
  have hpow : ∀ᵐ x ∂nu, (∫⁻ y, F x y ^ q ∂m) ≤ K ^ q := by
    filter_upwards [hK] with x hx
    have h := ENNReal.rpow_le_rpow hx (by linarith : 0 ≤ q)
    simpa only [positionPositiveNorm, ← ENNReal.rpow_mul,
      one_div_mul_cancel (by linarith : q ≠ 0), ENNReal.rpow_one] using h
  have hi : (∫⁻ y, (∫⁻ x, F x y ∂nu) ^ q ∂m) ≤ (nu univ * K) ^ q := by
    calc
      _ ≤ ∫⁻ y, (nu univ) ^ (q - 1) * (∫⁻ x, F x y ^ q ∂nu) ∂m := by
        apply lintegral_mono
        intro y
        exact position_integral_rpow_le nu _ (hF.comp (measurable_id.prodMk measurable_const))
          q hq
      _ = (nu univ) ^ (q - 1) * ∫⁻ x, ∫⁻ y, F x y ^ q ∂m ∂nu := by
        have hm : Measurable (fun y => ∫⁻ x, F x y ^ q ∂nu) :=
          (hF.pow_const q).lintegral_prod_left'
        rw [lintegral_const_mul _ hm]
        exact congrArg (fun t => nu univ ^ (q - 1) * t)
          (lintegral_lintegral_swap (μ := nu) (ν := m)
            (f := fun x y => F x y ^ q) (hF.pow_const q).aemeasurable).symm
      _ ≤ (nu univ) ^ (q - 1) * (nu univ * K ^ q) := by
        gcongr
        simpa only [lintegral_const, mul_comm] using lintegral_mono_ae hpow
      _ = (nu univ * K) ^ q := by
        rw [← mul_assoc, position_rpow_sub_one_mul _ q hq.le,
          ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ q)]
  unfold positionPositiveNorm
  apply (ENNReal.rpow_le_rpow hi (one_div_nonneg.mpr (by linarith))).trans_eq
  rw [← ENNReal.rpow_mul, mul_one_div_cancel (by linarith : q ≠ 0), ENNReal.rpow_one]
end

section
open Filter
open scoped ENNReal
/-- A chosen positive density has no greater norm than any nonnegative representative. -/
theorem positionPositiveNorm_of_density_le {X : Type*} [MeasurableSpace X]
    (m : Measure X) [SigmaFinite m] (F : X → ℝ≥0∞) (hF : Measurable F)
    (S E : Set X) (hS : MeasurableSet S) (G : X → ℝ)
    (hG : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hd : m.withDensity F = (m.restrict S).withDensity (fun x => ENNReal.ofReal (G x)))
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (hp : MemLp G (ENNReal.ofReal q) (m.restrict E))
    (hn : (eLpNorm G (ENNReal.ofReal q) (m.restrict E)).toReal ≤ K) :
    positionPositiveNorm (m.restrict E) q F ≤ ENNReal.ofReal K := by
  have heq : m.withDensity F =
      m.withDensity (S.indicator (fun x => ENNReal.ofReal (G x))) := by
    rwa [withDensity_indicator hS]
  have he := (withDensity_eq_iff_of_sigmaFinite hF.aemeasurable
    (hG.ennreal_ofReal.indicator hS).aemeasurable).mp heq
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
    unfold positionPositiveNorm
    apply ENNReal.rpow_le_rpow _ (one_div_nonneg.mpr hq.le)
    apply lintegral_mono_ae
    filter_upwards [hle] with x hx
    have he : ‖G x‖ₑ = ENNReal.ofReal (G x) := by
      simp only [enorm_eq_ofReal_abs, abs_of_nonneg (hG0 x)]
    rw [he]
    exact ENNReal.rpow_le_rpow hx hq.le
  exact hnorm.trans ((ENNReal.le_ofReal_iff_toReal_le hp.ne hK).2 hn)

/-- The canonical active density obeys precisely the source restarted tail estimate. -/
theorem positionActiveDensity_tail (hpush : PushforwardStatement)
    (htail : RestartTailStatement)
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (q : ℝ) (hq : 1 < q ∧ q < 3 / 2) :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ ∀ (A : SmoothAutonomous lam Lam)
      (c : Clock) (e : Point) (_he : e.velocity 0 ∈ c.active) (t : ℝ),
      0 ≤ t →
      positionPositiveNorm
        (volume.restrict {p | e.time + t ≤ p.time ∧ p.velocity 0 ∈ c.active}) q
        (positionActiveDensity hH hLE hlam hLam A c e) ≤
          ENNReal.ofReal (C * exp (-c₀ * t / c.r ^ 2) * c.r ^ (6 / q - 4)) := by
  have : SigmaFinite (volume : Measure Point) := density_volume_sigmaFinite
  obtain ⟨C, c₀, hC, hc, hd⟩ := htail hH hLE lam Lam hlam hLam q hq
  refine ⟨C, c₀, hC, hc, ?_⟩
  intro A c e he t ht
  obtain ⟨G, hG, hGt⟩ := hd A c e he
  have hdens := (withDensity_positionActiveDensity hpush hH hLE hlam hLam A c e).trans
    ((enlargedActiveGreenKernel_apply hH hLE hlam hLam A c e he).trans hG.2.2)
  apply positionPositiveNorm_of_density_le volume _
    ((measurable_positionActiveDensity hH hLE hlam hLam A c).comp
      (measurable_const.prodMk measurable_id)) (densityClockStrip c e) _
      (by
        exact (isOpen_lt continuous_const continuous_time).measurableSet.inter
          (isOpen_Ioo.measurableSet.preimage
            ((continuous_apply 0).comp continuous_velocity).measurable))
      G hG.1 hG.2.1 hdens q _ (by linarith [hq.1])
      (mul_nonneg (mul_nonneg hC.le (exp_pos _).le)
        (rpow_nonneg c.positive.le _))
      (hGt t ht).1 (hGt t ht).2
end

section
open scoped ENNReal
section
variable (c : Clock) (s x : ℝ)

/-- The two-index source cells form a pairwise disjoint grid. -/
theorem enlargedStartCell_pairwiseDisjoint :
    Pairwise (fun a b : ℕ × ℤ =>
      Disjoint (enlargedStartCell c s x a.1 a.2) (enlargedStartCell c s x b.1 b.2)) := by
  intro a b hab
  apply disjoint_left.mpr
  intro p ha hb
  by_cases ht : a.1 = b.1
  · have hk : a.2 ≠ b.2 := by
      intro hk
      exact hab (Prod.ext ht hk)
    exact disjoint_left.mp (enlargedPositionCell_disjoint c.r x c.positive hk) ha.2 hb.2
  · exact disjoint_left.mp (enlargedTimeBin_disjoint c.r s c.positive ht) ha.1 hb.1

/-- The time-position grid covers all starting points on and after its time origin. -/
theorem enlargedStartCell_iUnion :
    (⋃ a : ℕ × ℤ, enlargedStartCell c s x a.1 a.2) = {p | s ≤ p.time} := by
  ext p
  constructor
  · intro hp
    obtain ⟨a, ha⟩ := mem_iUnion.mp hp
    have h := (enlargedTimeBin_bounds c.r s p.time a.1 ha.1).1
    have hj : 0 ≤ (a.1 : ℝ) := Nat.cast_nonneg _
    exact (le_add_of_nonneg_right (mul_nonneg hj (sq_nonneg c.r))).trans h
  · intro hp
    obtain ⟨j, hj⟩ := enlargedTimeBin_covers c.r s p.time c.positive hp
    obtain ⟨k, hk⟩ := enlargedPositionCell_covers c.r x (p.position 0) c.positive
    exact mem_iUnion.mpr ⟨(j, k), hj, hk⟩

end

/-- A positive starting measure after the origin is the sum of its cell restrictions. -/
theorem enlargedStartCell_measure_sum (nu : Measure Point) (c : Clock) (s x : ℝ)
    (hnu : ∀ᵐ e ∂nu, s ≤ e.time) :
    nu = Measure.sum (fun a : ℕ × ℤ => nu.restrict (enlargedStartCell c s x a.1 a.2)) := by
  have he : nu.restrict (⋃ a : ℕ × ℤ, enlargedStartCell c s x a.1 a.2) = nu := by
    rw [enlargedStartCell_iUnion]
    exact Measure.restrict_eq_self_of_ae_mem hnu
  exact he.symm.trans (Measure.restrict_iUnion (enlargedStartCell_pairwiseDisjoint c s x)
    (fun a => measurableSet_enlargedStartCell c s x a.1 a.2))

/-- The actual positive mixture density decomposes into the same source-cell mixtures. -/
theorem positionMixtureDensity_sum_cells
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (nu : Measure Point) (s x : ℝ)
    (hnu : ∀ᵐ e ∂nu, s ≤ e.time) :
    positionMixtureDensity hH hLE hlam hLam A c nu =
      fun z => ∑' a : ℕ × ℤ, positionMixtureDensity hH hLE hlam hLam A c
        (nu.restrict (enlargedStartCell c s x a.1 a.2)) z := by
  calc
    _ = positionMixtureDensity hH hLE hlam hLam A c
        (Measure.sum (fun a : ℕ × ℤ => nu.restrict
          (enlargedStartCell c s x a.1 a.2))) :=
      congrArg (positionMixtureDensity hH hLE hlam hLam A c)
        (enlargedStartCell_measure_sum nu c s x hnu)
    _ = _ := by
      funext z
      exact lintegral_sum_measure _ _
end

section
open Filter
open scoped ENNReal
/-- The source centred active interval has speed bounded by `3r`. -/
theorem positionActive_speed (c : Clock) (hc : |c.vbar| = 2 * c.r) :
    max |c.activeInterval.lo| |c.activeInterval.hi| ≤ 3 * c.r := by
  apply max_le
  · have h := abs_sub c.vbar (3 * c.r / 4)
    rw [hc, abs_of_nonneg (by linarith [c.positive] : 0 ≤ 3 * c.r / 4)] at h
    change |c.vbar - 3 * c.r / 4| ≤ 3 * c.r
    linarith only [h, c.positive]
  · have h := abs_add_le c.vbar (3 * c.r / 4)
    rw [hc, abs_of_nonneg (by linarith [c.positive] : 0 ≤ 3 * c.r / 4)] at h
    change |c.vbar + 3 * c.r / 4| ≤ 3 * c.r
    linarith only [h, c.positive]

/-- Every nonzero canonical active density value lies in its strict future finite-speed cone. -/
theorem positionActiveDensity_support (hpush : PushforwardStatement)
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (hc : |c.vbar| = 2 * c.r)
    (e : Point) (he : e.velocity 0 ∈ c.active) :
    ∀ᵐ z ∂(volume : Measure Point),
      positionActiveDensity hH hLE hlam hLam A c e z ≠ 0 →
        e.time < z.time ∧ z.velocity 0 ∈ c.active ∧
          |z.position 0 - e.position 0| ≤ 3 * c.r * (z.time - e.time) := by
  have hm : Measurable (positionActiveDensity hH hLE hlam hLam A c e) :=
    (measurable_positionActiveDensity hH hLE hlam hLam A c).comp
      (measurable_const.prodMk measurable_id)
  apply (ae_withDensity_iff hm).mp
  rw [withDensity_positionActiveDensity hpush hH hLE hlam hLam,
    enlargedActiveGreenKernel_apply hH hLE hlam hLam A c e he]
  obtain ⟨C, _, hd⟩ := (hpush hH hLE lam Lam hlam hLam).2 (5 / 4) (by norm_num)
  obtain ⟨G, _, _, hG, _, _⟩ := hd A c e he
  have hS : MeasurableSet (densityClockStrip c e) :=
    (isOpen_lt continuous_const continuous_time).measurableSet.inter
      (isOpen_Ioo.measurableSet.preimage
        ((continuous_apply 0).comp continuous_velocity).measurable)
  have hmem : ∀ᵐ z ∂stripGreen hH hLE hlam hLam A c.activeInterval ⊤
      (densityClockPole c e he), z ∈ densityClockStrip c e := by
    rw [hG]
    exact (ae_restrict_mem hS).filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  have hcone : ∀ᵐ z ∂stripGreen hH hLE hlam hLam A c.activeInterval ⊤
      (densityClockPole c e he),
      |z.position 0 - e.position 0| ≤
        max |c.activeInterval.lo| |c.activeInterval.hi| * (z.time - e.time) := by
    rw [ae_iff]
    simpa only [not_le, densityClockPole] using strip_cone hH hLE hlam hLam A c.activeInterval ⊤
      (densityClockPole c e he)
  filter_upwards [hmem, hcone] with z hz hcZ
  exact ⟨hz.1, hz.2, hcZ.trans
    (mul_le_mul_of_nonneg_right (positionActive_speed c hc) (sub_nonneg.mpr hz.1.le))⟩
end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
