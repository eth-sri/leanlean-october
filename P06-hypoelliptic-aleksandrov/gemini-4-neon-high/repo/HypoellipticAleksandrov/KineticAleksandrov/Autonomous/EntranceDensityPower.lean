module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.TailRestart
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.CoreDensityArithmetic
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.CoreDensity
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.MixtureDensity
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionDensitySumReal
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PoleDensityGeometry
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionStartIntegrals
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ReturnIterationCalculus
import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open Real
open Filter
open scoped Classical
open MeasureTheory Set
open scoped ENNReal

variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)

/-- Equal nonnegative density measures have equal real densities almost everywhere. -/
theorem mixture_density_unique {X : Type*} [MeasurableSpace X] (m : Measure X)
    [SigmaFinite m] (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (he : m.withDensity (fun x => ENNReal.ofReal (f x)) =
      m.withDensity (fun x => ENNReal.ofReal (g x))) : f =ᵐ[m] g := by
  have hh := (withDensity_eq_iff_of_sigmaFinite
    hf.ennreal_ofReal.aemeasurable hg.ennreal_ofReal.aemeasurable).mp he
  filter_upwards [hh] with x hx
  have ht := congrArg ENNReal.toReal hx
  simpa only [ENNReal.toReal_ofReal (hf0 x), ENNReal.toReal_ofReal (hg0 x)] using ht

/-- A restarted density bounds the restriction of the original density, independently of choices. -/
theorem mixture_density_restrict_bound {X : Type*} [MeasurableSpace X] (m : Measure X)
    [SigmaFinite m] (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (L : Set X)
    (hL : MeasurableSet L) (p : ℝ≥0∞) (hgp : MemLp g p m)
    (he : (m.withDensity (fun x => ENNReal.ofReal (f x))).restrict L =
      m.withDensity (fun x => ENNReal.ofReal (g x))) :
    MemLp f p (m.restrict L) ∧ eLpNorm f p (m.restrict L) ≤ eLpNorm g p m := by
  have hh := congrArg (fun mu : Measure X => mu.restrict L) he
  rw [Measure.restrict_restrict hL, inter_self,
    restrict_withDensity hL, restrict_withDensity hL] at hh
  have ha := mixture_density_unique (m.restrict L) f g hf hg hf0 hg0 hh
  exact ⟨(eLpNorm_congr_ae ha).trans_lt (hgp.restrict L),
    (eLpNorm_congr_ae ha).le.trans (eLpNorm_restrict_le g p m L)⟩

/-- The actual surviving terminal measure is finite. -/
theorem activeRestartMeasure_isFiniteMeasure
    (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point)
    (he : e.velocity 0 ∈ c.active) (t : ℝ) (ht : 0 ≤ t) :
    IsFiniteMeasure (activeRestartMeasure hH hLE hlam hLam A c e he t ht) := by
  constructor
  rw [activeRestartMeasure_mass hH hLE hlam hLam A c e he t ht]
  exact ENNReal.ofReal_lt_top

/-- One fixed one-pole density has the uniform exponential Lq tail at every delay. -/
theorem active_density_tail
    (q : ℝ) (hq : 1 < q) (hq2 : q < (3 : ℝ) / 2) :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ ∀ (A : SmoothAutonomous lam Lam)
      (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active),
      ∃ G : Point → ℝ, enlargedIsDensityOn
        (stripGreen hH hLE hlam hLam A c.activeInterval ⊤ (densityClockPole c e he))
        (densityClockStrip c e) G ∧ ∀ t : ℝ, 0 ≤ t →
        MemLp G (ENNReal.ofReal q)
          (volume.restrict {p | e.time + t ≤ p.time ∧ p.velocity 0 ∈ c.active}) ∧
        (eLpNorm G (ENNReal.ofReal q)
          (volume.restrict {p | e.time + t ≤ p.time ∧ p.velocity 0 ∈ c.active})).toReal ≤
          C * exp (-c₀ * t / c.r ^ 2) * c.r ^ (6 / q - 4) := by
  obtain ⟨C1, hC1, hm⟩ := enlargedActiveGreen_density hH hLE hlam hLam q hq hq2
  obtain ⟨C2, c₀, hC2, hc₀, hs⟩ :=
    activeRestartMeasure_mass_exp hH hLE hlam hLam
  obtain ⟨_, _, hp⟩ := one_sign_pole_density hH hLE hlam hLam q hq hq2
  refine ⟨C1 * C2, c₀, mul_pos hC1 hC2, hc₀, ?_⟩
  intro A c e he
  obtain ⟨G, hGm, hG0, hGd, _, hGa⟩ := hp A c e he
  change stripGreen hH hLE hlam hLam A c.activeInterval ⊤ (densityClockPole c e he) =
    volume.withDensity (fun p => ENNReal.ofReal (G p)) at hGd
  have : SigmaFinite (volume : Measure Point) := density_volume_sigmaFinite
  refine ⟨G, ⟨hGm, hG0, ?_⟩, ?_⟩
  · have hr := Measure.restrict_eq_self_of_ae_mem hGa
    have hS : MeasurableSet (densityClockStrip c e) :=
      (continuous_time.measurable measurableSet_Ioi).inter
        (isOpen_Ioo.measurableSet.preimage
          ((continuous_apply 0).comp continuous_velocity).measurable)
    change (stripGreen hH hLE hlam hLam A c.activeInterval ⊤
      (densityClockPole c e he)).restrict (densityClockStrip c e) = _ at hr
    exact hr.symm.trans ((congrArg (fun mu : Measure Point =>
      mu.restrict (densityClockStrip c e)) hGd).trans
        (restrict_withDensity hS (fun p => ENNReal.ofReal (G p))))
  · intro t ht
    let nu := activeRestartMeasure hH hLE hlam hLam A c e he t ht
    have : IsFiniteMeasure nu :=
      activeRestartMeasure_isFiniteMeasure hH hLE hlam hLam A c e he t ht
    obtain ⟨g, hgm, hg0, hgd, hgp, hgb⟩ := hm A c nu
    have heq := active_tail_restart_identity hH hLE hlam hLam A c e he t ht
    have hed := (congrArg (fun mu : Measure Point =>
      mu.restrict {p | e.time + t ≤ p.time}) hGd).symm.trans (heq.trans hgd)
    have hL : MeasurableSet {p : Point | e.time + t ≤ p.time} :=
      continuous_time.measurable measurableSet_Ici
    obtain ⟨hGp, hGn⟩ := mixture_density_restrict_bound volume G g hGm hgm hG0 hg0
      _ hL (ENNReal.ofReal q) hgp hed
    let S := {p : Point | e.time + t ≤ p.time ∧ p.velocity 0 ∈ c.active}
    have hsub : S ⊆ {p : Point | e.time + t ≤ p.time} := fun _ h => h.1
    have hpn := hGp.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hnn := (eLpNorm_mono_measure G (Measure.restrict_mono hsub le_rfl)).trans hGn
    refine ⟨hpn, ?_⟩
    have hreal := (ENNReal.toReal_mono hgp.ne_top hnn).trans hgb
    have hmass :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hs A c e he t ht)).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hC2.le (exp_pos _).le))
    have hb := mul_le_mul_of_nonneg_left hmass
      (mul_nonneg hC1.le (rpow_nonneg c.positive.le (6 / q - 4)))
    exact hreal.trans (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hb)

/-- The literal restarted-tail statement follows from the genuine restart and density proofs. -/
theorem restartTailStatement_holds :
    RestartTailStatement := by
  intro hH hLE lam Lam hlam hLam q hq
  exact active_density_tail hH hLE hlam hLam q hq.1 hq.2

section
variable (r : ℝ)
include r

/-- The literal source time bin of length r² on the full integer grid. -/
def entranceTimeBin (j : ℤ) : Set Point :=
  {p | p.time ∈ Ioc ((j : ℝ) * r ^ 2) (((j : ℝ) + 1) * r ^ 2)}

/-- Every full-grid source bin is Borel. -/
theorem measurableSet_entranceTimeBin (j : ℤ) :
    MeasurableSet (entranceTimeBin r j) :=
  measurableSet_Ioc.preimage continuous_time.measurable

/-- Full-grid right-closed source bins are pairwise disjoint. -/
theorem entranceTimeBin_pairwise :
    Pairwise (fun i j => Disjoint (entranceTimeBin r i) (entranceTimeBin r j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro p hi hj
  have hi' : (i : ℝ) * r ^ 2 < p.time ∧ p.time ≤ ((i : ℝ) + 1) * r ^ 2 := hi
  have hj' : (j : ℝ) * r ^ 2 < p.time ∧ p.time ≤ ((j : ℝ) + 1) * r ^ 2 := hj
  rcases lt_or_gt_of_ne hij with h | h
  · have hc : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h
    have hm := mul_le_mul_of_nonneg_right hc (sq_nonneg r)
    linarith
  · have hc : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast h
    have hm := mul_le_mul_of_nonneg_right hc (sq_nonneg r)
    linarith

/-- Every real time lies in exactly one right-closed integer bin. -/
theorem iUnion_entranceTimeBin (hr : 0 < r) :
    (⋃ j : ℤ, entranceTimeBin r j) = univ := by
  apply eq_univ_of_forall
  intro p
  let a := p.time / r ^ 2
  let j := Int.ceil a - 1
  apply mem_iUnion.mpr
  refine ⟨j, ?_⟩
  have hl : (j : ℝ) < a := Int.lt_ceil.mp (by dsimp [j]; omega)
  have hu : a ≤ (j : ℝ) + 1 := by
    simpa only [j, Int.cast_sub, Int.cast_one, sub_add_cancel] using Int.le_ceil a
  have hr2 := sq_pos_of_pos hr
  exact ⟨(lt_div_iff₀ hr2).mp hl, (div_le_iff₀ hr2).mp hu⟩

end

section
variable (nu : Measure Point) (r : ℝ) (hr : 0 < r)
include hr

/-- Disjoint integer bin masses sum to the original total starting mass. -/
theorem entranceTimeBin_mass_sum :
    (∑' j : ℤ, nu (entranceTimeBin r j)) = nu univ := by
  rw [← measure_iUnion (entranceTimeBin_pairwise r) (measurableSet_entranceTimeBin r),
    iUnion_entranceTimeBin r hr]

/-- Short-window mass control gives the exact source q-power sum estimate. -/
theorem entranceTimeBin_mass_rpow_sum
    (q : ℝ) (hq : 1 ≤ q) (M : ℝ≥0∞)
    (hM : ∀ j : ℤ, nu (entranceTimeBin r j) ≤ M) :
    (∑' j : ℤ, nu (entranceTimeBin r j) ^ q) ≤ nu univ * M ^ (q - 1) := by
  have hq' := sub_nonneg.mpr hq
  calc
    _ ≤ ∑' j : ℤ, nu (entranceTimeBin r j) * M ^ (q - 1) := by
      apply ENNReal.tsum_le_tsum
      intro j
      have he : nu (entranceTimeBin r j) ^ q =
          nu (entranceTimeBin r j) * nu (entranceTimeBin r j) ^ (q - 1) := by
        calc
          _ = nu (entranceTimeBin r j) ^ (1 + (q - 1)) := by congr 1; ring
          _ = _ := by
            rw [ENNReal.rpow_add_of_nonneg 1 (q - 1) zero_le_one hq', ENNReal.rpow_one]
      rw [he]
      gcongr
      exact hM j
    _ = (∑' j : ℤ, nu (entranceTimeBin r j)) * M ^ (q - 1) :=
      ENNReal.tsum_mul_right
    _ = _ := by rw [entranceTimeBin_mass_sum nu r hr]

end

/-- The observation bin includes every position and the entire active velocity interval. -/
def entranceOutputBin (c : Clock) (j : ℤ) : Set Point :=
  entranceTimeBin c.r j ∩ {p | p.velocity 0 ∈ c.active}

/-- Full-position observation bins are Borel. -/
theorem measurableSet_entranceOutputBin (c : Clock) (j : ℤ) :
    MeasurableSet (entranceOutputBin c j) :=
  (measurableSet_entranceTimeBin c.r j).inter
    (isOpen_Ioo.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)

/-- The canonical positive pole density retains its exact strict future support. -/
theorem timeActiveDensity_support (hpush : PushforwardStatement)
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active) :
    ∀ᵐ z ∂(volume : Measure Point),
      positionActiveDensity hH hLE hlam hLam A c e z ≠ 0 →
        e.time < z.time ∧ z.velocity 0 ∈ c.active := by
  have hm : Measurable (positionActiveDensity hH hLE hlam hLam A c e) :=
    (measurable_positionActiveDensity hH hLE hlam hLam A c).comp
    (measurable_const.prodMk measurable_id)
  apply (ae_withDensity_iff hm).mp
  rw [withDensity_positionActiveDensity hpush hH hLE hlam hLam,
    enlargedActiveGreenKernel_apply hH hLE hlam hLam A c e he]
  obtain ⟨_, _, hd⟩ := (hpush hH hLE lam Lam hlam hLam).2 (5 / 4) (by norm_num)
  obtain ⟨G, _, _, hG, _, _⟩ := hd A c e he
  have hS : MeasurableSet (densityClockStrip c e) :=
    (continuous_time.measurable measurableSet_Ioi).inter
      (isOpen_Ioo.measurableSet.preimage
        ((continuous_apply 0).comp continuous_velocity).measurable)
  rw [hG]
  exact (ae_restrict_mem hS).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

/-- Source and output bins determine the nonnegative elapsed restart delay. -/
def entranceBinDelay (j k : ℤ) : ℝ := max ((j : ℝ) - (k : ℝ) - 1) 0

section
variable (hpush : PushforwardStatement) (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (j k : ℤ) (he : e ∈ entranceTimeBin c.r k) (hv : e.velocity 0 ∈ c.active)
include hpush he hv

/-- A valid pole obeys its exponential tail on a whole-position output bin. -/
theorem timeActiveDensity_output_tail
    (q : ℝ) (hq : 0 < q) (K : ℝ≥0∞)
    (htail : positionPositiveNorm
      (volume.restrict {z | e.time + entranceBinDelay j k * c.r ^ 2 ≤ z.time ∧
        z.velocity 0 ∈ c.active}) q
      (positionActiveDensity hH hLE hlam hLam A c e) ≤ K) :
    positionPositiveNorm (volume.restrict (entranceOutputBin c j)) q
      (positionActiveDensity hH hLE hlam hLam A c e) ≤ K := by
  apply LE.le.trans _ htail
  apply positionPositiveNorm_restrict_le volume _ q hq _ _
    (measurableSet_entranceOutputBin c j)
    ((continuous_time.measurable measurableSet_Ici).inter
      (isOpen_Ioo.measurableSet.preimage
        ((continuous_apply 0).comp continuous_velocity).measurable))
  filter_upwards [timeActiveDensity_support hpush hH hLE hlam hLam A c e hv]
    with z hz hcell hnonzero
  have hs := hz hnonzero
  refine ⟨?_, hs.2⟩
  have heup := he.2
  have hzlo := hcell.1.1
  unfold entranceBinDelay
  by_cases h : 0 ≤ (j : ℝ) - (k : ℝ) - 1
  · rw [max_eq_left h]
    calc
      _ ≤ ((k : ℝ) + 1) * c.r ^ 2 + ((j : ℝ) - (k : ℝ) - 1) * c.r ^ 2 :=
        add_le_add heup le_rfl
      _ = (j : ℝ) * c.r ^ 2 := by ring
      _ ≤ z.time := hzlo.le
  · rw [max_eq_right (le_of_not_ge h), zero_mul, add_zero]
    exact hs.1.le

/-- Later starting bins cannot contribute to an earlier output bin. -/
theorem timeActiveDensity_output_zero (hjk : j < k) :
    ∀ᵐ z ∂volume.restrict (entranceOutputBin c j),
      positionActiveDensity hH hLE hlam hLam A c e z = 0 := by
  filter_upwards [ae_restrict_of_ae
    (timeActiveDensity_support hpush hH hLE hlam hLam A c e hv),
    ae_restrict_mem (measurableSet_entranceOutputBin c j)] with z hz hcell
  by_contra hn
  have hs := (hz hn).1
  have hcast : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hjk
  have hh := mul_le_mul_of_nonneg_right hcast (sq_nonneg c.r)
  have helo := he.1
  have hzup := hcell.1.2
  linarith

end

/-- The causal time-bin kernel, including the adjacent-bin delay. -/
def entranceBinWeight (c₀ : ℝ) (j k : ℤ) : ℝ≥0∞ :=
  if k ≤ j then ENNReal.ofReal (exp (-c₀ * entranceBinDelay j k)) else 0

/-- Each source-bin mixture inherits its mass times the proved restarted-tail norm. -/
theorem entrance_source_bin_norm (hpush : PushforwardStatement)
    (htail : RestartTailStatement)
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (q : ℝ) (hq : 1 < q ∧ q < 3 / 2) :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ ∀ (A : SmoothAutonomous lam Lam)
      (c : Clock) (nu : Measure Point) [IsFiniteMeasure nu],
      (∀ᵐ e ∂nu, e.velocity 0 ∈ c.active) → ∀ j k : ℤ,
      positionPositiveNorm (volume.restrict (entranceOutputBin c j)) q
        (positionMixtureDensity hH hLE hlam hLam A c (nu.restrict (entranceTimeBin c.r k))) ≤
        ENNReal.ofReal (C * c.r ^ (6 / q - 4)) * entranceBinWeight c₀ j k *
          nu (entranceTimeBin c.r k) := by
  have : SigmaFinite (volume : Measure Point) := density_volume_sigmaFinite
  obtain ⟨C, c₀, hC, hc₀, hd⟩ := positionActiveDensity_tail hpush htail hH hLE hlam hLam q hq
  refine ⟨C, c₀, hC, hc₀, ?_⟩
  intro A c nu hfinite hnu j k
  let E := entranceOutputBin c j
  let B := entranceTimeBin c.r k
  let F := positionActiveDensity hH hLE hlam hLam A c
  have hF := measurable_positionActiveDensity hH hLE hlam hLam A c
  have hq0 : 0 < q := by linarith [hq.1]
  by_cases hkj : k ≤ j
  · let K := ENNReal.ofReal (C * exp (-c₀ * entranceBinDelay j k) *
      c.r ^ (6 / q - 4))
    have hpole : ∀ᵐ e ∂nu.restrict B, positionPositiveNorm (volume.restrict E) q (F e) ≤ K := by
      filter_upwards [ae_restrict_of_ae hnu,
        ae_restrict_mem (measurableSet_entranceTimeBin c.r k)] with e hv he
      have hdelay : 0 ≤ entranceBinDelay j k * c.r ^ 2 :=
        mul_nonneg (le_max_right _ _) (sq_nonneg _)
      have h := hd A c e hv (entranceBinDelay j k * c.r ^ 2) hdelay
      have hexp : -c₀ * (entranceBinDelay j k * c.r ^ 2) / c.r ^ 2 =
          -c₀ * entranceBinDelay j k := by field_simp [c.positive.ne']
      rw [hexp] at h
      exact timeActiveDensity_output_tail hpush hH hLE hlam hLam A c e j k he hv q hq0 K h
    have hn := positionPositiveNorm_mixture_le (nu.restrict B) (volume.restrict E)
      F hF q hq.1 K hpole
    change positionPositiveNorm (volume.restrict E) q
      (positionMixtureDensity hH hLE hlam hLam A c (nu.restrict B)) ≤
        (nu.restrict B) univ * K at hn
    apply hn.trans_eq
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    unfold K entranceBinWeight
    rw [ite_eq_left hkj]
    rw [show C * exp (-c₀ * entranceBinDelay j k) * c.r ^ (6 / q - 4) =
      (C * c.r ^ (6 / q - 4)) * exp (-c₀ * entranceBinDelay j k) by ring,
      ENNReal.ofReal_mul (mul_nonneg hC.le (rpow_nonneg c.positive.le _))]
    exact mul_comm _ _
  · have hpole : ∀ᵐ e ∂nu.restrict B, positionPositiveNorm (volume.restrict E) q (F e) ≤ 0 := by
      filter_upwards [ae_restrict_of_ae hnu,
        ae_restrict_mem (measurableSet_entranceTimeBin c.r k)] with e hv he
      have hz := timeActiveDensity_output_zero hpush hH hLE hlam hLam A c e j k
        he hv (lt_of_not_ge hkj)
      unfold positionPositiveNorm
      have hi : (∫⁻ z, F e z ^ q ∂volume.restrict E) = 0 := by
        rw [← lintegral_zero]
        apply lintegral_congr_ae
        filter_upwards [hz] with z hz
        simp only [F, hz, ENNReal.zero_rpow_of_pos hq0]
      rw [hi, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq0)]
    have hn := positionPositiveNorm_mixture_le (nu.restrict B) (volume.restrict E)
      F hF q hq.1 0 hpole
    change positionPositiveNorm (volume.restrict E) q
      (positionMixtureDensity hH hLE hlam hLam A c (nu.restrict B)) ≤
        (nu.restrict B) univ * 0 at hn
    simpa only [entranceBinWeight, ite_eq_right hkj, mul_zero, zero_mul] using hn

/-- The actual positive mixture decomposes into its full-grid source-bin mixtures. -/
theorem entranceMixtureDensity_sum_bins
    (A : SmoothAutonomous lam Lam) (c : Clock) (nu : Measure Point) :
    positionMixtureDensity hH hLE hlam hLam A c nu =
      fun z => ∑' k : ℤ, positionMixtureDensity hH hLE hlam hLam A c
        (nu.restrict (entranceTimeBin c.r k)) z := by
  have he : nu = Measure.sum (fun k : ℤ => nu.restrict (entranceTimeBin c.r k)) := by
    have hh := Measure.restrict_iUnion (μ := nu) (entranceTimeBin_pairwise c.r)
      (measurableSet_entranceTimeBin c.r)
    rw [iUnion_entranceTimeBin c.r c.positive, Measure.restrict_univ] at hh
    exact hh
  calc
    _ = positionMixtureDensity hH hLE hlam hLam A c
        (Measure.sum (fun k : ℤ => nu.restrict (entranceTimeBin c.r k))) :=
      congrArg (positionMixtureDensity hH hLE hlam hLam A c) he
    _ = _ := by funext z; exact lintegral_sum_measure _ _

/-- The literal source time-bin convolution holds for the actual all-time active mixture. -/
theorem entrance_time_bin_convolution
    (q : ℝ) (hq : 1 < q ∧ q < 3 / 2) :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ ∀ (A : SmoothAutonomous lam Lam)
      (c : Clock) (nu : Measure Point) [IsFiniteMeasure nu],
      (∀ᵐ e ∂nu, e.velocity 0 ∈ c.active) → ∀ j : ℤ,
      positionPositiveNorm (volume.restrict (entranceOutputBin c j)) q
        (positionMixtureDensity hH hLE hlam hLam A c nu) ≤
        ENNReal.ofReal (C * c.r ^ (6 / q - 4)) *
          ∑' k : ℤ, entranceBinWeight c₀ j k * nu (entranceTimeBin c.r k) := by
  obtain ⟨C, c₀, hC, hc₀, hd⟩ := entrance_source_bin_norm
    (pushforwardStatement_holds) (restartTailStatement_holds)
      hH hLE hlam hLam q hq
  refine ⟨C, c₀, hC, hc₀, ?_⟩
  intro A c nu hfinite hnu j
  rw [entranceMixtureDensity_sum_bins hH hLE hlam hLam A c nu]
  apply (positionPositiveNorm_tsum (volume.restrict (entranceOutputBin c j)) q hq.1.le
    (fun k : ℤ => positionMixtureDensity hH hLE hlam hLam A c
      (nu.restrict (entranceTimeBin c.r k)))
    (fun k => measurable_positionMixtureDensity hH hLE hlam hLam A c
      (nu.restrict (entranceTimeBin c.r k)))).trans
  calc
    _ ≤ ∑' k : ℤ, ENNReal.ofReal (C * c.r ^ (6 / q - 4)) *
        entranceBinWeight c₀ j k * nu (entranceTimeBin c.r k) :=
      ENNReal.tsum_le_tsum (fun k => hd A c nu hnu j k)
    _ = _ := by simp_rw [mul_assoc]; rw [ENNReal.tsum_mul_left]

/-- Source-index convolution obeys Young's q-power counting estimate on the integer grid. -/
theorem entrance_time_young (w a : ℤ → ℝ≥0∞) (q : ℝ) (hq : 1 < q) :
    (∑' j : ℤ, (∑' k : ℤ, w (j - k) * a k) ^ q) ≤
      (∑' k : ℤ, w k) ^ q * ∑' j : ℤ, a j ^ q := by
  have he (j : ℤ) : (∑' k : ℤ, w (j - k) * a k) =
      ∑' k : ℤ, w k * a (j - k) := by
    have h := (Equiv.subLeft j).tsum_eq (fun k => w (j - k) * a k)
    simpa using h.symm
  simp_rw [he]
  exact position_two_index_young w a q hq

section
variable (c₀ : ℝ) (hc₀ : 0 < c₀)
include hc₀

/-- Exponential time-bin weights have a summable integer majorant. -/
theorem entranceBinWeight_le (j k : ℤ) :
    entranceBinWeight c₀ j k ≤ ENNReal.ofReal (exp c₀) *
      ENNReal.ofReal (exp (-c₀ * |((j - k : ℤ) : ℝ)|)) := by
  unfold entranceBinWeight
  split_ifs with hkj
  · rw [← ENNReal.ofReal_mul (exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    rw [← exp_add]
    apply exp_le_exp.mpr
    have hh : 0 ≤ (j : ℝ) - (k : ℝ) := by exact_mod_cast sub_nonneg.mpr hkj
    rw [Int.cast_sub, abs_of_nonneg hh]
    have hm := le_max_left ((j : ℝ) - (k : ℝ) - 1) 0
    change -c₀ * max ((j : ℝ) - (k : ℝ) - 1) 0 ≤ _
    nlinarith only [hc₀, hm]
  · exact zero_le

/-- The actual causal time convolution has its q-power sum bounded by the input mass sum. -/
theorem entrance_convolution_power_sum
    (a : ℤ → ℝ≥0∞) (q : ℝ) (hq : 1 < q) :
    (∑' j : ℤ, (∑' k : ℤ, entranceBinWeight c₀ j k * a k) ^ q) ≤
      (ENNReal.ofReal (exp c₀) *
        ∑' k : ℤ, ENNReal.ofReal (exp (-c₀ * |(k : ℝ)|))) ^ q *
          ∑' k : ℤ, a k ^ q := by
  let D := ENNReal.ofReal (exp c₀)
  let w := fun k : ℤ => ENNReal.ofReal (exp (-c₀ * |(k : ℝ)|))
  have hc (j : ℤ) : (∑' k : ℤ, entranceBinWeight c₀ j k * a k) ≤
      D * ∑' k : ℤ, w (j - k) * a k := by
    calc
      _ ≤ ∑' k : ℤ, D * w (j - k) * a k := by
        apply ENNReal.tsum_le_tsum
        intro k
        gcongr
        exact entranceBinWeight_le c₀ hc₀ j k
      _ = _ := by simp_rw [mul_assoc]; rw [ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' j : ℤ, (D * ∑' k : ℤ, w (j - k) * a k) ^ q :=
      ENNReal.tsum_le_tsum (fun j => ENNReal.rpow_le_rpow (hc j) (by linarith))
    _ = D ^ q * ∑' j : ℤ, (∑' k : ℤ, w (j - k) * a k) ^ q := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ q)]
      rw [ENNReal.tsum_mul_left]
    _ ≤ D ^ q * ((∑' k : ℤ, w k) ^ q * ∑' k : ℤ, a k ^ q) := by
      gcongr
      exact entrance_time_young w a q hq
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ q)]

end

/-- Full-position output bins partition the entire active observation region. -/
theorem entranceOutputBin_iUnion (c : Clock) :
    (⋃ j : ℤ, entranceOutputBin c j) = {p | p.velocity 0 ∈ c.active} := by
  unfold entranceOutputBin
  rw [← iUnion_inter, iUnion_entranceTimeBin c.r c.positive, univ_inter]

/-- Full-position output bins remain pairwise disjoint. -/
theorem entranceOutputBin_pairwise (c : Clock) :
    Pairwise (fun i j => Disjoint (entranceOutputBin c i) (entranceOutputBin c j)) := by
  intro i j hij
  exact (entranceTimeBin_pairwise c.r hij).mono inter_subset_left inter_subset_left

section
variable (hpush : PushforwardStatement) (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock) (nu : Measure Point)
include hpush

/-- The actual positive mixture density vanishes away from the whole active interval. -/
theorem entranceMixtureDensity_support [SFinite nu]
    (hnu : ∀ᵐ e ∂nu, e.velocity 0 ∈ c.active) :
    ∀ᵐ z ∂(volume : Measure Point),
      positionMixtureDensity hH hLE hlam hLam A c nu z ≠ 0 → z.velocity 0 ∈ c.active := by
  have hm := measurable_positionMixtureDensity hH hLE hlam hLam A c nu
  apply (ae_withDensity_iff hm).mp
  rw [withDensity_positionMixtureDensity hpush hH hLE hlam hLam]
  have hS : MeasurableSet {z : Point | z.velocity 0 ∈ c.active} :=
    isOpen_Ioo.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable
  apply Measure.ae_comp_of_ae_ae hS
  filter_upwards [hnu] with e he
  rw [← withDensity_positionActiveDensity hpush hH hLE hlam hLam]
  apply (ae_withDensity_iff ((measurable_positionActiveDensity hH hLE hlam hLam A c).comp
    (measurable_const.prodMk measurable_id))).mpr
  filter_upwards [timeActiveDensity_support hpush hH hLE hlam hLam A c e he]
    with z hz hn
  exact (hz hn).2

/-- Summing output-bin q-power norms gives exactly the whole density power integral. -/
theorem entranceMixtureDensity_power_partition [SFinite nu]
    (q : ℝ) (hq : 0 < q) (hnu : ∀ᵐ e ∂nu, e.velocity 0 ∈ c.active) :
    (∫⁻ z, positionMixtureDensity hH hLE hlam hLam A c nu z ^ q ∂volume) =
      ∑' j : ℤ, positionPositiveNorm (volume.restrict (entranceOutputBin c j)) q
        (positionMixtureDensity hH hLE hlam hLam A c nu) ^ q := by
  let F := positionMixtureDensity hH hLE hlam hLam A c nu
  let U := {z : Point | z.velocity 0 ∈ c.active}
  have hU : MeasurableSet U :=
    isOpen_Ioo.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable
  have he : (∫⁻ z, F z ^ q ∂volume) = ∫⁻ z in U, F z ^ q ∂volume := by
    rw [← lintegral_indicator hU]
    apply lintegral_congr_ae
    filter_upwards [entranceMixtureDensity_support hpush hH hLE hlam hLam A c nu hnu]
      with z hz
    by_cases h : z ∈ U
    · simp only [indicator_of_mem h]
    · have hf : F z = 0 := by by_contra hn; exact h (hz hn)
      simp only [indicator_of_notMem h, hf, ENNReal.zero_rpow_of_pos hq]
  rw [he]
  change (∫⁻ z in {p | p.velocity 0 ∈ c.active}, F z ^ q ∂volume) = _
  rw [← entranceOutputBin_iUnion c,
    lintegral_iUnion (measurableSet_entranceOutputBin c) (entranceOutputBin_pairwise c)]
  apply tsum_congr
  intro j
  exact (positionPositiveNorm_rpow _ q hq F).symm

end

/-- The genuine time-bin convolution gives the source global q-power density estimate. -/
theorem entrance_density_power_sum
    (q : ℝ) (hq : 1 < q ∧ q < 3 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam)
      (c : Clock) (nu : Measure Point) [IsFiniteMeasure nu],
      (∀ᵐ e ∂nu, e.velocity 0 ∈ c.active) →
      (∫⁻ z, positionMixtureDensity hH hLE hlam hLam A c nu z ^ q ∂volume) ≤
        ENNReal.ofReal (C * c.r ^ (6 - 4 * q)) *
          ∑' k : ℤ, nu (entranceTimeBin c.r k) ^ q := by
  obtain ⟨C, c₀, hC, hc₀, hd⟩ := entrance_time_bin_convolution hH hLE hlam hLam q hq
  let W := ∑' k : ℤ, exp (-c₀ * |(k : ℝ)|)
  have hs := position_exp_abs_summable c₀ hc₀
  have hw (k : ℤ) : 0 ≤ exp (-c₀ * |(k : ℝ)|) := (exp_pos _).le
  have hW : 0 < W := hs.tsum_pos hw 0 (exp_pos _)
  have hWe := (ENNReal.ofReal_tsum_of_nonneg hw hs).symm
  let D := C * exp c₀ * W
  have hD : 0 < D := mul_pos (mul_pos hC (exp_pos _)) hW
  refine ⟨D ^ q, rpow_pos_of_pos hD q, ?_⟩
  intro A c nu hfinite hnu
  have hq0 : 0 < q := by linarith [hq.1]
  rw [entranceMixtureDensity_power_partition (pushforwardStatement_holds)
    hH hLE hlam hLam A c nu q hq0 hnu]
  calc
    _ ≤ ∑' j : ℤ, (ENNReal.ofReal (C * c.r ^ (6 / q - 4)) *
        ∑' k : ℤ, entranceBinWeight c₀ j k * nu (entranceTimeBin c.r k)) ^ q :=
      ENNReal.tsum_le_tsum (fun j => ENNReal.rpow_le_rpow (hd A c nu hnu j) hq0.le)
    _ = ENNReal.ofReal (C * c.r ^ (6 / q - 4)) ^ q *
        ∑' j : ℤ, (∑' k : ℤ, entranceBinWeight c₀ j k * nu (entranceTimeBin c.r k)) ^ q := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
      rw [ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal (C * c.r ^ (6 / q - 4)) ^ q *
        ((ENNReal.ofReal (exp c₀) * ENNReal.ofReal W) ^ q *
          ∑' k : ℤ, nu (entranceTimeBin c.r k) ^ q) := by
      rw [← hWe]
      exact mul_le_mul_right (entrance_convolution_power_sum c₀ hc₀
        (fun k => nu (entranceTimeBin c.r k)) q hq.1) _
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
        ← ENNReal.ofReal_mul (exp_pos _).le,
        ← ENNReal.ofReal_mul (mul_nonneg hC.le (rpow_nonneg c.positive.le _)),
        ENNReal.ofReal_rpow_of_pos
          (mul_pos (mul_pos hC (rpow_pos_of_pos c.positive _))
            (mul_pos (exp_pos _) hW))]
      congr 2
      have hbase : C * c.r ^ (6 / q - 4) * (exp c₀ * W) =
          D * c.r ^ (6 / q - 4) := by dsimp [D]; ring
      rw [hbase, mul_rpow hD.le (rpow_nonneg c.positive.le _),
        ← rpow_mul c.positive.le]
      congr 2
      field_simp

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
