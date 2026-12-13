module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.HomogeneousReconstructionJets
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.HomogeneousReconstructionSpatial
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ReconstructionTraces
import Mathlib.Topology.Piecewise

/-! # Continuity of actual signed compact interior source potentials -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov
open SectionTwo Evolution

open Filter
open scoped CompactlySupported Topology

/-! # Interior compact approximation of continuous bounded strip sources -/

/-- Multiplying a locally continuous source by an interior compact cutoff is continuous. -/
theorem reconstruction_cutoff_mul_continuous
    {V} (hV : IsOpen V)
    {g χ : (ℝ × PDE.Vec 1 × PDE.Vec 1) → ℝ}
    (hg : ContinuousOn g V) (hχ : Continuous χ) (hs : tsupport χ ⊆ V) :
    Continuous (fun x => χ x * g x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ V
  · exact hχ.continuousAt.mul (hg.continuousAt (hV.mem_nhds hx))
  · apply (show ContinuousAt (fun _ => (0 : ℝ)) x
      from continuousAt_const).congr
    filter_upwards [isClosed_tsupport χ |>.isOpen_compl.mem_nhds fun hh => hx (hs hh)] with y hy
    have hz : χ y = 0 := by
      by_contra hh
      exact hy (subset_tsupport χ hh)
    simp [hz]

/-- Closed scalar truncation, embedded in native product coordinates. -/
def reconstructionTrim (H : Interval) (a T δ R : ℝ) :
    Set (ℝ × PDE.Vec 1 × PDE.Vec 1) :=
  (fun q : ℝ × ℝ × ℝ => (q.1, (fun _ : Fin 1 => q.2.1),
    (fun _ : Fin 1 => q.2.2))) ''
      (Icc a (T - δ) ×ˢ (Icc (H.lo + δ) (H.hi - δ) ×ˢ Icc (-R) R))

/-- Membership in the trimmed box is exactly its scalar coordinate inequalities. -/
theorem mem_reconstructionTrim H a T δ R
    x :
    x ∈ reconstructionTrim H a T δ R ↔
      a ≤ x.1 ∧ x.1 ≤ T - δ ∧ H.lo + δ ≤ x.2.1 0 ∧
        x.2.1 0 ≤ H.hi - δ ∧ |x.2.2 0| ≤ R := by
  constructor
  · rintro ⟨q, ⟨ht, hv, hx⟩, rfl⟩
    grind
  · rintro ⟨htl, htu, hvl, hvu, hx⟩
    refine ⟨(x.1, x.2.1 0, x.2.2 0), ⟨⟨htl, htu⟩, ⟨hvl, hvu⟩, abs_le.mp hx⟩, ?_⟩
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (funext i; fin_cases i; rfl)

/-- Interior source domain in native product coordinates. -/
def reconstructionSourceDomain (H : Interval) (sMinus T : ℝ) :
    Set (ℝ × PDE.Vec 1 × PDE.Vec 1) :=
  {x | sMinus < x.1 ∧ x.1 < T ∧ x.2.1 0 ∈ H.carrier}

/-- The proper exponential weight bounds the absolute spatial coordinate. -/
theorem abs_le_reconstructionSpatialWeight x :
    |x| ≤ reconstructionSpatialWeight x := by
  unfold reconstructionSpatialWeight
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    linarith only [Real.add_one_le_exp x, (Real.exp_pos (-x)).le]
  · rw [abs_of_nonpos hx]
    linarith only [Real.add_one_le_exp (-x), (Real.exp_pos x).le]

/-- The localization error weight, including terminal, velocity, and spatial collars. -/
def reconstructionErrorWeight (H : Interval) (T δ R : ℝ)
    (x : ℝ × PDE.Vec 1 × PDE.Vec 1) : ℝ :=
  Real.exp 1 * reconstructionCollarWeight H δ (x.2.1 0) +
    (if T - δ < x.1 then 1 else 0) + reconstructionSpatialWeight (x.2.2 0) / R

/-- Bounded continuous strip sources have actual smooth compact approximants with an
explicit pointwise collar error. -/
theorem exists_reconstruction_compact_source_approx
    H sMinus a T (ha : sMinus < a) {δ R ε}
    (hδ : 0 < δ) (hR : 0 < R) (hε : 0 < ε)
    g
    (hg : ContinuousOn g (reconstructionSourceDomain H sMinus T))
    C (hC : 0 ≤ C) (hgb : ∀ x, |g x| ≤ C) :
    ∃ f,
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ reconstructionSourceDomain H sMinus T ∧
      ∀ x, a ≤ x.1 →
        |f x - g x| ≤ ε + C * reconstructionErrorWeight H T δ R x := by
  have hU : IsOpen (reconstructionSourceDomain H sMinus T) := by
    have heq : reconstructionSourceDomain H sMinus T =
        (Prod.fst ⁻¹' Ioo sMinus T) ∩
          ((fun x => x.2.1 0) ⁻¹' H.carrier) := by
      ext x
      simp [reconstructionSourceDomain, mem_ofPred, mem_inter_iff, mem_preimage, mem_Ioo, and_assoc]
    rw [heq]
    exact (isOpen_Ioo.preimage continuous_fst).inter
      (isOpen_Ioo.preimage ((continuous_apply 0).comp continuous_snd.fst))
  obtain ⟨χ, hχ, hc, hs, hb, hone⟩ := HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.exists_smooth_cutoff
    ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
      (continuous_fst.prodMk ((continuous_pi fun _ => continuous_snd.fst).prodMk
        (continuous_pi fun _ => continuous_snd.snd)))) hU (by
      intro x hx
      obtain ⟨htl, htu, hvl, hvu, _⟩ := (mem_reconstructionTrim H a T δ R x).mp hx
      exact ⟨ha.trans_le htl, by linarith,
        by constructor <;> linarith only [hvl, hvu, hδ]⟩)
  obtain ⟨f, hf, hfc, hfs, hclose⟩ :
    ∃ f,
    ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ reconstructionSourceDomain H sMinus T ∧
    ∀ x, |f x - (fun x => χ x * g x) x| ≤ ε := by
    let g₀ := fun x => χ x * g x
    obtain ⟨ψ, hψ, hψc, hψs, hb, hone⟩ :=
      HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.exists_smooth_cutoff hc.mul_right.isCompact hU (tsupport_mul_subset_left.trans hs)
    obtain ⟨f, hf, hclose⟩ := exists_smooth_compact_probe_close ⟨⟨g₀, reconstruction_cutoff_mul_continuous hU hg hχ.continuous hs⟩, hc.mul_right⟩ ε hε
    refine ⟨fun x => ψ x * f x, hψ.mul hf, hψc.mul_right,
      tsupport_mul_subset_left.trans hψs, fun x => ?_⟩
    have hpg : ψ x * g₀ x = g₀ x := by
      by_cases hx : g₀ x = 0
      · simp [hx]
      · rw [hone x (subset_tsupport _ hx), one_mul]
    have heq : ψ x * f x - g₀ x = ψ x * (f x - g₀ x) := by rw [mul_sub, hpg]
    rw [heq, abs_mul, abs_of_nonneg (hb x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb x).2).trans (hclose x)
  refine ⟨f, hf, hfc, hfs, fun x hax => ?_⟩
  have heq : f x - g x = f x - χ x * g x + (χ x * g x - g x) := by ring
  rw [heq]
  refine (abs_add_le _ _).trans (add_le_add (hclose x) ?_)
  by_cases hx : x ∈ reconstructionTrim H a T δ R
  · rw [hone _ hx, one_mul, sub_self, abs_zero]
    refine mul_nonneg hC ?_
    exact add_nonneg (add_nonneg
      (mul_nonneg (Real.exp_pos _).le (reconstructionCollarWeight_nonneg _ _ _))
      (by split_ifs <;> norm_num))
      (div_nonneg (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hR.le)
  · have he : χ x * g x - g x = -(1 - χ x) * g x := by ring
    rw [he, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr (hb x).2)]
    have reconstructionErrorWeight_ge_one : 1 ≤ reconstructionErrorWeight H T δ R x := by
      classical
      have hcol : 0 ≤ Real.exp 1 * reconstructionCollarWeight H δ (x.2.1 0) :=
        mul_nonneg (Real.exp_pos _).le (reconstructionCollarWeight_nonneg _ _ _)
      have hsp : 0 ≤ reconstructionSpatialWeight (x.2.2 0) / R :=
        div_nonneg (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hR.le
      unfold reconstructionErrorWeight
      by_cases ht : T - δ < x.1
      · rw [ite_eq_left ht]
        linarith only [hcol, hsp]
      · rw [ite_eq_right ht, add_zero]
        have htu := le_of_not_gt ht
        by_cases hl : H.lo + δ ≤ x.2.1 0
        · by_cases hh : x.2.1 0 ≤ H.hi - δ
          · have hd : 1 ≤ reconstructionSpatialWeight (x.2.2 0) / R :=
              (le_div_iff₀ hR).mpr (by
                simpa using (lt_of_not_ge
                  (fun hs => hx ((mem_reconstructionTrim H a T δ R x).mpr ⟨hax, htu, hl, hh, hs⟩))).le.trans (abs_le_reconstructionSpatialWeight _))
            linarith
          · have hd : -1 ≤ (x.2.1 0 - H.hi) / δ :=
              (le_div_iff₀ hδ).mpr (by linarith)
            have he : 1 ≤ Real.exp 1 * Real.exp ((x.2.1 0 - H.hi) / δ) := by
              rw [← Real.exp_add]
              exact Real.one_le_exp_iff.mpr (by linarith only [hd])
            have hn := mul_nonneg (Real.exp_pos 1).le
              (Real.exp_pos ((H.lo - x.2.1 0) / δ)).le
            unfold reconstructionCollarWeight
            linarith
        · have hd : -1 ≤ (H.lo - x.2.1 0) / δ :=
            (le_div_iff₀ hδ).mpr (by linarith)
          have he : 1 ≤ Real.exp 1 * Real.exp ((H.lo - x.2.1 0) / δ) := by
            rw [← Real.exp_add]
            exact Real.one_le_exp_iff.mpr (by linarith only [hd])
          have hn := mul_nonneg (Real.exp_pos 1).le
            (Real.exp_pos ((x.2.1 0 - H.hi) / δ)).le
          unfold reconstructionCollarWeight
          linarith
    exact ((mul_le_of_le_one_left (abs_nonneg _) (by linarith only [(hb x).1])).trans (hgb x)).trans (le_mul_of_one_le_right hC
      reconstructionErrorWeight_ge_one)

open TheoremA
open scoped ENNReal

/-! # Actual Green estimates for the three source localization errors -/

/-- Every Green source time is strictly later than its pole time. -/
theorem reconstruction_green_ae_time_gt H
    K (T : ℝ)
    e :
    ∀ᵐ p ∂stripGreenOfKernel H K T e, e.1.time < p.time := by
  apply (ae_map_iff (measurable_elapsedPhysicalPoint _ _).aemeasurable
    (measurableSet_lt measurable_const continuous_time.measurable)).2
  exact Eventually.of_forall fun q => lt_add_of_pos_right _ q.1.2.1

/-- The proper spatial weight is integrable against the actual finite Green measure. -/
theorem reconstruction_green_spatial_integrable
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) e :
    Integrable (fun p => reconstructionSpatialWeight (p.position 0))
      (stripGreenOfKernel H E.2 T e) := by
  refine ⟨(reconstructionSpatialWeight_smooth.continuous.comp
    ((continuous_apply 0).comp continuous_position)).measurable.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun p => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).mpr ?_⟩
  exact lt_of_le_of_lt
    (reconstruction_green_spatial_weight_bound hlam hLam A H E hE T e)
    ENNReal.ofReal_lt_top

/-- The exponential velocity collar is integrable even though its ambient extension grows. -/
theorem reconstruction_green_collar_integrable H
    K (T : ℝ)
    e {δ} (hδ : 0 < δ) :
    Integrable (fun p => reconstructionCollarWeight H δ (p.velocity 0))
      (stripGreenOfKernel H K T e) := by
  have hm : Continuous (fun p : Point => reconstructionCollarWeight H δ (p.velocity 0)) :=
    (reconstructionCollarWeight_smooth H δ).continuous.comp
      ((continuous_apply 0).comp continuous_velocity)
  apply (integrable_const (2 : ℝ)).mono' hm.measurable.aestronglyMeasurable
  filter_upwards [stripGreenOfKernel_ae_mem_stripPast H K T e] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (reconstructionCollarWeight_nonneg _ _ _)]
  exact reconstructionCollarWeight_le_two H hδ ⟨hp.2.1.le, hp.2.2.le⟩

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
  (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E)
include hlam hLam hE

/-- Integrated localization error, with no unspecified analytic estimate. -/
theorem reconstruction_green_error_integral_bound (T : ℝ) e
    {δ R} (hδ : 0 < δ) (hR : 0 < R) :
    ∫ p, reconstructionErrorWeight H T δ R
        (KineticPoint.equivProd 1 (sectionTwoPoint p)) ∂stripGreenOfKernel H E.2 T e ≤
      Real.exp 1 * (2 * δ ^ 2 / lam) + δ +
        (Real.exp ((max |H.lo| |H.hi| + 1) * (T - e.1.time)) *
          reconstructionSpatialWeight (e.1.position 0)) / R := by
  classical
  have hc := reconstruction_green_collar_integrable H E.2 T e hδ
  have ht : Integrable (fun p : Point => if T - δ < p.time then (1 : ℝ) else 0)
      (stripGreenOfKernel H E.2 T e) := by
    have hm : Measurable (fun p : Point => if T - δ < p.time then (1 : ℝ) else 0) :=
      measurable_const.piecewise (measurableSet_lt measurable_const continuous_time.measurable)
        measurable_const
    apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    exact Eventually.of_forall fun p => by split_ifs <;> norm_num
  change (∫ p, Real.exp 1 * reconstructionCollarWeight H δ (p.velocity 0) +
    (if T - δ < p.time then (1 : ℝ) else 0) + reconstructionSpatialWeight (p.position 0) / R
      ∂stripGreenOfKernel H E.2 T e) ≤ _
  have hadd₁ := integral_add (hc.const_mul (Real.exp 1)) ht
  have hadd₂ := integral_add ((hc.const_mul (Real.exp 1)).add ht) ((reconstruction_green_spatial_integrable hlam hLam A H E hE T e).div_const R)
  simp only [Pi.add_apply] at hadd₁ hadd₂
  rw [hadd₂, hadd₁, integral_const_mul, integral_div]
  exact add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left
      (by
        have h := reconstruction_green_le_profile hlam hLam A H E hE T e
          (reconstructionCollarWeight H δ) (reconstructionCollarProfile H lam δ) 2 (by norm_num)
          (reconstructionCollarWeight_smooth H δ) (reconstructionCollarWeight_nonneg H δ)
          (fun v hv => reconstructionCollarWeight_le_two H hδ ⟨hv.1.le, hv.2.le⟩)
          (reconstructionCollarProfile_smooth H lam δ)
          (fun v hlo hhi => (reconstructionCollarProfile_bounds H hlam hδ ⟨hlo, hhi⟩).1)
          (reconstructionCollarProfile_operator_le hlam A H hδ)
        exact h.trans (reconstructionCollarProfile_bounds H hlam hδ ⟨e.2.2.1.le, e.2.2.2.le⟩).2) (Real.exp_pos _).le)
      (by
        classical
        let J : Set Point := {p | p.time ∈ Ioo (T - δ) T}
        have hJ : MeasurableSet J := measurableSet_Ioo.preimage continuous_time.measurable
        have heq : (∫ p, (if T - δ < p.time then 1 else 0)
            ∂stripGreenOfKernel H E.2 T e) = (stripGreenOfKernel H E.2 T e).real J := by
          rw [← integral_indicator_one hJ]
          apply integral_congr_ae
          filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T e] with p hp
          simp [J, indicator_apply, mem_ofPred, mem_Ioo, and_iff_left hp.1, Pi.one_apply]
        rw [heq]
        have hm := stripGreenOfKernel_timeMarginal H E.2 T e (Ioo (T - δ) T) measurableSet_Ioo
        have hv : volume (Ioo (T - δ) T) = ENNReal.ofReal δ := by simp
        rw [hv] at hm
        simpa only [Measure.real, ENNReal.toReal_ofReal hδ.le] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hm))
    (div_le_div_of_nonneg_right
      (by
        have h := reconstruction_green_spatial_weight_bound hlam hLam A H E hE T e
        rw [← ofReal_integral_eq_lintegral_ofReal
          (reconstruction_green_spatial_integrable hlam hLam A H E hE T e)
          (Eventually.of_forall fun p => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)] at h
        exact (ENNReal.ofReal_le_ofReal_iff (by
          unfold reconstructionSpatialWeight
          positivity)).mp h) hR.le)

/-- A pointwise source approximation gives an explicit actual potential approximation. -/
theorem reconstruction_green_potential_error T a e
    (ha : a ≤ e.1.time) (g f : BoundedBorel Point) C (hC : 0 ≤ C)
    {δ R ε} (hδ : 0 < δ) (hR : 0 < R) (hε : 0 ≤ ε)
    (hgf : ∀ p, a ≤ p.time → |g p - f p| ≤ ε + C * reconstructionErrorWeight H T δ R
      (KineticPoint.equivProd 1 (sectionTwoPoint p))) :
    |stripPotentialOfKernel H E.2 T g e - stripPotentialOfKernel H E.2 T f e| ≤
      ε * (T - e.1.time) + C * (Real.exp 1 * (2 * δ ^ 2 / lam) + δ +
        (Real.exp ((max |H.lo| |H.hi| + 1) * (T - e.1.time)) *
          reconstructionSpatialWeight (e.1.position 0)) / R) := by
  have hi :
    Integrable (fun p => reconstructionErrorWeight H T δ R
    (KineticPoint.equivProd 1 (sectionTwoPoint p))) (stripGreenOfKernel H E.2 T e) := by
    classical
    have ht : Integrable (fun p : Point => if T - δ < p.time then (1 : ℝ) else 0)
        (stripGreenOfKernel H E.2 T e) := by
      have hm : Measurable (fun p : Point => if T - δ < p.time then (1 : ℝ) else 0) :=
        measurable_const.piecewise (measurableSet_lt measurable_const continuous_time.measurable)
          measurable_const
      apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      exact Eventually.of_forall fun p => by split_ifs <;> norm_num
    exact (((reconstruction_green_collar_integrable H E.2 T e hδ).const_mul
      (Real.exp 1)).add ht).add
        ((reconstruction_green_spatial_integrable hlam hLam A H E hE T e).div_const R)
  have hh := norm_integral_le_of_norm_le ((integrable_const ε).add (hi.const_mul C))
    (f := fun p => g p - f p) (by
      filter_upwards [reconstruction_green_ae_time_gt H E.2 T e] with p hp
      simpa only [Real.norm_eq_abs, Pi.add_apply] using! hgf p (ha.trans hp.le))
  rw [integral_sub (stripGreen_integrable_boundedBorel H E.2 T e g)
    (stripGreen_integrable_boundedBorel H E.2 T e f), Real.norm_eq_abs] at hh
  simp only [Pi.add_apply] at hh
  rw [integral_add (integrable_const ε) (hi.const_mul C), integral_const,
    integral_const_mul, smul_eq_mul] at hh
  have hm : (stripGreenOfKernel H E.2 T e).real univ ≤ T - e.1.time := by
    simpa [Measure.real, ENNReal.toReal_ofReal (sub_pos.mpr (WithTop.coe_lt_coe.mp e.2.1)).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (stripGreenOfKernel_finite_time_mass H E.2 T e)
  exact hh.trans (add_le_add
    (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hm hε)
    (mul_le_mul_of_nonneg_left
      (reconstruction_green_error_integral_bound hlam hLam A H E hE T e hδ hR) hC))

end

/-! # Continuity of the actual bounded continuous-source potential -/

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
  (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E)
include hlam hLam hE

/-- Smooth compact native sources yield continuous physical potentials on the open strip. -/
theorem reconstruction_compact_potential_continuousOn T {sMinus}
    f
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ reconstructionSourceDomain H sMinus T) :
    ContinuousOn (fun p => duhamelPotential E.2 T (f ∘ KineticPoint.equivProd 1)
      (sectionTwoPoint p)) (stripPast H T) := by
  have hcont :
    ContinuousOn (duhamelPotential E.2 T (f ∘ KineticPoint.equivProd 1))
    (evolutionPastClosedCylinder (intervalDomain H) (fun _ => 0) T) := by
    let g := f ∘ KineticPoint.equivProd 1
    have hgc := hc.comp_homeomorph (KineticPoint.homeomorphProd 1)
    have hgU : tsupport g ⊆ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T := by
      intro p hp
      have hx := hs ((tsupport_comp_subset_preimage f
        (KineticPoint.homeomorphProd 1).continuous) hp)
      change sMinus < p.time ∧ p.time < T ∧ p.position 0 ∈ H.carrier at hx
      refine ⟨hx.2.1, ?_⟩
      apply PDE.mem_translateSet_iff_sub_mem.mpr
      simpa [sub_zero, intervalDomain, PDE.mem_oneDimensionalAxisBox_iff, PDE.vecOneCoordinate,
        Interval.carrier] using hx.2.2
    classical
    let D := evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T
    let U := (KineticPoint.equivProd 1).symm ⁻¹' D
    have hgcont := hf.continuous.comp (KineticPoint.homeomorphProd 1).continuous
    obtain ⟨χ, hχ, hc, hs, hb, hone⟩ := HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.exists_smooth_cutoff
      (hgc.isCompact.image (KineticPoint.homeomorphProd 1).continuous)
      ((isOpen_duhamelCylinder
        (γ := fun _ => 0) (isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H))
        continuous_const T).preimage (KineticPoint.homeomorphProd 1).symm.continuous)
      (by
        rintro x ⟨p, hp, rfl⟩
        exact hgU hp)
    let c := χ ∘ KineticPoint.equivProd 1
    obtain ⟨B, hB⟩ := hgcont.bounded_above_of_compact_support hgc
    let C := max B 0
    have hC : 0 ≤ C := le_max_right _ _
    have hgb : ∀ p, |g p| ≤ C := by
      intro p
      exact (hB p).trans (le_max_left _ _)
    let f : BoundedBorel Point := ⟨g, hgcont.measurable, ⟨C, hC, hgb⟩⟩
    let b : BoundedBorel Point := ⟨fun p => C * c p,
      measurable_const.mul (hχ.continuous.comp (KineticPoint.homeomorphProd 1).continuous).measurable, ⟨C, hC, fun p => by
        change |C * χ (KineticPoint.equivProd 1 p)| ≤ C
        rw [abs_mul, abs_of_nonneg hC, abs_of_nonneg (hb _).1]
        exact mul_le_of_le_one_right hC (hb _).2⟩⟩
    have hb0 : ∀ p, 0 ≤ b p := fun p => mul_nonneg hC (hb _).1
    have hfb0 : ∀ p, 0 ≤ (f + b) p := by
      intro p
      change 0 ≤ g p + C * c p
      by_cases hp : g p = 0
      · rw [hp, zero_add]
        exact hb0 p
      · have hcp : c p = 1 := hone _ ⟨p, subset_tsupport _ hp, rfl⟩
        rw [hcp, mul_one]
        linarith only [neg_abs_le (g p), hgb p]
    have hbs : ContDiff ℝ (⊤ : ℕ∞) (rawLift b) := contDiff_const.mul hχ
    have hbc : HasCompactSupport b := (hc.comp_homeomorph (KineticPoint.homeomorphProd 1)).mul_left
    have hbD : tsupport b ⊆ D :=
      (tsupport_mul_subset_right).trans (by
        intro p hp
        exact hs ((tsupport_comp_subset_preimage χ
          (KineticPoint.homeomorphProd 1).continuous) hp))
    have hcont u hu0
        hus huc
        huD := by
      obtain ⟨-, -, -, -, -, hcont, -⟩ :=
        kinetic_duhamel (by omega) (intervalDomain_admissible H) (zeroCurve_piecewiseC1 1)
          hlam hLam one_pos (evolutionCoefficient A.a) (evolutionCoefficient_smooth A)
          (evolutionCoefficient_symmetric A.a) (evolutionCoefficient_bounds A)
          (identityDrift 1) (identityDrift_smooth 1) (identityDrift_bounds 1)
          E.1 E.2 hE T u hu0 hus huc huD
      exact hcont
    apply ((hcont (f + b) hfb0 (hf.add hbs) (hgc.add hbc) ((tsupport_add _ _).trans (union_subset hgU hbD))).sub (hcont b hb0 hbs hbc hbD)).congr
    intro p _
    have hs := strip_duhamel_sub H E.2 (f + b) b p T
    rw [add_sub_cancel_right] at hs
    exact hs
  apply hcont.comp (continuous_sectionTwoPoint 1).continuousOn
  intro p hp
  refine ⟨hp.1.le, subset_closure ?_⟩
  apply PDE.mem_translateSet_iff_sub_mem.mpr
  simpa [sub_zero, intervalDomain, PDE.mem_oneDimensionalAxisBox_iff, PDE.vecOneCoordinate,
    sectionTwoPoint, Interval.carrier] using hp.2

/-- Continuity on each bounded position window with a positive lower-time margin follows
from explicit uniform compact-source approximation. -/
theorem reconstruction_source_potential_continuousOn_window sMinus a T R₀ (ha : sMinus < a)
    g
    (hg : ContinuousOn (fun x => g (sectionTwoPoint ((KineticPoint.equivProd 1).symm x)))
      (reconstructionSourceDomain H sMinus T)) :
    ContinuousOn (stripSourcePotential H E.2 T g)
      {p | a ≤ p.time ∧ p ∈ stripPast H T ∧ |p.position 0| ≤ R₀} := by
  classical
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hr n : 0 < r n := by positivity
  have hR (n : ℕ) : 0 < (n : ℝ) + 1 := by positivity
  obtain ⟨C, hC, hgb⟩ := g.exists_bound
  choose f hf hc hs hclose using fun n => exists_reconstruction_compact_source_approx
    H sMinus a T ha (hr n) (hR n) (hr n)
    (fun x => g (sectionTwoPoint ((KineticPoint.equivProd 1).symm x))) hg C hC
    (fun x => hgb _)
  have hfc n := (hf n).continuous
  have hfb n : ∃ B, 0 ≤ B ∧ ∀ x, |f n x| ≤ B := by
    obtain ⟨B, hB⟩ := (hfc n).bounded_above_of_compact_support (hc n)
    refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
    exact (hB x).trans (le_max_left _ _)
  let G n : BoundedBorel Point :=
    ⟨fun p => f n (KineticPoint.equivProd 1 (sectionTwoPoint p)),
      (hfc n).measurable.comp
        ((KineticPoint.homeomorphProd 1).continuous.comp
          (continuous_sectionTwoPoint 1)).measurable, by
      obtain ⟨B, hB, hb⟩ := hfb n
      exact ⟨B, hB, fun p => hb _⟩⟩
  let F n p :=
    duhamelPotential E.2 T (f n ∘ KineticPoint.equivProd 1) (sectionTwoPoint p)
  have hF n :=
    reconstruction_compact_potential_continuousOn hlam hLam A H E hE T
      (f n) (hf n) (hc n) (hs n)
  have hFG n e :
      stripPotentialOfKernel H E.2 T (G n) e = F n e.1 := by
    rw [← stripSourcePotential_eq_green]
    congr 1
  let Q := Real.exp ((max |H.lo| |H.hi| + 1) * (T - a)) * (2 * Real.exp R₀)
  let b n := r n * (T - a) + C *
    (Real.exp 1 * (2 * r n ^ 2 / lam) + r n + Q * r n)
  have hbd (n : ℕ) (p : Point)
      (hp : a ≤ p.time ∧ p ∈ stripPast H T ∧ |p.position 0| ≤ R₀) :
      |stripSourcePotential H E.2 T g p - F n p| ≤ b n := by
    have herr := reconstruction_green_potential_error hlam hLam A H E hE T a
      ⟨p, WithTop.coe_lt_coe.mpr hp.2.1.1, hp.2.1.2⟩ hp.1
      g (G n) C hC (hr n) (hR n) (hr n).le (fun z hz => by
        have hh := hclose n (KineticPoint.equivProd 1 (sectionTwoPoint z)) hz
        rw [Equiv.symm_apply_apply, sectionTwoPoint_involutive] at hh
        simpa only [G, abs_sub_comm] using hh)
    rw [hFG] at herr
    rw [← stripSourcePotential_eq_green] at herr
    have hx := abs_le.mp hp.2.2
    have hQ : Real.exp ((max |H.lo| |H.hi| + 1) * (T - p.time)) *
        reconstructionSpatialWeight (p.position 0) ≤ Q :=
      mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sub_le_sub_left hp.1 T) (by
          bound))) (by
        unfold reconstructionSpatialWeight
        linarith only [Real.exp_le_exp.mpr hx.2, Real.exp_le_exp.mpr (neg_le.mp hx.1)]) (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (Real.exp_pos _).le
    apply herr.trans
    change _ ≤ b n
    dsimp only [b]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (sub_le_sub_left hp.1 T) (hr n).le
    · apply mul_le_mul_of_nonneg_left _ hC
      apply add_le_add (le_refl _)
      simpa only [r, div_eq_mul_inv, one_mul] using
        div_le_div_of_nonneg_right hQ (hR n).le
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hb0 : Tendsto b atTop (𝓝 0) := by
    simpa using
      (hr0.mul_const (T - a)).add
        ((((hr0.pow 2).const_mul 2).div_const lam).const_mul (Real.exp 1) |>.add hr0 |>.add
          (hr0.const_mul Q) |>.const_mul C)
  have hu : TendstoUniformlyOn F (stripSourcePotential H E.2 T g) atTop
      {p | a ≤ p.time ∧ p ∈ stripPast H T ∧ |p.position 0| ≤ R₀} := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hb0.eventually (gt_mem_nhds hε)] with n hn
    intro p hp
    exact (hbd n p hp).trans_lt hn
  exact hu.continuousOn (Eventually.of_forall fun n =>
    (hF n).mono (fun p hp => hp.2.1)).frequently

/-- The actual bounded-source potential is continuous at every strictly interior strip point.
Only continuity of the source on the open strip is required. -/
theorem reconstruction_source_potential_continuousOn sMinus T g
    (hg : ContinuousOn (fun x => g (sectionTwoPoint ((KineticPoint.equivProd 1).symm x)))
      (reconstructionSourceDomain H sMinus T)) :
    ContinuousOn (stripSourcePotential H E.2 T g) (reconstructionStrip H sMinus T) := by
  intro p hp
  let a := (sMinus + p.time) / 2
  let R := |p.position 0| + 1
  have hR : |p.position 0| < R := by linarith
  have hc := reconstruction_source_potential_continuousOn_window hlam hLam A H E hE
    sMinus a T R (by dsimp [a]; linarith only [hp.1]) g hg
  refine (hc.continuousAt ?_).continuousWithinAt
  exact Filter.mem_of_superset ((((isOpen_lt continuous_const continuous_time).inter
    (isOpen_stripPast H T)).inter (isOpen_lt (((continuous_apply 0).comp continuous_position).abs) continuous_const)).mem_nhds
      ⟨⟨(by dsimp [a]; linarith only [hp.1]), hp.2⟩, hR⟩) (fun q hq => ⟨hq.1.1.le, hq.1.2, hq.2.le⟩)

end

open Parabolic

/-! # Physical C112 jets in packed evolution coordinates

The packed coordinates have order `(time, velocity, position)`. These lemmas use
the physical slice derivatives directly, without imposing second position derivatives.
-/

/-- Convert a packed native point to the physical `(time, position, velocity)` point. -/
def reconstructionPhysicalPoint (x : EvolutionVec 1) : Point :=
  ⟨timeCoord 1 x, transportedCoord 1 x, diffusedCoord 1 x⟩

/-- The physical unpacking map is continuous. -/
theorem continuous_reconstructionPhysicalPoint : Continuous reconstructionPhysicalPoint :=
  TheoremA.continuous_sectionTwoPoint 1 |>.comp (evolutionHomeomorph 1).continuous

private theorem physical_time_line x t :
    reconstructionPhysicalPoint (x + t • basisT) =
      ⟨timeCoord 1 x + t, transportedCoord 1 x, diffusedCoord 1 x⟩ := by
  simp [reconstructionPhysicalPoint, basisT]

private theorem physical_velocity_line x i (t : ℝ) :
    reconstructionPhysicalPoint (x + t • basisV i) =
      ⟨timeCoord 1 x, transportedCoord 1 x,
        diffusedCoord 1 x + t • PDE.basisVec i⟩ := by
  simp [reconstructionPhysicalPoint, basisV, PDE.basisVec]

private theorem physical_position_line x i (t : ℝ) :
    reconstructionPhysicalPoint (x + t • basisZ i) =
      ⟨timeCoord 1 x, transportedCoord 1 x + t • PDE.basisVec i,
        diffusedCoord 1 x⟩ := by
  simp [reconstructionPhysicalPoint, basisZ, PDE.basisVec]

section
variable {phi : Point → ℝ} {D : Set Point} (hphi : IsKineticC112On phi D) {x : EvolutionVec 1}
  (hx : reconstructionPhysicalPoint x ∈ D)
include hphi hx

/-- The physical time slice supplies the packed time line derivative. -/
theorem reconstruction_time_hasLineDerivAt :
    HasLineDerivAt ℝ (phi ∘ reconstructionPhysicalPoint)
      (kineticTimeDerivative phi (reconstructionPhysicalPoint x)) x basisT := by
  have h := (hphi.timeSlice_hasDerivAt hx).comp_of_eq 0
    ((hasDerivAt_id (0 : ℝ)).const_add (timeCoord 1 x))
    (by simp [reconstructionPhysicalPoint])
  unfold HasLineDerivAt
  simp [Function.comp_def, physical_time_line]
  simpa only [Function.comp_def, mul_one, reconstructionPhysicalPoint] using! h

/-- Differentiating a physical velocity gradient entry gives the actual Hessian entry. -/
theorem reconstruction_hessian_hasLineDerivAt i j :
    HasLineDerivAt ℝ
      (fun y => kineticVelocityGradient phi (reconstructionPhysicalPoint y) i)
      (kineticVelocityHessian phi (reconstructionPhysicalPoint x) j i) x (basisV j) := by
  let p := reconstructionPhysicalPoint x
  have hg : DifferentiableAt ℝ (PDE.classicalGradient (fun v => phi ⟨p.time, p.position, v⟩)) p.velocity := by
    apply differentiableAt_pi.mpr
    intro k
    exact ((hphi.velocitySlice_contDiffAt hx).fderiv_right (m := 1) (by norm_num)
      |>.differentiableAt (by norm_num)).clm_apply (differentiableAt_const (PDE.basisVec k))
  unfold HasLineDerivAt
  simp [physical_velocity_line]
  exact (hasFDerivAt_pi'.mp hg.hasFDerivAt i).hasLineDerivAt (PDE.basisVec j)

end

/-! # Weak forcing of physical C112 tests

The forcing is the literal scalar kinetic operator. The directional-jet identity
discharges the weak equation without requiring extra transported derivatives.
-/

/-- A physical C112 test satisfies its actual weak equation in packed coordinates. -/
theorem reconstruction_test_isWeakTransportedSolution {lam Lam}
    (A : SmoothAutonomous lam Lam) {D : Set Point} (hD : IsOpen D)
    {phi : Point → ℝ} (hphi : IsKineticC112On phi D) :
    IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1)
      (reconstructionPhysicalPoint ⁻¹' D) (phi ∘ reconstructionPhysicalPoint)
      (forwardScalarOperator A.a phi ∘ reconstructionPhysicalPoint) := by
  have hc {f : Point → ℝ} (hf : ContinuousOn f D) :=
    hf.comp continuous_reconstructionPhysicalPoint.continuousOn (fun _ hx => hx)
  have hV i :=
    hc ((continuous_apply i).comp_continuousOn hphi.continuousOn_kineticVelocityGradient)
  have hZ i :=
    hc ((continuous_apply i).comp_continuousOn hphi.continuousOn_kineticPositionGradient)
  refine ⟨(hc hphi.continuousOn).locallyIntegrableOn (hD.preimage continuous_reconstructionPhysicalPoint).measurableSet, ?_⟩
  intro ψ hψ hcompact hs
  have h := integral_transportedAdjoint_of_anisotropic_jets
    (evolutionCoefficient A.a) (identityDrift 1) (evolutionCoefficient_smooth A)
    (identityDrift_smooth 1) (phi ∘ reconstructionPhysicalPoint)
    (kineticTimeDerivative phi ∘ reconstructionPhysicalPoint)
    (fun i x => kineticVelocityGradient phi (reconstructionPhysicalPoint x) i)
    (fun i x => kineticPositionGradient phi (reconstructionPhysicalPoint x) i)
    (fun i j x => kineticVelocityHessian phi (reconstructionPhysicalPoint x) j i)
    (hc hphi.continuousOn) (hc hphi.continuousOn_kineticTimeDerivative)
    hV hZ (fun (i j) => hc ((continuous_apply i).comp_continuousOn
      ((continuous_apply j).comp_continuousOn hphi.continuousOn_kineticVelocityHessian)))
    (fun _ hx => reconstruction_time_hasLineDerivAt hphi hx)
    (fun i _ hx => by
        unfold HasLineDerivAt
        simp [Function.comp_def, physical_velocity_line]
        exact ((hphi.velocitySlice_contDiffAt hx).differentiableAt (by norm_num)).hasFDerivAt
          |>.hasLineDerivAt (PDE.basisVec i))
    (fun i _ hx => by
        unfold HasLineDerivAt
        simp [Function.comp_def, physical_position_line]
        exact ((hphi.positionSlice_contDiffAt hx).differentiableAt (by norm_num)).hasFDerivAt
          |>.hasLineDerivAt (PDE.basisVec i))
    (fun i j _ hx => reconstruction_hessian_hasLineDerivAt hphi hx i j)
    ψ hψ hcompact hs
  refine h.trans (integral_congr_ae (Filter.Eventually.of_forall ?_))
  intro x
  simp only [Fin.sum_univ_one, evolutionCoefficient, identityDrift,
    Function.comp_def, forwardScalarOperator, reconstructionPhysicalPoint, id_eq]
  ring

/-! # The actual homogeneous reconstruction in distributions

Both weak equations have the same literal forcing on the finite strip. Their
difference therefore has a homogeneous smooth representative by
Hörmander's theorem. Almost-everywhere equality is not asserted to be pointwise equality.
-/

private theorem source_congr {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    {U} (hU : IsOpen U) {u g f}
    (hu : IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) U u g)
    (hg : EqOn g f U) :
    IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) U u f := by
  refine ⟨hu.1, ?_⟩
  intro ψ hψ hc hs
  refine (hu.2 ψ hψ hc hs).trans (setIntegral_congr_fun hU.measurableSet ?_)
  intro x hx
  change g x * ψ x = _
  rw [hg hx]

/-! # Pointwise identification of the actual homogeneous reconstruction

Continuity of the actual source potential upgrades the smooth representative's AE equality
on the open strip. No representative or classical source solver is an input hypothesis.
-/

section
variable {lam Lam : ℝ}

/-- The actual negative-operator source is continuous in native product coordinates. -/
theorem reconstruction_source_continuousOn (A : SmoothAutonomous lam Lam) H
    sMinus T (phi : Point → ℝ)
    (hphi : IsKineticC112On phi (reconstructionStrip H sMinus T))
    (g : BoundedBorel Point)
    (hg : ∀ p ∈ reconstructionStrip H sMinus T, g p = -forwardScalarOperator A.a phi p) :
    ContinuousOn (fun x => g (sectionTwoPoint ((KineticPoint.equivProd 1).symm x)))
      (reconstructionSourceDomain H sMinus T) := by
  apply (((continuousOn_forwardScalarOperator A hphi).neg).congr hg).comp ((continuous_sectionTwoPoint 1).comp
    (KineticPoint.homeomorphProd 1).symm.continuous).continuousOn
  intro x hx
  exact hx

/-- An actual bounded-source reconstruction has a smooth homogeneous representative with
pointwise equality at every strictly interior source point. -/
theorem exists_reconstruction_smooth_pointwise
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (sMinus T : ℝ) (phi : Point → ℝ) (hphi : IsKineticC112On phi (reconstructionStrip H sMinus T))
    (hb : ∃ M, ∀ p ∈ reconstructionStrip H sMinus T,
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M) :
    ∃ (g : BoundedBorel Point) (f : EvolutionVec 1 → ℝ),
      (∀ p ∈ reconstructionStrip H sMinus T, g p = -forwardScalarOperator A.a phi p) ∧
      (∀ p ∉ reconstructionStrip H sMinus T, g p = 0) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) f
        (reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T) ∧
      EqOn (stripReconstructionCandidate H E.2 T phi g ∘ reconstructionPhysicalPoint) f
        (reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T) ∧
      ∀ x ∈ reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T,
        transportedOperator (evolutionCoefficient A.a) (identityDrift 1) f x = 0 := by
  obtain ⟨g, f, hg, hg0, hf, hae, heq⟩ :
    ∃ (g : BoundedBorel Point) (f : EvolutionVec 1 → ℝ),
    (∀ p ∈ reconstructionStrip H sMinus T, g p = -forwardScalarOperator A.a phi p) ∧
    (∀ p ∉ reconstructionStrip H sMinus T, g p = 0) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) f
      (reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T) ∧
    (stripReconstructionCandidate H E.2 T phi g ∘ reconstructionPhysicalPoint)
      =ᵐ[volume.restrict
        (reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T)] f ∧
    ∀ x ∈ reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T,
      transportedOperator (evolutionCoefficient A.a) (identityDrift 1) f x = 0 := by
    obtain ⟨g, hg, hg0⟩ := exists_bounded_reconstruction_source A H sMinus T phi hphi hb
    obtain ⟨f, hf, hae, heq⟩ := homogeneous_weak_smooth_solution hlam A
      ((isOpen_reconstructionStrip H sMinus T).preimage continuous_reconstructionPhysicalPoint)
      (by
        let U := reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T
        have hw := (isWeakTransportedSolution_comp_iff (evolutionCoefficient A.a)
          (identityDrift 1) _ _ _).mpr (by
              obtain ⟨C, hC, hg⟩ := (nativeStripSource g).exists_bound
              exact duhamel_bounded_isKineticWeakTransportedSolution (intervalDomain_admissible H)
                (intervalDomain_measurable H) continuous_const (evolutionCoefficient A.a)
                (identityDrift 1) E.1 E.2 hE (evolutionCoefficient_smooth A)
                (evolutionCoefficient_symmetric A.a) (identityDrift_smooth 1)
                (nativeStripSource g) (nativeStripSource g).measurable C hC hg T)
        have hsub : U ⊆ evolutionHomeomorph 1 ⁻¹'
            evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T := by
          intro x hx
          refine ⟨hx.2.1, ?_⟩
          rw [movingDomain, PDE.mem_translateSet_iff_sub_mem, sub_zero, intervalDomain,
            PDE.mem_oneDimensionalAxisBox_iff]
          exact hx.2.2
        refine weak_same_source_sub A (reconstruction_test_isWeakTransportedSolution A
          (isOpen_reconstructionStrip H sMinus T) hphi) (source_congr A ((isOpen_reconstructionStrip H sMinus T).preimage
          continuous_reconstructionPhysicalPoint) (weak_solution_restrict A hsub hw) ?_)
        intro x hx
        change -g (reconstructionPhysicalPoint x) = _
        rw [hg _ hx, neg_neg]
        rfl)
    exact ⟨g, f, hg, hg0, hf, hae, heq⟩
  exact ⟨g, f, hg, hg0, hf,
    by
      exact Measure.eqOn_open_of_ae_eq hae
        ((isOpen_reconstructionStrip H sMinus T).preimage continuous_reconstructionPhysicalPoint)
        ((hphi.continuousOn.sub
          (reconstruction_source_potential_continuousOn hlam hLam A H E hE
            sMinus T g (reconstruction_source_continuousOn A H sMinus T phi hphi g hg))).comp continuous_reconstructionPhysicalPoint.continuousOn (fun _ hx => hx)) hf.continuousOn, heq⟩

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
