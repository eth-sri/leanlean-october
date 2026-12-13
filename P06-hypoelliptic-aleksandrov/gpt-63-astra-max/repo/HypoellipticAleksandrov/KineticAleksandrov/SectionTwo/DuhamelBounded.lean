module

public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.Uniqueness
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Absolute-time Duhamel integrals without default evolution queries -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory

section
variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}

/-- Integrate a source at the terminal time of a valid evolution query. -/
def duhamelSourceIntegral
    (K : MovingFiberKernel Ω γ) (g : KineticPoint d → ℝ)
    (q : EvolutionQuery Ω γ) : ℝ :=
  ∫ w, g ⟨q.1.2.1, w.1, w.2⟩ ∂K.master q

/-- The source-time integrand is zero outside the valid starting fiber. -/
def duhamelIntegrand
    (K : MovingFiberKernel Ω γ) (g : KineticPoint d → ℝ)
    (p : KineticPoint d) (r : ℝ) : ℝ := by
  classical
  exact if h : p.time ≤ r ∧ p.position ∈ movingDomain Ω γ p.time then
    duhamelSourceIntegral K g
      ⟨(p.time, (r, (p.position, p.velocity))), h.1, h.2, mem_univ _⟩
  else 0

/-- The Duhamel potential is the absolute-time source integral, extended by zero off the fiber. -/
def duhamelPotential
    (K : MovingFiberKernel Ω γ) (τplus : ℝ) (g : KineticPoint d → ℝ)
    (p : KineticPoint d) : ℝ :=
  ∫ r in Set.Ioc p.time τplus, duhamelIntegrand K g p r

section
variable (K : MovingFiberKernel Ω γ)

section
variable (g : KineticPoint d → ℝ)

variable (hgn : ∀ p, 0 ≤ g p)
include hgn

/-- Nonnegative sources have nonnegative kernel integrals. -/
theorem duhamelSourceIntegral_nonneg (q : EvolutionQuery Ω γ) :
    0 ≤ duhamelSourceIntegral K g q :=
  integral_nonneg (fun w => hgn ⟨q.1.2.1, w.1, w.2⟩)

/-- Contraction bounds each nonnegative source-time kernel integral. -/
theorem duhamelSourceIntegral_le C (hC : 0 ≤ C) (hgb : ∀ p, g p ≤ C)
    (q : EvolutionQuery Ω γ) : duhamelSourceIntegral K g q ≤ C := by
  have hn : ‖duhamelSourceIntegral K g q‖ ≤ C * (K.master q).real univ := by
    apply norm_integral_le_of_norm_le_const
    exact Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hgn _)]
      exact hgb _
  have hm : (K.master q).real univ ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (K.mass_le_one q)
  exact (le_abs_self _).trans (hn.trans (by nlinarith))

/-- The valid-branch source-time integrand is nonnegative. -/
theorem duhamelIntegrand_nonneg (p : KineticPoint d) r :
    0 ≤ duhamelIntegrand K g p r := by
  unfold duhamelIntegrand
  split
  · exact duhamelSourceIntegral_nonneg K g hgn _
  · exact le_rfl

/-- Contraction also bounds the integrand on its zero branch. -/
theorem duhamelIntegrand_le C (hC : 0 ≤ C) (hgb : ∀ p, g p ≤ C)
    (p : KineticPoint d) r : duhamelIntegrand K g p r ≤ C := by
  unfold duhamelIntegrand
  split
  · exact duhamelSourceIntegral_le K g hgn C hC hgb _
  · exact hC

end

section
variable (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
include hΩ hγ

/-- Joint Borel dependence of the source-time integrand uses no default kernel query. -/
theorem measurable_duhamelIntegrand g (hg : Measurable g) :
    Measurable (fun q : KineticPoint d × ℝ => duhamelIntegrand K g q.1 q.2) := by
  classical
  let D : Set (KineticPoint d × ℝ) :=
    {q | q.1.time ≤ q.2 ∧ q.1.position ∈ movingDomain Ω γ q.1.time}
  have hD : MeasurableSet D := by
    have ht : MeasurableSet {q : KineticPoint d × ℝ | q.1.time ≤ q.2} :=
      measurableSet_le (continuous_time.measurable.comp measurable_fst) measurable_snd
    have hp : MeasurableSet {q : KineticPoint d × ℝ | q.1.position - γ q.1.time ∈ Ω} :=
      hΩ.preimage
      ((continuous_position.measurable.comp measurable_fst).sub
        (hγ.measurable.comp (continuous_time.measurable.comp measurable_fst)))
    convert ht.inter hp using 1
    ext q
    simp
    change _ ∧ _ ∈ PDE.translateSet (γ q.1.time) Ω ↔ _
    rw [PDE.mem_translateSet_iff_sub_mem]
  let Q : D → EvolutionQuery Ω γ := fun q =>
    ⟨(q.1.1.time, (q.1.2, (q.1.1.position, q.1.1.velocity))),
      q.2.1, q.2.2, mem_univ _⟩
  have hQ : Measurable Q := by
    apply Measurable.subtype_mk
    exact (continuous_time.measurable.comp measurable_subtype_coe.fst).prodMk
      (measurable_subtype_coe.snd.prodMk
        ((continuous_position.measurable.comp measurable_subtype_coe.fst).prodMk
          (continuous_velocity.measurable.comp measurable_subtype_coe.fst)))
  exact ((show Measurable (duhamelSourceIntegral K g) from by
      have hm : Measurable (fun q : EvolutionQuery Ω γ × EvolutionAmbientState d =>
          g ⟨q.1.1.2.1, q.2.1, q.2.2⟩) := by
        have ht : Measurable (fun q : EvolutionQuery Ω γ × EvolutionAmbientState d =>
            q.1.1.2.1) := measurable_subtype_coe.snd.fst.comp measurable_fst
        convert hg.comp ((KineticPoint.measurable_equivProd_symm d).comp
          (ht.prodMk (measurable_snd.fst.prodMk measurable_snd.snd))) using 1
        rfl
      exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := K.master)).measurable).comp hQ).dite measurable_const hD

/-- The absolute-time Duhamel potential is Borel for every measurable source. -/
theorem measurable_duhamelPotential τplus (g : KineticPoint d → ℝ) (hg : Measurable g) :
    Measurable (duhamelPotential K τplus g) := by
  let D : Set (KineticPoint d × ℝ) := {q | q.1.time < q.2 ∧ q.2 ≤ τplus}
  have hD : MeasurableSet D :=
    (measurableSet_lt (continuous_time.measurable.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hi := ((measurable_duhamelIntegrand K hΩ hγ g hg).indicator hD).stronglyMeasurable
  convert (hi.integral_prod_right' (ν := volume)).measurable using 1
  funext p
  rw [duhamelPotential, ← integral_indicator measurableSet_Ioc]
  rfl

end

/-- Nonnegative bounded sources satisfy the advertised finite-horizon Duhamel estimate. -/
theorem duhamelPotential_nonneg_le τplus
    g (hgn : ∀ p, 0 ≤ g p)
    C (hC : 0 ≤ C) (hgb : ∀ p, g p ≤ C)
    (p : KineticPoint d) (hp : p.time ≤ τplus) :
    0 ≤ duhamelPotential K τplus g p ∧
      duhamelPotential K τplus g p ≤ (τplus - p.time) * C := by
  have hnon : 0 ≤ duhamelPotential K τplus g p :=
    integral_nonneg (duhamelIntegrand_nonneg K g hgn p)
  refine ⟨hnon, ?_⟩
  have hn := norm_integral_le_of_norm_le_const
    (μ := volume.restrict (Ioc p.time τplus)) (Filter.Eventually.of_forall fun r => by
      rw [Real.norm_eq_abs, abs_of_nonneg (duhamelIntegrand_nonneg K g hgn p r)]
      exact duhamelIntegrand_le K g hgn C hC hgb p r)
  unfold duhamelPotential at hnon ⊢
  rw [Real.norm_eq_abs, abs_of_nonneg hnon] at hn
  simpa [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp), mul_comm] using hn

/-- At and after the terminal time the zero-extended potential vanishes. -/
theorem duhamelPotential_eq_zero_of_terminal_le τplus
    g (p : KineticPoint d) (hp : τplus ≤ p.time) :
    duhamelPotential K τplus g p = 0 := by
  rw [duhamelPotential, Ioc_eq_empty_of_le hp, Measure.restrict_empty, integral_zero_measure]

/-- Outside the open starting fiber the zero extension vanishes by definition. -/
theorem duhamelPotential_eq_zero_of_not_mem τplus
    g (p : KineticPoint d)
    (hp : p.position ∉ movingDomain Ω γ p.time) :
    duhamelPotential K τplus g p = 0 := by
  have hz : duhamelIntegrand K g p = 0 := by
    funext r
    exact dite_eq_right (hp ·.2)
  simp [duhamelPotential, hz]

end

end

/-! # Uniform Duhamel bounds for sources with a finite time support window -/

section
variable {d : ℕ}

/-- Source-time integration vanishes outside the source's time support window. -/
theorem duhamelIntegrand_eq_zero_of_time_not_mem {Ω}
    {γ} (K : MovingFiberKernel Ω γ) g
    a b (hgt : ∀ p, p.time ∉ Icc a b → g p = 0)
    (p : KineticPoint d) r (hr : r ∉ Icc a b) :
    duhamelIntegrand K g p r = 0 := by
  unfold duhamelIntegrand
  split
  · unfold duhamelSourceIntegral
    have hf : (fun w : EvolutionAmbientState d => g ⟨r, w.1, w.2⟩) = 0 := by
      funext w
      exact hgt ⟨r, w.1, w.2⟩ hr
    rw [hf]
    simp
  · rfl

/-- Compact spacetime support is contained in a finite absolute-time window. -/
theorem exists_time_window_of_hasCompactSupport
    (g : KineticPoint d → ℝ) (hg : HasCompactSupport g) :
    ∃ a b, a ≤ b ∧ ∀ p, p.time ∉ Icc a b → g p = 0 := by
  have ht := hg.image continuous_time
  obtain ⟨a, ha⟩ := ht.bddBelow
  obtain ⟨b, hb⟩ := ht.bddAbove
  refine ⟨min a b, max a b, min_le_max, ?_⟩
  intro p hp
  apply image_eq_zero_of_notMem_tsupport
  intro hpg
  apply hp
  have hpt : p.time ∈ KineticPoint.time '' tsupport g := ⟨p, hpg, rfl⟩
  exact ⟨(min_le_left a b).trans (ha hpt), (hb hpt).trans (le_max_right a b)⟩

/-- Continuous compact nonnegative sources give a globally bounded Duhamel potential. -/
theorem duhamelPotential_exists_bound {Ω}
    {γ} (K : MovingFiberKernel Ω γ) τplus
    (g : KineticPoint d → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgn : ∀ p, 0 ≤ g p) :
    ∃ C, 0 ≤ C ∧ ∀ p, |duhamelPotential K τplus g p| ≤ C := by
  obtain ⟨C, hC⟩ := hg.bddAbove_range_of_hasCompactSupport hgc
  obtain ⟨a, b, hab, hgt⟩ := exists_time_window_of_hasCompactSupport g hgc
  refine ⟨(b - a) * max C 0, mul_nonneg (sub_nonneg.mpr hab) (le_max_right C 0), ?_⟩
  intro p
  have hnon : 0 ≤ duhamelPotential K τplus g p :=
    integral_nonneg (duhamelIntegrand_nonneg K g hgn p)
  rw [abs_of_nonneg hnon]
  let C₀ := max C 0
  let f := (Icc a b).indicator (fun _ => C₀)
  have hf : Integrable f :=
    (integrableOn_const (C := C₀) (s := Icc a b)
      (by simp)).integrable_indicator measurableSet_Icc
  have hfn : ∀ r, 0 ≤ f r := by
    intro r
    exact indicator_nonneg (fun _ _ => (le_max_right C 0)) r
  have hnorm := norm_integral_le_of_norm_le
    (μ := volume.restrict (Ioc p.time τplus))
    (hf.mono_measure Measure.restrict_le_self) (Filter.Eventually.of_forall (by
      intro r
      by_cases hr : r ∈ Icc a b
      · rw [Real.norm_eq_abs, abs_of_nonneg (duhamelIntegrand_nonneg K g hgn p r)]
        exact (duhamelIntegrand_le K g hgn C₀ (le_max_right C 0) (fun q => (hC (mem_range_self q)).trans (le_max_left C 0)) p r).trans_eq
          (indicator_of_mem hr (fun _ => C₀)).symm
      · rw [duhamelIntegrand_eq_zero_of_time_not_mem K g a b hgt p r hr]
        simp [norm_zero, f, indicator_of_notMem hr, le_refl]))
  calc
    duhamelPotential K τplus g p ≤ ∫ r in Ioc p.time τplus, f r := by
      change |duhamelPotential K τplus g p| ≤ _ at hnorm
      rwa [abs_of_nonneg] at hnorm
    _ ≤ ∫ r, f r := integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall hfn) hf
    _ = (b - a) * C₀ := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const]
      simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]

end

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
