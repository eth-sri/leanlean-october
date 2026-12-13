module

public import HypoellipticAleksandrov.KineticAleksandrov.BoundedBorel
public import HypoellipticAleksandrov.KineticAleksandrov.Occupation.DensityFromTests
public import HypoellipticAleksandrov.Geometry.KineticPointMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open PDE
open MeasureTheory
open scoped ENNReal

section
open Set
/-- Pairing against every real test identifies an integrable nonnegative density exactly. -/
theorem mixture_density_eq_of_pairing {X : Type*} [MeasurableSpace X]
    (mu m : Measure X) [IsFiniteMeasure mu] (g : X → ℝ)
    (hgn : ∀ x, 0 ≤ g x) (hgi : Integrable g m)
    (hpair : ∀ f : X → ℝ, (∫ x, f x * g x ∂m) = ∫ x, f x ∂mu) :
    mu = m.withDensity (fun x => ENNReal.ofReal (g x)) := by
  ext B hB
  have he : (∫ x in B, g x ∂m) = (mu B).toReal := by
    have hh := hpair (B.indicator (fun _ => 1))
    have hi : (fun x => B.indicator (fun _ => 1) x * g x) = B.indicator g := by
      funext x
      by_cases hx : x ∈ B
      · simp only [indicator_of_mem hx, one_mul]
      · simp only [indicator_of_notMem hx, zero_mul]
    rw [hi] at hh
    simpa only [integral_indicator hB,
      integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply hB,
      Measure.restrict_apply MeasurableSet.univ, univ_inter] using hh
  calc
    mu B = ENNReal.ofReal (mu B).toReal :=
      (ENNReal.ofReal_toReal (measure_ne_top mu B)).symm
    _ = ENNReal.ofReal (∫ x in B, g x ∂m) := congrArg ENNReal.ofReal he.symm
    _ = ∫⁻ x in B, ENNReal.ofReal (g x) ∂m :=
      ofReal_integral_eq_lintegral_ofReal hgi.restrict
        (Filter.Eventually.of_forall hgn)
    _ = _ := (withDensity_apply (fun x => ENNReal.ofReal (g x)) hB).symm

/-- Bounded conjugate tests give a sharp measurable nonnegative density with its Lq norm. -/
theorem mixture_density_bound_of_bounded_tests {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (m mu : Measure E)
    [m.IsAddHaarMeasure] [IsFiniteMeasure mu] (q C : ℝ) (hq : 1 < q) (hC : 0 ≤ C)
    (htest : ∀ f : BoundedBorel E,
      MemLp f (ENNReal.ofReal (q / (q - 1))) m → (∀ x, 0 ≤ f x) →
      (∫ x, f x ∂mu) ≤ C * (eLpNorm f (ENNReal.ofReal (q / (q - 1))) m).toReal) :
    ∃ g : E → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x) ∧
      mu = m.withDensity (fun x => ENNReal.ofReal (g x)) ∧
      MemLp g (ENNReal.ofReal q) m ∧ (eLpNorm g (ENNReal.ofReal q) m).toReal ≤ C := by
  have hs : ∀ f : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      tsupport f ⊆ univ → (∀ x, 0 ≤ f x) →
      (∫ x, f x ∂mu) ≤ C *
        (eLpNorm f (ENNReal.ofReal (q / (q - 1))) (m.restrict univ)).toReal := by
    intro f hf hfc _ hfn
    obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf.continuous
    let F : BoundedBorel E := ⟨f, hf.continuous.measurable, max M 0,
      le_max_right _ _, fun x => by
        simpa using (hM x).trans (le_max_left M 0)⟩
    simpa using
      htest F (hf.continuous.memLp_of_hasCompactSupport hfc) hfn
  obtain ⟨_, g, hgm, hgn, hgi, hgp, hgb, _, hpair⟩ :=
    Occupation.exists_density_of_smooth_tests m mu isOpen_univ (by simp) hq hC hs
  simp at hgi hgp hgb hpair
  exact ⟨g, hgm, hgn, mixture_density_eq_of_pairing mu m g hgn hgi hpair, hgp, hgb⟩
end

/-- A measurable coordinate map commutes with multiplication by a pulled-back density. -/
theorem mixture_map_withDensity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure X) (f : X → Y) (hf : Measurable f) (w : Y → ℝ≥0∞)
    (hw : Measurable w) :
    (m.withDensity (w ∘ f)).map f = (m.map f).withDensity w := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg hf]
  change (∫⁻ x, (g ∘ f) x ∂m.withDensity (w ∘ f)) = _
  rw [lintegral_withDensity_eq_lintegral_mul m (hw.comp hf) (hg.comp hf),
    lintegral_withDensity_eq_lintegral_mul (m.map f) hw hg,
    lintegral_map (hw.mul hg) hf]
  rfl

/-- Bounded conjugate tests on kinetic points yield their actual-volume density estimate. -/
theorem mixture_point_density_of_tests (mu : Measure (KineticPoint 1))
    [IsFiniteMeasure mu] (q C : ℝ) (hq : 1 < q) (hC : 0 ≤ C)
    (htest : ∀ f : BoundedBorel (KineticPoint 1),
      MemLp f (ENNReal.ofReal (q / (q - 1))) volume → (∀ x, 0 ≤ f x) →
      (∫ x, f x ∂mu) ≤ C *
        (eLpNorm f (ENNReal.ofReal (q / (q - 1))) volume).toReal) :
    ∃ g : KineticPoint 1 → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x) ∧
      mu = volume.withDensity (fun x => ENNReal.ofReal (g x)) ∧
      MemLp g (ENNReal.ofReal q) volume ∧
      (eLpNorm g (ENNReal.ofReal q) volume).toReal ≤ C := by
  let F := KineticPoint.equivProd 1
  have hm := KineticPoint.measurable_equivProd 1
  have hp : MeasurePreserving F volume volume :=
    KineticPoint.measurePreserving_equivProd 1
  have he : MeasurableEmbedding F := (KineticPoint.homeomorphProd 1).measurableEmbedding
  have : (volume : Measure (Vec 1 × Vec 1)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have : (volume : Measure (ℝ × (Vec 1 × Vec 1))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have ht : ∀ f : BoundedBorel (ℝ × (Vec 1 × Vec 1)),
      MemLp f (ENNReal.ofReal (q / (q - 1))) volume → (∀ x, 0 ≤ f x) →
      (∫ x, f x ∂mu.map F) ≤ C *
        (eLpNorm f (ENNReal.ofReal (q / (q - 1))) volume).toReal := by
    intro f hfp hfn
    have hh := htest (f.pullback F hm) (hfp.comp_measurePreserving hp)
      (fun x => hfn (F x))
    change (∫ x, f (F x) ∂mu) ≤ C *
      (eLpNorm ((↑f) ∘ F) (ENNReal.ofReal (q / (q - 1))) volume).toReal at hh
    rw [he.integral_map f]
    simpa only [eLpNorm_comp_measurePreserving hfp.aestronglyMeasurable hp] using hh
  obtain ⟨g, hgm, hgn, hgd, hgp, hgb⟩ :=
    mixture_density_bound_of_bounded_tests volume (mu.map F) q C hq hC ht
  refine ⟨g ∘ F, hgm.comp hm, fun x => hgn (F x), ?_,
    hgp.comp_measurePreserving hp, ?_⟩
  · apply he.map_injective
    change mu.map F = (volume.withDensity ((fun x => ENNReal.ofReal (g x)) ∘ F)).map F
    rw [mixture_map_withDensity volume F hm _ hgm.ennreal_ofReal, hp.map_eq]
    exact hgd
  · simpa only [eLpNorm_comp_measurePreserving hgp.aestronglyMeasurable hp] using hgb

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
