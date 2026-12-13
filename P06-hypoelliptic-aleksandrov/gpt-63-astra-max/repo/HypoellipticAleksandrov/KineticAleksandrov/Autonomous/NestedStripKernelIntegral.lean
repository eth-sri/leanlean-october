module

public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Bochner integration of measurable measure families -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The actual measure bind obeys Bochner Fubini for an integrable real test. -/
theorem nested_integral_bind {X Y} [MeasurableSpace X] [MeasurableSpace Y]
    (nu : Measure X) [IsFiniteMeasure nu] (k : X → Measure Y) (hk : Measurable k)
    (f : Y → ℝ) (hf : Integrable f (nu.bind k)) :
    (∫ y, f y ∂nu.bind k) = ∫ x, ∫ y, f y ∂k x ∂nu := by
  have heq : (⟨k, hk⟩ ∘ₖ Kernel.const Unit nu) () = nu.bind k := rfl
  have h := Kernel.integral_comp (heq.symm ▸ hf)
  exact h

/-- Mapping starting points before an actual measurable mixture equals precomposing its family. -/
theorem nested_bind_map {X Y Z} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (nu : Measure X) f (hf : Measurable f)
    (k : Y → Measure Z) (hk : Measurable k) :
    (nu.map f).bind k = nu.bind (k ∘ f) := by
  ext B hB
  rw [Measure.bind_apply hB hk.aemeasurable,
    Measure.bind_apply hB (hk.comp hf).aemeasurable]
  exact lintegral_map' ((Measure.measurable_coe hB).comp hk).aemeasurable hf.aemeasurable

section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Restricting an actual measurable measure family remains measurable. -/
theorem nested_measurable_family_restrict
    (k : X → Measure Y) (hk : Measurable k) S (hS : MeasurableSet S) :
    Measurable (fun x => (k x).restrict S) := by
  apply Measure.measurable_measure.mpr
  intro B hB
  rw [funext (fun x => Measure.restrict_apply hB)]
  exact (Measure.measurable_coe (hB.inter hS)).comp hk

/-- Restriction commutes with the actual measurable measure integral. -/
theorem nested_bind_restrict
    (nu : Measure X) (k : X → Measure Y) (hk : Measurable k)
    S (hS : MeasurableSet S) :
    (nu.bind k).restrict S = nu.bind (fun x => (k x).restrict S) := by
  ext B hB
  rw [Measure.restrict_apply hB, Measure.bind_apply (hB.inter hS) hk.aemeasurable,
    Measure.bind_apply hB (nested_measurable_family_restrict k hk S hS).aemeasurable]
  exact lintegral_congr_ae (Filter.Eventually.of_forall
    (fun x => (Measure.restrict_apply hB).symm))

/-- Subtype pullback of a measurable physical family remains measurable on a Borel carrier. -/
theorem nested_measurable_family_comap
    (k : X → Measure Y) (hk : Measurable k) S (hS : MeasurableSet S) :
    Measurable (fun x => (k x).comap (Subtype.val : S → Y)) := by
  apply Measure.measurable_measure.mpr
  intro B hB
  rw [funext (fun x =>
    (MeasurableEmbedding.subtype_coe hS).comap_apply (k x) B)]
  exact (Measure.measurable_coe
    ((MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr hB)).comp hk

/-- Subtype pullback commutes with genuine measurable mixtures on a Borel carrier. -/
theorem nested_comap_bind
    (nu : Measure X) k (hk : Measurable k)
    S (hS : MeasurableSet S) :
    (nu.bind k).comap Subtype.val =
      nu.bind (fun x => (k x).comap (Subtype.val : S → Y)) := by
  ext B hB
  rw [(MeasurableEmbedding.subtype_coe hS).comap_apply]
  rw [Measure.bind_apply ((MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr hB)
    hk.aemeasurable, Measure.bind_apply hB
      (nested_measurable_family_comap k hk S hS).aemeasurable]
  exact lintegral_congr_ae (Filter.Eventually.of_forall (fun x =>
    ((MeasurableEmbedding.subtype_coe hS).comap_apply (k x) B).symm))

/-- Actual measure mixtures distribute over sums of measurable measure families. -/
theorem nested_bind_add
    (nu : Measure X) (k l : X → Measure Y) (hk : Measurable k) (hl : Measurable l) :
    nu.bind (fun x => k x + l x) = nu.bind k + nu.bind l := by
  ext B hB
  have nested_measurable_family_add : Measurable (fun x => k x + l x) := by fun_prop
  rw [Measure.bind_apply hB (nested_measurable_family_add).aemeasurable,
    Measure.add_apply, Measure.bind_apply hB hk.aemeasurable,
    Measure.bind_apply hB hl.aemeasurable]
  exact lintegral_add_left ((Measure.measurable_coe hB).comp hk) _

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
