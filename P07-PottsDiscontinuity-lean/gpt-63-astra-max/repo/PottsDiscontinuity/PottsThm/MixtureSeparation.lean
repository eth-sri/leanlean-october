module

public import PottsDiscontinuity.PottsThm.Distinctness

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.PottsThm

open MeasureTheory
open scoped ENNReal

/-- An invariant probability dominated in measure class by an ergodic law must be that
law. Compare the Radon–Nikodym density to one along the entire (countable) orbit,
so that the event to which we apply ergodicity is *exactly* invariant. -/
theorem eq_of_ergodic {S : Type*} [MeasurableSpace S] {μ ν : Measure (ℤ × ℤ → S)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : IsTranslationErgodic μ) (hn : IsTranslationErgodic ν) (hac : ν ≪ μ) : ν = μ := by
  let T (a : ℤ × ℤ) : (ℤ × ℤ → S) ≃ᵐ (ℤ × ℤ → S) :=
    { toFun := fun σ x => σ (x + a)
      invFun := fun σ x => σ (x - a)
      left_inv := by intro σ; ext; simp
      right_inv := by intro σ; ext; simp
      measurable_toFun := Measurable.of_eval fun x => measurable_pi_apply (x + a)
      measurable_invFun := Measurable.of_eval fun x => measurable_pi_apply (x - a) }
  let f := ν.rnDeriv μ
  have hi : ∀ᵐ x ∂μ, ∀ a, f (T a x) = f x := by
    refine ae_all_iff.mpr fun a => ?_
    have h := (T a).measurableEmbedding.rnDeriv_map ν μ
    rw [show ν.map (T a) = ν from hn.1 a, show μ.map (T a) = μ from hm.1 a] at h
    exact h
  let A := ⋂ a, {x | f (T a x) ≤ 1}
  have hT (a) : T a ⁻¹' A = A := by
    ext σ
    simp only [A, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq]
    have h (b) : T b (T a σ) = T (b + a) σ := funext fun x => congrArg σ (add_assoc x b a)
    simp only [h]
    exact (Equiv.addRight a).forall_congr_right (q := fun a => f (T a σ) ≤ 1)
  rcases hm.2 A (MeasurableSet.iInter fun a =>
    measurableSet_le ((Measure.measurable_rnDeriv _ _).comp (T a).measurable) measurable_const) hT with h | h
  · symm
    apply Measure.eq_of_le_of_isProbabilityMeasure
    have he : 1 ≤ᵐ[μ] f := by
      filter_upwards [hi, measure_eq_zero_iff_ae_notMem.mp h] with x hx hn
      exact le_of_not_ge fun e => hn (Set.mem_iInter.mpr fun a => (hx a).le.trans e)
    simpa [f, Measure.withDensity_rnDeriv_eq ν μ hac] using withDensity_mono he
  · apply Measure.eq_of_le_of_isProbabilityMeasure
    apply (Measure.rnDeriv_le_one_iff_le hac).mp
    filter_upwards [hi, ae_iff.mpr h] with x hx hn
    exact (hx 0).ge.trans (Set.mem_iInter.mp hn 0)

end PottsDiscontinuity.PottsThm
