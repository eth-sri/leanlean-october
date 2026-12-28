module

public import DOZZ.GMC.FieldChaosNegativePower
public import DOZZ.Statements.Complex.ComplexPolydisc
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Distributions

namespace DOZZ.Proofs

/-- A field-chaos mass is finite almost surely under a bounded spatial weight. -/
theorem centeredGaussianField_fieldChaosMass_ne_top_ae {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Nonempty S] {P : Measure Ω} {Φ : Ω → S → ℝ} (hΦ : DOZZ.IsCenteredGaussianField P Φ) (ν : FiniteMeasure S) (h : S → ℝ≥0) (hh : Measurable h) (hhb : ∃ c , ∀ x, h x ≤ c) (γ : ℝ) :
    ∀ᵐ ω ∂P, DOZZ.fieldChaosMass P Φ ν h γ ω ≠ ∞ := by
  filter_upwards [centeredGaussianField_ae_integrable_weighted_wick Φ ν hΦ h hh hhb γ] with ω hω
  grind [fieldChaosMass_eq_ofReal_normalized_integral, ENNReal.ofReal_ne_top]

/-- Independent centered jointly Gaussian families form one centered jointly Gaussian family
when concatenated on the product probability space. -/
theorem independent_product_concat_isCenteredJointlyGaussian {ΩX ΩY ι : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY] [Fintype ι] {PX : Measure ΩX} {PY : Measure ΩY} {X : ΩX → ι → ℝ} {Y : ΩY → ι → ℝ} (hX : IsCenteredJointlyGaussian PX X) (hY : IsCenteredJointlyGaussian PY Y) :
    IsCenteredJointlyGaussian (PX.prod PY)
      (fun ω (i : Sum ι ι) => match i with
        | Sum.inl j => X ω.1 j
        | Sum.inr j => Y ω.2 j) := by
  classical
  let Z : ΩX × ΩY → Sum ι ι → ℝ := fun ω i => match i with
    | Sum.inl j => X ω.1 j
    | Sum.inr j => Y ω.2 j
  have  := hX.1
  have  := hY.1
  refine ⟨?_, ?_, ?_⟩
  · infer_instance
  · intro i
    cases i with
    | inl j =>
        have hm' : AEMeasurable (fun x  => X x j) ((PX.prod PY).map Prod.fst) := by
          rw [measurePreserving_fst.map_eq]
          exact hX.2.1 j
        fun_prop
    | inr j =>
        have hm' : AEMeasurable (fun y  => Y y j) ((PX.prod PY).map Prod.snd) := by
          rw [measurePreserving_snd.map_eq]
          exact hY.2.1 j
        fun_prop
  · intro a
    let cX (i : ι) := a (Sum.inl i)
    let cY (i : ι) := a (Sum.inr i)
    let fX (ω : ΩX) := ∑ i, cX i * X ω i
    let fY (ω : ΩY) := ∑ i, cY i * Y ω i
    obtain ⟨hXmem, ⟨vX, hXmap⟩⟩ := hX.2.2 cX
    obtain ⟨hYmem, ⟨vY, hYmap⟩⟩ := hY.2.2 cY
    have hXlaw : HasLaw fX _ PX := ⟨hXmem.aemeasurable, hXmap⟩
    have hYlaw : HasLaw fY _ PY := ⟨hYmem.aemeasurable, hYmap⟩
    have hSumLaw : HasLaw (fun ω  => fX ω.1 + fY ω.2)
        (gaussianReal 0 (vX + vY)) (PX.prod PY) := by
      refine ⟨?_, ?_⟩
      · fun_prop
      · convert gaussianReal_add_gaussianReal_of_indepFun (indepFun_prod₀ hXmem.aemeasurable hYmem.aemeasurable) (hXlaw.comp measurePreserving_fst.hasLaw) (hYlaw.comp measurePreserving_snd.hasLaw) using 1; simp
    have hsum : (fun ω  => ∑ i, a i * Z ω i) =
        fun ω => fX ω.1 + fY ω.2 := by
      simp [Z, cX, cY, fX, fY]
    refine ⟨?_, ⟨vX + vY, ?_⟩⟩
    · rw [hsum]
      exact hSumLaw.memLp (ProbabilityTheory.memLp_id_gaussianReal _)
    grind [hSumLaw.map_eq]

end DOZZ.Proofs
