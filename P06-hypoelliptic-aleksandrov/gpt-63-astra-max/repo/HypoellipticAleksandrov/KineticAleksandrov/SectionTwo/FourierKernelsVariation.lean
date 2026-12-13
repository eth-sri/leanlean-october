module

public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.Uniqueness
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Integration against a modulus-one complex density -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

open MeasureTheory Set
open scoped ENNReal

section
variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (g : α → ℂ)
  (hg : Measurable g) (hn : ∀ x, ‖g x‖ = 1)
include hg hn

/-- A modulus-one density has precisely the original positive variation measure. -/
theorem variation_density_one :
    (μ.withDensityᵥ g).variation = μ := by
  rw [Measure.variation_withDensityᵥ (Integrable.mono' (integrable_const 1)
    hg.aestronglyMeasurable (Filter.Eventually.of_forall (fun x => (hn x).le)))]
  have he : (‖g ·‖ₑ) = 1 := by
    funext x
    rw [← ofReal_norm, hn]
    norm_num
  rw [he, withDensity_one]

/-- Complex integration against a modulus-one density is ordinary weighted integration. -/
theorem integral_density_one
    f (hf : Integrable f μ) :
    (∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ.withDensityᵥ g]) =
      ∫ x, f x * g x ∂μ := by
  let ν := μ.withDensityᵥ g
  have hv : ν.variation = μ := variation_density_one μ g hg hn
  have : IsFiniteMeasure ν.variation := by rw [hv]; infer_instance
  have hm : ∀ f : α → ℂ, Integrable f μ → Integrable (fun x => f x * g x) μ :=
    fun f hf => hf.mul_bdd hg.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => (hn x).le))
  let J : (α →₁[μ] ℂ) →ₗ[ℝ] ℂ :=
    { toFun := fun u => ∫ x, u x * g x ∂μ
      map_add' := fun u v => by
        rw [← integral_add (hm u (L1.integrable_coeFn u)) (hm v (L1.integrable_coeFn v))]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add u v] with x hx
        simp only [hx, Pi.add_apply, add_mul]
      map_smul' := fun c u => by
        rw [← integral_smul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c u] with x hx
        simp only [hx, Pi.smul_apply, smul_mul_assoc, RingHom.id_apply] }
  have hc := (J.mkContinuous 1 (by
    intro u
    calc
      _ ≤ ∫ x, ‖u x * g x‖ ∂μ := norm_integral_le_integral_norm _
      _ = 1 * ‖u‖ := by
        simp [norm_mul, hn, mul_one, one_mul, L1.norm_eq_integral_norm])).continuous
  apply hf.induction (P := fun f =>
    (∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) = ∫ x, f x * g x ∂μ)
  · intro c E hE hfinite
    rw [VectorMeasure.integral_indicator_const c hE, withDensityᵥ_apply
      (Integrable.mono' (integrable_const (1 : ℝ))
        hg.aestronglyMeasurable (Filter.Eventually.of_forall (fun x => (hn x).le))) hE]
    change c * (∫ x in E, g x ∂μ) = _
    rw [← integral_const_mul]
    have he : (fun x => E.indicator (fun _ => c) x * g x) =
        E.indicator (fun x => c * g x) := by
      funext x
      by_cases hx : x ∈ E <;> simp only [Set.indicator, hx, ↓reduceIte, zero_mul]
    rw [he, integral_indicator hE]
  · intro f₁ f₂ hd h₁ h₂ he₁ he₂
    have hi₁ : ν.Integrable f₁ := by simpa [VectorMeasure.Integrable, hv] using h₁
    have hi₂ : ν.Integrable f₂ := by simpa [VectorMeasure.Integrable, hv] using h₂
    rw [VectorMeasure.integral_add hi₁ hi₂, he₁, he₂, ← integral_add (hm f₁ h₁) (hm f₂ h₂)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => (add_mul (f₁ x) (f₂ x) (g x)).symm)
  · apply isClosed_eq _ hc
    have hcv := VectorMeasure.continuous_integral (μ := ν)
      (B := ContinuousLinearMap.mul ℝ ℂ)
    rw [hv] at hcv
    exact hcv
  · intro f₁ f₂ he hi hp
    have heν : f₁ =ᵐ[ν.variation] f₂ := by simpa [hv] using he
    rw [← VectorMeasure.integral_congr_ae heν, hp]
    apply integral_congr_ae
    exact he.mono (fun x ↦ congrArg (· * g x))

end

/-! # Fourier integral bridges on real and complex bounded Borel data -/

/-- Complex bounded Borel integration uses the explicit complex multiplication pairing. -/
theorem fourierProjection_integral_complex {d} {Ω}
    {γ} K (q : EvolutionQuery Ω γ)
    (ξ : PDE.Vec d) ν (hν : IsFourierProjection K q ξ ν)
    f (hf : Measurable f) (hbounded : ∃ C, ∀ v, ‖f v‖ ≤ C) :
    (∫ᵛ v, f v ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) =
      ∫ w, f w.1 * fourierPhase ξ q.1.2.2.2 w ∂K.master q := by
  rw [fourierProjection_eq_densityMap K q ξ ν hν]
  let g := fourierPhase ξ q.1.2.2.2
  have hi : Integrable (f ·.1) (K.master q) := by
    obtain ⟨C, hC⟩ := hbounded
    exact Integrable.mono' (integrable_const C)
      (hf.comp measurable_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall (hC ·.1))
  have hiv : ((K.master q).withDensityᵥ g).Integrable (f ∘ Prod.fst) := by
    simpa [VectorMeasure.Integrable,
      variation_density_one _ g (continuous_fourierPhase ξ _).measurable
        (norm_fourierPhase ξ _),
      Function.comp_def] using hi
  rw [VectorMeasure.integral_map measurable_fst hf.aestronglyMeasurable hiv]
  exact integral_density_one _ g (continuous_fourierPhase ξ _).measurable
    (norm_fourierPhase ξ _) _ hi

open scoped ProbabilityTheory

/-! # Borel Fourier kernels and their marginal bounds -/

section
variable {d : ℕ}

/-- The Fourier measure of a Borel set depends measurably on the complete query. -/
theorem measurable_fourierProjection_apply {Ω}
    {γ} K (ξ : PDE.Vec d)
    E (hE : MeasurableSet E) :
    Measurable (fun q : EvolutionQuery Ω γ => fourierProjection K q ξ E) := by
  have hm : Measurable (fun p : EvolutionQuery Ω γ × EvolutionAmbientState d =>
      fourierPhase ξ p.1.1.2.2.2 p.2) := by
    unfold fourierPhase PDE.vecDot
    fun_prop
  have h := ((hm.indicator (measurable_snd (hE.prod MeasurableSet.univ))).stronglyMeasurable).integral_kernel_prod_right' (κ := K.master)
  convert h.measurable using 1
  funext q
  rw [fourierProjection_spec K q ξ E hE, ← integral_indicator (hE.prod MeasurableSet.univ)]
  rfl

/-- Whole-space Fourier kernels use starting position zero, removed later by covariance. -/
def fourierKernel (K : MovingFiberKernel (wholeSpace d) (fun _ => 0))
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ v : PDE.Vec d) : ComplexMeasure (PDE.Vec d) :=
  fourierProjection K (wholeSpaceQuery σ τ hστ v 0) ξ

/-- The whole-space Fourier kernel satisfies the displacement integral characterization. -/
theorem fourierKernel_spec
    K
    σ τ hστ (ξ v : PDE.Vec d) :
    IsFourierProjection K (wholeSpaceQuery σ τ hστ v 0) ξ
      (fourierKernel K σ τ hστ ξ v) :=
  fourierProjection_spec K _ ξ

/-- Whole-space Fourier kernels are Borel in their starting velocity. -/
theorem measurable_fourierKernel_apply
    K
    σ τ hστ (ξ : PDE.Vec d)
    E (hE : MeasurableSet E) :
    Measurable (fun v => fourierKernel K σ τ hστ ξ v E) :=
      (measurable_fourierProjection_apply K ξ E hE).comp
        (measurable_const.prodMk (measurable_const.prodMk
          (measurable_id.prodMk measurable_const))).subtype_mk

/-- Total variation is dominated by the positive velocity marginal as a measure. -/
theorem fourierKernel_variation_le
    K
    σ τ hστ (ξ v : PDE.Vec d) :
    (fourierKernel K σ τ hστ ξ v).variation ≤
      K.firstMarginal (wholeSpaceQuery σ τ hστ v 0) :=
  fourierProjection_variation_le K _ ξ _ (fourierKernel_spec K σ τ hστ ξ v)

/-- Sub-Markov contraction bounds the Fourier kernel's total variation by one. -/
theorem fourierKernel_totalVariation_le_one
    K
    σ τ hστ (ξ v : PDE.Vec d) :
    totalVariationNorm (fourierKernel K σ τ hστ ξ v) ≤ 1 :=
  fourierProjection_totalVariation_le_one K _ ξ _ (fourierKernel_spec K σ τ hστ ξ v)

end

/-! # Translation independence of displacement Fourier measures -/

section
variable {d : ℕ}

/-- Ambient position translation is Borel. -/
theorem measurable_evolutionAmbientStateShift (h : PDE.Vec d) :
    Measurable (evolutionAmbientStateShift h) := measurable_fst.prodMk (measurable_snd.add_const h)

/-- Translation on the terminal state subtype is Borel. -/
theorem measurable_evolutionStateShift Ω
    γ σ (h : PDE.Vec d) :
    Measurable (evolutionStateShift Ω γ σ h) :=
  ((measurable_evolutionAmbientStateShift h).comp measurable_subtype_coe).subtype_mk

/-- Fiber covariance pushes forward to the ambient master measures. -/
theorem master_translation {Ω}
    {γ} hΩ K
    (hcov : IsTranslationCovariantEvolution Ω γ hΩ K)
    σ τ hστ p (h : PDE.Vec d) :
    Measure.map (evolutionAmbientStateShift h)
        (K.master (evolutionQueryOfState Ω γ σ τ hστ p)) =
      K.master (evolutionQueryOfState Ω γ σ τ hστ (evolutionStateShift Ω γ σ h p)) := by
  rw [← K.map_fiberKernel_eq_master hΩ σ τ hστ p,
    Measure.map_map (measurable_evolutionAmbientStateShift h) measurable_subtype_coe]
  have hc := congrArg
    (Measure.map Subtype.val)
    (hcov σ τ hστ h p)
  rw [Measure.map_map measurable_subtype_coe
    (measurable_evolutionStateShift Ω γ τ h), K.map_fiberKernel_eq_master] at hc
  exact hc

/-- Translating both positions leaves the displacement Fourier phase unchanged. -/
theorem fourierPhase_shift ξ z h (w : EvolutionAmbientState d) :
    fourierPhase ξ (z + h) (evolutionAmbientStateShift h w) = fourierPhase ξ z w := by
  simp [fourierPhase, evolutionAmbientStateShift]

/-- The Fourier projection is independent of simultaneous starting-position translation. -/
theorem fourierProjection_translation {Ω}
    {γ} hΩ K
    (hcov : IsTranslationCovariantEvolution Ω γ hΩ K)
    σ τ hστ p (h ξ : PDE.Vec d) :
    fourierProjection K
      (evolutionQueryOfState Ω γ σ τ hστ (evolutionStateShift Ω γ σ h p)) ξ =
    fourierProjection K (evolutionQueryOfState Ω γ σ τ hστ p) ξ := by
  apply VectorMeasure.ext
  intro E hE
  rw [fourierProjection_spec K _ ξ E hE, fourierProjection_spec K _ ξ E hE,
    ← master_translation hΩ K hcov σ τ hστ p h]
  rw [← integral_indicator (hE.prod MeasurableSet.univ),
    ← integral_indicator (hE.prod MeasurableSet.univ)]
  rw [integral_map (measurable_evolutionAmbientStateShift h).aemeasurable
    ((continuous_fourierPhase ξ _).measurable.indicator
      (hE.prod MeasurableSet.univ)).aestronglyMeasurable]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro w
  change (E ×ˢ univ).indicator (fourierPhase ξ (p.1.2 + h))
    (evolutionAmbientStateShift h w) = (E ×ˢ univ).indicator (fourierPhase ξ p.1.2) w
  by_cases hw : w.1 ∈ E
  · rw [indicator_of_mem (by exact ⟨hw, mem_univ _⟩),
      indicator_of_mem (by exact ⟨hw, mem_univ _⟩), fourierPhase_shift]
  · rw [indicator_of_notMem (hw ·.1),
      indicator_of_notMem (hw ·.1)]

/-- Starting position does not affect the whole-space Fourier kernel. -/
theorem fourierKernel_eq_startingPosition
    K
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0)
      MeasurableSet.univ K)
    σ τ hστ ξ v z :
    fourierProjection K (wholeSpaceQuery σ τ hστ v z) ξ =
      fourierKernel K σ τ hστ ξ v := by
  let p : EvolutionState (wholeSpace d) (fun _ => 0) σ :=
    ⟨(v, 0), (wholeSpaceQuery σ τ hστ v 0).property.2⟩
  refine (congrArg (fourierProjection K · ξ) ?_).symm.trans
    ((fourierProjection_translation MeasurableSet.univ K hcov σ τ hστ p z ξ).trans (congrArg (fourierProjection K · ξ) rfl))
  apply Subtype.ext
  simp [evolutionQueryOfState, evolutionStateShift, evolutionAmbientStateShift, wholeSpaceQuery,
    p]

end

/-! # Fourier phase factorization and Chapman--Kolmogorov integration -/

/-- A derived fiber kernel is finite uniformly, by its sub-Markov mass bound. -/
instance fiberKernel_isFiniteKernel {d : ℕ} {Ω : Set (PDE.Vec d)}
    {γ : ℝ → PDE.Vec d} (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)
    (σ τ : ℝ) (hστ : σ ≤ τ) : ProbabilityTheory.IsFiniteKernel (K.fiberKernel hΩ σ τ hστ) :=
  ⟨1, ENNReal.one_lt_top, K.fiberKernel_mass_le_one hΩ σ τ hστ⟩

section
variable {d : ℕ}

/-- Integrals against the ambient master measure equal integrals against the derived fiber. -/
theorem master_integral_eq_fiber {Ω}
    {γ} (K : MovingFiberKernel Ω γ) hΩ
    σ τ hστ p
    (f : EvolutionAmbientState d → ℂ) (hf : Measurable f) :
    (∫ w, f w ∂K.master (evolutionQueryOfState Ω γ σ τ hστ p)) =
      ∫ w, f w.1 ∂K.fiberKernel hΩ σ τ hστ p := by
  rw [← K.map_fiberKernel_eq_master hΩ σ τ hστ p]
  exact integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable

/-- Fourier phases factor at the intermediate position, with the source sign convention. -/
theorem fourierPhase_factor ξ z
    (w w' : EvolutionAmbientState d) :
    fourierPhase ξ z w' = fourierPhase ξ z w * fourierPhase ξ w.2 w' := by
  have hd : PDE.vecDot ξ (w'.2 - z) =
      PDE.vecDot ξ (w.2 - z) + PDE.vecDot ξ (w'.2 - w.2) := by
    unfold PDE.vecDot
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [Pi.sub_apply]
    ring
  unfold fourierPhase
  rw [hd, Complex.ofReal_add, mul_add, Complex.exp_add]

/-- Chapman--Kolmogorov gives iterated integration of every bounded Borel complex datum. -/
theorem master_integral_composition {Ω}
    {γ} (K : MovingFiberKernel Ω γ) hΩ
    (hcomp : K.HasComposition hΩ) (σ r τ : ℝ) hσr (hrτ : r ≤ τ)
    p (f : EvolutionAmbientState d → ℂ)
    (hf : Measurable f) (hbound : ∃ C, ∀ w, ‖f w‖ ≤ C) :
    (∫ w, f w ∂K.master (evolutionQueryOfState Ω γ σ τ (hσr.trans hrτ) p)) =
      ∫ w, (∫ w', f w' ∂K.master (evolutionQueryOfState Ω γ r τ hrτ w))
        ∂K.fiberKernel hΩ σ r hσr p := by
  rw [master_integral_eq_fiber K hΩ σ τ (hσr.trans hrτ) p f hf,
    hcomp σ r τ hσr hrτ]
  have hi : Integrable (f ·.1)
      ((K.fiberKernel hΩ r τ hrτ ∘ₖ K.fiberKernel hΩ σ r hσr) p) := by
    obtain ⟨C, hC⟩ := hbound
    exact Integrable.mono' (integrable_const C)
      (hf.comp measurable_subtype_coe).aestronglyMeasurable
      (Filter.Eventually.of_forall (hC ·.1))
  rw [ProbabilityTheory.Kernel.integral_comp hi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun w =>
    (master_integral_eq_fiber K hΩ r τ hrτ w f hf).symm

/-- Every Fourier kernel value has norm at most one, uniformly in the Borel set. -/
theorem fourierKernel_apply_norm_le_one
    K
    σ τ hστ (ξ v : PDE.Vec d) E :
    ‖fourierKernel K σ τ hστ ξ v E‖ ≤ 1 := by
  have he :=
    (measure_mono (subset_univ E)).trans
      (fourierKernel_totalVariation_le_one K σ τ hστ ξ v)
  exact (VectorMeasure.norm_measure_le_variation (ne_of_lt (he.trans_lt ENNReal.one_lt_top))).trans (ENNReal.toReal_mono ENNReal.one_ne_top he)

end

/-! # Total-variation product bound for Fourier kernel composition -/

/-- Temporal Fourier composition contracts total variation by the largest terminal norm. -/
theorem fourierKernel_totalVariation_composition {d}
    K
    (hcomp : K.HasComposition MeasurableSet.univ)
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0)
      MeasurableSet.univ K)
    σ r τ hσr hrτ ξ v :
    totalVariationNorm (fourierKernel K σ τ (hσr.trans hrτ) ξ v) ≤
      totalVariationNorm (fourierKernel K σ r hσr ξ v) *
        ⨆ v' : PDE.Vec d, totalVariationNorm (fourierKernel K r τ hrτ ξ v') := by
  classical
  let ν := fourierKernel K σ r hσr ξ v
  let C := ⨆ v' : PDE.Vec d, totalVariationNorm (fourierKernel K r τ hrτ ξ v')
  have hB : ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ ≤ 1 := by simp
  by_contra hn
  obtain ⟨P, _, hPd, hPm, hPgt⟩ :=
    VectorMeasure.exists_lt_sum_of_lt_variation (fourierKernel K σ τ (hσr.trans hrτ) ξ v) MeasurableSet.univ (lt_of_not_ge hn)
  refine (not_lt_of_ge ?_) hPgt
  calc
    _ ≤ ∑ E ∈ P, ∫⁻ v', ‖fourierKernel K r τ hrτ ξ v' E‖ₑ ∂ν.variation := by
      apply Finset.sum_le_sum
      intro E hEP
      have fourierKernel_composition :
        fourierKernel K σ τ (hσr.trans hrτ) ξ v E =
        ∫ᵛ v', fourierKernel K r τ hrτ ξ v' E
          ∂[ContinuousLinearMap.mul ℝ ℂ; fourierKernel K σ r hσr ξ v] := by
        have hE := hPm E hEP
        let p : EvolutionState (wholeSpace d) (fun _ => 0) σ :=
          ⟨(v, 0), (wholeSpaceQuery σ r hσr v 0).property.2⟩
        let f := fun v' => fourierKernel K r τ hrτ ξ v' E
        let g := (E ×ˢ univ).indicator (fourierPhase ξ 0)
        have hf := measurable_fourierKernel_apply K r τ hrτ ξ E hE
        have hgb : ∃ C, ∀ w, ‖g w‖ ≤ C := by
          refine ⟨1, fun w => ?_⟩
          by_cases hw : w ∈ E ×ˢ univ
          · simpa [g, indicator_of_mem hw] using (norm_fourierPhase ξ 0 w).le
          · simp [g, indicator_of_notMem hw, norm_zero, zero_le_one]
        rw [fourierProjection_integral_complex K _ ξ _
          (fourierKernel_spec K σ r hσr ξ v) f hf
            ⟨1, fun v' => fourierKernel_apply_norm_le_one K r τ hrτ ξ v' E⟩]
        change _ = ∫ w, f w.1 * fourierPhase ξ 0 w
          ∂K.master (evolutionQueryOfState (wholeSpace d) (fun _ => 0) σ r hσr p)
        rw [fourierKernel_spec K σ τ (hσr.trans hrτ) ξ v E hE,
          ← integral_indicator (hE.prod MeasurableSet.univ)]
        change (∫ w, g w ∂K.master
          (evolutionQueryOfState (wholeSpace d) (fun _ => 0) σ τ (hσr.trans hrτ) p)) = _
        rw [master_integral_composition K MeasurableSet.univ hcomp σ r τ hσr hrτ p g
          ((continuous_fourierPhase ξ 0).measurable.indicator
            (hE.prod MeasurableSet.univ)) hgb,
          master_integral_eq_fiber K MeasurableSet.univ σ r hσr p
            (fun w => f w.1 * fourierPhase ξ 0 w)
            ((hf.comp measurable_fst).mul (continuous_fourierPhase ξ 0).measurable)]
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro w
        change (∫ w', g w' ∂K.master (wholeSpaceQuery r τ hrτ w.1.1 w.1.2)) =
          fourierKernel K r τ hrτ ξ w.1.1 E * fourierPhase ξ 0 w.1
        rw [← fourierKernel_eq_startingPosition K hcov r τ hrτ ξ w.1.1 w.1.2,
          fourierProjection_spec K _ ξ E hE,
          ← integral_indicator (hE.prod MeasurableSet.univ), ← integral_mul_const]
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro w'
        by_cases hw' : w'.1 ∈ E
        · simp [g, indicator_of_mem (show w' ∈ E ×ˢ univ from ⟨hw', mem_univ _⟩)]
          rw [fourierPhase_factor ξ 0 w.1 w', mul_comm]
          rfl
        · simp [g, indicator_of_notMem
            (show w' ∉ E ×ˢ univ from fun hw => hw' hw.1), zero_mul]
      rw [fourierKernel_composition]
      exact (VectorMeasure.enorm_integral_le_lintegral_enorm).trans
        (by
          simpa only [one_mul] using
            mul_le_mul' hB (le_refl
              (∫⁻ v', ‖fourierKernel K r τ hrτ ξ v' E‖ₑ ∂ν.variation)))
    _ = ∫⁻ v', ∑ E ∈ P, ‖fourierKernel K r τ hrτ ξ v' E‖ₑ ∂ν.variation := by
      rw [lintegral_finsetSum P (fun E hEP =>
        (measurable_fourierKernel_apply K r τ hrτ ξ E (hPm E hEP)).enorm)]
    _ ≤ ∫⁻ v', C ∂ν.variation := by
      apply lintegral_mono
      intro v'
      exact (VectorMeasure.le_variation (fourierKernel K r τ hrτ ξ v')
        MeasurableSet.univ (fun E _ => subset_univ E) hPd).trans
        (le_iSup (fun x => totalVariationNorm (fourierKernel K r τ hrτ ξ x)) v')
    _ = totalVariationNorm ν * C := by
      rw [lintegral_const, mul_comm]

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
