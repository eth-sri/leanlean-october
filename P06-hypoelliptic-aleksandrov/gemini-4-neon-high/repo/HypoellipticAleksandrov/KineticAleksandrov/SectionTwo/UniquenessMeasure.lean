module

public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open Filter
open MeasureTheory Set

/-- A modulus-one density has precisely the original positive variation measure. -/
theorem variation_density_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (g : α → ℂ) (hg : Measurable g) (hn : ∀ x, ‖g x‖ = 1) :
    (μ.withDensityᵥ g).variation = μ := by
  have hi : Integrable g μ := Integrable.mono' (integrable_const (1 : ℝ))
    hg.aestronglyMeasurable (Eventually.of_forall (fun x => (hn x).le))
  rw [Measure.variation_withDensityᵥ hi]
  have he : (fun x => ‖g x‖ₑ) = 1 := by
    funext x
    rw [← ofReal_norm, hn x]
    norm_num
  rw [he, withDensity_one]

/-- Complex integration against a modulus-one density is ordinary weighted integration. -/
theorem integral_density_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (g : α → ℂ) (hg : Measurable g) (hn : ∀ x, ‖g x‖ = 1)
    (f : α → ℂ) (hf : Integrable f μ) :
    (∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ.withDensityᵥ g]) =
      ∫ x, f x * g x ∂μ := by
  let ν := μ.withDensityᵥ g
  have hv : ν.variation = μ := variation_density_one μ g hg hn
  have : IsFiniteMeasure ν.variation := by rw [hv]; infer_instance
  have hgi : Integrable g μ := Integrable.mono' (integrable_const (1 : ℝ))
    hg.aestronglyMeasurable (Eventually.of_forall (fun x => (hn x).le))
  have hm : ∀ f : α → ℂ, Integrable f μ → Integrable (fun x => f x * g x) μ :=
    fun f hf => hf.mul_bdd hg.aestronglyMeasurable
      (Eventually.of_forall (fun x => (hn x).le))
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
  have hJ : ∀ u, ‖J u‖ ≤ 1 * ‖u‖ := by
    intro u
    change ‖∫ x, u x * g x ∂μ‖ ≤ 1 * ‖u‖
    calc
      _ ≤ ∫ x, ‖u x * g x‖ ∂μ := norm_integral_le_integral_norm _
      _ = 1 * ‖u‖ := by
        simp only [norm_mul, hn, mul_one, one_mul, L1.norm_eq_integral_norm]
  have hc := (J.mkContinuous 1 hJ).continuous
  apply hf.induction (P := fun f =>
    (∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) = ∫ x, f x * g x ∂μ)
  · intro c E hE hfinite
    rw [VectorMeasure.integral_indicator_const c hE, withDensityᵥ_apply hgi hE]
    change c * (∫ x in E, g x ∂μ) = ∫ x, E.indicator (fun _ => c) x * g x ∂μ
    rw [← integral_const_mul]
    have he : (fun x => E.indicator (fun _ => c) x * g x) =
        E.indicator (fun x => c * g x) := by
      funext x
      by_cases hx : x ∈ E <;> simp only [indicator, hx, ↓reduceIte, zero_mul]
    rw [he, integral_indicator hE]
  · intro f₁ f₂ hd h₁ h₂ he₁ he₂
    have hi₁ : ν.Integrable f₁ := by simpa only [VectorMeasure.Integrable, hv] using h₁
    have hi₂ : ν.Integrable f₂ := by simpa only [VectorMeasure.Integrable, hv] using h₂
    rw [VectorMeasure.integral_add hi₁ hi₂, he₁, he₂, ← integral_add (hm f₁ h₁) (hm f₂ h₂)]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => (add_mul (f₁ x) (f₂ x) (g x)).symm)
  · apply isClosed_eq _ hc
    have hcv := VectorMeasure.continuous_integral (μ := ν)
      (B := ContinuousLinearMap.mul ℝ ℂ)
    rw [hv] at hcv
    exact hcv
  · intro f₁ f₂ he hi hp
    have heν : f₁ =ᵐ[ν.variation] f₂ := by simpa only [hv] using he
    rw [← VectorMeasure.integral_congr_ae heν, hp]
    apply integral_congr_ae
    exact he.mono (fun x hx => congrArg (fun z => z * g x) hx)

section
open Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A smooth cutoff, compactly supported in an open set, equal to one on a compact set. -/
theorem exists_smooth_cutoff {C V : Set E} (hC : IsCompact C) (hV : IsOpen V) (hCV : C ⊆ V) :
    ∃ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ V ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ ∀ x ∈ C, φ x = 1 := by
  obtain ⟨W, hW, hCW, hWV, hWc⟩ := exists_open_between_and_isCompact_closure hC hV hCV
  obtain ⟨φ, hφ, hrange, hsupp, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hW hC.isClosed hCW
  have hts : tsupport φ = closure W := by rw [tsupport, hsupp]
  refine ⟨φ, hφ, ?_, ?_, fun x => hrange (mem_range_self x), fun x hx => (hone x).mp hx⟩
  · rw [HasCompactSupport, hts]; exact hWc
  · rw [hts]; exact hWV

/-- Compact sets inside an open set carrying the test identity are dominated. -/
theorem measure_compact_le_of_smooth {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {U : Set E}
    (h : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) → ∫ x, φ x ∂μ = ∫ x, φ x ∂ν)
    {C V : Set E} (hC : IsCompact C) (hV : IsOpen V) (hCV : C ⊆ V) (hVU : V ⊆ U) :
    μ C ≤ ν V := by
  obtain ⟨φ, hφ, hφc, hφV, hφr, hφ1⟩ := exists_smooth_cutoff hC hV hCV
  have hcont := hφ.continuous
  have hint : ∀ (m : Measure E) [IsFiniteMeasure m], Integrable φ m := fun m _ =>
    hcont.integrable_of_hasCompactSupport hφc
  have h1 : μ.real C ≤ ∫ x, φ x ∂μ := by
    calc μ.real C = ∫ x, C.indicator (1 : E → ℝ) x ∂μ := by
          rw [integral_indicator_one hC.measurableSet]
      _ ≤ ∫ x, φ x ∂μ := by
          refine integral_mono ((integrable_const (1 : ℝ)).indicator hC.measurableSet) (hint μ) ?_
          intro x
          by_cases hx : x ∈ C
          · simp [hx, hφ1 x hx]
          · simpa [hx] using (hφr x).1
  have h2 : ∫ x, φ x ∂ν ≤ ν.real V := by
    calc ∫ x, φ x ∂ν ≤ ∫ x, V.indicator (1 : E → ℝ) x ∂ν := by
          refine integral_mono (hint ν) ((integrable_const (1 : ℝ)).indicator hV.measurableSet) ?_
          intro x
          by_cases hx : x ∈ V
          · simpa [hx] using (hφr x).2
          · have : φ x = 0 := by
              by_contra hne
              exact hx (hφV (subset_tsupport φ hne))
            simp [hx, this]
      _ = ν.real V := by rw [integral_indicator_one hV.measurableSet]
  have h3 := h1.trans ((h φ hφ hφc (hφV.trans hVU) hφr).le.trans h2)
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp h3

/-- Finite measures vanishing off an open set `U` are determined by smooth compact tests in `U`. -/
theorem measure_eq_of_smooth_integral_eq {μ ν : Measure E} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {U : Set E} (hU : IsOpen U) (hμ : μ Uᶜ = 0) (hν : ν Uᶜ = 0)
    (h : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) → ∫ x, φ x ∂μ = ∫ x, φ x ∂ν) :
    μ = ν := by
  have hle : ∀ {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      (∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
        (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) → ∫ x, φ x ∂μ = ∫ x, φ x ∂ν) →
      ∀ V, IsOpen V → V ⊆ U → μ V ≤ ν V := by
    intro μ ν _ _ h V hV hVU
    refine le_of_forall_lt fun r hr => ?_
    obtain ⟨C, hCV, hCc, hrC⟩ := hV.exists_lt_isCompact hr
    exact hrC.trans_le (measure_compact_le_of_smooth h hCc hV hCV hVU)
  have hopen : ∀ {m : Measure E}, m Uᶜ = 0 → ∀ O : Set E, m O = m (O ∩ U) := by
    intro m hm O
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    calc m O ≤ m ((O ∩ U) ∪ Uᶜ) := measure_mono (fun x hx => by
          by_cases hxU : x ∈ U
          · exact Or.inl ⟨hx, hxU⟩
          · exact Or.inr hxU)
      _ ≤ m (O ∩ U) + m Uᶜ := measure_union_le _ _
      _ = m (O ∩ U) := by rw [hm, add_zero]
  have key : ∀ O : Set E, IsOpen O → μ O = ν O := by
    intro O hO
    rw [hopen hμ, hopen hν]
    have hOU := hO.inter hU
    exact le_antisymm (hle h _ hOU inter_subset_right)
      (hle (fun φ a b c d => (h φ a b c d).symm) _ hOU inter_subset_right)
  exact ext_of_generate_finite {s : Set E | IsOpen s} (BorelSpace.measurable_eq)
    isPiSystem_isOpen (fun O hO => key O hO) (key univ isOpen_univ)
end

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
