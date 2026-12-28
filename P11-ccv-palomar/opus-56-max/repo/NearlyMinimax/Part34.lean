module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part06
public import NearlyMinimax.Part07
public import NearlyMinimax.Part27
public import NearlyMinimax.Part32
public import NearlyMinimax.Part33

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax.PilotFields
section
variable {Ω H : Type*} [MeasurableSpace Ω]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem operator_inner_sq_le (A : H →L[ℝ] H) (u v) :
    ⟪u, A v⟫ ^ 2 ≤ ‖A‖ ^ 2 * ‖u‖ ^ 2 * ‖v‖ ^ 2 := LE.le.trans_eq (by
      simpa using pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm u _).trans
    (mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg u))) 2) (by ring)

theorem product_operator_kernel_sq_integrable (A : H →L[ℝ] H)
     (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun z => ⟪f z.1, A (g z.2)⟫ ^ 2) (μ.prod μ) := by
  apply ((hf.norm.integrable_sq.mul_prod hg.norm.integrable_sq).const_mul (‖A‖ ^ 2)).mono' ((hf.aestronglyMeasurable.comp_fst.inner
      (A.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable.comp_snd)).pow 2)
  exact Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    grind [operator_inner_sq_le]

theorem product_operator_kernel_energy_le_uniform (A : H →L[ℝ] H)
     (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
     (hL : 0 ≤ L)
    (hEf : ∫ x, ‖f x‖ ^ 2 ∂μ ≤ L) (hEg : ∫ x, ‖g x‖ ^ 2 ∂μ ≤ L) :
    ∫ z : Ω × Ω, ⟪f z.1, A (g z.2)⟫ ^ 2 ∂μ.prod μ ≤ ‖A‖ ^ 2 * L ^ 2 := by
  apply ((by
    calc
      _ ≤ ∫ z : Ω × Ω, ‖A‖ ^ 2 * (‖f z.1‖ ^ 2 * ‖g z.2‖ ^ 2) ∂μ.prod μ := by
        apply integral_mono (product_operator_kernel_sq_integrable A hf hg)
          ((hf.norm.integrable_sq.mul_prod hg.norm.integrable_sq).const_mul _)
        intro z
        grind [operator_inner_sq_le]
      _ = _ := by
        rw [integral_const_mul, integral_prod_mul (fun x => ‖f x‖ ^ 2) fun x => ‖g x‖ ^ 2]
        ring : ∫ z : Ω × Ω, ⟪f z.1, A (g z.2)⟫ ^ 2 ∂μ.prod μ ≤
    ‖A‖ ^ 2 * (∫ x, ‖f x‖ ^ 2 ∂μ) * ∫ x, ‖g x‖ ^ 2 ∂μ)).trans
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hEf (sq_nonneg ‖A‖))
    (integral_nonneg (μ := μ) fun x => sq_nonneg ‖g x‖)
  have h2 := mul_le_mul_of_nonneg_left hEg (by positivity)
  nlinarith
end

section
variable {Ω W H : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
variable {μ : Measure Ω} {ν : Measure W} [IsProbabilityMeasure μ] [SFinite ν]

def weightedPilotKernel (c : Ω → W → H) (A : W → H →L[ℝ] H)
    (q : W → ℝ) (z : (Ω × Ω) × W) :=
  q z.2 * ⟪c z.1.1 z.2, A z.2 (c z.1.2 z.2)⟫ ^ 2

theorem weightedPilotKernel_section_integrable
    {A : W → H →L[ℝ] H}
    (hc : MemLp (fun x => c x w) 2 μ) :
    Integrable (fun z => weightedPilotKernel c A q (z, w)) (μ.prod μ) :=
  (product_operator_kernel_sq_integrable (A w) hc hc).const_mul (q w)

theorem weightedPilotKernel_section_energy_le
    {A : W → H →L[ℝ] H}
    (hc : MemLp (fun x => c x w) 2 μ) (hL : 0 ≤ L)
    (hE : ∫ x, ‖c x w‖ ^ 2 ∂μ ≤ L) (hq : 0 ≤ q w) :
    ∫ z : Ω × Ω, weightedPilotKernel c A q (z, w) ∂μ.prod μ ≤
      L ^ 2 * (q w * ‖A w‖ ^ 2) := by
  change ∫ z : Ω × Ω, q w * ⟪c z.1 w, A w _⟫ ^ 2 ∂μ.prod μ ≤ _
  rw [integral_const_mul]
  have h := mul_le_mul_of_nonneg_left
    (product_operator_kernel_energy_le_uniform (A w) hc hc hL hE hE) hq
  nlinarith

theorem weightedPilotKernel_integrable
    (hmc : Measurable fun z : Ω × W => c z.1 z.2)
     (hmA : Measurable fun z : W × H => A z.1 z.2)
     (hmq : Measurable q) (hq : ∀ᵐ w ∂ν, 0 ≤ q w)
    (hA : Integrable (fun w => q w * ‖A w‖ ^ 2) ν)
    (hc : ∀ᵐ w ∂ν, MemLp (fun x => c x w) 2 μ)
     (hL : 0 ≤ L) (hE : ∀ᵐ w ∂ν, ∫ x, ‖c x w‖ ^ 2 ∂μ ≤ L) :
    Integrable (weightedPilotKernel c A q) ((μ.prod μ).prod ν) := by
  have hm : AEStronglyMeasurable _ ((μ.prod μ).prod ν) :=
    ((by
      have hi : Measurable fun z : (Ω × Ω) × W =>
          ⟪c z.1.1 z.2, A z.2 (c z.1.2 z.2)⟫ :=
        by fun_prop
      exact (hmq.comp measurable_snd).mul (hi.pow_const 2) : Measurable (weightedPilotKernel c A q))).aestronglyMeasurable
  apply (integrable_prod_iff' hm).2
  constructor
  · exact hc.mono fun _ hw => weightedPilotKernel_section_integrable hw
  · apply (hA.const_mul _).mono' hm.norm.prod_swap.integral_prod_right'
    filter_upwards [hc, hE, hq] with w hcw hEw hqw
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hn : (fun z => ‖weightedPilotKernel c A q (z, w)‖) =
        fun z => weightedPilotKernel c A q (z, w) := by
      funext z
      change ‖q w * ⟪c z.1 w, A w (c z.2 w)⟫ ^ 2‖ =
        q w * ⟪c z.1 w, A w (c z.2 w)⟫ ^ 2
      simp_all
    exact hn ▸ weightedPilotKernel_section_energy_le hcw hL hEw hqw

theorem weightedPilotKernel_energy_le
    (hmc : Measurable fun z : Ω × W => c z.1 z.2)
     (hmA : Measurable fun z : W × H => A z.1 z.2)
     (hmq : Measurable q) (hq : ∀ᵐ w ∂ν, 0 ≤ q w)
    (hA : Integrable (fun w => q w * ‖A w‖ ^ 2) ν)
    (hc : ∀ᵐ w ∂ν, MemLp (fun x => c x w) 2 μ)
     (hL : 0 ≤ L) (hE : ∀ᵐ w ∂ν, ∫ x, ‖c x w‖ ^ 2 ∂μ ≤ L) :
    ∫ z, weightedPilotKernel c A q z ∂(μ.prod μ).prod ν ≤
      L ^ 2 * ∫ w, q w * ‖A w‖ ^ 2 ∂ν := by
  have hi := weightedPilotKernel_integrable hmc hmA hmq hq hA hc hL hE
  rw [integral_prod_symm _ hi, ← integral_const_mul]
  apply integral_mono_ae hi.integral_prod_right (hA.const_mul _)
  filter_upwards [hc, hE, hq] with w hcw hEw hqw
  exact weightedPilotKernel_section_energy_le hcw hL hEw hqw
end

section
variable {Ω W H : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
variable {μ : Measure Ω} {ν : Measure W} [IsProbabilityMeasure μ] [SFinite ν]

def maskedPilotKernel (c : Ω → W → H) (A : W → H →L[ℝ] H)
    (q : W → ℝ) (z : (Ω × Ω) × W) :=
  q z.2 * ⟪c z.1.1 z.2, A z.2 (c z.1.2 z.2)⟫

theorem maskedPilotKernel_measurable
    (hmc : Measurable fun z : Ω × W => c z.1 z.2)
     (hmA : Measurable fun z : W × H => A z.1 z.2)
     (hmq : Measurable q) : Measurable (maskedPilotKernel c A q) := (hmq.comp measurable_snd).mul
    (by fun_prop)

theorem maskedPilotKernel_sq_eq {A : W → H →L[ℝ] H}
     (hq : ∀ w, q w ^ 2 = q w) (z : (Ω × Ω) × W) :
    maskedPilotKernel c A q z ^ 2 = weightedPilotKernel c A q z := by
  grind [maskedPilotKernel, weightedPilotKernel]

end

section
variable {Ω W H : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
variable {μ : Measure Ω} {ν : Measure W} [IsProbabilityMeasure μ] [SFinite ν]

def restrictPilotField (c : Ω → W → H) (q : W → ℝ) (x w) :=
  if q w = 0 then 0 else c x w

theorem restrictPilotField_measurable {c : Ω → W → H}
    (hmc : Measurable fun z : Ω × W => c z.1 z.2)
     (hmq : Measurable q) :
    Measurable fun z : Ω × W => restrictPilotField c q z.1 z.2 :=
  Measurable.ite (by measurability)
    measurable_const hmc

theorem restrictPilotField_memLp {c : Ω → W → H}
    (hc : ∀ᵐ w ∂ν, q w ≠ 0 → MemLp (fun x => c x w) 2 μ) :
    ∀ᵐ w ∂ν, MemLp (fun x => restrictPilotField c q x w) 2 μ := by
  filter_upwards [hc] with w hw
  by_cases hq : q w = 0
  · simpa [restrictPilotField, hq] using
      memLp_const _
  grind [restrictPilotField]

theorem restrictPilotField_energy_le {c : Ω → W → H} (hL : 0 ≤ L)
    (hE : ∀ᵐ w ∂ν, q w ≠ 0 → ∫ x, ‖c x w‖ ^ 2 ∂μ ≤ L) :
    ∀ᵐ w ∂ν, ∫ x, ‖restrictPilotField c q x w‖ ^ 2 ∂μ ≤ L := by
  filter_upwards [hE] with w hw
  by_cases hq : q w = 0
  · simpa [restrictPilotField, hq] using hL
  grind [restrictPilotField]

theorem maskedPilotKernel_restrict_eq (c : Ω → W → H) (A q) : maskedPilotKernel (restrictPilotField c q) A q = maskedPilotKernel c A q := by
  grind [maskedPilotKernel, restrictPilotField]

theorem maskedPilotKernel_memLp_of_supported_sections
    (hmc : Measurable fun z : Ω × W => c z.1 z.2)
     (hmA : Measurable fun z : W × H => A z.1 z.2)
     (hmq : Measurable q) (hq : ∀ w, q w ^ 2 = q w)
    (hA : Integrable (fun w => q w * ‖A w‖ ^ 2) ν)
    (hc : ∀ᵐ w ∂ν, q w ≠ 0 → MemLp (fun x => c x w) 2 μ)
     (hL : 0 ≤ L) (hE : ∀ᵐ w ∂ν, q w ≠ 0 → ∫ x, ‖c x w‖ ^ 2 ∂μ ≤ L) :
    MemLp (maskedPilotKernel c A q) 2 ((μ.prod μ).prod ν) := by
  rw [← maskedPilotKernel_restrict_eq c A q]
  have hmc := (restrictPilotField_measurable hmc hmq)
  apply (memLp_two_iff_integrable_sq
    (maskedPilotKernel_measurable hmc hmA hmq).aestronglyMeasurable).2
  simp_rw [maskedPilotKernel_sq_eq hq]
  exact weightedPilotKernel_integrable hmc hmA hmq
    (Filter.Eventually.of_forall fun w => (hq w).symm ▸ by positivity) hA (restrictPilotField_memLp hc) hL (restrictPilotField_energy_le hL hE)

theorem maskedPilotKernel_energy_le_of_supported_sections
    (hmc : Measurable fun z : Ω × W => c z.1 z.2)
     (hmA : Measurable fun z : W × H => A z.1 z.2)
     (hmq : Measurable q) (hq : ∀ w, q w ^ 2 = q w)
    (hA : Integrable (fun w => q w * ‖A w‖ ^ 2) ν)
    (hc : ∀ᵐ w ∂ν, q w ≠ 0 → MemLp (fun x => c x w) 2 μ)
     (hL : 0 ≤ L) (hE : ∀ᵐ w ∂ν, q w ≠ 0 → ∫ x, ‖c x w‖ ^ 2 ∂μ ≤ L) :
    ∫ z, maskedPilotKernel c A q z ^ 2 ∂(μ.prod μ).prod ν ≤
      L ^ 2 * ∫ w, q w * ‖A w‖ ^ 2 ∂ν := by
  rw [← maskedPilotKernel_restrict_eq c A q]
  simp_rw [maskedPilotKernel_sq_eq hq]
  exact weightedPilotKernel_energy_le (restrictPilotField_measurable hmc hmq) hmA hmq
    (Filter.Eventually.of_forall fun w => (hq w).symm ▸ by positivity) hA (restrictPilotField_memLp hc) hL (restrictPilotField_energy_le hL hE)
end

end NearlyMinimax.PilotFields

namespace NearlyMinimax.PairUStatistic
section
variable {E I : Type*} [MeasurableSpace E] [MeasurableSpace I]
variable [MeasurableSingletonClass I]
variable {μ : Measure E} [IsProbabilityMeasure μ]

theorem partition_pairAverage_centered_sq_le [MeasurableSpace Ω]
    {ν } [IsProbabilityMeasure ν] (hn : 2 ≤ n)
    (X : Fin n → Ω → E) (hind : ProbabilityTheory.iIndepFun X ν)
    (hX : ∀ i, MeasurePreserving (X i) ν μ)
    (label : E → I) (hlabel : Measurable label)
     (hmK : Measurable K) (hK : MemLp K 2 (μ.prod μ))
    (hsym : ∀ x y, K (x, y) = K (y, x))
    (hsupport : ∀ x y, label x ≠ label y → K (x, y) = 0)
     (hcap : ∀ i, μ.real (label ⁻¹' {i}) ≤ cap) :
    ∫ x, (pairAverage n K (fun i => X i x) - ∫ z, K z ∂μ.prod μ) ^ 2 ∂ν ≤
      (4 / n * cap + 2 / (n * (n - 1 : ℕ))) *
        ∫ z, K z ^ 2 ∂μ.prod μ := by
  apply (pairAverage_centered_sq_le hn X hind hX hmK hK hsym).trans
  have he := mul_le_mul_of_nonneg_left
    ((by
      have hsec : ∀ᵐ x ∂μ, MemLp (fun y => K (x, y)) 2 μ :=
        PilotFields.memLp_sections hK
      exact LE.le.trans_eq (by
          apply integral_mono_ae ((by simpa [integral_mul_const, rowIntegral, pow_two] using (row_product_integrable hK).integral_prod_left))
            (hK.integrable_sq.integral_prod_left.const_mul cap)
          filter_upwards [hsec] with x hx
          let S := label ⁻¹' {label x}
          have hS : MeasurableSet S := (measurableSet_singleton _).preimage hlabel
          have he : S.indicator (fun y => K (x, y)) = fun y => K (x, y) := by
            funext y
            by_cases hy : y ∈ S
            · simp_all
            · rw [indicator_of_notMem hy]
              grind
          have he₂ : S.indicator (fun y => K (x, y) ^ 2) = fun y => K (x, y) ^ 2 := by
            simp_all
          have hrestrict : (μ.restrict S).real univ = μ.real S := by
            simp
          calc
            _ = _ := by
              rw [← integral_indicator hS, he]
              rfl
            _ ≤ _ :=
              LocalizationL2.integral_sq_le_mass_mul_integral_sq (hx.restrict S)
            _ = _ := by
              rw [hrestrict, ← integral_indicator hS, he₂]
            _ ≤ _ := mul_le_mul_of_nonneg_right (by grind)
              (by positivity)) (by rw [integral_const_mul, integral_prod _ hK.integrable_sq]) : ∫ x, rowIntegral (μ := μ) K x ^ 2 ∂μ ≤
      cap * ∫ z, K z ^ 2 ∂μ.prod μ))
    (by positivity : 0 ≤ 4 / (n : ℝ))
  nlinarith
end

section
variable {E I : Type*} [MeasurableSpace E] [MeasurableSpace I]
variable [MeasurableSingletonClass I]
variable {μ : Measure E} [IsProbabilityMeasure μ]

def weightedSymmetrization (weight) (G : E × E → ℝ) (z) :=
  weight / 4 * (G z + G z.swap)

theorem weightedSymmetrization_memLp (weight)
    (hG : MemLp G 2 (μ.prod μ)) : MemLp (weightedSymmetrization weight G) 2 (μ.prod μ) :=
  (hG.add (hG.comp_measurePreserving Measure.measurePreserving_swap)).const_mul _

theorem weighted_pair_centered_sq_le [MeasurableSpace Ω]
    {ν } [IsProbabilityMeasure ν] (hn : 2 ≤ n)
    (X : Fin n → Ω → E) (hind : ProbabilityTheory.iIndepFun X ν)
    (hX : ∀ i, MeasurePreserving (X i) ν μ)
    (label : E → I) (hlabel : Measurable label)
     (hmG : Measurable G) (hG : MemLp G 2 (μ.prod μ))
    (hsupport : ∀ x y, label x ≠ label y → G (x, y) = 0)
     (hweight : 0 < weight) (hcap : 0 ≤ cap)
    (hmass : ∀ i, μ.real (label ⁻¹' {i}) ≤ cap) (hP : weight * cap ≤ P) :
    ∫ x, (pairAverage n (weightedSymmetrization weight G) (fun i => X i x) -
      weight / 2 * ∫ z, G z ∂μ.prod μ) ^ 2 ∂ν ≤
      (P / n + weight / (2 * n * (n - 1 : ℕ))) *
        (weight * ∫ z, G z ^ 2 ∂μ.prod μ) := by
  have weightedSymmetrization_measurable : Measurable (weightedSymmetrization weight G) := (hmG.add (hmG.comp measurable_swap)).const_mul _
  have weightedSymmetrization_symmetric (x y : E) : weightedSymmetrization weight G (x, y) = weightedSymmetrization weight G (y, x) := by grind [weightedSymmetrization]
  have hv := partition_pairAverage_centered_sq_le hn X hind hX label hlabel
    (weightedSymmetrization_measurable) (weightedSymmetrization_memLp weight hG)
    (weightedSymmetrization_symmetric) ((by grind [weightedSymmetrization]))
    hmass
  rw [(by
    have ha := integral_add (hG.integrable (by simp)) ((hG.comp_measurePreserving Measure.measurePreserving_swap).integrable
      (by simp))
    simp at ha
    unfold weightedSymmetrization
    rw [integral_const_mul, ha, integral_prod_swap G]
    ring : ∫ z, weightedSymmetrization weight G z ∂μ.prod μ =
    weight / 2 * ∫ z, G z ∂μ.prod μ)] at hv
  apply hv.trans
  apply (mul_le_mul_of_nonneg_left ((by
    have h₁ := hG.integrable_sq
    have h₂ := (hG.comp_measurePreserving Measure.measurePreserving_swap).integrable_sq
    calc
      _ ≤ ∫ z : E × E, weight ^ 2 / 8 * (G z ^ 2 + G z.swap ^ 2) ∂μ.prod μ := by
        apply integral_mono (weightedSymmetrization_memLp weight hG).integrable_sq
          (by fun_prop)
        intro z
        have hs : (G z + G z.swap) ^ 2 ≤ 2 * (G z ^ 2 + G z.swap ^ 2) := by
          nlinarith [sq_nonneg (G z - G z.swap)]
        dsimp [weightedSymmetrization]
        nlinarith
      _ = _ := by
        have ha := integral_add h₁ h₂
        simp at ha
        rw [integral_const_mul, ha, integral_prod_swap fun z => G z ^ 2]
        ring : ∫ z, weightedSymmetrization weight G z ^ 2 ∂μ.prod μ ≤
    weight ^ 2 / 4 * ∫ z, G z ^ 2 ∂μ.prod μ)) (by positivity)).trans
  have hn0 : 0 < (n : ℝ) := by positivity
  have henergy : 0 ≤ ∫ z, G z ^ 2 ∂μ.prod μ := by positivity
  have hscale : (4 / n * cap + 2 / (n * (n - 1 : ℕ))) * (weight ^ 2 / 4) =
      (weight * cap / n + weight / (2 * n * (n - 1 : ℕ))) * weight := by
    ring
  have hb := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (add_le_add_right (div_le_div_of_nonneg_right hP hn0.le)
        (weight / 2 * n * n - 1)) hweight.le) henergy
  nlinarith
end

end NearlyMinimax.PairUStatistic

namespace NearlyMinimax
theorem two_stage_mean_squared_bound
    [MeasurableSpace P] [MeasurableSpace X]
    (μ ν) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T : P × X → ℝ) (L b) (hmT : Measurable T) (hmL : Measurable L)
    (hb : Integrable b μ) (hb0 : ∀ᵐ p ∂μ, 0 ≤ b p)
     (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hconditional : ∀ᵐ p ∂μ,
      ∫⁻ x, ENNReal.ofReal ((T (p, x) - L p) ^ 2) ∂ν ≤ ENNReal.ofReal (a * b p))
    (hmean : ∫⁻ p, ENNReal.ofReal ((L p - c) ^ 2) ∂μ ≤ ENNReal.ofReal d) :
    ∫⁻ z, ENNReal.ofReal ((T z - c) ^ 2) ∂μ.prod ν ≤
      ENNReal.ofReal (2 * a * ∫ p, b p ∂μ + 2 * d) := by
  let f := fun z => ENNReal.ofReal ((T z - L z.1) ^ 2)
  let g : P × X → ℝ≥0∞ := fun z => ENNReal.ofReal ((L z.1 - c) ^ 2)
  have hf : Measurable f := by fun_prop
  have hg : Measurable g := by fun_prop
  have heval : ∫⁻ z, f z ∂μ.prod ν ≤ ENNReal.ofReal (a * ∫ p, b p ∂μ) := by
    rw [lintegral_prod _ hf.aemeasurable]
    apply (lintegral_mono_ae hconditional).trans
    rw [← ofReal_integral_eq_lintegral_ofReal (hb.const_mul a) (hb0.mono fun _ hp => mul_nonneg ha hp), integral_const_mul]
  have hmean' : ∫⁻ z, g z ∂μ.prod ν ≤ ENNReal.ofReal d := by
    rw [lintegral_prod _ hg.aemeasurable]
    simp [g]
    gcongr
  calc
    _ ≤ ∫⁻ z, (2 : ℝ≥0∞) * f z + 2 * g z ∂μ.prod ν := by
      gcongr with z
      have hs : (T z - c) ^ 2 ≤ 2 * (T z - L z.1) ^ 2 + 2 * (L z.1 - c) ^ 2 := by
        nlinarith [sq_nonneg (T z - L z.1 - (L z.1 - c))]
      simpa [ENNReal.ofReal_add (by positivity : 0 ≤ 2 * (T z - L z.1) ^ 2)
        (by positivity : 0 ≤ 2 * (L z.1 - c) ^ 2)] using ENNReal.ofReal_le_ofReal hs
    _ = 2 * (∫⁻ z, f z ∂μ.prod ν) + 2 * (∫⁻ z, g z ∂μ.prod ν) := by
      have hf2 : Measurable fun z => 2 * f z := measurable_const.mul hf
      simp_all
    _ ≤ 2 * ENNReal.ofReal _ + 2 * ENNReal.ofReal d := by
      gcongr
    _ = _ := by
      rw [show 2 = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by simp),
        ← ENNReal.ofReal_mul (by simp),
        ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (mul_nonneg ha (integral_nonneg_of_ae hb0))) (mul_nonneg (by norm_num) hd)]
      ring

end NearlyMinimax

namespace NearlyMinimax.PairUStatistic
section
variable {P Ω E I : Type*} [MeasurableSpace P] [MeasurableSpace Ω]
  [MeasurableSpace E] [MeasurableSpace I] [MeasurableSingletonClass I]
variable {π : Measure P} {ν : Measure Ω} {μ : Measure E}
  [IsProbabilityMeasure π] [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

def fieldPairAverage (n weight) (G : P → E × E → ℝ)
    (X : Fin n → Ω → E) (z : P × Ω) :=
  pairAverage n (weightedSymmetrization weight (G z.1)) fun i => X i z.2

theorem fieldPairAverage_measurable (n weight)
    (hmG : Measurable fun z : P × E × E => G z.1 z.2)
    (X : Fin n → Ω → E) (hX : ∀ i, Measurable (X i)) :
    Measurable (fieldPairAverage n weight G X) := by
  unfold fieldPairAverage pairAverage
  unfold weightedSymmetrization
  fun_prop

def fieldPairMean (weight) (G : P → E × E → ℝ) (p) :=
  weight / 2 * ∫ z, G p z ∂μ.prod μ

theorem fieldPairAverage_two_stage_mse_le (hn : 2 ≤ n)
    (X) (hind : iIndepFun X ν)
    (hX : ∀ i, MeasurePreserving (X i) ν μ)
    (label : E → I) (hlabel : Measurable label)
    (hmG : Measurable fun z : P × E × E => G z.1 z.2)
    (hG : MemLp (fun z => G z.1 z.2) 2 (π.prod (μ.prod μ)))
    (hsupport : ∀ p x y, label x ≠ label y → G p (x, y) = 0)
     (hw : 0 < weight) (hcap : 0 ≤ cap)
    (hmass : ∀ i, μ.real (label ⁻¹' {i}) ≤ cap) (hbound : weight * cap ≤ bound)
    (hd : 0 ≤ d)
    (hmean : ∫⁻ p, ENNReal.ofReal ((fieldPairMean (μ := μ) weight G p - c) ^ 2) ∂π ≤
      ENNReal.ofReal d) :
    ∫⁻ z, ENNReal.ofReal ((fieldPairAverage n weight G X z - c) ^ 2) ∂π.prod ν ≤
      ENNReal.ofReal (2 *
        (bound / n + weight / (2 * n * (n - 1 : ℕ))) *
        (weight * ∫ z : P × E × E, G z.1 z.2 ^ 2 ∂π.prod (μ.prod μ)) + 2 * d) := by
  let b := fun p => weight * ∫ z, G p z ^ 2 ∂μ.prod μ
  have hbn : 0 ≤ bound := by nlinarith
  have ha : 0 ≤ bound / n + weight / (2 * n * (n - 1 : ℕ)) := by positivity
  have fieldPairMean_measurable : Measurable (fieldPairMean (μ := μ) weight G) := hmG.stronglyMeasurable.integral_prod_right'.measurable.const_mul _
  have hr := NearlyMinimax.two_stage_mean_squared_bound π ν
    _ _ b
    (fieldPairAverage_measurable n weight hmG X fun i => (hX i).measurable)
    (fieldPairMean_measurable) (hG.integrable_sq.integral_prod_left.const_mul weight) (Filter.Eventually.of_forall fun p =>
    by positivity) ha hd (by
    filter_upwards [PilotFields.memLp_sections hG] with p hp
    unfold fieldPairAverage fieldPairMean
    have hT : MemLp (fun x => pairAverage n (weightedSymmetrization weight (G p)) (fun i => X i x) -
        weight / 2 * ∫ z, G p z ∂μ.prod μ) 2 ν :=
      (pairAverage_memLp_two X hind hX (weightedSymmetrization_memLp weight hp)).sub (memLp_const _)
    rw [← ofReal_integral_eq_lintegral_ofReal hT.integrable_sq
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_mono (weighted_pair_centered_sq_le hn X hind hX label hlabel
      (by fun_prop) hp (hsupport p) hw hcap hmass hbound)) hmean
  have he : ∫ p, b p ∂π = weight * ∫ z : P × E × E, G z.1 z.2 ^ 2 ∂π.prod (μ.prod μ) := by
    rw [integral_const_mul, integral_prod _ hG.integrable_sq]
  grind
end

end NearlyMinimax.PairUStatistic

namespace NearlyMinimax
def regularObservationLabel (k) (hk : 0 < k) :
    Observation d → Fin d → Fin k := fun z => regularGridCell k hk z.1

theorem regularObservationLabel_measurable (k hk) :
    Measurable (regularObservationLabel (d := d) k hk) :=
  (regular_grid_cell_measurable k hk).comp measurable_fst

theorem regularObservationLabel_fiber (k hk c) :
    regularObservationLabel (d := d) k hk ⁻¹' {c} =
      Prod.fst ⁻¹' regularGridCell k hk ⁻¹' {c} := rfl

theorem regularObservationLabel_mass (C θ) (hθ : Admissible C θ) (k hk)
    (c : Fin d → Fin k) :
    (observationLaw θ).real (regularObservationLabel k hk ⁻¹' {c}) =
      regularGridProbability θ k hk c := (observationLaw_fst_measurePreserving C θ hθ).measureReal_preimage
    ((measurableSet_singleton c).preimage (regular_grid_cell_measurable k hk)).nullMeasurableSet

section
attribute [local instance] Classical.propDecidable
section Partition
variable {E I : Type*} [MeasurableSpace E] [Fintype I] [MeasurableSpace I]
  [MeasurableSingletonClass I] [MeasurableEq I]
variable (μ : Measure E) [IsProbabilityMeasure μ]
  (label : E → I) (hlabel : Measurable label)
  (r : E → ℝ) (hmr : Measurable r)
include hlabel hmr

def localizedResponseOperatorEnergy (V z) :=
  sameLabelKernel label z * ‖pairScoreOperator V (r z.1) (r z.2)‖ ^ 2

theorem localizedResponseOperatorEnergy_integrable (V)
    (hr4 : Integrable (fun x => r x ^ 4) μ) :
    Integrable (localizedResponseOperatorEnergy label r V) (μ.prod μ) := by
  let G := labelLocalizedKernel label fun x => r x ^ 4
  have hG := labelLocalizedKernel_integrable μ label hlabel _ hr4
  have hi : Integrable (fun z =>
      6 * G z + 6 * G z.swap + (6 + 8 * V ^ 2) * sameLabelKernel label z) _ :=
    ((hG.const_mul 6).add ((integrable_swap_iff.mpr hG).const_mul 6)).add (((sameLabelKernel_memLp μ label hlabel).integrable (by norm_num)).const_mul _)
  have hm : Measurable (localizedResponseOperatorEnergy label r V) := by
    apply (sameLabelKernel_measurable label hlabel).mul
    exact (((((InnerProductSpace.rankOne ℝ).continuous.comp pairResponseVector_continuous).clm_apply
        pairResponseVector_continuous |>.sub continuous_const)).measurable.comp
      ((hmr.comp measurable_fst).prodMk (hmr.comp measurable_snd))).norm.pow_const 2
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards [] with z
  by_cases he : label z.1 = label z.2
  · have hb := pairScoreOperator_norm_sq_le V (r z.1) (r z.2)
    simpa [localizedResponseOperatorEnergy, sameLabelKernel, he, labelLocalizedKernel, G] using
      by linarith
  · simp [localizedResponseOperatorEnergy, sameLabelKernel, labelLocalizedKernel, G,
      he, Ne.symm he]

theorem localizedResponseOperatorEnergy_integral_le (V B4)
    (hr4 : Integrable (fun x => r x ^ 4) μ)
    (hloc : ∀ i, ∫ x, (label ⁻¹' {i}).indicator (fun x => r x ^ 4) x ∂μ ≤
      B4 * μ.real (label ⁻¹' {i})) :
    ∫ z, localizedResponseOperatorEnergy label r V z ∂μ.prod μ ≤
      (12 * B4 + 6 + 8 * V ^ 2) * ∑ i : I, μ.real (label ⁻¹' {i}) ^ 2 := by
  let G := labelLocalizedKernel label fun x => r x ^ 4
  have hG : Integrable G _ := labelLocalizedKernel_integrable μ label hlabel _ hr4
  have hGs : Integrable (fun z : E × E => G z.swap) _ :=
    integrable_swap_iff.mpr hG
  have hq := (sameLabelKernel_memLp μ label hlabel).integrable (by norm_num)
  have hupper := labelLocalizedKernel_integral_le μ label hlabel _ hr4 B4 hloc
  have hb : ∫ z, localizedResponseOperatorEnergy label r V z ∂μ.prod μ ≤
      ∫ z : E × E, 6 * G z + 6 * G z.swap +
        (6 + 8 * V ^ 2) * sameLabelKernel label z ∂μ.prod μ := by
    apply integral_mono (by grind [localizedResponseOperatorEnergy_integrable])
      (((hG.const_mul 6).add (hGs.const_mul 6)).add (hq.const_mul _))
    intro z
    simp
    by_cases he : label z.1 = label z.2
    · have hb := pairScoreOperator_norm_sq_le V (r z.1) (r z.2)
      simp only [localizedResponseOperatorEnergy, sameLabelKernel, he, if_pos, labelLocalizedKernel, G, Prod.fst_swap, Prod.snd_swap, one_mul]
      linarith
    · simp [localizedResponseOperatorEnergy, sameLabelKernel, labelLocalizedKernel, G,
        he, Ne.symm he]
  have ha := integral_add ((hG.const_mul 6).add (hGs.const_mul 6)) (hq.const_mul (6 + 8 * V ^ 2))
  have ha' := integral_add (hG.const_mul 6) (hGs.const_mul 6)
  simp only [Pi.add_apply] at ha ha'
  rw [ha, ha', integral_const_mul, integral_const_mul, integral_const_mul,
    integral_prod_swap G, sameLabelKernel_integral μ label hlabel] at hb
  linarith

end Partition

def responseOperatorEnergyBound (C : ModelConstants d) :=
  12 * responseFourthBound C + 6 + 8 * C.varianceUpper ^ 2

theorem responseOperatorEnergyBound_pos (C : ModelConstants d) :
    0 < responseOperatorEnergyBound C := by
  have h4 := responseFourthBound_pos C
  unfold responseOperatorEnergyBound
  positivity

theorem regularResponseOperatorEnergy_integrable (C)
    (θ : RegressionParameter d) (hθ : Admissible C θ) (k hk) :
    Integrable (localizedResponseOperatorEnergy (regularObservationLabel k hk)
      Prod.snd θ.variance) ((observationLaw θ).prod (observationLaw θ)) := by
  let := observationLaw_isProbability C θ hθ
  exact localizedResponseOperatorEnergy_integrable _ _
    (regularObservationLabel_measurable k hk) Prod.snd measurable_snd θ.variance
      (observationLaw_response_fourth_integrable C θ hθ)

end

section
set_option synthInstance.maxHeartbeats 200000
def pairCovariates (z : Observation d × Observation d) :=
  (z.1.1, z.2.1)

theorem observationPair_covariates_measurePreserving (C)
    (θ : RegressionParameter d) (hθ : Admissible C θ) :
    MeasurePreserving pairCovariates ((observationLaw θ).prod (observationLaw θ))
      ((designLaw θ).prod (designLaw θ)) := by
  let := observationLaw_isProbability C θ hθ
  exact (observationLaw_fst_measurePreserving C θ hθ).prod
    (observationLaw_fst_measurePreserving C θ hθ)

def rawModelPairScore (θ : RegressionParameter d)
    (k hk) (c : Ω → Covariate d × Covariate d → PairVector)
    (p : Ω × Ω) (z) :=
  sameLabelKernel (regularObservationLabel k hk) z *
    ⟪c p.1 (pairCovariates z), pairScoreOperator θ.variance z.1.2 z.2.2
      (c p.2 (pairCovariates z))⟫

theorem observationPairScoreOperator_measurable_apply (V) :
    Measurable fun z : (Observation d × Observation d) × PairVector =>
      pairScoreOperator V z.1.1.2 z.1.2.2 z.2 := by
  have hv : Continuous fun z : (Observation d × Observation d) × PairVector =>
      pairResponseVector z.1.1.2 z.1.2.2 :=
    pairResponseVector_continuous.comp
      (continuous_fst.fst.snd.prodMk continuous_fst.snd.snd)
  have hi : Continuous fun z : (Observation d × Observation d) × PairVector =>
      ⟪pairResponseVector z.1.1.2 z.1.2.2, z.2⟫ := hv.inner continuous_snd
  exact ((hi.smul hv).sub (by fun_prop)).measurable

theorem pilotOnObservations_measurable [MeasurableSpace Ω]
    {c : Ω → Covariate d × Covariate d → PairVector}
    (hmc : Measurable fun z : Ω × Covariate d × Covariate d => c z.1 z.2) :
    Measurable fun z : Ω × Observation d × Observation d => c z.1 (pairCovariates z.2) :=
  hmc.comp (measurable_fst.prodMk (((measurable_fst.fst.prodMk measurable_snd.fst)).comp measurable_snd))

theorem rawModelPairScore_measurable [MeasurableSpace Ω]
    (θ k hk)
    (hmc : Measurable fun z : Ω × Covariate d × Covariate d => c z.1 z.2) :
    Measurable fun z : (Ω × Ω) × Observation d × Observation d => rawModelPairScore θ k hk c z.1 z.2 := PilotFields.maskedPilotKernel_measurable
    (c := fun x z => c x (pairCovariates z))
    (A := fun z => pairScoreOperator θ.variance z.1.2 z.2.2)
    (pilotOnObservations_measurable hmc)
    (observationPairScoreOperator_measurable_apply θ.variance)
    (sameLabelKernel_measurable _
      (regularObservationLabel_measurable k hk))

theorem rawModelPairScore_memLp [MeasurableSpace Ω]
    (π) [IsProbabilityMeasure π] (C θ) (hθ : Admissible C θ) (k hk)
    (hmc : Measurable fun z : Ω × Covariate d × Covariate d => c z.1 z.2)
    (hc : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
      sameLabelKernel (regularGridCell k hk) w ≠ 0 → MemLp (fun x => c x w) 2 π)
     (hL : 0 ≤ L) (hE : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
      sameLabelKernel (regularGridCell k hk) w ≠ 0 → ∫ x, ‖c x w‖ ^ 2 ∂π ≤ L) :
    MemLp (fun z => rawModelPairScore θ k hk c z.1 z.2)
      2 ((π.prod π).prod ((observationLaw θ).prod (observationLaw θ))) := by
  let := observationLaw_isProbability C θ hθ
  have hmp := observationPair_covariates_measurePreserving C θ hθ
  apply PilotFields.maskedPilotKernel_memLp_of_supported_sections
    (c := fun x z => c x (pairCovariates z))
    (A := fun z => pairScoreOperator θ.variance z.1.2 z.2.2)
    (pilotOnObservations_measurable hmc)
    (observationPairScoreOperator_measurable_apply θ.variance)
    (sameLabelKernel_measurable _
      (regularObservationLabel_measurable k hk))
  · unfold sameLabelKernel
    simp
  · exact regularResponseOperatorEnergy_integrable C θ hθ k hk
  · exact hmp.quasiMeasurePreserving.ae hc
  · exact hL
  · exact hmp.quasiMeasurePreserving.ae hE

theorem rawModelPairScore_energy_le [MeasurableSpace Ω]
    (π) [IsProbabilityMeasure π] (C θ) (hθ : Admissible C θ) (k hk)
    (hmc : Measurable fun z : Ω × Covariate d × Covariate d => c z.1 z.2)
    (hc : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
      sameLabelKernel (regularGridCell k hk) w ≠ 0 → MemLp (fun x => c x w) 2 π)
     (hL : 0 ≤ L) (hE : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
      sameLabelKernel (regularGridCell k hk) w ≠ 0 → ∫ x, ‖c x w‖ ^ 2 ∂π ≤ L) :
    ∫ z : (Ω × Ω) × Observation d × Observation d, rawModelPairScore θ k hk c z.1 z.2 ^ 2
      ∂(π.prod π).prod ((observationLaw θ).prod (observationLaw θ)) ≤
      L ^ 2 * (responseOperatorEnergyBound C * (C.densityUpper / k ^ d)) := by
  let := observationLaw_isProbability C θ hθ
  have hmp := observationPair_covariates_measurePreserving C θ hθ
  exact (PilotFields.maskedPilotKernel_energy_le_of_supported_sections
    (A := fun z : Observation d × Observation d => pairScoreOperator θ.variance z.1.2 z.2.2)
    (pilotOnObservations_measurable hmc)
    (observationPairScoreOperator_measurable_apply θ.variance)
    (sameLabelKernel_measurable _
      (regularObservationLabel_measurable k hk))
    (by simp [sameLabelKernel])
    (regularResponseOperatorEnergy_integrable C θ hθ k hk)
    (hmp.quasiMeasurePreserving.ae hc) hL (hmp.quasiMeasurePreserving.ae hE)).trans (mul_le_mul_of_nonneg_left ((by
      let := observationLaw_isProbability C θ hθ
      have hb := localizedResponseOperatorEnergy_integral_le _ _
        (regularObservationLabel_measurable k hk) Prod.snd measurable_snd θ.variance
        _ (observationLaw_response_fourth_integrable C θ hθ) (by
          intro i
          rw [regularObservationLabel_mass C θ hθ k hk i]
          exact observationLaw_localized_fourth_integral_le C θ hθ _
            ((measurableSet_singleton i).preimage (regular_grid_cell_measurable k hk)))
      simp_rw [regularObservationLabel_mass C θ hθ k hk] at hb
      have hV0 := C.varianceLower_pos.le.trans hθ.2.2.2.2.2.1
      have hVup := hθ.2.2.2.2.2.2.1
      have hvsq : θ.variance ^ 2 ≤ C.varianceUpper ^ 2 := by gcongr
      have hmass : 0 ≤ regularGridCollisionMass θ k hk := by
        unfold regularGridCollisionMass
        positivity
      change _ ≤ (12 * responseFourthBound C + 6 + 8 * θ.variance ^ 2) *
        regularGridCollisionMass θ k hk at hb
      exact le_trans (by
          unfold responseOperatorEnergyBound
          nlinarith) (mul_le_mul_of_nonneg_left (regularGridCollisionMass_upper C θ hθ k hk)
          (responseOperatorEnergyBound_pos C).le) : ∫ z, localizedResponseOperatorEnergy (regularObservationLabel k hk)
      Prod.snd θ.variance z ∂(observationLaw θ).prod (observationLaw θ) ≤
      responseOperatorEnergyBound C * (C.densityUpper / k ^ d)))
    (sq_nonneg L))
end

section
set_option synthInstance.maxHeartbeats 200000
theorem observationPairNoiseOperator_energy_integrable (C θ) (hθ : Admissible C θ) (k hk) :
    Integrable (fun z : Observation d × Observation d =>
      sameLabelKernel (regularObservationLabel k hk) z * ‖pairNoiseOperator‖ ^ 2)
      ((observationLaw θ).prod (observationLaw θ)) := by
  let := observationLaw_isProbability C θ hθ
  exact ((sameLabelKernel_memLp _ _
    (regularObservationLabel_measurable k hk)).integrable (by norm_num)).mul_const _

def rawModelPairNoise (k hk)
    (c : Ω → Covariate d × Covariate d → PairVector)
    (p : Ω × Ω) (z) :=
  sameLabelKernel (regularObservationLabel k hk) z *
    ⟪c p.1 (pairCovariates z), pairNoiseOperator (c p.2 (pairCovariates z))⟫

theorem rawModelPairNoise_measurable [MeasurableSpace Ω]
    (k hk)
    (hmc : Measurable fun z : Ω × Covariate d × Covariate d => c z.1 z.2) :
    Measurable fun z : (Ω × Ω) × Observation d × Observation d => rawModelPairNoise k hk c z.1 z.2 := PilotFields.maskedPilotKernel_measurable
    (c := fun x z => c x (pairCovariates z))
    (A := fun _ => pairNoiseOperator)
    (pilotOnObservations_measurable hmc)
    (pairNoiseOperator.continuous.measurable.comp measurable_snd)
    (sameLabelKernel_measurable _
      (regularObservationLabel_measurable k hk))

theorem rawModelPairNoise_memLp [MeasurableSpace Ω]
    (π) [IsProbabilityMeasure π] (C θ) (hθ : Admissible C θ) (k hk)
    (hmc : Measurable fun z : Ω × Covariate d × Covariate d => c z.1 z.2)
    (hc : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
      sameLabelKernel (regularGridCell k hk) w ≠ 0 → MemLp (fun x => c x w) 2 π)
     (hL : 0 ≤ L) (hE : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
      sameLabelKernel (regularGridCell k hk) w ≠ 0 → ∫ x, ‖c x w‖ ^ 2 ∂π ≤ L) :
    MemLp (fun z => rawModelPairNoise k hk c z.1 z.2)
      2 ((π.prod π).prod ((observationLaw θ).prod (observationLaw θ))) := by
  let := observationLaw_isProbability C θ hθ
  have hmp := observationPair_covariates_measurePreserving C θ hθ
  apply PilotFields.maskedPilotKernel_memLp_of_supported_sections
    (c := fun x z => c x (pairCovariates z))
    (A := fun _ => pairNoiseOperator)
    (pilotOnObservations_measurable hmc)
    (pairNoiseOperator.continuous.measurable.comp measurable_snd)
    (sameLabelKernel_measurable _
      (regularObservationLabel_measurable k hk))
  · unfold sameLabelKernel
    simp
  · exact observationPairNoiseOperator_energy_integrable C θ hθ k hk
  · exact hmp.quasiMeasurePreserving.ae hc
  · exact hL
  · exact hmp.quasiMeasurePreserving.ae hE

theorem rawModelPairNoise_energy_le [MeasurableSpace Ω]
    (π) [IsProbabilityMeasure π] (C θ) (hθ : Admissible C θ) (k hk)
    (hmc : Measurable fun z : Ω × Covariate d × Covariate d => c z.1 z.2)
    (hc : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
      sameLabelKernel (regularGridCell k hk) w ≠ 0 → MemLp (fun x => c x w) 2 π)
     (hL : 0 ≤ L) (hE : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
      sameLabelKernel (regularGridCell k hk) w ≠ 0 → ∫ x, ‖c x w‖ ^ 2 ∂π ≤ L) :
    ∫ z : (Ω × Ω) × Observation d × Observation d, rawModelPairNoise k hk c z.1 z.2 ^ 2
      ∂(π.prod π).prod ((observationLaw θ).prod (observationLaw θ)) ≤
      L ^ 2 * (4 * (C.densityUpper / k ^ d)) := by
  let := observationLaw_isProbability C θ hθ
  have hmp := observationPair_covariates_measurePreserving C θ hθ
  exact (PilotFields.maskedPilotKernel_energy_le_of_supported_sections
    (A := fun _ => pairNoiseOperator)
    (pilotOnObservations_measurable hmc)
    (pairNoiseOperator.continuous.measurable.comp measurable_snd)
    (sameLabelKernel_measurable _
      (regularObservationLabel_measurable k hk))
    (by simp [sameLabelKernel])
    (observationPairNoiseOperator_energy_integrable C θ hθ k hk)
    (hmp.quasiMeasurePreserving.ae hc) hL (hmp.quasiMeasurePreserving.ae hE)).trans (mul_le_mul_of_nonneg_left ((by
      let := observationLaw_isProbability C θ hθ
      rw [integral_mul_const, sameLabelKernel_integral _ _
        (regularObservationLabel_measurable k hk)]
      simp_rw [regularObservationLabel_mass C θ hθ k hk]
      change regularGridCollisionMass θ k hk * ‖pairNoiseOperator‖ ^ 2 ≤ _
      have hN : ‖pairNoiseOperator‖ ^ 2 ≤ 4 := by
        have h := pow_le_pow_left₀ (norm_nonneg _) pairNoiseOperator_norm_le 2
        linarith
      exact (mul_le_mul_of_nonneg_left hN (by
        unfold regularGridCollisionMass
        positivity)).trans (by have h := regularGridCollisionMass_upper C θ hθ k hk; linarith)))
    (sq_nonneg L))
end

theorem observationPair_integral_conditioning (C θ) (hθ : Admissible C θ)
    (g : Observation d × Observation d → ℝ)
    (hg : Integrable g ((observationLaw θ).prod (observationLaw θ))) :
    ∫ z, g z ∂(observationLaw θ).prod (observationLaw θ) =
      ∫ x : Covariate d × Covariate d,
        ∫ u : ℝ × ℝ, g ((x.1, θ.regression x.1 + u.1),
          (x.2, θ.regression x.2 + u.2)) ∂(θ.errors x.1).prod (θ.errors x.2)
        ∂(designLaw θ).prod (designLaw θ) := by
  let := observationLaw_isProbability C θ hθ
  let := designLaw_isProbability C θ hθ
  have ho := measurePreserving_finTwoArrow (observationLaw θ)
  have hi :=
    ho.integrable_comp_of_integrable hg
  have he : ∀ x : Fin 2 → Covariate d,
      ∫ u, g ((x 0, θ.regression (x 0) + u 0), (x 1, θ.regression (x 1) + u 1))
        ∂conditionalErrorLaw θ x =
      ∫ u : ℝ × ℝ, g ((x 0, θ.regression (x 0) + u.1),
        (x 1, θ.regression (x 1) + u.2)) ∂(θ.errors (x 0)).prod (θ.errors (x 1)) := by
    intro x
    exact (measurePreserving_piFinTwo fun i => θ.errors (x i)).integral_comp'
      fun u => g ((x 0, θ.regression (x 0) + u.1),
        (x 1, θ.regression (x 1) + u.2))
  calc
    _ = _ :=
      (ho.integral_comp' g).symm
    _ = ∫ x : Fin 2 → Covariate d,
        ∫ u, g ((x 0, θ.regression _ + u 0), (x 1, θ.regression _ + u 1))
          ∂conditionalErrorLaw θ x ∂designVectorLaw θ 2 := (by
            let := designLaw_isProbability C θ hθ
            let : IsProbabilityMeasure (designVectorLaw θ 2) :=
              inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
            have hm := samplesFromDesignErrors_measurable (n := 2) θ hθ.2.1
            have hmap : Integrable (fun x => g (MeasurableEquiv.finTwoArrow x))
                (((designVectorLaw θ 2).compProd (conditionalErrorKernel θ 2)).map
                  (samplesFromDesignErrors θ)) := by
              rwa [← sampleLaw_eq_conditional_map C θ hθ]
            have hcomp : Integrable (fun z => (fun x => g (MeasurableEquiv.finTwoArrow x)) (samplesFromDesignErrors θ z))
                ((designVectorLaw θ 2).compProd (conditionalErrorKernel θ 2)) := hmap.comp_measurable hm
            rw [sampleLaw_eq_conditional_map C θ hθ,
              integral_map hm.aemeasurable hmap.aestronglyMeasurable,
              Measure.integral_compProd hcomp]
            rfl : ∫ z, (fun x => g (MeasurableEquiv.finTwoArrow x)) z ∂sampleLaw θ 2 =
            ∫ x, ∫ u, (fun x => g (MeasurableEquiv.finTwoArrow x)) (samplesFromDesignErrors θ (x, u))
              ∂conditionalErrorLaw θ x ∂designVectorLaw θ 2)
    _ = ∫ x : Fin 2 → Covariate d,
        ∫ u : ℝ × ℝ, g ((x 0, θ.regression (x 0) + u.1),
          (x 1, θ.regression (x 1) + u.2)) ∂(θ.errors (x 0)).prod (θ.errors (x 1))
        ∂designVectorLaw θ 2 := by grind
    _ = _ := (measurePreserving_finTwoArrow (designLaw θ)).integral_comp' fun x =>
      ∫ u : ℝ × ℝ, g ((x.1, θ.regression x.1 + u.1),
        (x.2, θ.regression x.2 + u.2)) ∂(θ.errors x.1).prod (θ.errors x.2)

theorem conditional_pairScoreOperator_integral (μ ν)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (fun u => u) 2 μ) (hν : MemLp (fun u => u) 2 ν)
    (hmμ : ∫ u : ℝ, u ∂μ = 0) (hmν : ∫ u : ℝ, u ∂ν = 0)
     (h2μ : ∫ u : ℝ, u ^ 2 ∂μ = V) (h2ν : ∫ u : ℝ, u ^ 2 ∂ν = V)
    (f f' a b) :
    ∫ z : ℝ × ℝ, ⟪a, pairScoreOperator V (f + z.1) (f' + z.2) b⟫ ∂μ.prod ν =
      ⟪a, InnerProductSpace.rankOne ℝ (pairResponseVector f f') (pairResponseVector f f') b⟫ := by
  have hY : MemLp (fun u => f + u) 2 μ := (memLp_const f).add hμ
  have hY' : MemLp (fun u => f' + u) 2 ν := (memLp_const f').add hν
  have product_pairScoreOperator_integral (hm : ∫ x, (fun u => f + u) x ∂μ = f) (hm' : ∫ x, (fun u => f' + u) x ∂ν = f') : ∫ z : ℝ × ℝ, ⟪a, pairScoreOperator V ((fun u => f + u) z.1) ((fun u => f' + u) z.2) b⟫ ∂μ.prod ν =
    ⟪a, InnerProductSpace.rankOne ℝ (pairResponseVector f f') (pairResponseVector f f') b⟫ := by
    have hi := hY.integrable (by simp)
    have hi' := hY'.integrable (by simp)
    have h₀ := (hY'.integrable_sq.comp_snd μ).const_mul (a 0 * b 0)
    have h₁ := (hY.integrable_sq.comp_fst ν).const_mul (a 1 * b 1)
    have h₂ := (hi.mul_prod hi').const_mul (a 0 * b 1 + a 1 * b 0)
    have h₃ := (hi'.comp_snd μ).const_mul (a 0 * b 2 + a 2 * b 0)
    have h₄ := (hi.comp_fst ν).const_mul (a 1 * b 2 + a 2 * b 1)
    have h₅ : Integrable (fun _ => a 2 * b 2) (μ.prod ν) := integrable_const _
    have h₆ : Integrable (fun _ => V * (a 0 * b 0 + a 1 * b 1)) (μ.prod ν) :=
      integrable_const _
    have ha₀ := integral_add h₀ h₁
    have ha₁ := integral_add (h₀.add h₁) h₂
    have ha₂ := integral_add ((h₀.add h₁).add h₂) h₃
    have ha₃ := integral_add (((h₀.add h₁).add h₂).add h₃) h₄
    have ha₄ := integral_add ((((h₀.add h₁).add h₂).add h₃).add h₄) h₅
    have ha₅ := integral_sub (((((h₀.add h₁).add h₂).add h₃).add h₄).add h₅) h₆
    simp only [Pi.add_apply] at ha₀ ha₁ ha₂ ha₃ ha₄ ha₅
    have pairScoreOperator_inner_polynomial (y y') : ⟪a, pairScoreOperator V y y' b⟫ =
      a 0 * b 0 * y' ^ 2 + a 1 * b 1 * y ^ 2 +
      (a 0 * b 1 + a 1 * b 0) * (y * y') +
      (a 0 * b 2 + a 2 * b 0) * y' +
      (a 1 * b 2 + a 2 * b 1) * y + a 2 * b 2 -
      V * (a 0 * b 0 + a 1 * b 1) := by
      simp [pairScoreOperator, inner_sub_right, inner_smul_right, pairResponseVector_inner, pairNoiseOperator_inner]
      rw [real_inner_comm b _, pairResponseVector_inner]
      ring
    simp_rw [pairScoreOperator_inner_polynomial]
    rw [ha₅, ha₄, ha₃, ha₂, ha₁, ha₀]
    have hs₀ := by
      exact Eq.trans (by
          simpa using
            integral_fun_snd (μ := μ) fun x => (fun u => f' + u) x ^ 2) (response_second_moment_of_centered_error hν hmν h2ν f')
    have hs₁ := by
      exact Eq.trans (by
          simpa using
            integral_fun_fst (ν := ν) fun x => (fun u => f + u) x ^ 2) (response_second_moment_of_centered_error hμ hmμ h2μ f)
    simp only [integral_const_mul, integral_fun_snd, integral_fun_fst, integral_prod_mul, hm, hm', hs₀, hs₁, measureReal_def, measure_univ, ENNReal.toReal_one, integral_const, InnerProductSpace.inner_right_rankOne_apply, pairResponseVector_inner]
    rw [real_inner_comm b _, pairResponseVector_inner]
    ring
  apply product_pairScoreOperator_integral _ _
  · rw [integral_add (integrable_const _) (hμ.integrable (by norm_num)), hmμ]
    simp
  · rw [integral_add (integrable_const _) (hν.integrable (by norm_num)), hmν]
    simp

def pairScoreFieldKernel (θ : RegressionParameter d)
    (cA cB : Covariate d × Covariate d → PairVector)
    (q : Covariate d × Covariate d → ℝ) (z : Observation d × Observation d) :=
  q (z.1.1, z.2.1) * ⟪cA (z.1.1, z.2.1),
    pairScoreOperator θ.variance z.1.2 z.2.2 (cB (z.1.1, z.2.1))⟫

theorem pairScoreFieldKernel_mean (C θ) (hθ : Admissible C θ)
    (cA cB q)
    (hi : Integrable (pairScoreFieldKernel θ cA cB q)
      ((observationLaw θ).prod (observationLaw θ))) :
    ∫ z, pairScoreFieldKernel θ cA cB q z ∂(observationLaw θ).prod (observationLaw θ) =
      ∫ x : Covariate d × Covariate d, q x * ⟪cA x,
        InnerProductSpace.rankOne ℝ (pairResponseVector (θ.regression x.1) (θ.regression x.2))
          (pairResponseVector (θ.regression x.1) (θ.regression x.2)) (cB x)⟫
        ∂(designLaw θ).prod (designLaw θ) := by
  let := designLaw_isProbability C θ hθ
  rw [observationPair_integral_conditioning C θ hθ _ hi]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst (ν := designLaw θ).ae
      hθ.2.2.2.2.2.2.2,
    Measure.quasiMeasurePreserving_snd (ν := designLaw θ).ae
      hθ.2.2.2.2.2.2.2] with x hx hx'
  change ∫ u : ℝ × ℝ, q x * ⟪cA x,
    pairScoreOperator θ.variance _ _ (cB x)⟫
      ∂(θ.errors x.1).prod _ = _
  rw [integral_const_mul, conditional_pairScoreOperator_integral _ _
    ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 hx.2.1) ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 hx'.2.1) hx.2.2.2.1 hx'.2.2.2.1 hx.2.2.2.2.1 hx'.2.2.2.2.1]

def pairNoiseFieldKernel
    (cA cB : Covariate d × Covariate d → PairVector)
    (q : Covariate d × Covariate d → ℝ) (z : Observation d × Observation d) :=
  q (z.1.1, z.2.1) * ⟪cA (z.1.1, z.2.1), pairNoiseOperator (cB (z.1.1, z.2.1))⟫

end NearlyMinimax

namespace NearlyMinimax.PilotFields
section
variable {Ω W H : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
variable {μ : Measure Ω} {M : Measure W} [IsProbabilityMeasure μ] [IsFiniteMeasure M]

def pilotMean (m : W → H) (η : Ω → W → H) (B : W → H →L[ℝ] H) (z : Ω × Ω) :=
  ∫ w, ⟪m w + η z.1 w, B w (m w + η z.2 w)⟫ ∂M

theorem pilotMean_sub_eq (m) (hmm : Measurable m) (hm : MemLp m 2 M)
     (hmη : Measurable fun z : Ω × W => η z.1 z.2)
     (hmB : Measurable fun z : W × H => B z.1 z.2)
     (hbound : ∀ w, ‖B w‖ ≤ C)
    (hsym : ∀ w x y, ⟪x, B w y⟫ = ⟪B w x, y⟫)
     (hx : MemLp (η x) 2 M) (hy : MemLp (η y) 2 M) :
    pilotMean (M := M) m η B (x, y) - ∫ w, ⟪m w, B w (m w)⟫ ∂M =
      fluctuation (M := M) η B (fun w => B w (m w)) (fun w => B w (m w)) (x, y) := by
  have hBm := operatorField_memLp hmB hbound hmm hm
  have hBy := operatorField_memLp hmB hbound (by fun_prop) hy
  have h₀ := inner_integrable hm hBm
  have h₁ := inner_integrable hx hBm
  have h₂ := inner_integrable hy hBm
  have he : (fun w => ⟪m w + η x w, B w (m w + η y w)⟫) =
      fun w => ⟪m w, B w (m w)⟫ + ⟪η x w, B w (m w)⟫ +
        ⟪η y w, B w (m w)⟫ + ⟪η x w, B w (η y w)⟫ := by
    funext w
    rw [map_add, inner_add_left, inner_add_right, inner_add_right,
      hsym w _ (η y w), real_inner_comm _ (η y w)]
    ring
  have ha := integral_add ((h₀.add h₁).add h₂) (inner_integrable hx hBy)
  have hb := integral_add (h₀.add h₁) h₂
  have hc := integral_add h₀ h₁
  simp at ha hb hc
  grind [pilotMean, fluctuation, test, bilinear]

/-- The deterministic-centered pilot mean has its variance bound derived
from the original universal linear tests. -/
theorem pilotMean_centered_sq_le (m) (hmm : Measurable m) (hm : MemLp m 2 M)
     (hmη : Measurable fun z : Ω × W => η z.1 z.2)
    (hη : MemLp (fun z => η z.1 z.2) 2 (μ.prod M))
     (hmB : Measurable fun z : W × H => B z.1 z.2)
     (hC : 0 ≤ C) (hlam : 0 ≤ lam) (hbound : ∀ w, ‖B w‖ ≤ C)
    (hsym : ∀ w x y, ⟪x, B w y⟫ = ⟪B w x, y⟫)
    (htest : ∀ v, MemLp v 2 M →
      ∫ x, test (M := M) η v x ^ 2 ∂μ ≤ lam * ∫ w, ‖v w‖ ^ 2 ∂M) :
    ∫ z, (pilotMean (M := M) m η B z - ∫ w, ⟪m w, B w (m w)⟫ ∂M) ^ 2 ∂μ.prod μ ≤
      3 * lam * C ^ 2 * (2 * ∫ w, ‖m w‖ ^ 2 ∂M +
        ∫ z : Ω × W, ‖η z.1 z.2‖ ^ 2 ∂μ.prod M) := by
  have hBm := operatorField_memLp hmB hbound hmm hm
  rw [integral_congr_ae (by
    filter_upwards [Measure.quasiMeasurePreserving_fst (ν := μ).ae (memLp_sections hη),
      Measure.quasiMeasurePreserving_snd (ν := μ).ae (memLp_sections hη)] with z hx hy
    rw [pilotMean_sub_eq m hmm hm hmη hmB hbound hsym hx hy])]
  apply (fluctuation_energy_le hmη hη hmB hC hlam hbound htest hBm hBm).trans
  have hv := operatorField_energy_le hmB hC hbound hmm hm
  nlinarith
end

section
variable {Ω W H : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
variable {μ : Measure Ω} {M : Measure W} [IsProbabilityMeasure μ] [IsFiniteMeasure M]

theorem fluctuation_mean_zero
    (hmη : Measurable fun z : Ω × W => η z.1 z.2)
    (hη : MemLp (fun z => η z.1 z.2) 2 (μ.prod M))
    (hcenter : ∀ᵐ w ∂M, ∫ x, η x w ∂μ = 0)
     (hmB : Measurable fun z : W × H => B z.1 z.2)
     (hC : 0 ≤ C) (hlam : 0 ≤ lam) (hbound : ∀ w, ‖B w‖ ≤ C)
    (htest : ∀ v, MemLp v 2 M →
      ∫ x, test (M := M) η v x ^ 2 ∂μ ≤ lam * ∫ w, ‖v w‖ ^ 2 ∂M)
     (hv₁ : MemLp v₁ 2 M) (hv₂ : MemLp v₂ 2 M) :
    ∫ z, fluctuation (M := M) η B v₁ v₂ z ∂μ.prod μ = 0 := by
  have h₁ := (test_memLp_two hη hv₁).integrable (by simp)
  have h₂ := (test_memLp_two hη hv₂).integrable (by simp)
  have ha := integral_add ((h₁.comp_fst μ).add (h₂.comp_snd μ)) ((bilinear_memLp_two hmη hη hmB hC hlam hbound htest).integrable
    (by simp))
  have hb := integral_add (h₁.comp_fst μ) (h₂.comp_snd μ)
  simp at ha hb
  change ∫ z : Ω × Ω, test η v₁ z.1 + test η v₂ z.2 +
    bilinear η B z ∂μ.prod μ = 0
  rw [ha, hb, integral_fun_fst, integral_fun_snd,
    test_mean_zero hη hcenter hv₁, test_mean_zero hη hcenter hv₂,
    (by
      rw [integral_prod_symm _
        ((bilinear_memLp_two hmη hη hmB hC hlam hbound htest).integrable (by norm_num))]
      apply integral_eq_zero_of_ae
      filter_upwards [memLp_sections hη] with y hy
      exact test_mean_zero hη hcenter (operatorField_memLp hmB hbound (by fun_prop) hy) : ∫ z, bilinear (M := M) η B z ∂μ.prod μ = 0)]
  simp

theorem pilotMean_eq_fluctuation_ae (m) (hmm : Measurable m) (hm : MemLp m 2 M)
     (hmη : Measurable fun z : Ω × W => η z.1 z.2)
    (hη : MemLp (fun z => η z.1 z.2) 2 (μ.prod M))
     (hmB : Measurable fun z : W × H => B z.1 z.2)
     (hbound : ∀ w, ‖B w‖ ≤ C)
    (hsym : ∀ w x y, ⟪x, B w y⟫ = ⟪B w x, y⟫) :
    pilotMean (M := M) m η B =ᵐ[μ.prod μ]
      fun z => fluctuation (M := M) η B (fun w => B w (m w))
        (fun w => B w (m w)) z + ∫ w, ⟪m w, B w (m w)⟫ ∂M := by
  filter_upwards [Measure.quasiMeasurePreserving_fst (ν := μ).ae (memLp_sections hη),
    Measure.quasiMeasurePreserving_snd (ν := μ).ae (memLp_sections hη)] with z hx hy
  have he := pilotMean_sub_eq m hmm hm hmη hmB hbound hsym hx hy
  linarith

theorem pilotMean_mean_eq (m) (hmm : Measurable m) (hm : MemLp m 2 M)
     (hmη : Measurable fun z : Ω × W => η z.1 z.2)
    (hη : MemLp (fun z => η z.1 z.2) 2 (μ.prod M))
    (hcenter : ∀ᵐ w ∂M, ∫ x, η x w ∂μ = 0)
     (hmB : Measurable fun z : W × H => B z.1 z.2)
     (hC : 0 ≤ C) (hlam : 0 ≤ lam) (hbound : ∀ w, ‖B w‖ ≤ C)
    (hsym : ∀ w x y, ⟪x, B w y⟫ = ⟪B w x, y⟫)
    (htest : ∀ v, MemLp v 2 M →
      ∫ x, test (M := M) η v x ^ 2 ∂μ ≤ lam * ∫ w, ‖v w‖ ^ 2 ∂M) :
    ∫ z, pilotMean (M := M) m η B z ∂μ.prod μ = ∫ w, ⟪m w, B w (m w)⟫ ∂M := by
  have hBm := operatorField_memLp hmB hbound hmm hm
  rw [integral_congr_ae (pilotMean_eq_fluctuation_ae m hmm hm hmη hη hmB hbound hsym), integral_add ((fluctuation_memLp_two hmη hη hmB hC hlam hbound htest hBm hBm).integrable
    (by norm_num)) (integrable_const _),
    fluctuation_mean_zero hmη hη hcenter hmB hC hlam hbound htest hBm hBm]
  simp
end

end NearlyMinimax.PilotFields
