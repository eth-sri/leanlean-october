module

public import DOZZ.FourPoint.BPZ.WardPsi
public import DOZZ.FourPoint.RetainedAnnuliJoint
public import DOZZ.FourPoint.BPZ.GammaAnalytic
public import DOZZ.FourPoint.BPZ.WardPsiPath
public import DOZZ.FourPoint.BPZ.WardTilt

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The real mixed mass `∫ ρ k₁ dm₁ + ∫ (1 - ρ) k₂ dm₂`. -/
def bpzMixedReal (ρ k₁ k₂ : ℂ → ℝ) (m₁ m₂ : Measure ℂ) : ℝ :=
  ∫ y, ρ y * k₁ y ∂m₁ + ∫ y, (1 - ρ y) * k₂ y ∂m₂

/-- The untilted root-derivative functional in a real direction `v`. -/
def bpzMixedDerivReal (γ r : ℝ) (ρ k₁ k₂ : ℂ → ℝ) (x v : ℂ)
    (m₁ m₂ : Measure ℂ) : ℝ :=
  ∫ y, ρ y * k₁ y * (γ ^ 2 * bpzLamDeriv r (x - y) v) ∂m₁ +
    ∫ y, (1 - ρ y) * k₂ y * (γ ^ 2 * bpzTruncLogDeriv r (x - y) v) ∂m₂

/-- The Bochner integral of a fixed measurable function is measurable in the measure. -/
theorem measurable_integral_measure {g : ℂ → ℝ} (hg : Measurable g) :
    Measurable  fun m : Measure ℂ => ∫ y, g y ∂m  := by
  set A : Set (Measure ℂ) := {m | ∫⁻ y, ENNReal.ofReal |g y| ∂m < ⊤} with hA
  have heq : (fun m  => ∫ y, g y ∂m) = A.indicator  fun m =>
      (∫⁻ y, ENNReal.ofReal (g y) ∂m).toReal - (∫⁻ y, ENNReal.ofReal (-g y) ∂m).toReal  := by
    funext m
    by_cases hm : m ∈ A
    · rw [Set.indicator_of_mem hm]
      exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part (by
          refine ⟨hg.aestronglyMeasurable, ?_⟩
          rw [hasFiniteIntegral_iff_norm]
          assumption)
    · rw [Set.indicator_of_notMem hm]
      apply integral_undef
      intro hI
      apply hm
      have := hI.2
      rw [hasFiniteIntegral_iff_norm] at this
      assumption
  measurability

theorem measurable_bpzMixedReal {ρ k₁ k₂ : ℂ → ℝ} (hρm : Measurable ρ) (hk₁ : Measurable k₁)
    (hk₂ : Measurable k₂) :
    Measurable  fun q : Measure ℂ × Measure ℂ => bpzMixedReal ρ k₁ k₂ q.1 q.2  :=
  ((measurable_integral_measure (hρm.mul hk₁)).comp measurable_fst).add
    ((measurable_integral_measure (by fun_prop)).comp measurable_snd)

/-- Tilting the real mixed mass at a root factors out the root pinning. -/
theorem bpzMixedReal_tilt (γ r : ℝ) (ρ k₁ k₂ : ℂ → ℝ) (x : ℂ) (m₁ m₂ : Measure ℂ) :
    bpzMixedReal ρ k₁ k₂ (m₁.withDensity (bpzCutRootDensity γ r x))
        (m₂.withDensity (bpzLimRootDensity γ r x)) =
      Real.exp (γ ^ 2 * bpzPin r x) * bpzRootedMixedReal γ r ρ k₁ k₂ x m₁ m₂ := by
  unfold bpzMixedReal bpzRootedMixedReal
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_bpzCutRootDensity ..)
      (Eventually.of_forall fun y => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (measurable_bpzLimRootDensity ..)
      (Eventually.of_forall fun y => ENNReal.ofReal_lt_top), mul_add,
    ← integral_const_mul, ← integral_const_mul]
  congr 1
  · congr 1
    funext y
    simp only [bpzCutRootDensity, bpzCutRootKernel, smul_eq_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
    rw [show γ ^ 2 * (bpzLam .. + bpzPin .. + bpzPin ..) =
      γ ^ 2 * bpzPin .. + γ ^ 2 * (bpzLam .. + bpzPin r y) by ring, Real.exp_add]
    ring
  · congr 1
    funext y
    simp only [bpzLimRootDensity, bpzLimRootKernel, smul_eq_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
    rw [show γ ^ 2 * (bpzTruncLog .. + bpzPin .. + Real.log _) =
      γ ^ 2 * bpzPin .. + γ ^ 2 * (bpzTruncLog .. + Real.log _) by ring,
      Real.exp_add]
    ring

/-- The scalar root derivative of the rooted mixed mass in a direction `v`. -/
def bpzRootedMixedDerivApply (γ r : ℝ) (ρ k₁ k₂ : ℂ → ℝ) (x v : ℂ)
    (m₁ m₂ : Measure ℂ) : ℝ :=
  ∫ y, ρ y * k₁ y * (bpzCutRootKernel γ r x y * γ ^ 2) * bpzLamDeriv r (x - y) v ∂m₁ +
    ∫ y, (1 - ρ y) * k₂ y * (bpzLimRootKernel γ r x y * γ ^ 2) *
      bpzTruncLogDeriv r (x - y) v ∂m₂

/-- Tilting the untilted root-derivative functional factors out the root pinning. -/
theorem bpzMixedDerivReal_tilt (γ r : ℝ) (ρ k₁ k₂ : ℂ → ℝ) (x v : ℂ) (m₁ m₂ : Measure ℂ) :
    bpzMixedDerivReal γ r ρ k₁ k₂ x v (m₁.withDensity (bpzCutRootDensity γ r x))
        (m₂.withDensity (bpzLimRootDensity γ r x)) =
      Real.exp (γ ^ 2 * bpzPin r x) * bpzRootedMixedDerivApply γ r ρ k₁ k₂ x v m₁ m₂ := by
  unfold bpzMixedDerivReal bpzRootedMixedDerivApply
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_bpzCutRootDensity ..)
      (Eventually.of_forall fun y => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (measurable_bpzLimRootDensity ..)
      (Eventually.of_forall fun y => ENNReal.ofReal_lt_top), mul_add,
    ← integral_const_mul, ← integral_const_mul]
  congr 1
  · congr 1
    funext y
    simp only [bpzCutRootDensity, bpzCutRootKernel, smul_eq_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
    rw [show γ ^ 2 * (bpzLam .. + bpzPin .. + bpzPin ..) =
      γ ^ 2 * bpzPin .. + γ ^ 2 * (bpzLam .. + bpzPin r y) by ring, Real.exp_add]
    ring
  · congr 1
    funext y
    simp only [bpzLimRootDensity, bpzLimRootKernel, smul_eq_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
    rw [show γ ^ 2 * (bpzTruncLog .. + bpzPin .. + Real.log _) =
      γ ^ 2 * bpzPin .. + γ ^ 2 * (bpzTruncLog .. + Real.log _) by ring,
      Real.exp_add]
    ring

/-- Parametric integrals against a measurable family of finite measures are jointly
measurable. -/
theorem measurable_integral_finite_family {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : α → Measure ℂ} (hm : Measurable m) (hfin : ∀ a, IsFiniteMeasure (m a)) {g : β → ℂ → ℝ} (hg : Measurable (Function.uncurry g)) :
    Measurable  fun p : α × β => ∫ y, g p.2 y ∂m p.1  := by
  set c : α → ℝ≥0∞ := fun a => m a Set.univ + 1 with hc
  have hcm : Measurable c :=
    (Measure.measurable_coe MeasurableSet.univ |>.comp hm).add measurable_const
  have hc0 a : c a ≠ 0 := by positivity
  have hctop : ∀ a, c a ≠ ⊤ := fun a => by
    simp_all
  let κ : ProbabilityTheory.Kernel (α × β) ℂ := ⟨fun p => (c p.1)⁻¹ • m p.1, by
      refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
      exact ((hcm.comp measurable_fst).inv).mul
        ((Measure.measurable_coe hs).comp (hm.comp measurable_fst))⟩
  have hκfin : ProbabilityTheory.IsFiniteKernel κ := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun p => ?_⟩⟩
    change ((c p.1)⁻¹ • m p.1) Set.univ ≤ 1
    rw [Measure.smul_apply, smul_eq_mul]
    exact LE.le.trans_eq (by
            gcongr
            simp [hc]) (ENNReal.inv_mul_cancel (hc0 _) (hctop _))
  have hint : StronglyMeasurable fun p : _ => ∫ y, g p.2 y ∂κ p :=
    StronglyMeasurable.integral_kernel_prod_right  
       (by fun_prop) 
  rw [show (fun p  => ∫ y, g p.2 y ∂m p.1) =
      fun p => (c p.1).toReal * ∫ y, g p.2 y ∂κ p by
      funext p
      change _ = _ * ∫ y, _ ∂ (c p.1)⁻¹ • _ 
      grind [integral_smul_measure, smul_eq_mul, ENNReal.toReal_mul, ENNReal.mul_inv_cancel, ENNReal.toReal_one]]
  exact (hcm.comp measurable_fst).ennreal_toReal.mul hint.measurable

end DOZZ.Proofs
