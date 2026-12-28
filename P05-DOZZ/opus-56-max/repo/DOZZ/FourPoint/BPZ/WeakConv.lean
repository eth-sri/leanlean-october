module

public import DOZZ.FourPoint.BPZ.SoftUniform
public import DOZZ.FourPoint.BPZ.WardStarPrep

@[expose] public noncomputable section

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Weak convergence in probability of finite random measures, tested against bounded
measurable functions with bounded support. -/
structure BPZWeakConv (P : Measure Ω) (μ : ℕ → Ω → Measure ℂ) (μ₀ : Ω → Measure ℂ) : Prop where
  meas : ∀ n, Measurable (μ n)
  meas₀ : Measurable μ₀
  fin : ∀ n ω, IsFiniteMeasure (μ n ω)
  fin₀ : ∀ ω, IsFiniteMeasure (μ₀ ω)
  conv : ∀ f : ℂ → ℝ, Measurable f → ∀ C R : ℝ, (∀ x, |f x| ≤ C) → (∀ x, R < ‖x‖ → f x = 0) →
    TendstoInMeasure P (fun n ω => ∫ x, f x ∂μ n ω) atTop (fun ω => ∫ x, f x ∂μ₀ ω)

/-- Iterated integrals against two measurable families of finite measures are measurable. -/
theorem bpz_measurable_double_integral {μ ν : Ω → Measure ℂ} (hμ : Measurable μ)
    (hμfin : ∀ ω, IsFiniteMeasure (μ ω)) (hν : Measurable ν)
    (hνfin : ∀ ω, IsFiniteMeasure (ν ω)) (g : ℂ → ℂ → ℝ)
    (hg : Measurable (Function.uncurry g)) :
    Measurable  fun ω => ∫ x, ∫ y, g x y ∂ν ω ∂μ ω  := (measurable_integral_finite_family  (g := fun ω' x => ∫ y, g x y ∂ν ω') hμ hμfin (measurable_integral_finite_family   hν hνfin hg)).comp (measurable_id.prodMk measurable_id)

/-- The near-diagonal kernel `1{|x| ≤ ρ} 1{|y - x| < t}`. -/
def bpzNearKernel (ρ t : ℝ) (x y : ℂ) : ℝ :=
  if ‖x‖ ≤ ρ ∧ dist y x < t then 1 else 0

/-- The near-diagonal mass `∫_{|x| ≤ ρ} μ(B(x, t)) dμ(x)`. -/
def bpzNearDiag (ρ t : ℝ) (μ : Measure ℂ) : ℝ :=
  ∫ x, ∫ y, bpzNearKernel ρ t x y ∂μ ∂μ

theorem measurable_bpzNearKernel (ρ t : ℝ) : Measurable (Function.uncurry (bpzNearKernel ρ t)) := Measurable.ite (by measurability) measurable_const measurable_const

theorem bpzNearKernel_nonneg (ρ t : ℝ) (x y : ℂ) : 0 ≤ bpzNearKernel ρ t x y := by
  unfold bpzNearKernel; positivity

theorem bpzNearKernel_le_one (ρ t : ℝ) (x y : ℂ) : bpzNearKernel ρ t x y ≤ 1 := by
  unfold bpzNearKernel; grind

/-- The inner integral of the near-diagonal kernel is the mass of a ball. -/
theorem integral_bpzNearKernel (μ : Measure ℂ) [IsFiniteMeasure μ] (ρ t : ℝ) (x : ℂ) :
    ∫ y, bpzNearKernel ρ t x y ∂μ = if ‖x‖ ≤ ρ then μ.real (Metric.ball x t) else 0 := by
  by_cases hx : ‖x‖ ≤ ρ
  · rw [ite_eq_left hx, show  bpzNearKernel ρ t x  = (Metric.ball x t).indicator 1 by
        funext y
        simp [bpzNearKernel, hx, Set.indicator], integral_indicator_one measurableSet_ball]
  · rw [ite_eq_right hx, show  bpzNearKernel ρ t x  = fun _ => 0 by
        funext y
        simp [bpzNearKernel, hx], integral_zero]

theorem integrable_of_bdd_finite {μ : Measure ℂ} [IsFiniteMeasure μ] {f : ℂ → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun x => by
    simp_all)

/-- Inner integrals of a bounded kernel are bounded and measurable. -/
theorem bpz_inner_integral_bdd {μ : Measure ℂ} [IsFiniteMeasure μ] {g : ℂ → ℂ → ℝ}
    {C : ℝ} (hC : ∀ x y, |g x y| ≤ C) (x : ℂ) :
    |∫ y, g x y ∂μ| ≤ C * μ.real Set.univ := by
  rw [← Real.norm_eq_abs]
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => g x y) (C := C)
    (Eventually.of_forall fun y => by simp_all)
  assumption

theorem bpzNearDiag_mono {ρ ρ' t t' : ℝ} (hρ : ρ ≤ ρ') (ht : t ≤ t') (μ : Measure ℂ)
    [IsFiniteMeasure μ] : bpzNearDiag ρ t μ ≤ bpzNearDiag ρ' t' μ := by
  have hmeas ρ t : Measurable fun x => ∫ y, bpzNearKernel ρ t x y ∂μ := ((measurable_bpzNearKernel ..).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  refine integral_mono (integrable_of_bdd_finite (by fun_prop) (C := μ.real Set.univ) ?_)
    (integrable_of_bdd_finite (by fun_prop) (C := μ.real Set.univ) ?_) fun x =>  integral_mono (integrable_of_bdd_finite ((measurable_bpzNearKernel ρ t).comp
                                                                             (measurable_const.prodMk measurable_id))  fun y => by
                                                                               rw [abs_of_nonneg (bpzNearKernel_nonneg ..)]; exact bpzNearKernel_le_one ..)
                                                                             (integrable_of_bdd_finite ((measurable_bpzNearKernel ρ' t').comp
                                                                               (measurable_const.prodMk measurable_id))  fun y => by
                                                                               rw [abs_of_nonneg (bpzNearKernel_nonneg ..)]
                                                                               exact bpzNearKernel_le_one ..)
                                                                             (by
      intro y
      unfold bpzNearKernel
      grind) 
  · intro x
    simpa using bpz_inner_integral_bdd   (C := 1)
       fun x y => by
        grind [bpzNearKernel_nonneg, bpzNearKernel_le_one]  x
  · intro x
    simpa using bpz_inner_integral_bdd   (C := 1)
       fun x y => by
        grind [bpzNearKernel_nonneg, bpzNearKernel_le_one]  x

end DOZZ.Proofs

end
