module

public import DOZZ.Statements.Complex.ComplexPolydisc
import DOZZ.GMC.SharpMoments.PaleyZygmund
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set MeasurableSpace
open scoped Distributions ENNReal NNReal BoundedContinuousFunction

namespace DOZZ.Proofs

variable (q : ℚ) (i : ℚ × ℚ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr}
  (n : ℕ) {γ : ℝ} (x : ℝ) {M : Ω → Measure ℂ}

theorem gmc_testIntegral_aemeasurable (hX : IsEquatorGFF P X) {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) (hconv : ∀ f : BoundedContinuousFunction ℂ ℝ,
      TendstoInMeasure P
        (fun r ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω) atTop
        (fun ω => ∫ x, f x ∂M ω)) {f : BoundedContinuousFunction ℂ ℝ} :
    AEMeasurable (fun ω => ∫ x, f x ∂M ω) P := by
  apply (hconv f).aemeasurable
  intro r
  let μ  :=  regularizedGMC P Xc γ r 
  have hμ  := regularizedGMC_measurable γ r hX hXc
  let pos (ω : Ω) := ∫⁻ x,  f.nnrealPart x  ∂μ ω
  let neg (ω : Ω) := ∫⁻ x,  (-f).nnrealPart x  ∂μ ω
  exact (show Measurable _ by fun_prop).aemeasurable.congr (show (fun ω => ∫ x, f x ∂μ ω) =ᵐ[P]
        fun ω => (pos ω).toReal - (neg ω).toReal by
      filter_upwards [ regularizedGMC_finite_ae P X hX Xc hXc γ r ] with ω hω
      rw [BoundedContinuousFunction.integral_eq_integral_nnrealPart_sub (μ := μ ω) f, ← BoundedContinuousFunction.toReal_lintegral_coe_eq_integral .., ← BoundedContinuousFunction.toReal_lintegral_coe_eq_integral ..]).symm

def ratLowerIntervals : Set (Set ℝ) :=
  ⋃ q : ℚ, {Set.Iic (q : ℝ)}

theorem ratLowerIntervals_spanning : IsCountablySpanning ratLowerIntervals := by
  refine ⟨fun n => Set.Iic n, ?_, ?_⟩
  · intro n
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_singleton _⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt x
    grind

def ratLowerRectangles : Set (Set (ℝ × ℝ)) :=
  Set.image2 (fun s t : Set ℝ => s ×ˢ t) ratLowerIntervals ratLowerIntervals

theorem ratLowerRectangles_pi : IsPiSystem ratLowerRectangles :=
  (Real.isPiSystem_Iic_rat).prod Real.isPiSystem_Iic_rat

abbrev realProdEquiv : ℂ ≃ᵐ ℝ × ℝ := Complex.measurableEquivRealProd

def lowerBox (i : ℚ × ℚ) : Set ℂ :=
  realProdEquiv ⁻¹' (Set.Iic (i.1 : ℝ) ×ˢ Set.Iic (i.2 : ℝ))

def lowerBoxFamily : Set (Set ℂ) :=
  {s | ∃ t ∈ ratLowerRectangles, realProdEquiv ⁻¹' t = s}

theorem lowerBoxFamily_representation {s : Set ℂ} (hs : s ∈ lowerBoxFamily) :
    ∃ i , lowerBox i = s := by
  rcases hs with ⟨t, ht, rfl⟩
  rcases Set.mem_image2.mp ht with ⟨a, ha, b, hb, rfl⟩
  rcases Set.mem_iUnion.mp ha with ⟨p, hp⟩
  rcases Set.mem_iUnion.mp hb with ⟨q, hq⟩
  subst a
  subst b
  tauto

theorem lowerBoxFamily_generate : generateFrom lowerBoxFamily = borel ℂ := by
  calc
    _ =
        MeasurableSpace.comap realProdEquiv (generateFrom ratLowerRectangles) := by
          rw [MeasurableSpace.comap_generateFrom]
          rfl
    _ = MeasurableSpace.comap realProdEquiv (borel (ℝ × ℝ)) := by
          grind [ratLowerRectangles, ratLowerIntervals, Real.borel_eq_generateFrom_Iic_rat.symm, BorelSpace.measurable_eq, generateFrom_eq_prod, ratLowerIntervals_spanning]
    _ = _ := by
          grind [BorelSpace.measurable_eq, realProdEquiv.measurableEmbedding.comap_eq]

def basisSet : Option (ℚ × ℚ) → Set ℂ
  | none => Set.univ
  | some i => lowerBox i

def basisFamily : Set (Set ℂ) := Set.range basisSet

theorem basisFamily_eq : basisFamily = insert Set.univ lowerBoxFamily := by
  ext s
  constructor
  · rintro ⟨i, rfl⟩
    cases i with
    | none => simp [basisSet]
    | some i =>
        right
        exact ⟨Set.Iic _ ×ˢ Set.Iic _, Set.mem_image2_of_mem
                                                    (Set.mem_iUnion.mpr ⟨i.1, Set.mem_singleton _⟩)
                                                    (Set.mem_iUnion.mpr ⟨i.2, Set.mem_singleton _⟩), rfl⟩
  · intro hs
    rcases hs with hs | hs
    · tauto
    · obtain ⟨i, hi⟩ := lowerBoxFamily_representation hs
      exact ⟨some i, hi⟩

theorem basisFamily_generate : generateFrom basisFamily = borel ℂ := by
  simp [basisFamily_eq, ← lowerBoxFamily_generate]

def lowerApprox (q : ℚ) (n : ℕ) (x : ℝ) : ℝ :=
  max 0 (min 1 (1 - (n : ℝ) * (x - q)))

theorem lowerApprox_continuous :
    Continuous (lowerApprox q n) := by
  change Continuous fun x : ℝ => max ..
  fun_prop

theorem lowerApprox_bounds :
    0 ≤ lowerApprox q n x ∧ lowerApprox q n x ≤ 1 := ⟨le_max_left _ _, max_le_iff.mpr (by simp)⟩

theorem lowerApprox_tendsto :
    Tendsto (fun n  => lowerApprox q n x) atTop
      (𝓝 (if x ≤ q then 1 else 0)) := by
  by_cases hx : x ≤ q
  · simp [hx, show ∀ n, lowerApprox q n x = 1 by
        intro n
        have harg : 1 ≤ 1 - n * (x - q) := by
          nlinarith
        grind [lowerApprox]]
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x - q))
    have heventually : (fun _  => (0 : ℝ)) =ᶠ[atTop]
        fun n => lowerApprox q n x := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hNn : _ < (n : ℝ) := lt_of_lt_of_le hN (by gcongr)
      have hprod : 1 ≤ (n : ℝ) * (x - (q : ℝ)) := by
        have := (div_lt_iff₀ (by linarith)).mp hNn
        nlinarith
      simp_all [lowerApprox]
    have hT  :=
      Tendsto.congr' heventually tendsto_const_nhds
    grind

def lowerBoxApproxFun (i : ℚ × ℚ) (n : ℕ) (z : ℂ) : ℝ :=
  lowerApprox i.1 n z.re * lowerApprox i.2 n z.im

theorem lowerBoxApproxFun_continuous :
    Continuous (lowerBoxApproxFun i n) := ((lowerApprox_continuous i.1 n).comp Complex.continuous_re).mul
                                      ((lowerApprox_continuous i.2 n).comp Complex.continuous_im)

theorem lowerBoxApprox_bounds (z : ℂ) :
    0 ≤ lowerBoxApproxFun i n z ∧ lowerBoxApproxFun i n z ≤ 1 := by
  have h₁ := lowerApprox_bounds i.1 n z.re
  have h₂ := lowerApprox_bounds i.2 n z.im
  exact ⟨mul_nonneg h₁.1 h₂.1, (mul_le_mul_of_nonneg_right h₁.2 h₂.1).trans (by linarith)⟩

def lowerBoxApprox (i : ℚ × ℚ) (n : ℕ) : BoundedContinuousFunction ℂ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨lowerBoxApproxFun i n, lowerBoxApproxFun_continuous i n⟩
    1 (by
      intro z w
      have hz := lowerBoxApprox_bounds i n z
      have hw := lowerBoxApprox_bounds i n w
      change dist (lowerBoxApproxFun i n z) (lowerBoxApproxFun i n w) ≤ 1
      rw [Real.dist_eq]
      rw [abs_le]
      constructor <;> linarith)

theorem lowerBoxApprox_integral_tendsto {μ : Measure ℂ} [IsFiniteMeasure μ] :
    Tendsto (fun n  => ∫ z, lowerBoxApprox i n z ∂μ) atTop
      (𝓝 (μ.real (lowerBox i))) := by
  have hs : MeasurableSet (lowerBox i) := by
    apply  realProdEquiv.measurable (by measurability) 
  have hdomconv := tendsto_integral_of_dominated_convergence
    _
    (fun n => (lowerBoxApprox i n).continuous.measurable.aestronglyMeasurable)
    (integrable_const 1 : Integrable _ μ) (by
      intro n
      filter_upwards [] with z
      have hz := lowerBoxApprox_bounds i n z
      change |lowerBoxApproxFun ..| ≤ 1
      grind) (ae_of_all _ (show ∀ (z : ℂ), Tendsto _ atTop (𝓝 ((lowerBox i).indicator (fun _ => (1 : ℝ)) z)) by
      intro z
      convert  (lowerApprox_tendsto i.1 z.re).mul (lowerApprox_tendsto i.2 z.im)  using 1
      · rfl
      · by_cases hr : z.re ≤ i.1 <;>
          by_cases hi : z.im ≤ i.2 <;>
          simp [lowerBox, realProdEquiv, Complex.measurableEquivRealProd_apply,
            Set.indicator, hr, hi]))
  simp_all

theorem equatorGFF_GMC_measurable_version (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (hM : IsGMCOf P X γ M) :
    ∃ N : Ω → Measure ℂ, Measurable N ∧ (∀ ω, IsFiniteMeasure (N ω)) ∧
      ∀ᵐ ω ∂P, M ω = N ω := by
  classical
  rcases hM with ⟨hMfinite, Xc, hXc, hconv⟩
  let coordinate : Option (ℚ × ℚ) → Ω → ℝ := fun i ω =>
    (M ω (basisSet i)).toReal
  have hcoordinate i : AEMeasurable (coordinate i) P := by
    cases i with
    | none =>
        have hInt  :=
          gmc_testIntegral_aemeasurable (P := P) (X := X) (γ := γ) (Xc := Xc) (M := M) (f := (1 : BoundedContinuousFunction ℂ ℝ)) hX hXc hconv
        measurability
    | some i =>
        exact aemeasurable_of_tendsto_metrizable_ae' (fun n => gmc_testIntegral_aemeasurable      hX hXc hconv) (by
            filter_upwards [] with ω
            exact lowerBoxApprox_integral_tendsto i)
  let coordinateMeas : Option (ℚ × ℚ) → Ω → ℝ :=
    fun i => (hcoordinate i).mk (coordinate i)
  obtain ⟨badMeas, hbadSub, hbadMeasurable, hbadZero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp (ae_all_iff.mpr fun i => (hcoordinate i).ae_eq_mk) )
  let good  := badMeasᶜ
  have hgood : ∀ᵐ ω ∂P, ω ∈ good := by
    rw [ae_iff]
    simpa [good] using hbadZero
  let N (ω : Ω) := if ω ∈ good then M ω else 0
  have hNfinite ω : IsFiniteMeasure (N ω) := by
    by_cases hω : ω ∈ good
    · simpa [N, hω] using hMfinite ω
    · simpa [N, hω] using (inferInstance : IsFiniteMeasure (0 : Measure ℂ))
  have hEvalMeasurable i :
      Measurable  fun ω => N ω (basisSet i)  := by
    rw [show (fun ω => N ω _) =
        fun ω => if ω ∈ good then ENNReal.ofReal (coordinateMeas i ω) else 0 by
        funext ω
        by_cases hω : ω ∈ good
        · grind [ENNReal.ofReal_toReal, measure_ne_top]
        simp [N, hω]]
    exact Measurable.ite hbadMeasurable.compl
      (by fun_prop) measurable_const
  refine ⟨N, @Measurable.measure_of_isPiSystem Ω ℂ _ _ N hNfinite basisFamily
         (BorelSpace.measurable_eq.trans basisFamily_generate.symm) (by
      rw [basisFamily_eq]
      exact IsPiSystem.insert_univ (ratLowerRectangles_pi.comap realProdEquiv)) (by
           intro s hs
           rw [basisFamily_eq] at hs
           rcases hs with hs | hs
           · subst s
             exact hEvalMeasurable none
           · obtain ⟨i, hi⟩ := lowerBoxFamily_representation hs
             subst s
             exact hEvalMeasurable (some i)) (hEvalMeasurable none), hNfinite, ?_⟩
  filter_upwards [hgood] with ω hω
  grind

end DOZZ.Proofs
