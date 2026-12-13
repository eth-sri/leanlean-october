/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.ConditionedFutureKernel
public import DOZZ.Brownian.ConditionedFDDMeasure
import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-! # Deterministic-time finite-future Markov factorization -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open Filter

namespace DOZZ.Proofs

/-- Strict monotonicity is preserved by concatenating two finite schedules when every value in
the first block precedes every value in the second. -/
theorem strictMono_finAppend_of_cross
    {α : Type*} [LinearOrder α] {m n : ℕ}
    (a : Fin m → α) (b : Fin n → α)
    (ha : StrictMono a) (hb : StrictMono b)
    (hcross : ∀ i j, a i < b j) : StrictMono (Fin.append a b) := fun i j hij => by
  cases i using Fin.addCases <;> cases j using Fin.addCases
  · simpa [Fin.append_left] using ha (Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hij))
  · simpa [Fin.append_left, Fin.append_right] using hcross _ _
  · have := Fin.lt_def.mp hij; simp at this; omega
  · simpa [Fin.append_right] using hb (Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hij))

/-- Finite measures on a product are equal once their values agree on measurable rectangles. -/
theorem measure_eq_of_prod_rectangles
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure (α × β))
    (hfinite : μ Set.univ < ∞)
    (hrect : ∀ A, MeasurableSet A → ∀ B, MeasurableSet B →
      μ (A ×ˢ B) = ν (A ×ˢ B))
    (huniv : μ Set.univ = ν Set.univ) : μ = ν := by
  let _ : IsFiniteMeasure μ := ⟨hfinite⟩
  refine MeasureTheory.ext_of_generate_finite
    (Set.image2 (· ×ˢ ·) {A | MeasurableSet A} {B | MeasurableSet B})
    (generateFrom_prod (α := α) (β := β)).symm ?_ ?_ huniv
  · rintro _ ⟨A, hA, B, hB, rfl⟩ _ ⟨A', hA', B', hB', rfl⟩ _
    exact ⟨A ∩ A', hA.inter hA', B ∩ B', hB.inter hB', by ext z; simp [and_assoc, and_left_comm]⟩
  · rintro _ ⟨A, hA, B, hB, rfl⟩; exact hrect A hA B hB

/-- Every finite rational projection of the future kernel, conditioned on the current state,
is the explicit finite Doob transition-chain density. This statement is eventwise, which is the
form needed for measurable future cylinders. -/
theorem conditionedPositiveFutureKernel_finite_projection_eq_density
    {ν : ℝ} {P : Measure BrownianPath} [IsFiniteMeasure P]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (t : ℝ≥0) (ht : 0 < (t : ℝ)) (n : ℕ) (offsets : Fin n → ℚ)
    (hOffsetsPos : ∀ i, 0 < (offsets i : ℝ))
    (hMono : StrictMono (Fin.append (fun _ : Fin 1 => t)
      (fun i => t + (offsets i : ℝ).toNNReal)))
    (B : Set (Fin n → ℝ)) (hB : MeasurableSet B) :
    ∀ᵐ x ∂P.map (fun p => -(p t)),
      ((conditionedPositiveFutureKernel t P).map
        (fun y i => y (offsets i))) x B =
        ((Kernel.const ℝ (volume : Measure (Fin n → ℝ))).withDensity
          (fun x y => conditionedPositiveFutureVectorDensity ν
            (fun _ : Fin 1 => (t : ℝ)) (fun i => (t : ℝ) + (offsets i : ℝ))
            (fun _ => x) y)) x B := by
  let futureTimes : Fin n → ℝ≥0 := fun i => t + (offsets i : ℝ).toNNReal
  let pastVec : BrownianPath → Fin 1 → ℝ := fun p _ => -(p t)
  let futureVec : BrownianPath → Fin n → ℝ := fun p i => -(p (futureTimes i))
  let X : BrownianPath → ℝ := fun p => -(p t)
  let Y : BrownianPath → Fin n → ℝ := fun p i => conditionedPositiveFutureRationalEvals t p (offsets i)
  let pastDensity := conditionedPositiveFDDVectorDensity ν (fun _ : Fin 1 => (t : ℝ))
  let futureDensity := conditionedPositiveFutureVectorDensity ν (fun _ : Fin 1 => (t : ℝ))
    (fun i => (futureTimes i : ℝ))
  let pastMeasure := (volume : Measure (Fin 1 → ℝ)).withDensity pastDensity
  let pastKernel : Kernel (Fin 1 → ℝ) (Fin n → ℝ) :=
    (Kernel.const _ (volume : Measure (Fin n → ℝ))).withDensity futureDensity
  let stateKernel : Kernel ℝ (Fin n → ℝ) :=
    (Kernel.const _ (volume : Measure (Fin n → ℝ))).withDensity (fun x y => futureDensity (fun _ => x) y)
  have hFTreal (i : Fin n) : (futureTimes i : ℝ) = (t : ℝ) + (offsets i : ℝ) := by
    simp [futureTimes, Real.coe_toNNReal _ (hOffsetsPos i).le]
  have hsplit := negativeConditionedLaw_finitePastFuture_compProd hP
    (fun _ : Fin 1 => t) futureTimes (fun _ => ht) (fun i => by rw [hFTreal]; linarith [hOffsetsPos i]) hMono
  have hX : Measurable X := (ContinuousMap.measurable_eval t).neg
  have hpastVec : Measurable pastVec := measurable_pi_iff.mpr fun _ => hX
  have hfutureVec : Measurable futureVec := measurable_pi_iff.mpr fun i => (ContinuousMap.measurable_eval (futureTimes i)).neg
  have hY : Measurable Y := measurable_pi_iff.mpr fun i =>
    (measurable_pi_apply (offsets i)).comp (measurable_conditionedPositiveFutureRationalEvals t)
  have hPastFDD : P.map pastVec = pastMeasure := by
    convert negativeConditionedLaw_positiveFDD hP 1 (by norm_num) (fun _ : Fin 1 => t)
      (fun _ => ht) (fun i j hij => by fin_cases i; fin_cases j; simp at hij) using 2
    funext x; simp [pastDensity, conditionedPositiveFDDVectorDensity]
  have hstateMarg : P.map X = pastMeasure.map (fun z => z 0) := by
    rw [← hPastFDD, Measure.map_map (measurable_pi_apply 0) hpastVec]; rfl
  have hsdM : Measurable (Function.uncurry fun x y => futureDensity (fun _ => x) y) :=
    (measurable_conditionedPositiveFutureVectorDensity ν _ _).comp
      ((measurable_pi_iff.mpr fun _ => measurable_fst).prodMk measurable_snd)
  have hpastKEq (z : Fin 1 → ℝ) : pastKernel z = stateKernel (z 0) := by
    have hz : z = fun _ : Fin 1 => z 0 := funext fun i => by fin_cases i; rfl
    rw [Kernel.withDensity_apply _ (measurable_conditionedPositiveFutureVectorDensity ν _ _) z,
      Kernel.withDensity_apply _ hsdM (z 0), Kernel.const_apply, Kernel.const_apply, ← hz]
  have _ : IsSFiniteKernel pastKernel := Kernel.IsSFiniteKernel.withDensity _ fun _ _ => ENNReal.ofReal_ne_top
  have _ : IsSFiniteKernel stateKernel := Kernel.IsSFiniteKernel.withDensity _ fun _ _ => ENNReal.ofReal_ne_top
  have hpairMap : (P.map fun p => (pastVec p, futureVec p)).map (fun z => (z.1 0, z.2)) =
      P.map (fun p => (X p, futureVec p)) := by
    rw [Measure.map_map (by fun_prop) (hpastVec.prodMk hfutureVec)]; rfl
  have hpair : P.map (fun p => (X p, futureVec p)) = P.map X ⊗ₘ stateKernel := by
    rw [← hpairMap, hsplit, hstateMarg]
    have hEval : Measurable (fun x : Fin 1 → ℝ => x 0) := measurable_pi_apply 0
    have hPair : Measurable (fun z : (Fin 1 → ℝ) × (Fin n → ℝ) => (z.1 0, z.2)) :=
      (hEval.comp measurable_fst).prodMk measurable_snd
    have hrect (A : Set ℝ) (hA : MeasurableSet A) (C : Set (Fin n → ℝ)) (hC : MeasurableSet C) :
        ((pastMeasure ⊗ₘ pastKernel).map fun z => (z.1 0, z.2)) (A ×ˢ C) =
          ((pastMeasure.map fun z => z 0) ⊗ₘ stateKernel) (A ×ˢ C) := by
      rw [Measure.map_apply hPair (hA.prod hC),
        show (fun z : (Fin 1 → ℝ) × (Fin n → ℝ) => (z.1 0, z.2)) ⁻¹' (A ×ˢ C) = ((fun x : Fin 1 → ℝ => x 0) ⁻¹' A) ×ˢ C by ext; simp,
        Measure.compProd_apply_prod (hA.preimage hEval) hC, Measure.compProd_apply_prod hA hC,
        setLIntegral_map hA (Kernel.measurable_coe stateKernel hC) hEval]
      exact setLIntegral_congr_fun (hA.preimage hEval) fun x _ => by rw [hpastKEq]
    exact measure_eq_of_prod_rectangles _ _ (by rw [← hsplit, hpairMap]; simp) hrect
      (by simpa using hrect .univ .univ .univ .univ)
  have hYeq : Y = futureVec := funext fun p => funext fun i => by
    change -(p (t + ⟨max (offsets i : ℝ) 0, le_max_right _ _⟩)) = -(p (t + (offsets i : ℝ).toNNReal))
    have ht' : (⟨max (offsets i : ℝ) 0, le_max_right _ _⟩ : ℝ≥0) = (offsets i : ℝ).toNNReal :=
      Subtype.ext (by simp [max_eq_left (hOffsetsPos i).le, Real.coe_toNNReal _ (hOffsetsPos i).le])
    rw [ht']
  have hpairY : P.map (fun p => (X p, Y p)) = (P.map (fun p => (X p, Y p))).fst ⊗ₘ stateKernel := by
    rw [Measure.fst_map_prodMk hX hY, hYeq]; exact hpair
  have huniq := eq_condKernel_of_measure_eq_compProd' stateKernel hpairY hB
  rw [Measure.fst_map_prodMk hX hY] at huniq
  have hskEq : stateKernel = (Kernel.const ℝ (volume : Measure (Fin n → ℝ))).withDensity
      (fun x y => conditionedPositiveFutureVectorDensity ν (fun _ : Fin 1 => (t : ℝ))
        (fun i => (t : ℝ) + (offsets i : ℝ)) (fun _ => x) y) := by
    unfold stateKernel; congr 1; funext x y; simp [futureDensity, funext hFTreal]
  filter_upwards [huniq, conditionedPositiveFutureKernel_finite_projection t P offsets] with x hxu hxp
  rw [← hskEq, ← hxp]; simpa [condDistrib, conditionedPositiveStateAt, X, Y] using hxu.symm

/-- After projecting the stopped history and rational future to any finite ordered schedule, the
joint law factors through the endpoint state. This is the product-rectangle finite-cylinder
factorization that will be extended to the full path history. -/
theorem conditionedPositiveFutureHistory_finite_projection_compProd
    {ν : ℝ} {P : Measure BrownianPath} [IsFiniteMeasure P]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (t : ℝ≥0) (ht : 0 < (t : ℝ)) {k n : ℕ}
    (pastTimes : Fin (k + 1) → ℝ≥0)
    (hPastPos : ∀ i, 0 < (pastTimes i : ℝ))
    (hPastBound : ∀ i, pastTimes i ≤ t)
    (hPastMono : StrictMono pastTimes)
    (hLast : pastTimes (Fin.last k) = t)
    (offsets : Fin n → ℚ) (hOffsetsPos : ∀ i, 0 < (offsets i : ℝ))
    (hMonoTotal : StrictMono (Fin.append pastTimes
      (fun i => t + (offsets i : ℝ).toNNReal)))
    (hMonoEndpoint : StrictMono (Fin.append (fun _ : Fin 1 => t)
      (fun i => t + (offsets i : ℝ).toNNReal))) :
    ((P.map (conditionedPositiveHistory t)) ⊗ₘ
        conditionedPositiveEndpointFutureKernel t P).map
        (fun z => ((fun i => z.1 ⟨pastTimes i, hPastBound i⟩),
          (fun i => z.2 (offsets i))) ) =
      P.map (fun p => ((fun i => -(p (pastTimes i))),
        (fun i => -(p (t + (offsets i : ℝ).toNNReal))))) := by
  classical
  let pastVector : BrownianPath → Fin (k + 1) → ℝ := fun p i => -(p (pastTimes i))
  let futureTimes : Fin n → ℝ≥0 := fun i => t + (offsets i : ℝ).toNNReal
  let futureVector : BrownianPath → Fin n → ℝ := fun p i => -(p (futureTimes i))
  let histProj : (Set.Iic t → ℝ) → Fin (k + 1) → ℝ := fun h i => h ⟨pastTimes i, hPastBound i⟩
  let futProj : (ℚ → ℝ) → Fin n → ℝ := fun y i => y (offsets i)
  let pairProj : (Set.Iic t → ℝ) × (ℚ → ℝ) → (Fin (k + 1) → ℝ) × (Fin n → ℝ) :=
    fun z => (histProj z.1, futProj z.2)
  let g := conditionedPositiveFutureVectorDensity ν (fun i => (pastTimes i : ℝ)) (fun i => (futureTimes i : ℝ))
  let pastMeasure := (volume : Measure (Fin (k + 1) → ℝ)).withDensity
    (conditionedPositiveFDDVectorDensity ν fun i => (pastTimes i : ℝ))
  let pastKernel : Kernel (Fin (k + 1) → ℝ) (Fin n → ℝ) :=
    (Kernel.const _ (volume : Measure (Fin n → ℝ))).withDensity g
  let stateKernel : Kernel ℝ (Fin n → ℝ) :=
    (Kernel.const _ (volume : Measure (Fin n → ℝ))).withDensity
      (fun x y => conditionedPositiveFutureVectorDensity ν (fun _ : Fin 1 => (t : ℝ))
        (fun i => (t : ℝ) + (offsets i : ℝ)) (fun _ => x) y)
  have hFTreal : (fun i : Fin n => (futureTimes i : ℝ)) = fun i => (t : ℝ) + (offsets i : ℝ) :=
    funext fun i => by simp [futureTimes, Real.coe_toNNReal _ (hOffsetsPos i).le]
  have hpvM : Measurable pastVector := measurable_pi_iff.mpr fun i => (ContinuousMap.measurable_eval (pastTimes i)).neg
  have hhpM : Measurable histProj := measurable_pi_iff.mpr fun i => measurable_pi_apply (⟨pastTimes i, hPastBound i⟩ : Set.Iic t)
  have hfpM : Measurable futProj := measurable_pi_iff.mpr fun i => measurable_pi_apply (offsets i)
  have hppM : Measurable pairProj := (hhpM.comp measurable_fst).prodMk (hfpM.comp measurable_snd)
  have hsplit := negativeConditionedLaw_finitePastFuture_compProd hP pastTimes futureTimes hPastPos
    (fun i => by rw [congrFun hFTreal i]; linarith [t.property, hOffsetsPos i]) hMonoTotal
  have hPastFDD : P.map pastVector = pastMeasure :=
    negativeConditionedLaw_positiveFDD hP (k + 1) (by omega) pastTimes hPastPos hPastMono
  have hPastKLast (x : Fin (k + 1) → ℝ) : pastKernel x = stateKernel (x (Fin.last k)) := by
    have hsM : Measurable (Function.uncurry fun z y => conditionedPositiveFutureVectorDensity ν
        (fun _ : Fin 1 => (t : ℝ)) (fun i => (t : ℝ) + (offsets i : ℝ)) (fun _ => z) y) :=
      (measurable_conditionedPositiveFutureVectorDensity ν _ _).comp
        ((measurable_pi_iff.mpr fun _ => measurable_fst).prodMk measurable_snd)
    rw [Kernel.withDensity_apply _ (measurable_conditionedPositiveFutureVectorDensity ν _ _) x,
      Kernel.withDensity_apply _ hsM (x (Fin.last k)), Kernel.const_apply, Kernel.const_apply]
    exact congrArg (volume.withDensity) (funext fun y => by
      simp [conditionedPositiveFutureVectorDensity, hLast, hFTreal])
  have _ : IsSFiniteKernel pastKernel := Kernel.IsSFiniteKernel.withDensity _ fun _ _ => ENNReal.ofReal_ne_top
  have hrect (D : Set (Fin (k + 1) → ℝ)) (hD : MeasurableSet D) (B : Set (Fin n → ℝ)) (hB : MeasurableSet B) :
      (((P.map (conditionedPositiveHistory t)) ⊗ₘ
        conditionedPositiveEndpointFutureKernel t P).map pairProj) (D ×ˢ B) =
      (P.map fun p => (pastVector p, futureVector p)) (D ×ˢ B) := by
    rw [Measure.map_apply hppM (hD.prod hB),
      show pairProj ⁻¹' (D ×ˢ B) = (histProj ⁻¹' D) ×ˢ (futProj ⁻¹' B) by ext; simp [pairProj],
      Measure.compProd_apply_prod (hD.preimage hhpM) (hB.preimage hfpM),
      setLIntegral_map (hD.preimage hhpM) (Kernel.measurable_coe _ (hB.preimage hfpM))
        (measurable_conditionedPositiveHistory t)]
    have hcondAE : ∀ᵐ p ∂P, conditionedPositiveEndpointFutureKernel t P
        (conditionedPositiveHistory t p) (futProj ⁻¹' B) = stateKernel (pastVector p (Fin.last k)) B := by
      have hmapAE := Filter.Eventually.filter_mono
        (P.tendsto_ae_map (ContinuousMap.measurable_eval t).neg.aemeasurable)
        (conditionedPositiveFutureKernel_finite_projection_eq_density hP t ht n offsets hOffsetsPos hMonoEndpoint B hB)
      filter_upwards [hmapAE] with p hp
      rw [show conditionedPositiveEndpointFutureKernel t P (conditionedPositiveHistory t p) (futProj ⁻¹' B) =
          ((conditionedPositiveFutureKernel t P).map futProj) (-(p t)) B by
        rw [Kernel.map_apply' _ hfpM _ hB]; simp [conditionedPositiveEndpointFutureKernel,
          Kernel.comp_deterministic_eq_comap, Kernel.comap_apply, conditionedPositiveStateAt]]
      simpa [pastVector, hLast] using hp
    calc ∫⁻ p in conditionedPositiveHistory t ⁻¹' (histProj ⁻¹' D),
          conditionedPositiveEndpointFutureKernel t P (conditionedPositiveHistory t p) (futProj ⁻¹' B) ∂P
        = ∫⁻ p in pastVector ⁻¹' D, stateKernel (pastVector p (Fin.last k)) B ∂P :=
          setLIntegral_congr_fun_ae (hD.preimage hpvM) (hcondAE.mono fun _ hp _ => hp)
      _ = ∫⁻ p in pastVector ⁻¹' D, pastKernel (pastVector p) B ∂P :=
          setLIntegral_congr_fun (hD.preimage hpvM) fun p _ =>
            (congrArg (fun μ : Measure (Fin n → ℝ) => μ B) (hPastKLast (pastVector p))).symm
      _ = _ := by
          rw [hsplit]
          change _ = (pastMeasure ⊗ₘ pastKernel) (D ×ˢ B)
          rw [Measure.compProd_apply_prod hD hB, ← hPastFDD,
            setLIntegral_map hD (Kernel.measurable_coe pastKernel hB) hpvM]
  exact measure_eq_of_prod_rectangles _ _
    (by rw [Measure.map_apply hppM .univ]; simp [Measure.compProd_apply_univ])
    hrect (by simpa using hrect .univ .univ .univ .univ)

end DOZZ.Proofs

end
