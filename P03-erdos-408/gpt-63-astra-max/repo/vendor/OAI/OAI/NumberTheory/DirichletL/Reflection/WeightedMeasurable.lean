module

public import OAI.NumberTheory.DirichletL.Reflection.ExtractedEnergy
public import OAI.NumberTheory.DirichletL.Descent.CommonMeasure

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

section
open scoped Classical
open CubicEisenstein
variable {φ ι : Type*} [Fintype φ] [Fintype ι] {N a c : Eis} {mode : Bool}

lemma actualCuspWeightedColumn_norm_le_one {ι : Type*} [Fintype ι]
    (G0 : PrimeFamily ι) (D0 : ControlledStratumArithmetic G0.generator N a c mode)
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c ≠ 0)
    (u : Eisˣ) (m : ℕ) (w : EisIdeal → EisIdeal → ℂ)
    (hw : ∀ n b, ‖w n b‖ ≤ 1) (n b : EisIdeal) :
    ‖actualCuspColumn D0 s hc u m n b*w n b‖ ≤ 1 := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (actualCuspColumn_norm_le_one D0 s hc u m n b) |>.trans <| hw n b

end

section
open scoped Classical
open CubicEisenstein InverseMoment
variable {φ σ : Type*} [Fintype φ] [Fintype σ] {N a c : Eis} {mode : Bool}

def weightedReflectedBranchHybridRow (F : PrimeFamily φ) (jF : φ → ℕ) (e : φ → Fin 3)
    (S : EisIdeal → PrimeFamily σ)
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode)
    (κ : ℂ) (A : EisIdeal → EisIdeal → ℂ)
    (r aw : EisIdeal → ℂ) (w : EisIdeal → EisIdeal → ℂ) (u : Eisˣ) (m : ℕ)
    (Pset nset bset : EisIdeals) (K : EisIdeal) : ℂ :=
  (-1:ℂ)^Fintype.card σ*actualFrozenPhase F jF κ s u m*
    actualRowPhaseExtension F jF s u m K*r K*
    hybridRow Pset nset bset (fun P => actualSlotPhase F (S P) jF s u m*aw P)
      (frozenBranchColumn F jF e fun n b => A n b*w n b) K

end

section
open scoped Classical
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve InverseMoment
variable {φ σ ι : Type*} [Fintype φ] [Fintype σ] [Fintype ι]
variable {N a c : Eis} {mode : Bool}

variable (F : PrimeFamily φ) (K : EisIdeal) (hK : Admissible K) (S : EisIdeal → PrimeFamily σ)
  (jF : φ → ℕ) (Pset nset bset : EisIdeals) (hprod : ∀ P ∈ Pset, (∏ i, (S P).ideal i)=P)
  (D : ∀ P : Pset, IsCoprime K P.val →
    ControlledStratumArithmetic (F.reflected K hK <| S P.val).generator N a c mode)
  (hcop : ∀ P : Pset, IsCoprime K P.val →
    Pairwise (Function.onFun IsCoprime (F.reflected K hK <| S P.val).ideal))
  (G0 : PrimeFamily ι) (D0 : ControlledStratumArithmetic G0.generator N a c mode)
  (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c ≠ 0)
  (hκ : ∀ P h, (D P h).fixedFactor = D0.fixedFactor)
  (hA : ∀ P h u m n b, actualCuspColumn (D P h) s hc u m n b = actualCuspColumn D0 s hc u m n b)
  (hb : ∀ b ∈ bset, primaryGenerator b ≠ 0) (r aw : EisIdeal → ℂ)
  (w : EisIdeal → EisIdeal → ℂ) (u : Eisˣ) (m : ℕ)

def weightedPhysicalReflectedRow : ℂ :=
  ∑ P : Pset, ∑ n ∈ nset, ∑ b ∈ bset,
    r K*aw P.val*w n b*(if h : IsCoprime K P.val then
      actualMixedCoefficient F K hK (S P.val) jF (D P h) s hc u m n b else 0)

include hprod hcop hκ hA hb in
theorem weightedPhysicalReflectedRow_eq_branches :
    weightedPhysicalReflectedRow F K hK S jF Pset nset bset D s hc r aw w u m =
      ∑ e : φ → Fin 3, weightedReflectedBranchHybridRow F jF e S s D0.fixedFactor
        (actualCuspColumn D0 s hc u m) r aw w u m Pset nset bset K := by
  unfold weightedPhysicalReflectedRow
  have he (P : Pset) (n b : EisIdeal) (hb' : b ∈ bset) :=
    masked_actual_coefficient F K hK (S P.val) P.val (hprod P.val P.property) jF
      (D P) (hcop P) G0 D0 s hc (hκ P) (hA P) u m n b <| hb b hb'
  simp_rw [weightedReflectedBranchHybridRow,hybridRow,hybridInner,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_coe_sort Pset]
  apply Finset.sum_congr rfl
  intro P hP
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb'
  rw [he P n b hb',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he'
  unfold frozenBranchColumn
  ring

end
open scoped Classical
open MeasureTheory CubicEisenstein InverseMoment
variable {Ω φ σ : Type*} [MeasurableSpace Ω] [Fintype φ] [Fintype σ]
variable {N a c : Eis} {mode : Bool}

lemma weightedReflectedBranchHybridRow_aestronglyMeasurable
    (μ : Measure Ω) (F : PrimeFamily φ) (jF : φ → ℕ) (e : φ → Fin 3)
    (S : EisIdeal → PrimeFamily σ)
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode)
    (κ : ℂ) (A : EisIdeal → EisIdeal → ℂ)
    (r aw : Ω → EisIdeal → ℂ) (w : Ω → EisIdeal → EisIdeal → ℂ)
    (u : Eisˣ) (m : ℕ) (Pset nset bset : EisIdeals) (K : EisIdeal)
    (hr : AEStronglyMeasurable (r · K) μ)
    (ha : ∀ P ∈ Pset, AEStronglyMeasurable (aw · P) μ)
    (hw : ∀ n ∈ nset, ∀ b ∈ bset, AEStronglyMeasurable (w · n b) μ) :
    AEStronglyMeasurable (fun t => weightedReflectedBranchHybridRow F jF e S s κ A
      (r t) (aw t) (w t) u m Pset nset bset K) μ := by
  unfold weightedReflectedBranchHybridRow
  apply hr.const_mul _ |>.mul
  unfold hybridRow
  apply Finset.aestronglyMeasurable_fun_sum
  intro P hP
  simp only [div_eq_mul_inv]
  apply ((ha P hP |>.const_mul _).mul_const _ |>.mul_const _).mul
  unfold hybridInner
  apply Finset.aestronglyMeasurable_fun_sum
  intro n hn
  apply Finset.aestronglyMeasurable_fun_sum
  intro b hb
  exact hw n hn b hb |>.const_mul _ |>.mul_const _ |>.mul_const _ |>.mul_const _ |>.mul_const _

end OAI.SevenEighths.InverseReflectedPhase
