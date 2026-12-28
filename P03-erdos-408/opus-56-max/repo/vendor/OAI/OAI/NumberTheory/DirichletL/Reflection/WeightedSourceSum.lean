module

public import OAI.NumberTheory.DirichletL.Reflection.ActualWeightedEnergy

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open ActualEisensteinCubic CubicEisenstein CompletedGauss CanonicalQuadraticSieve InverseMoment

open scoped Classical

noncomputable section

variable {φ σ ι : Type*} [Fintype φ] [Fintype σ] [Fintype ι]

variable {N a c : Eis} {mode : Bool}

variable (F : PrimeFamily φ) (K : Ideal Eis) (hK : Admissible K) (S : Ideal Eis → PrimeFamily σ) (jF : φ → ℕ) (Pset nset bset : Finset (Ideal Eis))

def weightedPhysicalReflectedRow
    (D : ∀ P : Pset, IsCoprime K P.val →
      ControlledStratumArithmetic (F.reflected K hK (S P.val)).generator N a c mode)
    (s) (hc : c ≠ 0)
    (r aw : Ideal Eis → ℂ) (w : Ideal Eis → Ideal Eis → ℂ) (u) (m)  :=
  ∑ P : Pset, ∑ n ∈ nset, ∑ b ∈ bset,
    r K*aw P.val*w n b* if h : IsCoprime K P.val then
      actualMixedCoefficient F K hK (S P.val) jF (D P h) s hc u m n b else 0

theorem weightedPhysicalReflectedRow_eq_branches
    (hprod : ∀ P ∈ Pset, ∏ i, (S P).ideal i =P)
    (D : ∀ P : Pset, IsCoprime K P.val →
      ControlledStratumArithmetic (F.reflected K hK (S P.val)).generator N a c mode)
    (hcop : ∀ P : Pset, IsCoprime K P.val →
      Pairwise (Function.onFun IsCoprime (F.reflected K hK (S P.val)).ideal))
    (G0 : PrimeFamily ι) (D0 : ControlledStratumArithmetic G0.generator N a c mode)
    (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode)) (hc : c ≠ 0)
    (hκ : ∀ P h, (D P h).fixedFactor = D0.fixedFactor)
    (hA : ∀ P h u m n b, actualCuspColumn (D P h) s hc u m n b = actualCuspColumn D0 s hc u m n b)
    (hb : ∀ b ∈ bset, primaryGenerator b ≠ 0)
    (r aw : Ideal Eis → ℂ) (w : Ideal Eis → Ideal Eis → ℂ) (u : Eisˣ) (m : ℕ) :
    weightedPhysicalReflectedRow F K hK S jF Pset nset bset D s hc r aw w u m =
      ∑ e : φ → Fin 3, weightedReflectedBranchHybridRow F jF e S s D0.fixedFactor
        (actualCuspColumn D0 s hc u m) r aw w u m Pset nset bset K := by
  unfold weightedPhysicalReflectedRow
  have he (P : Pset) (n : Ideal Eis) (b : Ideal Eis) (hb' : b ∈ bset) :=
    show (if h : IsCoprime K P.val then actualMixedCoefficient F K hK (S P.val) jF ((D P) h) s hc u m n b else 0) = ∑ e : φ → Fin 3, (-1:ℂ)^ Fintype.card σ *actualFrozenPhase F jF D0.fixedFactor s u m* actualRowPhaseExtension F jF s u m K * (actualSlotPhase F (S P.val) jF s u m / (Real.sqrt (Ideal.absNorm P.val:ℝ):ℂ))* (if IsCoprime K P.val then 1 else 0)* (frozenBranchColumn F jF e (actualCuspColumn D0 s hc u m) n b* quadraticRow K (primaryGenerator (n*b))*inverseCubicKernel P.val n* if IsCoprime P.val b then 1 else 0) by
        by_cases hKP : IsCoprime K P.val
        · rw [dite_eq_left hKP]
          have hh := show actualMixedCoefficient F K hK (S P.val) jF ((D P) hKP) s hc u m n b = ∑ e : φ → Fin 3, (-1:ℂ)^ Fintype.card σ *actualRowPhase F K hK jF s u m* actualSlotPhase F (S P.val) jF s u m*actualFrozenPhase F jF D0.fixedFactor s u m * (frozenBranchScale F jF e:ℂ)*normalizedFrozenColumn F jF e ((actualCuspColumn D0 s hc) u m) n b* (Real.sqrt (Ideal.absNorm (∏ i, (S P.val).ideal i):ℝ):ℂ)⁻¹* quadraticRow K (primaryGenerator (n*b))*inverseCubicKernel (∏ i, (S P.val).ideal i) n* (if IsCoprime (∏ i, (S P.val).ideal i) b then 1 else 0)* if IsCoprime K (∏ i, (S P.val).ideal i) then 1 else 0 by
              rw [show actualMixedCoefficient F K hK (S P.val) jF ((D P) hKP) s hc u m n b = (-1:ℂ)^ Fintype.card σ *actualRowPhase F K hK jF s u m*actualSlotPhase F (S P.val) jF s u m* sourceFrozenPhase ((D P) hKP) s (F.reflected K hK (S P.val)).generator_ne_zero (F.reflected K hK (S P.val)).generator_good (reflectedExponent jF) (frozenIndices φ (PrimeIndex K) σ) u m * sourceColumn ((D P) hKP) s hc (F.reflected K hK (S P.val)).generator_good (reflectedExponent jF) (frozenIndices φ (PrimeIndex K) σ) u m n b * (Real.sqrt (Ideal.absNorm (∏ i, (S P.val).ideal i):ℝ):ℂ)⁻¹* quadraticRow K (primaryGenerator (n*b))*inverseCubicKernel (∏ i, (S P.val).ideal i) n* (if IsCoprime (∏ i, (S P.val).ideal i) b then 1 else 0)* if IsCoprime K (∏ i, (S P.val).ideal i) then 1 else 0 by
                  classical
                  let : DecidableEq (φ ⊕ PrimeIndex K ⊕ σ) := Classical.decEq _
                  obtain ⟨hRS,hF,hu⟩ := show Disjoint (residualIndices φ (PrimeIndex K) σ) (slotIndices φ (PrimeIndex K) σ) ∧ Disjoint (residualIndices φ (PrimeIndex K) σ ∪ slotIndices φ (PrimeIndex K) σ) (frozenIndices φ (PrimeIndex K) σ) ∧ residualIndices φ (PrimeIndex K) σ ∪ slotIndices φ (PrimeIndex K) σ ∪ frozenIndices φ (PrimeIndex K) σ = Finset.univ by
                      classical
                      simp only [residualIndices, slotIndices, frozenIndices, Finset.disjoint_left,
                        Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Function.comp_apply]
                      grind
                  have he := mixed_coefficient_hybrid_original_exponents ((D P) hKP) s
                    (F.reflected K hK (S P.val)).generator_ne_zero hc (F.reflected K hK (S P.val)).generator_good (by simpa only [PrimeFamily.generator_span] using (hcop P) hKP)
                    (F.reflected K hK (S P.val)).generator_primary _ _ _ hRS (by simpa only [Finset.disjoint_left,Finset.mem_union] using hF) (by simpa only [Finset.ext_iff,Finset.mem_union] using hu)
                    (reflectedExponent jF) (by
                        let : DecidableEq (φ ⊕ OAI.CompletedGauss.PrimeIndex K ⊕ σ) := Classical.decEq _
                        rintro i hi
                        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi
                        rfl) (by
                        rwa [F.reflected_residual_product K hK (S P.val)]) u m n b (hb b hb')
                  rwa [show (slotIndices φ (PrimeIndex K) σ).card = Fintype.card σ by
                      rw [slotIndices,Finset.card_image_of_injective _ (Sum.inr_injective.comp Sum.inr_injective)]
                      rfl,sourceRowPhase_eq_actual,sourceSlotPhase_eq_actual,
                    F.reflected_residual_product K hK (S P.val),F.reflected_slot_product K hK (S P.val)] at he,
                sourceFrozenPhase_eq_actual, (hκ P) hKP,sourceColumn_eq_sum_frozenBranches, show actualCuspColumn ((D P) hKP) s hc u m = (actualCuspColumn D0 s hc) u m by grind,Finset.mul_sum]
              simp only [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro e he
              rw [frozenBranchColumn_eq_normalized]
              ring
          rw [hprod P.val P.property] at hh
          rw [hh]
          apply Finset.sum_congr rfl
          intro e he
          rw [actualRowPhaseExtension,dite_eq_left hK,frozenBranchColumn_eq_normalized]
          ring
        · simp only [dite_eq_right hKP,ite_eq_right hKP,mul_zero,zero_mul,Finset.sum_const_zero]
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
