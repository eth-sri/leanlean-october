module

public import OAI.NumberTheory.DirichletL.Descent.MarkedFourier

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open CubicEisenstein LocalReflectionBrackets CompletedGauss

open scoped Classical

noncomputable section

section

variable {F : Type*} [Field F] [Fintype F]

variable (χ : MulChar F ℂ) (ψ : AddChar F ℂ)

section
variable (σ ε : Fˣ) (x : F)

def markedFrequencyRow (h : F)  :=
  finiteAdditiveFourierCoeff ψ zeroMark h * frequencyMultiplier χ ψ σ ε x h

theorem markedFrequencyRow_units :
    ∑ h : Fˣ, markedFrequencyRow χ ψ σ ε x h =
      localReflectionActive zeroMark χ ψ σ ε x := by
  unfold markedFrequencyRow finiteAdditiveFourierCoeff frequencyMultiplier localReflectionActive localFourier
  simp only [Units.ne_zero, ite_false,  Units.val_inv_eq_inv_val,
    Finset.mul_sum, neg_mul]
  grind

end

def mixedFrequencyRow
    (marked : Bool) (j) (σ ε) (x h)  :=
  if marked then markedFrequencyRow χ ψ σ ε x h else frequencyRow χ ψ j σ ε x h

end

noncomputable local instance markedStratumField (P : Ideal Eis) [P.IsMaximal] : Field (Eis ⧸ P) :=
  Ideal.Quotient.field P

noncomputable local instance markedStratumFintype (P : Ideal Eis) [P.IsMaximal] : Fintype (Eis ⧸ P) :=
  Fintype.ofFinite _

theorem actual_mixed_frequency_units (P : Ideal Eis) [P.IsMaximal]
    (hg : ConcretePrimeRowBridge.goodLambda ∉ P) (hc : ringChar (Eis ⧸ P) ≠ 2)
    (ψ : AddChar (Eis ⧸ P) ℂ) (hψ : ψ.IsPrimitive) (marked)
    (j) (hj : j < 6) (σ ε : (Eis ⧸ P)ˣ) (x) :
    ∑ h : (Eis ⧸ P)ˣ, mixedFrequencyRow (actualSextic P hg) ψ marked j σ ε x h =
      if marked then
        (rootCard (Eis ⧸ P) : ℂ)⁻¹ * tau (actualSextic P hg) ψ 2 *
          ((actualSextic P hg ^ 2)⁻¹) (σ * ε * x)
      else ((actualSextic P hg)⁻¹ ^ 2) σ *
        phase (actualSextic P hg) ψ j ε * bracket (actualSextic P hg) j x := by
  cases marked
  · exact show ∑h:(ActualEisensteinCubic.O⧸P)ˣ,frequencyRow (actualSextic P hg) ψ j σ ε x h = ((actualSextic P hg)⁻¹ ^2) σ * phase (actualSextic P hg) ψ j ε*bracket (actualSextic P hg) j x by
      rw [frequencyRow_units]
      simpa  using canonical_A5_normalized P hg hc ψ hψ j hj σ ε x
  · simp only [mixedFrequencyRow, ite_true]
    rw [markedFrequencyRow_units, show localReflectionActive zeroMark (CompletedGauss.actualSextic P hg) ψ σ ε x = (LocalReflectionBrackets.rootCard (ActualEisensteinCubic.O ⧸ P) : ℂ)⁻¹ * LocalReflectionBrackets.tau (CompletedGauss.actualSextic P hg) ψ 2 * ((CompletedGauss.actualSextic P hg ^ 2)⁻¹) ((σ : ActualEisensteinCubic.O ⧸ P) * (ε : ActualEisensteinCubic.O ⧸ P) * x) by
        rw [show localReflectionActive zeroMark (CompletedGauss.actualSextic P hg) ψ σ ε x = -LocalReflectionBrackets.activeRow (CompletedGauss.actualSextic P hg) ψ 0 σ ε x by
            simpa only [localReflectionActive, localFourier,
              LocalReflectionBrackets.activeRow, pow_zero] using
              show localReflectionActive zeroMark (CompletedGauss.actualSextic P hg) ψ σ ε x = -localReflectionActive (fun t => (1 : MulChar (Eis ⧸ P) ℂ) t) (CompletedGauss.actualSextic P hg) ψ σ ε x by
                  unfold localReflectionActive
                  rw [← mul_neg, ← Finset.sum_neg_distrib]
                  congr 1
                  apply Finset.sum_congr rfl
                  intro h hh
                  rw [localFourier_zeroMark, show localFourier (fun t => (1 : MulChar (Eis ⧸ P) ℂ) t) ψ h = -1 by simpa only [gaussSum, AddChar.mulShift_apply, neg_mul, localFourier] using gaussSum_one_left (hψ (neg_ne_zero.mpr (Units.ne_zero h)))]
                  ring,
          LocalReflectionBrackets.canonical_A5_normalized P hg hc ψ hψ 0 (by norm_num)]
        simp only [LocalReflectionBrackets.phase, LocalReflectionBrackets.bracket,
          show 0 ≠ 4 by decide, ↓reduceIte, inv_pow, map_mul]
        ring]
