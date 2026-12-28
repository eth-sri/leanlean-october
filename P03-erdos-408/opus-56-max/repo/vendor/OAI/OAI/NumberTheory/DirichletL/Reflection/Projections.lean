module

public import OAI.NumberTheory.DirichletL.Reflection.Moving

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open ActualEisensteinCubic CubicEisenstein CompletedGauss CanonicalQuadraticSieve

open scoped Classical

noncomputable section

variable {φ σ : Type*} [Fintype φ] [Fintype σ]

variable {a c : Eis} {mode : Bool}

variable (F : PrimeFamily φ)

def actualRowPhase (K : Ideal Eis) (hK : Admissible K) (jF)
    (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode)) (u) (m)  :=
  sourceRowPhase s (F.sum (PrimeFamily.residual K hK)).generator_ne_zero
    (F.sum (PrimeFamily.residual K hK)).generator_good (Sum.elim jF (fun _ => 1))
    (Finset.univ.image Sum.inr) (Finset.univ.image Sum.inl) u m

def actualSlotPhase (S : PrimeFamily σ) (jF)
    (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode)) (u) (m)  :=
  sourceSlotPhase s (F.sum S).generator_ne_zero (F.sum S).generator_good
    (Sum.elim jF (fun _ => 0)) (Finset.univ.image Sum.inr) (Finset.univ.image Sum.inl) u m

variable (K : Ideal Eis) (hK : Admissible K) (S : PrimeFamily σ) (jF : φ → ℕ) (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode)) (u : Eisˣ) (m : ℕ)

omit [Fintype σ] in
theorem sourceRowPhase_eq_actual :
    sourceRowPhase s (F.reflected K hK S).generator_ne_zero
      (F.reflected K hK S).generator_good (reflectedExponent jF)
      (residualIndices φ (PrimeIndex K) σ) (frozenIndices φ (PrimeIndex K) σ) u m =
      actualRowPhase F K hK jF s u m := by
  classical
  let f : φ ⊕ PrimeIndex K → φ ⊕ PrimeIndex K ⊕ σ := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  have hp : (fun i => (F.reflected K hK S).generator (f i)) =
      (F.sum (PrimeFamily.residual K hK)).generator := by
    funext i
    cases i <;> rfl
  have hj : (fun i => reflectedExponent jF (f i)) = Sum.elim jF (fun _ => 1) := by
    funext i
    cases i <;> rfl
  have hh := sourceRowPhase_congr_functions s
    (fun i => (F.reflected K hK S).generator_ne_zero (f i))
    (fun i => (F.reflected K hK S).generator_good (f i))
    (F.sum (PrimeFamily.residual K hK)).generator_ne_zero
    (F.sum (PrimeFamily.residual K hK)).generator_good
    _ _ (Finset.univ.image Sum.inr) (Finset.univ.image Sum.inl) u m hp hj
  rw [sourceRowPhase_transport s (F.reflected K hK S).generator_ne_zero
        (F.reflected K hK S).generator_good (reflectedExponent jF) f (by
            intro i k h
            grind)
        (Finset.univ.image Sum.inr) (Finset.univ.image Sum.inl) u m] at hh
  simpa only [actualRowPhase,residualIndices,frozenIndices,Finset.image_image,
    Function.comp_def,f,Sum.elim_inl,Sum.elim_inr] using hh

theorem sourceSlotPhase_eq_actual :
    sourceSlotPhase s (F.reflected K hK S).generator_ne_zero
      (F.reflected K hK S).generator_good (reflectedExponent jF)
      (slotIndices φ (PrimeIndex K) σ) (frozenIndices φ (PrimeIndex K) σ) u m =
      actualSlotPhase F S jF s u m := by
  classical
  let f : φ ⊕ σ → φ ⊕ PrimeIndex K ⊕ σ := Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)
  have hp : (fun i => (F.reflected K hK S).generator (f i)) = (F.sum S).generator := by
    funext i
    cases i <;> rfl
  have hj : (fun i => reflectedExponent jF (f i)) = Sum.elim jF (fun _ => 0) := by
    funext i
    cases i <;> rfl
  have hh := sourceSlotPhase_congr_functions s
    (fun i => (F.reflected K hK S).generator_ne_zero (f i))
    (fun i => (F.reflected K hK S).generator_good (f i))
    (F.sum S).generator_ne_zero (F.sum S).generator_good
    _ _ (Finset.univ.image Sum.inr) (Finset.univ.image Sum.inl) u m hp hj
  rw [sourceSlotPhase_transport s (F.reflected K hK S).generator_ne_zero
        (F.reflected K hK S).generator_good (reflectedExponent jF) f (by
            intro i k h
            grind)
        (Finset.univ.image Sum.inr) (Finset.univ.image Sum.inl) u m] at hh
  simpa only [actualSlotPhase,slotIndices,frozenIndices,Finset.image_image,
    Function.comp_def,f,Sum.elim_inl,Sum.elim_inr] using hh
