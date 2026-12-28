module

public import OAI.NumberTheory.DirichletL.Moments.DetectorDictionaryFiber
public import OAI.NumberTheory.DirichletL.Moments.DetectorDictionarySupport
public import OAI.NumberTheory.DirichletL.Moments.DetectorDictionaryProfiles

@[expose] public noncomputable section

namespace OAI

open Filter

namespace SevenEighths.CenteredMomentDetectorDictionary

open HeckeFamily ProbeHighRowFamily ProbePhysical CenteredMomentPrimeSlot

variable (M : Ideal O) [NeZero M]

local instance : Finite (O⧸M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

variable (H : Subgroup (O⧸M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

def sourceMomentBase (S : Finset (Ideal O)) (hS : ∀P∈S,Prime P) (η : Character) :
    Sum Bool (RayQuotient.Characters M H)→Character :=
  Sum.elim (fun b=>if b then fixedSourcePrincipal S hS else η.inverse.excludePrimes S hS)
    (fun θ=>(HeckeRayQuotient.character M H hH θ).inverse)

lemma sourceMomentData_base (S) (hS : ∀P∈S,Prime P) (η)
    (j : Sum Bool (RayQuotient.Characters M H)) :
    sourceMomentData M H hH S hS η j=momentData (sourceMomentBase M H hH S hS η j) := by
  rcases j with b|θ
  · cases b <;> rfl
  · rfl

theorem eventually_source_slots_coprime {N }
    (S) (hS : ∀P∈S,Prime P) (η)
    (ell : Fin N→ℝ) (hell : ∀i,0<ell i) (a) (ha : 0<a) :
    ∀ᶠZ : ℝ in atTop,∀j : Sum Bool (RayQuotient.Characters M H),∀i : Fin N,
      ∀d : ℝ,d≠0→∀(W : ℝ→ℂ)(b : ℝ),Function.support W⊆Set.Ici a→
      ∀P∈primePool M H b ((Z^d)^(ell i/d)),
        W ((P.absNorm:ℝ)/ (Z^d)^(ell i/d))≠0→
          IsCoprime P (sourceMomentBase M H hH S hS η j).modulus := by
  filter_upwards [show ∀ᶠZ : ℝ in atTop,∀j : Sum Bool (RayQuotient.Characters M H),∀i : Fin N, ∀(W : ℝ→ℂ)(b : ℝ),Function.support W⊆Set.Ici a→ ∀P∈primePool M H b (Z^ ell i),W ((P.absNorm:ℝ)/ Z^ ell i)≠0→ IsCoprime P (sourceMomentBase M H hH S hS η j).modulus by
      apply Filter.eventually_all.mpr
      intro j
      apply Filter.eventually_all.mpr
      intro i
      filter_upwards [eventually_primePool_power_coprime (sourceMomentBase M H hH S hS η j)
        a (ell i) ha (hell i)] with Z hz
      grind,eventually_ge_atTop 0] with Z hz hZ
  intro j i d hd W b hs
  have heq : (Z^d)^(ell i/d)=Z^ ell i := by
    rw [←Real.rpow_mul hZ,mul_div_cancel₀ _ hd]
  grind
