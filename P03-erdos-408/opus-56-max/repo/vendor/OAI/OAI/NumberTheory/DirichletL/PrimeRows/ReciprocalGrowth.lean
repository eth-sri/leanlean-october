module

public import OAI.NumberTheory.DirichletL.PrimeRows.Conductor
public import OAI.NumberTheory.DirichletL.Hecke.ReciprocalGrowth
public import OAI.NumberTheory.DirichletL.Hecke.DyadicScale

public section

namespace OAI.SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification

theorem targetRow_reciprocal_growth (e δ : ℝ) (he : 0<e) (he' : e<1/1000)
    (hδ : 0<δ) (hδ' : δ≤2) (S) (hS : ∀P∈S,Prime P) :
    ∃C,0<C ∧ ∀ η u x,
      HeckeZeroSupremum.beta+8*e≤x.re →
      ‖HeckeReciprocal.reciprocal ((targetRow η u).excludePrimes S hS) x‖≤
        C* η.modulus.absNorm ^δ* (Ideal.span {u.val}:Ideal O).absNorm ^δ*(3+|x.im|)^2 := by
  obtain ⟨D,hD,hmain⟩ := HeckeReciprocalGrowth.reciprocal_subpower e (δ/2) he he' (by linarith)
  let A : ℝ := conductorConstant* (∏P∈S,P).absNorm
  have hA : 0≤A := by positivity
  refine ⟨D*2^(δ/2)*(1+A^δ),by positivity,?_⟩
  intro η u x hx
  let q : ℝ := η.modulus.absNorm
  let N : ℝ := ((Ideal.span {u.val}).absNorm)
  have hq : 0≤q := by positivity
  have hN : 0≤N := by positivity
  have ht : 0≤3+|x.im| := by positivity
  have hpow : (2*(A*q*N)^2*(3+|x.im|)^2)^(δ/2)=
      2^(δ/2)*A^δ*q^δ*N^δ*(3+|x.im|)^δ := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by norm_num) (by positivity),
      ←Real.rpow_natCast_mul (mul_nonneg (mul_nonneg hA hq) hN),
      ←Real.rpow_natCast_mul ht]
    norm_num only [Nat.cast_ofNat]
    rw [show 2*(δ/2)=δ by ring,
      Real.mul_rpow (mul_nonneg hA hq) hN,Real.mul_rpow hA hq]
    ring
  calc
    _ ≤ D*(2*(A*q*N)^2*(3+|x.im|)^2)^(δ/2) := by
      apply (hmain ((targetRow η u).excludePrimes S hS) x hx).trans
      apply mul_le_mul_of_nonneg_left _ hD.le
      exact Real.rpow_le_rpow (by unfold HeckeReciprocalGrowth.presentationComplexity HeckeLogarithmic.complexity;positivity) (HeckeDyadic.presentationComplexity_le_of_modulus_le
            ((targetRow η u).excludePrimes S hS) (A*q*N) x.im (by
                have hh := targetRow_excluded_conductor S hS η u
                dsimp [A,q,N]
                exact_mod_cast by linarith)) (by linarith)
    _ = D*2^(δ/2)*A^δ*q^δ*N^δ*(3+|x.im|)^δ := by grind
    _ ≤ _ := by
      apply mul_le_mul _ (by
          simpa  using
            Real.rpow_le_rpow_of_exponent_le (by grind) hδ') (Real.rpow_nonneg ht δ) (by positivity)
      gcongr
      linarith
