module

public import OAI.NumberTheory.DirichletL.Moments.AmplificationSourceError

public section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentAmplificationErrorPool

open CanonicalQuadraticSieve ConcretePrimeRowBridge CenteredMomentAmplificationSourceDomain CenteredMomentAmplificationSourcePolynomial CenteredMomentAmplificationSourcePool CenteredMomentSourceRow CenteredMomentLiveDomain CenteredMomentGaussEnergy CenteredMomentFirstSectors CenteredMomentOriginalChildEnergy

local notation "O" => ActualEisensteinCubic.O

theorem residual_energy_eq_punctured (S) (c f : Ideal O → ℂ)
    (p : O) (hp : Prime p) (hs : Supported (Ideal.span {p}))
    (hpp : goodLambda^2 ∣ p-1) (k) (hk : 0<k) (W) (K) :
    sourceGaussEnergy (residualColumns S p hp k) (fun I => c (Ideal.span {p} ^k*I)) f W K=
      sourceGaussEnergy (residualPool (Ideal.span {p} ^k) (pow_ne_zero k hs.1) S)
        (fun I => if IsCoprime (Ideal.span {p} ^k) I then c (Ideal.span {p} ^k*I) else 0) f W K := by
  unfold sourceGaussEnergy gaussEnergy
  apply tsum_congr
  intro h
  rw [show gaussPolynomial Finset.univ (sourceGenerator (residualColumns S p hp k)) (sourceGenerator_supported (residualColumns S p hp k)) (fun I : supportedColumns (residualColumns S p hp k) => c (Ideal.span {p} ^k*I)*f I) h= gaussPolynomial Finset.univ (sourceGenerator (residualPool (Ideal.span {p} ^k) (pow_ne_zero k hs.1) S)) (sourceGenerator_supported (residualPool (Ideal.span {p} ^k) (pow_ne_zero k hs.1) S)) (fun I : supportedColumns (residualPool (Ideal.span {p} ^k) (pow_ne_zero k hs.1) S) => (if IsCoprime (Ideal.span {p} ^k) (I:Ideal O) then c (Ideal.span {p} ^k*I) else 0)*f I) h by
      let C := Ideal.span {p} ^k
      let Q := residualPool C (pow_ne_zero k hs.1) S
      refine (source_gaussPolynomial _ (fun I => c _*f I) h).trans ?_
      refine Eq.trans ?_ (source_gaussPolynomial Q
        (fun I => (if IsCoprime C I then c _ else 0)*f I) h).symm
      rw [supported_residualColumns,residualColumns_eq S p hp hs hpp k,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro I hI
      rw [IsCoprime.pow_left_iff hk]
      simp]
