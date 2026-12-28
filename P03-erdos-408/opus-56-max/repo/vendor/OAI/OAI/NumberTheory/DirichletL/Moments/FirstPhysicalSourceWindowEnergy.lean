module

public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalSourceWindowCanonical
public import OAI.NumberTheory.DirichletL.Moments.SmoothedWindowEnergy

@[expose] public noncomputable section

namespace OAI

open MeasureTheory

open scoped Classical SchwartzMap ContDiff

namespace SevenEighths.CenteredMomentFirstPhysicalSource

open ActualEisensteinCubic ConcreteTraceCRT HeckeFamily CanonicalQuadraticSieve CenteredMomentSourceRow CenteredMomentFirstAmplificationChoice CenteredMomentFirstSectors CenteredMomentGaussEnergy CenteredMomentSmooth CenteredMomentHeckeColumnWindow CenteredMomentHeckeWindowEnergy CenteredMomentSmoothedWindowEnergy CenteredMomentSecondSectorColumns IdealMobiusDivisorSum

local notation "O"=>ActualEisensteinCubic.O

variable {ι:Type*}[Fintype ι]

variable (s : OriginalData ι)

def commonEnergy(C:Ideal O)(hC:Supported C)(τ)
    (t)(L)(U)(K) :=
  let Q:=residualPool C hC.1 s.columns
  gaussEnergy Finset.univ (sourceGenerator Q) (sourceGenerator_supported Q)
    (fun I =>(if IsCoprime C I ∧ L∣(I:Ideal O)
      then s.beta (C*I) else 0)*heightCoeff τ t I) U K

variable (Q C : Ideal O) (hQ : Q≠0) (hC : Supported C) (hQC : primeSupport Q=primeSupport C) (τ : Character) (t : ℝ)
include hQ hQC

theorem column_unwindowed_energy(L)(U)(K):
    gaussEnergy Finset.univ (element Q C hC.1 s.columns) (element_supported Q C hC.1 s.columns)
      (fun I=>(if L∣(I:Ideal O) then s.beta (C*I) else 0)*heightCoeff τ t I) U K=
      commonEnergy s C hC τ t L U K :=by
  unfold gaussEnergy commonEnergy
  apply tsum_congr
  intro z
  rw [show gaussPolynomial Finset.univ (element Q C hC.1 s.columns) (element_supported Q C hC.1 s.columns) (fun I=>(if L∣(I:Ideal O) then s.beta (C*I) else 0)*heightCoeff τ t I) z= commonGauss s C hC τ t L z by
      rw [columns_gauss_polynomial_filter Q C hC s.columns
        (fun I=>(if L∣I then s.beta (C*I) else 0)*heightCoeff τ t I) z]
      unfold commonGauss
      congr 1
      funext I
      rw [coprime_of_same_support Q C I hQ hC.1 (Finset.mem_filter.mp I.property).2.1 hQC]
      grind]
  rfl

theorem column_window_energy (θ X)(hX:0<X)
    (V)(hVc:HasCompactSupport V)(hVs:ContDiff ℝ ∞ V)(L)
    (a:columns Q C hC.1 s.columns→ℂ)
    (ha:∀I,
      a I=(if L∣(I:Ideal O) then s.beta (C*I) else 0)*heightCoeff τ t I)
    (U)(K)(hK:0<K)(hU:∀z:O,0≤(U (‖eisEmbedding z‖^2/K)).re)
    (J)(E)(hE:0≤E)
    (henergy:∀v,(commonEnergy s C hC τ v L U K).re≤E*(1+‖v‖)^(2*J)):
    (gaussEnergy Finset.univ (element Q C hC.1 s.columns) (element_supported Q C hC.1 s.columns)
      (fun I=>a I*columnPhase V
        (Real.log (‖eisEmbedding (element Q C hC.1 s.columns I)‖^2/X)) θ) U K).re≤
      E*heightCost t θ^(2*J) *(∫w:ℝ,(1+‖w‖)^J*‖columnDensity V hVc hVs w‖)^2 :=by
  simpa only [ha,element_span,element_norm] using smoothed_window_energy_from_height V hVc hVs J Finset.univ
        (element Q C hC.1 s.columns) (element_supported Q C hC.1 s.columns)
        (fun I:columns Q C hC.1 s.columns=>if L∣(I:Ideal O) then s.beta (C*I) else 0)
        τ t θ X hX U K hK hU E hE (fun v=>by
          simp only [element_span]
          rw [column_unwindowed_energy s Q C hQ hC hQC]
          exact henergy v)
