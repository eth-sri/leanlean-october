module

public import OAI.NumberTheory.DirichletL.Moments.AmplificationFamilyEnergy
public import OAI.NumberTheory.DirichletL.Moments.AmplificationSourcePool

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentAmplificationActiveFactor

open CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss CenteredMomentAmplificationShortening CenteredMomentAmplificationSourceDomain CenteredMomentAmplificationSourcePool CenteredMomentSourceRow

local notation "O" => ActualEisensteinCubic.O

def errorMovingExponent (n)  := if n=5 then 0 else 1

theorem error_residual_factor (p u : O)
    (hp : Supported (Ideal.span {p})) (hu : Supported (Ideal.span {u}))
    (hcop : IsCoprime p u) (n) (hn : n=0 ∨ n=5 ∨ n=6) :
    residualCharacter p (n+1) u=residualCharacter p (errorMovingExponent n) u := by
  rcases hn with rfl|rfl|rfl
  · rfl
  · exact show residualCharacter p 6 u=residualCharacter p 0 u by
      have hx := idealRowHom_sixth_mask u (Ideal.span {p}) hp
      rw [idealRowHom_argument_pow u 6 _ hp,Ideal.isCoprime_span_singleton_iff,ite_eq_left hcop] at hx
      have hphase := supported_phase_sq p u hp hu
      unfold residualCharacter
      grind
  · exact show residualCharacter p 7 u=residualCharacter p 1 u by
      have hx := idealRowHom_sixth_mask u (Ideal.span {p}) hp
      rw [idealRowHom_argument_pow u 6 _ hp,Ideal.isCoprime_span_singleton_iff,ite_eq_left hcop] at hx
      have hphase := supported_phase_sq p u hp hu
      unfold residualCharacter
      grind

theorem residual_column_active (S) (p : O) (hp : Prime p)
    (hs : Supported (Ideal.span {p})) (n) (hn : n=0 ∨ n=5 ∨ n=6)
    (I) (hI : I∈residualColumns S p hp (n+1)) :
    residualCharacter p (n+1) (primaryGenerator I)=
      residualCharacter p (errorMovingExponent n) (primaryGenerator I) := by
  have hsI := residualColumns_supported S p hp (n+1) I hI
  apply error_residual_factor p _ hs _ _ n hn
  · rwa [primary_span_supported I hsI]
  · apply (Ideal.isCoprime_span_singleton_iff _ _).mp
    rw [primary_span_supported I hsI]
    obtain ⟨J,hJ,rfl⟩ := Finset.mem_image.mp hI
    exact residualIdeal_coprime p hp J (valuationColumns_supported S p (n + 1) J hJ)
