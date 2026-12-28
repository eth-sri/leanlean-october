module

public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalAmplitude
public import OAI.NumberTheory.DirichletL.Moments.ExceptionalAmplitudePair

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentFiniteProfileExceptional

open CenteredMomentEligibleEnergy ConcretePrimeRowBridge

local notation "O" => HeckeFamily.O

universe u

structure Profiles (lo hi:ℝ) where
  profile : Fin 2→𝓢(ℝ,ℂ)
  support : ∀i,Function.support (profile i:ℝ→ℂ)⊆Set.Icc lo hi

section
variable {lo hi : ℝ} (p : Profiles lo hi) (R : Finset (ℕ×ℕ))

def Profiles.control  :=
  sourceControl R (p.profile 0)*sourceControl R (p.profile 1)

lemma Profiles.control_nonneg : 0≤p.control R :=
  mul_nonneg (sourceControl_nonneg _ _) (sourceControl_nonneg _ _)

end

variable {lo hi:ℝ}

def ProfileAdmissible {ι:Type u} [Fintype ι] (s:Data ι) (p:Profiles lo hi)
    (Q) (Z B r:ℝ) (z) :=
  (∀i,1≤s.P i) ∧ s.m≠0 ∧ s.A≠0 ∧ z≠0 ∧ goodLambda∣s.m ∧ (2:O)∣s.m ∧
  HeckeRowClosure.rowConductorBound s.η s.m 1 (s.A*z) ≤Z^B ∧
  CenteredExceptionalProfile.FixedInducingRow s.η Q s.m s.A z ∧
  s.W₁=p.profile 0 ∧ s.W₂=p.profile 1 ∧
  Z^r≤s.X₁ ∧ Z^r≤s.X₂ ∧ Z^r≤s.Y₁ ∧ Z^r≤s.Y₂
