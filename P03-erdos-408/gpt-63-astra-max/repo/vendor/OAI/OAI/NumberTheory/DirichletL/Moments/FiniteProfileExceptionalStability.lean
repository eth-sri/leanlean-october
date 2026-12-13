module

public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalAmplitude
public import OAI.NumberTheory.DirichletL.Moments.ExceptionalAmplitudePair
public import OAI.NumberTheory.DirichletL.Moments.AllocatedNaturalSource
public import OAI.NumberTheory.DirichletL.Dictionary.InverseUniformScale

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFiniteProfileExceptional

section
open scoped Classical SchwartzMap ContDiff
open HeckeFamily CenteredMomentEligibleEnergy ConcretePrimeRowBridge
universe u

structure Profiles (lo hi:ℝ) where
  profile : Fin 2→𝒮ℂ
  support : ∀i,Function.support (profile i:ℝ→ℂ)⊆Set.Icc lo hi

section
variable {lo hi:ℝ} (p:Profiles lo hi) (R:Finset (ℕ×ℕ))

def Profiles.control : ℝ :=
  sourceControl R (p.profile 0)*sourceControl R (p.profile 1)

lemma Profiles.control_nonneg : 0≤p.control R :=
  mul_nonneg (sourceControl_nonneg _ _) <| sourceControl_nonneg _ _

end
variable {lo hi:ℝ}

def ProfileAdmissible {ι:Type u} [Fintype ι] (s:Data ι) (p:Profiles lo hi)
    (Q:HeckeIdeal) (Z B r:ℝ) (z:HeckeO):Prop:=
  (∀i,1≤s.P i) ∧ s.m≠0 ∧ s.A≠0 ∧ z≠0 ∧ goodLambda∣s.m ∧ (2:HeckeO)∣s.m ∧
  (HeckeRowClosure.rowConductorBound s.η s.m 1 <| s.A*z:ℝ)≤Z^B ∧
  CenteredExceptionalProfile.FixedInducingRow s.η Q s.m s.A z ∧
  s.W₁=p.profile 0 ∧ s.W₂=p.profile 1 ∧
  Z^r≤s.X₁ ∧ Z^r≤s.X₂ ∧ Z^r≤s.Y₁ ∧ Z^r≤s.Y₂

end
open scoped Classical SchwartzMap ContDiff
open CenteredMomentRetainedProfile CenteredMomentAllocatedNaturalSource EisensteinSchwartzPoisson

section
variable (a b:ℝ) (ha:0<a)

section
variable (W:𝒮ℂ) (hs:Function.support (W:ℝ→ℂ)⊆Set.Icc a b)

def sourcePlain : Plain :=
  ⟨W,a,b,ha,hs,W.smooth ⊤⟩

theorem sourcePlain_support (U:ℝ) (hU:0<U) (t:ℝ) :
    Function.support (sourcePlain a b ha W hs |>.profile U hU t:ℝ→ℂ)⊆
      Set.Icc (a/max 1 b) b := by
  by_cases hret:1≤U*b
  · rw [Plain.profile_retained _ U hU t hret]
    apply retainedProfile_support
  · rw [Plain.profile_zero _ U hU t <| lt_of_not_ge hret]
    simp

end

theorem plain_profile_source_control (S:Finset (ℕ×ℕ)) :
    ∃n:ℕ,∃T:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧ ∀W:𝒮ℂ,
      ∀hs:Function.support (W:ℝ→ℂ)⊆Set.Icc a b,
      ∀U:ℝ,∀hU:0<U,∀t:ℝ,
      sourceControl S (sourcePlain a b ha W hs |>.profile U hU t)≤
        C*sourceControl T W*(1+‖t‖)^n := by
  obtain ⟨n,T,C,hC,hsource⟩ := normPowerProfile_source_control a b ha S
  refine ⟨n,T,max 1 b^S.sup Prod.snd*C,by positivity,?_⟩
  intro W hs U hU t
  have hp:=sourceControl_nonneg T W
  by_cases hret:1≤U*b
  · rw [Plain.profile_retained _ U hU t hret]
    exact normPowerProfile_dilated_finite W a b (max 1 b) (clipDilation U)
      ha (le_max_left _ _) (clipDilation_ge_one U hU) (clipDilation_le b U hU hret)
      hs (W.smooth ⊤) t S |>.trans <| mul_le_mul_of_nonneg_left (hsource W hs t) (by positivity) |>.trans_eq <| by dsimp only [sourceControl]; ring
  · rw [Plain.profile_zero _ U hU t <| lt_of_not_ge hret]
    simpa only [sourceControl,map_zero] using
      (show 0≤max 1 b^S.sup Prod.snd*C*sourceControl T W*(1+‖t‖)^n by positivity)

end

theorem scale_source_control (S:Finset (ℕ×ℕ)) :
    ∃T:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧ ∀W:𝒮ℂ,
      sourceControl S (DetectorDictionaryInverseUniform.scaleCLM W)≤C*sourceControl T W :=
  schwartzCLM_finite_seminorm_control DetectorDictionaryInverseUniform.scaleCLM S

end OAI.SevenEighths.CenteredMomentFiniteProfileExceptional
