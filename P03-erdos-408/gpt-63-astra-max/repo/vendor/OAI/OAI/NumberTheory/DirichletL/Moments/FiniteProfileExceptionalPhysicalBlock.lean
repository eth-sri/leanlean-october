module

public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalCommonSymmetry
public import OAI.NumberTheory.DirichletL.Moments.CommonExceptionalSymmetry
public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalKernel
public import OAI.NumberTheory.DirichletL.Moments.SecondDivisorSupport

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFiniteProfileExceptionalCommon
open scoped Classical
open CenteredMomentExceptionalAmplitudePair CenteredMomentCommonRadialData
open CenteredMomentCommonHeightEnvelope CenteredMomentHeckeWindowEnergy HeckeFamily
open CenteredMomentAllocatedDetectorAmplitude CenteredMomentFiniteProfileExceptional
universe u

variable {lo hi:ℝ} (R:Finset (ℕ×ℕ)) {ι κ:Type u} [Fintype ι] [Fintype κ]

section
variable (s:Input ι) (v:Input κ) (p q:Profiles lo hi) (t₁ t₂ θ₁ θ₂:ℝ) (J:ℕ)

def mass :ℝ:=
  p.control R*q.control R*heightCost t₁ θ₁^J*heightCost t₂ θ₂^J*
    slotControl s.toData*slotControl v.toData*
    Real.sqrt (volume s.toData)*Real.sqrt (volume v.toData)

theorem mass_nonneg :
    0≤mass R s v p q t₁ t₂ θ₁ θ₂ J:=by
  have hp:=Profiles.control_nonneg p R
  have hq:=Profiles.control_nonneg q R
  have hs:=slotControl_nonneg s.toData
  have hv:=slotControl_nonneg v.toData
  have ht₁:=heightCost_pos t₁ θ₁ |>.le
  have ht₂:=heightCost_pos t₂ θ₂ |>.le
  unfold mass
  positivity

end

theorem shifted_mass [DecidableEq ι][DecidableEq κ]
    (s:Input ι)(v:Input κ)(η τ:Character)(p q:Profiles lo hi)(t₁ t₂ θ₁ θ₂ u w:ℝ)(J:ℕ):
    profileMass R (withHeight s η <| t₁+2*Real.pi*(u-θ₁)).toData
      (withHeight v τ <| t₂+2*Real.pi*(w-θ₂)).toData p q J≤
      mass R s v p q t₁ t₂ θ₁ θ₂ J*(1+‖u‖)^J*(1+‖w‖)^J:=by
  have hp:=pow_le_pow_left₀ (by positivity) (norm_height_shift t₁ θ₁ u) J
  have hh:=mul_le_mul hp (pow_le_pow_left₀ (by positivity) (norm_height_shift t₂ θ₂ w) J) (by positivity)
    <| pow_nonneg (mul_nonneg (heightCost_pos t₁ θ₁).le <| by positivity) _
  have hs:=mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh <| mul_nonneg (Profiles.control_nonneg p R) <| Profiles.control_nonneg q R)
        <| slotControl_nonneg s.toData)
      <| slotControl_nonneg v.toData) <| Real.sqrt_nonneg <| volume s.toData)
      <| Real.sqrt_nonneg <| volume v.toData
  convert hs using 1
  · dsimp only [profileMass,withHeight,slotControl,volume]
    ring
  · simp only [mass,mul_pow]
    ring

end OAI.SevenEighths.CenteredMomentFiniteProfileExceptionalCommon

namespace OAI.SevenEighths.CenteredMomentFiniteProfileExceptionalPhysical

section
open scoped Classical
open CenteredMomentFiniteProfileExceptional CenteredMomentFiniteProfileExceptionalCommon
open CenteredMomentCommonRadialData CenteredMomentHeckeWindowEnergy
open CenteredMomentExceptionalAmplitudePair CenteredMomentAllocatedDetectorAmplitude
universe u

theorem heightCost_phase (t θ:ℝ):
    heightCost t θ≤(1+‖t‖)*(1+2*Real.pi)^2*(1+‖θ‖):=by
  have hc:0≤2*Real.pi:=by positivity
  have ht :=norm_nonneg t
  have hθ :=norm_nonneg θ
  have hh:1+‖t‖+2*Real.pi*‖θ‖≤(1+‖t‖)*(1+2*Real.pi)*(1+‖θ‖):=by
    nlinarith [mul_nonneg hc ht,mul_nonneg ht hθ,mul_nonneg (mul_nonneg hc ht) hθ]
  exact mul_le_mul_of_nonneg_right hh (by positivity) |>.trans_eq <| by ring

theorem mass_phase {lo hi:ℝ} (R:Finset (ℕ×ℕ))
    {ι κ:Type u}[Fintype ι][Fintype κ][DecidableEq ι][DecidableEq κ]
    (s:Input ι)(v:Input κ)(p q:Profiles lo hi)(w:ℝ)(J:ℕ):
    mass R s v p q s.t v.t w (-w) J≤
      (1+2*Real.pi)^(4*J)*profileMass R s.toData v.toData p q J*(1+‖w‖)^(2*J):=by
  have hp:=pow_le_pow_left₀ (heightCost_pos s.t w).le (heightCost_phase s.t w) J
  have hq:=pow_le_pow_left₀ (heightCost_pos v.t <| -w).le (heightCost_phase v.t <| -w) J
  rw [norm_neg] at hq
  have he:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul hp hq (pow_nonneg (heightCost_pos v.t <| -w).le _) <| by positivity) <| mul_nonneg (Profiles.control_nonneg p R) <| Profiles.control_nonneg q R)
      <| slotControl_nonneg s.toData) <| slotControl_nonneg v.toData)
      <| Real.sqrt_nonneg <| volume s.toData) <| Real.sqrt_nonneg <| volume v.toData
  have hmass:mass R s v p q s.t v.t w (-w) J =
      p.control R*q.control R*(heightCost s.t w^J*heightCost v.t (-w)^J)*
        slotControl s.toData*slotControl v.toData*Real.sqrt (volume s.toData)*Real.sqrt (volume v.toData):=by
    unfold mass
    ring
  rw [hmass]
  apply he.trans_eq
  simp only [profileMass,mul_pow,←pow_mul]
  ring

end
open scoped Classical ContDiff
open HeckeFamily UniqueFactorizationMonoid CenteredMomentCommonRadialData
open CenteredMomentHeckeColumnWindow CenteredMomentExceptionalAmplitudePair CenteredMomentLogDyadic
open CenteredMomentCommonExceptionalCost CenteredMomentFiniteProfileExceptional
open CenteredMomentFiniteProfileExceptionalCommon CenteredMomentCanonicalFirst
open CenteredMomentSecondCanonicalNonunit CenteredMomentForcing
universe u
variable {ι:Type u}[Fintype ι][DecidableEq ι]

variable {wlo whi:ℝ} (Sprofile:Finset (ℕ×ℕ)) (s:Input ι) (p:Profiles wlo whi) (J:ℕ)
  (Q C D:HeckeIdeal) (U:Finset <| CommonIndex C D) (K Z ε δ θ r Cr M:ℝ)

def sourceBudget :ℝ:=
  K*(768*(6:ℝ)^(normalizedFactors Q).toFinset.card*Cr ^ᵣ (1/6))*
    Z^((M-4*Real.logb Z 𝒩 (forcingIdeal (fun P:CommonIndex C D=>P.val)
      (leftExponent C D) (rightExponent C D) <| nonunitPartitionSet C D U))/6+
      2*ε+δ-max (r-min (Real.logb Z 𝒩 C) (Real.logb Z 𝒩 D)) 0)*
    (𝒩 C*D.absNorm)^θ*
    ((1+2*Real.pi)^(4*J)*profileMass Sprofile s.toData s.toData p p J*
      frozenProfile s*frozenProfile s/(𝒩 C*D.absNorm))*volume s.toData*
    (∫u:ℝ,(1+‖u‖)^J*‖columnDensity logAnnulus logAnnulus_compact logAnnulus_smooth u‖)^2

lemma sourceBudget_nonneg (hK:0≤K)(hZ:0≤Z)(hCr:0≤Cr):
    0≤sourceBudget Sprofile s p J Q C D U K Z ε δ θ r Cr M:=by
  have hp:=profileMass_nonneg Sprofile s.toData s.toData p p J
  have hf:=frozenProfile_nonneg s
  have hv :=volume_pos s.toData |>.le
  unfold sourceBudget
  positivity

end OAI.SevenEighths.CenteredMomentFiniteProfileExceptionalPhysical
