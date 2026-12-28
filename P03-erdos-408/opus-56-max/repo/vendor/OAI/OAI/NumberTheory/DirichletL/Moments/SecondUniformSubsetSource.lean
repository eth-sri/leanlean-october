module

public import OAI.NumberTheory.DirichletL.Moments.SecondLiveSourceDescent
public import OAI.NumberTheory.DirichletL.Moments.SourceInputReindex
public import OAI.NumberTheory.DirichletL.Moments.SecondSourceRemainder
public import OAI.NumberTheory.DirichletL.Moments.SecondNonexceptionalLiveSource

public section

namespace OAI

open Filter

namespace SevenEighths.CenteredMomentSecondUniformSubsetSource

open CenteredMomentCommonRadialData CenteredMomentHeckeColumnWindow CenteredMomentSecondWindowBudget

local notation "O" => HeckeFamily.O

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

open CenteredMomentFiniteProfileExceptional CenteredMomentFiniteProfileExceptionalPhysical CenteredMomentLogDyadic MeasureTheory UniqueFactorizationMonoid CenteredMomentAllocatedDetectorAmplitude CenteredMomentCommonExceptionalCost

variable {wlo whi : ℝ}

lemma control_mono (p : Profiles wlo whi)
    {S T } (h : S⊆T) : p.control S≤p.control T := by
  unfold Profiles.control
  exact mul_le_mul (Seminorm.le_def.mp (Finset.sup_mono h) _)
    (Seminorm.le_def.mp (Finset.sup_mono h) _)
    (sourceControl_nonneg _ _) (sourceControl_nonneg _ _)

omit [DecidableEq ι] in
lemma factor_mono {S T : Finset (ℕ×ℕ)} (hST : S⊆T)
    (s : Input ι) (p : Profiles wlo whi) {j k } (hjk : j≤k)
    (Q) {A B : ℝ} (hA : 0≤A) (hAB : A≤B) :
    profileFactor S s p j Q A≤profileFactor T s p k Q B := by
  have hp:=control_mono p hST
  have hpn:=p.control_nonneg S
  have hpn':=p.control_nonneg T
  have hm:=show profileMoment j≤profileMoment k by
      apply integral_mono (columnDensity_moments _ logAnnulus_compact logAnnulus_smooth j)
        (columnDensity_moments _ logAnnulus_compact logAnnulus_smooth k)
      intro x
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) hjk) (norm_nonneg _)
  have hmn:=profileMoment_nonneg j
  have hmn':=profileMoment_nonneg k
  have hπ : (1:ℝ)≤1+2*Real.pi := by linarith [Real.pi_pos]
  have hπpow:=pow_le_pow_right₀ hπ (show 4*j≤4*k from Nat.mul_le_mul_left _ hjk)
  have htpow:=pow_le_pow_right₀ (show 1≤1+‖s.t‖ by simp) (show 2*j≤2*k from Nat.mul_le_mul_left _ hjk)
  have hB : 0≤B := hA.trans hAB
  unfold profileFactor
  change A*(768*6^(normalizedFactors Q).toFinset.card)*(1+2*Real.pi)^(4*j)*
    p.control S^2*(1+‖s.t‖)^(2*j)*slotControl s.toData^2*frozenProfile s^2*profileMoment j^2 ≤ _
  change _ ≤ B*(768*6^(normalizedFactors Q).toFinset.card)*(1+2*Real.pi)^(4*k)*
    p.control T^2*(1+‖s.t‖)^(2*k)*slotControl s.toData^2*frozenProfile s^2*profileMoment k^2
  gcongr
