module

public import OAI.NumberTheory.DirichletL.Energy.PhysicalEntry
public import OAI.NumberTheory.DirichletL.Energy.Reindex
public import OAI.NumberTheory.DirichletL.Moments.FirstMixedAllowance

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyInputParentCapacity
open scoped Classical
open CenteredMomentEnergyBands CenteredMomentCommonRadialData CenteredMomentAmplificationChildInput
variable {ι:Type*} [Fintype ι]

section
variable (Z X:ℝ) (hZ:1<Z) (hX:0<X)
include hZ hX

lemma raw_log_le_length :
    Real.logb Z X≤length Z X :=
  Real.logb_le_logb_of_le hZ hX <| le_max_right _ _

lemma length_eq_max_log :
    length Z X=max 0 (Real.logb Z X) := by
  by_cases hx:1≤X
  · rw [length,max_eq_right hx,max_eq_right <| Real.logb_nonneg hZ hx]
  · have hh :=le_of_not_ge hx
    have hl:Real.logb Z X≤0 := by
      simpa using Real.logb_le_logb_of_le hZ hX hh
    rw [length,max_eq_left hh,Real.logb_one,max_eq_left hl]

end

section
variable (Z X D:ℝ) (hZ:1<Z) (hD:1≤D)
include hZ hD

theorem postmask_length :
    length Z (max 1 X/D)=length Z X-min (Real.logb Z D) (length Z X) := by
  have hp:0<max 1 X:=lt_of_lt_of_le zero_lt_one <| le_max_left _ _
  have hd :=zero_lt_one.trans_le hD
  rw [length_eq_max_log Z _ hZ <| div_pos hp hd,Real.logb_div hp.ne' hd.ne']
  change max 0 (length Z X-Real.logb Z D)=_
  by_cases h:Real.logb Z D≤length Z X
  · simp [*]
  grind

lemma postmask_length_le :
    length Z (max 1 X/D)≤length Z X := by
  rw [postmask_length Z X D hZ hD]
  have hm :=
    le_min (Real.logb_nonneg hZ hD) <| length_nonneg Z X hZ
  linarith

end

variable (s:Input ι)

theorem input_volume_log (Z:ℝ):
    Real.logb Z (volume s)=Real.logb Z s.X₁+Real.logb Z s.X₂+
      ∑i,Real.logb Z (s.P i) := by
  rw [volume,Real.logb_mul (mul_pos s.X₁_pos s.X₂_pos).ne'
    (Finset.prod_pos fun i _=>s.P_pos i).ne',
    Real.logb_mul s.X₁_pos.ne' s.X₂_pos.ne',
    Real.logb_prod _ _ fun i _=>s.P_pos i |>.ne']

variable (Z κ M:ℝ) (hZ:1<Z) (hk:1/6≤κ) (hP:∀i,1≤s.P i)
  (hcap:length Z s.X₁+length Z s.X₂+6*κ*(∑i,Real.logb Z (s.P i))≤M)
include hZ hcap

theorem input_affine_capacity :
    Real.logb Z (volume s)+(6*κ-1)*(∑i,Real.logb Z (s.P i))≤M := by
  rw [input_volume_log]
  have h1:=raw_log_le_length Z s.X₁ hZ s.X₁_pos
  have h2:=raw_log_le_length Z s.X₂ hZ s.X₂_pos
  nlinarith

include hk hP in
theorem original_volume_cap :
    volume s≤Z^M := by
  have hh:=input_affine_capacity s Z κ M hZ hcap
  have hp:0≤(6*κ-1)*(∑i,Real.logb Z (s.P i)):=mul_nonneg (by linarith) <| Finset.sum_nonneg fun i _=>Real.logb_nonneg hZ <| hP i
  exact Real.logb_le_iff_le_rpow hZ (volume_pos s) |>.mp <| by linarith

end OAI.SevenEighths.CenteredMomentEnergyInputParentCapacity

namespace OAI.SevenEighths.CenteredMomentEnergyDeletedChildCapacity
open scoped Classical
open HeckeFamily CenteredMomentAllocatedNaturalSource CenteredMomentAllocatedChildCapacity
open CenteredMomentRetainedProfile CenteredMomentDivisorAllocation CenteredMomentDivisorRaw
open CenteredMomentEnergyBands CenteredMomentEnergyInputParentCapacity
open CenteredMomentFirstSecondCapacityLedger CenteredMomentLiveCapacity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma deletion_norm (F : HeckeIdeals) (hF : ∀I∈F,I≠0) :
    (1:ℝ) ≤ (∏I∈F,I).absNorm := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr
    <| Finset.prod_ne_zero_iff.mpr hF

section
variable (Z U : ℝ) (F : HeckeIdeals)

def postmaskLength : ℝ :=
  length Z <| clippedScale U/𝒩 (∏I∈F,I)

lemma postmaskLength_le (hZ : 1<Z) (hF : ∀I∈F,I≠0) :
    postmaskLength Z U F≤Real.logb Z (clippedScale U) :=
  postmask_length_le Z U _ hZ <| deletion_norm F hF

end

theorem child_survives (χ : Character) (D : HeckeIdeal)
    (a : Allocation D (Finset.univ : Finset (ι⊕Fin 2)))
    (V₁ V₂ : Plain) (pool : ι→HeckeIdeals) (β : ι→HeckeIdeal→ℂ) (P : ι→ℝ)
    (t X₁ X₂ : ℝ) (h₁ : 0<X₁) (h₂ : 0<X₂) (F₁ F₂ : HeckeIdeals) (J : Finset ι)
    (hne : child χ D a V₁ V₂ pool β P t X₁ X₂ h₁ h₂ F₁ F₂ J≠0) :
    1≤rawScale D a X₁ 0*V₁.b ∧ 1≤rawScale D a X₂ 1*V₂.b := by
  have hp:=left_ne_zero_of_mul hne
  exact ⟨profile_polynomial_survives χ V₁ _ (rawScale_pos D a X₁ h₁ 0) t _ 0 0
    <| left_ne_zero_of_mul hp,
    profile_polynomial_survives χ V₂ _ (rawScale_pos D a X₂ h₂ 1) t _ 0 0
      <| right_ne_zero_of_mul hp⟩

section
variable (D : HeckeIdeal) (a : Allocation D (Finset.univ : Finset (ι⊕Fin 2))) (Z X₁ X₂ κ M : ℝ)
  (P : ι→ℝ) (F₁ F₂ : HeckeIdeals) (J : Finset ι)

def deletedExcess : ℝ :=
  excess (liveIndices D a\J) (fun i=>Real.logb Z <| P i)
    (postmaskLength Z (rawScale D a X₁ 0) F₁)
    (postmaskLength Z (rawScale D a X₂ 1) F₂) M κ

lemma deletedExcess_le (hZ : 1<Z) (hκ : 0≤κ) (hP : ∀i,1≤P i)
    (hF₁ : ∀I∈F₁,I≠0) (hF₂ : ∀I∈F₂,I≠0) :
    deletedExcess D a Z X₁ X₂ κ M P F₁ F₂ J≤
      max (plainLogs D a Z X₁ X₂+6*κ*remainingLogs D a Z P-M) 0 := by
  have h₁:=postmaskLength_le Z (rawScale D a X₁ 0) F₁ hZ hF₁
  have h₂:=postmaskLength_le Z (rawScale D a X₂ 1) F₂ hZ hF₂
  have hsum:(∑i∈liveIndices D a\J,Real.logb Z (P i))≤remainingLogs D a Z P :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      fun i _ _=>Real.logb_nonneg hZ <| hP i
  have hh:=mul_le_mul_of_nonneg_left hsum (by positivity : 0≤6*κ)
  unfold deletedExcess excess plainLogs
  gcongr

end

variable (χ : Character) (D : HeckeIdeal) (a : Allocation D (Finset.univ : Finset (ι⊕Fin 2)))
  (V₁ V₂ : Plain) (pool : ι→HeckeIdeals) (β : ι→HeckeIdeal→ℂ) (P : ι→ℝ)

theorem child_excess_from_parent (t Z X₁ X₂ κ A M Mnom Mactual w ell δ θ : ℝ)
    (h₁ : 0<X₁) (h₂ : 0<X₂) (F₁ F₂ : HeckeIdeals) (J : Finset ι)
    (hZ : 1<Z) (hκ : 0≤κ) (hP : ∀i,1≤P i)
    (hF₁ : ∀I∈F₁,I≠0) (hF₂ : ∀I∈F₂,I≠0)
    (hne : child χ D a V₁ V₂ pool β P t X₁ X₂ h₁ h₂ F₁ F₂ J≠0)
    (hparent : A+(6*κ-1)*(∑i,Real.logb Z (P i))≤M)
    (hshift : Real.logb Z (X₁*X₂*∏i,P i)-Mnom≤A-M+6*(w+ell)+δ)
    (hclip : Real.logb Z (max 1 V₁.b*max 1 V₂.b)≤2*θ) :
    deletedExcess D a Z X₁ X₂ κ Mactual P F₁ F₂ J≤
      max (6*(w+ell)+δ+2*θ+Mnom-Mactual) 0 := by
  obtain ⟨hs₁,hs₂⟩:=child_survives χ D a V₁ V₂ pool β P t X₁ X₂ h₁ h₂ F₁ F₂ J hne
  apply deletedExcess_le D a Z X₁ X₂ κ Mactual P F₁ F₂ J hZ hκ hP hF₁ hF₂ |>.trans
  apply excess_le_remaining D a Z X₁ X₂ V₁.b V₂.b κ Mactual hZ h₁ h₂ P
    (fun i=>zero_lt_one.trans_le <| hP i) hs₁ hs₂ |>.trans
  apply max_le_max _ le_rfl
  have hr:=affine_reduction_le_parent D a Z κ hZ hκ P hP
  linarith

theorem child_paid_width (t Z X₁ X₂ κ A M Mnom Mactual w ell δ₁ δ₂ θ : ℝ)
    (h₁ : 0<X₁) (h₂ : 0<X₂) (F₁ F₂ : HeckeIdeals) (J : Finset ι)
    (hZ : 1<Z) (hκ : 0≤κ) (hP : ∀i,1≤P i)
    (hF₁ : ∀I∈F₁,I≠0) (hF₂ : ∀I∈F₂,I≠0)
    (hne : child χ D a V₁ V₂ pool β P t X₁ X₂ h₁ h₂ F₁ F₂ J≠0)
    (hparent : A+(6*κ-1)*(∑i,Real.logb Z (P i))≤M)
    (hshift : Real.logb Z (X₁*X₂*∏i,P i)-Mnom≤A-M+6*(w+ell)+δ₁)
    (hwidth : Mactual-Mnom≤δ₂) (hw : 0≤w) (hell : 0≤ell)
    (hδ₁ : 0≤δ₁) (hδ₂ : 0≤δ₂) (hθ : 0≤θ)
    (hclip : Real.logb Z (max 1 V₁.b*max 1 V₂.b)≤2*θ) :
    Mactual+deletedExcess D a Z X₁ X₂ κ Mactual P F₁ F₂ J/6≤
      Mnom+δ₂+w+ell+δ₁/6+θ/3 := by
  have he:=child_excess_from_parent χ D a V₁ V₂ pool β P t Z X₁ X₂ κ A M Mnom Mactual
    w ell δ₁ θ h₁ h₂ F₁ F₂ J hZ hκ hP hF₁ hF₂ hne hparent hshift hclip
  grind

end OAI.SevenEighths.CenteredMomentEnergyDeletedChildCapacity
