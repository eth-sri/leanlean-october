module

public import OAI.NumberTheory.DirichletL.Moments.SecondBlockSupport
public import OAI.NumberTheory.DirichletL.Moments.SecondActiveDyadic

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSourceLowerSupport
open scoped Classical
open CenteredMomentSourceProfileMass CenteredMomentSourceMass CenteredMomentAddedZeroUniform
open CenteredMomentRectangle

variable {ι:Type*} [Fintype ι]

lemma tuple_norm_product (v:Tuple ι) :
    𝒩 (finiteTupleProduct v)=
      (∏i,𝒩 (v <| Sum.inl i))*
      𝒩 (v <| Sum.inr 0)*𝒩 (v <| Sum.inr 1) := by
  simp only [finiteTupleProduct,map_prod,Nat.cast_prod,map_mul,Nat.cast_mul,Fintype.prod_sum_type,Fin.prod_univ_two]
  ring

variable (R:EisIdeal) (ν:ι→EisIdeal→ℂ) (Wslot:ι→ℝ→ℂ) (P a:ι→ℝ) (W₁ W₂:ℝ→ℂ) (a₁ a₂ X₁ X₂ Y₁ Y₂ T:ℝ)
  (B₁ B₂ s:EisIdeal) (hP:∀i,0<P i) (ha:∀i,0≤a i) (ha₁:0≤a₁) (ha₂:0≤a₂) (hX₁:0<X₁) (hX₂:0<X₂)
  (hY₁:0<Y₁) (hY₂:0<Y₂) (hB₁:B₁≠0) (hB₂:B₂≠0) (hXT:X₁*X₂=T) (hYT:Y₁*Y₂=T)
  (hs:∀i x,Wslot i x≠0→a i≤x) (hs₁:∀x,W₁ x≠0→a₁≤x) (hs₂:∀x,W₂ x≠0→a₂≤x)
include hP ha ha₁ ha₂ hX₁ hX₂ hY₁ hY₂ hB₁ hB₂ hXT hYT hs hs₁ hs₂

theorem profile_product_lower
    (v:Tuple ι) (hv:profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v≠0) :
    (∏i,a i)*a₁*a₂*(T/(𝒩 B₁*Ideal.absNorm B₂))*(∏i,P i)≤
      𝒩 (finiteTupleProduct v) := by
  have hslot:∀i,Wslot i (𝒩 (v <| Sum.inl i)/P i)≠0:=by
    intro i
    exact mul_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hv).1).1).1 i <| Finset.mem_univ _) |>.2
  have hrect :=
    mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hv).1 |>.2
  have hslots:(∏i,a i)*(∏i,P i)≤∏i,𝒩 (v <| Sum.inl i):=by
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀ fun i _=>mul_nonneg (ha i) (hP i).le
    intro i hi
    exact le_div_iff₀ (hP i) |>.mp <| hs i _ <| hslot i
  have hbn (B:EisIdeal) (hB:B≠0):(0:ℝ)<Ideal.absNorm B:=by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hB
  have hplain:a₁*a₂*T≤𝒩 B₁*Ideal.absNorm B₂*
      (𝒩 (v <| Sum.inr 0)*Ideal.absNorm (v <| Sum.inr 1)) := by
    have hbranch (X Y:ℝ) (hX:0<X) (hY:0<Y) (hXY:X*Y=T)
        (hn:W₁ (𝒩 (B₁*v (Sum.inr 0))/X)*
          W₂ (𝒩 (B₂*v (Sum.inr 1))/Y)≠0) :
        a₁*a₂*T≤𝒩 B₁*Ideal.absNorm B₂*
          (𝒩 (v <| Sum.inr 0)*Ideal.absNorm (v <| Sum.inr 1)) := by
      have h1: a₁*X≤𝒩 (B₁*v (Sum.inr 0)):=
        le_div_iff₀ hX |>.mp <| hs₁ _ (mul_ne_zero_iff.mp hn).1
      have hh:=mul_le_mul h1 (le_div_iff₀ hY |>.mp <| hs₂ _ (mul_ne_zero_iff.mp hn).2) (mul_nonneg ha₂ hY.le) <| Nat.cast_nonneg _
      simp only [map_mul,Nat.cast_mul] at hh
      rw [←hXY]
      nlinarith
    unfold idealRectangle at hrect
    by_cases hx:W₁ (𝒩 (B₁*v (Sum.inr 0))/X₁)*
      W₂ (𝒩 (B₂*v (Sum.inr 1))/X₂)=0
    · grind
    · exact hbranch X₁ X₂ hX₁ hX₂ hXT hx
  have hp:=mul_le_mul hslots hplain (mul_nonneg (mul_nonneg ha₁ ha₂) (hXT ▸ mul_pos hX₁ hX₂).le)
    <| Finset.prod_nonneg fun _ _=>Nat.cast_nonneg _
  rw [tuple_norm_product]
  have he:(∏i,a i)*a₁*a₂*(T/(𝒩 B₁*Ideal.absNorm B₂))*(∏i,P i)=
      (∏i,a i)*(∏i,P i)*(a₁*a₂*T)/(𝒩 B₁*Ideal.absNorm B₂):=by ring
  rw [he]
  apply div_le_iff₀ (mul_pos (hbn B₁ hB₁) <| hbn B₂ hB₂) |>.mpr
  convert hp using 1 ; ring

theorem profile_column_lower (S:Finset <| Tuple ι) (I:EisIdeal)
    (hI:finiteColumnCoefficient S (profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s) I≠0) :
    (∏i,a i)*a₁*a₂*(T/(𝒩 B₁*Ideal.absNorm B₂))*(∏i,P i)≤
      𝒩 I := by
  obtain ⟨v,hv,hv0,he⟩:=CenteredMomentSupportedZeroEnergy.finiteColumnCoefficient_witness S
    (profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s) I hI
  simpa only [he] using (profile_product_lower R ν Wslot P a W₁ W₂ a₁ a₂ X₁ X₂ Y₁ Y₂ T B₁ B₂ s
    hP ha ha₁ ha₂ hX₁ hX₂ hY₁ hY₂ hB₁ hB₂ hXT hYT hs hs₁ hs₂ v hv0)

end OAI.SevenEighths.CenteredMomentSourceLowerSupport

namespace OAI.SevenEighths.CenteredMomentSourceDyadicShell
open scoped Classical
open CenteredMomentSectorLocalization

variable (C I:EisIdeal) (hC:C≠0)
include hC

lemma residual_window_bounds (L U:ℝ) (n:ℤ)
    (hL:L≤𝒩 (C*I)) (hU:𝒩 (C*I)≤U)
    (hw:dyadicWeight n 𝒩 I≠0) :
    L/𝒩 C≤dyadicScale n ∧
      dyadicScale n≤4*U/𝒩 C := by
  have hc:(0:ℝ)<Ideal.absNorm C:=by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hC
  have hs:=dyadicWeight_support n hw
  simp only [map_mul,Nat.cast_mul] at hL hU
  constructor
  · apply div_le_iff₀ hc |>.mpr
    exact hL.trans <| by nlinarith [hs.2]
  · apply le_div_iff₀ hc |>.mpr
    nlinarith [hs.1]

lemma raw_window_lower (a H:ℝ) (ha:0<a) (n:ℤ)
    (hL:a*H≤𝒩 (C*I))
    (hw:dyadicWeight n 𝒩 I≠0) :
    H/𝒩 C≤dyadicScale n/a := by
  have hc:(0:ℝ)<Ideal.absNorm C:=by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hC
  have hs:=dyadicWeight_support n hw |>.2.le
  simp only [map_mul,Nat.cast_mul] at hL
  apply div_le_div_iff₀ hc ha |>.mpr
  nlinarith

end OAI.SevenEighths.CenteredMomentSourceDyadicShell

namespace OAI.SevenEighths.CenteredMomentSourceBlockWindows
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve CenteredMomentSecondPhysicalBlock
open CenteredMomentSecondSectorColumns CenteredMomentCanonicalFirst
open CenteredMomentSectorLocalization CenteredMomentSourceDyadicShell
open CenteredMomentHeckeColumnWindow

variable (η:Character) (t:ℝ) (S:EisIdeals) (β:EisIdeal→ℂ) (C D:EisIdeal) (hC:Supported C)
  (hD:Supported D) (U:Finset <| CommonIndex C D) (R:ℝ) (rows:Finset Eis) (W:𝒮ℂ) (K:ℝ)
  (n:Fin 4→ℤ) (a H:ℝ) (ha:0<a) (hlower:∀I:EisIdeal,β I≠0→a*H≤𝒩 I)
  (hne:physicalBlock η t S β C D hC hD U R rows W K n≠0)
include hne

theorem physicalBlock_column_witnesses :
    ∃I:sectorPool C hC.1 S,∃J:sectorPool D hD.1 S,
      β (C*I)≠0 ∧ β (D*J)≠0 ∧
      dyadicWeight (n 2) 𝒩 (I:EisIdeal)≠0 ∧
      dyadicWeight (n 3) 𝒩 (J:EisIdeal)≠0 := by
  unfold physicalBlock at hne
  obtain ⟨z,hzr,hz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne
  split_ifs at hz with hpart
  · obtain ⟨I,hI,hIs⟩:=Finset.exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨J,hJ,hterm⟩:=Finset.exists_ne_zero_of_sum_ne_zero hIs
    have hcoeff :=
      mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hterm).1 |>.2
    have hr:β (D*J)≠0:=fun hh => hcoeff <| by simp [*]
    have hw: (_:ℝ)≠0:=Complex.ofReal_ne_zero.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hterm).2).2
    exact ⟨I,J,mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hcoeff).1 |>.1,hr,mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hw).1 |>.2,mul_ne_zero_iff.mp hw |>.2⟩
  · exact False.elim <| hz rfl

include ha hlower in
theorem physicalBlock_scale_lower :
    H/𝒩 C≤dyadicScale (n 2)/a ∧
      H/𝒩 D≤dyadicScale (n 3)/a := by
  obtain ⟨I,J,hI,hJ,hwi,hwj⟩:=physicalBlock_column_witnesses η t S β C D hC hD U R rows W K n hne
  exact ⟨raw_window_lower C I hC.1 a H ha (n 2) (hlower _ hI) hwi,
    raw_window_lower D J hD.1 a H ha (n 3) (hlower _ hJ) hwj⟩

end OAI.SevenEighths.CenteredMomentSourceBlockWindows
