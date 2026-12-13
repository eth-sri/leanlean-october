module

public import OAI.NumberTheory.DirichletL.Descent.FirstCommonColumns
public import OAI.NumberTheory.DirichletL.Descent.FirstProfileUniform

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

section
open scoped Classical SchwartzMap
open ActualEisensteinCubic FirstPassCubeLabels FirstCauchyArithmetic RayFourExpansion
open JointLogSeparation FourierBridge MeasureTheory
variable {ι : Type*} [DecidableEq ι]
  (p : ι → Eis) [MaximalSpans p]
  (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ ⟮p i⟯)

variable (F : Finset ι)

section
variable (selector : Finset ι → ℂ) (C₁ C₂ : Finset ι → ℂ)

def firstBlockedPhysicalRows (W₁ W₂ : ℝ → ℂ) (Φ : 𝒮ℂ)
    (A₁ A₂ C R K : ℝ) (d h : Eis) : ℂ :=
  ∑ j ∈ firstCommonIndices F, selector j.2.1 * firstCommonWeight p hg C₁ C₂ h j *
    firstNormProfile W₁ W₂ Φ (fun _ _ => 1) K (firstCommonNorms p A₁ A₂ C R d h j)

def firstBlockedSeparatedRow (ω₁ ω₂ : ℝ → ℂ) (A₁ A₂ C R : ℝ)
    (d h : Eis) (s : Fin 9 → ℝ) (z : Frequency × (Fin 9 → ℝ)) : ℂ :=
  let H := profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2
  ∑ r : RayCharacter × RayCharacter, crossCoeff r.1 r.2 *
    ∑ D ∈ F.powerset, selector D * supportMobius (spans p) D *
      rowCoprimeMask (spans p) D h *
      firstOuterPhase H (firstCommonOuterLog p A₁ A₂ C R d h D s) *
      star (firstCommonColumn p hg F D C₁ true r.1 ω₁ (s 7) (H 7) h) *
      firstCommonColumn p hg F D C₂ false r.2 ω₂ (s 8) (H 8) h

end

variable (selector C₁ C₂ : Finset ι → ℂ)

theorem first_block_modes_eq_columns
    (ω₁ ω₂ : ℝ → ℂ) (A₁ A₂ C R : ℝ) (d h : Eis) (s : Fin 9 → ℝ)
    (z : Frequency × (Fin 9 → ℝ)) :
    (∑ j ∈ firstCommonIndices F,selector j.2.1 * firstCommonWeight p hg C₁ C₂ h j *
      (ω₁ (primeProductNorm p j.2.2.1/s 7)*ω₂ (primeProductNorm p j.2.2.2/s 8)) *
      pureProfileMode firstLeftSlope firstRightSlope firstKernelSlope
        (firstRelativeLog (firstCommonNorms p A₁ A₂ C R d h j) s) z.1 z.2) =
    firstBlockedSeparatedRow p hg F selector C₁ C₂ ω₁ ω₂ A₁ A₂ C R d h s z := by
  simp only [firstCommonIndices,Finset.sum_product,Finset.sum_sigma,
    firstCommonWeight,firstBlockedSeparatedRow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro D hD
  let H := profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2
  calc
    _ = crossCoeff r.1 r.2 *
        (selector D * supportMobius (spans p) D * rowCoprimeMask (spans p) D h *
          firstOuterPhase H (firstCommonOuterLog p A₁ A₂ C R d h D s)) *
        (∑ U ∈ (F\D).powerset, ∑ V ∈ (F\D).powerset,
          firstCommonCoefficient p hg C₁ C₂ r D U V h *
            (ω₁ (primeProductNorm p U/s 7)*ω₂ (primeProductNorm p V/s 8)) *
            logPhase (H 7) (Real.log <| primeProductNorm p U/s 7) *
            logPhase (H 8) (Real.log <| primeProductNorm p V/s 8)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro U hU
      apply Finset.sum_congr rfl
      intro V hV
      rw [first_common_source_mode]
      ring
    _ = _ := by
      rw [firstCommonColumn_pair]
      ring

theorem first_block_normalized_density (W₁ W₂ ω₁ ω₂ : ℝ → ℂ) (Φ : 𝒮ℂ)
    (A₁ A₂ C R K : ℝ) (d h : Eis) (s : Fin 9 → ℝ)
    (density : Frequency × (Fin 9 → ℝ) → ℂ) (hDensity : Integrable density)
    (normalization : ℂ)
    (he : ∀ j ∈ firstCommonIndices F,
      selector j.2.1 * firstCommonWeight p hg C₁ C₂ h j ≠ 0 →
      normalization * firstNormProfile W₁ W₂ Φ (fun _ _ => 1) K
        (firstCommonNorms p A₁ A₂ C R d h j) =
      (firstRootScale s:ℂ)⁻¹ *
        (ω₁ (primeProductNorm p j.2.2.1/s 7)*ω₂ (primeProductNorm p j.2.2.2/s 8)) *
        ∫ z : Frequency × (Fin 9 → ℝ),density z *
          pureProfileMode firstLeftSlope firstRightSlope firstKernelSlope
            (firstRelativeLog (firstCommonNorms p A₁ A₂ C R d h j) s) z.1 z.2) :
    normalization * firstBlockedPhysicalRows p hg F selector C₁ C₂ W₁ W₂ Φ A₁ A₂ C R K d h =
    (firstRootScale s:ℂ)⁻¹ * ∫ z : Frequency × (Fin 9 → ℝ),density z *
      firstBlockedSeparatedRow p hg F selector C₁ C₂ ω₁ ω₂ A₁ A₂ C R d h s z := by
  simp_rw [← first_block_modes_eq_columns]
  rw [← density_finite_sum _ density hDensity]
  simp only [firstBlockedPhysicalRows,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hz : selector j.2.1 * firstCommonWeight p hg C₁ C₂ h j = 0
  · simp only [hz,zero_mul,mul_zero]
  grind

end

section
open scoped Classical SchwartzMap
open JointLogSeparation MeasureTheory

theorem first_fresh_physical_profile
    (W₁ W₂ ω₁ ω₂ : ℝ → ℂ) (Φ : 𝒮ℂ) (V : Fin 9 → ℝ → ℂ)
    (s q : Fin 9 → ℝ) (hspos : ∀ i, 0 < s i) (hq : ∀ i, 0 < q i) (K : ℝ)
    (density : Frequency × (Fin 9 → ℝ) → ℂ) (normalization : ℂ)
    (he : ∀ y : Fin 9 → ℝ, normalization * firstPoissonProfile W₁ W₂ Φ V
        (K*s 6/(s 3*s 4*s 5^2*s 7*s 8)) y =
      ∫ z : Frequency × (Fin 9 → ℝ),density z *
        pureProfileMode firstLeftSlope firstRightSlope firstKernelSlope y z.1 z.2)
    (hω₁ : W₁ (q 0*q 2*q 5*q 7/(s 0*s 2*s 5*s 7)) ≠ 0 → ω₁ (q 7/s 7) = 1)
    (hω₂ : W₂ (q 1*q 2*q 5*q 8/(s 1*s 2*s 5*s 8)) ≠ 0 → ω₂ (q 8/s 8) = 1)
    (hcut : ω₁ (q 7/s 7) ≠ 0 → ω₂ (q 8/s 8) ≠ 0 → ∀ i, V i (firstRelativeLog q s i) = 1) :
    normalization * firstNormProfile (fun x => W₁ <| x/(s 0*s 2*s 5*s 7))
      (fun x => W₂ <| x/(s 1*s 2*s 5*s 8)) Φ (fun _ _ => 1) K q =
    (firstRootScale s:ℂ)⁻¹*(ω₁ (q 7/s 7)*ω₂ (q 8/s 8))*
      ∫ z : Frequency × (Fin 9 → ℝ),density z *
        pureProfileMode firstLeftSlope firstRightSlope firstKernelSlope (firstRelativeLog q s) z.1 z.2 := by
  by_cases hw₁ : ω₁ (q 7/s 7) = 0
  · simp only [firstNormProfile,show W₁ (q 0*q 2*q 5*q 7/(s 0*s 2*s 5*s 7)) = 0 by
        by_contra hn
        have := hω₁ hn
        simp only [hw₁,zero_ne_one] at this,hw₁,mul_zero,zero_mul,zero_div]
  by_cases hw₂ : ω₂ (q 8/s 8) = 0
  · simp only [firstNormProfile,show W₂ (q 1*q 2*q 5*q 8/(s 1*s 2*s 5*s 8)) = 0 by
        by_contra hn
        have := hω₂ hn
        simp only [hw₂,zero_ne_one] at this,hw₂,mul_zero,zero_mul,zero_div]
  have hcut' := hcut hw₁ hw₂
  have hnom := firstNormProfile_nominal W₁ W₂ Φ (fun _ _ => 1) s q hspos hq K
  have hfull : normalization * firstNormProfile W₁ W₂ Φ (fun _ _ => 1)
      (K*s 6/(s 3*s 4*s 5^2*s 7*s 8)) (fun i => q i/s i) =
      ∫ z : Frequency × (Fin 9 → ℝ), density z *
        pureProfileMode firstLeftSlope firstRightSlope firstKernelSlope (firstRelativeLog q s) z.1 z.2 := by
    have hp := firstPoissonProfile_log W₁ W₂ Φ V
      (K*s 6/(s 3*s 4*s 5^2*s 7*s 8)) (fun i => q i/s i)
      fun i => div_pos (hq i) <| hspos i
    have hc : firstPoissonProfile W₁ W₂ Φ V
        (K*s 6/(s 3*s 4*s 5^2*s 7*s 8)) (firstRelativeLog q s) =
        firstNormProfile W₁ W₂ Φ (fun _ _ => 1)
          (K*s 6/(s 3*s 4*s 5^2*s 7*s 8)) (fun i => q i/s i) := by
      unfold firstRelativeLog
      rw [hp]
      simp only [firstRelativeLog] at hcut'
      simp only [firstNormProfile,hcut',Finset.prod_const_one]
    rw [← hc]
    exact he <| firstRelativeLog q s
  have hm : firstNormProfile (fun x => W₁ <| x/(s 0*s 2*s 5*s 7))
      (fun x => W₂ <| x/(s 1*s 2*s 5*s 8)) Φ (fun _ _ => 1) K q =
      ω₁ (q 7/s 7)*ω₂ (q 8/s 8) *
      firstNormProfile (fun x => W₁ <| x/(s 0*s 2*s 5*s 7))
        (fun x => W₂ <| x/(s 1*s 2*s 5*s 8)) Φ (fun _ _ => 1) K q := by
    by_cases h1 : W₁ (q 0*q 2*q 5*q 7/(s 0*s 2*s 5*s 7)) = 0
    · simp only [firstNormProfile,h1,mul_zero,zero_mul,zero_div]
    by_cases h2 : W₂ (q 1*q 2*q 5*q 8/(s 1*s 2*s 5*s 8)) = 0
    · simp only [firstNormProfile,h2,mul_zero,zero_mul,zero_div]
    simp only [hω₁ h1,hω₂ h2,one_mul]
  grind

theorem first_balanced_density_integrable (g : Fin 9 → 𝒮ℂ) (g₁ g₂ b₃ : 𝒮ℂ)
    (ρ : Fin 9 → ℝ) (c₁ c₂ θ₁ θ₂ L : ℝ) :
    Integrable <| InverseMomentFirstProfileUniform.density g g₁ g₂ b₃ ρ c₁ c₂ θ₁ θ₂ L := full_density_integrable _ _ _ _ |>.const_mul _

open FirstPassCubeLabels
variable {ι : Type*} [DecidableEq ι]
  (p : ι → Eis) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ ⟮p i⟯)

include hp in
omit [DecidableEq ι] [∀ (i : ι), ⟮p i⟯.IsMaximal] in
theorem firstCommonNorms_pos (A₁ A₂ C R : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hC : 0 < C) (hR : 0 < R) (d h : Eis) (hd : d ≠ 0) (hh : h ≠ 0)
    (j : FirstCommonIndex ι) : ∀ i,0 < firstCommonNorms p A₁ A₂ C R d h j i := by
  intro i
  fin_cases i <;> simp only [firstCommonNorms]
  · exact hA₁
  · exact hA₂
  · exact hC
  · exact sq_pos_of_pos <| norm_pos_iff.mpr <| ConcreteTraceCRT.eisEmbedding_ne_zero hd
  · exact hR
  · exact primeProductNorm_pos p hp _
  · exact sq_pos_of_pos <| norm_pos_iff.mpr <| ConcreteTraceCRT.eisEmbedding_ne_zero hh
  · exact primeProductNorm_pos p hp _
  · exact primeProductNorm_pos p hp _

include hp in

theorem actual_first_balanced_block (F : Finset ι) (selector C₁ C₂ : Finset ι → ℂ) (W₁ W₂ ω₁ ω₂ : ℝ → ℂ) (Φ : 𝒮ℂ)
    (V : Fin 9 → ℝ → ℂ) (A₁ A₂ C R K L : ℝ)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hC : 0 < C) (hR : 0 < R)
    (d h : Eis) (hd : d ≠ 0) (hh : h ≠ 0) (s : Fin 9 → ℝ) (hs : ∀ i,0 < s i)
    (density : Frequency × (Fin 9 → ℝ) → ℂ) (hDensity : Integrable density)
    (hsep : ∀ y : Fin 9 → ℝ,
      (Real.exp <| -(9/2:ℝ)*L:ℂ)*firstPoissonProfile W₁ W₂ Φ V
        (K*s 6/(s 3*s 4*s 5^2*s 7*s 8)) y =
      ∫ z : Frequency × (Fin 9 → ℝ),density z *
        pureProfileMode firstLeftSlope firstRightSlope firstKernelSlope y z.1 z.2)
    (hω₁ : ∀ j ∈ firstCommonIndices F,
      selector j.2.1*firstCommonWeight p hg C₁ C₂ h j ≠ 0 →
      W₁ (A₁*C*primeProductNorm p j.2.1*primeProductNorm p j.2.2.1/(s 0*s 2*s 5*s 7)) ≠ 0 →
      ω₁ (primeProductNorm p j.2.2.1/s 7) = 1)
    (hω₂ : ∀ j ∈ firstCommonIndices F,
      selector j.2.1*firstCommonWeight p hg C₁ C₂ h j ≠ 0 →
      W₂ (A₂*C*primeProductNorm p j.2.1*primeProductNorm p j.2.2.2/(s 1*s 2*s 5*s 8)) ≠ 0 →
      ω₂ (primeProductNorm p j.2.2.2/s 8) = 1)
    (hcut : ∀ j ∈ firstCommonIndices F,
      selector j.2.1*firstCommonWeight p hg C₁ C₂ h j ≠ 0 →
      ω₁ (primeProductNorm p j.2.2.1/s 7) ≠ 0 → ω₂ (primeProductNorm p j.2.2.2/s 8) ≠ 0 →
      ∀ i,V i (firstRelativeLog (firstCommonNorms p A₁ A₂ C R d h j) s i) = 1) :
    (Real.exp <| -(9/2:ℝ)*L:ℂ)*firstBlockedPhysicalRows p hg F selector C₁ C₂
      (fun x => W₁ <| x/(s 0*s 2*s 5*s 7)) (fun x => W₂ <| x/(s 1*s 2*s 5*s 8))
      Φ A₁ A₂ C R K d h =
    (firstRootScale s:ℂ)⁻¹*∫ z : Frequency × (Fin 9 → ℝ),density z*
      firstBlockedSeparatedRow p hg F selector C₁ C₂ ω₁ ω₂ A₁ A₂ C R d h s z := by
  apply first_block_normalized_density p hg F selector C₁ C₂ _ _ ω₁ ω₂ Φ A₁ A₂ C R K d h s density hDensity
  intro j hj hn
  exact first_fresh_physical_profile W₁ W₂ ω₁ ω₂ Φ V s
    (firstCommonNorms p A₁ A₂ C R d h j) hs
    (firstCommonNorms_pos p hp A₁ A₂ C R hA₁ hA₂ hC hR d h hd hh j) K density
    (Real.exp <| -(9/2:ℝ)*L:ℂ) hsep
    (hω₁ j hj hn)
    (hω₂ j hj hn)
    <| hcut j hj hn

end

section
open scoped Classical
open ActualEisensteinCubic FirstCauchyArithmetic RayFourExpansion
variable {ι : Type*} [DecidableEq ι]
  (p : ι → Eis) [MaximalSpans p]
  (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ ⟮p i⟯)

def firstBlockOuterWeight (selector : Finset ι → ℂ)
    (r : RayCharacter × RayCharacter) (D : Finset ι) (h : Eis) : ℂ :=
  crossCoeff r.1 r.2 * selector D * supportMobius (spans p) D *
    rowCoprimeMask (spans p) D h

def firstBlockEnergy (F : Finset ι) (selector : Finset ι → ℂ)
    (C : Finset ι → ℂ) (negative : Bool) (ω : ℝ → ℂ) (X t : ℝ) (h : Eis) : ℝ :=
  ∑ r : RayCharacter × RayCharacter, ∑ D ∈ F.powerset,
    ‖firstBlockOuterWeight p selector r D h‖ *
      ‖firstCommonColumn p hg F D C negative (if negative then r.1 else r.2) ω X t h‖^2

theorem firstBlockEnergy_nonneg (F : Finset ι) (selector C : Finset ι → ℂ) (negative : Bool) (ω : ℝ → ℂ) (X t : ℝ) (h : Eis) :
    0 ≤ firstBlockEnergy p hg F selector C negative ω X t h := by
  unfold firstBlockEnergy
  positivity

end
open scoped Classical
open RayFourExpansion JointLogSeparation
variable {ι κ : Type*} [DecidableEq ι]
  (p : ι → Eis) [MaximalSpans p]
  (hg : ∀ i,ConcretePrimeRowBridge.goodLambda ∉ ⟮p i⟯)

section
variable (source : Finset κ) (F : Finset ι)

def firstFamilySeparatedRow (selector C₁ C₂ : κ → Finset ι → ℂ) (w : κ → ℂ)
    (ω₁ ω₂ : ℝ → ℂ) (A₁ A₂ C R : κ → ℝ) (d h : κ → Eis)
    (s : Fin 9 → ℝ) (z : Frequency × (Fin 9 → ℝ)) : ℂ :=
  ∑ x∈source,w x*firstBlockedSeparatedRow p hg F (selector x) (C₁ x) (C₂ x)
    ω₁ ω₂ (A₁ x) (A₂ x) (C x) (R x) (d x) (h x) s z

def firstFamilyEnergy (selector C : κ → Finset ι → ℂ) (w : κ → ℂ)
    (negative : Bool) (ω : ℝ → ℂ) (X t : ℝ) (h : κ → Eis) : ℝ :=
  ∑ x∈source,‖w x‖*firstBlockEnergy p hg F (selector x) (C x) negative ω X t (h x)

theorem first_family_cauchy (selector C₁ C₂ : κ → Finset ι → ℂ) (w : κ → ℂ)
    (ω₁ ω₂ : ℝ → ℂ) (A₁ A₂ C R : κ → ℝ) (d h : κ → Eis)
    (s : Fin 9 → ℝ) (z : Frequency × (Fin 9 → ℝ)) :
    let H := profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2
    ‖firstFamilySeparatedRow p hg source F selector C₁ C₂ w ω₁ ω₂ A₁ A₂ C R d h s z‖ ≤
      Real.sqrt (firstFamilyEnergy p hg source F selector C₁ w true ω₁ (s 7) (H 7) h)*
      Real.sqrt (firstFamilyEnergy p hg source F selector C₂ w false ω₂ (s 8) (H 8) h) := by
  dsimp only
  let H := profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2
  let weight (j : κ × (RayCharacter × RayCharacter) × Finset ι) : ℂ :=
    w j.1*firstBlockOuterWeight p (selector j.1) j.2.1 j.2.2 (h j.1)*
      firstOuterPhase H (firstCommonOuterLog p (A₁ j.1) (A₂ j.1) (C j.1) (R j.1)
        (d j.1) (h j.1) j.2.2 s)
  have hn (j : κ × (RayCharacter × RayCharacter) × Finset ι) :
      ‖weight j‖ = ‖w j.1‖*‖firstBlockOuterWeight p (selector j.1) j.2.1 j.2.2 <| h j.1‖ := by
    simp only [weight,norm_mul,firstOuterPhase_norm,mul_one]
  have hc := DescentWeightedCauchy.weighted_cauchy
    (source ×ˢ ((Finset.univ : Finset (RayCharacter × RayCharacter)) ×ˢ F.powerset)) weight
    (fun j => firstCommonColumn p hg F j.2.2 (C₂ j.1) false j.2.1.2 ω₂ (s 8) (H 8) <| h j.1)
    fun j => firstCommonColumn p hg F j.2.2 (C₁ j.1) true j.2.1.1 ω₁ (s 7) (H 7) <| h j.1
  simp only [hn,Finset.sum_product] at hc
  have he : (∑ x∈source,∑ r : RayCharacter × RayCharacter,∑ D∈F.powerset,
      weight (x,r,D)*firstCommonColumn p hg F D (C₂ x) false r.2 ω₂ (s 8) (H 8) (h x)*
        star (firstCommonColumn p hg F D (C₁ x) true r.1 ω₁ (s 7) (H 7) <| h x)) =
      firstFamilySeparatedRow p hg source F selector C₁ C₂ w ω₁ ω₂ A₁ A₂ C R d h s z := by
    simp only [firstFamilySeparatedRow,firstBlockedSeparatedRow,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro D hD
    dsimp only [weight,firstBlockOuterWeight,H]
    ring
  rw [he] at hc
  have hleft : (∑ x∈source,∑ r : RayCharacter × RayCharacter,∑ D∈F.powerset,
      ‖w x‖*‖firstBlockOuterWeight p (selector x) r D <| h x‖*
        ‖firstCommonColumn p hg F D (C₁ x) true r.1 ω₁ (s 7) (H 7) <| h x‖^2) =
      firstFamilyEnergy p hg source F selector C₁ w true ω₁ (s 7) (H 7) h := by
    simp only [firstFamilyEnergy,firstBlockEnergy,Finset.mul_sum,mul_assoc,ite_true]
  have hright : (∑ x∈source,∑ r : RayCharacter × RayCharacter,∑ D∈F.powerset,
      ‖w x‖*‖firstBlockOuterWeight p (selector x) r D <| h x‖*
        ‖firstCommonColumn p hg F D (C₂ x) false r.2 ω₂ (s 8) (H 8) <| h x‖^2) =
      firstFamilyEnergy p hg source F selector C₂ w false ω₂ (s 8) (H 8) h := by
    simp only [firstFamilyEnergy,firstBlockEnergy,Finset.mul_sum,mul_assoc,Bool.false_eq_true,ite_false]
  rw [hleft,hright] at hc
  exact hc.trans_eq <| mul_comm _ _

end
open scoped SchwartzMap
open FirstPassCubeLabels MeasureTheory

theorem integrable_first_block_density (F : Finset ι) (selector C₁ C₂ : Finset ι → ℂ)
    (ω₁ ω₂ : ℝ → ℂ) (A₁ A₂ C R : ℝ) (d h : Eis) (s : Fin 9 → ℝ)
    (density : Frequency × (Fin 9 → ℝ) → ℂ) (hDensity : Integrable density) :
    Integrable fun z : Frequency × (Fin 9 → ℝ) => density z*
      firstBlockedSeparatedRow p hg F selector C₁ C₂ ω₁ ω₂ A₁ A₂ C R d h s z := by
  let coef (j : FirstCommonIndex ι) :=
    selector j.2.1*firstCommonWeight p hg C₁ C₂ h j*
      (ω₁ (primeProductNorm p j.2.2.1/s 7)*ω₂ (primeProductNorm p j.2.2.2/s 8))
  have he : (fun z : Frequency × (Fin 9 → ℝ) => density z*
      firstBlockedSeparatedRow p hg F selector C₁ C₂ ω₁ ω₂ A₁ A₂ C R d h s z) =
      fun z => ∑ j∈firstCommonIndices F,coef j*(density z*
        pureProfileMode firstLeftSlope firstRightSlope firstKernelSlope
          (firstRelativeLog (firstCommonNorms p A₁ A₂ C R d h j) s) z.1 z.2) := by
    funext z
    rw [←first_block_modes_eq_columns]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only [coef]
    ring
  rw [he]
  exact integrable_finsetSum _ fun j hj => integrable_density_mode density hDensity
    firstLeftSlope firstRightSlope firstKernelSlope
    (firstRelativeLog (firstCommonNorms p A₁ A₂ C R d h j) s) |>.const_mul <| coef j

section
variable (source : Finset κ) (F : Finset ι) (selector C₁ C₂ : κ → Finset ι → ℂ) (w : κ → ℂ)
  (ω₁ ω₂ : ℝ → ℂ) (W₁ W₂ : ℝ → ℂ) (Φ : 𝒮ℂ) (A₁ A₂ C R : κ → ℝ) (K : ℝ) (d h : κ → Eis)
  (s : Fin 9 → ℝ)

theorem first_family_density_sum
    (density : Frequency × (Fin 9 → ℝ) → ℂ) (hDensity : Integrable density) :
    (∑ x∈source,w x*∫ z : Frequency × (Fin 9 → ℝ),density z*
      firstBlockedSeparatedRow p hg F (selector x) (C₁ x) (C₂ x) ω₁ ω₂
        (A₁ x) (A₂ x) (C x) (R x) (d x) (h x) s z) =
    ∫ z : Frequency × (Fin 9 → ℝ),density z*
      firstFamilySeparatedRow p hg source F selector C₁ C₂ w ω₁ ω₂ A₁ A₂ C R d h s z := by
  simp only [←integral_const_mul]
  rw [←integral_finsetSum source fun x hx =>
    integrable_first_block_density p hg F (selector x) (C₁ x) (C₂ x) ω₁ ω₂
      (A₁ x) (A₂ x) (C x) (R x) (d x) (h x) s density hDensity |>.const_mul <| w x]
  apply integral_congr_ae
  filter_upwards with z
  simp only [firstFamilySeparatedRow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  ring

def firstFamilyPhysicalRows : ℂ :=
  ∑ x∈source,w x*firstBlockedPhysicalRows p hg F (selector x) (C₁ x) (C₂ x)
    (fun y => W₁ <| y/(s 0*s 2*s 5*s 7)) (fun y => W₂ <| y/(s 1*s 2*s 5*s 8))
    Φ (A₁ x) (A₂ x) (C x) (R x) K (d x) (h x)

end

theorem actual_first_balanced_family (hp : ∀ i,p i ≠ 0)
    (source : Finset κ) (F : Finset ι) (selector C₁ C₂ : κ → Finset ι → ℂ) (w : κ → ℂ)
    (W₁ W₂ ω₁ ω₂ : ℝ → ℂ) (Φ : 𝒮ℂ) (V : Fin 9 → ℝ → ℂ)
    (A₁ A₂ C R : κ → ℝ) (K L : ℝ) (d h : κ → Eis) (s : Fin 9 → ℝ)
    (hpos : ∀ x∈source,0 < A₁ x ∧ 0 < A₂ x ∧ 0 < C x ∧ 0 < R x ∧ d x ≠ 0 ∧ h x ≠ 0)
    (hs : ∀ i,0 < s i) (density : Frequency × (Fin 9 → ℝ) → ℂ) (hDensity : Integrable density)
    (hsep : ∀ y : Fin 9 → ℝ,
      (Real.exp <| -(9/2:ℝ)*L:ℂ)*firstPoissonProfile W₁ W₂ Φ V
        (K*s 6/(s 3*s 4*s 5^2*s 7*s 8)) y =
      ∫ z : Frequency × (Fin 9 → ℝ),density z*
        pureProfileMode firstLeftSlope firstRightSlope firstKernelSlope y z.1 z.2)
    (hω₁ : ∀ x∈source,∀ j∈firstCommonIndices F,
      selector x j.2.1*firstCommonWeight p hg (C₁ x) (C₂ x) (h x) j ≠ 0 →
      W₁ (A₁ x*C x*primeProductNorm p j.2.1*primeProductNorm p j.2.2.1/(s 0*s 2*s 5*s 7)) ≠ 0 →
      ω₁ (primeProductNorm p j.2.2.1/s 7) = 1)
    (hω₂ : ∀ x∈source,∀ j∈firstCommonIndices F,
      selector x j.2.1*firstCommonWeight p hg (C₁ x) (C₂ x) (h x) j ≠ 0 →
      W₂ (A₂ x*C x*primeProductNorm p j.2.1*primeProductNorm p j.2.2.2/(s 1*s 2*s 5*s 8)) ≠ 0 →
      ω₂ (primeProductNorm p j.2.2.2/s 8) = 1)
    (hcut : ∀ x∈source,∀ j∈firstCommonIndices F,
      selector x j.2.1*firstCommonWeight p hg (C₁ x) (C₂ x) (h x) j ≠ 0 →
      ω₁ (primeProductNorm p j.2.2.1/s 7) ≠ 0 → ω₂ (primeProductNorm p j.2.2.2/s 8) ≠ 0 →
      ∀ i,V i (firstRelativeLog (firstCommonNorms p (A₁ x) (A₂ x) (C x) (R x) (d x) (h x) j) s i) = 1) :
    (Real.exp <| -(9/2:ℝ)*L:ℂ)*firstFamilyPhysicalRows p hg source F selector C₁ C₂ w
      W₁ W₂ Φ A₁ A₂ C R K d h s =
    (firstRootScale s:ℂ)⁻¹*∫ z : Frequency × (Fin 9 → ℝ),density z*
      firstFamilySeparatedRow p hg source F selector C₁ C₂ w ω₁ ω₂ A₁ A₂ C R d h s z := by
  have hb (x : κ) (hx : x∈source) := actual_first_balanced_block p hp hg F (selector x) (C₁ x) (C₂ x)
    W₁ W₂ ω₁ ω₂ Φ V (A₁ x) (A₂ x) (C x) (R x) K L
    (hpos x hx).1 (hpos x hx).2.1 (hpos x hx).2.2.1 (hpos x hx).2.2.2.1
    (d x) (h x) (hpos x hx).2.2.2.2.1 (hpos x hx).2.2.2.2.2 s hs density hDensity hsep
    (hω₁ x hx) (hω₂ x hx) <| hcut x hx
  rw [←first_family_density_sum p hg source F selector C₁ C₂ w ω₁ ω₂ A₁ A₂ C R d h s density hDensity]
  simp only [firstFamilyPhysicalRows,Finset.mul_sum]
  apply Finset.sum_congr rfl
  grind

end OAI.SevenEighths.InverseMoment
