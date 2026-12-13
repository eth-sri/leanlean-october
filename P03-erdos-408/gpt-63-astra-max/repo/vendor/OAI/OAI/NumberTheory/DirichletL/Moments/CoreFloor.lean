module

public import OAI.NumberTheory.DirichletL.Moments.SourceProfileMassUniform
public import OAI.NumberTheory.DirichletL.Moments.SourceInputFirstSectorTailAggregate
public import OAI.NumberTheory.DirichletL.Moments.UniformDivisorShell

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentAbsoluteEnergy
open scoped Classical SchwartzMap ContDiff
open ActualEisensteinCubic HeckeFamily CenteredMomentHeckeExpansion ConcreteTraceCRT
open EisensteinSchwartzPoisson QuadraticInitialBound

theorem rowWeight_norm_le_one_all (η : Character) (m A z : Eis) (t : ℝ)
    (I : EisIdeal) : ‖rowWeight η m A z t I‖ ≤ 1 := by
  by_cases hI : I=0
  · subst I
    norm_num
  · apply CenteredMomentFirstTailAggregate.rowWeight_norm_le_one <;> assumption

section
variable (Φ : 𝒮ℂ) (K : ℝ) (hK : 0<K)
include hK

theorem radial_norm_summable :
    Summable fun z : Eis => ‖Φ <| ‖eisEmbedding z‖^2/K‖ := by
  simpa using actual_eisenstein_summable_norm <| scaledRadialTest Φ K hK

theorem radial_weight_lattice_bound_all :
    (∑' z : Eis, ‖Φ <| ‖eisEmbedding z‖^2/K‖) ≤ diagonalControl Φ*max 1 K := by
  by_cases hlarge : 1≤K
  · simpa only [max_eq_right hlarge] using radial_weight_lattice_bound Φ K hlarge
  have hsmall := not_le.mp hlarge |>.le
  let B := 4*(Finset.Iic (2,0)).sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ
  have hB : 0≤B := by dsimp [B]; positivity
  have hp (z : Eis) : ‖Φ <| ‖eisEmbedding z‖^2/K‖ ≤
      B*((1+1*‖eisEmbedding z‖^2)^2)⁻¹ := by
    have hh := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (2,0)) (k := 2) (n := 0) le_rfl le_rfl Φ <| ‖eisEmbedding z‖^2/K
    simp only [norm_iteratedFDeriv_zero,Real.norm_of_nonneg <| div_nonneg (sq_nonneg _) hK.le] at hh
    norm_num only [show (2:ℝ)^2=4 by norm_num] at hh
    change (1+‖eisEmbedding z‖^2/K)^2*‖Φ <| ‖eisEmbedding z‖^2/K‖≤B at hh
    have hq' : ‖eisEmbedding z‖^2≤‖eisEmbedding z‖^2/K := by
      apply le_div_iff₀ hK |>.mpr
      exact mul_le_of_le_one_right (sq_nonneg _) hsmall
    have hden : (1+1*‖eisEmbedding z‖^2)^2≤(1+‖eisEmbedding z‖^2/K)^2 := by
      simp only [one_mul]
      gcongr
    rw [← div_eq_mul_inv]
    apply le_div_iff₀ (by positivity) |>.mpr
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hden (norm_nonneg _) |>.trans hh
  have hb := radial_norm_summable Φ K hK |>.tsum_le_tsum hp
    <| scaled_eisenstein_cauchy_summable 1 (by norm_num) |>.mul_left B
  rw [tsum_mul_left] at hb
  have hc := scaled_eisenstein_cauchy_small 1 (by norm_num) <| by norm_num
  simp only [one_mul] at hc hb
  have ht := hb.trans <| mul_le_mul_of_nonneg_left hc hB
  rw [max_eq_left hsmall,mul_one]
  unfold diagonalControl
  nlinarith

end

theorem finite_hecke_polynomial_norm (η : Character) (m A z : Eis) (t : ℝ)
    (S : EisIdeals) (c : EisIdeal → ℂ) :
    ‖∑ I∈S,c I*rowWeight η m A z t I‖ ≤ ∑ I∈S,‖c I‖ := by
  apply norm_sum_le _ _ |>.trans
  apply Finset.sum_le_sum
  intro I hI
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) <| rowWeight_norm_le_one_all η m A z t I

theorem finite_hecke_energy_summable (η : Character) (m A : Eis) (t : ℝ)
    (S : EisIdeals) (c : EisIdeal → ℂ) (Φ : 𝒮ℂ) (K : ℝ) (hK : 0<K) :
    Summable fun z : Eis => ((‖∑ I∈S,c I*rowWeight η m A z t I‖^2:ℝ):ℂ)*
      Φ (‖eisEmbedding z‖^2/K) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (f := fun z : Eis => (∑ I∈S,‖c I‖)^2*‖Φ <| ‖eisEmbedding z‖^2/K‖)
  · intro z
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg <| sq_nonneg _]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (finite_hecke_polynomial_norm η m A z t S c) 2)
      <| norm_nonneg _
  · exact radial_norm_summable Φ K hK |>.mul_left _

end OAI.SevenEighths.CenteredMomentAbsoluteEnergy

namespace OAI.SevenEighths.CenteredMomentPositiveSummability
open scoped Classical SchwartzMap
open HeckeFamily CenteredMomentAbsoluteEnergy CenteredMomentSourceMass CenteredMomentHeckeExpansion
open CenteredMomentHeckeHeight CenteredMomentHeckeSlots CenteredMomentRetainedEnergy
open CenteredMomentRetainedProfile CenteredMomentDivisorRetained CenteredMomentDivisorRectangle
open CenteredMomentDivisorExtraction CenteredMomentDivisorAllocation ConcreteTraceCRT

section
variable (η:Character) (m A z:HeckeO) (t:ℝ)

lemma plain_finite_norm (W:ℝ→ℂ) (b X:ℝ)
    (hs:Function.support W⊆Set.Iic b) (hX:0<X) :
    ‖rowTwistedSum η m A z W t X‖≤∑I∈idealBall <| b*X,‖W <| 𝒩 I/X‖ := by
  rw [rowTwistedSum_eq_weight,tsum_eq_sum (s:=idealBall <| b*X) ?_]
  · apply norm_sum_le _ _ |>.trans
    apply Finset.sum_le_sum
    intro I hI
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) <| rowWeight_norm_le_one_all η m A z t I
  · intro I hI
    by_cases h0:I=0
    · subst I
      norm_num
    · have hw:W (𝒩 I/X)=0 := by
        by_contra hn
        have hh:=hs hn
        exact hI <| mem_idealBall _ _ |>.mpr ⟨h0,(div_le_iff₀ hX |>.mp hh)⟩
      rw [hw,mul_zero]

lemma slot_finite_norm (S:HeckeIdeals) (β:HeckeIdeal→ℂ) :
    ‖rowSlot η m A z S β t‖≤∑I∈S,‖β I‖ := by
  rw [rowSlot_eq_weight]
  apply finite_hecke_polynomial_norm

end

lemma bounded_radial_summable (F:HeckeO→ℂ) (B:ℝ) (hF:∀z,‖F z‖≤B)
    (keep:HeckeO→Prop) (Φ:𝒮ℂ) (K:ℝ) (hK:0<K) :
    Summable fun z:HeckeO=>if keep z then ‖F z‖^2*(Φ <| ‖eisEmbedding z‖^2/K).re else 0 := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
    (f:=fun z:HeckeO=>B^2*‖Φ <| ‖eisEmbedding z‖^2/K‖)
  · intro z
    split_ifs
    · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg <| sq_nonneg _]
      bound
    · simp only [norm_zero]
      positivity
  · exact radial_norm_summable Φ K hK |>.mul_left _

variable {ι:Type*} [Fintype ι]

section
variable (η:Character) (m A:HeckeO) (t:ℝ) (c:ℂ) (W₁ W₂:ℝ→ℂ) (b₁ b₂ X₁ X₂:ℝ)
  (hs₁:Function.support W₁⊆Set.Iic b₁) (hs₂:Function.support W₂⊆Set.Iic b₂) (hX₁:0<X₁) (hX₂:0<X₂)
  (S:ι→HeckeIdeals) (β:ι→HeckeIdeal→ℂ)
include hs₁ hs₂ hX₁ hX₂

lemma product_bounded :
    ∃B:ℝ,∀z:HeckeO,‖c*(rowTwistedSum η m A z W₁ t X₁*
      rowTwistedSum η m A z W₂ t X₂*∏i,rowSlot η m A z (S i) (β i) t)‖≤B := by
  refine ⟨‖c‖*((∑I∈idealBall <| b₁*X₁,‖W₁ <| 𝒩 I/X₁‖)*
    (∑I∈idealBall <| b₂*X₂,‖W₂ <| 𝒩 I/X₂‖)*
    ∏i,∑I∈S i,‖β i I‖),?_⟩
  intro z
  rw [norm_mul,norm_mul,norm_mul,norm_prod]
  apply mul_le_mul_of_nonneg_left _ <| norm_nonneg _
  apply mul_le_mul
  · exact mul_le_mul (plain_finite_norm η m A z t W₁ b₁ X₁ hs₁ hX₁)
      (plain_finite_norm η m A z t W₂ b₂ X₂ hs₂ hX₂) (norm_nonneg _) <| by positivity
  · exact Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) fun i _=>slot_finite_norm η m A z t (S i) <| β i
  · positivity
  · positivity

theorem retained_positive_summable (P:ι→ℝ)
    (keep:HeckeO→Prop) (Φ:𝒮ℂ) (K:ℝ) (hK:0<K) :
    Summable fun z:HeckeO=>if keep z then ‖retainedPositiveRow η m A z W₁ W₂ S β P t X₁ X₂‖^2*
      (Φ <| ‖eisEmbedding z‖^2/K).re else 0 := by
  unfold retainedPositiveRow positiveSlotRow
  simp_rw [←clipped_rowTwistedSum η m A _ W₁ t X₁ hX₁,
    ←clipped_rowTwistedSum η m A _ W₂ t X₂ hX₂]
  obtain ⟨B,hB⟩:=product_bounded η m A t
    (Real.sqrt <| clippedScale X₁*clippedScale X₂*∏i,P i:ℂ)⁻¹
    W₁ W₂ b₁ b₂ X₁ X₂ hs₁ hs₂ hX₁ hX₂ S β
  apply bounded_radial_summable <;> assumption

end

theorem allocated_positive_summable [DecidableEq ι]
    (η:Character) (m A:HeckeO) (t:ℝ) (W₁ W₂:ℝ→ℂ) (b₁ b₂ X₁ X₂:ℝ)
    (hs₁:Function.support W₁⊆Set.Iic b₁) (hs₂:Function.support W₂⊆Set.Iic b₂)
    (hX₁:0<X₁) (hX₂:0<X₂) (S:ι→HeckeIdeals) (β:ι→HeckeIdeal→ℂ) (P:ι→ℝ)
    (D:HeckeIdeal) (a:Allocation D (Finset.univ:Finset (ι⊕Fin 2)))
    (keep:HeckeO→Prop) (Φ:𝒮ℂ) (K:ℝ) (hK:0<K) :
    Summable fun z:HeckeO=>if keep z then ‖allocatedPositiveRow η m A z t S β P D a W₁ W₂ X₁ X₂‖^2*
      (Φ <| ‖eisEmbedding z‖^2/K).re else 0 := by
  have hN (j:Fin 2):(0:ℝ)<Ideal.absNorm (selectedPlain D a j) := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| selectedDivisor_ne_zero D Finset.univ a <| Sum.inr j
  exact retained_positive_summable η m A t W₁ W₂ b₁ b₂ _ _ hs₁ hs₂
    (div_pos hX₁ <| hN 0) (div_pos hX₂ <| hN 1) _ _ _ keep Φ K hK

end OAI.SevenEighths.CenteredMomentPositiveSummability

namespace OAI.SevenEighths.CenteredMomentEligibleEnergy
open scoped Classical
open CenteredMomentActiveDivisorShell CenteredMomentActiveAllocation
open CenteredMomentDivisorAllocation CenteredMomentDivisorRaw CenteredMomentDivisorRetained
open CenteredMomentDivisorRowEnergy

structure Data (ι:Type*) [Fintype ι] extends Source ι where
  M : ι→ℝ
  M_ge_one : ∀i,1≤M i
  coefficient_bound : ∀i,∀I∈slots i,‖ν i I*W i (𝒩 I/P i)‖≤M i
  b₁ : ℝ
  b₂ : ℝ
  support₁ : Function.support W₁⊆Set.Iic b₁
  support₂ : Function.support W₂⊆Set.Iic b₂
  X₁_pos : 0<X₁
  X₂_pos : 0<X₂
  Y₁_pos : 0<Y₁
  Y₂_pos : 0<Y₂
  same_product : Y₁*Y₂=X₁*X₂
  rows : Finset Eis
  weight : Eis→ℝ
  weight_nonneg : ∀z∈rows,0≤weight z

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

section
variable (s:Data ι)

def Data.coefficient (i:ι) (I:EisIdeal) : ℂ :=
  s.ν i I*s.W i (𝒩 I/s.P i)

def Data.energy (D:EisIdeal) : ℝ :=
  ∑z∈s.rows,s.weight z*‖(Real.sqrt <| s.X₁*s.X₂*∏i,s.P i:ℂ)⁻¹*
    maskedRectangle s.η s.m s.A z s.t s.slots s.coefficient D s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂‖^2

def Data.childEnergy (D:EisIdeal)
    (a:Allocation D (Finset.univ:Finset (ι⊕Fin 2))) : ℝ :=
  ∑z∈s.rows,s.weight z*
    (‖allocatedPositiveRow s.η s.m s.A z s.t s.slots s.coefficient s.P D a s.W₁ s.W₂ s.X₁ s.X₂‖^2+
     ‖allocatedPositiveRow s.η s.m s.A z s.t s.slots s.coefficient s.P D a s.W₁ s.W₂ s.Y₁ s.Y₂‖^2)

def Data.profileFactor : ℝ :=
  2*(max 1 s.b₁*max 1 s.b₂)*(∏i,s.M i)^2

lemma Data.child_nonneg (D:EisIdeal)
    (a:Allocation D (Finset.univ:Finset (ι⊕Fin 2))) : 0≤s.childEnergy D a :=
  Finset.sum_nonneg fun z hz=>mul_nonneg (s.weight_nonneg z hz) <| add_nonneg (sq_nonneg _) <| sq_nonneg _

omit [DecidableEq ι] in
lemma Data.profile_nonneg : 0≤s.profileFactor :=by
  exact mul_nonneg (by positivity) <| sq_nonneg _

lemma Data.reduction_pos (D:EisIdeal)
    (a:Allocation D (Finset.univ:Finset (ι⊕Fin 2))) : 0<formalReductionFactor D a s.P :=
  mul_pos (selectedNorm_pos D a) <| Finset.prod_pos fun i _=>s.P_pos i

end

theorem actual_source_from_children (N:ℕ) (hslots:Fintype.card ι≤N) (ε:ℝ) (hε:0<ε) :
    ∃C:ℝ,0<C ∧ ∀s:Data ι,∀D:EisIdeal,Squarefree D → ∀E:ℝ,0≤E →
      (∀a∈s.toSource.active D,s.childEnergy D a≤E) →
      s.energy D≤C*𝒩 D^ε*s.profileFactor*E*
        ∑a∈s.toSource.active D,1/formalReductionFactor D a s.P := by
  obtain ⟨C,hC,hbound⟩:=active_raw_to_retained_energy (ι:=ι) N hslots ε hε
  refine ⟨C,hC,?_⟩
  intro s D hD E hE hchild
  have hh:=hbound s.η s.m s.A s.t s.slots s.prime s.coefficient s.M s.P
    (fun i=>zero_le_one.trans <| s.M_ge_one i) s.P_pos s.coefficient_bound D hD s.W₁ s.W₂
    s.b₁ s.b₂ s.X₁ s.X₂ s.Y₁ s.Y₂ (s.X₁*s.X₂) s.support₁ s.support₂
    s.X₁_pos s.X₂_pos s.Y₁_pos s.Y₂_pos rfl s.same_product s.rows s.weight s.weight_nonneg
  change s.energy D≤_ at hh
  apply hh.trans
  calc
    _≤C*𝒩 D^ε*∑a∈s.toSource.active D,
        s.profileFactor/formalReductionFactor D a s.P*E:=by
      apply mul_le_mul_of_nonneg_left _ <| mul_nonneg hC.le <| Real.rpow_nonneg (Nat.cast_nonneg _) _
      apply Finset.sum_le_sum
      intro a ha
      have hp:(∏i∈frozenIndices D a,s.M i)≤∏i,s.M i:=
        Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
          (fun i _=>zero_le_one.trans <| s.M_ge_one i) fun i _ _=>s.M_ge_one i
      apply mul_le_mul _ (hchild a ha) (s.child_nonneg D a) _
      · apply div_le_div_of_nonneg_right _ (s.reduction_pos D a).le
        apply mul_le_mul_of_nonneg_left _ <| by positivity
        exact pow_le_pow_left₀ (Finset.prod_nonneg fun i _=>zero_le_one.trans <| s.M_ge_one i) hp 2
      · exact div_nonneg s.profile_nonneg (s.reduction_pos D a).le
    _=_:=by
      simp only [div_eq_mul_inv,one_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      ring

end OAI.SevenEighths.CenteredMomentEligibleEnergy

namespace OAI.SevenEighths.CenteredMomentInductionEnergy
open scoped Classical SchwartzMap
open HeckeFamily CenteredMomentRetainedEnergy ConcreteTraceCRT
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

def energy (η:Character) (m A:HeckeO) (t:ℝ) (W₁ W₂:ℝ→ℂ)
    (S:ι→HeckeIdeals) (β:ι→HeckeIdeal→ℂ) (P:ι→ℝ) (X₁ X₂:ℝ)
    (keep:HeckeO→Prop) (Φ:𝒮ℂ) (K:ℝ) : ℝ :=
  ∑'z:HeckeO,if keep z then ‖positiveSlotRow η m A z W₁ W₂ S β P t X₁ X₂‖^2*
    (Φ <| ‖eisEmbedding z‖^2/K).re else 0

end OAI.SevenEighths.CenteredMomentInductionEnergy

namespace OAI.SevenEighths.CenteredMomentRadialEligibleEnergy
open scoped Classical SchwartzMap
open CenteredMomentEligibleEnergy CenteredMomentDivisorAllocation CenteredMomentDivisorRaw
open CenteredMomentDivisorRetained CenteredMomentPositiveSummability
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

structure Radial where
  keep : Eis→Prop
  profile : 𝒮ℂ
  scale : ℝ
  scale_pos : 0<scale
  nonneg : ∀z:Eis,0≤(profile <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/scale).re

section
variable (r:Radial) (z:Eis)

def Radial.weight : ℝ :=
  if r.keep z then r.profile (‖ConcreteTraceCRT.eisEmbedding z‖^2/r.scale) |>.re else 0

lemma Radial.weight_nonneg : 0≤r.weight z := by
  unfold Radial.weight
  split_ifs
  · exact r.nonneg z
  · rfl

end

section
variable (s:Data ι) (r:Radial)

def finiteData (S:Finset Eis) : Data ι :=
  {s with rows:=S,weight:=r.weight,weight_nonneg:=fun z _=>r.weight_nonneg z}

section
variable (D:EisIdeal)

def energy : ℝ :=
  ∑'z:Eis,r.weight z*‖(Real.sqrt <| s.X₁*s.X₂*∏i,s.P i:ℂ)⁻¹*
    CenteredMomentDivisorRowEnergy.maskedRectangle s.η s.m s.A z s.t s.slots s.coefficient D
      s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂‖^2

variable (a:Allocation D (Finset.univ:Finset (ι⊕Fin 2)))

def childEnergy : ℝ :=
  ∑'z:Eis,r.weight z*
    (‖allocatedPositiveRow s.η s.m s.A z s.t s.slots s.coefficient s.P D a s.W₁ s.W₂ s.X₁ s.X₂‖^2+
     ‖allocatedPositiveRow s.η s.m s.A z s.t s.slots s.coefficient s.P D a s.W₁ s.W₂ s.Y₁ s.Y₂‖^2)

lemma child_summable :
    Summable fun z:Eis=>r.weight z*
    (‖allocatedPositiveRow s.η s.m s.A z s.t s.slots s.coefficient s.P D a s.W₁ s.W₂ s.X₁ s.X₂‖^2+
     ‖allocatedPositiveRow s.η s.m s.A z s.t s.slots s.coefficient s.P D a s.W₁ s.W₂ s.Y₁ s.Y₂‖^2) := by
  have hX:=allocated_positive_summable s.η s.m s.A s.t s.W₁ s.W₂ s.b₁ s.b₂ s.X₁ s.X₂
    s.support₁ s.support₂ s.X₁_pos s.X₂_pos s.slots s.coefficient s.P D a
    r.keep r.profile r.scale r.scale_pos
  convert hX.add <| allocated_positive_summable s.η s.m s.A s.t s.W₁ s.W₂ s.b₁ s.b₂ s.Y₁ s.Y₂
    s.support₁ s.support₂ s.Y₁_pos s.Y₂_pos s.slots s.coefficient s.P D a
    r.keep r.profile r.scale r.scale_pos using 1
  funext z
  unfold Radial.weight
  split_ifs <;> ring

end

lemma finite_child_le (S:Finset Eis) (D:EisIdeal)
    (a:Allocation D (Finset.univ:Finset (ι⊕Fin 2))) :
    (finiteData s r S).childEnergy D a≤childEnergy s r D a := sum_le_hasSum S (fun z _=>mul_nonneg (r.weight_nonneg z)
    <| add_nonneg (sq_nonneg _) <| sq_nonneg _) (child_summable s r D a).hasSum

lemma energy_nonneg (D:EisIdeal) : 0≤energy s r D :=
  tsum_nonneg fun z=>mul_nonneg (r.weight_nonneg z) <| sq_nonneg _

end

theorem actual_source_from_children (N:ℕ) (hslots:Fintype.card ι≤N) (ε:ℝ) (hε:0<ε) :
    ∃C:ℝ,0<C ∧ ∀(s:Data ι) (r:Radial),∀D:EisIdeal,Squarefree D → ∀E:ℝ,0≤E →
      (∀a∈s.toSource.active D,childEnergy s r D a≤E) →
      energy s r D≤C*𝒩 D^ε*s.profileFactor*E*
        ∑a∈s.toSource.active D,1/formalReductionFactor D a s.P := by
  obtain ⟨C,hC,hbound⟩:=CenteredMomentEligibleEnergy.actual_source_from_children N hslots ε hε
  refine ⟨C,hC,?_⟩
  intro s r D hD E hE hchild
  apply Real.tsum_le_of_sum_le fun z=>mul_nonneg (r.weight_nonneg z) <| sq_nonneg _
  intro S
  exact hbound (finiteData s r S) D hD E hE
    fun a ha=>finite_child_le s r S D a |>.trans <| hchild a ha

end OAI.SevenEighths.CenteredMomentRadialEligibleEnergy

namespace OAI.SevenEighths.CenteredMomentCoreFloor
open scoped Classical
open HeckeFamily CenteredMomentHeckeHeight CenteredMomentRetainedEnergy
open CenteredMomentInductionEnergy
open CenteredMomentRadialEligibleEnergy (Radial)
open ConcreteTraceCRT

variable (η:Character)

def zeroRow (m A z:HeckeO) (t:ℝ) (W₁ W₂:ℝ→ℂ) (X₁ X₂:ℝ):ℂ :=
  (Real.sqrt <| X₁*X₂:ℂ)⁻¹*(rowTwistedSum η m A z W₁ t X₁*rowTwistedSum η m A z W₂ t X₂)

variable (m A:HeckeO) (t:ℝ) (W₁ W₂:ℝ→ℂ) (X₁ X₂:ℝ) (r:Radial)

def zeroEnergy :ℝ :=
  ∑'z:HeckeO,if r.keep z then ‖zeroRow η m A z t W₁ W₂ X₁ X₂‖^2*
    (r.profile <| ‖eisEmbedding z‖^2/r.scale).re else 0

theorem zero_energy_eq :
    zeroEnergy η m A t W₁ W₂ X₁ X₂ r=
    energy η m A t W₁ W₂ (fun _:Fin 0=>∅) (fun _:Fin 0=>0) (fun _:Fin 0=>1)
      X₁ X₂ r.keep r.profile r.scale:=by
  simp [zeroEnergy,energy,zeroRow,positiveSlotRow]

end OAI.SevenEighths.CenteredMomentCoreFloor
