module

public import OAI.NumberTheory.DirichletL.Moments.FirstWholeKernel
public import OAI.NumberTheory.DirichletL.Moments.ReflectedChild
public import OAI.NumberTheory.DirichletL.Moments.FirstSectorTransform

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstChildBound
open scoped Classical SchwartzMap
open CanonicalQuadraticSieve CenteredMomentFirstAssembly CenteredMomentFirstColumns
open CenteredMomentGaussEnergy CenteredMomentReflectedChild CenteredMomentChildAssembly
open CenteredMomentMobiusRegroup CenteredMomentSmooth RayFourExpansion

private theorem weighted_norm_sum {α : Type*} (S : Finset α) (a f : α → ℂ)
    (r : ℝ) (hr : 0 ≤ r) (B : α → ℝ)
    (hB : ∀ i ∈ S, r*‖f i‖ ≤ B i) :
    r*‖∑ i ∈ S, a i*f i‖ ≤ ∑ i ∈ S, ‖a i‖*B i := le_trans
    (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hr)
    <| le_of_eq_of_le
      (by simp only [Finset.mul_sum,norm_mul]; congr 1; funext i; ring)
      <| Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hB i hi) <| norm_nonneg _

theorem finite_first_ray_divisor_bound (L : EisIdeals)
    (F : EisIdeal → RayCharacter → RayCharacter → ℂ)
    (r C : ℝ) (hr : 0 ≤ r) (hC : 0 ≤ C) (B₁ B₂ : EisIdeal → ℝ)
    (hB₁ : ∀ I ∈ L, 0 ≤ B₁ I) (hB₂ : ∀ I ∈ L, 0 ≤ B₂ I)
    (hF : ∀ I ∈ L, ∀ χ ξ, r*‖F I χ ξ‖ ≤ C*(B₁ I*B₂ I)) :
    r*‖∑ I ∈ L, (UniqueFactorizationMonoid.moebius I : ℂ)*
      ∑ χ : RayCharacter, ∑ ξ : RayCharacter, pairCoeff firstPhaseTable χ ξ * F I χ ξ‖ ≤
      256*C*∑ I ∈ L, ‖(UniqueFactorizationMonoid.moebius I : ℂ)‖*(B₁ I*B₂ I) := by
  have he (I : EisIdeal) (hI : I ∈ L) :
      r*‖∑ χ : RayCharacter, ∑ ξ : RayCharacter,
        pairCoeff firstPhaseTable χ ξ*F I χ ξ‖ ≤ 256*C*(B₁ I*B₂ I) := by
    calc
      _ ≤ ∑ χ : RayCharacter, ∑ ξ : RayCharacter,
          ‖pairCoeff firstPhaseTable χ ξ‖*(C*(B₁ I*B₂ I)) := by
        have h := weighted_norm_sum Finset.univ (fun _ : RayCharacter => (1 : ℂ))
          (fun χ => ∑ ξ : RayCharacter, pairCoeff firstPhaseTable χ ξ*F I χ ξ) r hr
          (fun χ => ∑ ξ : RayCharacter, ‖pairCoeff firstPhaseTable χ ξ‖*(C*(B₁ I*B₂ I)))
          fun χ _ => weighted_norm_sum Finset.univ _ _ r hr _ fun ξ _ => hF I hI χ ξ
        simpa using h
      _ = (∑ χ : RayCharacter, ∑ ξ : RayCharacter, ‖pairCoeff firstPhaseTable χ ξ‖)*
          (C*(B₁ I*B₂ I)) := by simp only [Finset.sum_mul]
      _ ≤ _ := by
        convert (mul_le_mul_of_nonneg_right firstPhaseTable_mass
          <| mul_nonneg hC <| mul_nonneg (hB₁ I hI) <| hB₂ I hI) using 1 ; ring
  have h := weighted_norm_sum L (fun I => (UniqueFactorizationMonoid.moebius I : ℂ))
    (∑ χ : RayCharacter, ∑ ξ : RayCharacter, pairCoeff firstPhaseTable χ ξ*F · χ ξ)
    r hr (fun I => 256*C*(B₁ I*B₂ I)) he
  convert h using 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  ring

theorem first_row_children {α β : Type*} (rows : Finset Eis) (S : Finset α) (T : Finset β)
    (a : α → Eis) (b : β → Eis)
    (ha : ∀ i,Supported ⟮a i⟯) (hb : ∀ j,Supported ⟮b j⟯)
    (hpa : ∀ i,ConcretePrimeRowBridge.goodLambda^2∣a i-1)
    (hpb : ∀ j,ConcretePrimeRowBridge.goodLambda^2∣b j-1)
    (c : α → ℂ) (d : β → ℂ) (e r : Eis) (ρ : Eis → ℂ)
    (hρ : ∀ x y,ρ (x*y)=ρ x*ρ y) (q : Eis → ℂ) (K : Eis → α → β → ℂ) :
    (∑ z∈rows,q z*∑ i∈S,∑ j∈T,
      (if IsCoprime (a i) <| b j then originalPhase e r ρ (a i) <| b j else 0)*(c i*star (d j))*
        (gaussRow (a i) (ha i) z*star (gaussRow (b j) (hb j) <| -z))*K z i j)=
      ∑ L∈divisorPool T <| spans b,
        (UniqueFactorizationMonoid.moebius L:ℂ)*
          ∑ χ : RayCharacter,∑ ξ : RayCharacter,pairCoeff firstPhaseTable χ ξ*
            ∑ z∈rows,q z*ρ e*∑ i∈S,∑ j∈T,
              divisorCoefficient L a (fun i => c i*leftCoefficient e r ρ (a i)) χ i*gaussRow (a i) (ha i) z*
                star (divisorCoefficient L b (fun j => d j*rightCoefficient e r ρ (b j)) (ξ⁻¹) j*
                  gaussRow (b j) (hb j) (-z))*K z i j := by
  simp_rw [finite_first_children S T a b ha hb hpa hpb c d e r ρ hρ]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s:=rows)]
  apply Finset.sum_congr rfl
  intro L hL
  rw [Finset.sum_comm (s:=rows)]
  apply Finset.sum_congr rfl
  intro χ hχ
  rw [Finset.sum_comm (s:=rows)]
  apply Finset.sum_congr rfl
  intro ξ hξ
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem whole_kernel_first_child_bound (W : 𝒮ℂ) (V : Fin 4 → ℝ → ℂ)
    (M : Fin 4 → ℝ) (hM : ∀ i,0≤M i)
    (hV : ∀ i y,V i y≠0 → |y|≤M i) (A J₁ J₂ : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ R : ℝ,0<R →
      ∀ {α β : Type*} (rows : Finset Eis) (S : Finset α) (T : Finset β)
        (a : α → Eis) (b : β → Eis)
        (ha : ∀ i,Supported ⟮a i⟯) (hb : ∀ j,Supported ⟮b j⟯),
      (∀ i,ConcretePrimeRowBridge.goodLambda^2∣a i-1) →
      (∀ j,ConcretePrimeRowBridge.goodLambda^2∣b j-1) →
      ∀ (c : α → ℂ) (d : β → ℂ) (e r : Eis) (ρ : Eis → ℂ),
      (∀ x y,ρ (x*y)=ρ x*ρ y) → ‖ρ e‖≤1 →
      ∀ (q : Eis → ℂ) (u : α → ℝ) (v : β → ℝ) (ρ₀ x : Eis → ℝ),
      (∀ z∈rows,‖q z‖≤1) →
      (∀ z∈rows,‖V 0 <| ρ₀ z‖≤1) → (∀ z∈rows,‖V 1 <| x z‖≤1) →
      ∀ (U : 𝒮ℂ) (K : ℝ),0<K →
      (∀ z : Eis,0≤(U <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re) →
      (∀ z∈rows,1≤(U <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re) →
      ∀ (B₁ B₂ : EisIdeal → ℝ),
      (∀ L∈divisorPool T <| spans b,0≤B₁ L) →
      (∀ L∈divisorPool T <| spans b,0≤B₂ L) →
      (∀ L∈divisorPool T <| spans b,∀ χ : RayCharacter,∀ t : ℝ,
        (gaussEnergy S a ha (fun i =>
          divisorCoefficient L a (fun i => c i*leftCoefficient e r ρ (a i)) χ i*
            columnPhase (V 2) (u i) t) U K).re≤(B₁ L*(1+‖t‖)^J₁)^2) →
      (∀ L∈divisorPool T <| spans b,∀ ξ : RayCharacter,∀ t : ℝ,
        (gaussEnergy T b hb (fun j =>
          divisorCoefficient L b (fun j => d j*rightCoefficient e r ρ (b j)) ξ j*
            star (columnPhase (V 3) (v j) t)) U K).re≤(B₂ L*(1+‖t‖)^J₂)^2) →
      (1+R)^A*‖∑ z∈rows,q z*∑ i∈S,∑ j∈T,
        (if IsCoprime (a i) <| b j then originalPhase e r ρ (a i) <| b j else 0)*(c i*star (d j))*
          (gaussRow (a i) (ha i) z*star (gaussRow (b j) (hb j) <| -z))*
            wholeKernel W V R (ρ₀ z) (x z) (u i) (v j)‖≤
        C*∑ L∈divisorPool T <| spans b,
          ‖(UniqueFactorizationMonoid.moebius L:ℂ)‖*(B₁ L*B₂ L) := by
  obtain ⟨C,hC,hbound⟩ := whole_kernel_reflected_gauss_child_bound W V M hM hV A J₁ J₂
  refine ⟨256*C,mul_nonneg (by norm_num) hC,?_⟩
  intro R hR α β rows S T a b ha hb hpa hpb c d e r ρ hρ hρe q u v ρ₀ x hq hV₀ hV₁ U K hK hU hmajor
    B₁ B₂ hB₁ hB₂ hleft hright
  rw [first_row_children rows S T a b ha hb hpa hpb c d e r ρ hρ]
  apply finite_first_ray_divisor_bound _ _ ((1+R)^A) C (by positivity) hC B₁ B₂ hB₁ hB₂
  intro L hL χ ξ
  exact hbound R hR rows S T a b ha hb
    (divisorCoefficient L a (fun i => c i*leftCoefficient e r ρ (a i)) χ)
    (divisorCoefficient L b (fun j => d j*rightCoefficient e r ρ (b j)) <| ξ⁻¹)
    u v ρ₀ x (q ·*ρ e)
    (fun z hz => by rw [norm_mul];bound)
    hV₀ hV₁ U K hK hU hmajor (B₁ L) (B₂ L) (hB₁ L hL) (hB₂ L hL)
    (hleft L hL χ) <| hright L hL <| ξ⁻¹

end OAI.SevenEighths.CenteredMomentFirstChildBound

namespace OAI.SevenEighths.CenteredMomentFirstPhysicalSource
open scoped Classical SchwartzMap
open ActualEisensteinCubic ConcreteTraceCRT ConcretePrimeRowBridge HeckeFamily
open CanonicalQuadraticSieve CenteredMomentSourceRow CenteredMomentFirstSectors
open CenteredMomentFirstSectorEnergy CenteredMomentFirstSectorTransform
open CenteredMomentCanonicalFirst CenteredMomentFirstCanonicalFamily
open CenteredMomentSupportedCorrelation CenteredMomentActive CenteredMomentFirstReduced
open CenteredMomentFirstFrequency CenteredMomentFirstWholeKernel CenteredMomentFirstAssembly
open CenteredMomentGaussEnergy CenteredMomentSmooth IdealMobiusDivisorSum

section
variable (C D:EisIdeal)

section
variable (hD:D≠0) (S:EisIdeals)

def columns :EisIdeals:=
  residualPool D hD (supportedColumns S) |>.filter fun I=>IsCoprime C I

variable (a:columns C D hD S)

lemma column_supported :Supported (a:EisIdeal):=
  residualPool_supported D hD S ⟨a.val,Finset.mem_filter.mp a.property |>.1⟩

def element :Eis:=
  CompletedGauss.primaryGenerator a

lemma element_span :
    ⟮element C D hD S a⟯=a:=primary_span_supported a <| column_supported C D hD S a

lemma element_supported :
    Supported ⟮element C D hD S a⟯:=by
  rw [element_span];apply column_supported

lemma element_primary :
    goodLambda^2∣element C D hD S a-1:=
  CompletedGauss.primaryGenerator_spec a (supported_primaryGenerator_ne_zero a
    <| column_supported C D hD S a) |>.2

end

lemma active_span_dvd (hC:C≠0)(hD:D≠0)
    (hCD:primeSupport C=primeSupport D):⟮activeConductor C D⟯∣C:=by
  have hh:=activeConductor_span_dvd C D
  rw [fixed_common_parts C D hC hD hCD |>.1] at hh
  exact hh

end

lemma element_coprime_active (C D B:EisIdeal)(hC:C≠0)(hD:D≠0)(hB:B≠0)
    (hCD:primeSupport C=primeSupport D)(S:EisIdeals)(a:columns C B hB S):
    IsCoprime (element C B hB S a) <| activeConductor C D:=by
  rw [←Ideal.isCoprime_span_singleton_iff,element_span]
  exact Finset.mem_filter.mp a.property |>.2.symm.of_isCoprime_of_dvd_right <| active_span_dvd C D hC hD hCD

def coefficient (η:Character)(m A:Eis)(t:ℝ)(c:EisIdeal→ℂ)(D:EisIdeal)
    (I:EisIdeal):ℂ:=c (D*I)*CenteredMomentHeckeExpansion.rowWeight η m A 1 t I

def inactiveWeight (C D:EisIdeal)(E:Finset <| CommonIndex C D):ℂ:=
  (UniqueFactorizationMonoid.moebius <| ∏P∈E,P.val:ℂ)

def block (η:Character)(m A:Eis)(t:ℝ)(S:EisIdeals)(c:EisIdeal→ℂ)
    (C D:EisIdeal)(hC:Supported C)(hD:Supported D)(E:Finset <| CommonIndex C D)
    (rows:Finset Eis)(W:𝒮ℂ)(V:Fin 4→ℝ→ℂ)(K K₀ H₀ A₀ B₀:ℝ):ℂ:=
  let e:=primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E
  let k:=K/‖eisEmbedding e‖^2
  let r:=activeConductor C D
  inactiveWeight C D E * ∑h∈rows,
    ∑a:columns C C hC.1 S,∑b:columns C D hD.1 S,
      let na:=element C C hC.1 S a
      let nb:=element C D hD.1 S b
      if IsCoprime (a:EisIdeal) (b:EisIdeal) then
        tripleRow na nb r (supportedModulusCharacter na <| element_supported C C hC.1 S a)
          (supportedModulusCharacter nb <| element_supported C D hD.1 S b)⁻¹ (activeFunction C D hC) e *
        ((k/‖eisEmbedding <| na*(nb*r)‖^2:ℝ):ℂ)*
        tripleFourier na nb r
          (supported_element_ne_zero _ <| element_supported C C hC.1 S a)
          (supported_element_ne_zero _ <| element_supported C D hD.1 S b)
          (finitePrimeModulus_ne_zero _) (supportedModulusCharacter na <| element_supported C C hC.1 S a)
          (supportedModulusCharacter nb <| element_supported C D hD.1 S b)⁻¹ (activeFunction C D hC) h*
        (coefficient η m A t c C a*star (coefficient η m A t c D b))*
        windows V (k/‖eisEmbedding r‖^2) (‖eisEmbedding h‖^2)
          (‖eisEmbedding na‖^2) (‖eisEmbedding nb‖^2) K₀ H₀ A₀ B₀*
        EisensteinSchwartzPoisson.paperRadialFourier W (k*‖eisEmbedding h‖^2/‖eisEmbedding <| na*(nb*r)‖^2)
      else 0

def scalar (C D:EisIdeal)(hC:Supported C)(E:Finset <| CommonIndex C D)(K A₀ B₀:ℝ):ℂ:=
  let e:=primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E
  let k:=K/‖eisEmbedding e‖^2
  inactiveWeight C D E * ((k:ℂ)*canonicalNormalizedGauss (activePrime C D)
    (activeCoprime C D) (activeGood C D hC) (activeExponent C D)/
      ((‖eisEmbedding <| activeConductor C D‖:ℂ)*(Real.sqrt A₀:ℂ)*(Real.sqrt B₀:ℂ)))

theorem block_eq_whole (η:Character)(m A:Eis)(t:ℝ)(S:EisIdeals)(c:EisIdeal→ℂ)
    (C D:EisIdeal)(hC:Supported C)(hD:Supported D)(hCD:primeSupport C=primeSupport D)
    (E:Finset <| CommonIndex C D)(rows:Finset Eis)(hrows:∀h∈rows,h≠0)
    (W:𝒮ℂ)(V:Fin 4→ℝ→ℂ)(K K₀ H₀ A₀ B₀:ℝ)
    (hK:0<K)(hK₀:0<K₀)(hH₀:0<H₀)(hA₀:0<A₀)(hB₀:0<B₀):
    let e:=primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E
    let k:=K/‖eisEmbedding e‖^2
    let r:=activeConductor C D
    let ρ:=finiteSexticRow (activePrime C D) (activeGood C D hC) <| activeExponent C D
    block η m A t S c C D hC hD E rows W V K K₀ H₀ A₀ B₀=
      scalar C D hC E K A₀ B₀ * ∑h∈rows,star (ρ h)*
        ∑a:columns C C hC.1 S,∑b:columns C D hD.1 S,
          (if IsCoprime (element C C hC.1 S a) <| element C D hD.1 S b then
            originalPhase e r ρ (element C C hC.1 S a) <| element C D hD.1 S b else 0)*
            (coefficient η m A t c C a*star (coefficient η m A t c D b))*
          (gaussRow _ (element_supported C C hC.1 S a) h*
            star (gaussRow _ (element_supported C D hD.1 S b) <| -h))*
          wholeKernel W V (K₀*H₀/(A₀*B₀))
            (Real.log <| k/‖eisEmbedding r‖^2/K₀) (Real.log <| ‖eisEmbedding h‖^2/H₀)
            (Real.log <| ‖eisEmbedding <| element C C hC.1 S a‖^2/A₀)
            (Real.log <| ‖eisEmbedding <| element C D hD.1 S b‖^2/B₀):=by
  dsimp only
  have hk :=
    div_pos hK <| sq_pos_of_pos <| norm_pos_iff.mpr <| eisEmbedding_ne_zero <| supported_element_ne_zero _ <| subsetGenerator_supported C D hC E
  unfold block scalar
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  have hcop:IsCoprime (element C C hC.1 S a) (element C D hD.1 S b)↔
      IsCoprime (a:EisIdeal) (b:EisIdeal):=by
    rw [←Ideal.isCoprime_span_singleton_iff,element_span,element_span]
  by_cases hab:IsCoprime (a:EisIdeal) (b:EisIdeal)
  · simp only [hab,ite_true,hcop]
    have hh:=dilated_frequency_whole_kernel (activePrime C D) (activeCoprime C D)
      (activeGood C D hC) (common_odd C D hC ·.val) (activeExponent C D)
      (netExponent_ne_zero _ _ _) (fun P=>netExponent_lt_six _ _)
      (primeSubsetGenerator (fun P =>P.val) E)
      (element C C hC.1 S a) (element C D hD.1 S b)
      (element_supported C C hC.1 S a) (element_supported C D hD.1 S b)
      (hcop.mpr hab |>.mul_right <| element_coprime_active C D C hC.1 hD.1 hC.1 hCD S a)
      (element_coprime_active C D D hC.1 hD.1 hD.1 hCD S b)
      _ hk h (hrows h hh) W V K₀ H₀ A₀ B₀ hK₀ hH₀ hA₀ hB₀
    dsimp only at hh
    change inactiveWeight C D E * (_*_*_*_)=_
    calc
      _=inactiveWeight C D E*(coefficient η m A t c C a*star (coefficient η m A t c D b))*
        (dilatedFrequency (activePrime C D) (activeCoprime C D) (activeGood C D hC)
          (activeExponent C D) (primeSubsetGenerator (fun P =>P.val) E)
          (element C C hC.1 S a) (element C D hD.1 S b)
          (element_supported C C hC.1 S a) (element_supported C D hD.1 S b)
          (K/‖eisEmbedding <| primeSubsetGenerator (fun P =>P.val) E‖^2) h *
        windows V _ _ _ _ K₀ H₀ A₀ B₀ * EisensteinSchwartzPoisson.paperRadialFourier W _):=by
          dsimp [dilatedFrequency,activeFunction,activeConductor];ring
      _=_:=by rw [hh];dsimp only [activeConductor];ring
  · simp [hab,hcop]

open CenteredMomentFirstColumns CenteredMomentFirstChildBound CenteredMomentChildAssembly
open CenteredMomentMobiusRegroup RayFourExpansion

theorem physical_block_child_bound (W:𝒮ℂ)(V:Fin 4→ℝ→ℂ)
    (M:Fin 4→ℝ)(hM:∀i,0≤M i)(hV:∀i y,V i y≠0→|y|≤M i)(A J₁ J₂:ℕ):
    ∃Cbound:ℝ,0≤Cbound ∧
    ∀(η:Character)(m:Eis)(t:ℝ)(S:EisIdeals)(c:EisIdeal→ℂ)
      (C D:EisIdeal)(hC:Supported C)(hD:Supported D),primeSupport C=primeSupport D→
    ∀(E:Finset <| CommonIndex C D)(rows:Finset Eis),(∀h∈rows,h≠0)→
    ∀K K₀ H₀ A₀ B₀:ℝ,0<K→0<K₀→0<H₀→0<A₀→0<B₀→
    let e:=primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E;
    let k:=K/‖eisEmbedding e‖^2;
    let r:=activeConductor C D;
    let ρ:=finiteSexticRow (activePrime C D) (activeGood C D hC) <| activeExponent C D;
    (∀h∈rows,‖V 0 <| Real.log <| k/‖eisEmbedding r‖^2/K₀‖≤1)→
    (∀h∈rows,‖V 1 <| Real.log <| ‖eisEmbedding h‖^2/H₀‖≤1)→
    ∀(U:𝒮ℂ)(H:ℝ),0<H→
    (∀h:Eis,0≤(U <| ‖eisEmbedding h‖^2/H).re)→
    (∀h∈rows,1≤(U <| ‖eisEmbedding h‖^2/H).re)→
    ∀B₁ B₂:EisIdeal→ℝ,
    (∀L∈divisorPool (Finset.univ:Finset (columns C D hD.1 S))
      (⟮element C D hD.1 S ·⟯),0≤B₁ L)→
    (∀L∈divisorPool (Finset.univ:Finset (columns C D hD.1 S))
      (⟮element C D hD.1 S ·⟯),0≤B₂ L)→
    (∀L∈divisorPool (Finset.univ:Finset (columns C D hD.1 S))
      (⟮element C D hD.1 S ·⟯),∀χ:RayCharacter,∀v:ℝ,
      (gaussEnergy Finset.univ (element C C hC.1 S) (element_supported C C hC.1 S)
        (fun a=>divisorCoefficient L (element C C hC.1 S)
          (fun a=>coefficient η m 1 t c C a*leftCoefficient e r ρ (element C C hC.1 S a)) χ a*
          columnPhase (V 2) (Real.log <| ‖eisEmbedding <| element C C hC.1 S a‖^2/A₀) v) U H).re
            ≤(B₁ L*(1+‖v‖)^J₁)^2)→
    (∀L∈divisorPool (Finset.univ:Finset (columns C D hD.1 S))
      (⟮element C D hD.1 S ·⟯),∀χ:RayCharacter,∀v:ℝ,
      (gaussEnergy Finset.univ (element C D hD.1 S) (element_supported C D hD.1 S)
        (fun b=>divisorCoefficient L (element C D hD.1 S)
          (fun b=>coefficient η m 1 t c D b*rightCoefficient e r ρ (element C D hD.1 S b)) χ b*
          star (columnPhase (V 3) (Real.log <| ‖eisEmbedding <| element C D hD.1 S b‖^2/B₀) v)) U H).re
            ≤(B₂ L*(1+‖v‖)^J₂)^2)→
    (1+K₀*H₀/(A₀*B₀))^A*‖block η m 1 t S c C D hC hD E rows W V K K₀ H₀ A₀ B₀‖≤
      ‖scalar C D hC E K A₀ B₀‖*Cbound*
        ∑L∈divisorPool (Finset.univ:Finset (columns C D hD.1 S))
          (⟮element C D hD.1 S ·⟯),
          ‖(UniqueFactorizationMonoid.moebius L:ℂ)‖*(B₁ L*B₂ L):=by
  obtain ⟨Cbound,hCbound,hbound⟩:=whole_kernel_first_child_bound.{0,0} W V M hM hV A J₁ J₂
  refine ⟨Cbound,hCbound,?_⟩
  intro η m t S c C D hC hD hCD E rows hrows K K₀ H₀ A₀ B₀ hK hK₀ hH₀ hA₀ hB₀
  dsimp only
  intro hV₀ hV₁ U H hH hU hmajor B₁ B₂ hB₁ hB₂ hleft hright
  have hh:=hbound (K₀*H₀/(A₀*B₀)) (div_pos (mul_pos hK₀ hH₀) <| mul_pos hA₀ hB₀)
    rows Finset.univ Finset.univ (element C C hC.1 S) (element C D hD.1 S)
    (element_supported C C hC.1 S) (element_supported C D hD.1 S)
    (element_primary C C hC.1 S) (element_primary C D hD.1 S)
    (coefficient η m 1 t c C ·) (coefficient η m 1 t c D ·)
    (primeSubsetGenerator (fun P =>P.val) E) (activeConductor C D)
    (finiteSexticRow (activePrime C D) (activeGood C D hC) <| activeExponent C D)
    (finiteSexticRow_mul _ _ _) (QuadraticInitialBound.finiteSexticRow_norm_le_one _ _ _ _)
    (fun h=>star <| finiteSexticRow (activePrime C D) (activeGood C D hC) (activeExponent C D) h)
    (fun a=>Real.log <| ‖eisEmbedding <| element C C hC.1 S a‖^2/A₀)
    (fun b=>Real.log <| ‖eisEmbedding <| element C D hD.1 S b‖^2/B₀)
    (fun _=>Real.log <| K/‖eisEmbedding <| primeSubsetGenerator (fun P =>P.val) E‖^2/
      ‖eisEmbedding <| activeConductor C D‖^2/K₀)
    (fun h=>Real.log <| ‖eisEmbedding h‖^2/H₀)
    (fun h _=>by rw [norm_star];apply QuadraticInitialBound.finiteSexticRow_norm_le_one)
    hV₀ hV₁ U H hH hU hmajor B₁ B₂ hB₁ hB₂ hleft hright
  rw [block_eq_whole η m 1 t S c C D hC hD hCD E rows hrows W V K K₀ H₀ A₀ B₀ hK hK₀ hH₀ hA₀ hB₀,
    norm_mul]
  convert mul_le_mul_of_nonneg_left hh <| norm_nonneg <| scalar C D hC E K A₀ B₀ using 1 <;> ring

variable (C D:EisIdeal)

theorem original_pool_restriction (hC:C≠0)(hD:D≠0)
    (S:EisIdeals)(f:EisIdeal→EisIdeal→ℂ):
    (∑a∈residualPool C hC <| supportedColumns S,∑b∈residualPool D hD <| supportedColumns S,
      if IsCoprime C a ∧ IsCoprime C b ∧ IsCoprime a b then f a b else 0)=
    ∑a:columns C C hC S,∑b:columns C D hD S,
      if IsCoprime (a:EisIdeal) (b:EisIdeal) then f a b else 0:=by
  rw [Finset.sum_coe_sort (columns C C hC S)
    fun a =>∑b:columns C D hD S,if IsCoprime a (b:EisIdeal) then f a b else 0]
  unfold columns
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hca:IsCoprime C a
  · simp only [hca,true_and,ite_true]
    rw [Finset.sum_coe_sort _ fun b =>if IsCoprime a b then f a b else 0,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases hcb:IsCoprime C b <;> simp [hcb]
  · simp [hca]

theorem scalar_norm (hC:Supported C)(E:Finset <| CommonIndex C D)
    (K A₀ B₀:ℝ)(hK:0<K)(_hA₀:0<A₀)(_hB₀:0<B₀):
    ‖scalar C D hC E K A₀ B₀‖=
      ‖inactiveWeight C D E‖*K/
        (‖eisEmbedding <| primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E‖^2*
          ‖eisEmbedding <| activeConductor C D‖*Real.sqrt A₀*Real.sqrt B₀):=by
  have hk :=
    div_pos hK <| sq_pos_of_pos <| norm_pos_iff.mpr <| eisEmbedding_ne_zero
        <| supported_element_ne_zero _ <| subsetGenerator_supported C D hC E
  unfold scalar
  rw [norm_mul,norm_div,norm_mul,
    norm_canonicalNormalizedGauss (activePrime C D) (activeCoprime C D) (activeGood C D hC)
      (common_odd C D hC ·.val) (activeExponent C D)
      (netExponent_ne_zero _ _ _) fun P=>netExponent_lt_six _ _]
  simp only [mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hk,abs_of_nonneg <| norm_nonneg _,abs_of_nonneg <| Real.sqrt_nonneg _]
  ring

end OAI.SevenEighths.CenteredMomentFirstPhysicalSource
