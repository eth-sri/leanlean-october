module

public import OAI.NumberTheory.DirichletL.Moments.HeckeWindowEnergy
public import OAI.NumberTheory.DirichletL.Moments.Scale

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstAssembly
open scoped Classical
open CanonicalRowCompletion CanonicalQuadraticSieve CenteredMomentFirstColumns
open CenteredMomentMobiusRegroup CenteredMomentChildAssembly CenteredMomentGaussEnergy
open RayFourExpansion

def originalPhase (e r : Eis) (ρ : Eis → ℂ) (a b : Eis) : ℂ :=
  idealRowHom e ⟮a⟯*star (idealRowHom e ⟮b⟯)*ρ e*
    (idealRowHom (b*r) ⟮a⟯*star (idealRowHom (a*r) ⟮b⟯)*ρ (a*b))

theorem originalPhase_eq (e r a b : Eis) (ρ : Eis → ℂ)
    (hρ : ∀ x y,ρ (x*y)=ρ x*ρ y)
    (ha : Supported ⟮a⟯) (hb : Supported ⟮b⟯)
    (hpa : ConcretePrimeRowBridge.goodLambda^2∣a-1)
    (hpb : ConcretePrimeRowBridge.goodLambda^2∣b-1) (hab : IsCoprime a b) :
    originalPhase e r ρ a b=firstExtension e r ρ a b :=
  first_phase_columns e r a b ρ hρ ha hb hpa hpb hab

theorem first_divisor_pair {α β : Type*} (L : EisIdeal)
    (a : α → Eis) (b : β → Eis) (ha : ∀ i,Supported ⟮a i⟯)
    (hb : ∀ j,Supported ⟮b j⟯)
    (c : α → ℂ) (d : β → ℂ) (e r : Eis) (ρ : Eis → ℂ) (h : Eis)
    (i : α) (j : β) (K : ℂ) :
    (if L∣⟮a i⟯ ∧ L∣⟮b j⟯ then
      firstExtension e r ρ (a i) (b j)*(c i*star (d j))*
        (gaussRow (a i) (ha i) h*star (gaussRow (b j) (hb j) <| -h))*K else 0) =
    ρ e*∑ χ : RayCharacter,∑ ξ : RayCharacter,
      pairCoeff firstPhaseTable χ ξ*
        (divisorCoefficient L a (fun i => c i*leftCoefficient e r ρ (a i)) χ i*gaussRow (a i) (ha i) h*
          star (divisorCoefficient L b (fun j => d j*rightCoefficient e r ρ (b j)) (ξ⁻¹) j*
            gaussRow (b j) (hb j) (-h)))*K := by
  by_cases hi : L∣⟮a i⟯
  · by_cases hj : L∣⟮b j⟯
    · simp only [hi,hj,and_self,ite_true,divisorCoefficient,star_mul,rayCharacter_inverse_star]
      rw [firstExtension_separated e r (a i) (b j) ρ (ha i) <| hb j]
      simp only [Finset.mul_sum,Finset.sum_mul,star_mul,rayCharacter_inverse_star]
      apply Finset.sum_congr rfl
      intro χ hχ
      apply Finset.sum_congr rfl
      intro ξ hξ
      ring
    · simp only [hi,hj,and_false,ite_false,divisorCoefficient,ite_true,zero_mul,star_zero,
        mul_zero,Finset.sum_const_zero]
  · simp only [hi,false_and,ite_false,divisorCoefficient,zero_mul,mul_zero,Finset.sum_const_zero]

theorem finite_first_children {α β : Type*} (S : Finset α) (T : Finset β)
    (a : α → Eis) (b : β → Eis) (ha : ∀ i,Supported ⟮a i⟯)
    (hb : ∀ j,Supported ⟮b j⟯)
    (hpa : ∀ i,ConcretePrimeRowBridge.goodLambda^2∣a i-1)
    (hpb : ∀ j,ConcretePrimeRowBridge.goodLambda^2∣b j-1)
    (c : α → ℂ) (d : β → ℂ) (e r : Eis) (ρ : Eis → ℂ)
    (hρ : ∀ x y,ρ (x*y)=ρ x*ρ y) (h : Eis) (K : α → β → ℂ) :
    (∑ i∈S,∑ j∈T,(if IsCoprime (a i) <| b j then originalPhase e r ρ (a i) <| b j else 0)*
      (c i*star (d j))*(gaussRow (a i) (ha i) h*star (gaussRow (b j) (hb j) <| -h))*K i j) =
    ∑ L∈divisorPool T <| spans b,
      (UniqueFactorizationMonoid.moebius L:ℂ)*ρ e*
        ∑ χ : RayCharacter,∑ ξ : RayCharacter,
          pairCoeff firstPhaseTable χ ξ*∑ i∈S,∑ j∈T,
            divisorCoefficient L a (fun i => c i*leftCoefficient e r ρ (a i)) χ i*gaussRow (a i) (ha i) h*
              star (divisorCoefficient L b (fun j => d j*rightCoefficient e r ρ (b j)) (ξ⁻¹) j*
                gaussRow (b j) (hb j) (-h))*K i j := by
  have ht (i : α) (j : β) :
      (if IsCoprime (a i) <| b j then originalPhase e r ρ (a i) <| b j else 0)*
        (c i*star (d j))*(gaussRow (a i) (ha i) h*star (gaussRow (b j) (hb j) <| -h))*K i j =
      if IsCoprime ⟮a i⟯ ⟮b j⟯ then
        firstExtension e r ρ (a i) (b j)*(c i*star (d j))*
          (gaussRow (a i) (ha i) h*star (gaussRow (b j) (hb j) <| -h))*K i j else 0 := by
    rw [Ideal.isCoprime_span_singleton_iff]
    by_cases hc : IsCoprime (a i) (b j)
    · simp only [hc,ite_true,originalPhase_eq e r (a i) (b j) ρ hρ (ha i) (hb j) (hpa i) (hpb j) hc]
    · simp only [hc,ite_false,zero_mul]
  simp_rw [ht]
  rw [finite_pair_mobius S T (spans a) (spans b)
    fun j _ => hb j |>.1]
  apply Finset.sum_congr rfl
  intro L hL
  simp_rw [first_divisor_pair L a b ha hb c d e r ρ h]
  simp_rw [← Finset.mul_sum (s:=T),← Finset.mul_sum (s:=S)]
  rw [pair_ray_fubini]
  ring

end OAI.SevenEighths.CenteredMomentFirstAssembly

namespace OAI.SevenEighths.CenteredMomentFirstFrequency
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT CanonicalQuadraticSieve
open CenteredMomentFirstNormalization CenteredMomentFirstReduced CenteredMomentFirstAssembly
open CenteredMomentSupportedCorrelation CenteredMomentGaussEnergy

variable {ι : Type*} [Fintype ι] (P : ι → EisIdeal) [∀ i,P i |>.IsMaximal]
  (hcop : Pairwise <| Function.onFun IsCoprime P)
  (hg : ∀ i,ConcretePrimeRowBridge.goodLambda ∉ P i) (hchar : ∀ i,ringChar (Eis ⧸ P i)≠2)
  (j : ι → ℕ) (hj0 : ∀ i,j i≠0) (hj6 : ∀ i,j i<6) (e a b : Eis) (ha : Supported ⟮a⟯)
  (hb : Supported ⟮b⟯) (har : IsCoprime a <| b*finitePrimeModulus P)
  (hbr : IsCoprime b <| finitePrimeModulus P) (k : ℝ) (h : Eis)

include hchar hj0 hj6 har hbr in
theorem normalized_dilated_frequency :
    let r := finitePrimeModulus P
    let G := principalSexticRow P hcop hg j r <| span_finitePrimeModulus P
    let ρ := finiteSexticRow P hg j
    tripleRow a b r (supportedModulusCharacter a ha) (supportedModulusCharacter b hb)⁻¹ G e*
      ((k/‖eisEmbedding <| a*(b*r)‖^2:ℝ):ℂ)*
      tripleFourier a b r (supported_element_ne_zero a ha) (supported_element_ne_zero b hb)
        (finitePrimeModulus_ne_zero P) (supportedModulusCharacter a ha) (supportedModulusCharacter b hb)⁻¹ G h =
      (k:ℂ)*canonicalNormalizedGauss P hcop hg j/(‖eisEmbedding r‖:ℂ)*star (ρ h)*
        originalPhase e r ρ a b*
        (gaussRow a ha h/(‖eisEmbedding a‖:ℂ)*star (gaussRow b hb (-h)/(‖eisEmbedding b‖:ℂ))) := by
  dsimp only
  let := finite_quotient_span <| supported_element_ne_zero b hb
  have he := normalized_active_coefficient P hcop hg hchar j hj0 hj6 a b ha hb har hbr h
  dsimp only at he
  rw [Complex.ofReal_div]
  calc
    _ = (k:ℂ)*tripleRow a b (finitePrimeModulus P) (supportedModulusCharacter a ha)
        (supportedModulusCharacter b hb)⁻¹
        (principalSexticRow P hcop hg j (finitePrimeModulus P) <| span_finitePrimeModulus P) e*
        (tripleFourier a b (finitePrimeModulus P) (supported_element_ne_zero a ha) (supported_element_ne_zero b hb)
          (finitePrimeModulus_ne_zero P) (supportedModulusCharacter a ha) (supportedModulusCharacter b hb)⁻¹
          (principalSexticRow P hcop hg j (finitePrimeModulus P) <| span_finitePrimeModulus P) h /
          (‖eisEmbedding <| a*(b*finitePrimeModulus P)‖^2:ℝ)) := by ring
    _ = _ := by
      rw [he,tripleRow,← MulChar.star_apply',supportedModulusCharacter_mk,
        supportedModulusCharacter_mk,
        principalSexticRow_mk P hcop hg j (finitePrimeModulus P) (span_finitePrimeModulus P) e]
      simp only [originalPhase,Complex.star_def,map_div₀,Complex.conj_ofReal]
      ring

def dilatedFrequency : ℂ :=
  let r := finitePrimeModulus P
  let G := principalSexticRow P hcop hg j r <| span_finitePrimeModulus P
  tripleRow a b r (supportedModulusCharacter a ha) (supportedModulusCharacter b hb)⁻¹ G e*
    ((k/‖eisEmbedding <| a*(b*r)‖^2:ℝ):ℂ)*
    tripleFourier a b r (supported_element_ne_zero a ha) (supported_element_ne_zero b hb)
      (finitePrimeModulus_ne_zero P) (supportedModulusCharacter a ha) (supportedModulusCharacter b hb)⁻¹ G h

end OAI.SevenEighths.CenteredMomentFirstFrequency

namespace OAI.SevenEighths.CenteredMomentFirstWholeKernel
open scoped Classical SchwartzMap
open ActualEisensteinCubic ConcreteTraceCRT CanonicalQuadraticSieve EisensteinSchwartzPoisson
open CenteredMomentFirstFrequency CenteredMomentGaussEnergy CenteredMomentFirstAssembly
open CenteredMomentSupportedCorrelation CenteredMomentScale CenteredMomentSmooth

def windows (V : Fin 4 → ℝ → ℂ) (K H A B K₀ H₀ A₀ B₀ : ℝ) : ℂ :=
  V 0 (Real.log <| K/K₀)*V 1 (Real.log <| H/H₀)*
    V 2 (Real.log <| A/A₀)*V 3 (Real.log <| B/B₀)

theorem dilated_frequency_whole_kernel {ι : Type*} [Fintype ι]
    (P : ι → EisIdeal) [∀ i,P i |>.IsMaximal]
    (hcop : Pairwise <| Function.onFun IsCoprime P)
    (hg : ∀ i,ConcretePrimeRowBridge.goodLambda ∉ P i)
    (hchar : ∀ i,ringChar (Eis ⧸ P i)≠2)
    (j : ι → ℕ) (hj0 : ∀ i,j i≠0) (hj6 : ∀ i,j i<6)
    (e a b : Eis) (ha : Supported ⟮a⟯) (hb : Supported ⟮b⟯)
    (har : IsCoprime a <| b*finitePrimeModulus P) (hbr : IsCoprime b <| finitePrimeModulus P)
    (k : ℝ) (hk : 0<k) (h : Eis) (hh : h≠0)
    (W : 𝒮ℂ) (V : Fin 4 → ℝ → ℂ) (K₀ H₀ A₀ B₀ : ℝ)
    (hK₀ : 0<K₀) (hH₀ : 0<H₀) (hA₀ : 0<A₀) (hB₀ : 0<B₀) :
    let r := finitePrimeModulus P
    let ρ := finiteSexticRow P hg j
    let kr := k/‖eisEmbedding r‖^2
    dilatedFrequency P hcop hg j e a b ha hb k h *
      windows V kr (‖eisEmbedding h‖^2) (‖eisEmbedding a‖^2) (‖eisEmbedding b‖^2) K₀ H₀ A₀ B₀ *
      paperRadialFourier W (k*‖eisEmbedding h‖^2/‖eisEmbedding <| a*(b*r)‖^2)=
      (k:ℂ)*canonicalNormalizedGauss P hcop hg j/
        ((‖eisEmbedding r‖:ℂ)*(Real.sqrt A₀:ℂ)*(Real.sqrt B₀:ℂ))*
        star (ρ h)*originalPhase e r ρ a b *
        (gaussRow a ha h*star (gaussRow b hb <| -h))*
        wholeKernel W V (K₀*H₀/(A₀*B₀))
          (Real.log <| kr/K₀) (Real.log <| ‖eisEmbedding h‖^2/H₀)
          (Real.log <| ‖eisEmbedding a‖^2/A₀) (Real.log <| ‖eisEmbedding b‖^2/B₀) := by
  dsimp only
  have haN := norm_pos_iff.mpr <| eisEmbedding_ne_zero <| supported_element_ne_zero a ha
  have hbN := norm_pos_iff.mpr <| eisEmbedding_ne_zero <| supported_element_ne_zero b hb
  have hrN :=
    norm_pos_iff.mpr <| eisEmbedding_ne_zero <| finitePrimeModulus_ne_zero P
  have hk' := div_pos hk <| sq_pos_of_pos hrN
  rw [show dilatedFrequency P hcop hg j e a b ha hb k h=_ from
    normalized_dilated_frequency P hcop hg hchar j hj0 hj6 e a b ha hb har hbr k h,
    wholeKernel_actual W V _ _ _ _ K₀ H₀ A₀ B₀ hk' (sq_pos_of_pos <| norm_pos_iff.mpr <| eisEmbedding_ne_zero hh)
    (sq_pos_of_pos haN) (sq_pos_of_pos hbN) hK₀ hH₀ hA₀ hB₀]
  have harg : k*‖eisEmbedding h‖^2/‖eisEmbedding <| a*(b*finitePrimeModulus P)‖^2=
      k/‖eisEmbedding <| finitePrimeModulus P‖^2*‖eisEmbedding h‖^2/
        (‖eisEmbedding a‖^2*‖eisEmbedding b‖^2) := by
    simp only [map_mul,norm_mul]
    ring
  rw [harg]
  simp only [windows,Real.sqrt_sq haN.le,Real.sqrt_sq hbN.le,
    Complex.star_def,map_div₀,Complex.conj_ofReal]
  have hA := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hA₀).ne'
  have hB := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hB₀).ne'
  have hr := Complex.ofReal_ne_zero.mpr hrN.ne'
  grind

end OAI.SevenEighths.CenteredMomentFirstWholeKernel
