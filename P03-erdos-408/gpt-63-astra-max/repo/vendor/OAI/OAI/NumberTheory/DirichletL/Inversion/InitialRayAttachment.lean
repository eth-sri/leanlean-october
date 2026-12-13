module

public import OAI.NumberTheory.DirichletL.Inversion.InitialPoissonBridge
public import OAI.NumberTheory.DirichletL.Inversion.InitialProfile
public import OAI.NumberTheory.DirichletL.Inversion.InitialArithmetic

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialKernelBridge
open scoped Classical SchwartzMap ContDiff
open ActualEisensteinCubic ConcretePrimeRowBridge ConcreteTraceCRT EisensteinSchwartzPoisson
open UniqueFactorizationMonoid SevenEighths.InverseInitialPoissonBridge
open SevenEighths.InverseInitialOverlap SevenEighths.InverseInitialProfile
local notation "N" => fun I : EisIdeal => 𝒩 I
variable {ι : Type*} [DecidableEq ι] (P : ι → EisIdeal)
  [∀ i, P i |>.IsMaximal] (hinj : Function.Injective P)
  (hg : ∀ i, goodLambda ∉ P i)

private theorem physicalKernel_vector (W₁ W₂ : ℝ → ℂ) (Φ : 𝒮ℂ)
    (Z D m q₀ q₁ q₂ q₃ q₄ q₅ : ℝ) :
    physicalKernel W₁ W₂ Φ Z D m ![q₀,q₁,q₂,q₃,q₄,q₅] =
      ((Z^(-D)*Z^m/(q₁*q₂*Real.sqrt (q₄*q₅)) : ℝ) : ℂ)*
        W₁ (q₀*q₂*q₄/Z^D)*W₂ (q₀*q₂*q₅/Z^D)*
          paperRadialFourier Φ (Z^m*q₃/(q₁*q₂^2*q₄*q₅)) := rfl

def bareOverlapCoefficient (P j : EisIdeal) (η : EisIdeal →* ℂ)
    (a : EisIdeal → ℂ) (c : EisIdeal) : ℂ :=
  (moebius c : ℂ)*η c*a (reconstruct P j c)

def residualOverlapWindow (P j : EisIdeal) (W : ℝ → ℂ) (Z z G : ℝ) (x : ℝ) : ℂ :=
  W <| ((N j/Z^G)*x)/((N <| residual P j)/Z^(z-G))

theorem overlapCoefficient_residual (P j c : EisIdeal) (η : EisIdeal →* ℂ)
    (a : EisIdeal → ℂ) (W : ℝ → ℂ) (Z r z G : ℝ) :
    overlapResidualCoefficient P j η a W Z r z G c =
      bareOverlapCoefficient P j η a c *
        residualOverlapWindow P j W Z z G (N c/Z^(r+z-2*G)) := rfl

section
variable (C d s n₁ n₂ : EisIdeal) (h : Eis)

def physicalCoordinates : Fin 6 → ℝ :=
  ![N C,N d,N s,‖eisEmbedding h‖^2,N n₁,N n₂]

theorem physicalCoordinates_pos
    (hC : C ≠ 0) (hd : d ≠ 0) (hs : s ≠ 0) (h₁ : n₁ ≠ 0) (h₂ : n₂ ≠ 0) (hh : h ≠ 0) :
    ∀ i, 0 < physicalCoordinates C d s n₁ n₂ h i := by
  have hp (I : EisIdeal) (hI : I ≠ 0) : 0 < N I := by
    change 0 < 𝒩 I
    exact_mod_cast Nat.pos_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hI
  intro i
  fin_cases i
  · exact hp C hC
  · exact hp d hd
  · exact hp s hs
  · exact sq_pos_of_pos <| norm_pos_iff.mpr <| eisEmbedding_ne_zero hh
  · exact hp n₁ h₁
  · exact hp n₂ h₂

theorem physicalKernel_common_factor (W₁ W₂ : ℝ → ℂ) (Φ : 𝒮ℂ) (Z D m : ℝ) :
    physicalKernel W₁ W₂ Φ Z D m (physicalCoordinates C d 1 (s*n₁) (s*n₂) h) =
      physicalKernel W₁ W₂ Φ Z D m (physicalCoordinates C d s n₁ n₂ h) := by
  have hroot : Real.sqrt (N s*N n₁*(N s*N n₂)) = N s*Real.sqrt (N n₁*N n₂) := by
    rw [show N s*N n₁*(N s*N n₂) = N s^2*(N n₁*N n₂) from by ring_nf,
      Real.sqrt_mul <| sq_nonneg _,Real.sqrt_sq_eq_abs,abs_of_nonneg <| Nat.cast_nonneg _]
  unfold physicalCoordinates
  rw [physicalKernel_vector,physicalKernel_vector]
  simp only [map_one,Nat.cast_one,map_mul,Nat.cast_mul,mul_one,one_pow]
  rw [hroot]
  have hl : N C*(N s*N n₁)/Z^D = N C*N s*N n₁/Z^D := by ring_nf
  have hr : N C*(N s*N n₂)/Z^D = N C*N s*N n₂/Z^D := by ring_nf
  grind

end

omit [DecidableEq ι] [∀ i, P i |>.IsMaximal] in
theorem pairDivisor_span (E : Finset ι) :
    ⟮primeSubsetGenerator P E⟯ = ∏ i ∈ E,P i :=
  span_idealGenerator _

end OAI.SevenEighths.InverseInitialKernelBridge

namespace OAI.SevenEighths.InverseInitialRayAttachment
open scoped Classical SchwartzMap
open ActualEisensteinCubic ConcretePrimeRowBridge CanonicalQuadraticSieve CanonicalRowCompletion
open CompletedGauss UniqueFactorizationMonoid FirstCauchyArithmetic SecondPassArithmetic
open ConcreteTraceCRT EisensteinSchwartzPoisson InverseInitialPoissonBridge
open InverseInitialKernelBridge InverseInitialArithmetic InverseInitialProfile

def elementCharacter (η : EisIdeal →* ℂ) : Eis →* ℂ where
  toFun x := η ⟮x⟯
  map_one' := by rw [Ideal.span_singleton_one, ←Ideal.one_eq_top, map_one]
  map_mul' x y := by rw [←Ideal.span_singleton_mul_span_singleton,map_mul]

theorem elementCharacter_product {ι : Type*} (η : EisIdeal →* ℂ)
    (p : ι → Eis) (A : Finset ι) :
    elementCharacter η (∏ i ∈ A,p i) = η (∏ i ∈ A,⟮p i⟯) := by
  change η ⟮∏ i ∈ A,p i⟯ = _
  rw [FiniteGaussPhase.span_finset_prod]

section
variable (F : EisIdeals)

section
variable (hF : ∀ I ∈ F,Admissible I)
include hF

theorem poolPrimary_injective :
    Function.Injective (⟮poolPrimary F ·⟯) := by
  intro i k he
  change ⟮poolPrimary F i⟯ = ⟮poolPrimary F k⟯ at he
  rw [poolPrimary_span F hF,poolPrimary_span F hF] at he
  exact Subtype.ext he

theorem poolPrimary_primary
    (i : primePool F) : goodLambda^2 ∣ poolPrimary F i-1 :=
  primaryPrime_spec i.val (poolPrimary_ne_zero F hF i) |>.2.2.2

end

theorem selected_mask (j : EisIdeal) (hj : Admissible j)
    (A : Finset <| primePool F) (hcop : IsCoprime (∏ i ∈ A,i.val) j) :
    rowCoprimeMask (fun i : primePool F => i.val) A (primaryGenerator j)=1 := by
  have hspan := primaryGenerator_spec j (primaryGenerator_admissible j hj) |>.1
  unfold rowCoprimeMask
  split_ifs with h
  · obtain ⟨i,hi,hm⟩ := h
    have hjd : i.val ∣ j := by
      rw [Ideal.dvd_iff_le,←hspan]
      exact Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr hm
    exact False.elim <| Ideal.prime_of_isPrime (NeZero.ne i.val) inferInstance |>.not_isUnit <| hcop.isRelPrime (Finset.dvd_prod_of_mem _ hi) hjd
  · rfl

theorem selected_conjugate_row
    (hF : ∀ I ∈ F,Admissible I) (j : EisIdeal) (hj : Admissible j)
    (hcop : ∀ I ∈ F,IsCoprime I j) (η : EisIdeal →* ℂ) (H : EisIdeal → ℂ) (u : Eis) :
    let : ∀ i : primePool F,⟮poolPrimary F i⟯.IsMaximal :=
      fun i => by rw [poolPrimary_span F hF i]; infer_instance
    (∑ I ∈ F,(moebius I : ℂ)*η I*H I*star (idealRowHom u I)) =
      inputConjugateRow (poolPrimary F) (poolPrimary_good F hF) Finset.univ
        (elementCharacter η) (primaryGenerator j) 1 1
        (fun A => if (∏ i ∈ A,i.val)∈F then H <| ∏ i ∈ A,i.val else 0) u := by
  dsimp only
  rw [InitialMeanSquare.sum_selected_ideals F fun I hI => hF I hI |>.2.1]
  erw [initial_input_row]
  unfold supportConjugateSum
  apply Finset.sum_congr rfl
  intro A hA
  dsimp only
  rw [elementCharacter_product]
  simp only [show spans (poolPrimary F) = fun i => i.val from funext (poolPrimary_span F hF), poolPrimary_span F hF]
  by_cases hAF : (∏ i ∈ A,i.val)∈F
  · simp only [hAF,ite_true]
    rw [selected_mask F j hj A <| hcop _ hAF,mul_one, idealRowHom_eq_idealSexticRow F hF hAF]
    simp only [supportMobius,idealSexticRow,InitialMeanSquare.pool_support_product]
    ring
  · simp [*]

end

section RayModes
variable {ι : Type*} [DecidableEq ι]
  (p : ι → Eis) (hp : ∀ i,p i≠0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i,goodLambda∉⟮p i⟯)
open FirstPassCubeLabels (primeProductNorm primeProductNorm_union)

def initialTest (σ : Finset ι → ℂ) (V : ℝ → ℂ) (Z D : ℝ) (A : Finset ι) : ℂ :=
  σ A*V (primeProductNorm p A/Z^D)

section
variable (Ψ : Eis →* ℂ) (j : Eis)

def initialBeta (G : Finset ι) : ℂ :=
  (‖Ψ (∏ i ∈ G,p i)*rowCoprimeMask (spans p) G j‖^2 : ℝ)

theorem initial_overlap_weight
    (σ : Finset ι → ℂ) (V : ℝ → ℂ) (Z D : ℝ) (G U T : Finset ι) :
    overlapPairWeight p hg Ψ j 1 1 (initialTest p σ V Z D) G U T =
      initialBeta p Ψ j G *
        star (supportMobius (spans p) U *
          secondInputCoefficient p hg Ψ j 1 1 (fun A => σ <| G∪A) U) *
        (supportMobius (spans p) T *
          secondInputCoefficient p hg Ψ j 1 1 (fun A => σ <| G∪A) T) *
        star (V <| primeProductNorm p (G∪U)/Z^D)*V (primeProductNorm p (G∪T)/Z^D) := by
  have hrow (A : Finset ι) :=
    finiteSquarefreeRow_one _ hg A
  simp only [overlapPairWeight,secondInputCoefficient,initialBeta,initialTest,
    hrow,one_pow,mul_one,star_mul]
  ring

end

theorem initial_pair_rays
    (hinj : Function.Injective <| spans p)
    (hc : ∀ i,ringChar (Eis ⧸ ⟮p i⟯)≠2)
    (hpr : ∀ i,goodLambda^2∣p i-1)
    (Ψ : Eis →* ℂ) (j e h : Eis) (σ : Finset ι → ℂ)
    (G U T : Finset ι) (hGU : Disjoint G U) (hGT : Disjoint G T) (hUT : Disjoint U T) :
    star (supportMobius (spans p) U *
      secondInputCoefficient p hg Ψ j 1 1 (fun A => σ <| G∪A) U) *
      (supportMobius (spans p) T *
        secondInputCoefficient p hg Ψ j 1 1 (fun A => σ <| G∪A) T) *
      activeGaussRowFactor p hp hinj hg T U e h =
    ∑ ρ : SecondRayIndex,secondRayCoefficient ρ *
      star (initialColumn p hp hcop hg (secondRayMinus Ψ ρ) j (∏ i ∈ G,p i) e h
        (fun A => σ <| G∪A) U) *
      initialColumn p hp hcop hg (secondRayPlus Ψ ρ) j (∏ i ∈ G,p i) e (-h)
        (fun A => σ <| G∪A) T := by
  have hm (A : Finset ι) (hAG : Disjoint A G) :
      secondInputCoefficient p hg Ψ (j*∏ i ∈ G,p i) 1 1 (fun A => σ <| G∪A) A =
        secondInputCoefficient p hg Ψ j 1 1 (fun A => σ <| G∪A) A := by
    erw [secondInputCoefficient_fixed_mask,commonProduct_mask p hg hinj]
    simp only [hAG,ite_true,one_mul]
  have he := second_gauss_ray_expansion p hp hcop hg hinj hc hpr Ψ Ψ
    (j*∏ i ∈ G,p i) 1 1 e h (fun A => σ <| G∪A) (fun A => σ <| G∪A) U T hUT
  rw [hm U hGU.symm,hm T hGT.symm] at he
  simpa only [Fintype.sum_prod_type,secondRayCoefficient,secondRayMinus,secondRayPlus,
    initialColumn_eq_secondPre] using he

section
variable (Ψ : Eis →* ℂ) (j : Eis) (σ : Finset ι → ℂ) (V : ℝ → ℂ) (Φ : 𝒮ℂ) (Z D m : ℝ)
  (G U T E : Finset ι)

omit [MaximalSpans p] in

theorem initial_product_kernel (hGU : Disjoint G U) (hGT : Disjoint G T)
    (hUT : Disjoint U T) (h : Eis) :
    physicalKernel (fun x => star <| V x) V Φ Z D m
      (physicalCoordinates (sourceIdeal p G) (sourceIdeal p E) 1
        (sourceIdeal p U) (sourceIdeal p T) h) =
    ((Z^(-D) : ℝ) : ℂ)*star (V <| primeProductNorm p (G∪U)/Z^D)*
      V (primeProductNorm p (G∪T)/Z^D)*
      ((Z^m : ℝ) : ℂ)/(‖eisEmbedding <| ∏ i : activeSupport T U,p i.val‖ : ℂ) *
      (1/(‖eisEmbedding <| primeSubsetGenerator (spans p) E‖^2 : ℝ)) *
      paperRadialFourier Φ (Z^m*‖eisEmbedding h‖^2/
        (‖eisEmbedding <| primeSubsetGenerator (spans p) E‖^2 *
          ‖eisEmbedding <| ∏ i : activeSupport T U,p i.val‖^2)) := by
  have hn := active_norm_sq_disjoint p U T hUT
  have hr : Real.sqrt (primeProductNorm p U*primeProductNorm p T) =
      ‖eisEmbedding <| ∏ i : activeSupport T U,p i.val‖ := by
    rw [←hn,Real.sqrt_sq_eq_abs,abs_of_nonneg <| norm_nonneg _]
  have he : 𝒩 (sourceIdeal p E) =
      ‖eisEmbedding <| primeSubsetGenerator (spans p) E‖^2 := by
    rw [primeSubsetGenerator_norm_sq,sourceIdeal,FiniteGaussPhase.span_finset_prod]
  have hnorm (A : Finset ι) : 𝒩 (sourceIdeal p A)=primeProductNorm p A :=
    eisEmbedding_norm_sq_eq_absNorm_span _ |>.symm
  unfold physicalKernel physicalCoordinates
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    hnorm,map_one,Nat.cast_one,mul_one,one_pow]
  rw [hr,←hnorm E,he,hn,
    primeProductNorm_union p G U hGU,primeProductNorm_union p G T hGT]
  push_cast
  ring_nf

def initialPhysicalMode (h : Eis) : ℂ :=
  initialBeta p Ψ j G * (moebius <| sourceIdeal p E : ℂ) *
    (∑ ρ : SecondRayIndex,secondRayCoefficient ρ *
      star (initialColumn p hp hcop hg (secondRayMinus Ψ ρ) j (∏ i ∈ G,p i)
        (primeSubsetGenerator (spans p) E) h (fun A => σ <| G∪A) U) *
      initialColumn p hp hcop hg (secondRayPlus Ψ ρ) j (∏ i ∈ G,p i)
        (primeSubsetGenerator (spans p) E) (-h) (fun A => σ <| G∪A) T) *
    physicalKernel (fun x => star <| V x) V Φ Z D m
      (physicalCoordinates (sourceIdeal p G) (sourceIdeal p E) 1
        (sourceIdeal p U) (sourceIdeal p T) h)

end

variable (hinj : Function.Injective <| spans p)
  (hc : ∀ i,ringChar (Eis ⧸ ⟮p i⟯)≠2) (hpr : ∀ i,goodLambda^2∣p i-1)
include hinj hc hpr

section
variable (F : Finset ι) (Ψ : Eis →* ℂ) (j : Eis) (σ : Finset ι → ℂ) (V : ℝ → ℂ) (Φ : 𝒮ℂ)

theorem normalized_overlap_mode (Z D m : ℝ) (G U T E : Finset ι)
    (hGU : Disjoint G U) (hGT : Disjoint G T) (hUT : Disjoint U T) (h : Eis) :
    ((Z^(-D) : ℝ) : ℂ)*
      overlapPairWeight p hg Ψ j 1 1 (initialTest p σ V Z D) G U T *
      (((Z^m : ℝ) : ℂ)/(‖eisEmbedding <| ∏ i : activeSupport T U,p i.val‖ : ℂ)) *
      ((moebius <| ∏ i ∈ E,⟮p i⟯ : ℂ)/
        (‖eisEmbedding <| primeSubsetGenerator (spans p) E‖^2 : ℝ)) *
      (paperRadialFourier Φ (Z^m*‖eisEmbedding h‖^2/
        (‖eisEmbedding <| primeSubsetGenerator (spans p) E‖^2 *
          ‖eisEmbedding <| ∏ i : activeSupport T U,p i.val‖^2)) *
        activeGaussRowFactor p hp hinj hg T U
          (primeSubsetGenerator (spans p) E) h) =
      initialPhysicalMode p hp hcop hg Ψ j σ V Φ Z D m G U T E h := by
  rw [initial_overlap_weight]
  unfold initialPhysicalMode
  rw [←initial_pair_rays p hp hcop hg hinj hc hpr Ψ j _ h σ G U T hGU hGT hUT,
    initial_product_kernel p V Φ Z D m G U T E hGU hGT hUT h]
  simp only [sourceIdeal,FiniteGaussPhase.span_finset_prod]
  ring

theorem initial_input_physical {Z : ℝ} (hZ : 0<Z) (D m : ℝ) :
    (∑' u : Eis,Φ (‖eisEmbedding u‖^2/Z^m)*
      (‖((Z^(-D/2) : ℝ) : ℂ)*inputConjugateRow p hg F Ψ j 1 1
        (initialTest p σ V Z D) u‖^2 : ℝ)) =
    ∑ G ∈ F.powerset,∑ U ∈ (F\G).powerset,∑ T ∈ (F\G).powerset,
      if Disjoint U T then ∑ E ∈ G.powerset,∑' h : Eis,
        initialPhysicalMode p hp hcop hg Ψ j σ V Φ Z D m G U T E h else 0 := by
  simp only [norm_mul,mul_pow,norm_rpow_half_sq hZ D,Complex.ofReal_mul]
  have hs : (∑' u : Eis,Φ (‖eisEmbedding u‖^2/Z^m)*
      (((Z^(-D) : ℝ) : ℂ)*(‖inputConjugateRow p hg F Ψ j 1 1
        (initialTest p σ V Z D) u‖^2 : ℝ))) =
      ((Z^(-D) : ℝ) : ℂ)*(∑' u : Eis,Φ (‖eisEmbedding u‖^2/Z^m)*
        (‖inputConjugateRow p hg F Ψ j 1 1 (initialTest p σ V Z D) u‖^2 : ℝ)) := by
    rw [←tsum_mul_left]
    apply tsum_congr
    intro u
    ring
  rw [hs,inputConjugateRow_smoothed_second_poisson p hg hp hinj hc F Ψ j 1 1
    (initialTest p σ V Z D) Φ (Z^m) <| Real.rpow_pos_of_pos hZ m]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro G hG
  apply Finset.sum_congr rfl
  intro U hU
  apply Finset.sum_congr rfl
  intro T hT
  by_cases hUT : Disjoint U T
  · simp only [hUT,ite_true]
    have hGU := Finset.disjoint_of_subset_right
      (Finset.mem_powerset.mp hU) disjoint_sdiff_self_right
    have hGT := Finset.disjoint_of_subset_right
      (Finset.mem_powerset.mp hT) disjoint_sdiff_self_right
    unfold maskedSecondDual
    simp only [Finset.mul_sum,←tsum_mul_left]
    apply Finset.sum_congr rfl
    intro E hE
    apply tsum_congr
    intro h
    convert normalized_overlap_mode p hp hcop hg hinj hc hpr Ψ j σ V Φ
      Z D m G U T E hGU hGT hUT h using 1
    ring
  · simp only [hUT,ite_false,mul_zero]

end

theorem initialPhysicalMode_summable (Ψ : Eis →* ℂ) (j : Eis) (σ : Finset ι → ℂ)
    (V : ℝ → ℂ) (Φ : 𝒮ℂ) {Z : ℝ} (hZ : 0<Z) (D m : ℝ)
    (G U T E : Finset ι) (hGU : Disjoint G U) (hGT : Disjoint G T)
    (hUT : Disjoint U T) :
    Summable <| initialPhysicalMode p hp hcop hg Ψ j σ V Φ Z D m G U T E := by
  have hs := secondPairRadialMode_summable p hp hg hinj U T
    (primeSubsetGenerator (spans p) E) (primeSubsetGenerator_ne_zero _ _)
    Φ (Z^m) <| Real.rpow_pos_of_pos hZ m
  have hs' := hs.mul_left ((moebius <| ∏ i ∈ E,⟮p i⟯ : ℂ)/
    (‖eisEmbedding <| primeSubsetGenerator (spans p) E‖^2 : ℝ)) |>.mul_left
    <| ((Z^(-D) : ℝ) : ℂ)*overlapPairWeight p hg Ψ j 1 1 (initialTest p σ V Z D) G U T
  apply hs'.congr
  intro h
  rw [←normalized_overlap_mode p hp hcop hg hinj hc hpr Ψ j σ V Φ
    Z D m G U T E hGU hGT hUT h]
  unfold secondPairRadialMode
  ring

end RayModes

end OAI.SevenEighths.InverseInitialRayAttachment
