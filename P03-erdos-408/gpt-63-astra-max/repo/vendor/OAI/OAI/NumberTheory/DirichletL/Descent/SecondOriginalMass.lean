module

public import OAI.NumberTheory.DirichletL.Descent.SecondPuncture

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

section
open scoped Classical
open FirstPassCubeLabels
variable {ι : Type*} [DecidableEq ι] (p : ι → Eis) (hp : ∀ i, p i ≠ 0)
  [MaximalSpans p]

variable (E G : Finset ι) (hE : E ⊆ G)
include hE

include hp in
omit [∀ (i : ι), ⟮p i⟯.IsMaximal] in
theorem second_residual_norm_eq_div :
    primeProductNorm p (G\E) = primeProductNorm p G/primeProductNorm p E := by
  rw [show primeProductNorm p G = primeProductNorm p E*primeProductNorm p (G\E) by
    rw [←primeProductNorm_union p E (G\E) Finset.disjoint_sdiff,Finset.union_sdiff_of_subset hE]]
  field_simp [primeProductNorm_pos p hp E |>.ne']

include hp in

omit [∀ (i : ι), ⟮p i⟯.IsMaximal] in
theorem second_residual_norm_power_bound (Z g theta eta : ℝ) (hZ : 0 < Z)
    (hg : primeProductNorm p G ≤ Z^(g+eta))
    (hd : Z^(theta-eta) ≤ primeProductNorm p E) :
    primeProductNorm p (G\E) ≤ Z^(g-theta+2*eta) := by
  rw [second_residual_norm_eq_div p hp E G hE]
  exact le_of_le_of_eq
    (div_le_div₀ (Real.rpow_pos_of_pos hZ _).le hg
      (Real.rpow_pos_of_pos hZ _) hd)
    <| Eq.trans (Real.rpow_sub hZ _ _).symm <| by ring

end

section
open scoped Classical
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic
open ConcreteTraceCRT (eisEmbedding)
variable {ι : Type*} [DecidableEq ι] (p : ι → Eis)
  (hp : ∀ i, p i ≠ 0)

section
variable {Jo Jn : ℕ} (x : MarkedSecondSource ι Jo Jn)

include hp in

theorem actual_second_common_center
    (hE : x.second.divisor ⊆ x.second.sourceCommon)
    (Z g theta eta : ℝ) (hZ : 1 < Z)
    (hG : primeProductNorm p x.second.sourceCommon ≤ Z^(g+eta))
    (hD : Z^(theta-eta) ≤ primeProductNorm p x.second.divisor) :
    -2*eta ≤ g-theta := by
  have hh' := Real.rpow_le_rpow_left_iff hZ |>.mp <| hD.trans <| primeProductNorm_mono p hp hE |>.trans hG
  linarith

include hp in

theorem actual_second_label_center (Z ell j eta : ℝ) (hZ : 1 < Z)
    (h1 : ‖eisEmbedding <| primeProduct p x.cube.support x.cube.leftExponent‖^2 ≤ Z^(ell+eta))
    (h2 : ‖eisEmbedding <| primeProduct p x.cube.support x.cube.rightExponent‖^2 ≤ Z^(ell+eta))
    (hJ : Z^(j-eta) ≤ ‖eisEmbedding <| jLabel p x.cube.support
      (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit‖^2) :
    j ≤ 2*ell+3*eta := by
  have hh := hJ.trans (cube_label_norm_bounds p hp x.cube.support x.cube.leftExponent x.cube.rightExponent
    x.cube.leftBit x.cube.rightBit x.cube.support_pos (Z^(ell+eta))
      (Real.rpow_pos_of_pos (zero_lt_one.trans hZ) _).le h1 h2).1
  rw [←Real.rpow_mul_natCast (zero_lt_one.trans hZ).le] at hh
  have hh' := Real.rpow_le_rpow_left_iff hZ |>.mp hh
  norm_num at hh'
  linarith

end
variable [MaximalSpans p]

include hp in

theorem actual_second_q0_power_bound
    {Jo Jn : ℕ} (x : MarkedSecondSource ι Jo Jn) (u v : Eisˣ)
    (Z ell R j eta : ℝ) (hZ : 0 < Z)
    (h1 : ‖eisEmbedding <| primeProduct p x.cube.support x.cube.leftExponent‖^2 ≤ Z^(ell+eta))
    (h2 : ‖eisEmbedding <| primeProduct p x.cube.support x.cube.rightExponent‖^2 ≤ Z^(ell+eta))
    (hactive : primeProductNorm p (cubeActiveSupport x.cube.support
      (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit) ≤ Z^(R+eta))
    (hJ : Z^(j-eta) ≤ ‖eisEmbedding <| jLabel p x.cube.support
      (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit‖^2) :
    𝒩 (actualSecondChild p u v x).1.q0 ≤ Z^(ell+R/2-j+5*eta/2) := by
  have hb := cube_label_norm_bounds p hp x.cube.support x.cube.leftExponent x.cube.rightExponent
    x.cube.leftBit x.cube.rightBit x.cube.support_pos (Z^(ell+eta))
      (Real.rpow_pos_of_pos hZ _).le h1 h2 |>.2.2
  have ha : ‖eisEmbedding <| ∏ i ∈ cubeActiveSupport x.cube.support
      (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit,p i‖ ≤
      Z^((R+eta)/2) := by
    apply sq_le_sq₀ (norm_nonneg _) (Real.rpow_pos_of_pos hZ _).le |>.mp
    rw [←Real.rpow_mul_natCast hZ.le]
    norm_num
    simpa only [primeProductNorm,map_prod,norm_prod] using hactive
  change 𝒩 ⟮b0Label p x.cube.support
    (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit⟯ ≤ _
  rw [←eisEmbedding_norm_sq_eq_absNorm_span]
  apply hb.trans
  calc
    _ ≤ Z^(ell+eta+(R+eta)/2-(j-eta)) :=
      le_of_le_of_eq (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ha <| by positivity)
        (Real.rpow_pos_of_pos hZ _) hJ) <| by
      rw [←Real.rpow_add hZ,←Real.rpow_sub hZ]
    _ = _ := by congr 1; ring

end

section
open scoped Classical
open InverseSecondFibers ActualEisensteinCubic FirstPassCubeLabels
open InverseInitialArithmetic (sourceIdeal)
open ConcreteTraceCRT (eisEmbedding)

lemma nonzero_ideal_norm_one (I : EisIdeal) (hI : I ≠ 0) : 1 ≤ 𝒩 I := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hI

variable (K : ℕ) (ε : ℝ) (hε : 0 < ε)
include hε

theorem triple_normalized_mass_source_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (Γ : Finset OuterTriple) (B T R : ℝ),
      0 < B → 0 < T → 0 < R →
      (∀ γ ∈ Γ, γ.q0 ≠ 0 ∧ γ.quotient ≠ 0 ∧ γ.residual ≠ 0) →
      (∀ γ ∈ Γ, 𝒩 γ.q0 ≤ B ∧
        𝒩 γ.quotient ≤ T ∧ 𝒩 γ.residual ≤ R) →
      (B*T*R)⁻¹ * (∑ γ ∈ Γ, tripleDivisorWeight K γ) ≤ C*(B*T*R)^ε := by
  obtain ⟨C,hC,hb⟩ := triple_normalized_mass K ε hε
  refine ⟨C,hC,?_⟩
  intro Γ B T R hB hT hR hz hn
  rcases Γ.eq_empty_or_nonempty with he|⟨γ,hγ⟩
  · subst Γ
    simp only [Finset.sum_empty,mul_zero]
    positivity
  · obtain ⟨hq,ht,hr⟩ := hz γ hγ
    obtain ⟨hqb,htb,hrb⟩ := hn γ hγ
    exact hb Γ B T R (nonzero_ideal_norm_one _ hq |>.trans hqb)
      (nonzero_ideal_norm_one _ ht |>.trans htb) (nonzero_ideal_norm_one _ hr |>.trans hrb) hz hn

theorem actual_second_normalized_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [DecidableEq ι] (p : ι → Eis)
      (_hp : ∀ i, p i ≠ 0) [MaximalSpans p]
      {Jo Jn : ℕ} (source : Finset <| MarkedSecondSource ι Jo Jn) (u v : Eisˣ)
      (Z ell R j t g theta eta : ℝ), 0 < Z →
      (∀ x ∈ source, x.quotient ≠ 0) →
      (∀ x ∈ source, x.second.divisor ⊆ x.second.sourceCommon) →
      (∀ x ∈ source, ‖eisEmbedding <| primeProduct p x.cube.support x.cube.leftExponent‖^2 ≤ Z^(ell+eta)) →
      (∀ x ∈ source, ‖eisEmbedding <| primeProduct p x.cube.support x.cube.rightExponent‖^2 ≤ Z^(ell+eta)) →
      (∀ x ∈ source, primeProductNorm p (cubeActiveSupport x.cube.support
        (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit) ≤ Z^(R+eta)) →
      (∀ x ∈ source, Z^(j-eta) ≤ ‖eisEmbedding <| jLabel p x.cube.support
        (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit‖^2) →
      (∀ x ∈ source, 𝒩 x.quotient ≤ Z^(t+eta)) →
      (∀ x ∈ source, primeProductNorm p x.second.sourceCommon ≤ Z^(g+eta)) →
      (∀ x ∈ source, Z^(theta-eta) ≤ primeProductNorm p x.second.divisor) →
      Z^(-(ell+R/2-j+t+g-theta+11*eta/2)) *
        (∑ γ ∈ actualSecondTriples p u v source,tripleDivisorWeight K γ) ≤
        C*Z^((ell+R/2-j+t+g-theta+11*eta/2)*ε) := by
  obtain ⟨C,hC,hb⟩ := triple_normalized_mass_source_bounds K ε hε
  refine ⟨C,hC,?_⟩
  intro ι _ p hp _ Jo Jn source u v Z ell R j t g theta eta hZ ht hE h1 h2 ha hJ hT hG hD
  have hz : ∀ γ ∈ actualSecondTriples p u v source,
      γ.q0 ≠ 0 ∧ γ.quotient ≠ 0 ∧ γ.residual ≠ 0 := by
    intro γ hγ
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hγ
    exact actualSecondChild_nonzero p hp u v x (ht x hx) |>.2
  have hn : ∀ γ ∈ actualSecondTriples p u v source,
      𝒩 γ.q0 ≤ Z^(ell+R/2-j+5*eta/2) ∧
      𝒩 γ.quotient ≤ Z^(t+eta) ∧
      𝒩 γ.residual ≤ Z^(g-theta+2*eta) := by
    intro γ hγ
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hγ
    refine ⟨actual_second_q0_power_bound p hp x u v Z ell R j eta hZ
      (h1 x hx) (h2 x hx) (ha x hx) <| hJ x hx,hT x hx,?_⟩
    have hr := second_residual_norm_power_bound p hp _ _ (hE x hx) Z g theta eta hZ (hG x hx) <| hD x hx
    change 𝒩 (sourceIdeal p (x.second.sourceCommon\x.second.divisor)) ≤ _
    simpa only [sourceIdeal,←eisEmbedding_norm_sq_eq_absNorm_span,primeProductNorm] using hr
  have hm := hb (actualSecondTriples p u v source)
    (Z^(ell+R/2-j+5*eta/2)) (Z^(t+eta)) (Z^(g-theta+2*eta))
    (Real.rpow_pos_of_pos hZ _) (Real.rpow_pos_of_pos hZ _) (Real.rpow_pos_of_pos hZ _) hz hn
  have he : Z^(ell+R/2-j+5*eta/2)*Z^(t+eta)*Z^(g-theta+2*eta) =
      Z^(ell+R/2-j+t+g-theta+11*eta/2) := by
    rw [←Real.rpow_add hZ,←Real.rpow_add hZ]
    congr 1
    ring
  rw [he,←Real.rpow_mul hZ.le,←Real.rpow_neg hZ.le] at hm
  exact hm

end

section
open scoped Classical
open InverseSecondFibers FirstPassCubeLabels SecondPassArithmetic CompletedGauss
open InverseInitialArithmetic (sourceIdeal sourceIdeal_gen)
open ConcreteTraceCRT (eisEmbedding)
variable {ι : Type*} [DecidableEq ι] (p : ι → Eis)
  (hp : ∀ i,p i ≠ 0) [MaximalSpans p]

include hp in
theorem actual_second_inherited_puncture_ne_zero
    (hpr : ∀ i,ConcretePrimeRowBridge.goodLambda^2 ∣ p i-1)
    {Jo Jn : ℕ} (x : MarkedSecondSource ι Jo Jn) (ht : x.quotient ≠ 0)
    (u v : Eisˣ) (m : Eis) (hm : m ≠ 0) :
    actualSecondInheritedPuncture m (actualSecondChild p u v x).1 ≠ 0 := by
  change m*ConcretePrimeRowBridge.idealGenerator x.quotient*
    primaryGenerator ⟮b0Label p x.cube.support
      (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit⟯*
    primaryGenerator (sourceIdeal p (x.second.sourceCommon\x.second.divisor)) ≠ 0
  rw [show primaryGenerator ⟮b0Label p x.cube.support
      (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit⟯ =
      b0Label p x.cube.support (fun i => x.cube.leftExponent i+x.cube.rightExponent i)
        x.cube.leftBit x.cube.rightBit from primaryGenerator_primeProduct p hp hpr _ _,
    sourceIdeal_gen p hp hpr]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hm <| ConcretePrimeRowBridge.idealGenerator_ne_zero _ ht)
    <| primeProduct_ne_zero p hp _ _) <| Finset.prod_ne_zero_iff.mpr fun i _ => hp i

lemma radicalGenerator_ne_zero (a : Eis) (ha : a ≠ 0) :
    ConcretePrimeRowBridge.idealGenerator ⟮a⟯.radical ≠ 0 := by
  apply ConcretePrimeRowBridge.idealGenerator_ne_zero
  intro hz
  apply Ideal.span_singleton_eq_bot.not.mpr ha
  apply le_antisymm _ bot_le
  exact (Ideal.le_radical : (⟮a⟯ : EisIdeal) ≤ ⟮a⟯.radical).trans <| le_of_eq hz

def actualSecondPunctureWidth (Z : ℝ) (m : Eis) (γ : OuterTriple) : ℝ :=
  Real.logb Z <| ‖eisEmbedding <| actualSecondInheritedRadicalPuncture m γ‖^2

include hp in

omit [∀ (i : ι), ⟮p i⟯.IsMaximal] in
theorem actual_second_row_decrease
    {Jo Jn : ℕ} (x : MarkedSecondSource ι Jo Jn)
    (hE : x.second.divisor ⊆ x.second.sourceCommon)
    (Z M ell A t g theta V j eta d : ℝ) (hZ : 1 < Z)
    (hA : 0 ≤ A) (ht : 0 ≤ t) (hterminal : d ≤ ell+V) (heta : eta ≤ d/16)
    (hG : primeProductNorm p x.second.sourceCommon ≤ Z^(g+eta))
    (hD : Z^(theta-eta) ≤ primeProductNorm p x.second.divisor)
    (h1 : ‖eisEmbedding <| primeProduct p x.cube.support x.cube.leftExponent‖^2 ≤ Z^(ell+eta))
    (h2 : ‖eisEmbedding <| primeProduct p x.cube.support x.cube.rightExponent‖^2 ≤ Z^(ell+eta))
    (hJ : Z^(j-eta) ≤ ‖eisEmbedding <| jLabel p x.cube.support
      (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit‖^2) :
    3*d/2 ≤ M-childM M ell A t g theta V j eta :=
  child_row_decrease hA ht (actual_second_common_center p hp x hE Z g theta eta hZ hG hD)
    (actual_second_label_center p hp x Z ell j eta hZ h1 h2 hJ) hterminal heta

end

section
open scoped Classical
open FirstPassCubeLabels
open InverseInitialArithmetic (sourceIdeal)
open ConcreteTraceCRT (eisEmbedding)

theorem actual_second_original_mass (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [DecidableEq ι] (p : ι → Eis)
      (_hp : ∀ i, p i ≠ 0) [MaximalSpans p]
      {Jo Jn : ℕ} (source : Finset <| MarkedSecondSource ι Jo Jn) (u v : Eisˣ)
      (Z ell R j t g theta eta : ℝ), 0 < Z →
      (∀ x ∈ source, x.quotient ≠ 0) →
      (∀ x ∈ source, x.second.divisor ⊆ x.second.sourceCommon) →
      (∀ x ∈ source, ‖eisEmbedding <| primeProduct p x.cube.support x.cube.leftExponent‖^2 ≤ Z^(ell+eta)) →
      (∀ x ∈ source, ‖eisEmbedding <| primeProduct p x.cube.support x.cube.rightExponent‖^2 ≤ Z^(ell+eta)) →
      (∀ x ∈ source, primeProductNorm p (cubeActiveSupport x.cube.support
        (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit) ≤ Z^(R+eta)) →
      (∀ x ∈ source, Z^(j-eta) ≤ ‖eisEmbedding <| jLabel p x.cube.support
        (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit‖^2) →
      (∀ x ∈ source, 𝒩 x.quotient ≤ Z^(t+eta)) →
      (∀ x ∈ source, primeProductNorm p x.second.sourceCommon ≤ Z^(g+eta)) →
      (∀ x ∈ source, Z^(theta-eta) ≤ primeProductNorm p x.second.divisor) →
      (∑ γ ∈ actualSecondTriples p u v source,tripleDivisorWeight K γ) ≤
        C*Z^((ell+R/2-j+t+g-theta+11*eta/2)*(1+ε)) := by
  obtain ⟨C,hC,hb⟩ := actual_second_normalized_mass K ε hε
  refine ⟨C,hC,?_⟩
  intro ι _ p hp _ Jo Jn source u v Z ell R j t g theta eta hZ ht hE h1 h2 ha hJ hT hG hD
  have hm := hb p hp source u v Z ell R j t g theta eta hZ ht hE h1 h2 ha hJ hT hG hD
  let c := ell+R/2-j+t+g-theta+11*eta/2
  calc
    _ ≤ Z^c*(C*Z^(c*ε)) :=
      le_of_eq_of_le (by
      rw [←mul_assoc,←Real.rpow_add hZ,add_neg_cancel,Real.rpow_zero,one_mul]) <| mul_le_mul_of_nonneg_left hm (Real.rpow_pos_of_pos hZ _).le
    _ = _ := by
      rw [mul_left_comm,←Real.rpow_add hZ]
      congr 2
      ring

end
open scoped Classical
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic
open InverseInitialArithmetic (sourceIdeal sourceIdeal_gen sourceIdeal_ne_zero)
open ConcreteTraceCRT (eisEmbedding)
variable {ι : Type*} [DecidableEq ι] (p : ι → Eis) (hp : ∀ i, p i ≠ 0)
  [MaximalSpans p]

section
variable (hpr : ∀ i, ConcretePrimeRowBridge.goodLambda^2 ∣ p i-1) {Jo Jn : ℕ}
  (x : MarkedSecondSource ι Jo Jn) (hE : x.second.divisor ⊆ x.second.sourceCommon)
  (ht : x.quotient ≠ 0) (u v : Eisˣ) (m : Eis) (hm : m ≠ 0)
include hpr hE hm

include hp in

theorem actual_second_radical_puncture_q0_norm :
    ‖ConcreteTraceCRT.eisEmbedding <| actualSecondRadicalPuncture m (actualSecondChild p u v x).1‖^2 ≤
      𝒩 (⟮m⟯ : EisIdeal).radical *
        𝒩 (actualSecondChild p u v x).1.q0 * primeProductNorm p (x.second.sourceCommon\x.second.divisor) := by
  have hspan : ⟮actualSecondPuncture m (actualSecondChild p u v x).1⟯ =
      (⟮m⟯ : EisIdeal) *
      ⟮b0Label p x.cube.support (fun i => x.cube.leftExponent i+x.cube.rightExponent i)
        x.cube.leftBit x.cube.rightBit⟯ * sourceIdeal p (x.second.sourceCommon\x.second.divisor) := by
    rw [←actual_second_puncture_span p hp hpr x hE u v m]
    simp only [←Ideal.span_singleton_mul_span_singleton,secondExpansionQuotient_of_subset p x.second hE,
      secondMaskQuotient_span,sourceIdeal,FiniteGaussPhase.span_finset_prod]
  rw [eisEmbedding_norm_sq_eq_absNorm_span]
  simp only [actualSecondRadicalPuncture,ConcretePrimeRowBridge.span_idealGenerator,hspan]
  have hn (S : Finset ι) : 𝒩 (sourceIdeal p S)=primeProductNorm p S := by
    simpa only [sourceIdeal,primeProductNorm,map_prod] using
      eisEmbedding_norm_sq_eq_absNorm_span (∏ i ∈ S,p i) |>.symm
  rw [←hn (x.second.sourceCommon\x.second.divisor)]
  exact radical_product_norm_le _ _ _ _ (Ideal.span_singleton_eq_bot.not.mpr hm)
    (Ideal.span_singleton_eq_bot.not.mpr <| primeProduct_ne_zero p hp _ _)
    (sourceIdeal_ne_zero p hp _) Ideal.le_radical

include ht in
include hp in

theorem actual_second_inherited_puncture_q0_norm :
    ‖ConcreteTraceCRT.eisEmbedding <| actualSecondInheritedRadicalPuncture m (actualSecondChild p u v x).1‖^2 ≤
      𝒩 (⟮m⟯ : EisIdeal).radical * Ideal.absNorm x.quotient *
        𝒩 (actualSecondChild p u v x).1.q0 * primeProductNorm p (x.second.sourceCommon\x.second.divisor) := by
  have hb := actual_second_radical_puncture_q0_norm p hp hpr x hE u v
    (m*ConcretePrimeRowBridge.idealGenerator x.quotient) <| mul_ne_zero hm <| ConcretePrimeRowBridge.idealGenerator_ne_zero x.quotient ht
  apply hb.trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by
      rw [←Ideal.span_singleton_mul_span_singleton,ConcretePrimeRowBridge.span_idealGenerator]
      simpa only [mul_one,map_one,Nat.cast_one] using radical_product_norm_le ⟮m⟯ 1 1 x.quotient
        (Ideal.span_singleton_eq_bot.not.mpr hm) one_ne_zero ht Ideal.le_radical) <| Nat.cast_nonneg _) (primeProductNorm_pos p hp _).le

end

include hp in

theorem actual_second_q0_cube_bound
    {Jo Jn : ℕ} (x : MarkedSecondSource ι Jo Jn) (u v : Eisˣ)
    (B : ℝ) (hB : 0 ≤ B)
    (h1 : ‖eisEmbedding <| primeProduct p x.cube.support x.cube.leftExponent‖^2 ≤ B)
    (h2 : ‖eisEmbedding <| primeProduct p x.cube.support x.cube.rightExponent‖^2 ≤ B) :
    𝒩 (actualSecondChild p u v x).1.q0 ≤ B := by
  change 𝒩 ⟮b0Label p x.cube.support
    (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit⟯ ≤ B
  rw [←eisEmbedding_norm_sq_eq_absNorm_span]
  exact cube_label_norm_bounds p hp _ _ _ _ _ x.cube.support_pos B hB h1 h2 |>.2.1

variable (hpr : ∀ i, ConcretePrimeRowBridge.goodLambda^2 ∣ p i-1) {Jo Jn : ℕ}
  (x : MarkedSecondSource ι Jo Jn) (hE : x.second.divisor ⊆ x.second.sourceCommon)
include hpr hE

section
variable (ht : x.quotient ≠ 0) (u v : Eisˣ) (m : Eis) (hm : m ≠ 0) (Z Q ell t g theta eta : ℝ)
include ht hm

include hp in
theorem actual_second_puncture_power_from_cubes (hZ : 0 < Z)
    (hQ : 𝒩 (⟮m⟯ : EisIdeal).radical ≤ Z^Q)
    (h1 : ‖eisEmbedding <| primeProduct p x.cube.support x.cube.leftExponent‖^2 ≤ Z^(ell+eta))
    (h2 : ‖eisEmbedding <| primeProduct p x.cube.support x.cube.rightExponent‖^2 ≤ Z^(ell+eta))
    (hT : 𝒩 x.quotient ≤ Z^(t+eta))
    (hG : primeProductNorm p x.second.sourceCommon ≤ Z^(g+eta))
    (hD : Z^(theta-eta) ≤ primeProductNorm p x.second.divisor) :
    ‖eisEmbedding <| actualSecondInheritedRadicalPuncture m (actualSecondChild p u v x).1‖^2 ≤
      Z^(Q+ell+t+g-theta+4*eta) := by
  have hr := second_residual_norm_power_bound p hp _ _ hE Z g theta eta hZ hG hD
  have hb := actual_second_q0_cube_bound p hp x u v _ (Real.rpow_pos_of_pos hZ _).le h1 h2
  apply actual_second_inherited_puncture_q0_norm p hp hpr x hE ht u v m hm |>.trans
  calc
    _ ≤ Z^Q*Z^(t+eta)*Z^(ell+eta)*Z^(g-theta+2*eta) := by
      have hr0 := primeProductNorm_pos p hp (x.second.sourceCommon\x.second.divisor) |>.le
      gcongr
    _ = Z^(Q+(t+eta)+(ell+eta)+(g-theta+2*eta)) := by
      rw [←Real.rpow_add hZ,←Real.rpow_add hZ,←Real.rpow_add hZ]
    _ = _ := by ring

include hp in
theorem actual_second_puncture_width_from_cubes (hZ : 1 < Z)
    (hQ : 𝒩 (⟮m⟯ : EisIdeal).radical ≤ Z^Q)
    (h1 : ‖eisEmbedding <| primeProduct p x.cube.support x.cube.leftExponent‖^2 ≤ Z^(ell+eta))
    (h2 : ‖eisEmbedding <| primeProduct p x.cube.support x.cube.rightExponent‖^2 ≤ Z^(ell+eta))
    (hT : 𝒩 x.quotient ≤ Z^(t+eta))
    (hG : primeProductNorm p x.second.sourceCommon ≤ Z^(g+eta))
    (hD : Z^(theta-eta) ≤ primeProductNorm p x.second.divisor) :
    actualSecondPunctureWidth Z m (actualSecondChild p u v x).1 ≤ Q+ell+t+g-theta+4*eta := by
  have hr0 := radicalGenerator_ne_zero _ <| actual_second_inherited_puncture_ne_zero p hp hpr x ht u v m hm
  apply Real.logb_le_iff_le_rpow hZ (sq_pos_of_pos
    <| norm_pos_iff.mpr <| ConcreteTraceCRT.eisEmbedding_ne_zero hr0) |>.mpr
  exact actual_second_puncture_power_from_cubes p hp hpr x hE ht u v m hm
    Z Q ell t g theta eta (zero_lt_one.trans hZ) hQ h1 h2 hT hG hD

end

include hp in

theorem actual_second_child_margins_from_cubes (ht0 : x.quotient ≠ 0)
    (u v : Eisˣ) (m : Eis) (hm : m ≠ 0)
    (Z F M Q z c ell A t g theta V j delta eta : ℝ) (hZ : 1 < Z)
    (hparent : CanonicalMargins F M Q z c)
    (hA : 0 ≤ A) (ht : 0 ≤ t) (hV : 0 ≤ V) (hj : 0 ≤ j) (hdelta : 0 ≤ delta) (heta : 0 ≤ eta)
    (hQ : 𝒩 (⟮m⟯ : EisIdeal).radical ≤ Z^Q)
    (h1 : ‖eisEmbedding <| primeProduct p x.cube.support x.cube.leftExponent‖^2 ≤ Z^(ell+eta))
    (h2 : ‖eisEmbedding <| primeProduct p x.cube.support x.cube.rightExponent‖^2 ≤ Z^(ell+eta))
    (hT : 𝒩 x.quotient ≤ Z^(t+eta))
    (hG : primeProductNorm p x.second.sourceCommon ≤ Z^(g+eta))
    (hD : Z^(theta-eta) ≤ primeProductNorm p x.second.divisor) :
    CanonicalMargins (childF F ell A t g theta V j delta)
      (childM M ell A t g theta V j eta)
      (actualSecondPunctureWidth Z m (actualSecondChild p u v x).1) z <| c-7*eta := by
  apply child_margins hparent hA ht hV hj
    (actual_second_common_center p hp x hE Z g theta eta hZ hG hD) hdelta heta
  have hwidth := actual_second_puncture_width_from_cubes p hp hpr x hE ht0 u v m hm
    Z Q ell t g theta eta hZ hQ h1 h2 hT hG hD
  unfold decrease
  linarith

end OAI.SevenEighths.InverseMoment
