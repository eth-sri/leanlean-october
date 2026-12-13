module

public import OAI.NumberTheory.DirichletL.Inversion.InitialRayAttachment

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialConjugateEnergy
open scoped Classical SchwartzMap
open ActualEisensteinCubic CanonicalRowCompletion CanonicalQuadraticSieve ConcreteTraceCRT
open InverseInitialOverlap InverseInitialPoissonBridge UniqueFactorizationMonoid
open IdealMobiusDivisorSum

section
variable (η : EisIdeal →* ℂ)

def conjugateIdealCharacter : EisIdeal →* ℂ where
  toFun I := star <| η I
  map_one' := by rw [map_one,star_one]
  map_mul' I J := by simp [map_mul]

@[simp] theorem conjugateIdealCharacter_apply (I : EisIdeal) :
    conjugateIdealCharacter η I = star (η I) := rfl

end

theorem overlapResidualCoefficient_conjugate (P j : EisIdeal) (η : EisIdeal →* ℂ)
    (a : EisIdeal → ℂ) (W : ℝ → ℂ) (Z r z G : ℝ) (c : EisIdeal) :
    overlapResidualCoefficient P j (conjugateIdealCharacter η)
        (fun I => star <| a I) (fun x => star <| W x) Z r z G c =
      star (overlapResidualCoefficient P j η a W Z r z G c) := by
  simp [overlapResidualCoefficient, star_mul, mul_comm, mul_left_comm, mul_assoc]

section
variable (S : EisIdeals)

section
variable (P j : EisIdeal) (η : EisIdeal →* ℂ) (a : EisIdeal → ℂ) (W : ℝ → ℂ) (Z r z G : ℝ) (u : Eis)

def conjugatedResidual : ℂ :=
  residualNormalizedPolynomial S P j (conjugateIdealCharacter η)
    (fun I => star <| a I) (fun x => star <| W x) Z r z G u

theorem star_conjugatedResidual :
    star (conjugatedResidual S P j η a W Z r z G u) =
      (Z^(-(r+z-2*G)/2) : ℝ) *
        rowPolynomial (columns S P j) (overlapResidualCoefficient P j η a W Z r z G) u := by
  unfold conjugatedResidual residualNormalizedPolynomial
  simp_rw [overlapResidualCoefficient_conjugate]
  simp [rowPolynomial, mul_comm]

end

variable {P j : EisIdeal} (hP : Squarefree P) (hj : j ∣ P) (η : EisIdeal →* ℂ) (a : EisIdeal → ℂ)
  (W : ℝ → ℂ) {Z : ℝ} (hZ : 0<Z) (r z G : ℝ) (u : Eis)
include hP hj hZ

theorem originalFixedPolynomial_eq_conjugatedResidual :
    originalFixedPolynomial S P j η a W Z r z u =
      (moebius j : ℂ) * (moebius <| residual P j : ℂ) * (Z^(-G) : ℝ) *
        η j^2 * idealRowHom u j^2 * star (conjugatedResidual S P j η a W Z r z G u) := by
  rw [originalFixedPolynomial_eq S hP hj η a W hZ r z G,
    star_conjugatedResidual]
  unfold overlapPrefactor
  ring

theorem originalFixedPolynomial_norm_sq_conjugatedResidual :
    ‖originalFixedPolynomial S P j η a W Z r z u‖^2 =
      Z^(-2*G) * ‖η j‖^4 * ‖idealRowHom u j‖^4 *
        ‖conjugatedResidual S P j η a W Z r z G u‖^2 := by
  rw [originalFixedPolynomial_eq_conjugatedResidual S hP hj η a W hZ r z G]
  have hjn : ‖(moebius j : ℂ)‖=1 := by simp [hP.squarefree_of_dvd hj |>.moebius_eq]
  have hpn : ‖(moebius <| residual P j : ℂ)‖=1 := by simp [residual_squarefree hP hj |>.moebius_eq]
  have hp : (Z^(-G))^2=Z^(-2*G) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hZ.le]
    congr 1
    ring
  simp only [norm_mul,norm_pow,norm_star,hjn,hpn,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos <| Real.rpow_pos_of_pos hZ <| -G,mul_pow]
  rw [hp]
  ring

end

theorem admissible_row_four_le_one (I : EisIdeal) (hI : Admissible I) (u : Eis) :
    ‖idealRowHom u I‖^4 ≤ 1 := by
  have he := norm_idealRowHom_four_eq_two I hI u
  nlinarith

theorem originalFixedPolynomial_norm_sq_le (S : EisIdeals) {P j : EisIdeal}
    (hP : Admissible P) (hj : j ∣ P) (η : EisIdeal →* ℂ)
    (a : EisIdeal → ℂ) (W : ℝ → ℂ) {Z : ℝ} (hZ : 0<Z) (r z G : ℝ) (u : Eis) :
    ‖originalFixedPolynomial S P j η a W Z r z u‖^2 ≤
      Z^(-2*G) * ‖η j‖^4 * ‖conjugatedResidual S P j η a W Z r z G u‖^2 := by
  rw [originalFixedPolynomial_norm_sq_conjugatedResidual S hP.2.1 hj η a W hZ r z G]
  have hm := admissible_row_four_le_one j (admissible_of_dvd hP hj) u
  have hz := Real.rpow_pos_of_pos hZ (-2*G) |>.le
  nlinarith [mul_nonneg hz (pow_nonneg (norm_nonneg <| η j) 4),
    mul_nonneg (mul_nonneg hz <| pow_nonneg (norm_nonneg <| η j) 4)
      (sq_nonneg ‖conjugatedResidual S P j η a W Z r z G u‖)]

section
variable {α β : Type*} (J : Finset α)

theorem finite_weighted_triangle (R : Finset β)
    (w : β → ℝ) (hw : ∀ u,0≤w u) (F : α → β → ℂ) :
    (∑ u ∈ R,w u * ‖∑ j ∈ J,F j u‖^2) ≤
      (∑ j ∈ J,Real.sqrt (∑ u ∈ R,w u*‖F j u‖^2))^2 := by
  let v (j : α) : EuclideanSpace ℂ R :=
    WithLp.toLp 2 fun u => (Real.sqrt <| w u : ℂ)*F j u
  have hv (j : α) : ‖v j‖^2=∑ u ∈ R,w u*‖F j u‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [v,norm_mul,mul_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg <| Real.sqrt_nonneg _,Real.sq_sqrt <| hw _]
    exact Finset.sum_coe_sort R fun u => w u*‖F j u‖^2
  have hsum : ‖∑ j ∈ J,v j‖^2=∑ u ∈ R,w u*‖∑ j ∈ J,F j u‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [WithLp.ofLp_sum,Finset.sum_apply,v,←Finset.mul_sum,norm_mul,mul_pow,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg <| Real.sqrt_nonneg _,
      Real.sq_sqrt <| hw _]
    exact Finset.sum_coe_sort R fun u => w u*‖∑ j ∈ J,F j u‖^2
  have hs := norm_sum_le J v
  have hn (j : α) : ‖v j‖=Real.sqrt (∑ u ∈ R,w u*‖F j u‖^2) := by
    rw [←hv,Real.sqrt_sq <| norm_nonneg _]
  simpa only [hsum,hn] using (pow_le_pow_left₀ (norm_nonneg _) hs 2)

theorem weighted_overlap_triangle (w : β → ℝ) (hw : ∀ u,0≤w u) (F : α → β → ℂ)
    (hs : ∀ j∈J,Summable (fun u => w u*‖F j u‖^2)) :
    Summable (fun u => w u*‖∑ j∈J,F j u‖^2) ∧
      (∑' u,w u*‖∑ j∈J,F j u‖^2) ≤
        (∑ j∈J,Real.sqrt (∑' u,w u*‖F j u‖^2))^2 := by
  have hn (u : β) : 0≤w u*‖∑ j∈J,F j u‖^2 := mul_nonneg (hw u) <| sq_nonneg _
  have hb (R : Finset β) : (∑ u∈R,w u*‖∑ j∈J,F j u‖^2) ≤
      (∑ j∈J,Real.sqrt (∑' u,w u*‖F j u‖^2))^2 := by
    refine finite_weighted_triangle J R w hw F |>.trans ?_
    apply pow_le_pow_left₀ <| Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    apply Finset.sum_le_sum
    intro j hj
    apply Real.sqrt_le_sqrt
    exact hs j hj |>.sum_le_tsum R fun u _ => mul_nonneg (hw u) <| sq_nonneg _
  exact ⟨summable_of_sum_le hn hb,Real.tsum_le_of_sum_le hn hb⟩

end

section
variable (Φ : 𝒮ℂ)

def radialWeight (Y : ℝ) (u : Eis) : ℝ :=
  Φ (‖eisEmbedding u‖^2/Y) |>.re

def smoothedEnergy (Y : ℝ) (f : Eis → ℂ) : ℝ :=
  ∑' u,radialWeight Φ Y u*‖f u‖^2

variable (hΦ : ∀ x : ℝ,0≤x → 0≤(Φ x).re) {Y : ℝ} (hY : 0<Y)
include hΦ hY

theorem radialWeight_nonneg (u : Eis) : 0≤radialWeight Φ Y u :=
  hΦ _ <| div_nonneg (sq_nonneg _) hY.le

theorem smoothedEnergy_nonneg (f : Eis → ℂ) : 0≤smoothedEnergy Φ Y f :=
  tsum_nonneg fun u => mul_nonneg (radialWeight_nonneg Φ hΦ hY u) <| sq_nonneg _

end

section
variable (S : EisIdeals) {P j : EisIdeal} (hP : Admissible P) (hj : j∣P)
  (hS : ∀ n∈S,Squarefree n → Supported n) (η : EisIdeal →* ℂ) (a : EisIdeal → ℂ) (W : ℝ → ℂ)
  {Z : ℝ} (hZ : 0<Z) (r z G : ℝ) (Φ : 𝒮ℂ)
include hP hj hS hZ G

section
variable {Y : ℝ} (hY : 0<Y)
include hY

theorem original_energy_summable :
    Summable fun u => radialWeight Φ Y u*‖originalFixedPolynomial S P j η a W Z r z u‖^2 := by
  simpa only [radialWeight,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero] using Complex.hasSum_re (original_fixed_overlap_smoothed_summable S hP hj hS η a W hZ r z G Φ Y hY).hasSum |>.summable

theorem conjugatedResidual_energy_summable :
    Summable fun u => radialWeight Φ Y u*‖conjugatedResidual S P j η a W Z r z G u‖^2 := by
  simpa only [radialWeight,conjugatedResidual,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero] using Complex.hasSum_re (residual_normalized_smoothed_summable S hP hj hS (conjugateIdealCharacter η)
      (fun I => star <| a I) (fun x => star <| W x) hZ r z G Φ Y hY).hasSum |>.summable

end

theorem original_smoothed_contraction (hΦ : ∀ x : ℝ,0≤x → 0≤(Φ x).re)
    {Y : ℝ} (hY : 0<Y) :
    smoothedEnergy Φ Y (originalFixedPolynomial S P j η a W Z r z) ≤
      Z^(-2*G)*‖η j‖^4 * smoothedEnergy Φ Y (conjugatedResidual S P j η a W Z r z G) := by
  unfold smoothedEnergy
  rw [←tsum_mul_left]
  apply original_energy_summable S hP hj hS η a W hZ r z G Φ hY |>.tsum_le_tsum _
    <| conjugatedResidual_energy_summable S hP hj hS η a W hZ r z G Φ hY |>.mul_left _
  intro u
  convert (mul_le_mul_of_nonneg_left
    (originalFixedPolynomial_norm_sq_le S hP hj η a W hZ r z G u)
    <| radialWeight_nonneg Φ hΦ hY u) using 1
  ring

end

theorem sqrt_overlap_prefactor {Z : ℝ} (hZ : 0<Z) (G : ℝ) (ηj : ℂ) (E : ℝ) :
    Real.sqrt (Z^(-2*G)*‖ηj‖^4*E) = Z^(-G)*‖ηj‖^2*Real.sqrt E := by
  have hp : Z^(-2*G)*‖ηj‖^4=(Z^(-G)*‖ηj‖^2)^2 := by
    rw [mul_pow,show (Z^(-G))^2=Z^(-2*G) by
      rw [←Real.rpow_natCast,←Real.rpow_mul hZ.le]
      congr 1
      ring]
    ring
  rw [hp,Real.sqrt_mul <| sq_nonneg _,Real.sqrt_sq <| by positivity]

section
variable (S : EisIdeals)

def originalTotalPolynomial (P : EisIdeal) (η : EisIdeal →* ℂ)
    (a : EisIdeal → ℂ) (W : ℝ → ℂ) (Z r z : ℝ) (u : Eis) : ℂ :=
  (Z^(-(r+z)/2) : ℝ) * ∑ n∈S,(moebius n : ℂ)*heckeIdealCharacter η u n*
    heckeIdealCharacter η u P*a n*W (𝒩 n/Z^r)

theorem originalTotalPolynomial_eq_sectors {P : EisIdeal}
    (hP : Squarefree P) (η : EisIdeal →* ℂ) (a : EisIdeal → ℂ) (W : ℝ → ℂ)
    {Z : ℝ} (hZ : 0<Z) (r z : ℝ) (G : EisIdeal → ℝ) (u : Eis) :
    originalTotalPolynomial S P η a W Z r z u =
      ∑ j∈idealDivisors P,originalFixedPolynomial S P j η a W Z r z u := by
  unfold originalTotalPolynomial
  rw [original_normalized_polynomial_hecke_rows S hP η a W hZ r z G]
  apply Finset.sum_congr rfl
  intro j hj
  exact originalFixedPolynomial_eq S hP (mem_idealDivisors hP.ne_zero |>.mp hj)
    η a W hZ r z (G j) u |>.symm

theorem original_smoothed_overlap_triangle {P : EisIdeal}
    (hP : Admissible P) (hS : ∀ n∈S,Squarefree n → Supported n)
    (η : EisIdeal →* ℂ) (a : EisIdeal → ℂ) (W : ℝ → ℂ) {Z : ℝ} (hZ : 0<Z)
    (r z : ℝ) (G : EisIdeal → ℝ) (Φ : 𝒮ℂ)
    (hΦ : ∀ x : ℝ,0≤x → 0≤(Φ x).re) {Y : ℝ} (hY : 0<Y) :
    Summable (fun u => radialWeight Φ Y u*‖originalTotalPolynomial S P η a W Z r z u‖^2) ∧
    Real.sqrt (smoothedEnergy Φ Y <| originalTotalPolynomial S P η a W Z r z) ≤
      ∑ j∈idealDivisors P,Z^(-G j)*‖η j‖^2*
        Real.sqrt (smoothedEnergy Φ Y <| conjugatedResidual S P j η a W Z r z <| G j) := by
  have hjd (j : EisIdeal) (hj : j∈idealDivisors P) := mem_idealDivisors hP.1 |>.mp hj
  have hs := weighted_overlap_triangle (idealDivisors P) (radialWeight Φ Y)
    (radialWeight_nonneg Φ hΦ hY) (originalFixedPolynomial S P · η a W Z r z)
    fun j hj => original_energy_summable S hP (hjd j hj) hS η a W hZ r z (G j) Φ hY
  simp_rw [←originalTotalPolynomial_eq_sectors S hP.2.1 η a W hZ r z G] at hs
  refine ⟨hs.1,?_⟩
  have hb := Real.sqrt_le_sqrt hs.2
  rw [Real.sqrt_sq <| Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _] at hb
  refine hb.trans <| Finset.sum_le_sum fun j hj => ?_
  have hc := Real.sqrt_le_sqrt <| original_smoothed_contraction S hP (hjd j hj) hS
    η a W hZ r z (G j) Φ hΦ hY
  rwa [sqrt_overlap_prefactor hZ] at hc

end

theorem real_smoothed_sum_eq (Φ : 𝒮ℂ)
    (hΦ : ∀ x : ℝ,0≤x → (Φ x).im=0) {Y : ℝ} (hY : 0<Y) (f : Eis → ℂ) :
    (∑' u : Eis,Φ (‖eisEmbedding u‖^2/Y)*(‖f u‖^2 : ℝ)) =
      (smoothedEnergy Φ Y f : ℂ) := by
  unfold smoothedEnergy
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro u
  have he : Φ (‖eisEmbedding u‖^2/Y) = (radialWeight Φ Y u : ℂ) := by
    apply Complex.ext
    · rfl
    · exact hΦ _ <| div_nonneg (sq_nonneg _) hY.le
  rw [he,Complex.ofReal_mul]

end OAI.SevenEighths.InverseInitialConjugateEnergy

namespace OAI.SevenEighths.InverseInitialZeroMode

section
open scoped Classical SchwartzMap
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic EisensteinSchwartzPoisson
open InverseMoment

variable (eps b B:ℝ) (heps:0<eps) (hb:0<b)
include heps hb

theorem marked_coefficient_mass (_hB:0≤B):
    ∃C:ℝ,0<C ∧ ∀{ι σ:Type*}[DecidableEq ι][DecidableEq σ]
      (p:ι→Eis)(_hp:∀i,p i≠0)[MaximalSpans p]
      (_hcop:CoprimeSpans p)
      (hg:∀i,λ₀∉⟮p i⟯)(_hinj:Function.Injective <| spans p)
      (pool:Finset ι)(Ψ:Eis→*ℂ)(_hΨ:∀x,‖Ψ x‖≤1)(m c d:Eis)
      (slots:Finset σ)(lists:σ→Finset ι)(a:σ→ι→ℂ),
      (slots:Set σ).PairwiseDisjoint lists→(∀i∈slots,∀q∈lists i,‖a i q‖≤1)→
      ∀(W:ℝ→ℂ),(∀x,‖W x‖≤B)→(∀x,W x≠0→x≤b)→∀X:ℝ,0<X→
      (∑A∈pool.powerset,‖secondInputCoefficient p hg Ψ m c d
        (fun A=>primeMark slots lists a A*W (primeProductNorm p A/X)) A‖^2)≤C*X^(1+eps) := by
  obtain ⟨Cm,hCm,hm⟩:=finite_primeMark_small_power (eps/2) <| by positivity
  refine ⟨128*b*(Cm*b^(eps/2)*B)^2+1,by positivity,?_⟩
  intro ι σ _ _ p hp _ hcop hg hinj pool Ψ hΨ m c d slots lists a hdis ha W hW hs X hX
  let T:=pool.powerset.filter fun A=>W (primeProductNorm p A/X)≠0
  have hnorm:∀A∈T,primeProductNorm p A≤b*X:=fun A hA => div_le_iff₀ hX |>.mp <| hs _ (Finset.mem_filter.mp hA).2
  have hcard:(T.card:ℝ)≤128*(b*X):=by
    by_cases hsmall:1≤b*X
    · apply Nat.cast_le.mpr (Finset.card_le_card <| show T⊆boundedPrimeSupports p pool (b*X) from ?_) |>.trans
        <| boundedPrimeSupports_card p hinj pool (b*X) hsmall
      intro A hA
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mp hA |>.1,hnorm A hA⟩
    · rw [show T=∅ by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro A hA
          exact hsmall <| primeProductNorm_ge_one p hp A |>.trans <| hnorm A hA]
      simp only [Finset.card_empty,Nat.cast_zero]
      positivity
  have he:(∑A∈pool.powerset,‖secondInputCoefficient p hg Ψ m c d
      (fun A=>primeMark slots lists a A*W (primeProductNorm p A/X)) A‖^2)=
      ∑A∈T,‖secondInputCoefficient p hg Ψ m c d
        (fun A=>primeMark slots lists a A*W (primeProductNorm p A/X)) A‖^2:=by
    symm
    apply Finset.sum_subset <| Finset.filter_subset _ _
    intro A hA hn
    simp only [secondInputCoefficient,show W (primeProductNorm p A/X)=0 by
      by_contra hh
      exact hn <| Finset.mem_filter.mpr ⟨hA,hh⟩,mul_zero,norm_zero,zero_pow (by decide:2≠0)]
  have hcoeff:∀A∈T,‖secondInputCoefficient p hg Ψ m c d
      (fun A=>primeMark slots lists a A*W (primeProductNorm p A/X)) A‖≤Cm*(b*X)^(eps/2)*B:=by
    intro A hA
    apply secondInputCoefficient_norm_le_test p hg Ψ hΨ m c d _ A |>.trans
    rw [norm_mul]
    apply mul_le_mul _ (hW _) (norm_nonneg _) <| by positivity
    exact hm p hp hcop slots lists a hdis ha A |>.trans
      <| mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (primeProductNorm_pos p hp A).le (hnorm A hA) <| by positivity) hCm.le
  rw [he]
  calc
    _≤∑_A∈T,(Cm*(b*X)^(eps/2)*B)^2:=by
      bound
    _=(T.card:ℝ)*(Cm*(b*X)^(eps/2)*B)^2:=by simp
    _ ≤ 128*b*(Cm*b^(eps/2)*B)^2*X^(1+eps) :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_right hcard <| sq_nonneg _) <| by
      rw [Real.mul_rpow hb.le hX.le,Real.rpow_add hX,Real.rpow_one]
      have hh:(X^(eps/2))^2=X^eps:=by
        rw [←Real.rpow_natCast,←Real.rpow_mul hX.le]
        congr 1
        norm_num
      grind
  nlinarith [Real.rpow_nonneg hX.le (1+eps)]

theorem marked_normalized_zero (hB:0≤B)
    (Φ:𝒮ℂ):
    ∃C:ℝ,0<C ∧ ∀{ι σ:Type*}[DecidableEq ι][DecidableEq σ]
      (p:ι→Eis)(_hp:∀i,p i≠0)[MaximalSpans p]
      (_hcop:CoprimeSpans p)
      (hg:∀i,λ₀∉⟮p i⟯)(_hinj:Function.Injective <| spans p)
      (pool:Finset ι)(Ψ:Eis→*ℂ)(_hΨ:∀x,‖Ψ x‖≤1)(m c d:Eis)
      (slots:Finset σ)(lists:σ→Finset ι)(a:σ→ι→ℂ),
      (slots:Set σ).PairwiseDisjoint lists→(∀i∈slots,∀q∈lists i,‖a i q‖≤1)→
      ∀(W:ℝ→ℂ),(∀x,‖W x‖≤B)→(∀x,W x≠0→x≤b)→∀X Y:ℝ,0<X→0<Y→
      ∀K:Finset ι→Finset ι→Finset Eis,
      (∀G∈pool.powerset,∀E∈G.powerset,(0:Eis)∈K G E)→
      ‖(X⁻¹:ℂ)*truncatedSecondZero p hg pool Ψ m c d
        (fun A=>primeMark slots lists a A*W (primeProductNorm p A/X)) Φ Y K‖≤C*Y*X^eps := by
  obtain ⟨Cm,hCm,hm⟩:=marked_coefficient_mass eps b B heps hb hB
  refine ⟨Cm*‖paperRadialFourier Φ 0‖+1,by positivity,?_⟩
  intro ι σ _ _ p hp _ hcop hg hinj pool Ψ hΨ m c d slots lists a hdis ha W hW hs X Y hX hY K hK
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hX]
  have hz:=truncatedSecondZero_norm_le p hg hinj pool Ψ m c d
    (fun A=>primeMark slots lists a A*W (primeProductNorm p A/X)) Φ Y K hK
  rw [abs_of_pos hY] at hz
  apply mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hX.le) |>.trans
  have hm':=hm p hp hcop hg hinj pool Ψ hΨ m c d slots lists a hdis ha W hW hs X hX
  calc
    _≤X⁻¹*(Y*‖paperRadialFourier Φ 0‖*(Cm*X^(1+eps))):=by gcongr
    _=Cm*‖paperRadialFourier Φ 0‖*Y*X^eps:=by
      rw [Real.rpow_add hX,Real.rpow_one]
      field_simp
  nlinarith [mul_nonneg hY.le (Real.rpow_nonneg hX.le eps)]

end

section
open scoped Classical SchwartzMap
open ActualEisensteinCubic SecondPassArithmetic ConcreteTraceCRT EisensteinSchwartzPoisson
open InverseInitialRayAttachment FirstCauchyArithmetic
variable {ι:Type*}[DecidableEq ι](p:ι→Eis)(hp:∀i,p i≠0)
  [MaximalSpans p]
  (hcop:CoprimeSpans p)
  (hg:∀i,λ₀∉⟮p i⟯)(hinj:Function.Injective <| spans p)
  (hc:∀i,ringChar (Eis⧸⟮p i⟯)≠2)(hpr:∀i,λ₀^2∣p i-1)
include hinj hc hpr

section
variable (Ψ:Eis→*ℂ) (j:Eis) (σ:Finset ι→ℂ) (W:ℝ→ℂ) (Φ:𝒮ℂ) (Z D m:ℝ)

theorem physical_zero_off_diagonal
    (G U T E:Finset ι)(hGU:Disjoint G U)(hGT:Disjoint G T)(hUT:Disjoint U T)(hne:U≠T):
    initialPhysicalMode p hp hcop hg Ψ j σ W Φ Z D m G U T E 0=0 := by
  rw [←normalized_overlap_mode p hp hcop hg hinj hc hpr Ψ j σ W Φ Z D m
    G U T E hGU hGT hUT 0,
    activeGaussRowFactor_zero_of_ne p hp hg hinj T U hne.symm]
  simp

theorem physical_zero_empty (G E:Finset ι):
    initialPhysicalMode p hp hcop hg Ψ j σ W Φ Z D m G ∅ ∅ E 0=
    ((Z^(-D):ℝ):ℂ)*(Z^m:ℝ)*paperRadialFourier Φ 0*
      ((‖secondInputCoefficient p hg Ψ j 1 1 (fun _=>1) G‖^2:ℝ):ℂ)*
      star (initialTest p σ W Z D G)*initialTest p σ W Z D G*
      ((UniqueFactorizationMonoid.moebius <| ∏i∈E,⟮p i⟯:ℂ)/
        (‖eisEmbedding <| primeSubsetGenerator (spans p) E‖^2:ℝ)) := by
  rw [←normalized_overlap_mode p hp hcop hg hinj hc hpr Ψ j σ W Φ Z D m
    G ∅ ∅ E (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) (Finset.disjoint_empty_left _) 0,
    activeGaussRowFactor_empty (p := p) (hp := hp) (hg := hg) (hinj := hinj)]
  have hcoef (H:Finset ι→ℂ):secondInputCoefficient p hg Ψ j 1 1 H ∅=H ∅:=by
    simp [secondInputCoefficient,rowCoprimeMask,finiteSquarefreeRow]
  simp only [overlapPairWeight,hcoef,show supportMobius (spans p) ∅=(1:ℂ) by
    change (UniqueFactorizationMonoid.moebius (1:EisIdeal):ℂ)=1
    exact_mod_cast UniqueFactorizationMonoid.moebius_one,one_mul,Finset.union_empty]
  let:IsEmpty <| activeSupport (∅:Finset ι) ∅:=⟨fun ⟨x,hx⟩=>by
    simp only [activeSupport,Finset.sdiff_self,Finset.union_self,Finset.notMem_empty] at hx⟩
  simp <;> ring

end

theorem physical_zero_sum
    (pool:Finset ι)(Ψ:Eis→*ℂ)(j:Eis)(σ:Finset ι→ℂ)(W:ℝ→ℂ)(Φ:𝒮ℂ)(Z D m:ℝ):
    (∑G∈pool.powerset,∑U∈(pool\G).powerset,∑T∈(pool\G).powerset,
      if Disjoint U T then ∑E∈G.powerset,
        initialPhysicalMode p hp hcop hg Ψ j σ W Φ Z D m G U T E 0 else 0)=
      ((Z^(-D):ℝ):ℂ)*truncatedSecondZero p hg pool Ψ j 1 1
        (initialTest p σ W Z D) Φ (Z^m) (fun _ _=>{0}) := by
  unfold truncatedSecondZero
  simp only [Finset.mem_singleton,ite_true,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro G hG
  rw [Finset.sum_eq_single ∅]
  · rw [Finset.sum_eq_single ∅]
    · simp only [Finset.disjoint_empty_left,ite_true]
      rw [←Finset.sum_coe_sort (s:=G.powerset) (f:=fun E=>
        initialPhysicalMode p hp hcop hg Ψ j σ W Φ Z D m G ∅ ∅ E 0)]
      apply Finset.sum_congr rfl
      intro E hE
      rw [physical_zero_empty p hp hcop hg hinj hc hpr]
      ring
    · intro T hT hne
      simp only [Finset.disjoint_empty_left,ite_true]
      apply Finset.sum_eq_zero
      intro E hE
      exact physical_zero_off_diagonal p hp hcop hg hinj hc hpr Ψ j σ W Φ Z D m G ∅ T E
        (Finset.disjoint_empty_right _) (Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hT) Finset.disjoint_sdiff)
        (Finset.disjoint_empty_left _) hne.symm
    · simp
  · intro U hU hne
    apply Finset.sum_eq_zero
    intro T hT
    split_ifs with hUT
    · apply Finset.sum_eq_zero
      intro E hE
      exact physical_zero_off_diagonal p hp hcop hg hinj hc hpr Ψ j σ W Φ Z D m G U T E
        (Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hU) Finset.disjoint_sdiff)
        (Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hT) Finset.disjoint_sdiff) hUT <| by
          intro he
          subst T
          exact hne <| by simpa using Finset.disjoint_iff_inter_eq_empty.mp hUT
    · rfl
  · simp

end
open scoped Classical SchwartzMap
open ActualEisensteinCubic InverseMoment InverseInitialRayAttachment

theorem physical_marked_zero_bound (loss L b B:ℝ)(hloss:0<loss)(hL:0≤L)
    (hb:0<b)(hB:0≤B)(Φ:𝒮ℂ):
    ∃C:ℝ,0<C ∧ ∀{ι σ:Type*}[DecidableEq ι][DecidableEq σ]
      (p:ι→Eis)(hp:∀i,p i≠0)[MaximalSpans p]
      (hcop:CoprimeSpans p)
      (hg:∀i,λ₀∉⟮p i⟯)(_hinj:Function.Injective <| spans p)
      (_hc:∀i,ringChar (Eis⧸⟮p i⟯)≠2)(_hpr:∀i,λ₀^2∣p i-1)
      (pool:Finset ι)(Ψ:Eis→*ℂ)(_hΨ:∀x,‖Ψ x‖≤1)(j:Eis)
      (slots:Finset σ)(lists:σ→Finset ι)(a:σ→ι→ℂ),
      (slots:Set σ).PairwiseDisjoint lists→(∀i∈slots,∀q∈lists i,‖a i q‖≤1)→
      ∀(W:ℝ→ℂ),(∀x,‖W x‖≤B)→(∀x,W x≠0→x≤b)→
      ∀Z D m:ℝ,1≤Z→D≤L→
      ‖∑G∈pool.powerset,∑U∈(pool\G).powerset,∑T∈(pool\G).powerset,
        if Disjoint U T then ∑E∈G.powerset,
          initialPhysicalMode p hp hcop hg Ψ j (primeMark slots lists a)
            W Φ Z D m G U T E 0 else 0‖≤C*Z^(m+loss) := by
  let eps:=loss/(L+1)
  have heps:0<eps:=div_pos hloss <| by linarith
  obtain ⟨C,hC,hbound⟩:=marked_normalized_zero eps b B heps hb hB Φ
  refine ⟨C,hC,?_⟩
  intro ι σ _ _ p hp _ hcop hg hinj hc hpr pool Ψ hΨ j slots lists a hdis ha W hW hs Z D m hZ hD
  have hZ0 :=lt_of_lt_of_le zero_lt_one hZ
  rw [physical_zero_sum p hp hcop hg hinj hc hpr]
  rw [show ((Z^(-D):ℝ):ℂ)=((Z^D:ℝ):ℂ)⁻¹ by
    rw [Real.rpow_neg hZ0.le,Complex.ofReal_inv]]
  have hb':=hbound p hp hcop hg hinj pool Ψ hΨ j 1 1 slots lists a hdis ha
    W hW hs (Z^D) (Z^m) (Real.rpow_pos_of_pos hZ0 _) (Real.rpow_pos_of_pos hZ0 _)
    (fun _ _=>{0}) <| by intros; simp
  change ‖_‖≤C*Z^(m+loss)
  apply hb'.trans
  rw [←Real.rpow_mul hZ0.le, mul_assoc,←Real.rpow_add hZ0]
  apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ ?_) hC.le
  have hprod:D*eps≤loss:=by
    apply mul_le_mul_of_nonneg_right hD heps.le |>.trans
    dsimp [eps]
    rw [←mul_div_assoc]
    apply div_le_iff₀ (by linarith:0<L+1) |>.mpr
    nlinarith
  linarith

end OAI.SevenEighths.InverseInitialZeroMode
