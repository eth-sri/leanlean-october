module

public import OAI.NumberTheory.DirichletL.Inversion.InitialRayAttachment

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.InverseInitialConjugateEnergy

open CanonicalRowCompletion CanonicalQuadraticSieve ConcreteTraceCRT InverseInitialOverlap InverseInitialPoissonBridge UniqueFactorizationMonoid IdealMobiusDivisorSum

local notation "O" => ActualEisensteinCubic.O

section
variable (η : Ideal O →* ℂ)

def conjugateIdealCharacter : Ideal O →* ℂ where
  toFun I := star (η I)
  map_one' := by grind
  map_mul' I J := by simp

@[simp] theorem conjugateIdealCharacter_apply (I : Ideal O) :
    conjugateIdealCharacter η I = star (η I) := rfl

end

theorem overlapResidualCoefficient_conjugate (P j) (η)
    (a) (W) (Z r z G) (c) :
    overlapResidualCoefficient P j (conjugateIdealCharacter η)
        (fun I => star (a I)) (fun x => star (W x)) Z r z G c =
      star (overlapResidualCoefficient P j η a W Z r z G c) := by
  simp [overlapResidualCoefficient, star_mul, mul_comm, mul_left_comm, mul_assoc]

section
variable (S : Finset (Ideal O))

section
variable (P j : Ideal O) (η : Ideal O →* ℂ) (a : Ideal O → ℂ) (W : ℝ → ℂ) (Z r z G : ℝ) (u : O)

def conjugatedResidual  :=
  residualNormalizedPolynomial S P j (conjugateIdealCharacter η)
    (fun I => star (a I)) (fun x => star (W x)) Z r z G u

theorem star_conjugatedResidual :
    star (conjugatedResidual S P j η a W Z r z G u) =
      (Z^(-(r+z-2*G)/2) : ℝ) *
        rowPolynomial (columns S P j) (overlapResidualCoefficient P j η a W Z r z G) u := by
  unfold conjugatedResidual residualNormalizedPolynomial
  simp_rw [overlapResidualCoefficient_conjugate]
  simp [rowPolynomial, mul_comm]

end

section
variable {P j : Ideal O} (hP : Squarefree P) (hj : j ∣ P) (η : Ideal O →* ℂ) (a : Ideal O → ℂ) (W : ℝ → ℂ) {Z : ℝ} (hZ : 0<Z) (r z G : ℝ) (u : O)
include hP hj hZ

theorem originalFixedPolynomial_eq_conjugatedResidual :
    originalFixedPolynomial S P j η a W Z r z u =
      moebius j * moebius (residual P j) * (Z^(-G) : ℝ) *
        η j^2 * idealRowHom u j ^2 * star (conjugatedResidual S P j η a W Z r z G u) := by
  rw [originalFixedPolynomial_eq S hP hj η a W hZ r z G,
    star_conjugatedResidual]
  unfold overlapPrefactor
  ring

theorem originalFixedPolynomial_norm_sq_conjugatedResidual :
    ‖originalFixedPolynomial S P j η a W Z r z u‖^2 =
      Z^(-2*G) * ‖η j‖^4 * ‖idealRowHom u j‖^4 *
        ‖conjugatedResidual S P j η a W Z r z G u‖^2 := by
  rw [originalFixedPolynomial_eq_conjugatedResidual S hP hj η a W hZ r z G]
  have hp : (Z^(-G))^2=Z^(-2*G) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hZ.le]
    congr 1
    ring
  simp only [norm_mul,norm_pow,norm_star,show ‖(moebius j : ℂ)‖=1 by simp [(hP.squarefree_of_dvd hj).moebius_eq],show ‖(moebius (residual P j) : ℂ)‖=1 by simp [(residual_squarefree hP hj).moebius_eq],one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hZ (-G)),mul_pow]
  grind

end

end

theorem admissible_row_four_le_one (I : Ideal O) (hI : Admissible I) (u) :
    ‖idealRowHom u I‖^4 ≤ 1 := by
  nlinarith [norm_idealRowHom_four_eq_two I hI u]

section
variable {α β : Type*} (J : Finset α)

theorem finite_weighted_triangle (R)
    (w : β → ℝ) (hw : ∀ u,0≤w u) (F : α → β → ℂ) :
    ∑ u ∈ R,w u * ‖∑ j ∈ J,F j u‖^2 ≤
      (∑ j ∈ J,Real.sqrt (∑ u ∈ R,w u*‖F j u‖^2))^2 := by
  let v (j : α) : EuclideanSpace ℂ R :=
    WithLp.toLp 2 (fun u => Real.sqrt (w u) *F j u)
  have hv (j : α) : ‖v j‖^2=∑ u ∈ R,w u*‖F j u‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [v,norm_mul,mul_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hw _)]
    exact Finset.sum_coe_sort R (fun u => w u*‖F j u‖^2)
  have hs := norm_sum_le J v
  have hn (j : α) : ‖v j‖=Real.sqrt (∑ u ∈ R,w u*‖F j u‖^2) := by
    rw [←hv,Real.sqrt_sq (norm_nonneg _)]
  simpa only [show ‖∑ j ∈ J,v j‖^2=∑ u ∈ R,w u*‖∑ j ∈ J,F j u‖^2 by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [WithLp.ofLp_sum,Finset.sum_apply,v,←Finset.mul_sum,norm_mul,mul_pow,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (hw _)]
      exact Finset.sum_coe_sort R (fun u => w u*‖∑ j ∈ J,F j u‖^2),hn] using pow_le_pow_left₀ (norm_nonneg _) hs 2

theorem weighted_overlap_triangle
    (w : β → ℝ) (hw : ∀ u,0≤w u) (F : α → β → ℂ)
    (hs : ∀ j∈J,Summable (fun u => w u*‖F j u‖^2)) :
    Summable (fun u => w u*‖∑ j∈J,F j u‖^2) ∧
      ∑' u,w u*‖∑ j∈J,F j u‖^2 ≤
        (∑ j∈J,Real.sqrt (∑' u,w u*‖F j u‖^2))^2 := by
  have hn (u : β) : 0≤w u*‖∑ j∈J,F j u‖^2 := mul_nonneg (hw u) (sq_nonneg _)
  have hb (R : Finset β) : ∑ u∈R,w u*‖∑ j∈J,F j u‖^2 ≤
      (∑ j∈J,Real.sqrt (∑' u,w u*‖F j u‖^2))^2 := by
    refine (finite_weighted_triangle J R w hw F).trans ?_
    apply pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))
    apply Finset.sum_le_sum
    intro j hj
    apply Real.sqrt_le_sqrt
    exact (hs j hj).sum_le_tsum R (fun u _ => mul_nonneg (hw u) (sq_nonneg _))
  exact ⟨summable_of_sum_le hn hb,Real.tsum_le_of_sum_le hn hb⟩

end

section
variable (Φ : 𝓢(ℝ,ℂ))

section
variable (Y : ℝ)

def radialWeight (u : O)  :=
  (Φ (‖eisEmbedding u‖^2/Y)).re

def smoothedEnergy (f : O → ℂ)  :=
  ∑' u,radialWeight Φ Y u*‖f u‖^2

end

theorem radialWeight_nonneg (hΦ : ∀ x,0≤x → 0≤(Φ x).re)
    {Y } (hY : 0<Y) (u) : 0≤radialWeight Φ Y u :=
  hΦ _ (div_nonneg (sq_nonneg _) hY.le)

end

theorem original_energy_summable (S : Finset (Ideal O)) {P j : Ideal O}
    (hP : Admissible P) (hj : j∣P) (hS : ∀ n∈S,Squarefree n → Supported n)
    (η : Ideal O →* ℂ) (a : Ideal O → ℂ) (W : ℝ → ℂ) {Z : ℝ} (hZ : 0<Z)
    (r z G : ℝ) (Φ : 𝓢(ℝ,ℂ)) {Y : ℝ} (hY : 0<Y) :
    Summable (fun u => radialWeight Φ Y u*‖originalFixedPolynomial S P j η a W Z r z u‖^2) := by
  have hs := show Summable (fun u : Eis => Φ (‖eisEmbedding u‖^2/Y)* (‖originalFixedPolynomial S P j η a W Z r z u‖^2 : ℝ)) by
      apply ((indexed_smoothed_summable (columns S P j) (fun c => j*c)
            (fun c hc => by
                have hjA := admissible_of_dvd hP hj
                have hcA := columns_admissible S hP hj hS hc
                have hs := (supported_mul_iff j c).mpr ⟨admissible_supported hjA,admissible_supported hcA⟩
                exact ⟨hs.1,squarefree_mul_iff.mpr
                  ⟨((mem_columns hP.2.1 hj).mp hc).2.1.symm.isRelPrime,hjA.2.1,hcA.2.1⟩,hs.2⟩)
            (overlapResidualCoefficient P j η a W Z r z G) Φ Y hY).mul_left
              ((‖overlapPrefactor P j η Z r z G‖^2 : ℝ) : ℂ)).congr
      intro u
      rw [originalFixedPolynomial_norm_sq S hP hj η a W hZ r z G,Complex.ofReal_mul]
      ring
  simpa only [radialWeight,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero] using (Complex.hasSum_re hs.hasSum).summable

theorem sqrt_overlap_prefactor {Z } (hZ : 0<Z) (G : ℝ) (ηj : ℂ) (E) :
    Real.sqrt (Z^(-2*G)*‖ηj‖^4*E) = Z^(-G)*‖ηj‖^2*Real.sqrt E := by
  have hz : (Z^(-G))^2=Z^(-2*G) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hZ.le]
    congr 1
    ring
  rw [show Z^(-2*G)*‖ηj‖^4=(Z^(-G)*‖ηj‖^2)^2 by grind,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]

section
variable (S : Finset (Ideal O))

def originalTotalPolynomial (P) (η)
    (a : Ideal O → ℂ) (W : ℝ → ℂ) (Z r z : ℝ) (u)  :=
  (Z^(-(r+z)/2) : ℝ) * ∑ n∈S, moebius n *heckeIdealCharacter η u n*
    heckeIdealCharacter η u P*a n*W (Ideal.absNorm n /Z^r)

section
variable {P : Ideal O}

theorem originalTotalPolynomial_eq_sectors
    (hP : Squarefree P) (η) (a) (W)
    {Z } (hZ : 0<Z) (r z) (G : Ideal O → ℝ) (u) :
    originalTotalPolynomial S P η a W Z r z u =
      ∑ j∈idealDivisors P,originalFixedPolynomial S P j η a W Z r z u := by
  unfold originalTotalPolynomial
  rw [original_normalized_polynomial_hecke_rows S hP η a W hZ r z G]
  apply Finset.sum_congr rfl
  intro j hj
  exact (originalFixedPolynomial_eq S hP ((mem_idealDivisors hP.ne_zero).mp hj)
    η a W hZ r z (G j) u).symm

theorem original_smoothed_overlap_triangle
    (hP : Admissible P) (hS : ∀ n∈S,Squarefree n → Supported n)
    (η) (a) (W) {Z } (hZ : 0<Z)
    (r z) (G : Ideal O → ℝ) (Φ)
    (hΦ : ∀ x,0≤x → 0≤(Φ x).re) {Y } (hY : 0<Y) :
    Summable (fun u => radialWeight Φ Y u*‖originalTotalPolynomial S P η a W Z r z u‖^2) ∧
    Real.sqrt (smoothedEnergy Φ Y (originalTotalPolynomial S P η a W Z r z)) ≤
      ∑ j∈idealDivisors P,Z^(-G j)*‖η j‖^2*
        Real.sqrt (smoothedEnergy Φ Y (conjugatedResidual S P j η a W Z r z (G j))) := by
  have hjd (j : Ideal O) (hj : j∈idealDivisors P) : j∣P := (mem_idealDivisors hP.1).mp hj
  have hs := weighted_overlap_triangle (idealDivisors P) (radialWeight Φ Y)
    (radialWeight_nonneg Φ hΦ hY) (fun j => originalFixedPolynomial S P j η a W Z r z)
    (fun j hj => original_energy_summable S hP (hjd j hj) hS η a W hZ r z (G j) Φ hY)
  simp_rw [←originalTotalPolynomial_eq_sectors S hP.2.1 η a W hZ r z G] at hs
  refine ⟨hs.1,?_⟩
  have hb := Real.sqrt_le_sqrt hs.2
  rw [Real.sqrt_sq (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))] at hb
  refine hb.trans (Finset.sum_le_sum (fun j hj => ?_))
  have hc := Real.sqrt_le_sqrt (show smoothedEnergy Φ Y (originalFixedPolynomial S P j η a W Z r z) ≤ Z^(-2* G j)*‖η j‖^4 * smoothedEnergy Φ Y (conjugatedResidual S P j η a W Z r z (G j)) by
      have hj := (hjd j hj)
      unfold smoothedEnergy
      rw [←tsum_mul_left]
      apply (original_energy_summable S hP hj hS η a W hZ r z (G j) Φ hY).tsum_le_tsum _
        ((show Summable (fun u => radialWeight Φ Y u*‖conjugatedResidual S P j η a W Z r z (G j) u‖^2) by
            have hs := show Summable (fun u : Eis => Φ (‖eisEmbedding u‖^2/Y)* (‖residualNormalizedPolynomial S P j (conjugateIdealCharacter η) (fun I => star (a I)) (fun x => star (W x)) Z r z (G j) u‖^2 : ℝ)) by
                have hs := (show Summable (fun u : Eis => Φ (‖eisEmbedding u‖^2/Y) * (‖∑ c ∈ columns S P j, (overlapResidualCoefficient P j (conjugateIdealCharacter η) (fun I => star (a I)) (fun x => star (W x)) Z r z (G j)) c * star (idealRowHom u ((fun c => c) c))‖^2 : ℝ)) by
                    have he (u : Eis) : ∑ c ∈ columns S P j, (overlapResidualCoefficient P j (conjugateIdealCharacter η) (fun I => star (a I)) (fun x => star (W x)) Z r z (G j)) c * star (idealRowHom u ((fun c => c) c)) =
                        star (∑ c ∈ columns S P j, star ((overlapResidualCoefficient P j (conjugateIdealCharacter η) (fun I => star (a I)) (fun x => star (W x)) Z r z (G j)) c) * idealRowHom u ((fun c => c) c)) := by
                      simp
                    simpa only [he,norm_star] using
                      indexed_smoothed_summable (columns S P j) (fun c => c) (fun c hc => columns_admissible S hP hj hS hc) _ Φ Y hY).mul_left
                    ((Z^(-(r+z-2* G j)) : ℝ) : ℂ)
                apply hs.congr
                intro u
                rw [residualNormalizedPolynomial,norm_mul,mul_pow,norm_rpow_half_sq hZ,Complex.ofReal_mul]
                ring
            simpa only [radialWeight,conjugatedResidual,Complex.mul_re,Complex.ofReal_re,
              Complex.ofReal_im,mul_zero,sub_zero] using (Complex.hasSum_re hs.hasSum).summable).mul_left _)
      intro u
      linarith [mul_le_mul_of_nonneg_left (show ‖originalFixedPolynomial S P j η a W Z r z u‖^2 ≤ Z^(-2* G j) * ‖η j‖^4 * ‖conjugatedResidual S P j η a W Z r z (G j) u‖^2 by
          rw [originalFixedPolynomial_norm_sq_conjugatedResidual S hP.2.1 hj η a W hZ r z (G j)]
          nlinarith [mul_nonneg (mul_nonneg ((Real.rpow_pos_of_pos hZ (-2* G j)).le) (pow_nonneg (norm_nonneg (η j)) 4)) (sq_nonneg ‖conjugatedResidual S P j η a W Z r z (G j) u‖), admissible_row_four_le_one j (admissible_of_dvd hP hj) u]) (radialWeight_nonneg Φ hΦ hY u)])
  rwa [sqrt_overlap_prefactor hZ] at hc

end

end

theorem real_smoothed_sum_eq (Φ : 𝓢(ℝ,ℂ))
    (hΦ : ∀ x,0≤x → (Φ x).im=0) {Y } (hY : 0<Y) (f) :
    ∑' u : O,Φ (‖eisEmbedding u‖^2/Y)*(‖f u‖^2 : ℝ) =
      (smoothedEnergy Φ Y f : ℂ) := by
  unfold smoothedEnergy
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro u
  rw [show Φ _ = radialWeight Φ Y u by
      apply Complex.ext
      · rfl
      · simpa  using hΦ _ (div_nonneg (sq_nonneg _) hY.le),Complex.ofReal_mul]
