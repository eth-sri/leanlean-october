module

public import OAI.NumberTheory.DirichletL.Inversion.InitialOverlap

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.InverseInitialPoissonBridge

open ActualEisensteinCubic CanonicalQuadraticSieve CanonicalRowCompletion ConcretePrimeRowBridge ConcreteTraceCRT UniqueFactorizationMonoid InverseInitialOverlap

section
variable (F : Finset (Ideal Eis))

def rowPolynomial (A : Ideal Eis → ℂ) (u)  :=
  ∑ I ∈ F, A I * idealRowHom u I

section
variable (hF : ∀ I ∈ F, Admissible I)
include hF

lemma pool_positive :
    ∀ I ∈ F, I ≠ 0 := fun I hI => (hF I hI).1

lemma pool_good :
    ∀ I ∈ F, ∀ Q ∈ normalizedFactors I, goodLambda ∉ Q :=
  fun I hI Q hQ => ((hF I hI).2.2 Q hQ).1

theorem idealRowHom_eq_idealSexticRow
    {I } (hI : I ∈ F) (u) :
    idealRowHom u I = idealSexticRow F (pool_positive F hF) (pool_good F hF) I u := by
  let : ∀ q : primePool F, q.val.IsMaximal := primePool_maximal F (pool_positive F hF)
  conv_lhs => rw [← idealSupport_product_eq F hI (hF I hI).2.1]
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro q hq
  exact idealRowHom_prime u q.val (primePool_good F (pool_good F hF) q)

end

end

theorem indexed_smoothed_summable {β } (C)
    (L : β → Ideal Eis) (hL : ∀ c ∈ C, Admissible (L c)) (A : β → ℂ)
    (Φ : 𝓢(ℝ,ℂ)) (Y) (hY : 0 < Y) :
    Summable (fun u : Eis => Φ (‖eisEmbedding u‖^2/Y) *
      (‖∑ c ∈ C, A c * idealRowHom u (L c)‖^2 : ℝ)) := by
  let F := C.image L
  have hF : ∀ I ∈ F, Admissible I := by
    grind
  let : ∀ q : primePool F, q.val.IsMaximal := primePool_maximal F (pool_positive F hF)
  have he (u : Eis) : ∑ c ∈ C, A c*idealRowHom u (L c) =
      ∑ c ∈ C, A c*idealSexticRow F (pool_positive F hF) (pool_good F hF) (L c) u := by
    apply Finset.sum_congr rfl
    grind [idealRowHom_eq_idealSexticRow]
  simpa only [he,idealSexticRow] using finiteSquarefreeRow_smoothed_mean_square_summable
    (fun q => q.val) (primePool_good F (pool_good F hF))
    C (fun c => idealSupport F (L c)) A Φ Y hY

theorem supported_of_dvd {I J : Ideal Eis} (hI : Supported I) (hJI : J ∣ I) : Supported J := by
  obtain ⟨K,rfl⟩ := hJI
  exact (supported_mul_iff J K).mp hI |>.1

theorem columns_admissible (S : Finset (Ideal Eis)) {P j : Ideal Eis}
    (hP : Admissible P) (hj : j ∣ P)
    (hS : ∀ n ∈ S, Squarefree n → Supported n)
    {c : Ideal Eis} (hc : c ∈ columns S P j) : Admissible c := by
  obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨hnS,hns,hg⟩ := mem_original.mp hn
  have hs := (supported_mul_iff (idealQuotient j n) (residual P j)).mpr
    ⟨supported_of_dvd (hS n hnS hns) (idealQuotient_dvd (show j ∣ n from hg ▸ GCDMonoid.gcd_dvd_left n P)),
     supported_of_dvd (admissible_supported hP) (idealQuotient_dvd hj)⟩
  exact ⟨hs.1,(column_properties hP.2.1 hj hns hg).1,hs.2⟩

theorem norm_idealRowHom_four_eq_two (I : Ideal Eis) (hI : Admissible I) (u) :
    ‖idealRowHom u I‖^4 = ‖idealRowHom u I‖^2 := by
  let F : Finset (Ideal Eis) := {I}
  have hF : ∀ J ∈ F, Admissible J := by
    grind
  rw [idealRowHom_eq_idealSexticRow F hF (Finset.mem_singleton_self I)]
  let : ∀ q : primePool F, q.val.IsMaximal := primePool_maximal F (pool_positive F hF)
  have he := congrArg norm (finiteSquarefreeRow_self_pair
    (fun q => q.val) (primePool_good F (pool_good F hF)) (idealSupport F I) u)
  simp only [norm_mul,norm_star,←pow_two] at he
  change ‖idealSexticRow F (pool_positive F hF) (pool_good F hF) I u‖^2 = _ at he
  rw [show ∀ x : ℝ, x^4=(x^2)^2 by grind,he]
  unfold rowCoprimeMask
  split_ifs <;> norm_num

section
variable (η : Ideal Eis →* ℂ) (u : Eis)

def heckeIdealCharacter  :=
  η * (idealRowHom u).toMonoidHom

theorem heckeIdealCharacter_apply (I) :
    heckeIdealCharacter η u I = η I * idealRowHom u I := rfl

end

def originalFixedPolynomial (S : Finset (Ideal Eis)) (P j : Ideal Eis)
    (η) (a : Ideal Eis → ℂ) (W : ℝ → ℂ)
    (Z r z : ℝ) (u)  :=
  (Z^(-(r+z)/2) : ℝ) * ∑ n ∈ original S P j,
    moebius n * heckeIdealCharacter η u n * heckeIdealCharacter η u P *
      a n * W (Ideal.absNorm n /Z^r)

section
variable (P j : Ideal Eis) (η : Ideal Eis →* ℂ)

def overlapResidualCoefficient
    (a : Ideal Eis → ℂ) (W : ℝ → ℂ) (Z r z G : ℝ) (c)  :=
  moebius c * η c * a (reconstruct P j c) *
    W (Ideal.absNorm j /Z^G *(Ideal.absNorm c /Z^(r+z-2*G)) /
      (Ideal.absNorm (residual P j) /Z^(z-G)))

def overlapPrefactor (Z r z G : ℝ)  :=
  moebius j * moebius (residual P j) *(Z^(-G) : ℝ)*η j^2*
    (Z^(-(r+z-2*G)/2) : ℝ)

end

section
variable (S : Finset (Ideal Eis))

theorem originalFixedPolynomial_eq {P j }
    (hP : Squarefree P) (hj : j ∣ P) (η)
    (a) (W) {Z } (hZ : 0 < Z) (r z G) (u) :
    originalFixedPolynomial S P j η a W Z r z u =
      overlapPrefactor P j η Z r z G * idealRowHom u j ^2 *
        rowPolynomial (columns S P j) (overlapResidualCoefficient P j η a W Z r z G) u := by
  have he := normalized_polynomial_fixed_overlap S hP hj (heckeIdealCharacter η u) a W hZ r z G
  change originalFixedPolynomial S P j η a W Z r z u = _ at he
  rw [he]
  simp only [heckeIdealCharacter_apply,
    rowPolynomial,overlapPrefactor,overlapResidualCoefficient,mul_pow,Finset.mul_sum]
  grind

theorem maskedResidual_eq (P j : Ideal Eis)
    (A) (u) :
    ∑ c ∈ columns S P j, A c*idealRowHom u (j*c) =
      idealRowHom u j * rowPolynomial (columns S P j) A u := by
  simp only [map_mul,rowPolynomial,Finset.mul_sum]
  grind

end

lemma norm_sq_square_factor (r s : ℂ) (h : ‖r‖^4=‖r‖^2) :
    ‖r^2*s‖^2=‖r*s‖^2 := by
  calc
    _ = ‖r‖^4*‖s‖^2 := by simp only [norm_mul,norm_pow]; ring
    _ = ‖r*s‖^2 := by rw [h,norm_mul,mul_pow]

section
variable (S : Finset (Ideal Eis))

theorem originalFixedPolynomial_norm_sq {P j : Ideal Eis}
    (hP : Admissible P) (hj : j ∣ P) (η)
    (a) (W) {Z } (hZ : 0 < Z) (r z G) (u) :
    ‖originalFixedPolynomial S P j η a W Z r z u‖^2 =
      ‖overlapPrefactor P j η Z r z G‖^2 *
        ‖∑ c ∈ columns S P j, overlapResidualCoefficient P j η a W Z r z G c *
          idealRowHom u (j*c)‖^2 := by
  rw [originalFixedPolynomial_eq S hP.2.1 hj η a W hZ r z G,
    maskedResidual_eq,mul_assoc,norm_mul,mul_pow]
  congr 1
  exact norm_sq_square_factor _ _ (norm_idealRowHom_four_eq_two j (admissible_of_dvd hP hj) u)

def residualNormalizedPolynomial (P j : Ideal Eis)
    (η) (a) (W)
    (Z r z G) (u)  :=
  (Z^(-(r+z-2*G)/2) : ℝ) * ∑ c ∈ columns S P j,
    overlapResidualCoefficient P j η a W Z r z G c * star (idealRowHom u c)

end

lemma norm_rpow_half_sq {Z } (hZ : 0 < Z) (D : ℝ) :
    ‖((Z^(-D/2) : ℝ) : ℂ)‖^2=Z^(-D) := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hZ _),
    ←Real.rpow_natCast,←Real.rpow_mul hZ.le]
  congr 1
  norm_num

theorem original_normalized_polynomial_hecke_rows
    (S) {P } (hP : Squarefree P)
    (η) (a) (W)
    {Z } (hZ : 0 < Z) (r z) (G : Ideal Eis → ℝ) (u) :
    (Z^(-(r+z)/2) : ℝ) * ∑ n ∈ S,
      (moebius n : ℂ)*heckeIdealCharacter η u n*heckeIdealCharacter η u P*
        a n*W ((Ideal.absNorm n : ℝ)/Z^r) =
      ∑ j ∈ IdealMobiusDivisorSum.idealDivisors P,
        overlapPrefactor P j η Z r z (G j) * idealRowHom u j ^2 *
          rowPolynomial (columns S P j)
            (overlapResidualCoefficient P j η a W Z r z (G j)) u := by
  rw [show (Z ^ (-(r + z) / 2) : ℝ) * ∑ n ∈ S, (moebius n : ℂ) * (heckeIdealCharacter η u) n * (heckeIdealCharacter η u) P * a n * W ((Ideal.absNorm n : ℝ) / Z ^ r) = ∑ j ∈ OAI.IdealMobiusDivisorSum.idealDivisors P, (moebius j : ℂ) * (moebius (OAI.SevenEighths.InverseInitialOverlap.residual P j) : ℂ) * (Z ^ (-G j) : ℝ) * (heckeIdealCharacter η u) j ^ 2 * (Z ^ (-(r + z - 2 * G j) / 2) : ℝ) * ∑ c ∈ columns S P j, (moebius c : ℂ) * (heckeIdealCharacter η u) c * a (reconstruct P j c) * W ((Ideal.absNorm j : ℝ) / Z ^ G j * ((Ideal.absNorm c : ℝ) / Z ^ (r + z - 2 * G j)) / ((Ideal.absNorm (OAI.SevenEighths.InverseInitialOverlap.residual P j) : ℝ) / Z ^ (z - G j))) by
      have hf := sum_moebius_filter S (fun n =>
        (heckeIdealCharacter η u) n * (heckeIdealCharacter η u) P * a n * W ((Ideal.absNorm n : ℝ) / Z ^ r))
      simp only [← mul_assoc] at hf
      rw [hf]
      rw [sum_original_partition S hP, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      exact normalized_polynomial_fixed_overlap S hP
        ((OAI.IdealMobiusDivisorSum.mem_idealDivisors hP.ne_zero).mp hj) (heckeIdealCharacter η u) a W hZ r z _]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [heckeIdealCharacter_apply,rowPolynomial,overlapPrefactor,
    overlapResidualCoefficient,mul_pow,Finset.mul_sum]
  grind
