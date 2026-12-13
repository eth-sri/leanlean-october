module

public import OAI.NumberTheory.DirichletL.Inversion.InitialOverlapFourier

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialExcludedSource
open scoped Classical
open ActualEisensteinCubic CanonicalQuadraticSieve IdealMobiusDivisorSum UniqueFactorizationMonoid
open InverseInitialOverlap

def columns (S:EisIdeals)(P j:EisIdeal):EisIdeals:=
  original S P j |>.image <| idealQuotient j

theorem quotient_properties {P j n:EisIdeal}(hn:Squarefree n)(hg:gcd n P=j):
    Squarefree (idealQuotient j n) ∧ IsCoprime (idealQuotient j n) P ∧
      j*idealQuotient j n=n := by
  have hjn :=hg ▸ GCDMonoid.gcd_dvd_left n P
  exact ⟨hn.squarefree_of_dvd <| idealQuotient_dvd hjn,by
    rw [←hg];exact squarefree_quotient_gcd_coprime n P hn,idealQuotient_mul hjn⟩

section
variable {S:EisIdeals} {P j c:EisIdeal} (hP:Squarefree P) (hj:j∣P)
include hP hj

theorem reconstruct_properties (hc:Squarefree c)(hcp:IsCoprime c P):
    Squarefree (j*c) ∧ gcd (j*c) P=j := ⟨squarefree_mul_iff.mpr ⟨hcp.mono (dvd_refl _) hj |>.symm.isRelPrime,
    hP.squarefree_of_dvd hj,hc⟩,gcd_mul_of_coprime_divisor j c P hj hcp⟩

theorem mem_columns :
    c∈columns S P j ↔ Squarefree c ∧ IsCoprime c P ∧ j*c∈S := by
  constructor
  · intro hc
    obtain ⟨n,hn,rfl⟩:=Finset.mem_image.mp hc
    obtain ⟨hnS,hns,hng⟩:=mem_original.mp hn
    obtain ⟨hcs,hcp,he⟩:=quotient_properties hns hng
    exact ⟨hcs,hcp,he.symm ▸ hnS⟩
  · rintro ⟨hcs,hcp,hnS⟩
    obtain ⟨hns,hng⟩:=reconstruct_properties hP hj hcs hcp
    refine Finset.mem_image.mpr ⟨j*c,mem_original.mpr ⟨hnS,hns,hng⟩,?_⟩
    exact quotient_mul_cancel <| ne_zero_of_dvd_ne_zero hP.ne_zero hj

end

theorem sum_reconstruct (S:EisIdeals){P j:EisIdeal}
    (_hP:Squarefree P)(_hj:j∣P)(f:EisIdeal→ℂ):
    (∑n∈original S P j,f n)=∑c∈columns S P j,f (j*c) := by
  rw [columns,Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [quotient_properties (mem_original.mp hn).2.1 (mem_original.mp hn).2.2 |>.2.2]
  · intro n hn n' hn' he
    have h1:=quotient_properties (mem_original.mp hn).2.1 (mem_original.mp hn).2.2 |>.2.2
    rw [←h1,←quotient_properties (mem_original.mp hn').2.1 (mem_original.mp hn').2.2 |>.2.2,he]

theorem cutoff_argument (j c:EisIdeal)(X:ℝ):
    𝒩 (j*c)/X=𝒩 c/(X/𝒩 j) := by
  rw [map_mul,Nat.cast_mul,div_div_eq_mul_div]
  ring

theorem coefficient_identity (ψ:EisIdeal→*ℂ){P j c:EisIdeal}
    (hj:j∣P)(hcp:IsCoprime c P):
    (moebius <| j*c:ℂ)*ψ (j*c)=(moebius j:ℂ)*ψ j*((moebius c:ℂ)*ψ c) := by
  rw [(hcp.mono (dvd_refl _) hj |>.symm.isRelPrime).moebius_mul,Int.cast_mul,map_mul]
  ring

variable (S:EisIdeals)

theorem polynomial_slice {P j:EisIdeal}
    (hP:Squarefree P)(hj:j∣P)(ψ:EisIdeal→*ℂ)(a:EisIdeal→ℂ)(W:ℝ→ℂ)(X:ℝ):
    (∑n∈original S P j,(moebius n:ℂ)*ψ n*a n*W (𝒩 n/X))=
    (moebius j:ℂ)*ψ j*∑c∈columns S P j,(moebius c:ℂ)*ψ c*a (j*c)*
      W (𝒩 c/(X/𝒩 j)) := by
  rw [sum_reconstruct S hP hj,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  rw [coefficient_identity ψ hj (mem_columns hP hj |>.mp hc).2.1,cutoff_argument]
  ring

theorem polynomial_decomposition {P:EisIdeal}(hP:Squarefree P)
    (ψ:EisIdeal→*ℂ)(a:EisIdeal→ℂ)(W:ℝ→ℂ)(X:ℝ):
    (∑n∈S,(moebius n:ℂ)*ψ n*a n*W (𝒩 n/X))=
    ∑j∈idealDivisors P,(moebius j:ℂ)*ψ j*
      ∑c∈columns S P j,(moebius c:ℂ)*ψ c*a (j*c)*
        W (𝒩 c/(X/𝒩 j)) := by
  have hs:(∑n∈S,(moebius n:ℂ)*ψ n*a n*W (𝒩 n/X))=
      ∑n∈S.filter Squarefree,(moebius n:ℂ)*ψ n*a n*W (𝒩 n/X) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hs:Squarefree n
    · rw [ite_eq_left hs]
    · simp [*]
  rw [hs,sum_original_partition S hP]
  apply Finset.sum_congr rfl
  intro j hj
  exact polynomial_slice S hP (mem_idealDivisors hP.ne_zero |>.mp hj) ψ a W X

end OAI.SevenEighths.InverseInitialExcludedSource

namespace OAI.SevenEighths.InverseInitialPoissonBridge
open scoped Classical SchwartzMap ContDiff
open ActualEisensteinCubic CanonicalQuadraticSieve CanonicalRowCompletion ConcretePrimeRowBridge
open ConcreteTraceCRT UniqueFactorizationMonoid InverseInitialOverlap

section
variable (F : EisIdeals)

def rowPolynomial (A : EisIdeal → ℂ) (u : Eis) : ℂ :=
  ∑ I ∈ F, A I * idealRowHom u I

variable (hF : ∀ I ∈ F, Admissible I)
include hF

lemma pool_positive :
    ∀ I ∈ F, I ≠ 0 := fun I hI => hF I hI |>.1

lemma pool_good :
    ∀ I ∈ F, ∀ Q ∈ normalizedFactors I, goodLambda ∉ Q :=
  fun I hI Q hQ => hF I hI |>.2.2 Q hQ |>.1

theorem idealRowHom_eq_idealSexticRow {I : EisIdeal} (hI : I ∈ F) (u : Eis) :
    idealRowHom u I = idealSexticRow F (pool_positive F hF) (pool_good F hF) I u := by
  let := primePool_maximal F <| pool_positive F hF
  conv_lhs => rw [← idealSupport_product_eq F hI (hF I hI).2.1]
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro q hq
  exact idealRowHom_prime u q.val <| primePool_good F (pool_good F hF) q

end

theorem indexed_smoothed_summable {β : Type*} (C : Finset β)
    (L : β → EisIdeal) (hL : ∀ c ∈ C, Admissible (L c)) (A : β → ℂ)
    (Φ : 𝒮ℂ) (Y : ℝ) (hY : 0 < Y) :
    Summable fun u : Eis => Φ (‖eisEmbedding u‖^2/Y) *
      (‖∑ c ∈ C, A c * idealRowHom u (L c)‖^2 : ℝ) := by
  let F := C.image L
  have hF : ∀ I ∈ F, Admissible I := by
    intro I hI
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hI
    exact hL c hc
  let := primePool_maximal F <| pool_positive F hF
  have he (u : Eis) : (∑ c ∈ C, A c*idealRowHom u (L c)) =
      ∑ c ∈ C, A c*idealSexticRow F (pool_positive F hF) (pool_good F hF) (L c) u := by
    apply Finset.sum_congr rfl
    intro c hc
    rw [idealRowHom_eq_idealSexticRow F hF <| Finset.mem_image.mpr ⟨c,hc,rfl⟩]
  simpa only [he,idealSexticRow] using finiteSquarefreeRow_smoothed_mean_square_summable
    (fun q => q.val) (primePool_good F <| pool_good F hF)
    C (fun c => idealSupport F <| L c) A Φ Y hY

theorem supported_of_dvd {I J : EisIdeal} (hI : Supported I) (hJI : J ∣ I) : Supported J := by
  obtain ⟨K,rfl⟩ := hJI
  exact (supported_mul_iff J K).mp hI |>.1

section
variable (S : EisIdeals) {P j : EisIdeal} (hP : Admissible P) (hj : j ∣ P)
  (hS : ∀ n ∈ S, Squarefree n → Supported n) {c : EisIdeal} (hc : c ∈ columns S P j)
include hP hj hS hc

theorem columns_admissible : Admissible c := by
  obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨hnS,hns,hg⟩ := mem_original.mp hn
  have hs := supported_mul_iff (idealQuotient j n) (residual P j) |>.mpr
    ⟨supported_of_dvd (hS n hnS hns) <| idealQuotient_dvd <| hg ▸ GCDMonoid.gcd_dvd_left n P,
     supported_of_dvd (admissible_supported hP) <| idealQuotient_dvd hj⟩
  exact ⟨hs.1,column_properties hP.2.1 hj hns hg |>.1,hs.2⟩

theorem masked_columns_admissible : Admissible <| j*c := by
  have hjA := admissible_of_dvd hP hj
  have hcA := columns_admissible S hP hj hS hc
  have hs := supported_mul_iff j c |>.mpr ⟨admissible_supported hjA,admissible_supported hcA⟩
  exact ⟨hs.1,squarefree_mul_iff.mpr
    ⟨mem_columns hP.2.1 hj |>.mp hc |>.2.1.symm.isRelPrime,hjA.2.1,hcA.2.1⟩,hs.2⟩

end

theorem norm_idealRowHom_four_eq_two (I : EisIdeal) (hI : Admissible I) (u : Eis) :
    ‖idealRowHom u I‖^4 = ‖idealRowHom u I‖^2 := by
  let F : EisIdeals := {I}
  have hF : ∀ J ∈ F, Admissible J := by
    intro J hJ
    simpa only [Finset.mem_singleton.mp hJ] using hI
  rw [idealRowHom_eq_idealSexticRow F hF <| Finset.mem_singleton_self I]
  let := primePool_maximal F <| pool_positive F hF
  have he := congrArg norm <| finiteSquarefreeRow_self_pair
    (fun q => q.val) (primePool_good F <| pool_good F hF) (idealSupport F I) u
  simp only [norm_mul,norm_star,←pow_two] at he
  change ‖idealSexticRow F (pool_positive F hF) (pool_good F hF) I u‖^2 = _ at he
  rw [show ∀ x : ℝ, x^4=(x^2)^2 by intro x; ring,he]
  unfold rowCoprimeMask
  split_ifs <;> norm_num

section
variable (η : EisIdeal →* ℂ) (u : Eis)

def heckeIdealCharacter : EisIdeal →* ℂ :=
  η * (idealRowHom u).toMonoidHom

theorem heckeIdealCharacter_apply (I : EisIdeal) :
    heckeIdealCharacter η u I = η I * idealRowHom u I := rfl

end

def originalFixedPolynomial (S : EisIdeals) (P j : EisIdeal)
    (η : EisIdeal →* ℂ) (a : EisIdeal → ℂ) (W : ℝ → ℂ)
    (Z r z : ℝ) (u : Eis) : ℂ :=
  (Z^(-(r+z)/2) : ℝ) * ∑ n ∈ original S P j,
    (moebius n : ℂ) * heckeIdealCharacter η u n * heckeIdealCharacter η u P *
      a n * W (𝒩 n/Z^r)

section
variable (P j : EisIdeal) (η : EisIdeal →* ℂ) (a : EisIdeal → ℂ) (W : ℝ → ℂ) (Z r z G : ℝ)

def overlapResidualCoefficient (c : EisIdeal) : ℂ :=
  (moebius c : ℂ) * η c * a (reconstruct P j c) *
    W (𝒩 j/Z^G*(𝒩 c/Z^(r+z-2*G)) /
      (𝒩 (residual P j)/Z^(z-G)))

def overlapPrefactor : ℂ :=
  (moebius j : ℂ)*(moebius <| residual P j : ℂ)*(Z^(-G) : ℝ)*η j^2*
    (Z^(-(r+z-2*G)/2) : ℝ)

end

section
variable (S : EisIdeals)

theorem originalFixedPolynomial_eq {P j : EisIdeal}
    (hP : Squarefree P) (hj : j ∣ P) (η : EisIdeal →* ℂ)
    (a : EisIdeal → ℂ) (W : ℝ → ℂ) {Z : ℝ} (hZ : 0 < Z) (r z G : ℝ) (u : Eis) :
    originalFixedPolynomial S P j η a W Z r z u =
      overlapPrefactor P j η Z r z G * idealRowHom u j^2 *
        rowPolynomial (columns S P j) (overlapResidualCoefficient P j η a W Z r z G) u := by
  have he := normalized_polynomial_fixed_overlap S hP hj (heckeIdealCharacter η u) a W hZ r z G
  change originalFixedPolynomial S P j η a W Z r z u = _ at he
  rw [he]
  simp only [heckeIdealCharacter_apply,
    rowPolynomial,overlapPrefactor,overlapResidualCoefficient,mul_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  ring

theorem maskedResidual_eq (P j : EisIdeal)
    (A : EisIdeal → ℂ) (u : Eis) :
    (∑ c ∈ columns S P j, A c*idealRowHom u (j*c)) =
      idealRowHom u j * rowPolynomial (columns S P j) A u := by
  simp only [map_mul,rowPolynomial,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  ring

end

lemma norm_sq_square_factor (r s : ℂ) (h : ‖r‖^4=‖r‖^2) :
    ‖r^2*s‖^2=‖r*s‖^2 := by
  trans ‖r‖^4*‖s‖^2
  · simp only [norm_mul,norm_pow]; ring
  · rw [h,norm_mul,mul_pow]

section
variable (S : EisIdeals)

theorem originalFixedPolynomial_norm_sq {P j : EisIdeal}
    (hP : Admissible P) (hj : j ∣ P) (η : EisIdeal →* ℂ)
    (a : EisIdeal → ℂ) (W : ℝ → ℂ) {Z : ℝ} (hZ : 0 < Z) (r z G : ℝ) (u : Eis) :
    ‖originalFixedPolynomial S P j η a W Z r z u‖^2 =
      ‖overlapPrefactor P j η Z r z G‖^2 *
        ‖∑ c ∈ columns S P j, overlapResidualCoefficient P j η a W Z r z G c *
          idealRowHom u (j*c)‖^2 := by
  rw [originalFixedPolynomial_eq S hP.2.1 hj η a W hZ r z G,
    maskedResidual_eq,mul_assoc,norm_mul,mul_pow]
  congr 1
  exact norm_sq_square_factor _ _ <| norm_idealRowHom_four_eq_two j (admissible_of_dvd hP hj) u

def residualNormalizedPolynomial (P j : EisIdeal)
    (η : EisIdeal →* ℂ) (a : EisIdeal → ℂ) (W : ℝ → ℂ)
    (Z r z G : ℝ) (u : Eis) : ℂ :=
  (Z^(-(r+z-2*G)/2) : ℝ) * ∑ c ∈ columns S P j,
    overlapResidualCoefficient P j η a W Z r z G c * star (idealRowHom u c)

end

lemma norm_rpow_half_sq {Z : ℝ} (hZ : 0 < Z) (D : ℝ) :
    ‖((Z^(-D/2) : ℝ) : ℂ)‖^2=Z^(-D) := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos <| Real.rpow_pos_of_pos hZ _,
    ←Real.rpow_natCast,←Real.rpow_mul hZ.le]
  congr 1
  norm_num

section
variable (S : EisIdeals)

theorem original_fixed_overlap_smoothed_summable {P j : EisIdeal} (hP : Admissible P) (hj : j ∣ P)
    (hS : ∀ n ∈ S, Squarefree n → Supported n) (η : EisIdeal →* ℂ)
    (a : EisIdeal → ℂ) (W : ℝ → ℂ) {Z : ℝ} (hZ : 0 < Z) (r z G : ℝ)
    (Φ : 𝒮ℂ) (Y : ℝ) (hY : 0 < Y) :
    Summable fun u : Eis => Φ (‖eisEmbedding u‖^2/Y)*
      (‖originalFixedPolynomial S P j η a W Z r z u‖^2 : ℝ) := by
  have hs := (indexed_smoothed_summable (columns S P j) (j*·)
    (fun c hc => masked_columns_admissible S hP hj hS hc)
    (overlapResidualCoefficient P j η a W Z r z G) Φ Y hY).mul_left
      ((‖overlapPrefactor P j η Z r z G‖^2 : ℝ) : ℂ)
  apply hs.congr
  intro u
  rw [originalFixedPolynomial_norm_sq S hP hj η a W hZ r z G,Complex.ofReal_mul]
  ring

theorem original_normalized_polynomial_hecke_rows {P : EisIdeal} (hP : Squarefree P)
    (η : EisIdeal →* ℂ) (a : EisIdeal → ℂ) (W : ℝ → ℂ)
    {Z : ℝ} (hZ : 0 < Z) (r z : ℝ) (G : EisIdeal → ℝ) (u : Eis) :
    (Z^(-(r+z)/2) : ℝ) * (∑ n ∈ S,
      (moebius n : ℂ)*heckeIdealCharacter η u n*heckeIdealCharacter η u P*
        a n*W (𝒩 n/Z^r)) =
      ∑ j ∈ IdealMobiusDivisorSum.idealDivisors P,
        overlapPrefactor P j η Z r z (G j) * idealRowHom u j^2 *
          rowPolynomial (columns S P j)
            (overlapResidualCoefficient P j η a W Z r z <| G j) u := by
  rw [original_normalized_polynomial S hP (heckeIdealCharacter η u) a W hZ r z G]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [heckeIdealCharacter_apply,rowPolynomial,overlapPrefactor,
    overlapResidualCoefficient,mul_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  ring

end

theorem indexed_conjugate_smoothed_summable {β : Type*} (C : Finset β)
    (L : β → EisIdeal) (hL : ∀ c ∈ C, Admissible (L c)) (A : β → ℂ)
    (Φ : 𝒮ℂ) (Y : ℝ) (hY : 0 < Y) :
    Summable fun u : Eis => Φ (‖eisEmbedding u‖^2/Y) *
      (‖∑ c ∈ C, A c * star (idealRowHom u <| L c)‖^2 : ℝ) := by
  have he (u : Eis) : (∑ c ∈ C, A c * star (idealRowHom u <| L c)) =
      star (∑ c ∈ C, star (A c) * idealRowHom u (L c)) := by
    simp only [star_sum,star_mul,star_star,mul_comm]
  simpa only [he,norm_star] using
    indexed_smoothed_summable C L hL (fun c => star <| A c) Φ Y hY

theorem residual_normalized_smoothed_summable
    (S : EisIdeals) {P j : EisIdeal} (hP : Admissible P) (hj : j ∣ P)
    (hS : ∀ n ∈ S, Squarefree n → Supported n) (η : EisIdeal →* ℂ)
    (a : EisIdeal → ℂ) (W : ℝ → ℂ) {Z : ℝ} (hZ : 0 < Z) (r z G : ℝ)
    (Φ : 𝒮ℂ) (Y : ℝ) (hY : 0 < Y) :
    Summable fun u : Eis => Φ (‖eisEmbedding u‖^2/Y)*
      (‖residualNormalizedPolynomial S P j η a W Z r z G u‖^2 : ℝ) := by
  have hs := indexed_conjugate_smoothed_summable (columns S P j) (fun c => c)
    (fun c hc => columns_admissible S hP hj hS hc)
    (overlapResidualCoefficient P j η a W Z r z G) Φ Y hY |>.mul_left
      ((Z^(-(r+z-2*G)) : ℝ) : ℂ)
  apply hs.congr
  intro u
  rw [residualNormalizedPolynomial,norm_mul,mul_pow,norm_rpow_half_sq hZ,Complex.ofReal_mul]
  ring

end OAI.SevenEighths.InverseInitialPoissonBridge
