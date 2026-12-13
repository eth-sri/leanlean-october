module

public import OAI.NumberTheory.DirichletL.Moments.DetectorDictionary
public import OAI.NumberTheory.DirichletL.Hecke.DetectorRelativePrime
public import OAI.NumberTheory.DirichletL.Detector.RayPhaseAmplitude

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentDetectorDictionary
open scoped Classical ComplexConjugate
open HeckeFamily CanonicalRowCompletion CenteredMomentHeckeSlots CenteredMomentWholeSlotDeletion
open CenteredMomentPrimeSlot HeckeDetectorRelativePrime

section
variable (η : Character) (W : ℝ→ℂ) (D : ℝ) (z : ℂ) (P : HeckeIdeal)

def physicalSlotCoefficient : ℂ :=
  idealCoeff η.inverse P*conj (W (𝒩 P/D)*((𝒩 P/D:ℝ):ℂ)^(z-1))

lemma physicalSlotCoefficient_annular (hP : P≠0) (hD : 0<D) :
    physicalSlotCoefficient η W D z P=idealCoeff η.inverse P*
      HeckePrimeAnnular.annularWeight (fun y=>conj <| W y) D (1-z.re) (-z.im) P := by
  have hn : 0<𝒩 P := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hP
  unfold physicalSlotCoefficient HeckePrimeAnnular.annularWeight
  rw [map_mul,HeckeInverseAmplification.conj_positive_cpow _ <| div_pos hn hD]
  rw [show conj (z-1)= -HeckeDyadic.shift (1-z.re) (-z.im) by
    apply Complex.ext <;> simp [HeckeDyadic.shift]]

end

theorem physical_slot_conj (M : HeckeIdeal) (H : Subgroup (HeckeO⧸M)ˣ)
    (η : Character) (m u : HeckeO) (hmLam : ConcretePrimeRowBridge.goodLambda∣m)
    (hMm : M≤⟮m⟯) (W : ℝ→ℂ) (b D : ℝ) (z : ℂ) (hD : 0<D)
    (hη : ∀P∈primePool M H b D,W (𝒩 P/D)≠0→IsCoprime P η.modulus) :
    normalizedSlot η m 1 u (primePool M H b D) (physicalSlotCoefficient η W D z) 0 D=
      conj (HeckePrimeRow.canonicalPrimeAmplitude M H u W b D z) := by
  unfold normalizedSlot rowSlot HeckePrimeRow.canonicalPrimeAmplitude
  rw [←sqrt_inverse_cpow D hD,map_mul]
  simp only [map_inv₀,Complex.conj_ofReal,Complex.ofReal_zero,one_mul,mul_zero,Complex.cpow_zero,mul_one,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro P hP
  obtain ⟨_,hp,hclass⟩ := Finset.mem_filter.mp hP
  let := Ideal.isPrime_of_prime hp |>.isMaximal hp.ne_zero
  have hg := HeckePrimeRow.identityClass_prime_good M H m hmLam hMm P hclass
  rw [idealRowHom_argument_mul,idealRowHom_prime_sixth_mask m P hg,ite_eq_left <| HeckePrimeRow.identityClass_coprime_larger M H hclass hMm,one_mul]
  by_cases hw : W (𝒩 P/D)=0
  · simp only [physicalSlotCoefficient,hw,zero_mul,map_zero,mul_zero,zero_mul]
  · have hn := idealCoeff_ne_zero_of_coprime η P hp.ne_zero <| hη P hP hw
    simp only [physicalSlotCoefficient,HeckeDetectorRelativePrime.idealCoeff_inverse,map_mul,starRingEnd_self_apply]
    field_simp

open scoped Topology
open Filter

section
variable (η : Character)

lemma annular_prime_coprime (a D : ℝ) (ha : 0<a) (hD : 0<D)
    (hlarge : (η.modulus.absNorm:ℝ)/a<D)
    (W : ℝ→ℂ) (hs : Function.support W⊆Set.Ici a)
    (P : HeckeIdeal) (hp : Prime P) (hW : W (𝒩 P/D)≠0) :
    IsCoprime P η.modulus := by
  apply ProbeRaySlots.prime_coprime_of_norm_gt η ⟨P,hp⟩
  have hh : (η.modulus.absNorm:ℝ)<a*D := by
    have hh := div_lt_iff₀ ha |>.mp hlarge
    nlinarith
  exact hh.trans_le <| le_div_iff₀ hD |>.mp <| hs hW

theorem eventually_primePool_coprime (a : ℝ) (ha : 0<a) :
    ∀ᶠD : ℝ in atTop,∀(M : HeckeIdeal)(H : Subgroup (HeckeO⧸M)ˣ)(W : ℝ→ℂ)(b : ℝ),
      Function.support W⊆Set.Ici a →
      ∀P∈primePool M H b D,W (𝒩 P/D)≠0→IsCoprime P η.modulus := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop ((η.modulus.absNorm:ℝ)/a)] with D hD hlarge
  intro M H W b hs P hP hW
  exact annular_prime_coprime η a D ha hD hlarge W hs P (Finset.mem_filter.mp hP).2.1 hW

theorem eventually_primePool_power_coprime (a ell : ℝ) (ha : 0<a) (hell : 0<ell) :
    ∀ᶠZ : ℝ in atTop,∀(M : HeckeIdeal)(H : Subgroup (HeckeO⧸M)ˣ)(W : ℝ→ℂ)(b : ℝ),
      Function.support W⊆Set.Ici a →
      ∀P∈primePool M H b <| Z^ell,W (𝒩 P/Z^ell)≠0→IsCoprime P η.modulus :=
  tendsto_rpow_atTop hell |>.eventually <| eventually_primePool_coprime η a ha

end
open HeckeRowClosure

lemma normalizedSlot_character (η ν : Character) (m A z : HeckeO)
    (S : HeckeIdeals) (β : HeckeIdeal→ℂ) (t D : ℝ) :
    normalizedSlot η m A z S (fun P=>idealCoeff ν P*β P) t D=
      normalizedSlot (η.product ν) m A z S β t D := by
  unfold normalizedSlot rowSlot
  congr 1
  apply Finset.sum_congr rfl
  intro P hP
  rw [idealCoeff_product]
  ring

variable (M : HeckeIdeal) (H : Subgroup (HeckeO⧸M)ˣ) (η χ ν : Character) (m A z : HeckeO)
  (hrow : ∀n,elementCoeff χ n=rowTwist (elementHom η) m 1 (A*z) n)
include hrow

lemma product_row_presentation :
    ∀n,elementCoeff (χ.product ν) n=rowTwist (elementHom <| η.product ν) m 1 (A*z) n := by
  intro n
  rw [elementCoeff_product,hrow]
  change (elementCoeff η n*((idealRowHom (m^6*1^4*(A*z))).toMonoidHom.comp principalIdealHom.toMonoidHom) n)*elementCoeff ν n=
    elementCoeff (η.product ν) n*((idealRowHom (m^6*1^4*(A*z))).toMonoidHom.comp principalIdealHom.toMonoidHom) n
  rw [elementCoeff_product]
  ring

theorem relative_normalizedSlot_eq_ray (W : ℝ→ℂ) (b D σ t v : ℝ) (hD : 0<D) :
    normalizedSlot η m A z (primePool M H b D)
      (fun P=>idealCoeff ν P*HeckePrimeAnnular.annularWeight W D σ v P) t D=
      (D:ℂ)^(Complex.I*t)*HeckePrimeRay.rayPrimePolynomial M H (χ.product ν) W b D σ (t+v) := by
  rw [normalizedSlot_character]
  exact CenteredMomentPrimeSlotShift.normalizedSlot_eq_ray M H (η.product ν) (χ.product ν)
    m A z (product_row_presentation η χ ν m A z hrow) W b D σ t v hD

end OAI.SevenEighths.CenteredMomentDetectorDictionary
