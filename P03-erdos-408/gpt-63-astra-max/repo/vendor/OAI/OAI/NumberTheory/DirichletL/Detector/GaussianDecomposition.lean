module

public import OAI.NumberTheory.DirichletL.Detector.PhysicalAnalytic

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeRow
open scoped Classical
open MeasureTheory ActualEisensteinCubic

variable (S : EisIdeals) (D : EisIdeal) (Ψ : Eis →* ℂ)

theorem spectralSummand_norm_eq_of_re (s t : ℂ) (h : s.re = t.re) (I J : EisIdeal) :
    ‖spectralSummand S D Ψ s I J‖ = ‖spectralSummand S D Ψ t I J‖ := by
  have h3 : (3 * s).re = (3 * t).re := by simp [Complex.mul_re, h]
  simp only [spectralSummand, norm_mul, fullIdealWeight_norm_eq_of_re _ _ h,
    fullIdealWeight_norm_eq_of_re _ _ h3]

section
variable (σ Z : ℝ)

def mellinSummand (p : EisIdeal × EisIdeal) (y : ℝ) : ℂ :=
  (Z : ℂ) ^ ((σ : ℂ) + y * Complex.I) * Complex.exp (((σ : ℂ) + y * Complex.I) ^ 2) *
    spectralSummand S D Ψ ((σ : ℂ) + y * Complex.I) p.1 p.2

variable (hZ : 0 < Z) (p : EisIdeal × EisIdeal)
include hZ

theorem mellinSummand_norm (y : ℝ) :
    ‖mellinSummand S D Ψ σ Z p y‖ =
      Z ^ σ * Real.exp (σ ^ 2) * ‖spectralSummand S D Ψ (σ : ℂ) p.1 p.2‖ *
        Real.exp (-1 * y ^ 2) := by
  unfold mellinSummand
  rw [norm_mul, verticalKernel_norm Z hZ σ y,
    spectralSummand_norm_eq_of_re S D Ψ _ (σ : ℂ) <| by simp]
  ring

theorem mellinSummand_integrable :
    Integrable <| mellinSummand S D Ψ σ Z p := by
  have hc : Continuous fun y : ℝ => (σ : ℂ) + y * Complex.I := by fun_prop
  have ht : Continuous fun y : ℝ => spectralSummand S D Ψ
      ((σ : ℂ) + y * Complex.I) p.1 p.2 :=
    continuous_const.mul ((fullIdealWeight_continuous p.1).comp hc |>.mul
      ((fullIdealWeight_continuous p.2).comp <| continuous_const.mul hc))
  have hk := (hc.const_cpow (Or.inl <| Complex.ofReal_ne_zero.mpr hZ.ne')).mul ((hc.pow 2).cexp)
  apply ((integrable_exp_neg_mul_sq (b := 1) (by norm_num)).const_mul
    (Z ^ σ * Real.exp (σ ^ 2) * ‖spectralSummand S D Ψ (σ : ℂ) p.1 p.2‖)).mono'
    (hk.mul ht).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun y => (mellinSummand_norm S D Ψ σ Z hZ p y).le

theorem mellinSummand_integral_norm :
    (∫ y : ℝ, ‖mellinSummand S D Ψ σ Z p y‖) =
      ‖spectralSummand S D Ψ (σ : ℂ) p.1 p.2‖ *
        (Z ^ σ * Real.exp (σ ^ 2) * ∫ y : ℝ, Real.exp (-1 * y ^ 2)) := by
  simp only [mellinSummand_norm S D Ψ σ Z hZ, integral_const_mul]
  ring

end

theorem spectralRow_integral_eq_tsum (hΨ : ∀ a, ‖Ψ a‖ ≤ 1) (σ : ℝ) (hσ : 1 < σ)
    (Z : ℝ) (hZ : 0 < Z) :
    (∫ y : ℝ, (Z : ℂ) ^ ((σ : ℂ) + y * Complex.I) *
      Complex.exp (((σ : ℂ) + y * Complex.I) ^ 2) *
      spectralRow S D Ψ ((σ : ℂ) + y * Complex.I)) =
      ∑' p, ∫ y : ℝ, mellinSummand S D Ψ σ Z p y := by
  let := ActualEisensteinCubic.latticeCoordEquiv.injective.countable
  let := ConcretePrimeRowBridge.idealGenerator_injective.countable
  rw [integral_tsum_of_summable_integral_norm
    (mellinSummand_integrable S D Ψ σ Z hZ) <| by
      simp only [mellinSummand_integral_norm S D Ψ σ Z hZ]
      exact spectralRow_summable S D Ψ hΨ (σ : ℂ) hσ |>.norm.mul_right _]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  simp only [mellinSummand, tsum_mul_left, spectralRow]

end OAI.SevenEighths.ProbeRow

namespace OAI.SevenEighths.ProbePhysical

section

section
variable (y : ℝ)

def gaussianMellinProfile : ℂ :=
  ((1/(2*Real.pi):ℝ):ℂ)*(Real.pi:ℂ)^(1/2:ℂ)*
    Complex.exp (-Complex.log (y:ℂ)^2/4)

variable (hy : 0<y) (σ : ℝ)
include hy

lemma gaussianMellin_integral :
    (∫v : ℝ,(y:ℂ)^(-((σ:ℂ)+v*Complex.I))*Complex.exp (((σ:ℂ)+v*Complex.I)^2))=
      (Real.pi:ℂ)^(1/2:ℂ)*Complex.exp (-Complex.log (y:ℂ)^2/4) := by
  have hi (v : ℝ) :
      (y:ℂ)^(-((σ:ℂ)+v*Complex.I))*Complex.exp (((σ:ℂ)+v*Complex.I)^2)=
      Complex.exp ((-1:ℂ)*(v:ℂ)^2+
        Complex.I*(2*(σ:ℂ)-Complex.log (y:ℂ))*(v:ℂ)+
        ((σ:ℂ)^2-Complex.log (y:ℂ)*(σ:ℂ))) := by
    rw [Complex.cpow_def_of_ne_zero <| Complex.ofReal_ne_zero.mpr hy.ne',←Complex.exp_add]
    congr 1
    ring_nf
    simp only [Complex.I_sq]
    ring
  simp_rw [hi]
  rw [integral_cexp_quadratic (by norm_num : (-1:ℂ).re<0)]
  congr 1
  · norm_num
  · congr 1
    ring_nf
    simp only [Complex.I_sq]
    ring

lemma gaussianMellin_inversion :
    ((1/(2*Real.pi):ℝ):ℂ)*
      (∫v : ℝ,(y:ℂ)^(-((σ:ℂ)+v*Complex.I))*Complex.exp (((σ:ℂ)+v*Complex.I)^2))=
      gaussianMellinProfile y := by
  rw [gaussianMellin_integral y hy σ]
  exact mul_assoc _ _ _ |>.symm

end

lemma gaussian_completed_norm_power (a b Z : ℝ) (ha : 0<a) (hb : 0<b) (hZ : 0<Z) (t : ℂ) :
    (Z:ℂ)^t*((a:ℂ)^(-t)*(b:ℂ)^(-(3*t)))=((a*b^3/Z:ℝ):ℂ)^(-t) := by
  rw [Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg (mul_pos ha <| pow_pos hb 3).le hZ.le,
    Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg ha.le (pow_pos hb 3).le]
  rw [show ((b^3:ℝ):ℂ)^(-t)=(b:ℂ)^((3:ℂ)*(-t)) by
    simpa only [Real.rpow_ofNat,Real.rpow_natCast,Complex.ofReal_pow,Complex.cpow_ofNat,Complex.ofReal_ofNat] using
      Complex.cpow_mul_ofReal_nonneg hb.le (3:ℝ) (-t) |>.symm,Complex.cpow_neg (Z:ℂ),div_inv_eq_mul]
  ring

end

section
open scoped Classical
open MeasureTheory ProbeRow ProbeCompleted CompletedGauss CubicEisenstein

def gaussianCompletedProfile (y : ℝ) : ℂ := gaussianMellinProfile y/(Real.sqrt y:ℂ)

lemma gaussianCompleted_Vstar (y : ℝ) (hy : 0<y) :
    Vstar gaussianCompletedProfile y=gaussianMellinProfile y := by
  have h := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy).ne'
  simp only [Vstar,gaussianCompletedProfile]
  field_simp

variable (S : EisIdeals) (D : EisIdeal) (Ψ : Eis→*ℂ)

lemma gaussian_mellinSummand (σ Z : ℝ) (hZ : 0<Z) (I J : EisIdeal) :
    ((1/(2*Real.pi):ℝ):ℂ)*(∫v : ℝ,mellinSummand S D Ψ σ Z (I,J) v)=
      correctedSummand S D Ψ gaussianCompletedProfile Z I J := by
  by_cases hI : I=0
  · subst I
    simp [mellinSummand,spectralSummand,fullIdealWeight,correctedSummand,markedSummand,CompletedGauss.summand]
  by_cases hJ : J=0
  · subst J
    simp [mellinSummand,spectralSummand,fullIdealWeight,correctedSummand,markedSummand,CompletedGauss.summand]
  have hi : (0:ℝ)<Ideal.absNorm I := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hI
  have hj : (0:ℝ)<Ideal.absNorm J := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hJ
  have hq :=
    div_pos (mul_pos hi <| pow_pos hj 3) hZ
  have hp (v : ℝ) : mellinSummand S D Ψ σ Z (I,J) v=
      ((𝒩 I*𝒩 J^3/Z:ℝ):ℂ)^(-((σ:ℂ)+v*Complex.I))*
      Complex.exp (((σ:ℂ)+v*Complex.I)^2)*
      (completedMask S D I J*completedCorrection I J*
        (columnWeight Ψ I/(Real.sqrt <| Ideal.absNorm I:ℂ))*cubeWeight Ψ J) := by
    unfold mellinSummand spectralSummand fullIdealWeight
    simp only [ite_eq_right hI,ite_eq_right hJ]
    rw [←gaussian_completed_norm_power _ _ Z hi hj hZ]
    push_cast
    ring
  simp_rw [hp]
  rw [integral_mul_const,←mul_assoc,gaussianMellin_inversion _ hq σ]
  unfold correctedSummand markedSummand CompletedGauss.summand
  rw [gaussianCompleted_Vstar _ hq]
  ring

variable (hΨ : ∀n,‖Ψ n‖≤1) (σ : ℝ) (hσ : 1<σ) (Z : ℝ) (hZ : 0<Z)
include hΨ hZ

lemma gaussian_correctedSummand_summable :
    Summable fun p : EisIdeal×EisIdeal=>correctedSummand S D Ψ gaussianCompletedProfile Z p.1 p.2 := by
  have hi : Summable (∫v : ℝ,mellinSummand S D Ψ 2 Z · v) := by
    apply Summable.of_norm
    exact Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun p=>norm_integral_le_integral_norm _) <| by
      simp only [mellinSummand_integral_norm S D Ψ 2 Z hZ]
      exact spectralRow_summable S D Ψ hΨ (2:ℂ) (by norm_num) |>.norm.mul_right _
  simpa only [gaussian_mellinSummand S D Ψ 2 Z hZ] using (hi.mul_left ((1/(2*Real.pi):ℝ):ℂ))

include hσ in
theorem spectralRow_eq_gaussianCompleted :
    verticalIntegral σ (fun t=>(Z:ℂ)^t*Complex.exp (t^2)*spectralRow S D Ψ t)=
      correctedCompletedT S D Ψ gaussianCompletedProfile Z := by
  rw [verticalIntegral,spectralRow_integral_eq_tsum S D Ψ hΨ σ hσ Z hZ,←tsum_mul_left]
  unfold correctedCompletedT
  apply tsum_congr
  intro p
  apply gaussian_mellinSummand <;> assumption

end

section
open scoped Classical Topology ContDiff
open DyadicTransfer

section
variable (y : ℝ)

def gaussianCutoff : ℂ := (Real.smoothTransition <| 2-y:ℂ)
def gaussianAnnulus : ℂ := annularCutoff gaussianCutoff y

lemma gaussianCutoff_small (hy : y≤1) : gaussianCutoff y=1 := by
  simp only [gaussianCutoff,Real.smoothTransition.one_of_one_le (by linarith : 1≤2-y),Complex.ofReal_one]

lemma gaussianCutoff_large (hy : 2≤y) : gaussianCutoff y=0 := by
  simp only [gaussianCutoff,Real.smoothTransition.zero_of_nonpos (by linarith : 2-y≤0),Complex.ofReal_zero]

lemma gaussianAnnulus_small (hy : y≤1/2) : gaussianAnnulus y=0 :=
  annularCutoff_eq_zero_of_le_half gaussianCutoff gaussianCutoff_small hy

lemma gaussianAnnulus_large (hy : 2≤y) : gaussianAnnulus y=0 :=
  annularCutoff_eq_zero_of_two_le gaussianCutoff gaussianCutoff_large hy

end

lemma gaussianAnnulus_contDiff : ContDiff ℝ ∞ gaussianAnnulus := by
  exact Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp <| by fun_prop) |>.sub
    <| Complex.ofRealCLM.contDiff.comp <| Real.smoothTransition.contDiff.comp <| by fun_prop

lemma gaussianAnnulus_nonneg (y : ℝ) : 0≤(gaussianAnnulus y).re := by
  by_cases hy : y≤1/2
  · rw [gaussianAnnulus_small y hy]; simp
  · exact sub_nonneg.mpr <| Real.smoothTransition.monotone <| by linarith

lemma gaussianAnnulus_norm (y : ℝ) : ‖gaussianAnnulus y‖=(gaussianAnnulus y).re := by
  rw [show gaussianAnnulus y=(gaussianAnnulus y |>.re:ℂ) by
    simp [gaussianAnnulus,annularCutoff,gaussianCutoff],Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg <| gaussianAnnulus_nonneg y]
  rfl

section
variable (x : ℝ)

lemma gaussianAnnulus_support_scales (K : ℕ)
    (hlo : (2:ℝ)^K≤x) (hhi : x<(2:ℝ)^(K+1)) (j : ℕ) (hj : j∉({K,K+1}:Finset ℕ)) :
    gaussianAnnulus (x/(2:ℝ)^j)=0 := by
  have hp : (0:ℝ)<2^j := by positivity
  have hj' : j≠K ∧ j≠K+1 := by simpa using hj
  by_cases hlt : j<K
  · apply gaussianAnnulus_large
    apply le_div_iff₀ hp |>.mpr
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) <| show j+1≤K by omega
    rw [pow_succ] at h
    linarith
  · apply gaussianAnnulus_small
    apply div_le_iff₀ hp |>.mpr
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) <| show K+2≤j by omega
    have he : (2:ℝ)^(K+2)=2*(2:ℝ)^(K+1) := by rw [pow_succ]; ring
    linarith

lemma gaussianAnnulus_partition (hx : 1≤x) :
    HasSum (fun j : ℕ=>gaussianAnnulus <| x/(2:ℝ)^j) 1 := by
  obtain ⟨K,hlo,hhi⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ)<2)
  have h : HasSum (fun j : ℕ=>gaussianAnnulus <| x/(2:ℝ)^j)
      <| ∑j∈({K,K+1}:Finset ℕ),gaussianAnnulus (x/(2:ℝ)^j) :=
    hasSum_sum_of_ne_finset_zero <| gaussianAnnulus_support_scales x K hlo hhi
  convert h using 1
  rw [Finset.sum_pair (by omega : K≠K+1)]
  unfold gaussianAnnulus annularCutoff
  have he : 2*(x/(2:ℝ)^(K+1))=x/(2:ℝ)^K := by rw [pow_succ]; field_simp
  have hh : 2≤2*(x/(2:ℝ)^K) := by
    have hq : 1≤x/(2:ℝ)^K := one_le_div (by positivity) |>.mpr hlo
    linarith
  rw [he,gaussianCutoff_small _ <| div_le_one (by positivity) |>.mpr hhi.le,
    gaussianCutoff_large _ hh]
  ring

lemma gaussianAnnulus_partition_norm (hx : 1≤x) :
    HasSum (fun j : ℕ=>‖gaussianAnnulus <| x/(2:ℝ)^j‖) 1 := by
  simpa only [gaussianAnnulus_norm,Complex.one_re] using
    Complex.hasSum_re <| gaussianAnnulus_partition x hx

end
open CompletedGauss

variable (Z : ℝ) (j : ℕ) (y : ℝ)

def gaussianDyadicProfile : ℂ :=
  gaussianAnnulus y*gaussianMellinProfile ((2:ℝ)^j*y/Z)/(Real.sqrt y:ℂ)

lemma gaussianDyadicProfile_Vstar (hy : 0<y) :
    Vstar (gaussianDyadicProfile Z j) y=
      gaussianAnnulus y*gaussianMellinProfile ((2:ℝ)^j*y/Z) := by
  have h := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy).ne'
  simp only [Vstar,gaussianDyadicProfile]
  field_simp

end
open scoped Classical
open ProbeCompleted CompletedGauss

section
variable {α : Type*} (a : α→ℂ) (N : α→ℝ) (ha : Summable a) (hN : ∀p,a p≠0→1≤N p)
include ha hN

lemma annular_reassembly_summable :
    Summable fun q : α×ℕ=>gaussianAnnulus (N q.1/(2:ℝ)^q.2)*a q.1 := by
  have hs (p : α) : HasSum (fun j : ℕ=>‖gaussianAnnulus (N p/(2:ℝ)^j)*a p‖) ‖a p‖ := by
    by_cases hp : a p=0
    · simp_all
    · simpa using gaussianAnnulus_partition_norm (N p) (hN p hp) |>.mul_right ‖a p‖
  apply Summable.of_norm
  apply summable_prod_of_nonneg (fun _=>norm_nonneg _) |>.mpr
  exact ⟨fun p=>hs p |>.summable,by simpa only [fun p=>hs p |>.tsum_eq] using ha.norm⟩

lemma annular_reassembly :
    (∑'j : ℕ,∑'p : α,gaussianAnnulus (N p/(2:ℝ)^j)*a p)=∑'p,a p := by
  rw [Summable.tsum_comm (f:=fun p : α=>fun j : ℕ=>gaussianAnnulus (N p/(2:ℝ)^j)*a p)
    <| annular_reassembly_summable a N ha hN]
  apply tsum_congr
  intro p
  by_cases hp : a p=0
  · simp [hp]
  · simpa using gaussianAnnulus_partition (N p) (hN p hp) |>.mul_right (a p) |>.tsum_eq

end

variable (S : EisIdeals) (D : EisIdeal) (Ψ : Eis→*ℂ)

lemma gaussian_dyadic_correctedSummand (Z : ℝ) (hZ : 0<Z) (j : ℕ) (I J : EisIdeal) :
    correctedSummand S D Ψ (gaussianDyadicProfile Z j) ((2:ℝ)^j) I J=
      gaussianAnnulus (𝒩 I*𝒩 J^3/(2:ℝ)^j)*
        correctedSummand S D Ψ gaussianCompletedProfile Z I J := by
  by_cases hI : I=0
  · subst I
    simp [correctedSummand,markedSummand,summand]
  by_cases hJ : J=0
  · subst J
    simp [correctedSummand,markedSummand,summand]
  have hi : (0:ℝ)<Ideal.absNorm I := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hI
  have hj : (0:ℝ)<Ideal.absNorm J := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hJ
  have hN := mul_pos hi <| pow_pos hj 3
  unfold correctedSummand markedSummand summand
  rw [gaussianDyadicProfile_Vstar _ _ _ <| div_pos hN <| by positivity,
    gaussianCompleted_Vstar _ <| div_pos hN hZ]
  have he : (2:ℝ)^j*(𝒩 I*𝒩 J^3/(2:ℝ)^j)/Z=
      𝒩 I*𝒩 J^3/Z := by
    field_simp
  rw [he]
  ring

lemma gaussian_correctedSummand_norm_ge_one (Z : ℝ) (I J : EisIdeal)
    (h : correctedSummand S D Ψ gaussianCompletedProfile Z I J≠0) :
    1≤𝒩 I*𝒩 J^3 := by
  have hI : I≠0 := by intro he; subst I; simp [correctedSummand,markedSummand,summand] at h
  have hJ : J≠0 := by intro he; subst J; simp [correctedSummand,markedSummand,summand] at h
  exact_mod_cast one_le_mul_of_one_le_of_one_le (Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hI) <| one_le_pow₀ <| Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hJ

theorem correctedGaussian_eq_tsum_dyadic (hΨ : ∀n,‖Ψ n‖≤1) (Z : ℝ) (hZ : 0<Z) :
    correctedCompletedT S D Ψ gaussianCompletedProfile Z=
      ∑'j : ℕ,correctedCompletedT S D Ψ (gaussianDyadicProfile Z j) ((2:ℝ)^j) := by
  unfold correctedCompletedT
  simp_rw [gaussian_dyadic_correctedSummand S D Ψ Z hZ]
  exact annular_reassembly _ _ (gaussian_correctedSummand_summable S D Ψ hΨ Z hZ)
    (fun p=>gaussian_correctedSummand_norm_ge_one S D Ψ Z p.1 p.2) |>.symm

end OAI.SevenEighths.ProbePhysical
