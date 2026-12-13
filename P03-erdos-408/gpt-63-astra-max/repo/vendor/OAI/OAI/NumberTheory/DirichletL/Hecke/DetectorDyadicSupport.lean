module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorProfilesCutoffs
public import OAI.NumberTheory.DirichletL.Hecke.DyadicSource

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeDetectorDyadicBridge

section
open scoped Classical Topology
open Complex HeckeFamily HeckeDyadic HeckeDetectorFourier

lemma norm_phase (x D : ℝ) (hx : 0<x) (hD : 0<D) (s : ℂ) (t : ℝ) :
    (x : ℂ)^(-s)*FourierBridge.logPhase t (Real.log <| x/D) =
      (D : ℂ)^(-s)*((x/D : ℝ) : ℂ)^(-HeckeDyadic.shift s.re (2*Real.pi*t-s.im)) := by
  have hxD := div_pos hx hD
  rw [Complex.cpow_def_of_ne_zero <| Complex.ofReal_ne_zero.mpr hx.ne',
    Complex.cpow_def_of_ne_zero <| Complex.ofReal_ne_zero.mpr hD.ne',
    Complex.cpow_def_of_ne_zero <| Complex.ofReal_ne_zero.mpr hxD.ne',
    ← Complex.ofReal_log hx.le, ← Complex.ofReal_log hD.le,
    ← Complex.ofReal_log hxD.le]
  unfold FourierBridge.logPhase HeckeDyadic.shift
  rw [← Complex.exp_add, ← Complex.exp_add, Real.log_div hx.ne' hD.ne']
  congr 1
  rw [Complex.re_add_im s |>.symm]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero,
    sub_zero, add_zero, add_im, mul_im, mul_one, zero_add]
  push_cast
  ring

lemma normalization (D : ℝ) (hD : 0<D) (s : ℂ) :
    (D : ℂ)^((1/2 : ℂ)-s)*(D : ℂ)^(-(1/2 : ℂ))=(D : ℂ)^(-s) := by
  rw [← Complex.cpow_add _ _ <| Complex.ofReal_ne_zero.mpr hD.ne']
  congr 1
  ring

section
variable (χ : Character) (inverse : Bool) (W : ℝ→ℂ)

lemma polynomial_eq_finite (D σ freq : ℝ) (S : Finset <| Ideal O)
    (hcover : ∀ J : Ideal O, J≠0 → W (𝒩 J/D)≠0 → J∈S) :
    polynomial χ inverse W D σ freq =
      (D : ℂ)^(-(1/2 : ℂ))*∑ J∈S,
        coefficient χ inverse J*W (𝒩 J/D)*
          ((𝒩 J/D : ℝ) : ℂ)^(-HeckeDyadic.shift σ freq) := by
  unfold polynomial
  congr 1
  let f := fun J => coefficient χ inverse J*W (𝒩 J/D)*
    ((𝒩 J/D : ℝ) : ℂ)^(-HeckeDyadic.shift σ freq)
  have hf : Function.support f ⊆ {J : Ideal O | J≠0} := by
    intro J hJ hzero
    subst J
    apply hJ
    dsimp only [f]
    rw [coefficient_zero, zero_mul, zero_mul]
  have he := tsum_subtype_eq_of_support_subset hf
  change (∑' J : {J : Ideal O // J≠0}, f J.val)=_
  apply he.trans
  apply tsum_eq_sum
  intro J hJ
  by_cases hj : J=0
  · subst J
    dsimp only [f]
    rw [coefficient_zero, zero_mul, zero_mul]
  grind

theorem phase_sum_eq_polynomial
    (D : ℝ) (hD : 0<D) (s : ℂ) (t : ℝ) (S : Finset <| Ideal O)
    (hS : ∀ J∈S, J≠0)
    (hcover : ∀ J : Ideal O, J≠0 → W (𝒩 J/D)≠0 → J∈S) :
    (∑ J∈S, coefficient χ inverse J*(J.absNorm : ℂ)^(-s)*
      W (𝒩 J/D)*FourierBridge.logPhase t (Real.log <| 𝒩 J/D)) =
      (D : ℂ)^((1/2 : ℂ)-s)*polynomial χ inverse W D s.re (2*Real.pi*t-s.im) := by
  rw [polynomial_eq_finite χ inverse W D s.re (2*Real.pi*t-s.im) S hcover,
    ← mul_assoc, normalization D hD s, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  have hp := norm_phase 𝒩 J D (by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr <| hS J hJ) hD s t
  simp only [Complex.ofReal_natCast] at hp
  grind

end

section
variable (V W : ℝ→ℂ)

def inverseProfile (Dstar D : ℝ) (x : ℝ) : ℂ :=
  V (D*x/Dstar)*W x

lemma inverseProfile_at_norm (Dstar D x : ℝ) (hD : 0<D) :
    inverseProfile V W Dstar D (x/D)=V (x/Dstar)*W (x/D) := by
  unfold inverseProfile
  congr 2
  field_simp

end

section
variable (χ : Character)

lemma weighted_eq (s : ℂ) (J : Ideal O) (hJ : J≠0) :
    IdealEuler.weighted (idealCoeff χ) s J=idealCoeff χ J*(J.absNorm : ℂ)^(-s) := by
  simp only [IdealEuler.weighted, IdealEuler.normWeight, MonoidWithZeroHom.coe_mk,
    ZeroHom.coe_mk, CubicEisenstein.fullIdealWeight, ite_eq_right hJ]

theorem plain_phase_eq (W : ℝ→ℂ) (D : ℝ) (hD : 0<D)
    (s : ℂ) (t : ℝ) (S : Finset <| Ideal O) (hS : ∀ J∈S, J≠0)
    (hcover : ∀ J : Ideal O, J≠0 → W (𝒩 J/D)≠0 → J∈S) :
    phasePolynomial S (plainCoefficient χ W D s)
      (fun J => Real.log <| 𝒩 J/D) t =
      (D : ℂ)^((1/2 : ℂ)-s)*polynomial χ false W D s.re (2*Real.pi*t-s.im) := by
  rw [← phase_sum_eq_polynomial χ false W D hD s t S hS hcover]
  unfold phasePolynomial
  apply Finset.sum_congr rfl
  intro J hJ
  rw [plainCoefficient, weighted_eq χ s J <| hS J hJ]
  rfl

theorem inverse_phase_eq (V W : ℝ→ℂ) (Dstar D : ℝ) (hD : 0<D)
    (s : ℂ) (t : ℝ) (S : Finset <| Ideal O) (hS : ∀ J∈S, J≠0)
    (hcover : ∀ J : Ideal O, J≠0 → inverseProfile V W Dstar D (𝒩 J/D)≠0 → J∈S) :
    phasePolynomial S (inverseCoefficient χ V W Dstar D s)
      (fun J => Real.log <| 𝒩 J/D) t =
      (D : ℂ)^((1/2 : ℂ)-s)*
        polynomial χ true (inverseProfile V W Dstar D) D s.re (2*Real.pi*t-s.im) := by
  rw [← phase_sum_eq_polynomial χ true (inverseProfile V W Dstar D) D hD s t S hS hcover]
  unfold phasePolynomial
  apply Finset.sum_congr rfl
  intro J hJ
  rw [inverseCoefficient, weighted_eq χ s J <| hS J hJ, inverseProfile_at_norm V W Dstar D _ hD]
  simp only [coefficient, ite_true]
  ring

end

lemma normalization_norm (D : ℝ) (hD : 0<D) (s : ℂ) :
    ‖(D : ℂ)^((1/2 : ℂ)-s)‖=D^(1/2-s.re) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hD]
  congr 1
  simp

theorem pair_phase_norm (χ : Character) (V W₁ W₂ : ℝ→ℂ) (Dstar D N : ℝ)
    (hD : 0<D) (hN : 0<N) (s : ℂ) (t : ℝ) (S R : Finset <| Ideal O)
    (hS : ∀ J∈S, J≠0) (hR : ∀ J∈R, J≠0)
    (hcoverS : ∀ J : Ideal O, J≠0 → inverseProfile V W₁ Dstar D (𝒩 J/D)≠0 → J∈S)
    (hcoverR : ∀ J : Ideal O, J≠0 → W₂ (𝒩 J/N)≠0 → J∈R) :
    ‖phasePolynomial S (inverseCoefficient χ V W₁ Dstar D s)
        (fun J => Real.log <| 𝒩 J/D) t‖ *
      ‖phasePolynomial R (plainCoefficient χ W₂ N s)
        (fun J => Real.log <| 𝒩 J/N) t‖ =
      D^(1/2-s.re)*N^(1/2-s.re)*
        (‖polynomial χ true (inverseProfile V W₁ Dstar D) D s.re <| 2*Real.pi*t-s.im‖ *
         ‖polynomial χ false W₂ N s.re <| 2*Real.pi*t-s.im‖) := by
  rw [inverse_phase_eq χ V W₁ Dstar D hD s t S hS hcoverS,
    plain_phase_eq χ W₂ N hN s t R hR hcoverR,
    norm_mul, norm_mul, normalization_norm D hD s, normalization_norm N hN s]
  ring

end
open scoped Classical
open HeckeFamily HeckeDetectorFinite HeckeDetectorPartition ConcretePrimeRowBridge

section
variable (U : ℝ)

def fourierSet : HeckeIdeals := idealsUpTo ⌈16*U⌉₊

lemma fourierSet_nonzero (J : HeckeIdeal) (hJ : J∈fourierSet U) : J≠0 := by
  have hn := mem_idealsUpTo.mp hJ |>.1
  exact Ideal.absNorm_eq_zero_iff.not.mp <| by omega

lemma pairSet_subset_fourier (hU : 0≤U) :
    pairSet U ⊆ fourierSet U ×ˢ fourierSet U := by
  intro p hp
  obtain ⟨h1,h2⟩ := Finset.mem_product.mp hp
  have hb : ⌈2*U⌉₊ ≤ ⌈16*U⌉₊ := Nat.ceil_mono <| by linarith
  exact Finset.mem_product.mpr
    ⟨mem_idealsUpTo.mpr ⟨mem_idealsUpTo.mp h1 |>.1,mem_idealsUpTo.mp h1 |>.2.trans hb⟩,
     mem_idealsUpTo.mpr ⟨mem_idealsUpTo.mp h2 |>.1,mem_idealsUpTo.mp h2 |>.2.trans hb⟩⟩

end

lemma annular_covered (U D : ℝ) (hD : 0<D) (hDU : D≤8*U)
    (W : ℝ→ℂ) (hW : ∀ x : ℝ, 2≤x → W x=0)
    (J : HeckeIdeal) (hJ : J≠0) (hw : W (𝒩 J/D)≠0) :
    J∈fourierSet U := by
  apply mem_idealsUpTo.mpr
  refine ⟨Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hJ,?_⟩
  have hn : 𝒩 J≤16*U := by
    have hh := div_lt_iff₀ hD |>.mp <| lt_of_not_ge fun hn => hw <| hW _ hn
    linarith
  exact_mod_cast hn.trans <| Nat.le_ceil <| 16*U

lemma inverse_annular_covered (U D Dstar : ℝ) (hD : 0<D) (hDU : D≤8*U)
    (V W : ℝ→ℂ) (hW : ∀ x : ℝ, 2≤x → W x=0)
    (J : HeckeIdeal) (hJ : J≠0) (hw : inverseProfile V W Dstar D (𝒩 J/D)≠0) :
    J∈fourierSet U := by
  apply annular_covered U D hD hDU W hW J hJ
  exact mul_ne_zero_iff.mp hw |>.2

lemma scales_le_eight_terminal (U : ℝ) (j k : ℕ)
    (hprod : (2 : ℝ)^j*(2 : ℝ)^k<8*U) :
    (2 : ℝ)^j≤8*U ∧ (2 : ℝ)^k≤8*U := by
  constructor
  · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ <| by norm_num) |>.trans hprod.le
  · exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ <| by norm_num) |>.trans hprod.le

theorem dyadicBlock_eq_fourier_rectangle (χ : Character) (V T : ℝ→ℂ)
    (D Y U : ℝ) (hU : 0<U) (hT : ∀ x : ℝ, 2≤x → T x=0)
    (s : ℂ) (j k : ℕ) :
    dyadicBlock χ V T D Y U s j k =
      ∑ J∈fourierSet U, ∑ K∈fourierSet U,
        pairCoefficient χ V T D Y U s (J,K)*
          DyadicTransfer.annularCutoff V (𝒩 J/(2 : ℝ)^j)*
          DyadicTransfer.annularCutoff V (𝒩 K/(2 : ℝ)^k) := by
  unfold dyadicBlock
  exact Eq.trans (by
      apply Finset.sum_subset <| pairSet_subset_fourier U hU.le
      intro p hp hn
      rw [pairCoefficient_support χ V T D Y U hU hT s p hn, zero_mul, zero_mul])
    <| Finset.sum_product _ _ _

end OAI.SevenEighths.HeckeDetectorDyadicBridge
