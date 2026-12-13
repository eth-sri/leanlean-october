module

public import OAI.NumberTheory.DirichletL.Moments.ExceptionalPair
public import OAI.NumberTheory.DirichletL.Moments.Height

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentHeckeVolume
open scoped Classical SchwartzMap
open HeckeFamily CompletedGauss ConcreteTraceCRT EisensteinSchwartzPoisson CanonicalQuadraticSieve
open QuadraticInitialBound IdealMobiusDivisorSum UniqueFactorizationMonoid CenteredMomentMask
open PrimaryIdealUnitReindex (GoodIdeal)
open CubicEisenstein (PrimaryLower primaryLowerIdealEquiv)

section
variable (ψ : Character)

def primaryCoefficient : EisIdeal →* ℂ where
  toFun I := if primaryGenerator I=0 then 0 else idealCoeff ψ I
  map_one' := by simp only [primaryGenerator_one,one_ne_zero,ite_false,map_one]
  map_mul' := by
    intro I J
    simp only [primaryGenerator_mul,map_mul]
    by_cases hI : primaryGenerator I=0 <;> by_cases hJ : primaryGenerator J=0 <;>
      simp only [hI,hJ,mul_eq_zero,or_false,ite_true,ite_false,zero_mul,mul_zero]

theorem primaryCoefficient_good (I : EisIdeal) (hI : primaryGenerator I ≠ 0) :
    primaryCoefficient ψ I = elementCoeff ψ (primaryGenerator I) := by
  change (if primaryGenerator I=0 then 0 else idealCoeff ψ I)=_
  rw [ite_eq_right hI]
  conv_lhs => rw [← primaryGenerator_spec I hI |>.1,idealCoeff_span ψ hI]

theorem primaryCoefficient_norm (I : EisIdeal) : ‖primaryCoefficient ψ I‖ ≤ 1 := by
  change ‖if primaryGenerator I=0 then 0 else idealCoeff ψ I‖ ≤ 1
  split_ifs
  · simp
  · exact idealCoeff_norm_le_one ψ I

end

section
variable (c : Eis)

def periodicValue (ψ : Character) (r : Eis ⧸ ⟮c⟯) : ℂ :=
  if (3:Eis) ∣ Quotient.out r-1 then elementCoeff ψ <| Quotient.out r else 0

theorem periodicValue_mk (h3 : (3:Eis) ∣ c) (ψ : Character)
    (hmod : (⟮c⟯ : EisIdeal) ≤ ψ.modulus) (x : Eis) :
    periodicValue c ψ (Ideal.Quotient.mk ⟮c⟯ x) =
      if (3:Eis) ∣ x-1 then elementCoeff ψ x else 0 := by
  have hc : c ∣ Quotient.out (Ideal.Quotient.mk ⟮c⟯ x)-x :=
    Ideal.mem_span_singleton.mp <| Ideal.Quotient.eq.mp <| Ideal.Quotient.mk_out <| Ideal.Quotient.mk _ x
  have hd := h3.trans hc
  have hprimary : (3:Eis) ∣ Quotient.out (Ideal.Quotient.mk ⟮c⟯ x)-1 ↔ (3:Eis) ∣ x-1 := by
    constructor
    · intro h; convert dvd_sub h hd using 1 ; ring
    · intro h; convert dvd_add hd h using 1 ; ring
  simp only [periodicValue,hprimary,elementCoeff,Ideal.Quotient.eq.mpr <| hmod <| Ideal.mem_span_singleton.mpr hc]

theorem periodicValue_norm (ψ : Character) (r : Eis ⧸ ⟮c⟯) :
    ‖periodicValue c ψ r‖ ≤ 1 := by
  let := Ring.HasFiniteQuotients.finiteQuotient ψ.modulus_ne_bot
  let : Fintype <| Eis ⧸ ψ.modulus := Fintype.ofFinite _
  unfold periodicValue
  split_ifs
  · exact norm_finite_character_le_one ψ.residue _
  simp

theorem lattice_eq_ideal_sum (h3 : (3:Eis) ∣ c) (ψ : Character)
    (hmod : (⟮c⟯ : EisIdeal) ≤ ψ.modulus) (W : ℝ → ℂ) (X : ℝ) :
    (∑' z : Eis, periodicValue c ψ (Ideal.Quotient.mk ⟮c⟯ z)*W (‖eisEmbedding z‖^2/X)) =
      ∑' I : EisIdeal, primaryCoefficient ψ I*W (𝒩 I/X) := by
  let f := fun z => elementCoeff ψ z*W (‖eisEmbedding z‖^2/X)
  have hleft : (∑' z : Eis, periodicValue c ψ (Ideal.Quotient.mk ⟮c⟯ z)*W (‖eisEmbedding z‖^2/X)) =
      ∑' z : PrimaryLower, f z.val := Eq.trans (by
        apply tsum_congr
        intro z
        rw [periodicValue_mk c h3 ψ hmod z]
        simp only [Set.indicator_apply,Set.mem_ofPred_eq,f]
        simp)
      (tsum_subtype {z : Eis | (3:Eis) ∣ z-1} f).symm
  have hideal : (∑' I : GoodIdeal, primaryCoefficient ψ I.val*W (𝒩 I.val/X)) =
      ∑' I : EisIdeal, primaryCoefficient ψ I*W (𝒩 I/X) := by
    apply tsum_subtype_eq_of_support_subset (s := {I : EisIdeal | primaryGenerator I ≠ 0})
      (f := fun I : EisIdeal => primaryCoefficient ψ I*W (𝒩 I/X))
    intro I hI
    change primaryGenerator I ≠ 0
    intro hz
    apply hI
    simp only [primaryCoefficient,MonoidHom.coe_mk,OneHom.coe_mk,hz,ite_true,zero_mul]
  rw [hleft,← hideal,← primaryLowerIdealEquiv.symm.tsum_eq]
  apply tsum_congr
  intro I
  change elementCoeff ψ (primaryGenerator I.val)*W (‖eisEmbedding <| primaryGenerator I.val‖^2/X)=_
  rw [primaryGenerator_norm_sq I.val I.property,primaryCoefficient_good ψ I.val I.property]

variable (hc : c ≠ 0) (h3 : (3:Eis) ∣ c) (ψ : Character)
  (hmod : (⟮c⟯ : EisIdeal) ≤ ψ.modulus) (R : EisIdeal) (hR : R ≠ 0) (W : 𝒮ℂ)
include h3 hmod

theorem fixed_period_volume (X : ℝ) (hX : 0 < X) :
    letI : Finite <| Eis ⧸ ⟮c⟯ := finite_quotient_span hc
    letI : Fintype <| Eis ⧸ ⟮c⟯ := Fintype.ofFinite _
    ‖(∑' I : EisIdeal, primaryCoefficient ψ I*W (𝒩 I/X)) -
      (X/‖eisEmbedding c‖^2:ℝ) • ((∑ r : Eis ⧸ ⟮c⟯, periodicValue c ψ r)*paperRadialFourier W 0)‖ ≤
      (Fintype.card <| Eis ⧸ ⟮c⟯:ℝ)*pvControl W := by
  let := finite_quotient_span hc
  let : Fintype <| Eis ⧸ ⟮c⟯ := Fintype.ofFinite _
  rw [← lattice_eq_ideal_sum c h3 ψ hmod W X]
  exact CenteredMomentLattice.periodic_lattice_volume_error W X hX c hc (periodicValue c ψ) |>.trans <| mul_le_mul_of_nonneg_right (le_of_le_of_eq (Finset.sum_le_sum fun r hr => periodicValue_norm c ψ r) <| by simp) <| pvControl_nonneg W

include hR in
theorem masked_hecke_volume (b X : ℝ) (hX : 0 < X)
    (hs : Function.support (W : ℝ → ℂ) ⊆ Set.Iic b) :
    letI : Finite <| Eis ⧸ ⟮c⟯ := finite_quotient_span hc
    letI : Fintype <| Eis ⧸ ⟮c⟯ := Fintype.ofFinite _
    let Ψ := primaryCoefficient ψ
    let v := (1 / (‖eisEmbedding c‖ ^ 2 : ℂ)) *
      ((∑ r : Eis ⧸ ⟮c⟯, periodicValue c ψ r) * paperRadialFourier W 0)
    ‖(∑' I : EisIdeal, (if IsCoprime I R then (1 : ℂ) else 0) *
        (Ψ I * W (𝒩 I / X))) -
      (X : ℂ) * (∑ D ∈ idealDivisors R, (moebius D : ℂ) * Ψ D / (Ideal.absNorm D : ℂ)) * v‖ ≤
      ((idealDivisors R).card : ℝ) *
        ((Fintype.card <| Eis ⧸ ⟮c⟯ : ℝ) * pvControl W) := by
  classical
  let := finite_quotient_span hc
  let : Fintype <| Eis ⧸ ⟮c⟯ := Fintype.ofFinite _
  let Ψ := primaryCoefficient ψ
  let v := (1 / (‖eisEmbedding c‖ ^ 2 : ℂ)) *
    ((∑ r : Eis ⧸ ⟮c⟯, periodicValue c ψ r) * paperRadialFourier W 0)
  let B := (Fintype.card <| Eis ⧸ ⟮c⟯ : ℝ) * pvControl W
  let L := fun Y => ∑' I : EisIdeal, Ψ I * W (𝒩 I / Y)
  have hnD (D : EisIdeal) (hD : D ∈ idealDivisors R) : 0 < 𝒩 D := by
    exact_mod_cast Nat.pos_of_ne_zero fun hz => (ne_zero_of_dvd_ne_zero hR <| (mem_idealDivisors hR).mp hD) <| Ideal.absNorm_eq_zero_iff.mp hz
  have hsingle (D : EisIdeal) (hD : D ∈ idealDivisors R) :
      ‖L (X / Ideal.absNorm D) - ((X / Ideal.absNorm D : ℝ) : ℂ) * v‖ ≤ B := by
    convert (fixed_period_volume c hc h3 ψ hmod W
      (X / Ideal.absNorm D) <| div_pos hX <| hnD D hD) using 1
    congr 1
    dsimp only [v]
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
    ring
  have hcoef (D : EisIdeal) : ‖(moebius D : ℂ) * Ψ D‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul (norm_ideal_moebius_le_one D)
      (primaryCoefficient_norm ψ D) (norm_nonneg _) zero_le_one).trans_eq <| one_mul 1
  have heq :
      (∑' I : EisIdeal, (if IsCoprime I R then (1 : ℂ) else 0) *
        (Ψ I * W (𝒩 I / X))) -
        (X : ℂ) * (∑ D ∈ idealDivisors R, (moebius D : ℂ) * Ψ D / (Ideal.absNorm D : ℂ)) * v =
      ∑ D ∈ idealDivisors R, ((moebius D : ℂ) * Ψ D) *
        (L (X / Ideal.absNorm D) - ((X / Ideal.absNorm D : ℝ) : ℂ) * v) := by
    rw [masked_plain_ideal_sum R hR Ψ W b X hX hs]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro D _
    simp only [L, Complex.ofReal_div, Complex.ofReal_natCast]
    ring
  change ‖_ - (X : ℂ) * _ * v‖ ≤ ((idealDivisors R).card : ℝ) * B
  rw [heq]
  calc
    _ ≤ ∑ _D ∈ idealDivisors R, B :=
      le_trans (norm_sum_le _ _) <| by
      apply Finset.sum_le_sum
      intro D hD
      rw [norm_mul]
      exact (mul_le_mul (hcoef D) (hsingle D hD) (norm_nonneg _) zero_le_one).trans_eq <| one_mul B
    _ = _ := by simp

end

section
variable (Q : EisIdeal)

def fixedPeriod : Eis := 3*ConcretePrimeRowBridge.idealGenerator Q

theorem fixedPeriod_ne_zero (hQ : Q ≠ 0) : fixedPeriod Q ≠ 0 :=
  mul_ne_zero (by norm_num) <| ConcretePrimeRowBridge.idealGenerator_ne_zero Q hQ

theorem fixedPeriod_three : (3:Eis) ∣ fixedPeriod Q := dvd_mul_right _ _

theorem span_fixedPeriod_le : (⟮fixedPeriod Q⟯ : EisIdeal) ≤ Q := by
  conv_rhs => rw [← ConcretePrimeRowBridge.span_idealGenerator Q]
  exact Ideal.span_singleton_le_span_singleton.mpr <| dvd_mul_left _ _

end

theorem inducedBy_of_elementCoeff_eq (χ χ' ψ : Character)
    (heq : ∀ n, elementCoeff χ' n=elementCoeff χ n)
    (hind : CenteredExceptionalProfile.InducedBy χ ψ) :
    CenteredExceptionalProfile.InducedBy χ' ψ := by
  have hideal (I : EisIdeal) : idealCoeff χ' I=idealCoeff χ I := by
    by_cases hI : I=0
    · simp only [hI,map_zero]
    · conv_lhs => rw [← ConcretePrimeRowBridge.span_idealGenerator I,
        idealCoeff_span χ' <| ConcretePrimeRowBridge.idealGenerator_ne_zero I hI,heq]
      rw [← idealCoeff_span χ <| ConcretePrimeRowBridge.idealGenerator_ne_zero I hI,
        ConcretePrimeRowBridge.span_idealGenerator]
  intro I
  by_cases hI : I=0
  · simp only [hI,map_zero,ite_self]
  by_cases hc : IsCoprime I χ'.modulus
  · have hn := CenteredMomentExceptionalPair.idealCoeff_ne_zero_iff χ' I |>.mpr ⟨hI,hc⟩
    rw [hideal I] at hn
    rw [ite_eq_left hc,hideal I,hind I,ite_eq_left ((CenteredMomentExceptionalPair.idealCoeff_ne_zero_iff χ I).mp hn |>.2)]
  · rw [ite_eq_right hc,show idealCoeff χ' I=0 by
        by_contra hn
        exact hc (CenteredMomentExceptionalPair.idealCoeff_ne_zero_iff χ' I |>.mp hn).2]

theorem fixedInducingRow_controlled (η : Character) (Q : EisIdeal) (m A₀ z : Eis)
    (hm : m ≠ 0) (hA : A₀ ≠ 0) (hz : z ≠ 0)
    (hmLam : ConcretePrimeRowBridge.goodLambda ∣ m) (hm2 : (2:Eis) ∣ m)
    (hex : CenteredExceptionalProfile.FixedInducingRow η Q m A₀ z) :
    ∃ χ ψ : Character,
      χ.modulus.absNorm ≤ HeckeRowClosure.rowConductorBound η m 1 (A₀*z) ∧
      FiniteFourier.IsPrimitiveOnIdeals ψ.residue ∧
      CenteredExceptionalProfile.InducedBy χ ψ ∧ Q ≤ ψ.modulus ∧
      ∀ n, elementCoeff χ n=CanonicalRowCompletion.rowTwist
        (HeckeRowClosure.elementHom η) m 1 (A₀*z) n := by
  obtain ⟨χ₀,ψ,hprim,hind,hQ,hrow₀⟩ := hex
  obtain ⟨χ,hbound,hrow⟩ := HeckeRowClosure.exists_row_character_with_conductor
    η m 1 (A₀*z) hm one_ne_zero (mul_ne_zero hA hz) hmLam hm2
  refine ⟨χ,ψ,hbound,hprim,?_,hQ,hrow⟩
  exact inducedBy_of_elementCoeff_eq χ₀ χ ψ (fun n => hrow n |>.trans (hrow₀ n).symm) hind

theorem induced_primaryCoefficient (χ ψ : Character)
    (hind : CenteredExceptionalProfile.InducedBy χ ψ) (I : EisIdeal) :
    primaryCoefficient χ I =
      (if IsCoprime I χ.modulus then (1:ℂ) else 0)*primaryCoefficient ψ I := by
  change (if primaryGenerator I=0 then 0 else idealCoeff χ I)=
    (if IsCoprime I χ.modulus then (1:ℂ) else 0)*(if primaryGenerator I=0 then 0 else idealCoeff ψ I)
  rw [hind I]
  simp

theorem primaryCoefficient_actual_row (η χ : Character) (m A₀ z : Eis)
    (hmLam : ConcretePrimeRowBridge.goodLambda ∣ m) (hm2 : (2:Eis) ∣ m)
    (hrow : ∀ n, elementCoeff χ n=CanonicalRowCompletion.rowTwist
      (HeckeRowClosure.elementHom η) m 1 (A₀*z) n) (I : EisIdeal) :
    primaryCoefficient χ I=idealCoeff χ I := by
  change (if primaryGenerator I=0 then 0 else idealCoeff χ I)=_
  by_cases hI : I=0
  · simp only [hI,primaryGenerator_zero,map_zero,ite_self]
  by_cases hg : primaryGenerator I=0
  · rw [ite_eq_left hg]
    let n := ConcretePrimeRowBridge.idealGenerator I
    have hn := ConcretePrimeRowBridge.idealGenerator_ne_zero I hI
    have hs := ConcretePrimeRowBridge.span_idealGenerator I
    have hbad : ¬Supported ⟮n⟯ := by
      intro h
      exact (PrimaryIdealUnitReindex.primaryGenerator_span_ne_zero_iff n |>.mpr (CanonicalQuadraticSieve.supported_span_iff n |>.mp h).1) <| hs ▸ hg
    rw [← hs,idealCoeff_span χ hn,hrow,
      CanonicalRowCompletion.rowTwist_zero_of_not_supported _ _ _ _ _ hmLam hm2 hbad]
  · rw [ite_eq_right hg]

def density (c : Eis) (hc : c ≠ 0) (ψ : Character) (R : EisIdeal) : ℂ :=
  letI := finite_quotient_span hc
  letI : Fintype <| Eis ⧸ ⟮c⟯ := Fintype.ofFinite _
  (∑ D ∈ idealDivisors R, (moebius D:ℂ)*primaryCoefficient ψ D/(Ideal.absNorm D:ℂ)) *
    (1/(‖eisEmbedding c‖^2:ℂ))*(∑ r : Eis ⧸ ⟮c⟯, periodicValue c ψ r)

theorem actual_induced_volume (η χ ψ : Character) (Q : EisIdeal) (hQ : Q ≠ 0)
    (hQψ : Q ≤ ψ.modulus) (hind : CenteredExceptionalProfile.InducedBy χ ψ)
    (m A₀ z : Eis) (hmLam : ConcretePrimeRowBridge.goodLambda ∣ m) (hm2 : (2:Eis) ∣ m)
    (hrow : ∀ n, elementCoeff χ n=CanonicalRowCompletion.rowTwist
      (HeckeRowClosure.elementHom η) m 1 (A₀*z) n)
    (W : 𝒮ℂ) (b X : ℝ) (hX : 0 < X)
    (hs : Function.support (W:ℝ→ℂ) ⊆ Set.Iic b) :
    ‖(∑' I : EisIdeal, idealCoeff χ I*W (𝒩 I/X)) -
      (X:ℂ)*(density (fixedPeriod Q) (fixedPeriod_ne_zero Q hQ) ψ χ.modulus*paperRadialFourier W 0)‖ ≤
      (idealDivisors χ.modulus |>.card:ℝ)*(Nat.card <| Eis ⧸ ⟮fixedPeriod Q⟯:ℝ)*pvControl W := by
  let := finite_quotient_span <| fixedPeriod_ne_zero Q hQ
  let : Fintype <| Eis ⧸ ⟮fixedPeriod Q⟯ := Fintype.ofFinite _
  have h := masked_hecke_volume (fixedPeriod Q) (fixedPeriod_ne_zero Q hQ)
    (fixedPeriod_three Q) ψ (span_fixedPeriod_le Q |>.trans hQψ)
    χ.modulus χ.modulus_ne_bot W b X hX hs
  have he (I : EisIdeal) :
      (if IsCoprime I χ.modulus then (1:ℂ) else 0)*primaryCoefficient ψ I=idealCoeff χ I := by
    rw [← induced_primaryCoefficient χ ψ hind I,primaryCoefficient_actual_row η χ m A₀ z hmLam hm2 hrow I]
  simp_rw [show ∀ I : EisIdeal, (if IsCoprime I χ.modulus then (1:ℂ) else 0)*
      (primaryCoefficient ψ I*W (𝒩 I/X)) =
        idealCoeff χ I*W (𝒩 I/X) by intro I; rw [← mul_assoc,he]] at h
  convert h using 1
  · congr 1
    unfold density
    ring
  · rw [Nat.card_eq_fintype_card]
    ring

end OAI.SevenEighths.CenteredMomentHeckeVolume

namespace OAI.SevenEighths.CenteredMomentHeckeCancellation
open scoped Classical SchwartzMap
open HeckeFamily CenteredMomentHeckeVolume IdealMobiusDivisorSum QuadraticInitialBound

def idealSum (χ : Character) (W : ℝ → ℂ) (X : ℝ) : ℂ :=
  ∑' I : EisIdeal, idealCoeff χ I*W (𝒩 I/X)

variable (Q : EisIdeal) (χ : Character) (W : 𝒮ℂ)

def volumeControl : ℝ :=
  (idealDivisors χ.modulus |>.card:ℝ)*(Nat.card <| Eis ⧸ ⟮fixedPeriod Q⟯:ℝ)*pvControl W

lemma volumeControl_nonneg : 0 ≤ volumeControl Q χ W :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) <| Nat.cast_nonneg _) <| pvControl_nonneg W

end OAI.SevenEighths.CenteredMomentHeckeCancellation

namespace OAI.SevenEighths.CenteredMomentHeckeTwist
open scoped Classical ContDiff
open HeckeFamily CenteredMomentHeckeVolume CenteredMomentHeckeCancellation CenteredMomentLattice
open CenteredMomentCounting CenteredMomentTwist EisensteinSchwartzPoisson

section
variable (χ : Character) (W : ℝ → ℂ)

def twistedIdealSum (t X : ℝ) : ℂ :=
  ∑' I : EisIdeal, idealCoeff χ I*(Ideal.absNorm I:ℂ)^(Complex.I*t)*W (𝒩 I/X)

theorem idealSum_absolute (b M X : ℝ)
    (hb : 0 ≤ b) (hM : 0 ≤ M) (hX : 0 < X)
    (hW : ∀ y, ‖W y‖ ≤ M) (hs : Function.support W ⊆ Set.Iic b) :
    ‖idealSum χ W X‖ ≤ 128*b*M*X := by
  have h := norm_tsum_ideal_ball (fun I => idealCoeff χ I*W (𝒩 I/X))
    (b*X) M (mul_nonneg hb hX.le) hM (by change idealCoeff χ (0:EisIdeal)*_ = 0; rw [map_zero,zero_mul])
    (by intro I; rw [norm_mul]; exact mul_le_mul (idealCoeff_norm_le_one χ I) (hW _) (norm_nonneg _) zero_le_one |>.trans_eq <| one_mul M)
    <| by intro I hI; apply div_le_iff₀ hX |>.mp; apply hs; intro hz; exact hI <| by rw [hz,mul_zero]
  change ‖idealSum χ W X‖ ≤ _ at h
  convert h using 1 ; ring

theorem twistedIdealSum_scale (a b : ℝ) (ha : 0 < a)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W)
    (t X : ℝ) (hX : 0 < X) :
    twistedIdealSum χ W t X = (X : ℂ) ^ (Complex.I * t) *
      idealSum χ (normPowerProfile W a b ha hs hW t) X := by
  unfold twistedIdealSum idealSum
  rw [← tsum_mul_left]
  apply tsum_congr
  intro I
  rw [normPowerProfile_apply]
  have hphase : (Ideal.absNorm I : ℂ) ^ (Complex.I * t) =
      (X : ℂ) ^ (Complex.I * t) *
        ((𝒩 I / X : ℝ) : ℂ) ^ (Complex.I * t) := by
    have h := Complex.mul_cpow_ofReal_nonneg hX.le
      (div_nonneg (Nat.cast_nonneg <| Ideal.absNorm I) hX.le) <| Complex.I * t
    rw [← Complex.ofReal_mul, show X * (𝒩 I / X) = 𝒩 I by field_simp, Complex.ofReal_natCast] at h
    exact h
  rw [hphase]
  ring

end

theorem twistedIdealSum_volume (η χ ψ : Character) (Q : EisIdeal) (hQ : Q ≠ 0)
    (hQψ : Q ≤ ψ.modulus) (hind : CenteredExceptionalProfile.InducedBy χ ψ)
    (m A₀ z : Eis) (hmLam : ConcretePrimeRowBridge.goodLambda ∣ m) (hm2 : (2:Eis) ∣ m)
    (hrow : ∀ n, elementCoeff χ n=CanonicalRowCompletion.rowTwist
      (HeckeRowClosure.elementHom η) m 1 (A₀*z) n) (W : ℝ → ℂ) (a b : ℝ) (ha : 0 < a)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W)
    (t X : ℝ) (hX : 0 < X) :
    ‖twistedIdealSum χ W t X -
      (X : ℂ) ^ (1 + Complex.I * t) * density (fixedPeriod Q) (fixedPeriod_ne_zero Q hQ) ψ χ.modulus *
        paperRadialFourier (normPowerProfile W a b ha hs hW t) 0‖ ≤
      volumeControl Q χ (normPowerProfile W a b ha hs hW t) := by
  rw [twistedIdealSum_scale χ W a b ha hs hW t X hX]
  have hmain : (X : ℂ) ^ (1 + Complex.I * t) * density (fixedPeriod Q) (fixedPeriod_ne_zero Q hQ) ψ χ.modulus *
      paperRadialFourier (normPowerProfile W a b ha hs hW t) 0 =
    (X : ℂ) ^ (Complex.I * t) * ((X : ℂ) *
      (density (fixedPeriod Q) (fixedPeriod_ne_zero Q hQ) ψ χ.modulus * paperRadialFourier (normPowerProfile W a b ha hs hW t) 0)) := by
    rw [Complex.cpow_add _ _ <| Complex.ofReal_ne_zero.mpr hX.ne', Complex.cpow_one]
    ring
  rw [hmain, ← mul_sub, norm_mul, norm_real_imaginary_power X t hX, one_mul]
  exact actual_induced_volume η χ ψ Q hQ hQψ hind m A₀ z hmLam hm2 hrow _ b X hX
    <| normPowerProfile_support W a b ha hs hW t |>.trans fun _ hx => hs hx |>.2

theorem twistedIdealSum_absolute (χ : Character) (W : ℝ → ℂ) (a b M : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W)
    (hbound : ∀ y, ‖W y‖ ≤ M) (t X : ℝ) (hX : 0 < X) :
    ‖twistedIdealSum χ W t X‖ ≤ 128 * b * M * X := by
  rw [twistedIdealSum_scale χ W a b ha hs hW t X hX,
    norm_mul, norm_real_imaginary_power X t hX, one_mul]
  exact idealSum_absolute χ _ b M X hb hM hX
    (fun y => normPowerProfile_norm W a b ha hs hW t y |>.trans_le <| hbound y)
    <| normPowerProfile_support W a b ha hs hW t |>.trans fun _ hx => hs hx |>.2

variable (η χ ψ : Character) (Q : EisIdeal) (hQ : Q ≠ 0) (hQψ : Q ≤ ψ.modulus)
  (hind : CenteredExceptionalProfile.InducedBy χ ψ) (m A₀ z : Eis)
  (hmLam : ConcretePrimeRowBridge.goodLambda ∣ m) (hm2 : (2:Eis) ∣ m)
  (hrow : ∀ n, elementCoeff χ n=CanonicalRowCompletion.rowTwist
    (HeckeRowClosure.elementHom η) m 1 (A₀*z) n)
include hQ hQψ hind hmLam hm2 hrow

theorem twisted_actual_volumeCoefficient_norm_le (W : ℝ → ℂ) (a b M : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W)
    (hbound : ∀ y, ‖W y‖ ≤ M) (t : ℝ) :
    ‖density (fixedPeriod Q) (fixedPeriod_ne_zero Q hQ) ψ χ.modulus * paperRadialFourier (normPowerProfile W a b ha hs hW t) 0‖ ≤
      128 * b * M := by
  let V := normPowerProfile W a b ha hs hW t
  have hV :=
    normPowerProfile_support W a b ha hs hW t |>.trans fun _ hx => hs hx |>.2
  exact norm_linear_coefficient_le (idealSum χ V)
    _ (128 * b * M) (volumeControl Q χ V) (volumeControl_nonneg Q χ V)
    (fun X hX => actual_induced_volume η χ ψ Q hQ hQψ hind m A₀ z hmLam hm2 hrow V b X hX hV)
    fun X hX => idealSum_absolute χ V b M X hb hM hX
      (fun y => normPowerProfile_norm W a b ha hs hW t y |>.trans_le <| hbound y) hV

theorem actual_twisted_rectangle_saving (W₁ W₂ : ℝ → ℂ) (a₁ b₁ a₂ b₂ M₁ M₂ : ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hs₁ : Function.support W₁ ⊆ Set.Icc a₁ b₁)
    (hs₂ : Function.support W₂ ⊆ Set.Icc a₂ b₂)
    (hW₁ : ContDiff ℝ ∞ W₁) (hW₂ : ContDiff ℝ ∞ W₂)
    (hbound₁ : ∀ y, ‖W₁ y‖ ≤ M₁) (hbound₂ : ∀ y, ‖W₂ y‖ ≤ M₂)
    (t X₁ X₂ Y₁ Y₂ T L : ℝ) (hL : 0 < L)
    (hX₁ : L ≤ X₁) (hX₂ : L ≤ X₂) (hY₁ : L ≤ Y₁) (hY₂ : L ≤ Y₂)
    (hprodX : X₁ * X₂ = T) (hprodY : Y₁ * Y₂ = T) :
    let E := volumeControl Q χ (normPowerProfile W₁ a₁ b₁ ha₁ hs₁ hW₁ t) +
      volumeControl Q χ (normPowerProfile W₂ a₂ b₂ ha₂ hs₂ hW₂ t)
    ‖twistedIdealSum χ W₁ t X₁ * twistedIdealSum χ W₂ t X₂ -
      twistedIdealSum χ W₁ t Y₁ * twistedIdealSum χ W₂ t Y₂‖ ≤
      4 * E * (128 * (b₁ * M₁ + b₂ * M₂)) * (T / L) := by
  let V₁ := normPowerProfile W₁ a₁ b₁ ha₁ hs₁ hW₁ t
  let V₂ := normPowerProfile W₂ a₂ b₂ ha₂ hs₂ hW₂ t
  let E := volumeControl Q χ V₁ + volumeControl Q χ V₂
  let C := 128 * (b₁ * M₁ + b₂ * M₂)
  let v₁ := density (fixedPeriod Q) (fixedPeriod_ne_zero Q hQ) ψ χ.modulus * paperRadialFourier V₁ 0
  let v₂ := density (fixedPeriod Q) (fixedPeriod_ne_zero Q hQ) ψ χ.modulus * paperRadialFourier V₂ 0
  let m₁ := fun X : ℝ => (X : ℂ) ^ (1 + Complex.I * t) * v₁
  let m₂ := fun X : ℝ => (X : ℂ) ^ (1 + Complex.I * t) * v₂
  have hE₁ := volumeControl_nonneg Q χ V₁
  have hE₂ := volumeControl_nonneg Q χ V₂
  have hE := add_nonneg hE₁ hE₂
  have hC : 0 ≤ C := mul_nonneg (by norm_num) <| add_nonneg (mul_nonneg hb₁ hM₁) <| mul_nonneg hb₂ hM₂
  have hC₁ : 128 * b₁ * M₁ ≤ C := by dsimp only [C]; nlinarith [mul_nonneg hb₂ hM₂]
  have hC₂ : 128 * b₂ * M₂ ≤ C := by dsimp only [C]; nlinarith [mul_nonneg hb₁ hM₁]
  have he₁ (X : ℝ) (hX : L ≤ X) : ‖twistedIdealSum χ W₁ t X - m₁ X‖ ≤ E := by
    have h := twistedIdealSum_volume η χ ψ Q hQ hQψ hind m A₀ z hmLam hm2 hrow W₁ a₁ b₁ ha₁ hs₁ hW₁ t X
      <| lt_of_lt_of_le hL hX
    change ‖_ - _ * v₁‖ ≤ E
    simpa only [v₁, mul_assoc] using h.trans <| le_add_of_nonneg_right hE₂
  have he₂ (X : ℝ) (hX : L ≤ X) : ‖twistedIdealSum χ W₂ t X - m₂ X‖ ≤ E := by
    have h := twistedIdealSum_volume η χ ψ Q hQ hQψ hind m A₀ z hmLam hm2 hrow W₂ a₂ b₂ ha₂ hs₂ hW₂ t X
      <| lt_of_lt_of_le hL hX
    change ‖_ - _ * v₂‖ ≤ E
    simpa only [v₂, mul_assoc] using h.trans <| le_add_of_nonneg_left hE₁
  have hmain₁ (X : ℝ) (hX : L ≤ X) : ‖m₁ X‖ ≤ C * X := by
    have hv := twisted_actual_volumeCoefficient_norm_le η χ ψ Q hQ hQψ hind m A₀ z hmLam hm2 hrow W₁ a₁ b₁ M₁
      ha₁ hb₁ hM₁ hs₁ hW₁ hbound₁ t |>.trans hC₁
    dsimp only [m₁]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos <| lt_of_lt_of_le hL hX]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.ofReal_im, mul_zero, sub_self, add_zero, Real.rpow_one]
    nlinarith [mul_le_mul_of_nonneg_left hv (le_trans hL.le hX)]
  have habs₂ (X : ℝ) (hX : L ≤ X) :=
    twistedIdealSum_absolute χ W₂ a₂ b₂ M₂ ha₂ hb₂ hM₂ hs₂ hW₂ hbound₂ t X
      (lt_of_lt_of_le hL hX) |>.trans <| mul_le_mul_of_nonneg_right hC₂ <| le_trans hL.le hX
  exact CenteredMoment.centered_saving_of_approx _ _ _ _ _ _ _ _
    X₁ X₂ Y₁ Y₂ T L C E (by
      have hpow := CenteredMoment.volume_products_eq
        (1 : ℂ) v₁ v₂ t X₁ X₂ Y₁ Y₂ (le_trans hL.le hX₁) (le_trans hL.le hX₂)
        (le_trans hL.le hY₁) (le_trans hL.le hY₂) <| hprodX.trans hprodY.symm
      simpa only [CenteredMoment.volumeTerm, one_mul, m₁, m₂] using hpow) hC hE (he₁ X₁ hX₁) (he₂ X₂ hX₂)
    (he₁ Y₁ hY₁) (he₂ Y₂ hY₂) (habs₂ X₂ hX₂) (hmain₁ X₁ hX₁)
    (habs₂ Y₂ hY₂) (hmain₁ Y₁ hY₁) hL hX₁ hX₂ hY₁ hY₂ hprodX hprodY

end OAI.SevenEighths.CenteredMomentHeckeTwist

namespace OAI.SevenEighths.CenteredMomentHeckeHeight
open scoped Classical ContDiff
open HeckeFamily CenteredMomentHeckeTwist

def rowTwistedSum (η : Character) (m A₀ z : Eis) (W : ℝ → ℂ) (t X : ℝ) : ℂ :=
  ∑' I : EisIdeal, idealCoeff η I*CanonicalRowCompletion.idealRowHom (m^6*(A₀*z)) I*
    (Ideal.absNorm I:ℂ)^(Complex.I*t)*W (𝒩 I/X)

theorem rowTwistedSum_eq (η χ : Character) (m A₀ z : Eis)
    (hrow : ∀ n, elementCoeff χ n=CanonicalRowCompletion.rowTwist
      (HeckeRowClosure.elementHom η) m 1 (A₀*z) n)
    (W : ℝ → ℂ) (t X : ℝ) :
    rowTwistedSum η m A₀ z W t X=twistedIdealSum χ W t X := by
  apply tsum_congr
  intro I
  have he := HeckeRowClosure.idealCoeff_eq_row η χ m 1 (A₀*z) hrow I
  simp only [one_pow,mul_one] at he
  rw [he]

end OAI.SevenEighths.CenteredMomentHeckeHeight
