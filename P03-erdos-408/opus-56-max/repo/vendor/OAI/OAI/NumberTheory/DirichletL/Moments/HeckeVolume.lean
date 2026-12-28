module

public import OAI.NumberTheory.DirichletL.Moments.MaskedVolume
public import OAI.NumberTheory.DirichletL.CenteredExceptionalProfile
public import OAI.NumberTheory.DirichletL.Hecke.Euler
public import OAI.NumberTheory.DirichletL.Moments.ExceptionalPair

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentHeckeVolume

open HeckeFamily CompletedGauss ConcreteTraceCRT EisensteinSchwartzPoisson CanonicalQuadraticSieve QuadraticInitialBound IdealMobiusDivisorSum UniqueFactorizationMonoid CenteredMomentMask

open PrimaryIdealUnitReindex (GoodIdeal)

open CubicEisenstein (PrimaryLower primaryLowerIdealEquiv)

local notation "O" => ActualEisensteinCubic.O

def primaryCoefficient (ψ : Character) : Ideal O →* ℂ where
  toFun I := if primaryGenerator I=0 then 0 else idealCoeff ψ I
  map_one' := by simp only [primaryGenerator_one,one_ne_zero,ite_false,map_one]
  map_mul' := by
    intro I J
    simp only [primaryGenerator_mul,map_mul]
    by_cases hI : primaryGenerator I=0 <;> by_cases hJ : primaryGenerator J=0 <;>
      simp only [hI,hJ,mul_eq_zero,or_false,ite_true,ite_false,zero_mul,mul_zero]

section
variable (c : O)

def periodicValue (ψ) (r : O ⧸ Ideal.span {c})  :=
  if 3 ∣ Quotient.out r-1 then elementCoeff ψ (Quotient.out r) else 0

section
variable (hc : c ≠ 0)

theorem fixed_period_volume (h3 : 3 ∣ c)
    (ψ) (hmod : Ideal.span {c} ≤ ψ.modulus)
    (W : 𝓢(ℝ,ℂ)) (X) (hX : 0 < X) :
    letI : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc
    letI : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
    ‖ ∑' I : Ideal O, primaryCoefficient ψ I*W ((Ideal.absNorm I:ℝ)/X) -
      (X/‖eisEmbedding c‖^2:ℝ) • ((∑ r : O ⧸ Ideal.span {c}, periodicValue c ψ r)*paperRadialFourier W 0)‖ ≤
      (Fintype.card (O ⧸ Ideal.span {c}):ℝ)*pvControl W := by
  let := finite_quotient_span hc
  let : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
  rw [← show ∑' z : O, periodicValue c ψ (Ideal.Quotient.mk (Ideal.span {c}) z)*W (‖eisEmbedding z‖^2/X) = ∑' I : Ideal O, primaryCoefficient ψ I*W ((Ideal.absNorm I:ℝ)/X) by
      let f : O → ℂ := fun z => elementCoeff ψ z*W (‖eisEmbedding z‖^2/X)
      rw [show ∑' z : O, periodicValue c ψ (Ideal.Quotient.mk (Ideal.span {c}) z)*W (‖eisEmbedding z‖^2/X) = ∑' z : PrimaryLower, f z.val by
          calc
            _ = _ := by
              apply tsum_congr
              intro z
              rw [show periodicValue c ψ (Ideal.Quotient.mk (Ideal.span {c}) z) = if (3:O) ∣ z-1 then elementCoeff ψ z else 0 by
                  have hc : c ∣ Quotient.out (Ideal.Quotient.mk (Ideal.span {c}) z)-z :=
                    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Ideal.Quotient.mk_out (Ideal.Quotient.mk _ z)))
                  have hd := h3.trans hc
                  simp only [periodicValue,show (3:O) ∣ Quotient.out (Ideal.Quotient.mk (Ideal.span {c}) z)-1 ↔ (3:O) ∣ z-1 by
                      constructor
                      · intro h; convert dvd_sub h hd using 1 ; ring
                      · intro h; convert dvd_add hd h using 1 ; ring,elementCoeff,Ideal.Quotient.eq.mpr (hmod (Ideal.mem_span_singleton.mpr hc))]]
              simp only [Set.indicator_apply,Set.mem_ofPred_eq,f]
              simp
            _ = _ := (tsum_subtype {z : O | 3 ∣ z-1} f).symm,← show ∑' I : GoodIdeal, primaryCoefficient ψ I.val*W _ = ∑' I : Ideal O, primaryCoefficient ψ I*W (Ideal.absNorm I /X) by
          apply tsum_subtype_eq_of_support_subset (s := {I : Ideal O | primaryGenerator I ≠ 0})
            (f := fun I => primaryCoefficient ψ I*W (Ideal.absNorm I /X))
          intro I hI
          intro hz
          apply hI
          simp only [primaryCoefficient,MonoidHom.coe_mk,OneHom.coe_mk,hz,ite_true,zero_mul],← primaryLowerIdealEquiv.symm.tsum_eq]
      apply tsum_congr
      intro I
      change elementCoeff ψ (primaryGenerator I.val)*W (‖eisEmbedding (primaryGenerator I.val)‖^2/X)=_
      rw [primaryGenerator_norm_sq I.val I.property, show primaryCoefficient ψ I.val = elementCoeff ψ (primaryGenerator I.val) by
          have hI := I.property
          change (if primaryGenerator I.val=0 then 0 else idealCoeff ψ I.val)=_
          rw [ite_eq_right hI]
          conv_lhs => rw [← (primaryGenerator_spec I.val hI).1,idealCoeff_span ψ hI]]]
  exact (CenteredMomentLattice.periodic_lattice_volume_error W X hX c hc (periodicValue c ψ)).trans (mul_le_mul_of_nonneg_right (by
    calc
      _ ≤ _ := Finset.sum_le_sum (fun r hr => by
          let : Finite (O ⧸ ψ.modulus) := Ring.HasFiniteQuotients.finiteQuotient ψ.modulus_ne_bot
          let : Fintype (O ⧸ ψ.modulus) := Fintype.ofFinite _
          unfold periodicValue
          split_ifs
          · exact norm_finite_character_le_one ψ.residue _
          simp)
      _ = _ := by simp) (pvControl_nonneg W))

theorem masked_hecke_volume (h3 : 3 ∣ c)
    (ψ) (hmod : Ideal.span {c} ≤ ψ.modulus)
    (R) (hR : R ≠ 0) (W : 𝓢(ℝ, ℂ)) (b X) (hX : 0 < X)
    (hs : Function.support W ⊆ Set.Iic b) :
    letI : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc
    letI : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
    let Ψ := primaryCoefficient ψ
    let v := 1 / (‖eisEmbedding c‖ ^ 2 : ℂ) *
      ((∑ r : O ⧸ Ideal.span {c}, periodicValue c ψ r) * paperRadialFourier W 0)
    ‖ ∑' I : Ideal O, (if IsCoprime I R then (1 : ℂ) else 0) *
        (Ψ I * W ((Ideal.absNorm I : ℝ) / X)) -
      (X : ℂ) * (∑ D ∈ idealDivisors R, (moebius D : ℂ) * Ψ D / (Ideal.absNorm D : ℂ)) * v‖ ≤
      ((idealDivisors R).card : ℝ) *
        ((Fintype.card (O ⧸ Ideal.span {c}) : ℝ) * pvControl W) := by
  classical
  let : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc
  let : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
  let Ψ := primaryCoefficient ψ
  let v := 1 / ‖eisEmbedding c‖ ^ 2 *
    ((∑ r : O ⧸ Ideal.span {c}, periodicValue c ψ r) * paperRadialFourier W 0)
  let B := Fintype.card (O ⧸ Ideal.span {c}) * pvControl W
  let L : ℝ → ℂ := fun Y => ∑' I : Ideal O, Ψ I * W (Ideal.absNorm I / Y)
  have hnD (D : Ideal O) (hD : D ∈ idealDivisors R) : 0 < (Ideal.absNorm D : ℝ) := by
    have hD0 : D ≠ 0 := ne_zero_of_dvd_ne_zero hR ((mem_idealDivisors hR).mp hD)
    exact_mod_cast Nat.pos_of_ne_zero (fun hz => hD0 (Ideal.absNorm_eq_zero_iff.mp hz))
  have hsingle (D : Ideal O) (hD : D ∈ idealDivisors R) :
      ‖L (X / Ideal.absNorm D) - X / Ideal.absNorm D * v‖ ≤ B := by
    have h := fixed_period_volume c hc h3 ψ hmod W
      (X / Ideal.absNorm D) (div_pos hX (hnD D hD))
    convert h using 1
    congr 1
    dsimp only [v]
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
    ring
  have hcoef (D : Ideal O) : ‖ moebius D * Ψ D‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul (norm_ideal_moebius_le_one D)
      (by
          change ‖if primaryGenerator D=0 then 0 else idealCoeff ψ D‖ ≤ 1
          split_ifs
          · simp
          · exact idealCoeff_norm_le_one ψ D) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  change ‖_ - X * _ * v‖ ≤ (idealDivisors R).card * B
  rw [show ∑' I : Ideal O, (if IsCoprime I R then 1 else 0) * (Ψ I * W _) - X * (∑ D ∈ idealDivisors R, moebius D * Ψ D / Ideal.absNorm D) * v = ∑ D ∈ idealDivisors R, moebius D * Ψ D * (L (X / Ideal.absNorm D) - X / Ideal.absNorm D * v) by
      rw [show ∑' I : Ideal O, (if IsCoprime I R then (1 : ℂ) else 0) * (Ψ I * W ((Ideal.absNorm I : ℝ) / X)) = ∑ D ∈ idealDivisors R, (moebius D : ℂ) * Ψ D * ∑' J : Ideal O, Ψ J * W ((Ideal.absNorm J : ℝ) / (X / Ideal.absNorm D)) by
          rw [masked_ideal_sum_eq R hR _ (annular_ideal_sum_summable Ψ W b X hX hs)]
          apply Finset.sum_congr rfl
          intro D hD
          have hterms (J : Ideal O) :
              Ψ (D * J) * W (Ideal.absNorm (D * J) / X) =
                Ψ D * (Ψ J * W (Ideal.absNorm J / (X / Ideal.absNorm D))) := by
            rw [map_mul, map_mul, Nat.cast_mul]
            grind
          simp_rw [hterms]
          rw [tsum_mul_left]
          ring]
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro D _
      simp only [L, Complex.ofReal_div, Complex.ofReal_natCast]
      ring]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ _D ∈ idealDivisors R, B := by
      apply Finset.sum_le_sum
      intro D hD
      rw [norm_mul]
      exact (mul_le_mul (hcoef D) (hsingle D hD) (norm_nonneg _) zero_le_one).trans_eq (one_mul B)
    _ = _ := by simp

end

end

section
variable (Q : Ideal O)

def fixedPeriod : O := 3*ConcretePrimeRowBridge.idealGenerator Q

theorem fixedPeriod_ne_zero (hQ : Q ≠ 0) : fixedPeriod Q ≠ 0 :=
  mul_ne_zero (by norm_num) (ConcretePrimeRowBridge.idealGenerator_ne_zero Q hQ)

end

theorem inducedBy_of_elementCoeff_eq (χ χ' ψ)
    (heq : ∀ n, elementCoeff χ' n=elementCoeff χ n)
    (hind : CenteredExceptionalProfile.InducedBy χ ψ) :
    CenteredExceptionalProfile.InducedBy χ' ψ := by
  have hideal (I : Ideal O) : idealCoeff χ' I=idealCoeff χ I := by
    by_cases hI : I=0
    · grind
    · conv_lhs => rw [← ConcretePrimeRowBridge.span_idealGenerator I,
        idealCoeff_span χ' (ConcretePrimeRowBridge.idealGenerator_ne_zero I hI),heq]
      rw [← idealCoeff_span χ (ConcretePrimeRowBridge.idealGenerator_ne_zero I hI),
        ConcretePrimeRowBridge.span_idealGenerator]
  intro I
  by_cases hI : I=0
  · grind
  by_cases hc : IsCoprime I χ'.modulus
  · have hn := CenteredMomentExceptionalPair.idealCoeff_ne_zero_iff χ' I |>.mpr ⟨hI,hc⟩
    rw [hideal I] at hn
    rw [ite_eq_left hc,hideal I,hind I,ite_eq_left ((CenteredMomentExceptionalPair.idealCoeff_ne_zero_iff χ I).mp hn |>.2)]
  · have hz : idealCoeff χ' I=0 := by
      by_contra hn
      exact hc ((CenteredMomentExceptionalPair.idealCoeff_ne_zero_iff χ' I).mp hn).2
    grind

def density (c : O) (hc : c ≠ 0) (ψ) (R : Ideal O)  :=
  letI := finite_quotient_span hc
  letI : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
  (∑ D ∈ idealDivisors R, moebius D *primaryCoefficient ψ D/ Ideal.absNorm D) *
    (1/ ‖eisEmbedding c‖^2)* ∑ r : O ⧸ Ideal.span {c}, periodicValue c ψ r

theorem actual_induced_volume (η χ ψ) (Q) (hQ : Q ≠ 0)
    (hQψ : Q ≤ ψ.modulus) (hind : CenteredExceptionalProfile.InducedBy χ ψ)
    (m A₀ z : O) (hmLam : ConcretePrimeRowBridge.goodLambda ∣ m) (hm2 : (2:O) ∣ m)
    (hrow : ∀ n, elementCoeff χ n=CanonicalRowCompletion.rowTwist
      (HeckeRowClosure.elementHom η) m 1 (A₀*z) n)
    (W : 𝓢(ℝ,ℂ)) (b X) (hX : 0 < X)
    (hs : Function.support W ⊆ Set.Iic b) :
    ‖ ∑' I : Ideal O, idealCoeff χ I*W ((Ideal.absNorm I:ℝ)/X) -
      (X:ℂ)*(density (fixedPeriod Q) (fixedPeriod_ne_zero Q hQ) ψ χ.modulus*paperRadialFourier W 0)‖ ≤
      ((idealDivisors χ.modulus).card:ℝ)*(Nat.card (O ⧸ Ideal.span {fixedPeriod Q}):ℝ)*pvControl W := by
  let := finite_quotient_span (fixedPeriod_ne_zero Q hQ)
  let : Fintype (O ⧸ Ideal.span {fixedPeriod Q}) := Fintype.ofFinite _
  have h := masked_hecke_volume (fixedPeriod Q) (fixedPeriod_ne_zero Q hQ)
    (dvd_mul_right _ _) ψ ((show (Ideal.span {fixedPeriod Q} : Ideal O) ≤ Q by
        conv_rhs => rw [← ConcretePrimeRowBridge.span_idealGenerator Q]
        exact Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_left _ _)).trans hQψ)
    χ.modulus χ.modulus_ne_bot W b X hX hs
  have he (I : Ideal O) :
      (if IsCoprime I χ.modulus then (1:ℂ) else 0)*primaryCoefficient ψ I=idealCoeff χ I := by
    rw [← show primaryCoefficient χ I = (if IsCoprime I χ.modulus then (1:ℂ) else 0)*primaryCoefficient ψ I by
        change (if primaryGenerator I=0 then 0 else idealCoeff χ I)=
          (if IsCoprime I χ.modulus then 1 else 0)* if primaryGenerator I=0 then 0 else idealCoeff ψ I
        rw [hind I]
        simp, show primaryCoefficient χ I=idealCoeff χ I by
        change (if primaryGenerator I=0 then 0 else idealCoeff χ I)=_
        by_cases hI : I=0
        · grind
        by_cases hg : primaryGenerator I=0
        · rw [ite_eq_left hg]
          let n := ConcretePrimeRowBridge.idealGenerator I
          have hs : Ideal.span {n}=I := ConcretePrimeRowBridge.span_idealGenerator I
          have hbad : ¬Supported (Ideal.span {n}) := by
            intro h
            have hp : primaryGenerator (Ideal.span {n}) ≠ 0 :=
              PrimaryIdealUnitReindex.primaryGenerator_span_ne_zero_iff n |>.mpr ((CanonicalQuadraticSieve.supported_span_iff n).mp h).1
            grind
          rw [← hs,idealCoeff_span χ (ConcretePrimeRowBridge.idealGenerator_ne_zero I hI),hrow,
            CanonicalRowCompletion.rowTwist_zero_of_not_supported _ _ _ _ _ hmLam hm2 hbad]
        grind]
  simp_rw [show ∀ I : Ideal O, (if IsCoprime I χ.modulus then (1:ℂ) else 0)*
      (primaryCoefficient ψ I*W (Ideal.absNorm I /X)) =
        idealCoeff χ I*W (Ideal.absNorm I /X) by grind] at h
  convert h using 1
  · congr 1
    unfold density
    ring
  · rw [Nat.card_eq_fintype_card]
    ring
