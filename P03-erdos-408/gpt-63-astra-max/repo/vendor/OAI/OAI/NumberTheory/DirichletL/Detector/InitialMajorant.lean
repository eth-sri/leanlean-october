module

public import OAI.NumberTheory.DirichletL.Detector.PhysicalMellinCoefficient
public import OAI.NumberTheory.DirichletL.Detector.RadialSpectral
public import OAI.NumberTheory.DirichletL.Detector.HighValuations
public import OAI.NumberTheory.DirichletL.Detector.MellinBoundary

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

section
open scoped Classical
open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve ProbeCompleted ProbeRow

section
variable (S : EisIdeals) (hbad : fixedBadPrimes⊆S)
include hbad

lemma supported_of_source_exclusions (I : EisIdeal) (hI : I≠0)
    (hS : ∀P∈S,¬P∣I) : Supported I := by
  refine ⟨hI,?_⟩
  intro P hP
  have hp := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
  let := Ideal.isPrime_of_prime hp |>.isMaximal hp.ne_zero
  apply prime_good_iff_not_bad P |>.mpr
  intro hb
  exact hS P (hbad hb) <| UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP

lemma spectralSummand_support (D I J : EisIdeal) (Ψ : Eis→*ℂ) (t : ℂ)
    (h : spectralSummand S D Ψ t I J≠0) :
    Squarefree I ∧ Supported I ∧ Supported J := by
  have hI : I≠0 := by
    intro hz
    subst I
    exact h <| by simp [spectralSummand]
  have hJ : J≠0 := by
    intro hz
    subst J
    exact h <| by simp [spectralSummand]
  have hsf : Squarefree I := by
    by_contra hn
    exact h <| by simp [spectralSummand,columnWeight,squarefreeGaussCoefficient,hn]
  have hm := spectralSummand_mask_nonzero S D I J Ψ t h
  have hex : ∀P∈S,¬P∣I*J^3 := by
    unfold completedMask at hm
    split_ifs at hm with hd
    · exact hd.2
    · exact False.elim <| hm rfl
  refine ⟨hsf,supported_of_source_exclusions S hbad I hI ?_,
    supported_of_source_exclusions S hbad J hJ ?_⟩
  · intro P hP hd
    exact hex P hP <| dvd_mul_of_dvd_left hd _
  · intro P hP hd
    exact hex P hP <| dvd_mul_of_dvd_right (hd.trans <| dvd_pow_self J (by decide : 3≠0)) _

end
open CanonicalRowCompletion CubicEisenstein

variable (η : HeckeFamily.Character)

section
variable (C : CalibrationData) (S : EisIdeals) (D I J : EisIdeal) (s : Eis)
  (hs : Supported ⟮s⟯) (X : ℝ) (H : Eis)

def physicalMellinCoefficientTerm (t z : ℂ) : ℂ :=
  if hA : completedIndex I J≠0 then
    let K := elementNorm C.generator*elementNorm s*X
    idealRowHom C.generator ⟮s⟯ /
      (C.tau*C.residueMonoid s*(Real.sqrt K:ℂ)) * (Real.sqrt <| elementNorm s:ℂ)⁻¹ *
      spectralSummand S D (baseRowCoefficient η C.Xi s hs) t I J *
      ((K/elementNorm (C.generator*completedIndex I J):ℝ):ℂ)*
      actualCongruenceCoefficient C (completedIndex I J) s hA H *
      ((K*elementNorm H/elementNorm (C.generator*completedIndex I J*s)):ℂ)^(-z)
  else 0

def guardedHighMellinCoefficient (x z : ℂ) : ℂ :=
  if h : Squarefree I ∧ Supported I ∧ Supported J then
    (X:ℂ)^(1/2-z)*(elementNorm H:ℂ)^(-z)*completedMask S D I J*star (C.residueMonoid H)*
      bareSourceCoefficient η I (supported_primaryGenerator_ne_zero I h.2.1)
        (completedIndex I J) s (supportedElement_ne_zero _ <| supported_completed _ _
          (supported_span_primaryGenerator_iff I |>.mpr h.2.1)
          <| supported_span_primaryGenerator_iff J |>.mpr h.2.2) H *
      (fullIdealWeight (x+1/2) I*fullIdealWeight (1+3*x) J)
  else 0

end

theorem physicalMellinCoefficientTerm_eq_guarded
    (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal) (hbad : fixedBadPrimes⊆S)
    (D I J : EisIdeal) (s : Eis) (hs : Supported ⟮s⟯)
    (hcs : IsCoprime (calibrationForSet S hS).generator s)
    (X : ℝ) (hX : 0<X) (H : Eis) (hH : H≠0) (t z : ℂ) :
    physicalMellinCoefficientTerm η (calibrationForSet S hS) S D I J s hs X H t z=
      guardedHighMellinCoefficient η (calibrationForSet S hS) S D I J s X H (t+1-z) z := by
  by_cases hg : Squarefree I ∧ Supported I ∧ Supported J
  · have hA : completedIndex I J≠0 := supportedElement_ne_zero _ <| supported_completed _ _
      (supported_span_primaryGenerator_iff I |>.mpr hg.2.1)
      <| supported_span_primaryGenerator_iff J |>.mpr hg.2.2
    rw [physicalMellinCoefficientTerm,dite_eq_left hA,guardedHighMellinCoefficient,dite_eq_left hg]
    dsimp only
    by_cases hm : completedMask S D I J=0
    · simp only [spectralSummand,hm,zero_mul,mul_zero]
    · have hc : IsCoprime (calibrationForSet S hS).generator <| completedIndex I J := by
        apply calibrationForSet_coprime_of_excluded S hS
        rw [completedIndex_eq_primaryGenerator] at hA ⊢
        rw [primaryGenerator_spec (I*J^3) hA |>.1]
        unfold completedMask at hm
        split_ifs at hm with hd
        · exact hd.2
        · exact False.elim <| hm rfl
      exact physical_mellin_coefficient S hS D I J η s hs hg.2.1 hg.2.2 hg.1
        (hc.mul_right hcs) X hX H hH t z
  · have hz : spectralSummand S D (baseRowCoefficient η (calibrationForSet S hS).Xi s hs) t I J=0 := by
      by_contra hn
      exact hg <| spectralSummand_support S hbad D I J _ t hn
    rw [guardedHighMellinCoefficient,dite_eq_right hg]
    unfold physicalMellinCoefficientTerm
    split_ifs <;> simp only [hz,mul_zero,zero_mul]

theorem guardedHighMellinCoefficient_eq_high (C : CalibrationData)
    (S : EisIdeals) (hS : ∀P∈S,Prime P) (D I J K : EisIdeal)
    (hK : Supported K) (hKS : ∀P∈S,¬P∣K) (X : ℝ) (H : Eis) (x w z : ℂ) :
    guardedHighMellinCoefficient η C S D I J (primaryGenerator K) X H x z *
      fullIdealWeight w K =
    (X:ℂ)^(1/2-z)*(elementNorm H:ℂ)^(-z)*star (C.residueMonoid H)*
      markedIdealHighSummand S D η H x w z I J K 1 := by
  have h1 : ∀P∈S,¬P∣(1:EisIdeal) := by
    intro P hP hd
    exact hS P hP |>.not_isUnit <| isUnit_of_dvd_one hd
  have hw : fullIdealWeight (6*z) (1:EisIdeal)=1 := IdealEuler.normWeight (6*z) |>.map_one
  unfold guardedHighMellinCoefficient markedIdealHighSummand highIdealMask
    bareIdealHighSummand bareIdealHighCoefficient
  simp only [ite_eq_left hKS,ite_eq_left h1,mul_one,hw,primaryGenerator_one,one_pow]
  by_cases hg : Squarefree I ∧ Supported I ∧ Supported J
  · have hfull : Squarefree I ∧ Supported I ∧ Supported J ∧ Supported K ∧ Supported (1:EisIdeal) :=
      ⟨hg.1,hg.2.1,hg.2.2,hK,supported_one_ideal⟩
    rw [dite_eq_left hg,dite_eq_left hfull]
    dsimp only [completedIndex]
    ring
  · have hfull : ¬(Squarefree I ∧ Supported I ∧ Supported J ∧ Supported K ∧ Supported (1:EisIdeal)) :=
      fun h=>hg ⟨h.1,h.2.1,h.2.2.1⟩
    rw [dite_eq_right hg,dite_eq_right hfull]
    simp only [mul_zero,zero_mul]

end
open scoped Classical
open ActualEisensteinCubic CubicEisenstein ProbeRow
attribute [local fun_prop] fullIdealWeight_continuous

abbrev FullHighIndex := NonzeroFrequency×(EisIdeal×EisIdeal)×EisIdeal×EisIdeal

section
variable (σ υ ξ : ℝ)

def initialHighMajorant (p : FullHighIndex) : ℝ :=
  ‖frequencyWeight (ξ:ℂ) p.1‖*highAbsoluteMajorant (σ:ℂ) (υ:ℂ) (ξ:ℂ) p.2

lemma initialHighMajorant_nonneg (p : FullHighIndex) :
    0≤ initialHighMajorant σ υ ξ p := mul_nonneg (norm_nonneg _) <| highAbsoluteMajorant_nonneg _ _ _ _

lemma initialHighMajorant_summable (hσ : 3/2<σ) (hυ : 2<υ) (hξ : 1<ξ) :
    Summable <| initialHighMajorant σ υ ξ := frequencyWeight_summable_norm (ξ:ℂ) hξ |>.mul_of_nonneg
    (highAbsoluteMajorant_summable (σ:ℂ) (υ:ℂ) (ξ:ℂ) hσ hυ (show (1/6:ℝ)<ξ by linarith))
    (fun _=>norm_nonneg _) <| highAbsoluteMajorant_nonneg _ _ _

end

lemma frequencyWeight_norm_eq_of_re (z z' : ℂ) (h : z.re=z'.re) (H : NonzeroFrequency) :
    ‖frequencyWeight z H‖=‖frequencyWeight z' H‖ := by simp only [frequencyWeight_norm,h]

lemma highAbsoluteMajorant_eq_of_re (x w z x' w' z' : ℂ)
    (hx : x.re=x'.re) (hw : w.re=w'.re) (hz : z.re=z'.re)
    (p : (EisIdeal×EisIdeal)×EisIdeal×EisIdeal) :
    highAbsoluteMajorant x w z p=highAbsoluteMajorant x' w' z' p := by
  unfold highAbsoluteMajorant
  rw [fullIdealWeight_norm_eq_of_re (x-1/2) (x'-1/2) <| by simp [hx],
    fullIdealWeight_norm_eq_of_re (3*x-2) (3*x'-2) <| by simp [hx],
    fullIdealWeight_norm_eq_of_re (w-1) (w'-1) <| by simp [hw],
    fullIdealWeight_norm_eq_of_re (6*z) (6*z') <| by simp [hz]]

variable (S : EisIdeals) (D : EisIdeal) (η : HeckeFamily.Character)
  (mask : NonzeroFrequency→ℂ)

def fullHighCoefficient (x w z : ℂ) (p : FullHighIndex) : ℂ :=
  mask p.1*frequencyWeight z p.1*
    markedIdealHighSummand S D η p.1.val x w z p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2

lemma fullHighCoefficient_norm_le (hm : ∀H,‖mask H‖≤1) (x w z : ℂ)
    (σ υ ξ : ℝ) (hx : x.re=σ) (hw : w.re=υ) (hz : z.re=ξ) (p : FullHighIndex) :
    ‖fullHighCoefficient S D η mask x w z p‖≤ initialHighMajorant σ υ ξ p := by
  unfold fullHighCoefficient
  rw [norm_mul,norm_mul]
  calc
    _ ≤ 1*‖frequencyWeight z p.1‖*highAbsoluteMajorant x w z p.2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hm _) <| norm_nonneg _) (markedIdealHighSummand_norm_le S D η p.1.val x w z p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2 |>.trans
        <| bareIdealHighSummand_norm_le η p.1.val x w z p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2) (norm_nonneg _) <| by positivity
    _ = _ := by
      rw [one_mul,frequencyWeight_norm_eq_of_re z (ξ:ℂ) hz,
        highAbsoluteMajorant_eq_of_re x w z (σ:ℂ) (υ:ℂ) (ξ:ℂ) hx hw hz]
      rfl

lemma fullHighCoefficient_continuous (p : FullHighIndex) :
    Continuous fun q : (ℂ × ℂ) × ℂ => fullHighCoefficient S D η mask q.1.1 q.1.2 q.2 p := by
  have hH := Complex.ofReal_ne_zero.mpr (elementNorm_pos _ p.1.property).ne'
  unfold fullHighCoefficient frequencyWeight markedIdealHighSummand bareIdealHighSummand
  have hc : Continuous fun q : (ℂ × ℂ) × ℂ => (elementNorm p.1.val:ℂ)^(-q.2) :=
    continuous_snd.neg.const_cpow <| Or.inl hH
  have h1 : Continuous fun q : (ℂ × ℂ) × ℂ => fullIdealWeight (q.1.1+1/2) p.2.1.1 :=
    fullIdealWeight_continuous _ |>.comp <| by fun_prop
  fun_prop

end OAI.SevenEighths.ProbePhysical
