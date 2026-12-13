module

public import OAI.NumberTheory.DirichletL.Detector.HighSeries
public import OAI.NumberTheory.DirichletL.Detector.RadialMellin

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

section
open scoped Classical
open ActualEisensteinCubic ProbeCompleted

section
variable (S : EisIdeals)

section
variable (D I J K L : EisIdeal)

def highIdealMask : ℂ :=
  completedMask S D I J *
    (if ∀ P∈S,¬P∣K then 1 else 0) * (if ∀ P∈S,¬P∣L then 1 else 0)

lemma highIdealMask_norm_le_one :
    ‖highIdealMask S D I J K L‖≤1 := by
  unfold highIdealMask
  split_ifs <;> simp only [mul_one,mul_zero,norm_zero]
  · apply completedMask_norm_le_one
  all_goals norm_num

end

variable (D : EisIdeal) (η : HeckeFamily.Character) (u : Eis) (x w z : ℂ)

section
variable (I J K L : EisIdeal)

def markedIdealHighSummand : ℂ :=
  highIdealMask S D I J K L * bareIdealHighSummand η u x w z I J K L

lemma markedIdealHighSummand_norm_le :
    ‖markedIdealHighSummand S D η u x w z I J K L‖≤‖bareIdealHighSummand η u x w z I J K L‖ := by
  rw [markedIdealHighSummand,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) <| highIdealMask_norm_le_one S D I J K L

end

theorem markedIdealHighSummand_summable (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    Summable fun p : (EisIdeal×EisIdeal)×EisIdeal×EisIdeal =>
      markedIdealHighSummand S D η u x w z p.1.1 p.1.2 p.2.1 p.2.2 := by
  apply Summable.of_norm
  exact Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
    (fun p=>markedIdealHighSummand_norm_le S D η u x w z p.1.1 p.1.2 p.2.1 p.2.2)
    (bareIdealHighSummand_summable η u x w z hx hw hz).norm

def markedIdealHighSeries : ℂ :=
  ∑' p : (EisIdeal×EisIdeal)×EisIdeal×EisIdeal, markedIdealHighSummand S D η u x w z p.1.1 p.1.2 p.2.1 p.2.2

end
open CubicEisenstein ConcreteTraceCRT

abbrev NonzeroFrequency := {u : Eis // u≠0}

section
variable (z : ℂ)

def frequencyWeight (u : NonzeroFrequency) : ℂ := (elementNorm u.val:ℂ)^(-z)

lemma frequencyWeight_norm (u : NonzeroFrequency) :
    ‖frequencyWeight z u‖=‖eisEmbedding u.val‖^(-2*z.re) := by
  have hn := norm_pos_iff.mpr <| eisEmbedding_ne_zero u.property
  unfold frequencyWeight elementNorm
  rw [eisEmbedding_norm_sq_eq_absNorm_span u.val |>.symm,
    Complex.norm_cpow_eq_rpow_re_of_pos <| sq_pos_of_pos hn, Complex.neg_re,
    ← Real.rpow_natCast_mul hn.le 2]
  congr 1
  ring

theorem frequencyWeight_summable_norm (hz : 1<z.re) :
    Summable (‖frequencyWeight z ·‖) := by
  simp only [frequencyWeight_norm]
  exact summable_embedding_rpow (-2*z.re) (by linarith) |>.subtype _

end

section
variable (x w z : ℂ)

section
variable (p : (EisIdeal×EisIdeal)×EisIdeal×EisIdeal)

def highAbsoluteMajorant : ℝ :=
  ‖fullIdealWeight (x-1/2) p.1.1‖ * ‖fullIdealWeight (3*x-2) p.1.2‖ *
  ‖fullIdealWeight (w-1) p.2.1‖ * ‖fullIdealWeight (6*z) p.2.2‖

lemma highAbsoluteMajorant_nonneg :
    0≤highAbsoluteMajorant x w z p := by unfold highAbsoluteMajorant; positivity

end

lemma highAbsoluteMajorant_summable
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) : Summable <| highAbsoluteMajorant x w z := by
  have h1 := fullIdealWeight_summable_norm (x-1/2) <| by norm_num [Complex.sub_re,Complex.div_re]; linarith
  have h2 := fullIdealWeight_summable_norm (3*x-2) <| by norm_num [Complex.sub_re,Complex.mul_re]; linarith
  have h3 := fullIdealWeight_summable_norm (w-1) <| by simp only [Complex.sub_re,Complex.one_re]; linarith
  have h4 := fullIdealWeight_summable_norm (6*z) <| by norm_num [Complex.mul_re]; linarith
  have h12 := h1.mul_of_nonneg h2 (fun _=>norm_nonneg _) fun _=>norm_nonneg _
  have hall := h12.mul_of_nonneg (h3.mul_of_nonneg h4 (fun _=>norm_nonneg _) fun _=>norm_nonneg _)
    (fun _=>mul_nonneg (norm_nonneg _) <| norm_nonneg _)
    fun _=>mul_nonneg (norm_nonneg _) <| norm_nonneg _
  unfold highAbsoluteMajorant
  simpa only [mul_assoc] using hall

end

theorem fullHighSummand_summable (S : EisIdeals) (D : EisIdeal) (η : HeckeFamily.Character)
    (x w z : ℂ) (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1<z.re)
    (mask : NonzeroFrequency→ℂ) (hmask : ∀u,‖mask u‖≤1) :
    Summable fun p : NonzeroFrequency×(EisIdeal×EisIdeal)×EisIdeal×EisIdeal =>
      mask p.1 * frequencyWeight z p.1 *
        markedIdealHighSummand S D η p.1.val x w z p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2 := by
  have hm := frequencyWeight_summable_norm z hz |>.mul_of_nonneg
    (highAbsoluteMajorant_summable x w z hx hw <| by linarith)
    (fun _=>norm_nonneg _) <| highAbsoluteMajorant_nonneg x w z
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ hm
  intro p
  rw [norm_mul,norm_mul]
  have hcoeff := markedIdealHighSummand_norm_le S D η p.1.val x w z
    p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2 |>.trans
    <| bareIdealHighSummand_norm_le η p.1.val x w z p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2
  change _≤‖frequencyWeight z p.1‖*highAbsoluteMajorant x w z p.2
  calc
    _ ≤ 1*‖frequencyWeight z p.1‖*highAbsoluteMajorant x w z p.2 := by
      bound
    _ = _ := by rw [one_mul]

end

section
open scoped Classical
open MeasureTheory ActualEisensteinCubic EisensteinSchwartzPoisson

lemma radialFourier_vertical_inverse (W : 𝒮ℂ) (a b : ℝ) (ha : 0<a)
    (hW : Function.support W⊆Set.Icc a b) (σ r : ℝ) (hσ : 0<σ) (hr : 0<r) :
    paperRadialFourier W r=verticalIntegral σ (fun z=>(r:ℂ)^(-z)*mellin (paperRadialFourier W) z) := by
  have he := ProbeRadialMellin.radial_mellin_inversion W a b ha hW σ r hσ hr
  exact he.symm

lemma radial_sum_exchange {ι : Type*} [Countable ι] (W : 𝒮ℂ)
    (a b : ℝ) (ha : 0<a) (hW : Function.support W⊆Set.Icc a b)
    (σ : ℝ) (hσ : 0<σ) (c : ι→ℂ) (r : ι→ℝ) (hr : ∀i,0<r i)
    (hc : Summable fun i=>‖c i‖*r i^(-σ)) :
    (∑'i,c i*paperRadialFourier W (r i))=
      verticalIntegral σ (fun z=>∑'i,c i*(r i:ℂ)^(-z)*mellin (paperRadialFourier W) z) := by
  let F := fun i (t : ℝ)=>c i*(r i:ℂ)^(-((σ:ℂ)+t*Complex.I))*
    mellin (paperRadialFourier W) ((σ:ℂ)+t*Complex.I)
  have hF (i) : Integrable <| F i := by
    simpa only [F,mul_assoc] using
      ProbeRadialMellin.radial_mellin_inverse_integrable W a b ha hW σ (r i) hσ (hr i) |>.const_mul <| c i
  have hn (i) (t : ℝ) : ‖F i t‖=‖c i‖*r i^(-σ)*
      ‖mellin (paperRadialFourier W) <| (σ:ℂ)+t*Complex.I‖ := by
    simp only [F,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos <| hr i]
    simp
  have he := integral_tsum_of_summable_integral_norm hF <| by
    simp only [hn,integral_const_mul]
    exact hc.mul_right _
  simp_rw [radialFourier_vertical_inverse W a b ha hW σ _ hσ <| hr _]
  unfold verticalIntegral
  have hi (i) : c i*(↑(1/(2*Real.pi))*(∫t : ℝ,
      (r i:ℂ)^(-((σ:ℂ)+t*Complex.I))*mellin (paperRadialFourier W) ((σ:ℂ)+t*Complex.I)))=
      (↑(1/(2*Real.pi)):ℂ)*(∫t : ℝ,F i t) := by
    simp only [F,mul_assoc,integral_const_mul]
    ring
  simp_rw [hi]
  rw [tsum_mul_left,he]

lemma frequency_rpow_summable (σ : ℝ) (hσ : 1<σ) :
    Summable fun H : NonzeroFrequency=>elementNorm H.val^(-σ) := by
  have he (H : NonzeroFrequency) : ‖frequencyWeight (σ:ℂ) H‖=elementNorm H.val^(-σ) := by
    have hH : 0<elementNorm H.val := by
      unfold elementNorm
      exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
        <| Ideal.span_singleton_eq_bot.not.mpr H.property
    rw [frequencyWeight,Complex.norm_cpow_eq_rpow_re_of_pos hH]
    simp
  simpa only [he,Complex.ofReal_re] using frequencyWeight_summable_norm (σ:ℂ) hσ

theorem actualFrequency_moment_summable (C : CalibrationData) (A s : Eis)
    (hA : A≠0) (hs : s≠0) (K : ℝ) (hK : 0<K) (σ : ℝ) (hσ : 1<σ) :
    Summable fun H : NonzeroFrequency=>‖actualCongruenceCoefficient C A s hA H.val‖*
      (K*elementNorm H.val/elementNorm (C.generator*A*s))^(-σ) := by
  have hd : 0<elementNorm (C.generator*A*s) := by
    unfold elementNorm
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| Ideal.span_singleton_eq_bot.not.mpr <| mul_ne_zero (mul_ne_zero C.generator_ne_zero hA) hs
  have hr (H : NonzeroFrequency) :
      (K*elementNorm H.val/elementNorm (C.generator*A*s))^(-σ)=
        (K/elementNorm (C.generator*A*s))^(-σ)*elementNorm H.val^(-σ) := by
    rw [show K*elementNorm H.val/elementNorm (C.generator*A*s)=
      K/elementNorm (C.generator*A*s)*elementNorm H.val by ring]
    apply Real.mul_rpow (div_pos hK hd).le
    unfold elementNorm
    positivity
  simp only [hr]
  apply Summable.of_nonneg_of_le (fun H=>mul_nonneg (norm_nonneg _)
    <| mul_nonneg (Real.rpow_nonneg (div_pos hK hd).le _) <| Real.rpow_nonneg (by unfold elementNorm;positivity) _) _ <| frequency_rpow_summable σ hσ |>.mul_left
      <| 𝒩 ⟮s⟯*𝒩 ⟮C.generator*A⟯*
        (K/elementNorm (C.generator*A*s))^(-σ)
  intro H
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (actualCongruenceCoefficient_norm_le C A s hA hs H.val)
      <| Real.rpow_nonneg (div_pos hK hd).le _) <| Real.rpow_nonneg (by unfold elementNorm;positivity) _

end
open scoped Classical
open ActualEisensteinCubic EisensteinSchwartzPoisson

lemma elementNorm_pos (a : Eis) (ha : a≠0) : 0<elementNorm a := by
  unfold elementNorm
  exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
    <| Ideal.span_singleton_eq_bot.not.mpr ha

section
variable (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal) (hSne : S.Nonempty) (C : CalibrationData)
  (A s : Eis) (hA : A≠0) (hs : s≠0)
include hs

include hSne in
lemma actualCongruenceCoefficient_zero_frequency
    (hcop : IsCoprime (calibrationForSet S hS).generator <| A*s) :
    actualCongruenceCoefficient (calibrationForSet S hS) A s hA 0=0 := by
  apply actualCongruenceCoefficient_zero_off_calibration S hS A s hA hs hcop
  intro hc
  have hz := calibrationForSet_coprime_iff S hS 0 |>.mp hc
  obtain ⟨P,hP⟩ := hSne
  exact hz P hP P.zero_mem

theorem actualFrequency_mellin_nonzero (W : 𝒮ℂ) (a b : ℝ) (ha : 0<a)
    (hW : Function.support W⊆Set.Icc a b) (K : ℝ) (hK : 0<K) (σ : ℝ) (hσ : 1<σ) :
    (∑'H : NonzeroFrequency,actualCongruenceCoefficient C A s hA H.val*
      paperRadialFourier W (K*elementNorm H.val/elementNorm (C.generator*A*s)))=
      verticalIntegral σ (fun z=>∑'H : NonzeroFrequency,
        actualCongruenceCoefficient C A s hA H.val*
        ((K*elementNorm H.val/elementNorm (C.generator*A*s)):ℂ)^(-z)*
          mellin (paperRadialFourier W) z) := by
  let := ActualEisensteinCubic.latticeCoordEquiv.injective.countable
  simpa only [Complex.ofReal_mul,Complex.ofReal_div] using (radial_sum_exchange W a b ha hW σ (by linarith)
    (fun H : NonzeroFrequency=>actualCongruenceCoefficient C A s hA H.val)
    (fun H=>K*elementNorm H.val/elementNorm (C.generator*A*s)) (by
      intro H
      exact div_pos (mul_pos hK <| elementNorm_pos H.val H.property)
        <| elementNorm_pos _ <| mul_ne_zero (mul_ne_zero C.generator_ne_zero hA) hs)
    <| actualFrequency_moment_summable C A s hA hs K hK σ hσ)

end

theorem actualFrequency_mellin (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal) (hSne : S.Nonempty)
    (A s : Eis) (hA : A≠0) (hs : s≠0)
    (hcop : IsCoprime (calibrationForSet S hS).generator <| A*s)
    (W : 𝒮ℂ) (a b : ℝ) (ha : 0<a)
    (hW : Function.support W⊆Set.Icc a b) (K : ℝ) (hK : 0<K) (σ : ℝ) (hσ : 1<σ) :
    let C := calibrationForSet S hS
    (∑'H : Eis,actualCongruenceCoefficient C A s hA H*
      paperRadialFourier W (K*elementNorm H/elementNorm (C.generator*A*s)))=
      verticalIntegral σ (fun z=>∑'H : NonzeroFrequency,
        actualCongruenceCoefficient C A s hA H.val*
        ((K*elementNorm H.val/elementNorm (C.generator*A*s)):ℂ)^(-z)*
          mellin (paperRadialFourier W) z) := by
  dsimp only
  rw [←actualFrequency_mellin_nonzero (calibrationForSet S hS) A s hA hs W a b ha hW K hK σ hσ]
  symm
  apply (Subtype.val_injective : Function.Injective (fun H : NonzeroFrequency=>H.val)).tsum_eq
    (f:=fun H : Eis=>actualCongruenceCoefficient (calibrationForSet S hS) A s hA H*
      paperRadialFourier W (K*elementNorm H/elementNorm ((calibrationForSet S hS).generator*A*s)))
  intro H hH
  have hn : H≠0 := by
    intro hz
    subst H
    exact hH <| by dsimp only; rw [actualCongruenceCoefficient_zero_frequency S hS hSne A s hA hs hcop,zero_mul]
  exact ⟨⟨H,hn⟩,rfl⟩

end OAI.SevenEighths.ProbePhysical
