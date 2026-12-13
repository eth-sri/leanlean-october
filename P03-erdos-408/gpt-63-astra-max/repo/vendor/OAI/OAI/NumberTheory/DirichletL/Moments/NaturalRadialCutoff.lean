module

public import OAI.NumberTheory.DirichletL.Moments.OriginalReflectionEnergy
public import OAI.NumberTheory.DirichletL.Moments.ReflectedChoiceEnergy
public import OAI.NumberTheory.DirichletL.Moments.CommonMaskEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentRadialPolynomialEnergy
open scoped Classical SchwartzMap
open HeckeFamily HeckeDyadic CenteredMomentFrequencyScaleSupremum CenteredMomentPositiveSummability
open ConcreteTraceCRT HeckeInverseAmplification

lemma polynomial_bounded (W : ℝ→ℂ) (a b X : ℝ) (hb : 0≤b) (hX : 0<X)
    (hs : Function.support W⊆Set.Icc a b) :
    ∃B : ℝ,0≤B ∧ ∀χ : Character,∀t : ℝ,‖polynomial χ false W X 0 t‖≤B := by
  let l:=Real.log X
  let S:=scaleSupport l b
  have hc :=
    scaleSupport_cover W a b l l hb hs le_rfl
  let B:=‖Complex.exp <| -(l:ℂ)/2‖*∑I∈S,‖W <| 𝒩 I*Real.exp (-l)‖
  refine ⟨B,by positivity,?_⟩
  intro χ t
  rw [←Real.exp_log hX,frequencyScaleSum_eq_polynomial χ false W t S l hc,norm_mul,
    FourierBridge.logPhase_norm,one_mul]
  unfold frequencyScaleSum
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ <| norm_nonneg _
  apply norm_sum_le _ _ |>.trans
  apply Finset.sum_le_sum
  intro I hI
  rw [norm_mul,norm_mul,FourierBridge.logPhase_norm,mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) <| coefficient_norm_le χ false I

variable (χ : HeckeO→Character) (P : HeckeO→ℂ)

lemma pair_radial_summable (t omega : HeckeO→ℝ)
    (W₁ W₂ : ℝ→ℂ) (a b c d X Y Pbound : ℝ)
    (hb : 0≤b) (hd : 0≤d) (hX : 0<X) (hY : 0<Y)
    (hs₁ : Function.support W₁⊆Set.Icc a b) (hs₂ : Function.support W₂⊆Set.Icc c d)
    (hP : ∀z,‖P z‖≤Pbound) (keep : HeckeO→Prop) (Φ : 𝒮ℂ) (K : ℝ) (hK : 0<K) :
    Summable fun z:HeckeO=>if keep z then
      ‖polynomial (χ z) false W₁ X 0 (t z)*polynomial (χ z) false W₂ Y 0 (omega z)*P z‖^2*
        (Φ <| ‖eisEmbedding z‖^2/K).re else 0 := by
  obtain ⟨B₁,hB₁,h₁⟩:=polynomial_bounded W₁ a b X hb hX hs₁
  obtain ⟨B₂,hB₂,h₂⟩:=polynomial_bounded W₂ c d Y hd hY hs₂
  apply bounded_radial_summable _ (B₁*B₂*Pbound) _ keep Φ K hK
  intro z
  rw [norm_mul,norm_mul]
  bound

lemma single_radial_summable (t : HeckeO→ℝ)
    (W : ℝ→ℂ) (a b X Pbound : ℝ) (hb : 0≤b) (hX : 0<X)
    (hs : Function.support W⊆Set.Icc a b) (hP : ∀z,‖P z‖≤Pbound)
    (keep : HeckeO→Prop) (Φ : 𝒮ℂ) (K : ℝ) (hK : 0<K) :
    Summable fun z:HeckeO=>if keep z then ‖polynomial (χ z) false W X 0 (t z)*P z‖^2*
      (Φ <| ‖eisEmbedding z‖^2/K).re else 0 := by
  obtain ⟨B,hB,hh⟩:=polynomial_bounded W a b X hb hX hs
  apply bounded_radial_summable _ (B*Pbound) _ keep Φ K hK
  intro z
  rw [norm_mul]
  bound

end OAI.SevenEighths.CenteredMomentRadialPolynomialEnergy

namespace OAI.SevenEighths.CenteredMomentOriginalRadialComparison
open scoped Classical SchwartzMap ContDiff
open HeckeFamily ConcreteTraceCRT

def radialEnergy (F : HeckeO→ℂ) (keep : HeckeO→Prop) (Φ : 𝒮ℂ) (K : ℝ) : ℝ :=
  ∑'z:HeckeO,if keep z then ‖F z‖^2*(Φ <| ‖eisEmbedding z‖^2/K).re else 0

lemma finite_weighted (rows : Finset HeckeO) (keep : HeckeO→Prop) (F : HeckeO→ℂ)
    (Φ : 𝒮ℂ) (K : ℝ) (hΦ : ∀z:HeckeO,0≤(Φ <| ‖eisEmbedding z‖^2/K).re) :
    (∑z : ↥(rows.filter keep),‖F z*(Real.sqrt ((Φ (‖eisEmbedding z‖^2/K)).re):ℂ)‖^2)=
    ∑z∈rows,if keep z then ‖F z‖^2*(Φ <| ‖eisEmbedding z‖^2/K).re else 0 := by
  simp_rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg <| Real.sqrt_nonneg _,Real.sq_sqrt <| hΦ _]
  rw [Finset.sum_coe_sort (rows.filter keep) fun z =>‖F z‖^2*(Φ <| ‖eisEmbedding z‖^2/K).re,Finset.sum_filter]

end OAI.SevenEighths.CenteredMomentOriginalRadialComparison

namespace OAI.SevenEighths.CenteredMomentNaturalRadialCutoff
open scoped Classical

lemma reciprocal_cutoff_bound (Z xi:ℝ) (order:ℕ) (hZ:0<Z) :
    ((1+Z^xi)^order)⁻¹≤Z^(-xi*(order:ℝ)) := by
  have hp : (Z^xi)^order≤(1+Z^xi)^order:=
    pow_le_pow_left₀ (Real.rpow_nonneg hZ.le _) (by linarith) order
  have hh:=inv_anti₀ (pow_pos (Real.rpow_pos_of_pos hZ _) _) hp
  have he : (Z^xi)^order=Z^(xi*(order:ℝ)) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hZ.le]
  apply hh.trans_eq
  rw [he,←Real.rpow_neg hZ.le]
  congr 1
  ring

end OAI.SevenEighths.CenteredMomentNaturalRadialCutoff
