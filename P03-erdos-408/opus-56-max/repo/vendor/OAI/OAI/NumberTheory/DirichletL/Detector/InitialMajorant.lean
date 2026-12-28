module

public import OAI.NumberTheory.DirichletL.Detector.MellinGuarded
public import OAI.NumberTheory.DirichletL.Detector.RowAnalytic
public import OAI.NumberTheory.DirichletL.Detector.MellinBoundary

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

open ProbeRow

attribute [local fun_prop] fullIdealWeight_continuous

local notation "O" => ActualEisensteinCubic.O

abbrev FullHighIndex := NonzeroFrequency× (Ideal O×Ideal O)× Ideal O×Ideal O

section
variable (σ υ ξ : ℝ) (p : FullHighIndex)

def initialHighMajorant  :=
  ‖frequencyWeight ξ p.1‖*highAbsoluteMajorant σ υ ξ p.2

lemma initialHighMajorant_nonneg :
    0≤ initialHighMajorant σ υ ξ p := mul_nonneg (norm_nonneg _) (highAbsoluteMajorant_nonneg _ _ _ _)

end

lemma frequencyWeight_norm_eq_of_re (z z') (h : z.re=z'.re) (H) :
    ‖frequencyWeight z H‖=‖frequencyWeight z' H‖ := by simp only [frequencyWeight_norm,h]

lemma highAbsoluteMajorant_eq_of_re (x w z x' w' z')
    (hx : x.re=x'.re) (hw : w.re=w'.re) (hz : z.re=z'.re)
    (p) :
    highAbsoluteMajorant x w z p=highAbsoluteMajorant x' w' z' p := by
  unfold highAbsoluteMajorant
  rw [fullIdealWeight_norm_eq_of_re (x-1/2) (x'-1/2) (by simp [hx]),
    fullIdealWeight_norm_eq_of_re (3*x-2) (3*x'-2) (by simp [hx]),
    fullIdealWeight_norm_eq_of_re (w-1) (w'-1) (by simp [hw]),
    fullIdealWeight_norm_eq_of_re (6*z) (6*z') (by simp [hz])]

variable (S : Finset (Ideal O)) (D : Ideal O) (η : HeckeFamily.Character) (mask : NonzeroFrequency→ℂ)

def fullHighCoefficient (x w z) (p : FullHighIndex)  :=
  mask p.1*frequencyWeight z p.1*
    markedIdealHighSummand S D η p.1.val x w z p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2

lemma fullHighCoefficient_norm_le (hm : ∀H,‖mask H‖≤1) (x w z)
    (σ υ ξ) (hx : x.re=σ) (hw : w.re=υ) (hz : z.re=ξ) (p) :
    ‖fullHighCoefficient S D η mask x w z p‖≤ initialHighMajorant σ υ ξ p := by
  unfold fullHighCoefficient
  rw [norm_mul,norm_mul]
  have hb := (markedIdealHighSummand_norm_le S D η p.1.val x w z p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2).trans
    (bareIdealHighSummand_norm_le η p.1.val x w z p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
  calc
    _ ≤ 1*‖frequencyWeight z p.1‖ *highAbsoluteMajorant x w z p.2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hm _) (norm_nonneg _)) hb (norm_nonneg _) (by positivity)
    _ = initialHighMajorant σ υ ξ p := by
      rw [one_mul,frequencyWeight_norm_eq_of_re z (ξ:ℂ) hz,
        highAbsoluteMajorant_eq_of_re x w z σ υ (ξ:ℂ) hx hw hz]
      rfl

lemma fullHighCoefficient_continuous (p) :
    Continuous (fun q : (ℂ × ℂ) × ℂ => fullHighCoefficient S D η mask q.1.1 q.1.2 q.2 p) := by
  unfold fullHighCoefficient frequencyWeight markedIdealHighSummand bareIdealHighSummand
  have hc : Continuous (fun q : (ℂ × ℂ) × ℂ => (elementNorm p.1.val:ℂ)^(-q.2)) :=
    continuous_snd.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (elementNorm_pos _ p.1.property).ne'))
  fun_prop
