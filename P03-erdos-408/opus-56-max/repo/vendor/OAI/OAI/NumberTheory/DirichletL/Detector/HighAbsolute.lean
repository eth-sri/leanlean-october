module

public import OAI.NumberTheory.DirichletL.Detector.HighDeletion

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

open ActualEisensteinCubic CubicEisenstein ConcreteTraceCRT

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

abbrev NonzeroFrequency := {u : O // u≠0}

section
variable (z : ℂ)

section
variable (u : NonzeroFrequency)

def frequencyWeight  := (elementNorm u.val:ℂ)^(-z)

lemma frequencyWeight_norm :
    ‖frequencyWeight z u‖=‖eisEmbedding u.val‖^(-2*z.re) := by
  have hn := norm_pos_iff.mpr (eisEmbedding_ne_zero u.property)
  unfold frequencyWeight elementNorm
  rw [(eisEmbedding_norm_sq_eq_absNorm_span u.val).symm,
    Complex.norm_cpow_eq_rpow_re_of_pos (sq_pos_of_pos hn), Complex.neg_re,
    ← Real.rpow_natCast_mul hn.le 2]
  congr 1
  ring

end

theorem frequencyWeight_summable_norm (hz : 1<z.re) :
    Summable (fun u => ‖frequencyWeight z u‖) := by
  simp only [frequencyWeight_norm]
  exact (summable_embedding_rpow (-2*z.re) (by linarith)).subtype _

end

section
variable (x w z : ℂ)

section
variable (p : (Id×Id)×(Id×Id))

def highAbsoluteMajorant  :=
  ‖fullIdealWeight (x-1/2) p.1.1‖ * ‖fullIdealWeight (3*x-2) p.1.2‖ *
  ‖fullIdealWeight (w-1) p.2.1‖ * ‖fullIdealWeight (6*z) p.2.2‖

lemma highAbsoluteMajorant_nonneg :
    0≤highAbsoluteMajorant x w z p := by unfold highAbsoluteMajorant; positivity

end

lemma highAbsoluteMajorant_summable
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) : Summable (highAbsoluteMajorant x w z) := by
  have hall := ((fullIdealWeight_summable_norm (x-1/2) (by norm_num [Complex.sub_re,Complex.div_re]; linarith)).mul_of_nonneg (fullIdealWeight_summable_norm (3*x-2) (by norm_num [Complex.sub_re,Complex.mul_re]; linarith)) (fun _=>norm_nonneg _) (fun _=>norm_nonneg _)).mul_of_nonneg ((fullIdealWeight_summable_norm (w-1) (by simp only [Complex.sub_re,Complex.one_re]; linarith)).mul_of_nonneg (fullIdealWeight_summable_norm (6*z) (by norm_num [Complex.mul_re]; linarith)) (fun _=>norm_nonneg _) (fun _=>norm_nonneg _))
    (fun _=>mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun _=>mul_nonneg (norm_nonneg _) (norm_nonneg _))
  unfold highAbsoluteMajorant
  grind

end

theorem fullHighSummand_summable (S) (D) (η)
    (x w z) (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1<z.re)
    (mask : NonzeroFrequency→ℂ) (hmask : ∀u,‖mask u‖≤1) :
    Summable (fun p : NonzeroFrequency× (Id×Id)× Id×Id =>
      mask p.1 * frequencyWeight z p.1 *
        markedIdealHighSummand S D η p.1.val x w z p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ ((frequencyWeight_summable_norm z hz).mul_of_nonneg
        (highAbsoluteMajorant_summable x w z hx hw (by linarith))
        (fun _=>norm_nonneg _) (highAbsoluteMajorant_nonneg x w z))
  intro p
  rw [norm_mul,norm_mul]
  have hcoeff := (markedIdealHighSummand_norm_le S D η p.1.val x w z
    p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2).trans
    (bareIdealHighSummand_norm_le η p.1.val x w z p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
  calc
    _ ≤ 1*‖frequencyWeight z p.1‖ *highAbsoluteMajorant x w z p.2 := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right (hmask p.1) (norm_nonneg _)
      · exact hcoeff
      · exact norm_nonneg _
      · positivity
    _ = _ := by simp
