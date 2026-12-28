module

public import OAI.NumberTheory.DirichletL.Detector.HighSeries

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

open ActualEisensteinCubic ProbeCompleted

local notation "Id" => Ideal O

variable (S : Finset Id) (D : Id)

def highIdealMask (I J K L)  :=
  completedMask S D I J *
    (if ∀ P∈S,¬P∣K then 1 else 0) * if ∀ P∈S,¬P∣L then 1 else 0

variable (η : HeckeFamily.Character) (u : O) (x w z : ℂ)

section
variable (I J K L : Id)

def markedIdealHighSummand  :=
  highIdealMask S D I J K L * bareIdealHighSummand η u x w z I J K L

lemma markedIdealHighSummand_norm_le :
    ‖markedIdealHighSummand S D η u x w z I J K L‖≤‖bareIdealHighSummand η u x w z I J K L‖ := by
  rw [markedIdealHighSummand,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (by
      unfold highIdealMask
      split_ifs <;> simp only [mul_one,mul_zero,norm_zero]
      · exact completedMask_norm_le_one S D I J
      all_goals norm_num)

end

theorem markedIdealHighSummand_summable (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    Summable (fun p : (Id×Id)× Id×Id =>
      markedIdealHighSummand S D η u x w z p.1.1 p.1.2 p.2.1 p.2.2) := by
  apply Summable.of_norm
  exact Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
    (fun p=>markedIdealHighSummand_norm_le S D η u x w z p.1.1 p.1.2 p.2.1 p.2.2)
    (bareIdealHighSummand_summable η u x w z hx hw hz).norm

def markedIdealHighSeries  :=
  ∑' p : (Id×Id)× Id×Id, markedIdealHighSummand S D η u x w z p.1.1 p.1.2 p.2.1 p.2.2
