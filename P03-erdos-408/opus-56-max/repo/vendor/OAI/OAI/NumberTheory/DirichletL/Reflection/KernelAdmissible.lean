module

public import OAI.NumberTheory.DirichletL.Reflection.PhysicalBranchMeasure

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open MeasureTheory

noncomputable section

variable (windows : Fin 4→ℝ→ℂ) (M : Fin 4→ℝ)

section
variable (hw : ∀ i y, ‖windows i y‖≤1) (hs : ∀ i y, windows i y≠0 → |y|≤M i) (a : ℂ) (ha : ‖a‖≤1)
include hw hs ha

lemma weightedKernelCoordinate_norm (i) (slope Q t q) :
    ‖a*kernelCoordinateWeight (reciprocalKernelWindows windows M i) slope Q t q‖≤1 := by
  rw [norm_mul,kernelCoordinateWeight_norm]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (reciprocalKernelWindows_norm windows M hw hs i _)

lemma weightedKernelDual_norm (Qn Qb t n b) :
    ‖a*kernelDualWeight (reciprocalKernelWindows windows M) Qn Qb t n b‖≤1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans
    (by
        have hw := (reciprocalKernelWindows_norm windows M hw hs)
        rw [kernelDualWeight,norm_mul,kernelCoordinateWeight_norm,kernelCoordinateWeight_norm]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hw _ _)).trans (hw _ _))

end

variable (a : ℂ)

lemma weightedKernelCoordinate_measurable (i) (slope Q q) :
    AEStronglyMeasurable (fun t =>
      a*kernelCoordinateWeight (reciprocalKernelWindows windows M i) slope Q t q) :=
  ((kernelCoordinateWeight_continuous _ _ _ _).const_mul a).aestronglyMeasurable

lemma weightedKernelDual_measurable (Qn Qb n b) :
    AEStronglyMeasurable (fun t =>
      a*kernelDualWeight (reciprocalKernelWindows windows M) Qn Qb t n b) := (((kernelCoordinateWeight_continuous _ _ _ _).mul
    (kernelCoordinateWeight_continuous _ _ _ _)).const_mul a).aestronglyMeasurable
