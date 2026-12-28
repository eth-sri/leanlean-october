module

public import OAI.NumberTheory.DirichletL.Moments.ReflectedAnnuli
public import OAI.NumberTheory.DirichletL.Moments.ReflectionDeletion

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentReflectedSeries

open HeckeFamily CenteredMomentSectorLocalization

local notation "NI" => UnrestrictedIdealReindex.NonzeroIdeal

variable (η : Character) (F : ℝ→ℂ) (Y : ℝ) (I : NI) (n : ℤ)

def dyadicIdealTerm  :=
  idealCoeff η I.val* dyadicWeight n (I.val.absNorm /Y) *F (I.val.absNorm /Y)

lemma dyadicIdealTerm_norm :
    ‖dyadicIdealTerm η F Y I n‖=
      dyadicWeight n (I.val.absNorm /Y)*‖idealCoeff η I.val*F (I.val.absNorm /Y)‖ := by
  unfold dyadicIdealTerm
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (dyadicWeight_bounds _ _).1,norm_mul]
  ring
