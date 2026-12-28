module

public import OAI.NumberTheory.DirichletL.Descent.FirstNominal
public import OAI.NumberTheory.DirichletL.Descent.Basic

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

theorem firstRootScale_rpow (Z) (hZ : 0 < Z) (s : Fin 9 → ℝ) :
    firstRootScale (fun i => Z^ s i) = Z^(s 3+s 4/2+s 5+s 7/2+s 8/2) := by
  have hs (x : ℝ) : Real.sqrt (Z^x) = Z^(x/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hZ.le]
    congr 1
    ring
  unfold firstRootScale
  rw [hs,hs,hs,← Real.rpow_add hZ,← Real.rpow_add hZ,← Real.rpow_add hZ,← Real.rpow_add hZ]

section
variable (M r ell V δ : ℝ)

def firstKappa (A B R)  := M-2*r-2*ell-V-δ+A+B-R/2

def firstPhysicalHeight (B j)  := 2*r-2*B-M+4*ell+2*V+δ-j

def secondLambda (A B j t g θ)  :=
  firstPhysicalHeight M r ell V δ B j - θ - (r-A-B-t-g)

end

def secondCount (ell R j t g θ : ℝ)  := ell+R/2-j+t+g-θ

def secondFormalColumn (r A B t g v : ℝ)  := r-A-B-t-g-v

def secondFormalLabel (B θ v j : ℝ)  := B+θ+v+j

section
variable (Z : ℝ) (hZ : 0 < Z) (M r ell V δ : ℝ)
include hZ

theorem first_physical_scalar (A₁ A₂ B R t h) :
    Z^(-r-2*ell-V) * Z^M /
      firstRootScale (fun i => Z^ ![A₁,A₂,B,δ,R,t,h,r-A₁-B-t,r-A₂-B-t] i) =
    Z^((firstKappa M r ell V δ A₁ B R+firstKappa M r ell V δ A₂ B R)/2) := by
  rw [firstRootScale_rpow Z hZ,←Real.rpow_add hZ,←Real.rpow_sub hZ]
  congr 1
  norm_num [firstKappa]
  ring

theorem second_physical_scalar (A B j t g θ v η τ) :
    Z^(firstPhysicalHeight M r ell V δ B j+12*η+τ) /
      (Z^θ*Z^v*Z^ secondFormalColumn r A B t g v) * Real.exp (6*(η*Real.log Z)) =
    Z^(secondLambda M r ell V δ A B j t g θ+18*η+τ) := by
  rw [show Real.exp (6*(η*Real.log Z)) = Z^(6*η) by
      rw [Real.rpow_def_of_pos hZ]
      congr 1
      ring,←Real.rpow_add hZ,←Real.rpow_add hZ,←Real.rpow_sub hZ,←Real.rpow_add hZ]
  congr 1
  unfold secondLambda secondFormalColumn
  ring

end

theorem physical_prefactor_identity (M r ell V δ A B R j t g θ v) :
    firstKappa M r ell V δ A B R + secondLambda M r ell V δ A B j t g θ +
      secondCount ell R j t g θ +
      2*(secondFormalColumn r A B t g v+secondFormalLabel B θ v j) = r+3*ell+V := by
  unfold firstKappa secondLambda firstPhysicalHeight secondCount secondFormalColumn secondFormalLabel
  ring
