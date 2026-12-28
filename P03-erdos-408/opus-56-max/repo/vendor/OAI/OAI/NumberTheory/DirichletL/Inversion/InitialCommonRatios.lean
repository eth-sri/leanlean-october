module

public import OAI.NumberTheory.DirichletL.Inversion.InitialCommonTuples

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialCommonRatios

open InverseInitialOverlap InverseInitialKernelBridge

variable {σ:Type*} [DecidableEq σ]

variable (I : Finset σ) (q : ∀i∈I,Ideal Eis)

def survivingProduct  :=
  ∏i∈I.attach,q i.val i.property

variable (j : Ideal Eis) (hj : j≠0)
include hj

omit [DecidableEq σ] in
theorem actual_residual_product : residual (j*survivingProduct I q) j=survivingProduct I q :=
  quotient_mul_cancel hj

variable (ell : σ→ℝ)

omit [DecidableEq σ] in
theorem residual_ratio_product(Z z G)(hZ:0<Z)
    (hell:∑i∈I,ell i=z-G) :
    (residual (j*survivingProduct I q) j).absNorm /Z^(z-G)=
      ∏i∈I.attach,((q i.val i.property).absNorm:ℝ)/Z^ ell i.val := by
  rw [actual_residual_product I q j hj,Finset.prod_div_distrib, show ∏i∈I.attach,Z^ ell i.val =Z^(z-G) by
      rw [←Real.rpow_sum_of_pos hZ, Finset.sum_attach,hell]]
  congr 1
  simp only [survivingProduct,map_prod,Nat.cast_prod]

omit [DecidableEq σ] in
theorem original_residual_window(W)(Z r z G)(hZ:0<Z)
    (hell:∑i∈I,ell i=z-G)(c:Ideal Eis) :
    residualOverlapWindow (j*survivingProduct I q) j W Z z G
      ((c.absNorm:ℝ)/Z^(r+z-2*G))=
      W ((j.absNorm:ℝ)/Z^G *((c.absNorm:ℝ)/Z^(r+z-2*G))/
        ∏i∈I.attach,((q i.val i.property).absNorm:ℝ)/Z^ ell i.val) := by
  unfold residualOverlapWindow
  grind [residual_ratio_product]
