module

public import OAI.NumberTheory.DirichletL.PrimeRows.FixedIntegral

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily

section

variable {K : ℕ} (Z : ℝ) (hZ : 0<Z) (length : Fin K→ℝ)
include hZ

lemma selected_scale_power (r : ℝ) :
    (∏i,(Z^length i)^r)=Z^((∑i,length i)*r) := by
  simp_rw [←Real.rpow_mul hZ.le]
  rw [Finset.sum_mul,Real.rpow_sum_of_pos hZ]

lemma physical_scale_power (lx ly σ υ r : ℝ) :
    (∏i,(Z^length i)^r)*((Z^lx)^(1/2-r)*Z^(σ+r-1)*(Z^ly)^(υ-1))=
      Z^(σ-1+lx/2+ly*(υ-1)+(1-lx+∑i,length i)*r) := by
  rw [selected_scale_power Z hZ]
  simp_rw [←Real.rpow_mul hZ.le]
  rw [←Real.rpow_add hZ,←Real.rpow_add hZ,←Real.rpow_add hZ]
  congr 1
  ring

variable (hlength : ∑i,length i=(1/6:ℝ))
include hlength

lemma small_source_scale (β e : ℝ) :
    (∏i,(Z^length i) ^ᵣ (17/50))*
      ((Z ^ᵣ (17/48))^(1/2-(17/50:ℝ))*Z^(β+8*e+(17/50:ℝ)-1)*
        (Z ^ᵣ (23/48))^((1/2:ℝ)-1))=Z^(β-11/16-79/800+8*e) := by
  rw [physical_scale_power Z hZ,hlength]
  congr 1
  ring

lemma large_source_scale (b : ℝ) :
    (∏i,(Z^length i)^b)*
      ((Z ^ᵣ (17/48))^(1/2-b)*Z^(2+b-1)*(Z ^ᵣ (23/48))^((2:ℝ)-1))=
      Z^((53/32:ℝ)+(13/16:ℝ)*b) := by
  rw [physical_scale_power Z hZ,hlength]
  congr 1
  ring

end
open scoped Classical
open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeMellinBoundary

def absolutePhysicalDyadIntegral {K : ℕ}
    (S : HeckeIdeals) (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal)
    (η : Character) (R : Finset FreeRow) (T : Fin K→Finset PrimeIdeal)
    (hT : ∀i P,P∈T i→P.val∉S) (W : Fin K→ℝ→ℂ) (Yp : Fin K→ℝ)
    (W0 W1 : 𝒮ℂ) (X Y Z σ υ r : ℝ) : ℝ :=
  ∫p : HeightSpace,‖sourceMellinWeight W0 W1 X Y Z ((σ:ℂ)+p.1.1*Complex.I)
    ((υ:ℂ)+p.2*Complex.I) <| (r:ℂ)+p.1.2*Complex.I‖*
      physicalDyadNorm S hS hmax η R T hT W Yp ((σ:ℂ)+p.1.1*Complex.I)
        ((υ:ℂ)+p.2*Complex.I) ((r:ℂ)+p.1.2*Complex.I) ∂heightMeasure

end OAI.SevenEighths.ProbeHighRowFamily
