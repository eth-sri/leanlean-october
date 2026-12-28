module

public import OAI.NumberTheory.DirichletL.Descent.FirstPhysicalFamily

public section

namespace OAI.SevenEighths.InverseMoment

open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic FirstCauchyArithmetic

open scoped Classical SchwartzMap

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [DecidableEq ι]
  (p : ι→O) (hp : ∀i,p i≠0) [∀i,(Ideal.span {p i}).IsMaximal]
  (hcop : Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i})))
  (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})

section
variable (b : CubeCoordinates ι) (C U : Finset ι) (negative : Bool) (Ψ : O→*ℂ) (m : O)

lemma canonicalCubeResidual_zero_overlap (f : O) (H)
    (hn : ¬Disjoint U (b.support∪C)) : canonicalCubeResidual p hg b C negative Ψ m f H U=0 := by
  obtain ⟨i,hi,hib⟩ := Finset.not_disjoint_iff.mp hn
  rcases Finset.mem_union.mp hib with hib|hiC
  · have hm : cubeRadical p b.support∈Ideal.span {p i} :=
      Ideal.mem_span_singleton.mpr (Finset.dvd_prod_of_mem p hib)
    have hz : rowCoprimeMask (fun i=>Ideal.span {p i}) U (cubeRadical p b.support)=0 := by
      simp only [rowCoprimeMask,ite_eq_left_iff]
      grind
    simp only [canonicalCubeResidual,originalLabelColumn,hz,mul_zero,zero_mul]
  · have hz := show finiteSquarefreeRow (fun i=>Ideal.span {p i}) hg U (OAI.FirstPassCubeLabels.aLabel p b.support (if negative = Bool.true then b.rightBit else b.leftBit) * ∏ j ∈ C, p j)=0 by
      unfold finiteSquarefreeRow
      apply Finset.prod_eq_zero hi
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show aLabel p b.support (if negative then b.rightBit else b.leftBit)* ∏j∈C,p j ∈Ideal.span {p i} from Ideal.mem_span_singleton.mpr (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem p hiC) _)),MulChar.map_zero]
    simp only [canonicalCubeResidual,originalLabelColumn,hz,zero_pow (by norm_num : 4≠0),mul_zero,zero_mul]

lemma firstCanonicalCoefficient_zero_overlap (d) (H) (x)
    (hn : ¬Disjoint U (b.support∪C)) : firstCanonicalCoefficient p hp hcop hg b C negative Ψ m d H x U=0 := by
  have hz := canonicalCubeResidual_zero_overlap p hg b C U negative Ψ m
    (ConcretePrimeRowBridge.idealGenerator x.1) H hn
  cases negative <;>
    simp only [firstCanonicalCoefficient,firstBareCubeCoefficient,Bool.false_eq_true,ite_false,ite_true,
      cubeMinusCoefficient,cubePlusCoefficient,firstPassColumnMinus,firstPassColumnPlus,hz,mul_zero]

end

variable (F : Finset ι)

lemma firstCommonIndices_membership (j) :
    j∈firstCommonIndices F ↔ j.2.1⊆F ∧ j.2.2.1⊆F\j.2.1 ∧ j.2.2.2⊆F\j.2.1 := by
  simp [firstCommonIndices]

variable (G : Finset ι)

lemma firstCommonWeight_zero_outside (C₁ C₂) (h : O)
    (hC₁ : ∀U,U⊆G → ¬U⊆F → C₁ U=0) (hC₂ : ∀U,U⊆G → ¬U⊆F → C₂ U=0)
    (j) (hj : j∈firstCommonIndices G) (hjF : j∉firstCommonIndices F) :
    firstCommonWeight p hg C₁ C₂ h j=0 := by
  rcases (firstCommonIndices_membership G j).mp hj with ⟨hd,hu,hv⟩
  by_cases hleft : j.2.1∪j.2.2.1⊆F
  · have hz := hC₂ _ (Finset.union_subset hd (hv.trans Finset.sdiff_subset)) (by grind [firstCommonIndices_membership])
    simp only [firstCommonWeight,firstCommonCoefficient,hz,mul_zero,zero_mul]
  · simp only [firstCommonWeight,firstCommonCoefficient,hC₁ _ (Finset.union_subset hd (hu.trans Finset.sdiff_subset)) hleft,mul_zero,zero_mul,star_zero]

theorem firstPhysicalCommonRows_fixed_pool (hFG : F⊆G)
    (C₁ C₂) (hC₁ : ∀U,U⊆G → ¬U⊆F → C₁ U=0)
    (hC₂ : ∀U,U⊆G → ¬U⊆F → C₂ U=0)
    (W₁ W₂) (Φ) (A₁ A₂ C R K) (d h) :
    firstPhysicalCommonRows p hg F C₁ C₂ W₁ W₂ Φ A₁ A₂ C R K d h=
      firstPhysicalCommonRows p hg G C₁ C₂ W₁ W₂ Φ A₁ A₂ C R K d h := by
  rw [firstPhysicalCommonRows_indexed,firstPhysicalCommonRows_indexed]
  exact Finset.sum_subset (by grind [firstCommonIndices_membership]) (fun j hj hn=>by
    grind [firstCommonWeight_zero_outside])
