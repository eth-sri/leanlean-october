module

public import OAI.NumberTheory.DirichletL.GaussSum.FixedRayFibers

@[expose] public noncomputable section

namespace OAI

open AddChar Finset Complex ShortDraftLatticeCount NumberField Set

namespace CompletedGauss

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

def mandatoryActiveEquiv (R:Finset ι) :
    {A:Finset ι // R⊆A}≃Finset {i:ι // i∉R} where
  toFun A:=A.val.subtype (fun i=>i∉R)
  invFun B:=⟨R∪B.image Subtype.val,Finset.subset_union_left⟩
  left_inv A:=by
    apply Subtype.ext
    ext i
    simp only [Finset.mem_union,Finset.mem_image,Finset.mem_subtype]
    constructor
    · grind
    · intro hi
      by_cases hr:i∈R
      · exact Or.inl hr
      · exact Or.inr ⟨⟨i,hr⟩,hi,rfl⟩
  right_inv B:=by
    grind

lemma sum_mandatory_active {V } [AddCommMonoid V]
    (R) (F:Finset ι→V) (hz:∀A,¬R⊆A→F A=0) :
    ∑A:Finset ι,F A =
      ∑B:Finset {i:ι // i∉R},F (R∪B.image Subtype.val) := by
  calc
    _=∑A:Finset ι,if R⊆A then F A else 0:=by
      grind
    _=∑A:{A:Finset ι // R⊆A},F A.val:=by
      rw [←Finset.sum_filter]
      exact Finset.sum_subtype (Finset.univ.filter (fun A:Finset ι=>R⊆A)) (by simp) F
    _=_:=by
      apply Fintype.sum_equiv (mandatoryActiveEquiv R)
      intro A
      exact congrArg F (congrArg Subtype.val ((mandatoryActiveEquiv R).left_inv A)).symm

variable (R : Finset ι) (z : ι→ℂ)

lemma inactive_product_complement
    (B) :
    ∏i∈ Finset.univ \(R∪B.image Subtype.val),z i =
      ∏i∈(Finset.univ:Finset {i:ι // i∉R})\B,z i.val := by
  symm
  apply Finset.prod_bij (fun i _=>i.val)
  · grind
  · grind
  · intro i hi
    refine ⟨⟨i,fun h=>((Finset.mem_sdiff.mp hi).2) (Finset.mem_union_left _ h)⟩,?_,rfl⟩
    grind
  simp

theorem inactive_weight_optional_active
    (hz:∀i∈R,z i=0) (F:Finset ι→ℂ) :
    ∑A:Finset ι,(∏i∈(Finset.univ:Finset ι)\A,z i)*F A =
      ∑B:Finset {i:ι // i∉R},
        (∏i∈(Finset.univ:Finset {i:ι // i∉R})\B,z i.val)*
          F (R∪B.image Subtype.val) := by
  rw [show ∑A:Finset ι,(∏i∈(Finset.univ:Finset ι)\A,z i)*F A = ∑B:Finset {i:ι // i∉R}, (∏i∈(Finset.univ:Finset ι)\(R∪B.image Subtype.val),z i)* F (R∪B.image Subtype.val) by
      apply sum_mandatory_active R
      intro A hA
      obtain ⟨i,hi,hni⟩:=show ∃i∈R,i∉A by grind
      rw [Finset.prod_eq_zero (by grind) (hz i hi),zero_mul]]
  apply Finset.sum_congr rfl
  intro B hB
  rw [inactive_product_complement]

end CompletedGauss

namespace CanonicalRowCompletion

open CompletedGauss

variable (q : ℕ) (m : Eis) (F : Ideal Eis)

lemma excluded_prime_dvd_row_mask (P)
    (hP:P∈reflectionExcludedPrimes q) :
    P∣Ideal.span {m*excludedGenerator (reflectionExcludedPrimes q)}*F := by
  apply dvd_mul_of_dvd_left
  apply Ideal.dvd_iff_le.mpr
  apply Ideal.span_le.mpr
  exact Set.singleton_subset_iff.mpr (P.mul_mem_left m (excludedGenerator_mem _ hP))

lemma residual_prime_not_excluded (I P : Ideal Eis) (hP:Prime P)
    (hres:P∣rowResidualPart I (Ideal.span {m*excludedGenerator (reflectionExcludedPrimes q)}*F)) :
    P∉reflectionExcludedPrimes q := by
  intro hmem
  exact (((prime_dvd_rowResidualPart_iff _ _ P hP).mp hres).2) (excluded_prime_dvd_row_mask q m F P hmem)

end CanonicalRowCompletion

namespace CompletedGauss

def representativeRowFiber (rows:Finset (Ideal Eis)) (I Q:Ideal Eis) : Finset (Ideal Eis) :=
  completedRowFiber rows Q (rowPowerfulPart I) (rowMaskPart I Q)

def reconstructFiberRow (I Q k:Ideal Eis) : Ideal Eis :=
  rowPowerfulPart I*rowMaskPart I Q*k

lemma reconstructFiberRow_of_original (rows) (I Q J)
    (hJ:J∈representativeRowFiber rows I Q) (hJ0:J≠0) :
    reconstructFiberRow I Q (rowResidualPart J Q)=J := by
  obtain ⟨_,hA,hT⟩:=Finset.mem_filter.mp hJ
  rw [reconstructFiberRow,←hA,←hT]
  exact row_powerful_mask_residual_product J Q hJ0
