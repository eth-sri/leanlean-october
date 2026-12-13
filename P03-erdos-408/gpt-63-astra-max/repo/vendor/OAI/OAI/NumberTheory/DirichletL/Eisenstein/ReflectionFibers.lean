module

public import OAI.NumberTheory.DirichletL.GaussSum.FixedRayFibers

@[expose] public noncomputable section

namespace OAI
open scoped Topology
open Finset
open scoped Classical LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

namespace CompletedGauss
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

def mandatoryActiveEquiv (R:Finset ι) :
    {A:Finset ι // R⊆A}≃Finset {i:ι // i∉R} where
  toFun A:=A.val.subtype fun i=>i∉R
  invFun B:=⟨R∪B.image Subtype.val,Finset.subset_union_left⟩
  left_inv A:=by
    apply Subtype.ext
    ext i
    simp only [Finset.mem_union,Finset.mem_image,Finset.mem_subtype]
    constructor
    · rintro (hi|⟨j,hj,rfl⟩)
      · exact A.property hi
      · exact hj
    · intro hi
      by_cases hr:i∈R
      · exact Or.inl hr
      · exact Or.inr ⟨⟨i,hr⟩,hi,rfl⟩
  right_inv B:=by
    ext i
    simp only [Finset.mem_subtype,Finset.mem_union,Finset.mem_image]
    constructor
    · rintro (hi|⟨j,hj,hji⟩)
      · exact False.elim <| i.property hi
      · have he:j=i:=Subtype.ext hji
        simpa only [he] using hj
    · intro hi
      exact Or.inr ⟨i,hi,rfl⟩

lemma sum_mandatory_active {V:Type*} [AddCommMonoid V]
    (R:Finset ι) (F:Finset ι→V) (hz:∀A,¬R⊆A→F A=0) :
    (∑A:Finset ι,F A)=
      ∑B:Finset {i:ι // i∉R},F (R∪B.image Subtype.val) := by
  calc
    _=∑A:Finset ι,if R⊆A then F A else 0:=by
      grind
    _=∑A:{A:Finset ι // R⊆A},F A.val:=by
      rw [←Finset.sum_filter]
      exact Finset.sum_subtype (Finset.univ.filter (R⊆·)) (by simp) F
    _=_:=by
      apply Fintype.sum_equiv <| mandatoryActiveEquiv R
      intro A
      exact congrArg F (congrArg Subtype.val <| mandatoryActiveEquiv R |>.left_inv A).symm

variable (R:Finset ι) (z:ι→ℂ)

theorem inactive_weight_mandatory_active (hz:∀i∈R,z i=0) (F:Finset ι→ℂ) :
    (∑A:Finset ι,(∏i∈(Finset.univ:Finset ι)\A,z i)*F A)=
      ∑B:Finset {i:ι // i∉R},
        (∏i∈(Finset.univ:Finset ι)\(R∪B.image Subtype.val),z i)*
          F (R∪B.image Subtype.val) := by
  apply sum_mandatory_active R
  intro A hA
  have hex:∃i∈R,i∉A:=by
    by_contra! hn
    exact hA hn
  obtain ⟨i,hi,hni⟩:=hex
  rw [Finset.prod_eq_zero (by simp [hni]) <| hz i hi,zero_mul]

lemma inactive_product_complement (B:Finset {i:ι // i∉R}) :
    (∏i∈(Finset.univ:Finset ι)\(R∪B.image Subtype.val),z i)=
      ∏i∈(Finset.univ:Finset {i:ι // i∉R})\B,z i.val := by
  symm
  apply Finset.prod_bij fun i _=>i.val
  · simp_all
  · grind
  · simp_all
  simp

theorem inactive_weight_optional_active (hz:∀i∈R,z i=0) (F:Finset ι→ℂ) :
    (∑A:Finset ι,(∏i∈(Finset.univ:Finset ι)\A,z i)*F A)=
      ∑B:Finset {i:ι // i∉R},
        (∏i∈(Finset.univ:Finset {i:ι // i∉R})\B,z i.val)*
          F (R∪B.image Subtype.val) := by
  rw [inactive_weight_mandatory_active R z hz F]
  apply Finset.sum_congr rfl
  intro B hB
  rw [inactive_product_complement]

end CompletedGauss

namespace CanonicalRowCompletion
open CompletedGauss IdealMobiusDivisorSum

variable (q:ℕ)

lemma excluded_prime_dvd_row_mask (m:Eis) (F P:EisIdeal)
    (hP:P∈reflectionExcludedPrimes q) :
    P∣⟮m*excludedGenerator (reflectionExcludedPrimes q)⟯*F := by
  apply dvd_mul_of_dvd_left
  apply Ideal.dvd_iff_le.mpr
  apply Ideal.span_le.mpr
  exact Set.singleton_subset_iff.mpr <| P.mul_mem_left m <| excludedGenerator_mem _ hP

lemma residual_prime_not_excluded (m:Eis) (F I P:EisIdeal) (hP:Prime P)
    (hres:P∣rowResidualPart I (⟮m*excludedGenerator (reflectionExcludedPrimes q)⟯*F)) :
    P∉reflectionExcludedPrimes q := by
  intro hmem
  exact prime_dvd_rowResidualPart_iff _ _ P hP |>.mp hres |>.2 <| excluded_prime_dvd_row_mask q m F P hmem

lemma residual_coprime_fixed_conductor (hq:q≠0) (m:Eis) (F I:EisIdeal) :
    IsCoprime ⟮reflectionConductor q⟯
      <| rowResidualPart I <| ⟮m*excludedGenerator (reflectionExcludedPrimes q)⟯*F := by
  let Q:=⟮m*excludedGenerator (reflectionExcludedPrimes q)⟯*F
  apply IdealCoprimeSieveOperator.primeSupport_disjoint_iff
    (Ideal.span_singleton_eq_bot.not.mpr <| reflectionConductor_ne_zero q hq)
    (squarefreeResidualPart_ne_zero (rowSimplePart I) Q) |>.mp
  apply Finset.disjoint_left.mpr
  intro P hfixed hres
  have hp :=support_prime hfixed
  exact residual_prime_not_excluded q m F I P hp (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors <| Multiset.mem_toFinset.mp hres) <| reflectionConductor_prime_mem q hq P hp <| UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors <| Multiset.mem_toFinset.mp hfixed

end CanonicalRowCompletion

namespace CompletedGauss

section

def representativeRowFiber (rows:EisIdeals) (I Q:EisIdeal) : EisIdeals :=
  completedRowFiber rows Q (rowPowerfulPart I) <| rowMaskPart I Q

def reconstructFiberRow (I Q k:EisIdeal) : EisIdeal :=
  rowPowerfulPart I*rowMaskPart I Q*k

variable (rows:EisIdeals)

lemma reconstructFiberRow_of_original (I Q J:EisIdeal)
    (hJ:J∈representativeRowFiber rows I Q) (hJ0:J≠0) :
    reconstructFiberRow I Q (rowResidualPart J Q)=J := by
  obtain ⟨_,hA,hT⟩:=Finset.mem_filter.mp hJ
  rw [reconstructFiberRow,←hA,←hT]
  exact row_powerful_mask_residual_product J Q hJ0

lemma representativeRowFiber_injective (I Q:EisIdeal)
    (hrows:∀J∈rows,J≠0) :
    Set.InjOn (rowResidualPart · Q) <| representativeRowFiber rows I Q :=
  rowResidualPart_injective_on_fiber rows Q (rowPowerfulPart I) (rowMaskPart I Q) hrows

end

end CompletedGauss

end OAI
