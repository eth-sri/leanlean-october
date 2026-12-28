module

public import OAI.NumberTheory.DirichletL.Dictionary.InverseMarkedReferenceProducts
public import OAI.NumberTheory.DirichletL.Inversion.InitialQuotientGeometry

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialMarkedAssignedGeometry

open HeckeFamily ConcretePrimeRowBridge DetectorDictionaryInverseMarkedReference InverseInitialQuotientGeometry

local notation "O"=>HeckeFamily.O

variable {ι:Type*}[Fintype ι][DecidableEq ι]

variable (L : ι→Finset (Ideal O)) (J : Finset ι) (x : Assigned L J)

section
variable (i : ι)

def assignedGenerator:O:=
  if h:i∈J then idealGenerator (x ⟨i,h⟩).val else 1

section
variable (hi : i∈J)

omit [Fintype ι] in
 theorem assignedGenerator_mem:assignedGenerator L J x i=idealGenerator (x ⟨i,hi⟩).val:=by
  simp only [assignedGenerator,dite_eq_left hi]

omit [Fintype ι] in
 theorem assignedGenerator_span:Ideal.span {assignedGenerator L J x i}=(x ⟨i,hi⟩).val:=by
  rw [assignedGenerator_mem L J x i hi,span_idealGenerator]

end

end

omit [Fintype ι] [DecidableEq ι] in
 theorem assigned_ratio_interval
    (U)(hU:0<U)(ell)(K)(hK:J.card≤K)
    (hL:∀i∈J,∀P∈L i, (P.absNorm:ℝ)/U^ ell i ∈Set.Icc 1 2):
    (Ideal.absNorm (assignedIdeal L J x):ℝ)/U^ assignedCenter J ell ∈Set.Icc 1 (2 ^K) :=by
  rw [show (Ideal.absNorm (assignedIdeal L J x):ℝ)/U^ assignedCenter J ell = ∏i:↥J,((x i).val.absNorm:ℝ)/U^ ell i.val by
      simp only [assignedIdeal,map_prod,Nat.cast_prod,Finset.prod_div_distrib,
        ←Real.rpow_sum_of_pos hU,Finset.sum_coe_sort,assignedCenter]]
  constructor
  · simpa  using Finset.prod_le_prod₀ (s:=Finset.univ)
            (f:=fun _i=>1) (g:=fun i=> (x i).val.absNorm /U^ ell i.val)
            (fun _ _=>zero_le_one) (fun i _=>(hL i.val i.property _ (x i).property).1)
  · calc
      _≤_:=Finset.prod_le_prod₀
        (fun i _=>(zero_le_one.trans (hL i.val i.property _ (x i).property).1))
        (fun i _=>(hL i.val i.property _ (x i).property).2)
      _=_:=by simp
      _≤_:=pow_le_pow_right₀ (by norm_num) hK
