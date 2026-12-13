module

public import OAI.NumberTheory.DirichletL.Dictionary.InverseMarkedReferenceOverlap
public import OAI.NumberTheory.DirichletL.Inversion.InitialQuotientGeometry

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialMarkedAssignedGeometry
open scoped Classical
open HeckeFamily ConcretePrimeRowBridge DetectorDictionaryInverseMarkedReference
open InverseInitialQuotientGeometry
variable {ι:Type*}[Fintype ι][DecidableEq ι]

variable (L:ι→HeckeIdeals) (J:Finset ι) (x:Assigned L J)

section
variable (i:ι)

def assignedGenerator :HeckeO:=
  if h:i∈J then idealGenerator (x ⟨i,h⟩).val else 1

variable (hi:i∈J)

omit [Fintype ι] in
 theorem assignedGenerator_mem :assignedGenerator L J x i=idealGenerator (x ⟨i,hi⟩).val:=by
  simp only [assignedGenerator,dite_eq_left hi]

omit [Fintype ι] in
 theorem assignedGenerator_span :⟮assignedGenerator L J x i⟯=(x ⟨i,hi⟩).val:=by
  rw [assignedGenerator_mem L J x i hi,span_idealGenerator]

end

omit [Fintype ι] in
 theorem assignedGenerator_ne_zero
    (hne:∀i∈J,∀P∈L i,P≠0)(i:ι)(hi:i∈J):assignedGenerator L J x i≠0:=by
  rw [assignedGenerator_mem L J x i hi]
  exact idealGenerator_ne_zero _ <| hne i hi _ (x ⟨i,hi⟩).property

omit [Fintype ι] in
 theorem assignedElement_span :
    ⟮assignedElement J (assignedGenerator L J x)⟯=assignedIdeal L J x:=by
  rw [assignedElement,FiniteGaussPhase.span_finset_prod,←Finset.prod_coe_sort]
  unfold assignedIdeal
  apply Finset.prod_congr rfl
  intro i hi
  apply assignedGenerator_span

variable (U:ℝ)

omit [Fintype ι] in
 theorem assignedGenerator_window_live (ell:ι→ℝ)(W:ι→ℝ→ℂ)
    (hW:∀i∈J,∀P∈L i,W i (𝒩 P/U^ell i)≠0):
    ∀i∈J,W i (𝒩 ⟮assignedGenerator L J x i⟯/U^ell i)≠0:=by
  intro i hi
  rw [assignedGenerator_span L J x i hi]
  grind

variable (hU:0<U) (ell:ι→ℝ)
include hU

omit [Fintype ι] [DecidableEq ι] in
 theorem assigned_ratio_product :
    𝒩 (assignedIdeal L J x)/U^assignedCenter J ell=
      ∏i:↥J,(x i |>.val.absNorm:ℝ)/U^ell i.val:=by
  simp only [assignedIdeal,map_prod,Nat.cast_prod,Finset.prod_div_distrib,
    ←Real.rpow_sum_of_pos hU,Finset.sum_coe_sort,assignedCenter]

omit [Fintype ι] [DecidableEq ι] in
 theorem assigned_ratio_interval (K:ℕ)(hK:J.card≤K)
    (hL:∀i∈J,∀P∈L i,𝒩 P/U^ell i∈Set.Icc (1:ℝ) 2):
    𝒩 (assignedIdeal L J x)/U^assignedCenter J ell∈Set.Icc (1:ℝ) ((2:ℝ)^K):=by
  rw [assigned_ratio_product L J x U hU ell]
  constructor
  · simpa only [Finset.prod_const_one] using (Finset.prod_le_prod₀ (s:=Finset.univ)
        (f:=fun _i:↥J=>(1:ℝ)) (g:=fun i=>(x i |>.val.absNorm:ℝ)/U^ell i.val)
        (fun _ _=>zero_le_one) fun i _=>hL i.val i.property _ (x i).property |>.1)
  · calc
      _ ≤ (2:ℝ)^J.card :=
        le_of_le_of_eq (Finset.prod_le_prod₀
        (fun i _=>(zero_le_one.trans (hL i.val i.property _ (x i).property).1))
        fun i _=>hL i.val i.property _ (x i).property |>.2) <| by simp
      _≤_:=pow_le_pow_right₀ (by norm_num) hK

end OAI.SevenEighths.InverseInitialMarkedAssignedGeometry
