module

public import OAI.NumberTheory.DirichletL.Dictionary.InverseMarkedPadding

@[expose] public noncomputable section

namespace OAI.SevenEighths.DetectorDictionaryInverseMarkedReference
open scoped Classical
open HeckeFamily IdealMobiusDivisorSum UniqueFactorizationMonoid InverseInitialConjugateEnergy
open InverseInitialPoissonBridge
variable {ι:Type*}[Fintype ι][DecidableEq ι]

section
variable (P:ι→HeckeIdeal) (hP:∀i,Prime <| P i)
include hP

omit [DecidableEq ι] in
theorem tuple_product_squarefree
    (hinj:Function.Injective P) : Squarefree <| ∏i,P i := by
  have hs:∀Q∈Finset.univ.image P,Prime Q := by
    intro Q hQ
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hQ
    exact hP i
  have he:(∏Q∈Finset.univ.image P,Q)=∏i,P i :=
    Finset.prod_image fun i hi j hj h=>hinj h
  rw [←he]
  exact InverseInitialExcludedPolynomial.prime_product_squarefree _ hs

omit [DecidableEq ι] in
theorem tuple_product_support
    (_hinj:Function.Injective P) : primeSupport (∏i,P i)=Finset.univ.image P := by
  have hn:(∏i,P i)≠0:=Finset.prod_ne_zero_iff.mpr fun i hi=>hP i |>.ne_zero
  ext Q
  rw [primeSupport,Multiset.mem_toFinset,mem_normalizedFactors_iff hn,Finset.mem_image]
  constructor
  · rintro ⟨hQ,hd⟩
    obtain ⟨i,hi,hd⟩:=hQ.dvd_finsetProd_iff P |>.mp hd
    exact ⟨i,hi,associated_iff_eq.mp (hQ.associated_of_dvd (hP i) hd) |>.symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨hP i,Finset.dvd_prod_of_mem P hi⟩

variable (hinj:Function.Injective P)
include hinj

omit [DecidableEq ι] in
theorem tuple_divisors_eq_subsets :
    idealDivisors (∏i,P i)=Finset.univ.powerset.image (∏i∈·,P i) := by
  have hs:=tuple_product_squarefree P hP hinj
  rw [←show (idealDivisors <| ∏i,P i).filter Squarefree=idealDivisors (∏i,P i) by
    apply Finset.filter_eq_self.mpr
    intro J hJ
    exact hs.squarefree_of_dvd <| mem_idealDivisors hs.ne_zero |>.mp hJ,squarefree_divisors_eq_image _ hs.ne_zero,tuple_product_support P hP hinj,
    Finset.powerset_image,Finset.image_image]
  congr 1
  funext J
  exact Finset.prod_image fun i hi j hj h=>hinj h

omit [Fintype ι] in
theorem tuple_subset_product_injective : Function.Injective (∏i∈·,P i) := by
  let :=fun i=>Ideal.isPrime_of_prime (hP i) |>.isMaximal (hP i).ne_zero
  exact FirstCauchyArithmetic.family_product_injective P hinj

theorem sum_tuple_divisors (f:HeckeIdeal→ℂ) :
    (∑j∈idealDivisors <| ∏i,P i,f j)=∑J∈Finset.univ.powerset,f (∏i∈J,P i) := by
  rw [tuple_divisors_eq_subsets P hP hinj,Finset.sum_image
    fun J hJ K hK he=>tuple_subset_product_injective P hP hinj he]

end

theorem originalTotal_slot_subsets (S:HeckeIdeals)
    (P:ι→HeckeIdeal)(hP:∀i,Prime <| P i)(hinj:Function.Injective P)
    (η:HeckeIdeal→*ℂ)(a:HeckeIdeal→ℂ)(W:ℝ→ℂ)(Z r z:ℝ)(hZ:0<Z)(u:HeckeO) :
    originalTotalPolynomial S (∏i,P i) η a W Z r z u=
      ∑J∈Finset.univ.powerset,
        originalFixedPolynomial S (∏i,P i) (∏i∈J,P i) η a W Z r z u := by
  rw [originalTotalPolynomial_eq_sectors S (tuple_product_squarefree P hP hinj)
    η a W hZ r z fun _=>0,sum_tuple_divisors P hP hinj]

section
variable (L:ι→HeckeIdeals)

abbrev Tuple := ∀i,↥(L i)

section
variable (J:Finset ι)

abbrev Assigned := ∀i:↥J,↥(L i.val)
abbrev Remaining := ∀i:{i:ι // i∉J},↥(L i.val)

def joinTuple (x:Assigned L J)(y:Remaining L J) : Tuple L :=
  Equiv.piEquivPiSubtypeProd (fun i=>i∈J) (fun i=>↥(L i)) |>.symm (x,y)

theorem sum_tuple_split (f:Tuple L→ℂ) :
    (∑q:Tuple L,f q)=∑x:Assigned L J,∑y:Remaining L J,f (joinTuple L J x y) := by
  rw [←(Equiv.piEquivPiSubtypeProd (·∈J) fun i=>↥(L i)).symm.sum_comp]
  exact Fintype.sum_prod_type _

end

theorem sum_tuple_original (f:(ι→HeckeIdeal)→ℂ) :
    (∑q:Tuple L,f (fun i=>q i |>.val))=∑q∈Fintype.piFinset L,f q := by
  symm
  apply Finset.sum_bij fun q hq i=>⟨q i,Fintype.mem_piFinset.mp hq i⟩
  · intro q hq
    exact Finset.mem_univ _
  · intro q hq r hr he
    funext i
    exact congrArg Subtype.val <| congrFun he i
  · grind
  simp

theorem tuple_injective
    (hdis:((Finset.univ:Finset ι):Set ι).PairwiseDisjoint L)(q:Tuple L) :
    Function.Injective fun i=>q i |>.val := by
  intro i j he
  by_contra hij
  exact Finset.disjoint_left.mp (hdis (Finset.mem_univ i) (Finset.mem_univ j) hij)
    (q i).property <| by simp [*]

end

section
variable (S:HeckeIdeals) (L:ι→HeckeIdeals) (hprime:∀i,∀P∈L i,Prime P)
  (hdis:((Finset.univ:Finset ι):Set ι).PairwiseDisjoint L) (coeff:ι→HeckeIdeal→ℂ) (η:HeckeIdeal→*ℂ)
  (a:HeckeIdeal→ℂ) (W:ℝ→ℂ) (Z r z:ℝ) (hZ:0<Z) (u:HeckeO)
include hprime hdis hZ

theorem original_selected_subset_sum :
    (∑q:Tuple L,(∏i,coeff i (q i).val)*
      originalTotalPolynomial S (∏i,(q i).val) η a W Z r z u)=
    ∑J∈Finset.univ.powerset,∑q:Tuple L,(∏i,coeff i (q i).val)*
      originalFixedPolynomial S (∏i,(q i).val) (∏i∈J,(q i).val) η a W Z r z u := Eq.trans (by
      apply Finset.sum_congr rfl
      intro q hq
      rw [originalTotal_slot_subsets S _ (fun i=>hprime i _ (q i).property)
        (tuple_injective L hdis q) η a W Z r z hZ u,Finset.mul_sum])
    Finset.sum_comm

theorem original_selected_grouped :
    (∑q:Tuple L,(∏i,coeff i (q i).val)*
      originalTotalPolynomial S (∏i,(q i).val) η a W Z r z u)=
    ∑J∈Finset.univ.powerset,∑x:Assigned L J,∑y:Remaining L J,
      (∏i,coeff i (joinTuple L J x y i).val)*
        originalFixedPolynomial S (∏i,(joinTuple L J x y i).val)
          (∏i∈J,(joinTuple L J x y i).val) η a W Z r z u := by
  rw [original_selected_subset_sum S L hprime hdis coeff η a W Z r z hZ u]
  apply Finset.sum_congr rfl
  intro J hJ
  exact sum_tuple_split L J _

end

section
variable (L:ι→HeckeIdeals)

section
variable (J:Finset ι)

def assignedIdeal (x:Assigned L J) : HeckeIdeal :=
  ∏i:↥J,(x i).val

def remainingIdeal (y:Remaining L J) : HeckeIdeal :=
  ∏i:{i:ι // i∉J},(y i).val

variable (x:Assigned L J) (y:Remaining L J)

omit [Fintype ι] in
@[simp] theorem joinTuple_assigned (i:↥J) : joinTuple L J x y i.val=x i := by
  simp [joinTuple,Equiv.piEquivPiSubtypeProd_symm_apply,i.property]

omit [Fintype ι] in
@[simp] theorem joinTuple_remaining (i:{i:ι // i∉J}) : joinTuple L J x y i.val=y i := by
  simp [joinTuple,Equiv.piEquivPiSubtypeProd_symm_apply,i.property]

omit [Fintype ι] in
theorem joinTuple_assigned_product :
    (∏i∈J,(joinTuple L J x y i).val)=assignedIdeal L J x := by
  rw [←Finset.prod_coe_sort J fun i=>joinTuple L J x y i |>.val]
  simp only [joinTuple_assigned,assignedIdeal]

theorem joinTuple_product :
    (∏i,(joinTuple L J x y i).val)=assignedIdeal L J x*remainingIdeal L J y := by
  have he := (Fintype.prod_subtype_mul_prod_subtype (·∈J)
      fun i=>joinTuple L J x y i |>.val).symm
  simp only [joinTuple_assigned,joinTuple_remaining] at he
  convert he using 1
  try simp only [assignedIdeal,remainingIdeal]
  congr 2
  ext i
  simp

theorem joinTuple_coefficient_product (coeff:ι→HeckeIdeal→ℂ) :
    (∏i,coeff i (joinTuple L J x y i).val)=
      (∏i:↥J,coeff i.val (x i).val)*(∏i:{i:ι // i∉J},coeff i.val (y i).val) := by
  have he := (Fintype.prod_subtype_mul_prod_subtype (·∈J)
      fun i=>coeff i (joinTuple L J x y i).val).symm
  simp only [joinTuple_assigned,joinTuple_remaining] at he
  convert he using 1
  congr 2
  ext i
  simp

end

omit [Fintype ι] [DecidableEq ι] in
theorem assignedIdeal_ne_zero (hprime:∀i,∀P∈L i,Prime P)
    (J:Finset ι)(x:Assigned L J) : assignedIdeal L J x≠0 :=
  Finset.prod_ne_zero_iff.mpr fun i _hi=>hprime i.val _ (x i).property |>.ne_zero

end

theorem original_selected_grouped_products (S:HeckeIdeals)
    (L:ι→HeckeIdeals)(hprime:∀i,∀P∈L i,Prime P)
    (hdis:((Finset.univ:Finset ι):Set ι).PairwiseDisjoint L)(coeff:ι→HeckeIdeal→ℂ)
    (η:HeckeIdeal→*ℂ)(a:HeckeIdeal→ℂ)(W:ℝ→ℂ)(Z r z:ℝ)(hZ:0<Z)(u:HeckeO) :
    (∑q:Tuple L,(∏i,coeff i (q i).val)*
      originalTotalPolynomial S (∏i,(q i).val) η a W Z r z u)=
    ∑J∈Finset.univ.powerset,∑x:Assigned L J,
      (∏i:↥J,coeff i.val (x i).val)*
      ∑y:Remaining L J,(∏i:{i:ι // i∉J},coeff i.val (y i).val)*
        originalFixedPolynomial S (assignedIdeal L J x*remainingIdeal L J y)
          (assignedIdeal L J x) η a W Z r z u := by
  rw [original_selected_grouped S L hprime hdis coeff η a W Z r z hZ u]
  apply Finset.sum_congr rfl
  intro J hJ
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  rw [joinTuple_coefficient_product,joinTuple_product,joinTuple_assigned_product]
  ring

open InverseInitialOverlap CanonicalRowCompletion

def remainingResidual (S:HeckeIdeals)(L:ι→HeckeIdeals)(J:Finset ι)
    (x:Assigned L J)(coeff:ι→HeckeIdeal→ℂ)(η:HeckeIdeal→*ℂ)(a:HeckeIdeal→ℂ)
    (W:ℝ→ℂ)(Z r z G:ℝ)(u:HeckeO) : ℂ :=
  ∑y:Remaining L J,star ((∏i:{i:ι // i∉J},coeff i.val (y i).val)*
    (moebius <| remainingIdeal L J y:ℂ))*
    conjugatedResidual S (assignedIdeal L J x*remainingIdeal L J y)
      (assignedIdeal L J x) η a W Z r z G u

theorem assigned_remaining_squarefree (L:ι→HeckeIdeals)
    (hprime:∀i,∀P∈L i,Prime P)
    (hdis:((Finset.univ:Finset ι):Set ι).PairwiseDisjoint L)
    (J:Finset ι)(x:Assigned L J)(y:Remaining L J) :
    Squarefree <| assignedIdeal L J x*remainingIdeal L J y := by
  rw [←joinTuple_product]
  exact tuple_product_squarefree _ (fun i=>hprime i _ (joinTuple L J x y i).property)
    <| tuple_injective L hdis _

variable (S:HeckeIdeals) (L:ι→HeckeIdeals) (hprime:∀i,∀P∈L i,Prime P)
  (hdis:((Finset.univ:Finset ι):Set ι).PairwiseDisjoint L)
include hprime hdis

theorem assigned_source_eq_remainingResidual
    (J:Finset ι)(x:Assigned L J)(coeff:ι→HeckeIdeal→ℂ)
    (η:HeckeIdeal→*ℂ)(a:HeckeIdeal→ℂ)(W:ℝ→ℂ)(Z r z G:ℝ)(hZ:0<Z)(u:HeckeO) :
    (∑y:Remaining L J,(∏i:{i:ι // i∉J},coeff i.val (y i).val)*
      originalFixedPolynomial S (assignedIdeal L J x*remainingIdeal L J y)
        (assignedIdeal L J x) η a W Z r z u)=
    (moebius <| assignedIdeal L J x:ℂ)*(Z^(-G):ℝ)*η (assignedIdeal L J x)^2*
      (idealRowHom u <| assignedIdeal L J x)^2*
      star (remainingResidual S L J x coeff η a W Z r z G u) := by
  unfold remainingResidual
  simp only [star_sum,star_mul,star_star,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  rw [originalFixedPolynomial_eq_conjugatedResidual S
    (assigned_remaining_squarefree L hprime hdis J x y) (dvd_mul_right _ _) η a W hZ r z G,
    InverseInitialOverlap.residual,quotient_mul_cancel <| assignedIdeal_ne_zero L hprime J x]
  ring

theorem original_selected_overlap (coeff:ι→HeckeIdeal→ℂ)
    (η:HeckeIdeal→*ℂ)(a:HeckeIdeal→ℂ)(W:ℝ→ℂ)(Z r z:ℝ)(G:Finset ι→ℝ)
    (hZ:0<Z)(u:HeckeO) :
    (∑q:Tuple L,(∏i,coeff i (q i).val)*
      originalTotalPolynomial S (∏i,(q i).val) η a W Z r z u)=
    ∑J∈Finset.univ.powerset,∑x:Assigned L J,
      (∏i:↥J,coeff i.val (x i).val)*(moebius <| assignedIdeal L J x:ℂ)*
      (Z^(-G J):ℝ)*η (assignedIdeal L J x)^2*(idealRowHom u <| assignedIdeal L J x)^2*
      star (remainingResidual S L J x coeff η a W Z r z (G J) u) := by
  rw [original_selected_grouped_products S L hprime hdis coeff η a W Z r z hZ u]
  apply Finset.sum_congr rfl
  intro J hJ
  apply Finset.sum_congr rfl
  intro x hx
  rw [assigned_source_eq_remainingResidual S L hprime hdis J x coeff η a W Z r z (G J) hZ u]
  ring

end OAI.SevenEighths.DetectorDictionaryInverseMarkedReference
