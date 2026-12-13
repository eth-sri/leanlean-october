module

public import OAI.NumberTheory.DirichletL.Dictionary.InverseMarkedReferenceOverlap
public import OAI.NumberTheory.DirichletL.Inversion.InitialExcludedFourier

@[expose] public noncomputable section

namespace OAI.SevenEighths.DetectorDictionaryInverseMarkedReference
open scoped Classical
open HeckeFamily InverseInitialConjugateEnergy InverseInitialPoissonBridge
open UniqueFactorizationMonoid ActualEisensteinCubic
variable {ι:Type*}[Fintype ι][DecidableEq ι]

section
variable (L:ι→HeckeIdeals) (hprime:∀i,∀P∈L i,Prime P)
  (hdis:((Finset.univ:Finset ι):Set ι).PairwiseDisjoint L) (J:Finset ι) (y:Remaining L J)
include hdis

theorem remaining_injective : Function.Injective fun i=>y i |>.val := by
  intro i j he
  apply Subtype.ext
  by_contra hij
  exact Finset.disjoint_left.mp (hdis (Finset.mem_univ i.val) (Finset.mem_univ j.val) hij)
    (y i).property <| by simp [*]

include hprime in
theorem remaining_moebius :
    (moebius <| remainingIdeal L J y:ℂ)=(-1:ℂ)^Fintype.card {i:ι // i∉J} := by
  let :=fun i=>
    Ideal.isPrime_of_prime (hprime i.val _ (y i).property) |>.isMaximal
      (hprime i.val _ (y i).property).ne_zero
  exact prime_product_moebius
    (fun i=>y i |>.val) (fun i=>hprime i.val _ (y i).property)
    (remaining_injective L hdis J y) Finset.univ

end

section
variable (S:HeckeIdeals) (L:ι→HeckeIdeals) (hprime:∀i,∀P∈L i,Prime P)
  (hdis:((Finset.univ:Finset ι):Set ι).PairwiseDisjoint L) (J:Finset ι) (x:Assigned L J)
  (coeff:ι→HeckeIdeal→ℂ) (η:HeckeIdeal→*ℂ) (W:ℝ→ℂ) (Z r z G:ℝ) (u:HeckeO)

def remainingPolynomial : ℂ :=
  ∑y:Remaining L J,(∏i:{i:ι // i∉J},star (coeff i.val (y i).val))*
    residualNormalizedPolynomial S (assignedIdeal L J x*remainingIdeal L J y)
      (assignedIdeal L J x) (conjugateIdealCharacter η) (fun _=>1)
      (fun v=>star <| W v) Z r z G u

include hprime hdis in
theorem remainingResidual_eq_polynomial :
    remainingResidual S L J x coeff η (fun _=>1) W Z r z G u=
      (-1:ℂ)^Fintype.card {i:ι // i∉J}*
      remainingPolynomial S L J x coeff η W Z r z G u := by
  unfold remainingResidual remainingPolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  rw [remaining_moebius L hprime hdis]
  simp only [star_mul,star_prod,star_pow,star_neg,star_one,conjugatedResidual]
  ring

end
open CanonicalRowCompletion CanonicalQuadraticSieve

section
variable (S:HeckeIdeals) (L:ι→HeckeIdeals) (J:Finset ι) (x:Assigned L J)
  (coeff:ι→HeckeIdeal→ℂ)

def assignedMass (Z G:ℝ) : ℝ :=
  ‖∏i:↥J,coeff i.val (x i).val‖*Z^(-G)

def assignedTerm (η:HeckeIdeal→*ℂ)
    (W:ℝ→ℂ)(Z r z G:ℝ)(u:HeckeO) : ℂ :=
  (∏i:↥J,coeff i.val (x i).val)*(moebius <| assignedIdeal L J x:ℂ)*
    (Z^(-G):ℝ)*η (assignedIdeal L J x)^2*(idealRowHom u <| assignedIdeal L J x)^2*
    star (remainingResidual S L J x coeff η (fun _=>1) W Z r z G u)

end

omit [Fintype ι] [DecidableEq ι] in
theorem assignedMass_nonneg (L:ι→HeckeIdeals)(J:Finset ι)(x:Assigned L J)
    (coeff:ι→HeckeIdeal→ℂ)(Z G:ℝ)(hZ:0<Z) : 0≤assignedMass L J x coeff Z G :=
  mul_nonneg (norm_nonneg _) <| Real.rpow_nonneg hZ.le _

variable (S:HeckeIdeals) (L:ι→HeckeIdeals) (hprime:∀i,∀P∈L i,Prime P)
  (hdis:((Finset.univ:Finset ι):Set ι).PairwiseDisjoint L)
include hprime hdis

section
variable (J:Finset ι)

section
variable (x:Assigned L J) (coeff:ι→HeckeIdeal→ℂ) (η:HeckeIdeal→*ℂ)
  (hj:Admissible <| assignedIdeal L J x) (hη:‖η <| assignedIdeal L J x‖≤1) (W:ℝ→ℂ) (Z r z G:ℝ)
  (hZ:0<Z)
include hj hη hZ

theorem assignedTerm_norm_le (u:HeckeO) :
    ‖assignedTerm S L J x coeff η W Z r z G u‖≤
      assignedMass L J x coeff Z G*‖remainingPolynomial S L J x coeff η W Z r z G u‖ := by
  have hμ:‖(moebius <| assignedIdeal L J x:ℂ)‖=1 := by simp [hj.2.1.moebius_eq]
  have hrow:‖idealRowHom u <| assignedIdeal L J x‖^2≤1 := by
    have hh:=admissible_row_four_le_one _ hj u
    nlinarith [sq_nonneg (‖idealRowHom u <| assignedIdeal L J x‖^2-1)]
  have hmass:=assignedMass_nonneg L J x coeff Z G hZ
  have he:‖η <| assignedIdeal L J x‖^2≤1:=pow_le_one₀ (norm_nonneg _) hη
  rw [assignedTerm,remainingResidual_eq_polynomial S L hprime hdis]
  simp only [norm_mul,norm_pow,norm_star,norm_neg,norm_one,one_pow,one_mul,
    hμ,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg <| Real.rpow_nonneg hZ.le <| -G]
  change assignedMass L J x coeff Z G*‖η <| assignedIdeal L J x‖^2*
    ‖idealRowHom u <| assignedIdeal L J x‖^2*
    ‖remainingPolynomial S L J x coeff η W Z r z G u‖≤_
  calc
    _≤assignedMass L J x coeff Z G*1*1*
      ‖remainingPolynomial S L J x coeff η W Z r z G u‖ := by
      gcongr
    _=_:=by ring

theorem assignedTerm_energy_le (rows:Finset HeckeO)(w:HeckeO→ℝ)(hw:∀u,0≤w u) :
    (∑u∈rows,w u*‖assignedTerm S L J x coeff η W Z r z G u‖^2)≤
      assignedMass L J x coeff Z G^2*
      ∑u∈rows,w u*‖remainingPolynomial S L J x coeff η W Z r z G u‖^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u hu
  convert (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (assignedTerm_norm_le S L hprime hdis J x coeff η hj hη W Z r z G hZ u) 2)
    <| hw u) using 1 ; ring

end

theorem assigned_family_energy (coeff:ι→HeckeIdeal→ℂ)(η:HeckeIdeal→*ℂ)
    (hj:∀x:Assigned L J,Admissible <| assignedIdeal L J x)
    (hη:∀x:Assigned L J,‖η <| assignedIdeal L J x‖≤1)
    (W:ℝ→ℂ)(Z r z G:ℝ)(hZ:0<Z)(rows:Finset HeckeO)(w:HeckeO→ℝ)(hw:∀u,0≤w u) :
    (∑u∈rows,w u*‖∑x:Assigned L J,assignedTerm S L J x coeff η W Z r z G u‖^2)≤
      (∑x:Assigned L J,assignedMass L J x coeff Z G*
        Real.sqrt (∑u∈rows,w u*‖remainingPolynomial S L J x coeff η W Z r z G u‖^2))^2 := by
  refine finite_weighted_triangle Finset.univ rows w hw
    (fun x u=>assignedTerm S L J x coeff η W Z r z G u) |>.trans ?_
  apply pow_le_pow_left₀ <| Finset.sum_nonneg fun _ _=>Real.sqrt_nonneg _
  apply Finset.sum_le_sum
  intro x hx
  have hh:=Real.sqrt_le_sqrt <| assignedTerm_energy_le S L hprime hdis J x coeff η
    (hj x) (hη x) W Z r z G hZ rows w hw
  rwa [Real.sqrt_mul <| sq_nonneg _,Real.sqrt_sq <| assignedMass_nonneg L J x coeff Z G hZ] at hh

end

theorem original_energy_of_remaining (coeff:ι→HeckeIdeal→ℂ)(η:HeckeIdeal→*ℂ)
    (hj:∀J:Finset ι,∀x:Assigned L J,Admissible <| assignedIdeal L J x)
    (hη:∀J:Finset ι,∀x:Assigned L J,‖η <| assignedIdeal L J x‖≤1)
    (W:ℝ→ℂ)(Z r z:ℝ)(G:Finset ι→ℝ)(hZ:0<Z)
    (rows:Finset HeckeO)(w:HeckeO→ℝ)(hw:∀u,0≤w u)(E:ℝ)(hE:0≤E)
    (hres:∀J:Finset ι,∀x:Assigned L J,
      (∑u∈rows,w u*‖remainingPolynomial S L J x coeff η W Z r z (G J) u‖^2)≤E) :
    (∑u∈rows,w u*‖∑q:Tuple L,(∏i,coeff i (q i).val)*
      originalTotalPolynomial S (∏i,(q i).val) η (fun _=>1) W Z r z u‖^2)≤
      (∑J∈Finset.univ.powerset,∑x:Assigned L J,assignedMass L J x coeff Z (G J))^2*E := by
  have heq (u:HeckeO) :=
    original_selected_overlap S L hprime hdis coeff η (fun _=>1) W Z r z G hZ u
  simp_rw [heq]
  have hroot (J:Finset ι) :
      Real.sqrt (∑u∈rows,w u*‖∑x:Assigned L J,
        assignedTerm S L J x coeff η W Z r z (G J) u‖^2)≤
      (∑x:Assigned L J,assignedMass L J x coeff Z (G J))*Real.sqrt E := by
    have hm:0≤∑x:Assigned L J,assignedMass L J x coeff Z (G J) :=
      Finset.sum_nonneg fun x _=>assignedMass_nonneg L J x coeff Z (G J) hZ
    have hb:=assigned_family_energy S L hprime hdis J coeff η (hj J) (hη J)
      W Z r z (G J) hZ rows w hw
    have hc : (∑x:Assigned L J,assignedMass L J x coeff Z (G J)*
        Real.sqrt (∑u∈rows,w u*‖remainingPolynomial S L J x coeff η W Z r z (G J) u‖^2))≤
        (∑x:Assigned L J,assignedMass L J x coeff Z (G J))*Real.sqrt E := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt <| hres J x)
        <| assignedMass_nonneg L J x coeff Z (G J) hZ
    have hh:=Real.sqrt_le_sqrt <| hb.trans <| pow_le_pow_left₀ (Finset.sum_nonneg fun x _=>mul_nonneg (assignedMass_nonneg L J x coeff Z (G J) hZ) <| Real.sqrt_nonneg _) hc 2
    rwa [Real.sqrt_sq <| mul_nonneg hm <| Real.sqrt_nonneg E] at hh
  refine finite_weighted_triangle Finset.univ.powerset rows w hw
    (fun J u=>∑x:Assigned L J,assignedTerm S L J x coeff η W Z r z (G J) u) |>.trans ?_
  calc
    _≤(∑J∈Finset.univ.powerset,
        (∑x:Assigned L J,assignedMass L J x coeff Z (G J))*Real.sqrt E)^2 := by
      apply pow_le_pow_left₀ <| Finset.sum_nonneg fun _ _=>Real.sqrt_nonneg _
      bound
    _=_:=by rw [←Finset.sum_mul,mul_pow,Real.sq_sqrt hE]

end OAI.SevenEighths.DetectorDictionaryInverseMarkedReference
