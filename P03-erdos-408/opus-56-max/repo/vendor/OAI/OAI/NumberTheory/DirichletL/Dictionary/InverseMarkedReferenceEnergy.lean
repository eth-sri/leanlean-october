module

public import OAI.NumberTheory.DirichletL.Dictionary.InverseMarkedReferenceRemaining

@[expose] public noncomputable section

namespace OAI.SevenEighths.DetectorDictionaryInverseMarkedReference

open InverseInitialConjugateEnergy UniqueFactorizationMonoid CanonicalRowCompletion CanonicalQuadraticSieve

local notation "O"=>HeckeFamily.O

variable {ι:Type*}[Fintype ι][DecidableEq ι]

def assignedMass (L)(J)(x:Assigned L J)
    (coeff:ι→Ideal O→ℂ)(Z G:ℝ)  :=
  ‖∏i:↥J,coeff i.val (x i).val‖*Z^(-G)

def assignedTerm (S)(L)(J)
    (x:Assigned L J)(coeff:ι→Ideal O→ℂ)(η)
    (W)(Z r z G)(u:O)  :=
  (∏i:↥J,coeff i.val (x i).val)* moebius (assignedIdeal L J x) *
    (Z^(-G):ℝ)*η (assignedIdeal L J x)^2* idealRowHom u (assignedIdeal L J x) ^2*
    star (remainingResidual S L J x coeff η (fun _=>1) W Z r z G u)

omit [Fintype ι] [DecidableEq ι] in
theorem assignedMass_nonneg (L:ι→Finset (Ideal O))(J:Finset ι)(x)
    (coeff:ι→Ideal O→ℂ)(Z G)(hZ:0<Z) : 0≤assignedMass L J x coeff Z G :=
  mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hZ.le _)

theorem original_energy_of_remaining (S)(L)
    (hprime:∀i,∀P∈L i,Prime P)
    (hdis:((Finset.univ:Finset ι):Set ι).PairwiseDisjoint L)
    (coeff)(η)
    (hj:∀J,∀x,Admissible (assignedIdeal L J x))
    (hη:∀J,∀x,‖η (assignedIdeal L J x)‖≤1)
    (W)(Z r z)(G:Finset ι→ℝ)(hZ:0<Z)
    (rows)(w:O→ℝ)(hw:∀u,0≤w u)(E)(hE:0≤E)
    (hres:∀J:Finset ι,∀x:Assigned L J,
      ∑u∈rows,w u*‖remainingPolynomial S L J x coeff η W Z r z (G J) u‖^2 ≤E) :
    ∑u∈rows,w u*‖∑q:Tuple L,(∏i,coeff i (q i).val)*
      originalTotalPolynomial S (∏i,(q i).val) η (fun _=>1) W Z r z u‖^2 ≤
      (∑J∈Finset.univ.powerset,∑x:Assigned L J,assignedMass L J x coeff Z (G J))^2*E := by
  have heq (u:O) :
      ∑q:Tuple L,(∏i,coeff i _)*
        originalTotalPolynomial S (∏i,(q i).val) η (fun _=>1) W Z r z u =
      ∑J∈Finset.univ.powerset,∑x:Assigned L J,
        assignedTerm S L J x coeff η W Z r z (G J) u :=
    show ∑q:Tuple L,(∏i,coeff i (q i).val)* originalTotalPolynomial S (∏i,(q i).val) η (fun _=>1) W Z r z u = ∑J∈Finset.univ.powerset,∑x:Assigned L J, (∏i:↥J,coeff i.val (x i).val)*(moebius (assignedIdeal L J x):ℂ)* (Z^(-G J):ℝ)*η (assignedIdeal L J x)^2* idealRowHom u (assignedIdeal L J x) ^2* star (remainingResidual S L J x coeff η (fun _=>1) W Z r z (G J) u) by
        rw [show ∑q:Tuple L,(∏i,coeff i (q i).val)* originalTotalPolynomial S (∏i,(q i).val) η (fun _=>1) W Z r z u = ∑J∈Finset.univ.powerset,∑x:Assigned L J, (∏i:↥J,coeff i.val (x i).val)* ∑y:Remaining L J,(∏i:{i:ι // i∉J},coeff i.val (y i).val)* OAI.SevenEighths.InverseInitialPoissonBridge.originalFixedPolynomial S (assignedIdeal L J x*remainingIdeal L J y) (assignedIdeal L J x) η (fun _=>1) W Z r z u by
            rw [show ∑q:Tuple L,(∏i,coeff i (q i).val)* originalTotalPolynomial S (∏i,(q i).val) η (fun _=>1) W Z r z u = ∑J∈Finset.univ.powerset,∑x:Assigned L J,∑y:Remaining L J, (∏i,coeff i (joinTuple L J x y i).val)* OAI.SevenEighths.InverseInitialPoissonBridge.originalFixedPolynomial S (∏i,(joinTuple L J x y i).val) (∏i∈J,(joinTuple L J x y i).val) η (fun _=>1) W Z r z u by
                rw [show ∑q:Tuple L,(∏i,coeff i (q i).val)* originalTotalPolynomial S (∏i,(q i).val) η (fun _=>1) W Z r z u = ∑J∈Finset.univ.powerset,∑q:Tuple L,(∏i,coeff i (q i).val)* OAI.SevenEighths.InverseInitialPoissonBridge.originalFixedPolynomial S (∏i,(q i).val) (∏i∈J,(q i).val) η (fun _=>1) W Z r z u by
                    calc
                      _ = _ := by
                        apply Finset.sum_congr rfl
                        intro q hq
                        rw [show originalTotalPolynomial S (∏i,(fun i => ↑(q i)) i) η (fun _=>1) W Z r z u= ∑J∈Finset.univ.powerset, OAI.SevenEighths.InverseInitialPoissonBridge.originalFixedPolynomial S (∏i,(fun i => ↑(q i)) i) (∏i∈J,(fun i => ↑(q i)) i) η (fun _=>1) W Z r z u by
                            have hP := (fun i=>hprime i _ (q i).property)
                            have hinj := (tuple_injective L hdis q)
                            rw [originalTotalPolynomial_eq_sectors S (tuple_product_squarefree (fun i => ↑(q i)) hP hinj)
                              η (fun _=>1) W hZ r z (fun _=>0),sum_tuple_divisors (fun i => ↑(q i)) hP hinj],Finset.mul_sum]
                      _ = _ := Finset.sum_comm]
                apply Finset.sum_congr rfl
                intro J hJ
                rw [←(Equiv.piEquivPiSubtypeProd (fun i=>i∈J) (fun i=>↥(L i))).symm.sum_comp]
                exact Fintype.sum_prod_type _]
            apply Finset.sum_congr rfl
            intro J hJ
            apply Finset.sum_congr rfl
            intro x hx
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro y hy
            rw [joinTuple_coefficient_product,joinTuple_product,joinTuple_assigned_product]
            ring]
        apply Finset.sum_congr rfl
        grind [assigned_source_eq_remainingResidual]
  simp_rw [heq]
  have hroot (J:Finset ι) :
      Real.sqrt (∑u∈rows,w u*‖∑x:Assigned L J,
        assignedTerm S L J x coeff η W Z r z (G J) u‖^2)≤
      (∑x:Assigned L J,assignedMass L J x coeff Z (G J))*Real.sqrt E := by
    have hh:=Real.sqrt_le_sqrt ((show ∑u∈rows,w u*‖∑x:Assigned L J,assignedTerm S L J x coeff η W Z r z (G J) u‖^2 ≤ (∑x:Assigned L J,assignedMass L J x coeff Z (G J)* Real.sqrt (∑u∈rows,w u*‖remainingPolynomial S L J x coeff η W Z r z (G J) u‖^2))^2 by
        have hj := (hj J)
        refine (finite_weighted_triangle Finset.univ rows w hw
          (fun x u=>assignedTerm S L J x coeff η W Z r z (G J) u)).trans ?_
        apply pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _=>Real.sqrt_nonneg _))
        apply Finset.sum_le_sum
        intro x hx
        have hh:=Real.sqrt_le_sqrt (show ∑u∈rows,w u*‖assignedTerm S L J x coeff η W Z r z (G J) u‖^2 ≤ assignedMass L J x coeff Z (G J) ^2* ∑u∈rows,w u*‖remainingPolynomial S L J x coeff η W Z r z (G J) u‖^2 by
            have hj := (hj x)
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum
            intro u hu
            linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (show ‖assignedTerm S L J x coeff η W Z r z (G J) u‖≤ assignedMass L J x coeff Z (G J)*‖remainingPolynomial S L J x coeff η W Z r z (G J) u‖ by
                have hrow:‖idealRowHom u (assignedIdeal L J x)‖^2≤1 := by
                  nlinarith [admissible_row_four_le_one _ hj u]
                have hmass:=assignedMass_nonneg L J x coeff Z (G J) hZ
                have he:‖η _‖^2≤1:=pow_le_one₀ (norm_nonneg _) ((hη J) x)
                rw [assignedTerm,remainingResidual_eq_polynomial S L hprime hdis]
                simp only [norm_mul,norm_pow,norm_star,norm_neg,norm_one,one_pow,one_mul,
                  show ‖(moebius (assignedIdeal L J x):ℂ)‖=1 by simp [hj.2.1.moebius_eq],mul_one,Complex.norm_real,Real.norm_eq_abs,
                  abs_of_nonneg (Real.rpow_nonneg hZ.le (- G J))]
                change assignedMass L J x coeff Z (G J)*‖η _‖^2*
                  ‖idealRowHom u (assignedIdeal L J x)‖^2*
                  ‖remainingPolynomial S L J x coeff η W Z r z (G J) u‖≤_
                calc
                  _≤assignedMass L J x coeff Z (G J)*1*1*
                    ‖remainingPolynomial S L J x coeff η W Z r z (G J) u‖ := by
                    gcongr
                  _=_:=by ring) 2) (hw u)])
        rwa [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (assignedMass_nonneg L J x coeff Z (G J) hZ)] at hh).trans (pow_le_pow_left₀ (Finset.sum_nonneg (fun x _=>mul_nonneg (assignedMass_nonneg L J x coeff Z (G J) hZ) (Real.sqrt_nonneg _))) (show ∑x:Assigned L J,assignedMass L J x coeff Z (G J)* Real.sqrt (∑u∈rows,w u*‖remainingPolynomial S L J x coeff η W Z r z (G J) u‖^2) ≤ (∑x:Assigned L J,assignedMass L J x coeff Z (G J))*Real.sqrt E by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro x hx
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hres J x))
          (assignedMass_nonneg L J x coeff Z (G J) hZ)) 2))
    rwa [Real.sqrt_sq (mul_nonneg (Finset.sum_nonneg (fun x _=>assignedMass_nonneg L J x coeff Z (G J) hZ)) (Real.sqrt_nonneg E))] at hh
  refine (finite_weighted_triangle Finset.univ.powerset rows w hw
    (fun J u=>∑x:Assigned L J,assignedTerm S L J x coeff η W Z r z (G J) u)).trans ?_
  calc
    _≤_ := by
      apply pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _=>Real.sqrt_nonneg _))
      exact Finset.sum_le_sum (fun J _=>hroot J)
    _=_:=by rw [←Finset.sum_mul,mul_pow,Real.sq_sqrt hE]
