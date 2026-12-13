module

public import OAI.NumberTheory.DirichletL.Dictionary.InverseRawConjugateGates

@[expose] public noncomputable section

namespace OAI.SevenEighths.DetectorDictionaryInverseRawInput
open scoped Classical
open CompletedGauss ActualEisensteinCubic CanonicalQuadraticSieve ConcretePrimeRowBridge
open FirstCauchyArithmetic SecondPassArithmetic InverseInitialArithmetic
open InverseInitialRayAttachment InverseInitialConjugateEnergy InverseInitialPoissonBridge
open InverseInitialExcludedForcing InverseInitialExcludedPool UniqueFactorizationMonoid

private theorem admissible_one : Admissible (1:HeckeIdeal):=by
  refine ⟨one_ne_zero,squarefree_one,?_⟩
  simp only [normalizedFactors_one,Multiset.notMem_zero,false_implies,forall_const]

theorem input_generator_one (F:HeckeIdeals)(hF:∀I∈F,Admissible I)
    (η:HeckeO→*ℂ)(H:Finset (primePool F)→ℂ)(u:HeckeO):
    letI:∀i:primePool F,⟮poolPrimary F i⟯.IsMaximal:=
      fun i=>by rw [poolPrimary_span F hF i];infer_instance;
    inputConjugateRow (poolPrimary F) (poolPrimary_good F hF) Finset.univ η
      (primaryGenerator (1:HeckeIdeal)) 1 1 H u=
    inputConjugateRow (poolPrimary F) (poolPrimary_good F hF) Finset.univ η 1 1 1 H u:=by
  norm_num

variable (E:HeckeIdeals) (hE:∀P∈E,Prime P) (Dpool:ℕ) (hbad:fixedBadPrimes⊆E)
include hE hbad

theorem complete_pool_selector (W:ℝ→ℂ)(b Z r:ℝ)
    (hZ:0<Z)(hW:∀x,W x≠0→x≤b)(hbudget:b*Z^r≤(Dpool:ℝ)):
    let F:=InitialMeanSquare.outsideSquarefreeIdeals E Dpool;
    ∀A:Finset <| primePool F,
      (if (∏i∈A,i.val)∈F then W <| 𝒩 (∏i∈A,i.val)/Z^r else 0)=
        W (𝒩 (∏i∈A,i.val)/Z^r):=by
  intro F A
  by_cases hw:W (𝒩 (∏i∈A,i.val)/Z^r)=0
  · simp only [hw,ite_self]
  have hprod:=InitialMeanSquare.poolProduct_admissible F (InitialMeanSquare.outsideSquarefree_admissible E Dpool hbad) A
  have hout :=
    pool_product_outside F E hE
      (fun I hI=>mem_outsideIdealsUpTo.mp (Finset.mem_filter.mp hI).1 |>.2.2) A
  have hmem:(∏i∈A,i.val)∈F:=by
    apply Finset.mem_filter.mpr
    refine ⟨mem_outsideIdealsUpTo.mpr ⟨?_,?_,hout⟩,hprod.2.1⟩
    · exact Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hprod.1
    · exact_mod_cast (div_le_iff₀ (Real.rpow_pos_of_pos hZ r) |>.mp (hW _ hw) |>.trans hbudget)
  exact ite_eq_left hmem

variable (η:HeckeIdeal→*ℂ) (W:ℝ→ℂ)

theorem original_complete_star_input (b Z r:ℝ)(hZ:0<Z)
    (hW:∀x,W x≠0→x≤b)(hbudget:b*Z^r≤(Dpool:ℝ))(u:HeckeO):
    let F:=InitialMeanSquare.outsideSquarefreeIdeals E Dpool;
    let hF:=InitialMeanSquare.outsideSquarefree_admissible E Dpool hbad;
    letI:∀i:primePool F,⟮poolPrimary F i⟯.IsMaximal:=
      fun i=>by rw [poolPrimary_span F hF i];infer_instance;
    star (originalTotalPolynomial F 1 η (fun _=>1) W Z r 0 u)=
      ((Z^(-r/2):ℝ):ℂ)*inputConjugateRow (poolPrimary F) (poolPrimary_good F hF)
        Finset.univ (elementCharacter <| conjugateIdealCharacter η) 1 1 1
        (initialTest (poolPrimary F) (fun _=>1) (fun x=>star <| W x) Z r) u:=by
  intro F hF
  have he:=selected_conjugate_row F hF 1 admissible_one (fun _ _=>isCoprime_one_right)
    (conjugateIdealCharacter η) (fun I=>star <| W <| 𝒩 I/Z^r) u
  dsimp only at he
  rw [input_generator_one F hF] at he
  have hselector:(fun A:Finset <| primePool F=>
      if (∏i∈A,i.val)∈F then star <| W <| 𝒩 (∏i∈A,i.val)/Z^r else 0)=
      initialTest (poolPrimary F) (fun _=>1) (fun x=>star <| W x) Z r:=by
    funext A
    rw [complete_pool_selector E hE Dpool hbad (fun x=>star <| W x) b Z r hZ
      (fun x hx=>hW x <| by simpa using hx) hbudget]
    simp only [initialTest,one_mul,InitialMeanSquare.poolPrimary_norm F hF]
    rfl
  rw [hselector] at he
  rw [←he]
  unfold originalTotalPolynomial
  simp only [add_zero,map_one,mul_one,star_mul,star_sum,show star ((Z^(-r/2):ℝ):ℂ)=((Z^(-r/2):ℝ):ℂ) by simp,
    conjugateIdealCharacter_apply,heckeIdealCharacter_apply]
  rw [mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro I hI
  simp only [star_intCast]
  ring

theorem original_complete_child_norm (b Z r t:ℝ)(hZ:0<Z)
    (hW:∀x,W x≠0→x≤b)(hbudget:b*Z^r≤(Dpool:ℝ))(u:HeckeO):
    let F:=InitialMeanSquare.outsideSquarefreeIdeals E Dpool;
    let hF:=InitialMeanSquare.outsideSquarefree_admissible E Dpool hbad;
    letI:∀i:primePool F,⟮poolPrimary F i⟯.IsMaximal:=
      fun i=>by rw [poolPrimary_span F hF i];infer_instance;
    ‖originalTotalPolynomial F 1 η (fun _=>1) (InverseMoment.childLogTest W t) Z r 0 u‖^2=
      ‖((Z^(-r/2):ℝ):ℂ)*inputConjugateRow (poolPrimary F) (poolPrimary_good F hF)
        Finset.univ (elementCharacter <| conjugateIdealCharacter η) 1 1 1
        (initialTest (poolPrimary F) (fun _=>1)
          (InverseMoment.childLogTest (fun x=>star <| W x) <| -t) Z r) u‖^2:=by
  intro F hF
  have he:=original_complete_star_input E hE Dpool hbad η
    (InverseMoment.childLogTest W t) b Z r hZ (by
      intro x hx
      exact hW x ((mul_ne_zero_iff.mp hx).1)) hbudget u
  rw [DetectorDictionaryInverseRawConjugateGates.childLogTest_conjugate] at he
  have hn:=congrArg (‖·‖^2) he
  simpa only [norm_star] using hn

end OAI.SevenEighths.DetectorDictionaryInverseRawInput
