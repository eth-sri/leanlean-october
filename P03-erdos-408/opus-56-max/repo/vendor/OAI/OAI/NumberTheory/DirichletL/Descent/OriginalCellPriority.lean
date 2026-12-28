module

public import OAI.NumberTheory.DirichletL.Descent.GlobalCanonicalEnergy
public import OAI.NumberTheory.DirichletL.Inversion.FirstGlobalCaps

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.InverseMoment

open ActualEisensteinCubic SecondPassArithmetic InverseFirstPriorityParents InverseFirstGlobalParents

local notation "O"=>ActualEisensteinCubic.O

variable {ι σ:Type}[DecidableEq ι][DecidableEq σ]

def originalSubsetSource (outer:Finset (FirstOriginalOuter ι)) :=
  outer.image ofOriginal

theorem original_subset_canonical_priority
    (p:ι→O)(hp:∀i,p i≠0)[∀i,(Ideal.span {p i}).IsMaximal]
    (hg:∀i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})
    (hinj:Function.Injective (fun i=>Ideal.span {p i}))
    (hc:∀i,ringChar (O⧸Ideal.span {p i})≠2)
    (outer:Finset (FirstOriginalOuter ι))(pool:Finset ι)
    (selector:FirstOriginalOuter ι→Finset ι→ℂ)(extra:CubeCoordinates ι→Finset ι)
    (negative)(Ψ)(m)(slots)(lists)(a:σ→ι→ℂ)
    (om:ℝ→ℂ)(X t Y:ℝ)(hY:0<Y):
    ∑k∈outer,firstCanonicalSecondEnergy p hp hg hinj pool k.1 k.2.1
      negative Ψ m (primeSubsetGenerator (fun i=>Ideal.span {p i}) k.2.2)
      (fun U=>primeMark slots lists a (extra k.1∪U)) (selector k) om X t Y ≤
    globalPriorityOriginalEnergy p hg hp hinj extra pool
      (globalParentSource (originalSubsetSource outer) pool (originalSelector selector))
      (fun x=>(‖selector (toOriginal x) x.quotientSupport‖:ℂ))
      negative Ψ m slots lists a om X t Y :=by
  have hempty:∀x∈originalSubsetSource outer,x.quotientSupport=∅:=by
    intro x hx
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hx
    rfl
  have he:=show ∑x∈ originalSubsetSource outer,firstCanonicalSecondEnergy p hp hg hinj pool x.cube x.firstCommon negative Ψ m (primeSubsetGenerator (fun i=>Ideal.span {p i}) x.firstDivisor) (fun U=>primeMark slots lists a (extra x.cube∪U)) ((originalSelector selector) x) om X t Y ≤ globalPriorityOriginalEnergy p hg hp hinj extra pool (globalParentSource (originalSubsetSource outer) pool (originalSelector selector)) (fun x=>(‖(originalSelector selector) (eraseFirstQuotient x) x.quotientSupport‖:ℂ)) negative Ψ m slots lists a om X t Y by
      apply le_trans (Finset.sum_le_sum (fun x hx=>
        show firstCanonicalSecondEnergy p hp hg hinj pool x.cube x.firstCommon negative Ψ m (primeSubsetGenerator (fun i=>Ideal.span {p i}) x.firstDivisor) (fun U=>primeMark slots lists a (extra x.cube ∪U)) ((originalSelector selector) x) om X t Y ≤ firstWholePrioritySecondEnergy p hp hg hinj pool x.cube x.firstCommon (extra x.cube) negative Ψ m (primeSubsetGenerator (fun i=>Ideal.span {p i}) x.firstDivisor) slots lists a ((originalSelector selector) x) om X t Y by
            let A := extra x.cube ∪((if negative then x.cube.rightDivisor else x.cube.leftDivisor)∪x.firstCommon)
            have hb (r : OAI.RayFourExpansion.RayCharacter×OAI.RayFourExpansion.RayCharacter) (D : Finset ι) (core : FirstCoreIndex) :=
              show (firstFreshSecondPoisson p hp hg hinj pool D x.cube.support (fun i=>x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit negative (if negative then r.1 else r.2) Ψ m (fun U=>primeMark slots lists a (A∪U)*(fun _=>1) U) om X (∏i∈x.firstCommon,p i) (primeSubsetGenerator (fun i=>Ideal.span {p i}) x.firstDivisor) core t Y).re ≤ (2:ℝ)^slots.card * ∑ J∈slots.powerset,‖primeMark J lists a (A∪D)‖^2 * (firstFreshSecondPoisson p hp hg hinj pool D x.cube.support (fun i=>x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit negative (if negative then r.1 else r.2) Ψ m (fun U=>primeMark (slots\J) (fun i=>lists i\(A∪D)) a U*(fun _=>1) U) om X (∏i∈x.firstCommon,p i) (primeSubsetGenerator (fun i=>Ideal.span {p i}) x.firstDivisor) core t Y).re by
                  rw [first_fresh_real_energy p hp hg hinj hc pool D x.cube.support (fun i=>x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit negative (if negative then r.1 else r.2) Ψ m _ om X (∏i∈x.firstCommon,p i) (primeSubsetGenerator (fun i=>Ideal.span {p i}) x.firstDivisor) core t Y hY]
                  calc
                    _ ≤ ∑ z∈rowMajorantBall Y,(rowMajorant (‖OAI.ConcreteTraceCRT.eisEmbedding z‖^2/Y)).re *
                        (slots.powerset.card*∑ J∈slots.powerset,
                          ‖primeMark J lists a (A∪D) * firstCoreInputRow p hg pool D x.cube.support (fun i=>x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit negative (if negative then r.1 else r.2) Ψ m
                            (fun U=>primeMark (slots\J) (fun i=>lists i\(A∪D)) a U*(fun _=>1) U)
                            (fun u=>om (Real.exp u)) (OAI.FirstPassCubeLabels.columnLog p (OAI.FirstPassCubeLabels.primeProductNorm p D*X)) (∏i∈x.firstCommon,p i) (primeSubsetGenerator (fun i=>Ideal.span {p i}) x.firstDivisor) core (-t) z‖^2) := by
                      apply Finset.sum_le_sum
                      intro z hz
                      apply mul_le_mul_of_nonneg_left _ (rowMajorant_nonneg _)
                      rw [firstCoreInputRow_marked_priority]
                      exact priority_norm_sum_sq _ _
                    _ = _ := by
                      simp_rw [first_fresh_real_energy p hp hg hinj hc pool D x.cube.support (fun i=>x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit negative (if negative then r.1 else r.2) Ψ m _ om X (∏i∈x.firstCommon,p i) (primeSubsetGenerator (fun i=>Ideal.span {p i}) x.firstDivisor) core t Y hY]
                      simp only [Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat,Finset.mul_sum,norm_mul,mul_pow]
                      rw [Finset.sum_comm]
                      grind
            simp only [mul_one] at hb
            unfold firstCanonicalSecondEnergy firstWholePrioritySecondEnergy
            simp only [Finset.mul_sum]
            apply Finset.sum_le_sum
            intro r hr
            apply Finset.sum_le_sum
            intro D hD
            apply Finset.sum_le_sum
            intro core hcore
            convert mul_le_mul_of_nonneg_left (hb r D core)
                  (show 0≤ 32*512 *(‖OAI.RayFourExpansion.crossCoeff r.1 r.2‖*‖((originalSelector selector) x) D‖)*
                    ‖firstCoreOuter p hg x.cube.support (fun i=>x.cube.leftExponent i+x.cube.rightExponent i)
                      x.cube.leftBit x.cube.rightBit negative Ψ m D core‖ from by positivity) using 1
            · grind
            · simp only [A,Finset.mul_sum]
              ring))
      exact le_of_eq (show ∑x∈ originalSubsetSource outer,firstWholePrioritySecondEnergy p hp hg hinj pool x.cube x.firstCommon (extra x.cube) negative Ψ m (primeSubsetGenerator (fun i=>Ideal.span {p i}) x.firstDivisor) slots lists a ((originalSelector selector) x) om X t Y = 32*512 *(2:ℝ)^slots.card*∑ray:OAI.RayFourExpansion.RayCharacter×OAI.RayFourExpansion.RayCharacter,∑core:FirstCoreIndex,∑J∈slots.powerset, (∑x∈globalParentSource (originalSubsetSource outer) pool (originalSelector selector), globalPriorityOuter p hg negative Ψ m ray core (fun x=>(‖(originalSelector selector) (eraseFirstQuotient x) x.quotientSupport‖:ℂ)) x* (‖primeMark J lists a (OAI.SevenEighths.InverseMomentWholePriorityParents.wholeExtractedSupport (fun x=>extra x.cube) negative x)‖^2:ℝ)* OAI.SevenEighths.InversePrioritySecondSource.parentPoisson p hp hg hinj pool negative Ψ m slots J (fun i=>lists i\extra x.cube) a om X t Y ray core (parent p x)).re by
          have hs (ray:OAI.RayFourExpansion.RayCharacter×OAI.RayFourExpansion.RayCharacter)(core:FirstCoreIndex)(J:Finset σ):
              ∑x∈globalParentSource (originalSubsetSource outer) pool (originalSelector selector),
                globalPriorityOuter p hg negative Ψ m ray core
                  (fun x=>(‖(originalSelector selector) (eraseFirstQuotient x) x.quotientSupport‖)) x*
                (‖primeMark J lists a (OAI.SevenEighths.InverseMomentWholePriorityParents.wholeExtractedSupport (fun x=>extra x.cube) negative x)‖^2:ℝ)*
                OAI.SevenEighths.InversePrioritySecondSource.parentPoisson p hp hg hinj pool negative Ψ m slots J (fun i=>lists i\extra x.cube)
                  a om X t Y ray core (parent p x) =
              ∑x∈ originalSubsetSource outer,∑D∈pool.powerset,(priorityOuter p hg x.cube negative Ψ m ((originalSelector selector) x) ray core D:ℂ)*
                (‖primeMark J lists a (extra x.cube∪((if negative then x.cube.rightDivisor else x.cube.leftDivisor)∪x.firstCommon) ∪D)‖^2:ℝ)*
                OAI.SevenEighths.InverseWholePriorityValidSource.wholePriorityPoisson p hp hg hinj pool x.cube x.firstCommon x.firstDivisor (extra x.cube)
                  negative Ψ m slots J lists a om X t Y ray core D:=by
            simp_rw [mul_assoc]
            rw [global_original_priority_slice p hg (originalSubsetSource outer) pool (originalSelector selector) hempty negative Ψ m ray core]
            apply Finset.sum_congr rfl
            intro x hx
            apply Finset.sum_congr rfl
            intro D hD
            have hm : OAI.SevenEighths.InverseMomentWholePriorityParents.wholeExtractedSupport (fun x=>extra x.cube) negative (fillFirstQuotient x D)=
                extra x.cube∪((if negative then x.cube.rightDivisor else x.cube.leftDivisor)∪x.firstCommon) ∪D := by
              simp only [OAI.SevenEighths.InverseMomentWholePriorityParents.wholeExtractedSupport,extractedSupport,fillFirstQuotient,Finset.union_assoc]
            rw [hm]
            have hf : fillFirstQuotient x D = fixedPoint x.cube x.firstCommon x.firstDivisor x.oldAssigned D := by
              cases x;rfl
            rw [hf]
            change (priorityOuter p hg x.cube negative Ψ m ((originalSelector selector) x) ray core D:ℂ)*
              ((‖primeMark J lists a (extra x.cube∪((if negative then x.cube.rightDivisor else x.cube.leftDivisor)∪x.firstCommon) ∪D)‖^2:ℝ)*
                OAI.SevenEighths.InversePrioritySecondSource.parentPoisson p hp hg hinj pool negative Ψ m slots J (fun i=>lists i\extra x.cube)
                  a om X t Y ray core (parent p (fixedPoint x.cube x.firstCommon x.firstDivisor x.oldAssigned D))) = _
            rw [OAI.SevenEighths.InverseWholePriorityValidSource.parentPoisson_fixed_whole p hp hg hinj]
          simp_rw [hs]
          simp only [Complex.re_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
          unfold firstWholePrioritySecondEnergy
          simp only [Finset.mul_sum,OAI.SevenEighths.InverseWholePriorityValidSource.wholePriorityPoisson,priorityOuter]
          rw [Finset.sum_comm (s:=(originalSubsetSource outer))]
          apply Finset.sum_congr rfl
          intro ray hray
          simp_rw [Finset.sum_comm (s:=pool.powerset) (t:=Finset.univ)]
          rw [Finset.sum_comm (s:=(originalSubsetSource outer))]
          apply Finset.sum_congr rfl
          intro core hcore
          simp_rw [Finset.sum_comm (s:=pool.powerset) (t:=slots.powerset)]
          rw [Finset.sum_comm (s:=(originalSubsetSource outer))]
          apply Finset.sum_congr rfl
          grind)
  rw [show originalSubsetSource outer=outer.image ofOriginal from rfl,
    Finset.sum_image (fun _ _ _ _ h=>ofOriginal_injective h)] at he
  have hs (k:FirstOriginalOuter ι): originalSelector selector (ofOriginal k)=selector k :=
    originalSelector_ofOriginal_fun selector k
  simp_rw [hs] at he
  simpa only [originalSubsetSource,ofOriginal,originalSelector,toOriginal,eraseFirstQuotient] using he
