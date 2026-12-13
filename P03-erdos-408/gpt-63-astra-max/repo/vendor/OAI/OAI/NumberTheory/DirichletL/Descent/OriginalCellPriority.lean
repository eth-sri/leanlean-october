module

public import OAI.NumberTheory.DirichletL.Inversion.FirstGlobalCaps
public import OAI.NumberTheory.DirichletL.Descent.GlobalPriorityFullAggregate

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

section
open scoped Classical
open ActualEisensteinCubic SecondPassArithmetic InverseFirstPriorityParents
variable {ι σ:Type}[DecidableEq ι][DecidableEq σ]{Jo:ℕ}
variable (p:ι→Eis)(hp:∀i,p i≠0)[MaximalSpans p]
  (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

theorem global_canonical_to_original_priority
    (hinj:Function.Injective <| spans p)
    (hc:∀i,ringChar (Eis⧸⟮p i⟯)≠2)
    (outer:Finset <| Source ι Jo)(pool:Finset ι)(selector:Source ι Jo→Finset ι→ℂ)
    (houter:∀x∈outer,x.quotientSupport=∅)(extra:CubeCoordinates ι→Finset ι)
    (negative:Bool)(Ψ:Eis→*ℂ)(m:Eis)(slots:Finset σ)(lists:σ→Finset ι)(a:σ→ι→ℂ)
    (om:ℝ→ℂ)(X t Y:ℝ)(hY:0<Y):
    (∑x∈outer,firstCanonicalSecondEnergy p hp hg hinj pool x.cube x.firstCommon
      negative Ψ m (primeSubsetGenerator (spans p) x.firstDivisor)
      (fun U=>primeMark slots lists a <| extra x.cube∪U) (selector x) om X t Y) ≤
    globalPriorityOriginalEnergy p hg hp hinj extra pool (globalParentSource outer pool selector)
      (fun x=>(‖selector (eraseFirstQuotient x) x.quotientSupport‖:ℂ))
      negative Ψ m slots lists a om X t Y := by
  apply le_trans <| Finset.sum_le_sum fun x hx=>
    first_actual_second_whole_cube_priority p hp hg hinj hc pool x.cube x.firstCommon (extra x.cube)
      negative Ψ m (primeSubsetGenerator (spans p) x.firstDivisor)
      slots lists a (selector x) om X t Y hY
  exact le_of_eq <| global_second_energy_source p hg hp hinj outer pool selector houter extra
    negative Ψ m slots lists a om X t Y

end
open scoped Classical
open ActualEisensteinCubic SecondPassArithmetic InverseFirstPriorityParents
open InverseFirstGlobalParents
variable {ι σ:Type}[DecidableEq ι][DecidableEq σ]

def originalSubsetSource (outer:Finset <| FirstOriginalOuter ι):Finset <| Source ι 0:=
  outer.image ofOriginal

theorem original_subset_canonical_priority
    (p:ι→Eis)(hp:∀i,p i≠0)[MaximalSpans p]
    (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
    (hinj:Function.Injective <| spans p)
    (hc:∀i,ringChar (Eis⧸⟮p i⟯)≠2)
    (outer:Finset <| FirstOriginalOuter ι)(pool:Finset ι)
    (selector:FirstOriginalOuter ι→Finset ι→ℂ)(extra:CubeCoordinates ι→Finset ι)
    (negative:Bool)(Ψ:Eis→*ℂ)(m:Eis)(slots:Finset σ)(lists:σ→Finset ι)(a:σ→ι→ℂ)
    (om:ℝ→ℂ)(X t Y:ℝ)(hY:0<Y):
    (∑k∈outer,firstCanonicalSecondEnergy p hp hg hinj pool k.1 k.2.1
      negative Ψ m (primeSubsetGenerator (spans p) k.2.2)
      (fun U=>primeMark slots lists a <| extra k.1∪U) (selector k) om X t Y) ≤
    globalPriorityOriginalEnergy p hg hp hinj extra pool
      (globalParentSource (originalSubsetSource outer) pool <| originalSelector selector)
      (fun x=>(‖selector (toOriginal x) x.quotientSupport‖:ℂ))
      negative Ψ m slots lists a om X t Y:=by
  have he:=global_canonical_to_original_priority p hp hg hinj hc
    (originalSubsetSource outer) pool (originalSelector selector) (by
      intro x hx
      obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hx
      rfl) extra
    negative Ψ m slots lists a om X t Y hY
  rw [show originalSubsetSource outer=outer.image ofOriginal from rfl,
    Finset.sum_image fun _ _ _ _ h=>ofOriginal_injective h] at he
  assumption

end OAI.SevenEighths.InverseMoment
