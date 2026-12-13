module

public import OAI.NumberTheory.DirichletL.Descent.GlobalPriorityPhysical

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

section
open scoped Classical
open InverseFirstPriorityParents
variable {ι:Type*} [DecidableEq ι] {Jo:ℕ}

section
variable (x:Source ι Jo)

def eraseFirstQuotient :Source ι Jo:= {x with quotientSupport:=∅}
def fillFirstQuotient (D:Finset ι):Source ι Jo:={x with quotientSupport:=D}

omit [DecidableEq ι] in
@[simp] theorem erase_fillFirstQuotient (D:Finset ι):
    eraseFirstQuotient (fillFirstQuotient x D)=eraseFirstQuotient x:=rfl

omit [DecidableEq ι] in
@[simp] theorem eraseFirstQuotient_eq (hx:x.quotientSupport=∅):
    eraseFirstQuotient x=x:=by cases x;simpa [eraseFirstQuotient] using hx.symm

end

def globalParentSource (outer:Finset <| Source ι Jo)(pool:Finset ι)
    (selector:Source ι Jo→Finset ι→ℂ):Finset <| Source ι Jo:=
  outer.biUnion fun x=>pool.powerset.filter (fun D=>selector x D≠0) |>.image <| fillFirstQuotient x

omit [DecidableEq ι] in
theorem sum_globalParentSource {A:Type*}[AddCommMonoid A]
    (outer:Finset <| Source ι Jo)(pool:Finset ι)(selector:Source ι Jo→Finset ι→ℂ)
    (houter:∀x∈outer,x.quotientSupport=∅)(H:Source ι Jo→A):
    ∑x∈globalParentSource outer pool selector,H x=
      ∑x∈outer,∑D∈pool.powerset.filter (selector x ·≠0),H (fillFirstQuotient x D):=by
  unfold globalParentSource
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro x hx
    exact Finset.sum_image fun D hD E hE he=>congrArg Source.quotientSupport he
  · intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨D,hD,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨E,hE,he⟩:=Finset.mem_image.mp hz'
    have he':=congrArg eraseFirstQuotient he
    simp only [erase_fillFirstQuotient,eraseFirstQuotient_eq _ <| houter x hx,
      eraseFirstQuotient_eq _ <| houter y hy] at he'
    exact hxy he'.symm

end
open scoped Classical
open ActualEisensteinCubic SecondPassArithmetic RayFourExpansion InverseFirstPriorityParents
open InverseMomentWholePriorityParents InverseWholePriorityValidSource InversePrioritySecondSource
variable {ι σ:Type*}[DecidableEq ι][DecidableEq σ]{Jo:ℕ}
variable (p:ι→Eis)[MaximalSpans p]
  (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

variable (hp:∀i,p i≠0) (hinj:Function.Injective <| spans p) (outer:Finset <| Source ι Jo)
  (pool:Finset ι) (selector:Source ι Jo→Finset ι→ℂ) (houter:∀x∈outer,x.quotientSupport=∅)
  (extra:CubeCoordinates ι→Finset ι) (negative:Bool) (Ψ:Eis→*ℂ) (m:Eis)
include houter

theorem global_original_priority_slice (ray:RayCharacter×RayCharacter)(core:FirstCoreIndex)
    (H:Source ι Jo→ℂ):
    (∑x∈globalParentSource outer pool selector,
      globalPriorityOuter p hg negative Ψ m ray core
        (fun x=>(‖selector (eraseFirstQuotient x) x.quotientSupport‖:ℂ)) x*H x)=
    ∑x∈outer,∑D∈pool.powerset,
      (priorityOuter p hg x.cube negative Ψ m (selector x) ray core D:ℂ)*H (fillFirstQuotient x D):=by
  rw [sum_globalParentSource outer pool selector houter]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro D hD
  by_cases hs:selector x D≠0
  · rw [ite_eq_left hs]
    simp only [globalPriorityOuter,erase_fillFirstQuotient,eraseFirstQuotient_eq _ <| houter x hx]
    dsimp only [fillFirstQuotient,priorityOuter]
    simp only [norm_one,mul_one,Complex.ofReal_mul]
    ring
  · rw [ite_eq_right hs,priorityOuter_zero p hg x.cube negative Ψ m (selector x) ray core D <| not_ne_iff.mp hs]
    simp

theorem global_second_energy_source (slots:Finset σ)(lists:σ→Finset ι)(a:σ→ι→ℂ)
    (om:ℝ→ℂ)(X t Y:ℝ):
    (∑x∈outer,firstWholePrioritySecondEnergy p hp hg hinj pool x.cube x.firstCommon
      (extra x.cube) negative Ψ m (primeSubsetGenerator (spans p) x.firstDivisor)
      slots lists a (selector x) om X t Y)=
    32*512*(2:ℝ)^slots.card*∑ray:RayCharacter×RayCharacter,∑core:FirstCoreIndex,∑J∈slots.powerset,
      (∑x∈globalParentSource outer pool selector,
        globalPriorityOuter p hg negative Ψ m ray core
          (fun x=>(‖selector (eraseFirstQuotient x) x.quotientSupport‖:ℂ)) x*
        (‖primeMark J lists a <| wholeExtractedSupport (fun x=>extra x.cube) negative x‖^2:ℝ)*
        parentPoisson p hp hg hinj pool negative Ψ m slots J (lists ·\extra x.cube)
          a om X t Y ray core (parent p x)).re:=by
  have hs (ray:RayCharacter×RayCharacter)(core:FirstCoreIndex)(J:Finset σ):
      (∑x∈globalParentSource outer pool selector,
        globalPriorityOuter p hg negative Ψ m ray core
          (fun x=>(‖selector (eraseFirstQuotient x) x.quotientSupport‖:ℂ)) x*
        (‖primeMark J lists a <| wholeExtractedSupport (fun x=>extra x.cube) negative x‖^2:ℝ)*
        parentPoisson p hp hg hinj pool negative Ψ m slots J (lists ·\extra x.cube)
          a om X t Y ray core (parent p x))=
      ∑x∈outer,∑D∈pool.powerset,(priorityOuter p hg x.cube negative Ψ m (selector x) ray core D:ℂ)*
        (‖primeMark J lists a <| extra x.cube∪((if negative then x.cube.rightDivisor else x.cube.leftDivisor)∪x.firstCommon)∪D‖^2:ℝ)*
        wholePriorityPoisson p hp hg hinj pool x.cube x.firstCommon x.firstDivisor (extra x.cube)
          negative Ψ m slots J lists a om X t Y ray core D:=by
    simp_rw [mul_assoc]
    rw [global_original_priority_slice p hg outer pool selector houter negative Ψ m ray core]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro D hD
    rw [show wholeExtractedSupport (fun x=>extra x.cube) negative (fillFirstQuotient x D)=
        extra x.cube∪((if negative then x.cube.rightDivisor else x.cube.leftDivisor)∪x.firstCommon)∪D by
      simp only [wholeExtractedSupport,extractedSupport,fillFirstQuotient,Finset.union_assoc]]
    rw [show fillFirstQuotient x D = fixedPoint x.cube x.firstCommon x.firstDivisor x.oldAssigned D by
      cases x;rfl]
    change (priorityOuter p hg x.cube negative Ψ m (selector x) ray core D:ℂ)*
      ((‖primeMark J lists a <| extra x.cube∪((if negative then x.cube.rightDivisor else x.cube.leftDivisor)∪x.firstCommon)∪D‖^2:ℝ)*
        parentPoisson p hp hg hinj pool negative Ψ m slots J (lists ·\extra x.cube)
          a om X t Y ray core (parent p <| fixedPoint x.cube x.firstCommon x.firstDivisor x.oldAssigned D)) = _
    rw [parentPoisson_fixed_whole p hp hg hinj]
  simp_rw [hs]
  simp only [Complex.re_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
  unfold firstWholePrioritySecondEnergy
  simp only [Finset.mul_sum,wholePriorityPoisson,priorityOuter]
  rw [Finset.sum_comm (s:=outer)]
  apply Finset.sum_congr rfl
  intro ray hray
  simp_rw [Finset.sum_comm (s:=pool.powerset) (t:=(Finset.univ : Finset FirstCoreIndex))]
  rw [Finset.sum_comm (s:=outer)]
  apply Finset.sum_congr rfl
  intro core hcore
  simp_rw [Finset.sum_comm (s:=pool.powerset) (t:=slots.powerset)]
  rw [Finset.sum_comm (s:=outer)]
  apply Finset.sum_congr rfl
  intro J hJ
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro D hD
  ring

end OAI.SevenEighths.InverseMoment
