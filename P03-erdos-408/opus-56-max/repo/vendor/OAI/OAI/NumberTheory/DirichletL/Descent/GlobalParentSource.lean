module

public import OAI.NumberTheory.DirichletL.Descent.GlobalPriorityPhysical

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.InverseMoment

open InverseFirstPriorityParents

variable {ι:Type*} [DecidableEq ι] {Jo:ℕ}

section
variable (x : Source ι Jo)

def eraseFirstQuotient := {x with quotientSupport:=∅}

section
variable (D : Finset ι)

def fillFirstQuotient :={x with quotientSupport:=D}

omit [DecidableEq ι] in
@[simp] theorem erase_fillFirstQuotient:
    eraseFirstQuotient (fillFirstQuotient x D)=eraseFirstQuotient x:=rfl

end

omit [DecidableEq ι] in
@[simp] theorem eraseFirstQuotient_eq(hx:x.quotientSupport=∅):
    eraseFirstQuotient x=x:=by cases x;simpa [eraseFirstQuotient] using hx.symm

end

def globalParentSource (outer:Finset (Source ι Jo))(pool:Finset ι)
    (selector:Source ι Jo→Finset ι→ℂ) :=
  outer.biUnion (fun x=>(pool.powerset.filter (fun D=>selector x D≠0)).image (fillFirstQuotient x))

omit [DecidableEq ι] in
theorem sum_globalParentSource {A }[AddCommMonoid A]
    (outer)(pool)(selector)
    (houter:∀x∈outer,x.quotientSupport=∅)(H:Source ι Jo→A):
    ∑x∈globalParentSource outer pool selector,H x=
      ∑x∈outer,∑D∈pool.powerset.filter (fun D=>selector x D≠0),H (fillFirstQuotient x D) :=by
  unfold globalParentSource
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro x hx
    exact Finset.sum_image (fun D hD E hE he=>congrArg Source.quotientSupport he)
  · intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    grind [erase_fillFirstQuotient, eraseFirstQuotient_eq]
