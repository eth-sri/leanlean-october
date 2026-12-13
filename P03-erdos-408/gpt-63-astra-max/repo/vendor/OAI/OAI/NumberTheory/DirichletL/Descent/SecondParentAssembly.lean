module

public import OAI.NumberTheory.DirichletL.Descent.SecondSourceAttachment

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment
open scoped Classical
open SecondPassArithmetic
open InverseInitialArithmetic (sourceIdeal)
variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]

section
variable {Jo : ℕ} (parents : Finset <| SecondParentSource ι Jo)
  (source : SecondParentSource ι Jo → Finset (SecondExpansionData ι))

def attachedSecondFamily :
    Finset <| MarkedSecondSource ι Jo 0 :=
  parents.biUnion fun parent => source parent |>.image <| attachSecondExpansion parent

omit [DecidableEq ι] in
theorem mem_attachedSecondFamily (x : MarkedSecondSource ι Jo 0) :
    x∈attachedSecondFamily parents source ↔
      secondParentOf x∈parents ∧ x.second∈source (secondParentOf x) := by
  simp only [attachedSecondFamily,Finset.mem_biUnion,Finset.mem_image]
  constructor
  · rintro ⟨parent,hp,y,hy,rfl⟩
    exact ⟨hp,hy⟩
  · rintro ⟨hp,hx⟩
    exact ⟨secondParentOf x,hp,x.second,hx,attachSecondExpansion_recover x⟩

omit [DecidableEq ι] in
theorem sum_attachedSecondFamily
    {A : Type*} [AddCommMonoid A] (H : MarkedSecondSource ι Jo 0 → A) :
    ∑ x∈attachedSecondFamily parents source,H x =
      ∑ parent∈parents,∑ x∈source parent,H (attachSecondExpansion parent x) := by
  unfold attachedSecondFamily
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro parent hp
    exact Finset.sum_image fun x hx y hy he => attachSecondExpansion_injective parent he
  · intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hy
    exact hab (congrArg secondParentOf he).symm

end
variable (p : ι → Eis) (hp : ∀ i,p i ≠ 0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i,ConcretePrimeRowBridge.goodLambda ∉ ⟮p i⟯)

omit [∀ (i : ι), ⟮p i⟯.IsMaximal] in
theorem attached_family_conditions {Jo : ℕ} (parents : Finset <| SecondParentSource ι Jo)
    (source : SecondParentSource ι Jo → Finset (SecondExpansionData ι))
    (ha : ∀ parent∈parents,parent.cube.Admissible)
    (hC : ∀ parent∈parents,Disjoint parent.firstCommon parent.cube.support)
    (hD : ∀ parent∈parents,parent.firstDivisor ⊆ parent.firstCommon∪parent.cube.support)
    (hE : ∀ parent∈parents,∀ x∈source parent,x.divisor ⊆ x.sourceCommon)
    (hold : ∀ parent∈parents,∀ i,(parent.oldAssigned i).val ∣
      sourceIdeal p parent.cube.support*sourceIdeal p parent.firstCommon*parent.quotient)
    (hq : ∀ parent∈parents,parent.quotient ≠ 0) :
    ActualSecondSourceConditions p <| attachedSecondFamily parents source := by
  have h (x : MarkedSecondSource ι Jo 0) (hx : x∈attachedSecondFamily parents source) :=
    mem_attachedSecondFamily parents source x |>.mp hx
  constructor
  · intro x hx; exact ha (secondParentOf x) (h x hx).1
  · intro x hx; exact hC (secondParentOf x) (h x hx).1
  · intro x hx; exact hD (secondParentOf x) (h x hx).1
  · grind
  · intro x hx i; exact hold (secondParentOf x) (h x hx).1 i
  · simp
  · intro x hx; exact hq (secondParentOf x) (h x hx).1

end OAI.SevenEighths.InverseMoment
