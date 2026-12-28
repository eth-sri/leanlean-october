module

public import OAI.NumberTheory.DirichletL.Inversion.FirstPriorityParents
public import OAI.NumberTheory.DirichletL.Descent.FirstWholeCubePriority

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.InverseMomentWholePriorityParents

open SecondPassArithmetic InverseMoment InverseInitialArithmetic InverseFirstPriorityParents

local notation "O" => ActualEisensteinCubic.O

variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ] {Jo : ℕ}

def wholeExtractedSupport (extra : Source ι Jo→Finset ι)
    (negative) (x)  := extra x∪extractedSupport negative x

variable (p : ι→O) [∀ i,(Ideal.span {p i}).IsMaximal]

section
variable (extra : Source ι Jo→Finset ι)

section
variable (source : Finset (Source ι Jo)) (negative : Bool) (J : Finset σ) (lists : σ→Finset ι)

def wholeAssignmentSource  :=
  (source ×ˢ J.pi lists ×ˢ J.pi lists).filter
    (fun q=>∀ i,pairedSlotAssignment J J q.2 i∈wholeExtractedSupport extra negative q.1)

def wholeAssignedParents  :=
  (wholeAssignmentSource extra source negative J lists).image (attach p J)

end

section
variable (hinj : Function.Injective (fun i=>Ideal.span {p i}))
include hinj

theorem sum_wholeAssignedParents
    {A } [AddCommMonoid A] (source : Finset (Source ι Jo)) (negative : Bool)
    (J : Finset σ) (lists) (H : SecondParentSource ι (Jo+(J.card+J.card))→A) :
    ∑ y∈wholeAssignedParents p extra source negative J lists,H y =
      ∑ x∈source,∑ q∈ J.pi (fun i=>lists i∩wholeExtractedSupport extra negative x) ×ˢ
        J.pi (fun i=>lists i∩wholeExtractedSupport extra negative x),H (attach p J (x,q)) := by
  rw [wholeAssignedParents,Finset.sum_image (fun _ _ _ _ h=>attach_injective p hinj J h)]
  rw [wholeAssignmentSource,Finset.sum_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x hx
  rw [←Finset.sum_filter]
  dsimp only
  rw [paired_assignment_filter]

theorem wholePaired_parent_sq_sum
    (source : Finset (Source ι Jo)) (negative : Bool) (J : Finset σ) (lists)
    (a) (w : Source ι Jo→ℂ) (H : SecondParentSource ι Jo→ℂ) :
    ∑ x∈source,w x*(‖primeMark J lists a (wholeExtractedSupport extra negative x)‖^2 : ℝ)*H (parent p x) =
    ∑ y∈wholeAssignedParents p extra source negative J lists,
      coefficient p J a w y*H (forgetAppended y) := by
  simpa only [Complex.sq_norm,Complex.normSq_eq_conj_mul_self,starRingEnd_apply] using
    by
        rw [sum_wholeAssignedParents p extra hinj]
        apply Finset.sum_congr rfl
        intro x hx
        rw [paired_primeMark_assignments]
        simp only [Finset.mul_sum,Finset.sum_mul,coefficient_attach p hinj,forget_attach]

end

section
variable (source : Finset (Source ι Jo)) (negative : Bool) (J : Finset σ) (lists : σ→Finset ι)

lemma mem_wholeAssignmentSource
    (x) (q : (∀ i∈J,ι)× ∀ i∈J,ι) :
    (x,q)∈wholeAssignmentSource extra source negative J lists ↔ x∈source ∧
      q∈ J.pi (fun i=>lists i∩wholeExtractedSupport extra negative x) ×ˢ
        J.pi (fun i=>lists i∩wholeExtractedSupport extra negative x) := by
  rw [←paired_assignment_filter]
  simp only [wholeAssignmentSource,Finset.mem_filter,Finset.mem_product]
  tauto

theorem mem_wholeAssignedParents (y) :
    y∈wholeAssignedParents p extra source negative J lists ↔
      ∃ x∈source,∃ q∈ J.pi (fun i=>lists i∩wholeExtractedSupport extra negative x) ×ˢ
        J.pi (fun i=>lists i∩wholeExtractedSupport extra negative x),attach p J (x,q)=y := by
  simp only [wholeAssignedParents,Finset.mem_image]
  grind [mem_wholeAssignmentSource]

end

theorem whole_attach_old_support
    (negative : Bool) (J : Finset σ) (lists : σ→Finset ι)
    (x : Source ι Jo) (hx : SourceValid p x) (he : extra x⊆x.cube.support)
    (q : (∀ i∈J,ι)× ∀ i∈J,ι)
    (hq : q∈ J.pi (fun i=>lists i∩wholeExtractedSupport extra negative x) ×ˢ
      J.pi (fun i=>lists i∩wholeExtractedSupport extra negative x)) :
    ∀ i,((attach p J (x,q)).oldAssigned i).val∣
      sourceIdeal p (attach p J (x,q)).cube.support*
        sourceIdeal p (attach p J (x,q)).firstCommon*(attach p J (x,q)).quotient := by
  have hh : ∀ i,pairedSlotAssignment J J q i∈wholeExtractedSupport extra negative x := by
    have hf : q∈(J.pi lists ×ˢ J.pi lists).filter
        (fun q=>∀ i,pairedSlotAssignment J J q i∈wholeExtractedSupport extra negative x) := by
      rwa [paired_assignment_filter]
    grind
  intro i
  refine Fin.addCases (fun k=>?_) (fun k=>?_) i
  · simpa only [attach,appendParent,parent,Fin.addCases_left] using hx.old_support k
  · simpa only [attach,appendParent,parent,Fin.addCases_right] using
      by
          have hx := hx.admissible
          have hi := (hh k)
          obtain hi|hi := Finset.mem_union.mp hi
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (source_prime_dvd p _ (OAI.SevenEighths.InverseMoment.pairedSlotAssignment J J q k) (he hi)) _) _
          · obtain hi|hi := Finset.mem_union.mp hi
            · obtain hi|hi := Finset.mem_union.mp hi
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (source_prime_dvd p _ (OAI.SevenEighths.InverseMoment.pairedSlotAssignment J J q k) (by
                    cases negative <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hi
                    · exact hx.1 hi
                    · exact hx.2 hi)) _) _
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (source_prime_dvd p _ (OAI.SevenEighths.InverseMoment.pairedSlotAssignment J J q k) hi) _) _
            · exact dvd_mul_of_dvd_right (source_prime_dvd p _ (OAI.SevenEighths.InverseMoment.pairedSlotAssignment J J q k) hi) _

end

theorem whole_assigned_family_conditions (hp : ∀ i,p i≠0)
    (extra : Source ι Jo→Finset ι)
    (source : Finset (Source ι Jo)) (hs : ∀ x∈source,SourceValid p x)
    (he : ∀ x∈source,extra x⊆x.cube.support)
    (negative : Bool) (J : Finset σ) (lists)
    (expansion)
    (hE : ∀ y∈wholeAssignedParents p extra source negative J lists,
      ∀ x∈expansion y,x.divisor⊆x.sourceCommon) :
    ActualSecondSourceConditions p
      (attachedSecondFamily (wholeAssignedParents p extra source negative J lists) expansion) := by
  apply attached_family_conditions p _ _
  · intro y hy
    obtain ⟨x,hx,q,hq,rfl⟩ := (mem_wholeAssignedParents p extra source negative J lists y).mp hy
    exact (hs x hx).admissible
  · intro y hy
    obtain ⟨x,hx,q,hq,rfl⟩ := (mem_wholeAssignedParents p extra source negative J lists y).mp hy
    exact (hs x hx).common_disjoint
  · intro y hy
    obtain ⟨x,hx,q,hq,rfl⟩ := (mem_wholeAssignedParents p extra source negative J lists y).mp hy
    exact (hs x hx).first_divisor
  · exact hE
  · intro y hy
    obtain ⟨x,hx,q,hq,rfl⟩ := (mem_wholeAssignedParents p extra source negative J lists y).mp hy
    exact whole_attach_old_support p extra negative J lists x (hs x hx) (he x hx) q hq
  · intro y hy
    obtain ⟨x,hx,q,hq,rfl⟩ := (mem_wholeAssignedParents p extra source negative J lists y).mp hy
    exact sourceIdeal_ne_zero p hp x.quotientSupport
