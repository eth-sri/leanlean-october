module

public import OAI.NumberTheory.DirichletL.Descent.SecondSupportedEnergy

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.InverseMoment

local notation "O" => ActualEisensteinCubic.O

variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]

section
variable {Jo : ℕ} (J₁ J₂ : Finset σ) (L₁ L₂ : MarkedSecondSource ι Jo 0→σ→Finset ι)

def varyingAssignedGate
    (x)  :=
  (∀ i hi,x.newAssigned (Fin.castAdd J₂.card (J₁.equivFin ⟨i,hi⟩))∈L₁ (eraseSecondSlots x) i) ∧
  ∀ i hi,x.newAssigned (Fin.natAdd J₁.card (J₂.equivFin ⟨i,hi⟩))∈L₂ (eraseSecondSlots x) i

omit [DecidableEq ι] in
lemma varyingAssignedGate_attach
    (x) (q : (∀ i∈J₁,ι)× ∀ i∈J₂,ι) :
    varyingAssignedGate J₁ J₂ L₁ L₂ (attachPairedSlots J₁ J₂ (x,q)) ↔
      q.1∈J₁.pi (L₁ x) ∧ q.2∈J₂.pi (L₂ x) := by
  simp only [varyingAssignedGate,attachPairedSlots,erase_attachSecondSlots]
  simp only [attachSecondSlots,pairedSlotAssignment,
    Fin.addCases_left,Fin.addCases_right,indexedSlotAssignment_apply,Finset.mem_pi]

end

def varyingAssignedSource {Jo } (source)
    (J₁ J₂) (base₁ base₂)
    (L₁ L₂ : MarkedSecondSource ι Jo 0→σ→Finset ι) :=
  (assignedSecondSource source J₁ J₂ base₁ base₂).filter (varyingAssignedGate J₁ J₂ L₁ L₂)

theorem varyingAssignedSource_sum {Jo } (source : Finset (MarkedSecondSource ι Jo 0))
    (J₁ J₂ : Finset σ) (base₁ base₂)
    (L₁ L₂)
    (hL₁ : ∀ x∈source,∀ i∈J₁,L₁ x i⊆base₁ i)
    (hL₂ : ∀ x∈source,∀ i∈J₂,L₂ x i⊆base₂ i)
    (F : MarkedSecondSource ι Jo (J₁.card+J₂.card)→ℂ) :
    ∑ x∈varyingAssignedSource source J₁ J₂ base₁ base₂ L₁ L₂,F x =
      ∑ y∈source,∑ q∈ J₁.pi (fun i=>L₁ y i∩(y.second.sourceCommon∪y.second.overlap)) ×ˢ
        J₂.pi (fun i=>L₂ y i∩(y.second.sourceCommon∪y.second.overlap)),F (attachPairedSlots J₁ J₂ (y,q)) := by
  rw [varyingAssignedSource,Finset.sum_filter,assignedSecondSource_sum]
  apply Finset.sum_congr rfl
  intro y hy
  rw [←Finset.sum_filter]
  congr 1
  ext q
  simp only [Finset.mem_filter,Finset.mem_product,varyingAssignedGate_attach,Finset.mem_pi,Finset.mem_inter]
  grind

variable (p : ι→O) (hp : ∀ i,p i≠0) [∀ i,(Ideal.span {p i}).IsMaximal]

include hp in
theorem actual_second_varying_lists_weighted_count
    (hpr : ∀ i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)
    (hcop : Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i})))
    (hinj : Function.Injective (fun i=>Ideal.span {p i}))
    {Jo } (u v : Oˣ) (source : Finset (MarkedSecondSource ι Jo 0))
    (hs : ActualSecondSourceConditions p source)
    (J₁ J₂ : Finset σ) (base₁ base₂)
    (L₁ L₂)
    (hL₁ : ∀ x∈source,∀ i∈J₁,L₁ x i⊆base₁ i)
    (hL₂ : ∀ x∈source,∀ i∈J₂,L₂ x i⊆base₂ i)
    (a₁ a₂)
    (ha₁ : ∀ i∈J₁,∀ q∈base₁ i,‖a₁ i q‖≤1)
    (ha₂ : ∀ i∈J₂,∀ q∈base₂ i,‖a₂ i q‖≤1)
    (labels) (rows)
    (hchild : ∀ x∈source,(actualSecondChild p u v x).2.1∈labels ∧ (actualSecondChild p u v x).2.2∈rows)
    (K) (ho : Jo≤2*K) (hJ₁ : J₁.card≤K) (hJ₂ : J₂.card≤K)
    (w : MarkedSecondSource ι Jo 0→ℂ) (hw : ∀ x∈source,‖w x‖≤1) (F G) :
    ‖∑ x∈source,w x*(star (primeMark J₁ (L₁ x) a₁ (x.second.sourceCommon∪x.second.overlap))*
      primeMark J₂ (L₂ x) a₂ (x.second.sourceCommon∪x.second.overlap))*
      F (actualSecondChild p u v x)*star (G (actualSecondChild p u v x))‖ ≤
    Real.sqrt (∑ γ∈actualSecondTriples p u v (varyingAssignedSource source J₁ J₂ base₁ base₂ L₁ L₂),
      tripleDivisorWeight K γ*secondLabelEnergy K labels rows F γ)*
    Real.sqrt (∑ γ∈actualSecondTriples p u v (varyingAssignedSource source J₁ J₂ base₁ base₂ L₁ L₂),
      tripleDivisorWeight K γ*secondLabelEnergy K labels rows G γ) := by
  let S := varyingAssignedSource source J₁ J₂ base₁ base₂ L₁ L₂
  have hsub : S⊆assignedSecondSource source J₁ J₂ base₁ base₂ := Finset.filter_subset _ _
  have hs' : ActualSecondSourceConditions p S :=
    (show ActualSecondSourceConditions p (assignedSecondSource source J₁ J₂ base₁ base₂) by
        constructor
        all_goals
          intro x hx
          obtain ⟨y,hy,q,rfl,hq⟩ := (show ∀ x ∈ assignedSecondSource source J₁ J₂ base₁ base₂, ∃ y ∈ source, ∃ q, attachPairedSlots J₁ J₂ (y,q)=x ∧ ∀ j, pairedSlotAssignment J₁ J₂ q j ∈ y.second.sourceCommon∪y.second.overlap by
              intro x hx
              obtain ⟨⟨y,q⟩,hmem,he⟩ := Finset.mem_image.mp hx
              grind) x hx
        · exact hs.admissible y hy
        · exact hs.common_disjoint y hy
        · exact hs.first_divisor y hy
        · exact hs.second_divisor y hy
        · exact hs.old_support y hy
        · exact hq
        · exact hs.quotient_nonzero y hy).mono p hsub
  have herase : ∀ x∈S,eraseSecondSlots x∈source := by
    intro x hx
    obtain ⟨y,hy,q₁,hq₁,q₂,hq₂,rfl⟩ := (mem_assignedSecondSource source J₁ J₂ base₁ base₂ x).mp (hsub hx)
    simpa only [attachPairedSlots,erase_attachSecondSlots] using hy
  let w' := fun x : MarkedSecondSource ι Jo (J₁.card+J₂.card)=>
    w (eraseSecondSlots x)*assignedSecondCoefficient J₁ J₂ a₁ a₂ x
  have he := show ∑ y∈source,w y*(star (primeMark J₁ (L₁ y) a₁ (y.second.sourceCommon∪y.second.overlap))* primeMark J₂ (L₂ y) a₂ (y.second.sourceCommon∪y.second.overlap))*(fun x=>F (actualSecondChild p u v x)*star (G (actualSecondChild p u v x))) y = ∑ x∈varyingAssignedSource source J₁ J₂ base₁ base₂ L₁ L₂, w (eraseSecondSlots x)*assignedSecondCoefficient J₁ J₂ a₁ a₂ x *(fun x=>F (actualSecondChild p u v x)*star (G (actualSecondChild p u v x))) (eraseSecondSlots x) by
      rw [varyingAssignedSource_sum source J₁ J₂ base₁ base₂ L₁ L₂ hL₁ hL₂]
      apply Finset.sum_congr rfl
      intro y hy
      rw [paired_primeMark_assignments]
      simp only [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q hq
      rw [assignedSecondCoefficient_attach]
      simp only [attachPairedSlots,erase_attachSecondSlots]
  simp only [actualSecondChild_erase,←mul_assoc] at he
  simp only [←mul_assoc]
  rw [he]
  exact actual_second_weighted_count p hp hpr hcop hinj u v S hs' labels rows (by
      intro x hx
      simpa only [actualSecondChild_erase] using hchild (eraseSecondSlots x) (herase x hx)) K ho
    (by omega) w' (by
        intro x hx
        rw [show w' x=w (eraseSecondSlots x)*assignedSecondCoefficient J₁ J₂ a₁ a₂ x from rfl,norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hw _ (herase x hx))).trans
          (by
              obtain ⟨y,hy,q₁,hq₁,q₂,hq₂,rfl⟩ := (mem_assignedSecondSource source J₁ J₂ base₁ base₂ x).mp (hsub hx)
              rw [assignedSecondCoefficient_attach]
              exact pairedSlotWeight_norm_le_one J₁ J₂ base₁ base₂ a₁ a₂ _ (q₁,q₂)
                (Finset.mem_product.mpr ⟨hq₁,hq₂⟩) ha₁ ha₂)) F G
