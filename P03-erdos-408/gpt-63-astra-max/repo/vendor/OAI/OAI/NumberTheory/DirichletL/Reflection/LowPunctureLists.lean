module

public import OAI.NumberTheory.DirichletL.Reflection.PuncturedMarks
public import OAI.NumberTheory.DirichletL.Reflection.SlotMass

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase
open scoped Classical
open CanonicalRowCompletion InverseMoment
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

section
variable (lists : σ→EisIdeals)

section
variable (S : EisIdeals)

def punctureLists : σ→EisIdeals :=
  fun i => lists i |>.filter fun P => P∉S

def punctureListLift (p : ∀ i,punctureLists lists S i) : ∀ i,lists i :=
  fun i => ⟨p i |>.val,Finset.mem_filter.mp (p i).property |>.1⟩

def punctureListEquiv :
    (∀ i,punctureLists lists S i) ≃ {p : ∀ i,lists i // ∀ i,(p i).val∉S} where
  toFun p := ⟨punctureListLift lists S p,fun i => Finset.mem_filter.mp (p i).property |>.2⟩
  invFun p i := ⟨p.val i |>.val,Finset.mem_filter.mpr ⟨p.val i |>.property,p.property i⟩⟩
  left_inv _p := rfl
  right_inv _p := rfl

lemma sum_puncture_lists
    (f : (∀ i,lists i)→ℂ) (hz : ∀ p,(∃ i,(p i).val∈S) → f p=0) :
    (∑ p : ∀ i,lists i,f p)=∑ p : ∀ i,punctureLists lists S i,f (punctureListLift lists S p) := by
  have he := punctureListEquiv lists S |>.sum_comp fun p => f p.val
  calc
    _ = _ := by
      grind
    _ = _ := Eq.trans (sum_subtype_dite_decidable (fun p : ∀ i,lists i => ∀ i,(p i).val∉S) fun p _ => f p).symm he.symm

end

theorem original_completed_puncture_lists
    (hprime : ∀ i,∀ P∈lists i,Prime P) (S : EisIdeals)
    (Ψ : Eis→*ℂ) (m f z : Eis) (W : ℝ→ℂ) (X : ℝ) (w : ∀ i,lists i→ℂ) :
    (∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT
      (rowTwist Ψ (m*excludedGenerator S) f z) W X
      (∏ i,if (p i).val∣· then (1:ℂ) else 0))=
    ∑ p : ∀ i,punctureLists lists S i,(∏ i,w i (punctureListLift lists S p i))*markedCompletedT
      (rowTwist Ψ (m*excludedGenerator S) f z) W X
      (∏ i,if (p i).val∣· then (1:ℂ) else 0) := by
  apply sum_puncture_lists lists S
  intro p hp
  obtain ⟨i,hi⟩ := hp
  have hz := markedCompletedT_zero_punctured Ψ (m*excludedGenerator S) f z (p i).val
    (hprime i _ (p i).property) (p i |>.val.mul_mem_left m <| excludedGenerator_mem S hi) W X (∏ j,if (p j).val∣· then (1:ℂ) else 0)
    fun A hA => Finset.prod_eq_zero (Finset.mem_univ i) <| ite_eq_right hA
  exact mul_eq_zero_of_right _ hz

def actualPuncturePrimes (m : Eis) : EisIdeals :=
  Finset.univ.biUnion lists |>.filter fun P => m∈P

omit [DecidableEq σ] in
lemma actualPuncturePrimes_mem (m : Eis)
    (i : σ) (P : EisIdeal) (hP : P∈lists i) :
    P∈actualPuncturePrimes lists m ↔ m∈P := by
  simp only [actualPuncturePrimes,Finset.mem_filter]
  exact and_iff_right <| Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hP⟩

end

lemma puncture_period_coprime (Q : EisIdeal) (m : Eis) (hQ : Q∣⟮m⟯)
    (P : EisIdeal) (hP : P.IsMaximal) (hm : m∉P) : IsCoprime Q P := by
  let := hP
  exact maximal_coprime_of_not_dvd P ⟮m⟯ (by
    intro h
    exact hm <| Ideal.dvd_iff_le.mp h <| Ideal.subset_span <| Set.mem_singleton m) |>.symm.of_isCoprime_of_dvd_left hQ

theorem original_completed_actual_puncture_lists (lists : σ→EisIdeals)
    (hprime : ∀ i,∀ P∈lists i,Prime P)
    (Ψ : Eis→*ℂ) (m f z : Eis) (W : ℝ→ℂ) (X : ℝ) (w : ∀ i,lists i→ℂ) :
    (∑ p : ∀ i,lists i,(∏ i,w i (p i))*markedCompletedT
      (rowTwist Ψ m f z) W X
      (∏ i,if (p i).val∣· then (1:ℂ) else 0))=
    ∑ p : ∀ i,punctureLists lists (actualPuncturePrimes lists m) i,
      (∏ i,w i (punctureListLift lists (actualPuncturePrimes lists m) p i))*markedCompletedT
      (rowTwist Ψ m f z) W X
      (∏ i,if (p i).val∣· then (1:ℂ) else 0) := by
  apply sum_puncture_lists lists <| actualPuncturePrimes lists m
  intro p hp
  obtain ⟨i,hi⟩ := hp
  have hz := markedCompletedT_zero_punctured Ψ m f z (p i).val
    (hprime i _ (p i).property) (Finset.mem_filter.mp hi).2 W X (∏ j,if (p j).val∣· then (1:ℂ) else 0)
    fun A hA => Finset.prod_eq_zero (Finset.mem_univ i) <| ite_eq_right hA
  exact mul_eq_zero_of_right _ hz

end OAI.SevenEighths.InverseReflectedPhase
