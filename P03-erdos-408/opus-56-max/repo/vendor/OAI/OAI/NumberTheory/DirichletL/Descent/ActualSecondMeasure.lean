module

public import OAI.NumberTheory.DirichletL.Descent.ActualSecondProfile
public import OAI.NumberTheory.DirichletL.Descent.ProfileIntegral

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

variable {κ ι : Type*} [DecidableEq ι] (source : Finset κ) (F : Finset ι) (x : κ → SecondProfileData ι)

def secondProfileIndices  :=
  source.sigma (fun j => (F \ (x j).overlap).powerset ×ˢ (F \ (x j).overlap).powerset)

lemma mem_secondProfileIndices
    (j) : j ∈ secondProfileIndices source F x ↔
      j.1 ∈ source ∧ j.2.1 ∈ (F \ (x j.1).overlap).powerset ∧
        j.2.2 ∈ (F \ (x j.1).overlap).powerset := by
  simp only [secondProfileIndices,Finset.mem_sigma,Finset.mem_product]
