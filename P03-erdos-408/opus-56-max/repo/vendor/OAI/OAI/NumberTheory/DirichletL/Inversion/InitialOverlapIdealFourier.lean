module

public import OAI.NumberTheory.DirichletL.Inversion.InitialOverlapFourier
public import OAI.NumberTheory.DirichletL.Descent.CompleteMarkedPool

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.InverseInitialOverlapIdealFourier

variable {σ ι : Type*} [DecidableEq σ] [DecidableEq ι]

variable (primes : ι→Ideal Eis) (I : Finset σ)

section
variable (L : σ→Finset ι) (c : Ideal Eis)

def activeIndices  := (I.biUnion L).filter (fun p=>primes p∣c)

omit [DecidableEq σ] in
theorem activeIndices_mem {i } (hi : i∈I) {p } (hp : p∈L i) :
    p∈activeIndices primes I L c ↔ primes p∣c := by
  simp only [activeIndices,Finset.mem_filter]
  grind

end

omit [DecidableEq σ] [DecidableEq ι] in
theorem tuple_gate_product
    (a : σ→ι→ℂ) (p : ∀i∈I,ι) (c)
    (hc : Pairwise (Function.onFun IsCoprime (fun i:I=>primes (p i.val i.property)))) :
    (∏i∈I.attach,if primes (p i.val i.property)∣c then a i.val (p i.val i.property) else 0)=
      if ∏i∈I.attach,primes (p i.val i.property) ∣c then
        ∏i∈I.attach,a i.val (p i.val i.property) else 0 := by
  by_cases h : ∏i∈I.attach,primes (p i.val i.property) ∣c
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro i hi
    exact ite_eq_left ((Finset.dvd_prod_of_mem (fun i=>primes _) hi).trans h)
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := show ∃i:I,¬primes (p i.val i.property)∣c by
        by_contra hn
        push Not at hn
        apply h
        exact Finset.prod_dvd_of_coprime (hc.set_pairwise _) (fun i _=>hn i)
    exact Finset.prod_eq_zero (Finset.mem_attach _ i) (ite_eq_right hi)
