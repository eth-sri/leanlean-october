module

public import OAI.NumberTheory.DirichletL.Inversion.InitialCommonTuples
public import OAI.NumberTheory.DirichletL.Descent.CompleteMarkedPool

@[expose] public noncomputable section

namespace OAI

open ConcretePrimeRowBridge

open scoped Classical

namespace SevenEighths.InverseInitialCommonLists

open InverseMoment

variable (F L : Finset (Ideal Eis))

def poolList : Finset (primePool F) :=
  Finset.univ.filter (fun i=>i.val∈L)

theorem original_ideal_slot
    (hL:∀P∈L,Prime P)(a:Ideal Eis→ℂ)(A) :
    (∑P∈L,if P∣∏i∈A,i.val then a P else 0)=
      primeSlot (poolList F L) (fun i=>a i.val) A := by
  rw [←Finset.sum_filter,← show ((poolList F L).filter (fun i=>i∈A)).image Subtype.val= L.filter (fun P=>P∣∏i∈A,i.val) by
      ext P
      constructor
      · intro h
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hiL,hiA⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiL).2,Finset.dvd_prod_of_mem _ hiA⟩
      · intro h
        obtain ⟨hPL,hd⟩ := Finset.mem_filter.mp h
        obtain ⟨i,hi,hd⟩ := (hL P hPL).dvd_finsetProd_iff (fun i:primePool F=>i.val) |>.mp hd
        have he := (prime_dvd_prime_iff_eq (hL P hPL) (Ideal.prime_of_isPrime (NeZero.ne i.val) inferInstance)).mp hd
        refine Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨?_,hi⟩,he.symm⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he ▸ hPL⟩,
    Finset.sum_image (fun i _ j _ h=>Subtype.val_injective h)]
  simp only [primeSlot,←Finset.sum_filter]
