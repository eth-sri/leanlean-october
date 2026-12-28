module

public import OAI.NumberTheory.DirichletL.RayPrimeNormalizer
public import OAI.NumberTheory.DirichletL.Detector.PrincipalResidueActual

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbeRaySlots

open ProbePhysical PNT.AnnularPrimeMass

local notation "Id" => Ideal HeckeFamily.O

section
variable (C : Set Id) (S : Finset Id)

section
variable (a b x : ℝ)

def pool : Finset PrimeIdeal :=
  (annularPrimeIdeals C a b x \ S).subtype (fun P=>Prime P)

@[simp] theorem mem_pool (P : PrimeIdeal) :
    P∈pool C S a b x ↔ P.val∈C ∧ ⌊x*a⌋₊<Ideal.absNorm P.val ∧
      Ideal.absNorm P.val≤⌊x*b⌋₊ ∧ P.val∉S := by
  simp only [pool,Finset.mem_subtype,Finset.mem_sdiff,mem_annularPrimeIdeals,P.property]
  tauto

end

theorem pool_norm_bounds {a b x }
    (ha : 0≤a) (hab : a≤b) (hx : 0<x) (P) (hP : P∈pool C S a b x) :
    x*a< Ideal.absNorm P.val ∧ Ideal.absNorm P.val ≤x*b :=
  norm_bounds_of_mem_annularPrimeIdeals ha hab hx
    (Finset.mem_sdiff.mp (Finset.mem_subtype.mp hP)).1

lemma pool_sum (a b x) (f : Id→ℝ) :
    ∑P∈pool C S a b x,f P.val =∑P∈annularPrimeIdeals C a b x\S,f P := by
  apply Finset.sum_bij (fun P _=>P.val)
  · intro P hP
    exact Finset.mem_subtype.mp hP
  · grind
  · intro P hP
    exact ⟨⟨P,((mem_annularPrimeIdeals C a b x P).mp (Finset.mem_sdiff.mp hP).1).2.1⟩,Finset.mem_subtype.mpr hP,rfl⟩
  simp

theorem pool_mass_eq_deleted (W)
    {a b x } (ha : 0<a) (hab : a≤b)
    (hsupp : Function.support W⊆Set.Ioo a b) (hx : 0<x) :
    ∑P∈pool C S a b x,W (Ideal.absNorm P.val /x)*(Ideal.absNorm P.val:ℝ)^(-(5/6:ℝ)) =
      weightedPrimeSumDeleted C S W x := by
  rw [pool_sum C S a b x (fun P=>W (Ideal.absNorm P /x)* Ideal.absNorm P ^(-(5/6))),
    weightedPrimeSumDeleted_eq_annular C S W ha hab hsupp hx]
  norm_num

end

variable (M : Id) [NeZero M]

variable (H : Subgroup (HeckeFamily.O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

include hH
