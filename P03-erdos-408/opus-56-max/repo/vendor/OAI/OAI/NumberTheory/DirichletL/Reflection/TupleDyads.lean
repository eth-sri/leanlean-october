module

public import OAI.NumberTheory.DirichletL.Reflection.FixedTuples
public import OAI.NumberTheory.DirichletL.Descent.Dyadic

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CanonicalQuadraticSieve InverseMoment

noncomputable section

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

section
variable (tuples : Finset (σ→Ideal Eis)) (H : ℝ)

def activeTupleDyad
    (i)  :=
  tuples.filter fun p => divisorDyadicLabel H (slotTupleProduct p)=i

section
variable (hn : ∀ p∈tuples,1≤(Ideal.absNorm (slotTupleProduct p):ℝ) ∧ (Ideal.absNorm (slotTupleProduct p):ℝ)≤H) (i : Fin (columnDyadicLength H+1))
include hn

omit [DecidableEq σ] in
lemma activeTupleDyad_bounds (p) (hp : p∈activeTupleDyad tuples H i) :
    divisorDyadicScale i.val≤ Ideal.absNorm (slotTupleProduct p) ∧
      Ideal.absNorm (slotTupleProduct p) ≤2*divisorDyadicScale i.val := by
  obtain ⟨hpt,he⟩ := Finset.mem_filter.mp hp
  have hh := divisorDyadicLabel_bounds H (slotTupleProduct p) (hn p hpt).1 (hn p hpt).2
  rw [he] at hh
  constructor
  · exact max_le (hn p hpt).1 hh.1.le
  · have ht : (2:ℝ)^i.val/2≤divisorDyadicScale i.val := le_max_right _ _
    linarith

omit [DecidableEq σ] in
lemma activeTupleDyad_scale_le (hi : (activeTupleDyad tuples H i).Nonempty) :
    divisorDyadicScale i.val≤H := by
  obtain ⟨p,hp⟩ := hi
  exact (activeTupleDyad_bounds tuples H hn i p hp).1.trans (hn p (Finset.mem_filter.mp hp).1).2

end

end

omit [DecidableEq σ] in
lemma slotTupleProduct_norm_bound (L : σ→Finset (Ideal Eis)) (H : σ→ℝ)
    (hzero : ∀ i,∀ P∈L i,P≠0) (hH : ∀ i,∀ P∈L i,(Ideal.absNorm P:ℝ)≤H i)
    (p) (hp : ∀ i,p i∈L i) :
    1≤(Ideal.absNorm (slotTupleProduct p):ℝ) ∧ Ideal.absNorm (slotTupleProduct p) ≤∏ i,H i := by
  have hn : slotTupleProduct p≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hzero i _ (hp i))
  refine ⟨QuadraticMainBoundary.norm_one_le hn,?_⟩
  change (Ideal.absNorm (∏ i,p i):ℝ)≤_
  rw [map_prod,Nat.cast_prod]
  exact Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hH i _ (hp i))
