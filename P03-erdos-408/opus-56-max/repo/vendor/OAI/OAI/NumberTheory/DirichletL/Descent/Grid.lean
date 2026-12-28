module

public import OAI.NumberTheory.DirichletL.Descent.Dyadic

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

section

variable {M H C A : Type*} [DecidableEq M] [DecidableEq H] [DecidableEq C] [AddCommMonoid A]

variable (T : Finset ((M × H) × C))

def gridCommonSupport (m)  :=
  (T.filter fun u => u.1.1 = m).image Prod.snd

theorem finite_triple_support_reindex
    (f : (M × H) × C → A) :
    ∑ u ∈ T, f u = ∑ p ∈ T.image Prod.fst,
      ∑ c ∈ gridCommonSupport T p.1, if (p, c) ∈ T then f (p, c) else 0 := by
  have hp := Finset.sum_fiberwise_of_maps_to
    (s := T) (t := T.image Prod.fst) (g := Prod.fst)
    (fun u hu => Finset.mem_image.mpr ⟨u, hu, rfl⟩) f
  rw [← hp]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun u _ => u.2)
  · intro u hu
    obtain ⟨huT, hup⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huT, congrArg Prod.fst hup⟩, rfl⟩
    grind
  · grind
  · intro c hc
    exact ⟨(p, c), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).2, rfl⟩, rfl⟩
  grind

end

def HybridColumnData.gridIndex (d : HybridColumnData)  := ((d.residualN, d.residualB), d.common)

theorem HybridColumnData.gridIndex_injective_on_square (t) :
    Set.InjOn HybridColumnData.gridIndex {d | d.square = t} := by
  intro d hd e he hg
  have hm : d.residualN = e.residualN := congrArg (fun u => u.1.1) hg
  have hh : d.residualB = e.residualB := congrArg (fun u => u.1.2) hg
  have hc : d.common = e.common := congrArg Prod.snd hg
  have ht : d.square = e.square := hd.trans he.symm
  cases d
  cases e
  grind

def hybridGridSupport (D : Finset HybridColumnData)  := D.image HybridColumnData.gridIndex
