module

public import Erdos821.P4Bridge.Sites
public import Erdos821.P4Bridge.Support

@[expose] public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Bridge

open Blueprint.Graph P4Probe

noncomputable section

variable {P : PrimeGroups} {J ell m : ℕ}

def sharedRows (ν : Pattern P J ell m) (g : P.BigGroup)  :=
  Finset.univ \ ν.changed g.val

abbrev SharedRows (ν : Pattern P J ell m) := BigRowPartial (sharedRows ν)

abbrev SideRows (ν : Pattern P J ell m) (block) (side) :=
  BigRowPartial (patternAuxCoordinates ν block side)

section
variable (ν : Pattern P J ell m) (block : P.BigGroup → Bool)

lemma mem_sideRows
    (side) (g) (i) :
    i ∈ patternAuxCoordinates ν block side g ↔ block g = side ∧ i ∈ ν.changed g.val := by
  unfold patternAuxCoordinates
  grind

section
variable (s : SharedRows ν) (a : SideRows ν block false) (b : SideRows ν block true)

def rowJoin :
    P.BigLabels J := fun g i =>
  if hi : i ∈ ν.changed g.val then
    if hb : block g = false then a g ⟨i, (mem_sideRows ν block false g i).mpr ⟨hb, hi⟩⟩
    else b g ⟨i, (mem_sideRows ν block true g i).mpr ⟨by grind, hi⟩⟩
  else s g ⟨i, by simp [sharedRows, hi]⟩

section
variable (g : P.BigGroup)

@[simp] lemma rowJoin_shared (i : {i // i ∈ sharedRows ν g}) :
    rowJoin ν block s a b g i.val = s g i := by
  simp [rowJoin, by simpa [sharedRows] using i.property]

@[simp] lemma rowJoin_false (i : {i // i ∈ patternAuxCoordinates ν block false g}) :
    rowJoin ν block s a b g i.val = a g i := by
  have hi := (mem_sideRows ν block false g i.val).mp i.property
  simp [rowJoin, hi.1, hi.2]

@[simp] lemma rowJoin_true (i : {i // i ∈ patternAuxCoordinates ν block true g}) :
    rowJoin ν block s a b g i.val = b g i := by
  have hi := (mem_sideRows ν block true g i.val).mp i.property
  simp [rowJoin, hi.1, hi.2]

end

end

def rowSplit :
    P.BigLabels J ≃ SharedRows ν × SideRows ν block false × SideRows ν block true where
  toFun u := (fun g i => u g i.val, (fun g i => u g i.val), fun g i => u g i.val)
  invFun z := rowJoin ν block z.1 z.2.1 z.2.2
  left_inv u := by
    funext g i
    dsimp only
    unfold rowJoin
    simp
  right_inv z := by
    simp

end

section
variable (S : P.BigGroup → Finset (Fin J)) (x : BigRowPartial S)

def rowWeight  :=
  ∏ g, ∏ i, P.mu g.val (x g i)

def rowProduct  :=
  ∏ g, ∏ i, (x g i).val

end

lemma rowWeight_pos (hV : ∀ g, 0 < P.V g) (S : P.BigGroup → Finset (Fin J))
    (x : BigRowPartial S) : 0 < rowWeight S x := by
  apply Finset.prod_pos
  intro g _
  apply Finset.prod_pos
  intro i _
  exact graph_mu_pos P g.val (hV g.val) _

lemma rowProduct_pos (S : P.BigGroup → Finset (Fin J)) (x : BigRowPartial S) :
    0 < rowProduct S x := by
  apply Finset.prod_pos
  intro g _
  apply Finset.prod_pos
  intro i _
  exact (P.prime g.val _ (x g i).property).pos

lemma row_split_product {R } [CommMonoid R] (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (v : P.BigGroup → Fin J → R) :
    ∏ g, ∏ i, v g i =
      (∏ g, ∏ i : {i // i ∈ sharedRows ν g}, v g i.val) *
      (∏ g, ∏ i : {i // i ∈ patternAuxCoordinates ν block false g}, v g i.val) *
      ∏ g, ∏ i : {i // i ∈ patternAuxCoordinates ν block true g}, v g i.val := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro g _
  simp only [Finset.prod_coe_sort]
  unfold sharedRows patternAuxCoordinates
  cases hb : block g <;> simp only [ite_true, Bool.false_eq_true,
    Bool.true_eq_false, ite_false, Finset.prod_empty, mul_one]
  all_goals
    rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset (Finset.subset_univ _)]

def sideCounts (ν : Pattern P J ell m) (block) (side) :=
  selectedCounts (patternAuxCoordinates ν block side)

abbrev SideTuple (ν : Pattern P J ell m) (block) (side) :=
  Blueprint.Analytic.Tuple (analyticGroups P) (sideCounts ν block side)

instance analyticTupleFintype (P : PrimeGroups) (k : P.Group → ℕ) :
    Fintype (Blueprint.Analytic.Tuple (analyticGroups P) k) :=
  inferInstanceAs (Fintype (∀ g : P.Group, Fin (k g) → P.Prime g))

variable (ν : Pattern P J ell m) (block : P.BigGroup → Bool)

def prefixSplit :
    P.BigLabels J ≃ SharedRows ν × SideTuple ν block false × SideTuple ν block true :=
  (rowSplit ν block).trans (Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (rowPartialTupleEquiv _) (rowPartialTupleEquiv _)))

def labelSplit  :=
  (splitBigLabels P J ell).trans (Equiv.prodCongr (prefixSplit ν block) (Equiv.refl _))

def labelJoin
    (s) (a) (b)
    (t)  :=
  (labelSplit ν block).symm ((s, a, b), t)

lemma idealMass_prefixSplit
    (u) :
    P.idealMass u = rowWeight (sharedRows ν) ((prefixSplit ν block u).1) *
      Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false)
        ((prefixSplit ν block u).2.1) *
      Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true)
        ((prefixSplit ν block u).2.2) := by
  rw [show P.idealMass u = rowWeight (sharedRows ν) ((rowSplit ν block u).1) * rowWeight (patternAuxCoordinates ν block false) ((rowSplit ν block u).2.1) * rowWeight (patternAuxCoordinates ν block true) ((rowSplit ν block u).2.2) from row_split_product ν block _]
  change _ = rowWeight (sharedRows ν) ((rowSplit ν block u).1) *
    Blueprint.Analytic.tupleWeight (analyticGroups P) _
      (rowPartialTuple _ ((rowSplit ν block u).2.1)) *
    Blueprint.Analytic.tupleWeight (analyticGroups P) _
      (rowPartialTuple _ ((rowSplit ν block u).2.2))
  rw [rowPartialTuple_weight, rowPartialTuple_weight]
  rfl

lemma idealMass_labelJoin
    (s) (a) (b)
    (t) :
    P.idealMass (labelJoin ν block s a b t) = rowWeight (sharedRows ν) s *
      Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) a *
      Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) b * P.idealMass t := by
  rw [idealMass_split, idealMass_prefixSplit ν block]
  have he := (labelSplit ν block).apply_symm_apply ((s, a, b), t)
  change ((prefixSplit ν block) ((splitBigLabels P J ell (labelJoin ν block s a b t)).1),
    (splitBigLabels P J ell (labelJoin ν block s a b t)).2) = ((s, a, b), t) at he
  grind
