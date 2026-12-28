module

public import Erdos821.P4Probe.RowBridge
public import Erdos821.P4Probe.Anova
public import Erdos821.P4Probe.CountingTasks
public import Erdos821.P4Probe.InvarianceTasks
public import Erdos821.P4Count.ProbeCounting

@[expose] public section

open scoped Classical

attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Proj

open Erdos821.P4Probe

noncomputable section

variable {s M : ℕ} {α : Fin s → Type} [∀ g, Fintype (α g)]

local instance rowSiteDecidableEq' (s M : ℕ) : DecidableEq (RowSite s M) :=
  Classical.decEq _

section
variable (π : Fin s → Equiv.Perm (Fin M))

/-- Pushforward action of a row permutation on flat samples. -/
def rowPush
    (y : ProductSample (FlatAlphabet α M)) : ProductSample (FlatAlphabet α M) :=
  fun z => y ((rowPermutation s M π).symm z)

/-- The pushforward action is bijective. -/
def rowSampleEquiv :
    ProductSample (FlatAlphabet α M) ≃ ProductSample (FlatAlphabet α M) where
  toFun y := rowPush (s := s) (M := M) (α := α) π y
  invFun y := fun z => y ((rowPermutation s M π) z)
  left_inv y := by
    funext ⟨g, i⟩
    show y (g, (π g).symm ((π g) i)) = y (g, i)
    grind
  right_inv y := by
    funext ⟨g, i⟩
    show y (g, (π g) ((π g).symm i)) = y (g, i)
    grind

end

omit [(g : Fin s) → Fintype (α g)] in
/-- Flat weights are constant along row permutations. -/
lemma flatWeight_pushforward (w : ∀ g, α g → ℝ)
    (π) (y) :
    productWeight (flatWeight w) (rowPush (s := s) (M := M) (α := α) π y) =
      productWeight (flatWeight w) y := Equiv.prod_comp (rowPermutation s M π).symm
    (fun j => (flatWeight w) j (y j))

section
variable (π : Fin s → Equiv.Perm (Fin M)) (S : Finset (RowSite s M))

/-- Membership in a row-permuted Finset unfolds through the inverse. -/
lemma mem_map_rowPerm (z : RowSite s M) :
    z ∈ S.map (rowPermutation s M π).toEmbedding ↔
      (rowPermutation s M π).symm z ∈ S := by
  simp

omit [(g : Fin s) → Fintype (α g)] in
/-- Mixing commutes with row-permutation pushforward over mapped sets. -/
lemma mix_pushforward
    (x y) :
    mixCoords (S.map (rowPermutation s M π).toEmbedding)
        (rowPush (s := s) (M := M) (α := α) π x)
        (rowPush (s := s) (M := M) (α := α) π y) =
      rowPush (s := s) (M := M) (α := α) π (mixCoords S x y) := by
  funext ⟨g, i⟩
  have hiff : (g, i) ∈ S.map (rowPermutation s M π).toEmbedding ↔
      (rowPermutation s M π).symm (g, i) ∈ S :=
    by simp
  by_cases hz : (g, i) ∈ S.map (rowPermutation s M π).toEmbedding
  · have h1 : mixCoords (S.map (rowPermutation s M π).toEmbedding)
        (rowPush (s := s) (M := M) (α := α) π x)
        (rowPush (s := s) (M := M) (α := α) π y) (g, i) =
        (rowPush (s := s) (M := M) (α := α) π y) (g, i) := by
      exact ite_eq_left hz
    have h2 : (mixCoords S x y) ((rowPermutation s M π).symm (g, i)) =
        y ((rowPermutation s M π).symm (g, i)) := by
      exact ite_eq_left (hiff.mp hz)
    have h3 : (rowPush (s := s) (M := M) (α := α) π (mixCoords S x y)) (g, i) =
        (mixCoords S x y) ((rowPermutation s M π).symm (g, i)) := rfl
    have h4 : (rowPush (s := s) (M := M) (α := α) π y) (g, i) =
        y ((rowPermutation s M π).symm (g, i)) := rfl
    grind
  · have hS : (rowPermutation s M π).symm (g, i) ∉ S :=
      by grind
    have h1 : mixCoords (S.map (rowPermutation s M π).toEmbedding)
        (rowPush (s := s) (M := M) (α := α) π x)
        (rowPush (s := s) (M := M) (α := α) π y) (g, i) =
        (rowPush (s := s) (M := M) (α := α) π x) (g, i) := by
      exact ite_eq_right hz
    have h2 : (mixCoords S x y) ((rowPermutation s M π).symm (g, i)) =
        x _ := by
      exact ite_eq_right hS
    have h3 : (rowPush (s := s) (M := M) (α := α) π (mixCoords S x y)) (g, i) =
        (mixCoords S x y) ((rowPermutation s M π).symm (g, i)) := rfl
    have h4 : (rowPush (s := s) (M := M) (α := α) π x) (g, i) =
        x ((rowPermutation s M π).symm (g, i)) := rfl
    grind

end

/-- Averaging over a mapped set pulls back through row permutations. -/
lemma avg_pullback (w : ∀ g, α g → ℝ)
    (π)
    (U) (G)
    (x) :
    productAverage (flatWeight w) (U.map (rowPermutation s M π).toEmbedding) G
        (rowPush (s := s) (M := M) (α := α) π x) =
      productAverage (flatWeight w) U
        (fun z => G (rowPush (s := s) (M := M) (α := α) π z)) x := by
  unfold productAverage
  symm
  apply Fintype.sum_equiv (rowSampleEquiv (s := s) (M := M) (α := α) π)
  intro y'
  show productWeight (flatWeight w) y' *
      (fun z => G _)
        (mixCoords U x y') =
    productWeight (flatWeight w)
        (rowPush (s := s) (M := M) (α := α) π y') *
      G (mixCoords (U.map (rowPermutation s M π).toEmbedding)
        (rowPush (s := s) (M := M) (α := α) π x)
        (rowPush (s := s) (M := M) (α := α) π y'))
  rw [flatWeight_pushforward, mix_pushforward]

/-- Mapping by `σ` then `σ.symm` is the identity on finsets. -/
lemma map_map_symm (π)
    (S : Finset (RowSite s M)) :
    (S.map (rowPermutation s M π).toEmbedding).map
      (rowPermutation s M π).symm.toEmbedding = S := by
  ext a
  simp

variable (w : ∀ g, α g → ℝ)

section
variable (π : Fin s → Equiv.Perm (Fin M))

/-- Full projection pulls back through row permutations. -/
lemma full_pullback
    (I) (G)
    (x) :
    productFull (flatWeight w) (I.map (rowPermutation s M π).toEmbedding) G
        (rowPush (s := s) (M := M) (α := α) π x) =
      productFull (flatWeight w) I
        (fun z => G (rowPush (s := s) (M := M) (α := α) π z)) x := by
  unfold productFull
  symm
  refine Finset.sum_bij (fun V _ => V.map (rowPermutation s M π).toEmbedding)
    ?_ ?_ ?_ ?_
  · simp
  · simp
  · intro U hU
    refine ⟨U.map (rowPermutation s M π).symm.toEmbedding, ?_, by
        ext a
        simp⟩
    · grind [map_map_symm]
    
  grind [avg_pullback]

/-- ANOVA components pull back through row permutations. -/
lemma anova_pullback
    (S) (G)
    (x) :
    productAnova (flatWeight w) Finset.univ
        (S.map (rowPermutation s M π).toEmbedding) G
        (rowPush (s := s) (M := M) (α := α) π x) =
      productAnova (flatWeight w) Finset.univ S
        (fun z => G (rowPush (s := s) (M := M) (α := α) π z)) x := by
  unfold productAnova
  rw [show Finset.univ \ S.map (rowPermutation s M π).toEmbedding = (Finset.univ \ S).map (rowPermutation s M π).toEmbedding from (by grind [mem_map_rowPerm])]
  have hcomp : (fun z => productAverage (flatWeight w)
      ((Finset.univ \ S).map (rowPermutation s M π).toEmbedding) G
      (rowPush (s := s) (M := M) (α := α) π z)) =
      productAverage (flatWeight w) (Finset.univ \ S)
        (fun z => G (rowPush (s := s) (M := M) (α := α) π z)) := by
    funext y
    exact avg_pullback w π _ G y
  grind [full_pullback]

end

/-- Symmetric ANOVA energies are invariant under row permutations. -/
lemma anova_energy_invariant
    (f : ProbeSample α M → ℂ)
    (hsym : ∀ (π : Fin s → Equiv.Perm (Fin M)) x,
      f (fun g i => x g (π g i)) = f x)
    (π) (S) :
    productSqNorm (flatWeight w)
        (productAnova (flatWeight w) Finset.univ
          (S.map (rowPermutation s M π).toEmbedding)
          (fun y => f (flattenRows.symm y))) =
      productSqNorm (flatWeight w)
        (productAnova (flatWeight w) Finset.univ S
          (fun y => f (flattenRows.symm y))) := by
  let G : ProductSample (FlatAlphabet α M) → ℂ :=
    fun y => f (flattenRows.symm y)
  have hG : (fun z => G (rowPush (s := s) (M := M) (α := α) π z)) = G := by
    funext y
    show f _ =
      f _
    rw [show flattenRows.symm (rowPush (s := s) (M := M) (α := α) π y) = fun g i => (flattenRows.symm y) g ((π g).symm i) by
        funext g i
        rfl]
    exact hsym _ _
  unfold productSqNorm
  symm
  apply Fintype.sum_equiv (rowSampleEquiv (s := s) (M := M) (α := α) π)
  intro y
  show productWeight (flatWeight w) y *
      ‖productAnova (flatWeight w) Finset.univ S G y‖ ^ 2 =
    productWeight (flatWeight w) (rowPush (s := s) (M := M) (α := α) π y) *
      ‖productAnova (flatWeight w) Finset.univ
        (S.map (rowPermutation s M π).toEmbedding) G
        (rowPush (s := s) (M := M) (α := α) π y)‖ ^ 2
  rw [flatWeight_pushforward, show ∀ y, productAnova (flatWeight w) Finset.univ (S.map (rowPermutation s M π).toEmbedding) G (rowPush (s := s) (M := M) (α := α) π y) = productAnova (flatWeight w) Finset.univ S G y by grind [anova_pullback]]

end

end Erdos821.P4Proj

/-- The exclusive row-symmetry fact: ANOVA energies are invariant. -/
theorem Erdos821.P4Probe.RowAnovaInvariantTask_proof :
    Erdos821.P4Probe.RowAnovaInvariantTask := by
  intro s M α _ w f hsym π S
  exact Erdos821.P4Proj.anova_energy_invariant w f hsym π S
