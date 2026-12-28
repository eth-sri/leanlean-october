module

public import OAI.NumberTheory.DirichletL.Reflection.Frozen

public section

namespace OAI.SevenEighths.InverseReflectedPhase

theorem ordered_cross_partition_on {ι } [Fintype ι] [DecidableEq ι]
    (x : ι → ι → ℂ) (l : ι → ℂ) (a b) (A B U)
    (hd : Disjoint A B) (hu : A ∪ B = U) :
    ∏ i ∈ U, (∏ k ∈ U.erase i, x i k ^ if i ∈ A then a else b) * l i =
      (∏ i ∈ A, (∏ k ∈ A.erase i, x i k ^ a) * l i) *
      (∏ i ∈ B, (∏ k ∈ B.erase i, x i k ^ b) * l i) *
      ∏ i ∈ A, ∏ k ∈ B, x i k ^ a * x k i ^ b := by
  have hA (i : ι) (hi : i ∈ A) :
      ∏ k ∈ U.erase i, x i k ^ (if i ∈ A then a else b) =
        (∏ k ∈ A.erase i, x i k ^ a) * ∏ k ∈ B, x i k ^ a := by
    have hn : i ∉ B := fun hb => Finset.disjoint_left.mp hd hi hb
    rw [show U.erase i = A.erase i ∪ B by grind, ite_eq_left hi, Finset.prod_union (hd.mono_left (Finset.erase_subset _ _))]
  have hB (i : ι) (hi : i ∈ B) :
      ∏ k ∈ U.erase i, x i k ^ (if i ∈ A then a else b) =
        (∏ k ∈ B.erase i, x i k ^ b) * ∏ k ∈ A, x i k ^ b := by
    have hn : i ∉ A := fun ha => Finset.disjoint_left.mp hd ha hi
    have he : U.erase i = B.erase i ∪ A := by
      grind
    rw [he, ite_eq_right hn, Finset.prod_union (hd.symm.mono_left (Finset.erase_subset _ _))]
  calc
    _ = (∏ i ∈ A, (∏ k ∈ U.erase i,
            x i k ^ if i ∈ A then a else b) * l i) *
        ∏ i ∈ B, (∏ k ∈ U.erase i,
            x i k ^ if i ∈ A then a else b) * l i := by
      rw [← Finset.prod_union hd, hu]
    _ = _ := by
      rw [show ∏ i ∈ A, (∏ k ∈ U.erase i, x i k ^ if i ∈ A then a else b) * l i = (∏ i ∈ A, (∏ k ∈ A.erase i, x i k ^ a) * l i) * ∏ i ∈ A, ∏ k ∈ B, x i k ^ a by
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          grind, show ∏ i ∈ B, (∏ k ∈ U.erase i, x i k ^ if i ∈ A then a else b) * l i = (∏ i ∈ B, (∏ k ∈ B.erase i, x i k ^ b) * l i) * ∏ i ∈ B, ∏ k ∈ A, x i k ^ b by
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          grind, Finset.prod_comm (s := B) (t := A)]
      simp only [Finset.prod_mul_distrib]
      ring
