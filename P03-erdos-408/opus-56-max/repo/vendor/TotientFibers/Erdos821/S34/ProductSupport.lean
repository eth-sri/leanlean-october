module

public import Erdos821.S34.ProductLaws
public import Erdos821.S34.OwnedLeafProofs

public section

namespace Erdos821.S34Core

open Blueprint.Analytic

section
variable (G : PrimeGroups) (k : Fin G.size → ℕ) (z : Tuple G k)

theorem tuple_product_pos :
    0 < product G k z := by
  apply Finset.prod_pos
  intro g _
  apply Finset.prod_pos
  intro j _
  exact (G.prime g (z g j).val (z g j).property).pos

theorem log_tuple_product :
    Real.log (product G k z) = ∑ g, ∑ j, Real.log (z g j).val := by
  simp only [product, Nat.cast_prod]
  rw [Real.log_prod]
  · apply Finset.sum_congr rfl
    intro g _
    rw [Real.log_prod]
    intro j _
    exact_mod_cast (G.prime g (z g j).val (z g j).property).ne_zero
  · intro g _
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact_mod_cast (G.prime g (z g j).val (z g j).property).ne_zero

end

theorem log_product_bounds (P) (x) (G)
    (hL : 0 ≤ L x) (hG : Admissible P x G) (k) (m)
    (hk : bigSlots G k m) (z) :
    L x ^ P.c ≤ Real.log (product G k z) ∧
      Real.log (product G k z) ≤ m * P.C₀ * T x * L x ^ P.d := by
  have hlabel (g : Fin G.size) (j : Fin (k g)) :
      L x ^ P.c ≤ Real.log (z g j).val ∧ Real.log (z g j).val ≤ L x ^ P.d := by
    have hp := hG.2.2.2.1 g (z g j).val (z g j).property
    rw [ite_eq_right (by
        intro hg
        have hz := (hk.2 g).2 hg
        have hj := j.isLt
        omega)] at hp
    constructor
    · simpa  using Real.log_le_log (Real.exp_pos _) hp.1
    · simpa  using Real.log_le_log (by exact_mod_cast (G.prime g (z g j).val (z g j).property).pos) hp.2
  rw [log_tuple_product]
  have hnonneg (g : Fin G.size) (j : Fin (k g)) : 0 ≤ Real.log (z g j).val :=
    Real.log_natCast_nonneg _
  constructor
  · obtain ⟨g, hg⟩ := show ∃ g, 0 < k g by
        by_contra! h
        have hz : ∑ g, k g = 0 := Finset.sum_eq_zero fun g _ => Nat.eq_zero_of_le_zero (h g)
        have hspos := hk.1
        omega
    let j : Fin (k g) := ⟨0, hg⟩
    exact (hlabel g j).1.trans ((Finset.single_le_sum (fun j _ => hnonneg g j)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun g => ∑ j, Real.log (z g j).val)
        (fun g _ => Finset.sum_nonneg fun j _ => hnonneg g j) (Finset.mem_univ g)))
  · calc
      _ ≤ ∑ g, ∑ _j : Fin (k g), L x ^ P.d :=
        Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun j _ => (hlabel g j).2
      _ = (∑ g, k g) * L x ^ P.d := by simp [← Finset.sum_mul]
      _ ≤ m * G.big.card * L x ^ P.d := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL _)
        exact_mod_cast by
            calc
              _ = ∑ g ∈ G.big, k g := by
                symm
                apply Finset.sum_subset (Finset.subset_univ _)
                intro g _ hg
                apply (hk.2 g).2
                simpa [PrimeGroups.big] using hg
              _ ≤ ∑ _g ∈ G.big, m := Finset.sum_le_sum fun g _ => (hk.2 g).1
              _ = _ := by simp [mul_comm]
      _ ≤ _ := by
        nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG.2.1.2 (Nat.cast_nonneg m)) (show 0 ≤ L x ^ P.d from Real.rpow_nonneg hL _)]
