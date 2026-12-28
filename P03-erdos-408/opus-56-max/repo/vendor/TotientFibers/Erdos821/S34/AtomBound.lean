module

public import Erdos821.S34.PrimeProducts
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section

namespace Erdos821.S34Core

section
variable (G : S34.Core.PrimeGroups) (k : Fin G.size → ℕ)

theorem tupleWeight_factorized
    (z) :
    S34.Core.tupleWeight G k z =
      (∏ g, (S34.Core.mass G g)⁻¹ ^ k g) * (S34.Core.product G k z : ℝ)⁻¹ := by
  simp only [S34.Core.tupleWeight, S34.Core.mu, one_div, mul_inv_rev,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    S34.Core.product, Nat.cast_prod, Finset.prod_inv_distrib]
  ring

theorem rho_fiber_formula (n) :
    S34.Core.rho G k n = (tupleFiber G k n).card *
      ((∏ g, (S34.Core.mass G g)⁻¹ ^ k g) * (n : ℝ)⁻¹) := by
  change (∑ z ∈ Finset.univ, if S34.Core.product G k z = n then
    S34.Core.tupleWeight G k z else 0) = _
  rw [← Finset.sum_filter]
  calc
    _ = ∑ _ ∈ tupleFiber G k n, (∏ g, (S34.Core.mass G g)⁻¹ ^ k g) * (n : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [tupleWeight_factorized, (Finset.mem_filter.mp hz).2]
    _ = _ := by simp

theorem product_atom_group_count
    (m) (S : Finset (Fin G.size)) (v) (hv : 0 < v)
    (hmass : ∀ g ∈ S, v ≤ S34.Core.mass G g)
    (hcap : ∀ g, k g ≤ m) (hinactive : ∀ g, g ∉ S → k g = 0) (n) :
    S34.Core.rho G k n ≤
      ((Nat.factorial m : ℝ) * max 1 v⁻¹ ^ m) ^ S.card / n := by
  let cost : Fin G.size → ℝ := fun g =>
    Nat.factorial (k g) * (S34.Core.mass G g)⁻¹ ^ k g
  have hcost₀ (g : Fin G.size) : 0 ≤ cost g := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg
      (inv_nonneg.mpr (S34.Proofs.mass_nonneg G g)) _)
  have hcost (g : Fin G.size) (hg : g ∈ S) :
      cost g ≤ Nat.factorial m * max 1 v⁻¹ ^ m := mul_le_mul (by exact_mod_cast Nat.factorial_le (hcap g)) ((pow_le_pow_left₀ (inv_nonneg.mpr (S34.Proofs.mass_nonneg G g))
          ((show (S34.Core.mass G g)⁻¹ ≤ v⁻¹ by simpa  using one_div_le_one_div_of_le hv (hmass g hg)).trans (le_max_right _ _)) (k g)).trans
            (pow_le_pow_right₀ (le_max_left _ _) (hcap g)))
      (pow_nonneg (inv_nonneg.mpr (S34.Proofs.mass_nonneg G g)) _) (Nat.cast_nonneg _)
  exact (show S34.Core.rho G k n ≤ (∏ g, (Nat.factorial (k g) : ℝ) * (S34.Core.mass G g)⁻¹ ^ k g) / n by
      have hw : 0 ≤ (∏ g, (S34.Core.mass G g)⁻¹ ^ k g) * (n : ℝ)⁻¹ := by
        apply mul_nonneg
        · apply Finset.prod_nonneg
          intro g _
          exact pow_nonneg (inv_nonneg.mpr (S34.Proofs.mass_nonneg G g)) _
        · positivity
      rw [rho_fiber_formula]
      have h := mul_le_mul_of_nonneg_right (show (tupleFiber G k n).card ≤ ∏ g, (Nat.factorial (k g) : ℝ) by exact_mod_cast (by
          by_cases hne : (tupleFiber G k n).Nonempty
          · obtain ⟨z₀, hz₀⟩ := hne
            let target : Type := ∀ g : Fin G.size,
              ↥ (List.ofFn (fun i => (z₀ g i).val)).permutations.toFinset
            let encode : ↥(tupleFiber G k n) → target := fun z g =>
              ⟨List.ofFn (fun i => (z.val g i).val), by
                apply List.mem_toFinset.mpr
                apply List.mem_permutations.mpr
                apply group_row_perm G k z.val z₀ g
                exact (Finset.mem_filter.mp z.property).2.trans (Finset.mem_filter.mp hz₀).2.symm⟩
            calc
              _ = _ := by simp
              _ ≤ _ := Fintype.card_le_of_injective encode (by
                      intro z w h
                      apply Subtype.ext
                      funext g i
                      apply Subtype.ext
                      exact congrFun (List.ofFn_injective (congrArg Subtype.val (congrFun h g))) i)
              _ = ∏ g, (List.ofFn (fun i => (z₀ g i).val)).permutations.toFinset.card := by simp [target]
              _ ≤ ∏ g, Nat.factorial (k g) := by
                gcongr with g
                calc
                  _ ≤ _ := List.toFinset_card_le _
                  _ = _ := by rw [List.length_permutations]; simp
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
            simp)) hw
      simpa only [Finset.prod_mul_distrib, div_eq_mul_inv, mul_assoc] using h).trans
    (div_le_div_of_nonneg_right (by
        rw [show ∏ g, cost g = ∏ g ∈ S, cost g by
            symm
            apply Finset.prod_subset (Finset.subset_univ S)
            intro g _ hg
            dsimp [cost]
            rw [hinactive g hg]
            simp]
        calc
          _ ≤ _ :=
            Finset.prod_le_prod₀ (fun g _ => hcost₀ g) hcost
          _ = _ := by simp) (Nat.cast_nonneg _))

end

theorem group_cost_log_power (m s : ℕ) (v C L)
    (hL : 1 ≤ L) (hs : (s : ℝ) ≤ C * Real.log L) :
    ((Nat.factorial m : ℝ) * max 1 v⁻¹ ^ m) ^ s ≤
      L ^ (C * (Real.log (Nat.factorial m) + m * Real.log (max 1 v⁻¹))) := by
  have hfac : (1 : ℝ) ≤ Nat.factorial m := by
    exact_mod_cast by have := Nat.factorial_pos m; omega
  have hpow : (1 : ℝ) ≤ max 1 v⁻¹ ^ m := one_le_pow₀ (le_max_left _ _)
  have hbase : 1 ≤ Nat.factorial m * max 1 v⁻¹ ^ m := by
    nlinarith
  calc
    _ = _ := (Real.rpow_natCast _ _).symm
    _ ≤ _ :=
      Real.rpow_le_rpow_of_exponent_le hbase hs
    _ = _ := by
      rw [Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hbase), Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hL),
        Real.log_mul (ne_of_gt (by exact_mod_cast Nat.factorial_pos m)) (by positivity), Real.log_pow]
      congr 1
      ring
