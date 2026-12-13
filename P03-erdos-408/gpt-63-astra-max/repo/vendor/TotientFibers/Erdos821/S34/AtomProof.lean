module

public import Mathlib.Data.Nat.Factorization.Defs
public import Erdos821.S34.OwnedLeafProofs

@[expose] public noncomputable section

namespace Erdos821.S34Core
open scoped Classical

theorem count_nat_ofFn (j : ℕ) (f : Fin j → ℕ) (p : ℕ) :
    List.count p (List.ofFn f) = ∑ i, if f i = p then 1 else 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ, List.count_cons, ih]
    by_cases h : f 0 = p
    · simp [h, Nat.add_comm]
    · simp [h]

section
variable (G : S34.Core.PrimeGroups) (k : Fin G.size → ℕ)

section
variable (z : S34.Core.Tuple G k)

theorem tuple_factorization :
    (S34.Core.product G k z).factorization =
      ∑ g, ∑ i, Finsupp.single (z g i).val 1 := by
  have hrow (g : Fin G.size) : (∏ i, (z g i).val) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => G.prime g _ (z g i).property |>.ne_zero
  unfold S34.Core.product
  rw [Nat.factorization_prod fun g _ => hrow g]
  apply Finset.sum_congr rfl
  intro g _
  rw [Nat.factorization_prod fun i _ => G.prime g _ (z g i).property |>.ne_zero]
  apply Finset.sum_congr rfl
  intro i _
  exact G.prime g _ (z g i).property |>.factorization

theorem group_count_factorization (g : Fin G.size) (p : ℕ) (hp : p ∈ G.primes g) :
    (S34.Core.product G k z).factorization p =
      List.count p (List.ofFn fun i => z g i |>.val) := by
  rw [tuple_factorization, count_nat_ofFn]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  apply Finset.sum_eq_single g
  · intro h _ hne
    apply Finset.sum_eq_zero
    intro i _
    have hneq : (z h i).val ≠ p := by
      intro heq
      exact Finset.disjoint_left.mp (G.disjoint h g hne) (heq ▸ (z h i).property) hp
    simp [hneq]
  · simp

end

theorem group_row_perm (z w : S34.Core.Tuple G k) (g : Fin G.size)
    (hprod : S34.Core.product G k z = S34.Core.product G k w) :
    List.ofFn (fun i => z g i |>.val) |>.Perm <| List.ofFn fun i => w g i |>.val := by
  apply List.perm_iff_count.mpr
  intro p
  by_cases hp : p ∈ G.primes g
  · rw [← group_count_factorization G k z g p hp,
      ← group_count_factorization G k w g p hp, hprod]
  · have hmem (v : S34.Core.Tuple G k) : p ∉ List.ofFn (fun i => v g i |>.val) := by
      intro h
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
      apply hp
      rw [← hi]
      exact v g i |>.property
    rw [List.count_eq_zero.mpr <| hmem z, List.count_eq_zero.mpr <| hmem w]

def tupleFiber (n : ℕ) :
    Finset <| S34.Core.Tuple G k := Finset.univ.filter fun z => S34.Core.product G k z = n

/-- Unique factorization and disjoint prime groups keep the representation
cost multiplicative in the individual slot counts. -/
theorem tupleFiber_card_le (n : ℕ) :
    (tupleFiber G k n).card ≤ ∏ g, Nat.factorial (k g) := by
  by_cases hne : (tupleFiber G k n).Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    let target := ∀ g : Fin G.size,
      ↥((List.ofFn (fun i => (z₀ g i).val)).permutations.toFinset)
    let encode : ↥(tupleFiber G k n) → target := fun z g =>
      ⟨List.ofFn fun i => (z.val g i).val, by
        apply List.mem_toFinset.mpr
        apply List.mem_permutations.mpr
        apply group_row_perm G k z.val z₀ g
        exact (Finset.mem_filter.mp z.property).2.trans (Finset.mem_filter.mp hz₀).2.symm⟩
    have hinj : Function.Injective encode := by
      intro z w h
      apply Subtype.ext
      funext g i
      apply Subtype.ext
      exact congrFun (List.ofFn_injective <| congrArg Subtype.val <| congrFun h g) i
    have hc := Fintype.card_le_of_injective encode hinj
    calc
      _ = Fintype.card ↥(tupleFiber G k n) := by simp
      _ ≤ ∏ g, (List.ofFn fun i => (z₀ g i).val).permutations.toFinset.card :=
        le_of_le_of_eq hc <| by simp [target]
      _ ≤ _ := by
        gcongr with g
        exact le_of_le_of_eq (List.toFinset_card_le _) <| by rw [List.length_permutations]; simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

theorem tupleWeight_factorized (z : S34.Core.Tuple G k) :
    S34.Core.tupleWeight G k z =
      (∏ g, (S34.Core.mass G g)⁻¹ ^ k g) * (S34.Core.product G k z : ℝ)⁻¹ := by
  simp only [S34.Core.tupleWeight, S34.Core.mu, one_div, mul_inv_rev,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    S34.Core.product, Nat.cast_prod, Finset.prod_inv_distrib]
  ring

theorem rho_fiber_formula (n : ℕ) :
    S34.Core.rho G k n = (tupleFiber G k n).card *
      ((∏ g, (S34.Core.mass G g)⁻¹ ^ k g) * (n : ℝ)⁻¹) := by
  change (∑ z ∈ Finset.univ, if S34.Core.product G k z = n then
    S34.Core.tupleWeight G k z else 0) = _
  rw [← Finset.sum_filter]
  calc
    _ = ∑ _ ∈ tupleFiber G k n, (∏ g, (S34.Core.mass G g)⁻¹ ^ k g) * (n : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [tupleWeight_factorized, Finset.mem_filter.mp hz |>.2]
    _ = _ := by simp

/-- Finite atom estimate before inserting the logarithmic group bounds. -/
theorem product_atom_finite (n : ℕ) :
    S34.Core.rho G k n ≤
      (∏ g, (Nat.factorial <| k g : ℝ) * (S34.Core.mass G g)⁻¹ ^ k g) / n := by
  have hc : (tupleFiber G k n |>.card : ℝ) ≤ ∏ g, (Nat.factorial <| k g : ℝ) := by
    exact_mod_cast tupleFiber_card_le G k n
  have hw : 0 ≤ (∏ g, (S34.Core.mass G g)⁻¹ ^ k g) * (n : ℝ)⁻¹ := by
    apply mul_nonneg
    · apply Finset.prod_nonneg
      intro g _
      exact pow_nonneg (inv_nonneg.mpr <| S34.Proofs.mass_nonneg G g) _
    · positivity
  rw [rho_fiber_formula]
  simpa only [Finset.prod_mul_distrib, div_eq_mul_inv, mul_assoc] using (mul_le_mul_of_nonneg_right hc hw)

theorem product_atom_group_count
    (m : ℕ) (S : Finset <| Fin G.size) (v : ℝ) (hv : 0 < v)
    (hmass : ∀ g ∈ S, v ≤ S34.Core.mass G g)
    (hcap : ∀ g, k g ≤ m) (hinactive : ∀ g, g ∉ S → k g = 0) (n : ℕ) :
    S34.Core.rho G k n ≤
      ((Nat.factorial m : ℝ) * max 1 v⁻¹ ^ m) ^ S.card / n := by
  let cost := fun g =>
    (Nat.factorial <| k g : ℝ) * (S34.Core.mass G g)⁻¹ ^ k g
  have hcost₀ (g : Fin G.size) : 0 ≤ cost g := mul_nonneg (Nat.cast_nonneg _) <| pow_nonneg
      (inv_nonneg.mpr <| S34.Proofs.mass_nonneg G g) _
  have hcost (g : Fin G.size) (hg : g ∈ S) :
      cost g ≤ (Nat.factorial m : ℝ) * max 1 v⁻¹ ^ m := by
    have hfac : (Nat.factorial <| k g : ℝ) ≤ Nat.factorial m := by
      exact_mod_cast Nat.factorial_le <| hcap g
    have hinv : (S34.Core.mass G g)⁻¹ ≤ v⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hv <| hmass g hg
    exact mul_le_mul hfac (pow_le_pow_left₀ (inv_nonneg.mpr <| S34.Proofs.mass_nonneg G g)
        (hinv.trans <| le_max_right _ _) (k g) |>.trans
          <| pow_le_pow_right₀ (le_max_left _ _) <| hcap g)
      (pow_nonneg (inv_nonneg.mpr <| S34.Proofs.mass_nonneg G g) _) <| Nat.cast_nonneg _
  have hdrop : (∏ g, cost g) = ∏ g ∈ S, cost g := by
    symm
    apply Finset.prod_subset <| Finset.subset_univ S
    intro g _ hg
    dsimp [cost]
    rw [hinactive g hg]
    simp
  exact product_atom_finite G k n |>.trans
    <| div_le_div_of_nonneg_right (by
      rw [hdrop]
      calc
        _ ≤ ∏ _ ∈ S, (Nat.factorial m : ℝ) * max 1 v⁻¹ ^ m :=
          Finset.prod_le_prod₀ (fun g _ => hcost₀ g) hcost
        _ = _ := by simp) <| Nat.cast_nonneg _

end

theorem group_cost_log_power (m s : ℕ) (v C L : ℝ)
    (hL : 1 ≤ L) (hs : (s : ℝ) ≤ C * Real.log L) :
    ((Nat.factorial m : ℝ) * max 1 v⁻¹ ^ m) ^ s ≤
      L ^ (C * (Real.log (Nat.factorial m) + m * Real.log (max 1 v⁻¹))) := by
  have hfac : (1 : ℝ) ≤ Nat.factorial m := by
    exact_mod_cast (show 1 ≤ Nat.factorial m by have := Nat.factorial_pos m; omega)
  have hmax : (1 : ℝ) ≤ max 1 v⁻¹ := le_max_left _ _
  have hbase : 1 ≤ (Nat.factorial m : ℝ) * max 1 v⁻¹ ^ m := by
    simpa only [one_mul] using mul_le_mul hfac (one_le_pow₀ hmax) (by norm_num : (0 : ℝ) ≤ 1) <| Nat.cast_nonneg _
  have hbasepos := lt_of_lt_of_le zero_lt_one hbase
  calc
    _ ≤ ((Nat.factorial m : ℝ) * max 1 v⁻¹ ^ m) ^ (C * Real.log L) :=
      le_of_eq_of_le (Real.rpow_natCast _ _).symm <| Real.rpow_le_rpow_of_exponent_le hbase hs
    _ = _ := by
      rw [Real.rpow_def_of_pos hbasepos, Real.rpow_def_of_pos <| lt_of_lt_of_le zero_lt_one hL,
        Real.log_mul (ne_of_gt <| by exact_mod_cast Nat.factorial_pos m) <| by positivity, Real.log_pow]
      congr 1
      ring

end Erdos821.S34Core

namespace Erdos821.Blueprint.Analytic
open scoped Classical
open Filter

theorem product_atom_bound_proof : Erdos821.Blueprint.Analytic.product_atom_bound_statement := by
  intro P m
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  intro G hG k hk n hn
  have hL : 1 ≤ L x := by
    rw [L, ← Real.log_exp (1 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hv := P.positive.2.2.1
  have hmass : ∀ g ∈ G.big, P.vmin ≤ Erdos821.S34.Core.mass (Erdos821.S34Core.coreGroups G) g := fun g _ => hG.2.2.1 g |>.1
  have hinactive : ∀ g, g ∉ G.big → k g = 0 := by
    intro g hg
    exact hk.2 g |>.2 <| by simpa only [PrimeGroups.big, Finset.mem_sdiff,
      Finset.mem_univ, true_and, not_not] using hg
  have hc := Erdos821.S34Core.product_atom_group_count
    (Erdos821.S34Core.coreGroups G) k m G.big P.vmin hv hmass (fun g => hk.2 g |>.1) hinactive n
  exact hc.trans <| div_le_div_of_nonneg_right (Erdos821.S34Core.group_cost_log_power m G.big.card P.vmin P.C₀ (L x)
    hL hG.2.1.2) <| Nat.cast_nonneg n

end Erdos821.Blueprint.Analytic
