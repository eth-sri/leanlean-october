module

public import Erdos821.P3Clean.BigRefresh
public import Erdos821.P3Clean.IdealMultiplier

/-! Auxiliary-coordinate marginals and a uniform collision union bound. -/

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph

theorem productMass_coordinate_sum {I : Type*} [Fintype I] [DecidableEq I]
    {alpha : I → Type*} [∀ i, Fintype (alpha i)] (mu : ∀ i, alpha i → ℝ)
    (hmu : ∀ i, ∑ x, mu i x = 1) (i : I) (f : alpha i → ℝ) :
    ∑ a : ∀ j, alpha j, productMass mu a * f (a i) = ∑ x, mu i x * f x := by
  let w (j : I) (x : alpha j) : ℝ := mu j x * if h : j = i then f (h ▸ x) else 1
  have hp (a : ∀ j, alpha j) : productMass mu a * f (a i) = ∏ j, w j (a j) := by
    simp only [w, Finset.prod_mul_distrib]
    congr 1
    simp
  simp only [hp]
  rw [← Fintype.prod_sum w]
  calc
    _ = _ := by
      apply Finset.prod_eq_single i
      · intro j _ hji
        simp only [w, dite_eq_right hji, mul_one, hmu]
      simp
    _ = _ := by grind

theorem bigAuxMass_marginal {P : PrimeGroups} {J ell m } (ν : Pattern P J ell m)
    (hV : ∀ g : P.BigGroup, P.V g.val ≠ 0) (g) (i)
    (q) :
    ∑ u : P.BigAux J, ν.bigAuxMass u * (if u g i = q then 1 else 0) = P.mu g.val q := by
  have hh := (Equiv.sum_comp (flattenBigLabels P J)
        (fun u => productMass (fun z : P.BigGroup × Fin J => P.mu z.1.val) u *
          if u (g, i) = q then 1 else 0)).trans (productMass_coordinate_sum
        _
        (fun z => mu_sum z.1.val (hV z.1)) (g, i) (fun p => if p = q then 1 else 0))
  simp only [productMass, Fintype.prod_prod_type, flattenBigLabels, Equiv.coe_fn_mk] at hh
  change ∑ u : P.BigAux J, ν.bigAuxMass u * (if u g i = q then 1 else 0) =
    ∑ x : P.Prime g.val, P.mu g.val x * if x = q then 1 else 0 at hh
  simpa  using hh
