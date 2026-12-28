module

public import Erdos821.P3Edge.FreshBound

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

section
variable (g : P.Group)

lemma mu_pos_of_V_pos (hV : 0 < P.V g) (p) :
    0 < P.mu g p := by
  unfold PrimeGroups.mu
  have hp : 0 < p.val := by
    exact_mod_cast (P.prime g p.val p.property).pos
  positivity

lemma mu_sum_eq_one (hV : P.V g ≠ 0) :
    ∑ p : P.Prime g, P.mu g p = 1 := by
  rw [show ∑ p : P.Prime g, P.mu g p = ∑ p ∈ P.primes g, (P.V g * p)⁻¹ by
      apply Finset.sum_bij (fun p _ => p.val)
      · simp
      · simp
      · simp
      · intro p _
        rfl]
  simp_rw [mul_inv, ← Finset.mul_sum]
  exact inv_mul_cancel₀ (by positivity)

end

/-- Free-label integrations collapse to one, uniformly in J. -/
lemma auxMass_sum_eq_one (ν : Pattern P J F.ell m) (hV : ∀ g, P.V g ≠ 0) :
    ∑ u : P.Aux J, ν.auxMass u = 1 := by
  classical
  simp only [Pattern.auxMass]
  -- Do it in two stages: groups outer, slots inner via fresh_sum_eq.
  rw [show ∑ u : P.Aux J, ∏ g : P.Group, ∏ i : Fin J, P.mu g (u g i) = ∏ g : P.Group, ∑ w : Fin J → P.Prime g, ∏ i : Fin J, P.mu g (w i) by
      have h3 := Finset.prod_univ_sum (fun g => Finset.univ)
        (fun g => fun w : Fin J → P.Prime g => ∏ i : Fin J, P.mu g (w i))
      have rhs : ∑ x ∈ Fintype.piFinset (fun _ => (Finset.univ : Finset (Fin J → P.Prime _))),
          ∏ g : P.Group, ∏ i : Fin J, P.mu g (x g i)
          = ∑ u : P.Aux J, ∏ g : P.Group, ∏ i : Fin J, P.mu g (u g i) := by
        rw [Fintype.piFinset_univ]
      grind]
  simp_rw [fun g =>
    fresh_sum_eq (P.mu g) J, mu_sum_eq_one _ (hV _), one_pow, Finset.prod_const_one]
