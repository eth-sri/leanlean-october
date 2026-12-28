module

public import Erdos408.OneSided.Moment.RootReplacement.Tube
public import Erdos408.OneSided.Moment.RootReplacement.Grid
public import Erdos408.OneSided.Moment.RootReplacement.BoundaryCount

/-!
# Boundary cubes

RR6 of `blueprint/one_sided_type_ii.md` §15. For a live configuration with `c(ω) ≠ 0`, the
archimedean indicator `A(ω, ·)` is constant on the roots of every cube except at most
`n² exp(L^{1/2})` of them (`badCubes`). A cube on which `A` is not constant meets

* a face of the box condition of some visit: `u τ(z_j) ∈ {U, 16U}` or
  `v τ(z_j) + z_{j,2}/u ∈ {V, 2V}`. On the box `τ(z_j) ∈ [1/16, 16]`, and the slope argument
  of `det:tube` gives `|z_{j,2}| ≤ 2560 N H`, so each face meets `O(n² (1 + |z_{j,2}|))` cubes;
* or a breakpoint of the good-state tests of some visit in `r`. The transported ratio
  `r ↦ τ(w)/τ(z)` is monotone with derivative `τ(z)^{-2} ≤ 256`, and the tests depend only on
  finitely many comparisons `‖m ρ‖ ≶ θ` with `|m| ≤ exp(C_K L^{0.21})`, each changing at most
  `256 |m| + 1` times.

PD (3.31)–(3.32) and the boundary cubes in the proof of Lemma 3.4; the counts are those of
the budget table of §5.4. The classification of the bad cubes of one visit and the counts are
in `BoundaryCount.lean`; here a bad cube is traced to one visit (`badCubes_subset`) and the
counts are summed over the `N + 1` visits, with the sizes of `det:tube` (`tube_of_live`,
`confCoeff_ne_zero_imp`).
-/

@[expose] public noncomputable section

namespace Erdos408.OneSided

open Filter Finset

variable {K : ℕ}

variable (x : ℝ) (d : Data K)

open scoped Classical in
/-- The cubes on whose roots the indicator of `ω` is not constant, equal to its value at the
lower corner. -/
def badCubes (Y d₀) (n) (ω)  :=
  (cubeIndices n).filter fun i => ∃ P₀ ∈ cubeRoots (d₀ * Y * d.Hm) d.Hn n i,
    confInd x d Y d₀ ω P₀.1 P₀.2 (rootC P₀.1 P₀.2 / P₀.1) ≠
      confInd x d Y d₀ ω (d₀ * Y * d.Hm * (1 + i.1 / n)) (d.Hn * (1 + i.2.1 / n)) (i.2.2 / n)

open scoped Classical in
/-- A bad cube is made bad by some visit: the indicator of one visit differs between a root
of the cube and its corner, so `visitBad_of_ne` applies. -/
theorem badCubes_subset {Y d₀ } (hU : 0 < d₀ * Y * d.Hm)
    (hV : 0 < d.Hn) {n } (hn : 1 ≤ n) (ω) :
    badCubes x d Y d₀ n ω ⊆ univ.biUnion fun j => (cubeIndices n).filter
      (VisitBad x d Y (d₀ * Y * d.Hm) d.Hn (ω j).1.2 n (ω j).1.1.1) := by
  intro i hi
  obtain ⟨hi, P₀, hP₀, hne⟩ := mem_filter.1 hi
  -- step: some visit indicator differs
  obtain ⟨j, hj⟩ : ∃ j, visitInd x d Y d₀ P₀.1 P₀.2 (rootC P₀.1 P₀.2 / P₀.1) (ω j) ≠
      visitInd x d Y d₀ (d₀ * Y * d.Hm * (1 + i.1 / n)) (d.Hn * (1 + i.2.1 / n)) (i.2.2 / n)
        (ω j) := by
    by_contra h
    push Not at h
    exact hne (prod_congr rfl fun j _ => h j)
  obtain ⟨hi₁, hi₂, hi₃⟩ : i.1 < 15 * n ∧ i.2.1 < n ∧ i.2.2 < n := by
    simp only [cubeIndices, mem_product, mem_range] at hi
    exact hi
  exact mem_biUnion.2 ⟨j, mem_univ _, mem_filter.2 ⟨hi, visitBad_of_ne hU hV hn hi₁ hi₂ hi₃ _
    (by
        obtain ⟨hmem, -, h₂, h₄, h₅, h₆⟩ := mem_filter.1 hP₀
        obtain ⟨h₁, h₃⟩ := mem_product.1 hmem
        exact ⟨Nat.ceil_le.1 (mem_Icc.1 h₁).1, h₂, Nat.ceil_le.1 (mem_Icc.1 h₃).1, h₄, h₅, h₆⟩) (show InCube (d₀ * Y * d.Hm) d.Hn n i (d₀ * Y * d.Hm * (1 + i.1 / n)) (d.Hn * (1 + i.2.1 / n)) (i.2.2 / n) by
        have h : ∀ a : ℝ, a / n < (a + 1) / n := fun a => div_lt_div_of_pos_right (by linarith) (show (0 : ℝ) < n by exact_mod_cast hn)
        refine ⟨by linarith, ?_, by linarith, ?_, le_rfl, h _⟩
        · rw [mul_comm]
          exact mul_lt_mul_of_pos_right (by linarith [h i.1]) hU
        · rw [mul_comm]
          exact mul_lt_mul_of_pos_right (by linarith [h i.2.1]) hV) (fun h => hj (by unfold visitInd; exact if_congr h rfl rfl))⟩⟩
