module

public import Chazelle.Auto
public import Chazelle.Core.GranRemove

/-!
# WP-F, part 3: the weight of a key interval by integer arithmetic

The weight `arcWt a b` of the open cyclic key interval from `a = e_a + t_a` to `b = e_b + t_b`
(`0 ≤ t < 1`) counts the counted walk edges whose open part meets it.  It is computed from the two
edge indices, the parameter test `0 < t_b` and the order of the keys (`arcWt_formula`):

* `a = b`: every counted edge (`cntIn 0 n`);
* `a < b`: the edges `e_a, …, e_b' - 1` with `e_b' = e_b + [0 < t_b]`;
* `b < a`: the edges `e_a, …, n - 1` and `0, …, min e_b' e_a - 1`.

The counted edges of the two models form an interval (`CountDesc`): all edges of the interior
model, the tour edges `6 … 2m + 5` of a chain model; `ncard_counted` counts them in `[l, r)`.
-/

namespace Chazelle.Core.Gran

@[expose] public section

open Set
open Chazelle.Chain (sideInArc)

variable {M : Model} {ch : Bool} {m l r ea eb : ℕ}

/-- The number of counted edges in `[l, r)`: all edges (`ch = false`, the interior model), or
the edges of `[6, 2m + 6)` (`ch = true`, a chain model with `m` edges). -/
def cntIn (ch : Bool) (m l r : ℕ) : ℕ := if ch then min r (2 * m + 6) - max l 6 else r - l

/-- The counted-edge predicate of a model is an interval: all edges below `n` (interior model),
or `[6, 2m + 6)` (chain model). -/
def CountDesc (M : Model) (ch : Bool) (m : ℕ) : Prop :=
  (ch = true → 2 * m + 6 ≤ M.W.n) ∧
    ∀ p, p < M.W.n → (M.counted p ↔ (ch = false ∨ (6 ≤ p ∧ p < 2 * m + 6)))

section
variable (hD : CountDesc M ch m)
include hD

/-- **Counting the counted edges of `[l, r)`.** -/
theorem ncard_counted
    (hr : r ≤ M.W.n) :
    {p : ℕ | p < M.W.n ∧ M.counted p ∧ l ≤ p ∧ p < r}.ncard = cntIn ch m l r := by
  cases ch with
  | false =>
    rw [show {p : ℕ | p < M.W.n ∧ M.counted p ∧ l ≤ p ∧ p < r} = Ico l r by
        ext p
        simp only [mem_ofPred_eq, mem_Ico]
        constructor
        · omega
        · rintro ⟨h1, h2⟩
          exact ⟨by omega, (auto hD.2 p).2 (Or.inl rfl), h1, h2⟩, Set.ncard_eq_toFinset_card', Set.toFinset_Ico, Nat.card_Ico]
    rfl
  | true =>
    rw [show {p : ℕ | p < M.W.n ∧ M.counted p ∧ l ≤ p ∧ p < r} =
        Ico (max l 6) (min r (2 * m + 6)) by
        ext p
        simp only [mem_ofPred_eq, mem_Ico]
        constructor
        · rintro ⟨hp, hc, h1⟩
          have := (hD.2 p hp).1 hc
          grind
        · rintro ⟨h1, h2⟩
          exact ⟨by omega, auto (auto hD.2 p).2, le_of_max_le_left h1, lt_of_lt_of_le h2 (min_le_left _ _)⟩, Set.ncard_eq_toFinset_card', Set.toFinset_Ico, Nat.card_Ico]
    rfl

/-- The edge bump `[0 < t]`. -/
noncomputable def bump (t : ℝ) : ℕ := if 0 < t then 1 else 0

/-- **The weight of a key interval by integer arithmetic.** -/
theorem arcWt_formula
    {ta tb : ℝ} (ha : ea < M.W.n) (hb : eb < M.W.n) (ha0 : 0 ≤ ta) (ha1 : ta < 1)
    (hb0 : 0 ≤ tb) (hb1 : tb < 1) :
    M.arcWt (ea + ta) (eb + tb) =
      if ea + ta = eb + tb then cntIn ch m 0 M.W.n
      else if ea + ta < eb + tb then cntIn ch m ea (eb + bump tb)
      else cntIn ch m 0 (min (eb + bump tb) ea) + cntIn ch m ea M.W.n := by
  unfold Model.arcWt
  have hbump : ∀ p : ℕ, (p < eb + tb ↔ p < eb + bump tb) := by
    intro p
    unfold bump
    split_ifs with ht
    · constructor
      · intro h
        by_contra h'
        have : (eb : ℝ) + 1 ≤ p := by exact_mod_cast (by omega)
        linarith
      · intro h
        have : (p : ℝ) ≤ eb := by exact_mod_cast (by omega)
        linarith
    · rw [show tb = 0 by grind, add_zero, Nat.add_zero]
      exact_mod_cast Iff.rfl
  -- `a < p + 1` for some point of the open edge iff `ea ≤ p`
  have hafter : ∀ p : ℕ, (ea + ta < p + 1 ↔ ea ≤ p) := by
    intro p
    constructor
    · intro h
      by_contra h'
      have : (p : ℝ) + 1 ≤ ea := by exact_mod_cast (by omega)
      linarith
    · intro h
      have : (ea : ℝ) ≤ p := by exact_mod_cast h
      linarith
  split_ifs with h1 h2
  · -- the whole walk
    rw [← ncard_counted hD le_rfl]
    congr 1
    ext p
    simp only [mem_ofPred_eq]
    constructor
    · grind
    · rintro ⟨hp, hc, -⟩
      refine ⟨hp, hc, ?_⟩
      -- some point of the open edge differs from the key
      by_cases hq : p + 1 / 2 = ea + ta
      · refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
        grind [sideInArc]
      · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
        grind [sideInArc]
  · -- `a < b`
    rw [← ncard_counted hD (by grind [bump])]
    congr 1
    ext p
    simp only [mem_ofPred_eq]
    constructor
    · grind [sideInArc]
    · rintro ⟨hp, hc, hl⟩
      refine ⟨hp, hc, ?_⟩
      set lo := max (ea + ta) p
      set hi := min (eb + tb) (p + 1)
      refine ⟨(lo + hi) / 2 - p, ?_, ?_, ?_⟩
      all_goals grind [sideInArc]
  · -- `b < a`: the wrap-around
    rwd [← ncard_counted, ← ncard_counted hD le_rfl, ← Set.ncard_union_eq (by grind) ((Set.finite_lt_nat M.W.n).subset (by grind)) (auto (Set.finite_lt_nat M.W.n).subset)]
    · congr 1
      ext p
      simp only [mem_ofPred_eq, mem_union]
      constructor
      · grind [sideInArc]
      · rintro (⟨hp, hc, -, hr'⟩ | ⟨hp, hc, hl, -⟩)
        · set hi := min (eb + tb) (p + 1)
          have hphi : p < hi := by grind
          have hhi1 : hi ≤ p + 1 := min_le_right _ _
          refine ⟨hp, hc, (hi - p) / 2, by linarith, by linarith, ?_⟩
          grind [sideInArc]
        · set lo := max (ea + ta) p
          have hlo1 : lo < p + 1 := by grind
          have hlo2 : p ≤ lo := le_max_right _ _
          have hlo3 : ea + ta ≤ lo := le_max_left _ _
          refine ⟨hp, hc, (lo + p + 1) / 2 - p, by linarith, by linarith, ?_⟩
          grind [sideInArc]
