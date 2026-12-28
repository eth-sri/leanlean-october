module
public import Mathlib

@[expose] public noncomputable section

/-!
# Normal forms for the triangle Coxeter groups `(p, q, ∞)`

Let `s₀, s₁, s₂` be the generators, with `(s₀ s₂)^p = (s₁ s₂)^q = 1` and no relation between `s₀` and
`s₁`. Every element is uniquely `t₁ ⋯ tₖ s₂^ε`, where `tⱼ` is an alternating word in some `sᵢ` and `s₂`
which ends in `sᵢ`, of length strictly between `0` and `m(i, 2)`, and where the types `i ∈ {0, 1}`
alternate. A state `x : S` stores `ε` and the list of pairs (type, length), last syllable first.

* `G` moves a state along a coset of the dihedral group `⟨sᵢ, s₂⟩`; in the coordinate used there, right
  multiplication by `sᵢ` is `y ↦ 1 - y`. This is used in `Solution.lean` to let the group act on states.
* `mem_Z` and `trec` count the normal forms by stripping the last syllable.
-/

open Finset PowerSeries Classical
namespace TriangleGrowth

/-- Syllables `(type, length)`, last one first. -/
abbrev B := List (Fin 3 × ℕ)
/-- `(ε, syllables)`. -/
abbrev S := Bool × B
/-- The state of `1`. -/
abbrev o : S := (false, [])
variable (M : CoxeterMatrix (Fin 3))
/-- `V i l`: the syllables of `l` are admissible, and the last one is not of type `i`. -/
def V (i : Fin 3) : B → Prop
  | [] => True
  | b :: l => b.1 ≠ i ∧ 0 < b.2 ∧ b.2 < M b.1 2 ∧ V b.1 l
/-- The normal forms of length `n` whose last syllable is not of type `i`. -/
def Z (i : Fin 3) (n : ℕ) : Finset S :=
  Finset.map (.sectL _ []) {e | e.toNat = n} ∪ (Finset.sigma {b ∈ univ.erase i ×ˢ univ (α := Fin n) | n - b.2 < M b.1 2} fun b => Z b.1 b.2).map ⟨fun x => (x.2.1, ⟨x.1.1, n - x.1.2⟩ :: x.2.2), by grind [Function.Injective]⟩
variable (i : Fin 3) (x : S)
/-- Move along the coset `x ⟨sᵢ, s₂⟩`, a cycle of length `2m` with `m = m(i, 2)`. Its elements have
coordinates `-m ≤ y < m`: a last `i`-syllable of length `n` (none if `n = 0`) sits at `y = n` if `ε = 0` and at
`y = -1 - n` if `ε = 1`. The coordinate is changed by `t`, up to one turn; invalid states are fixed. -/
def G (t : ℤ → ℤ) : S :=
  let z := if V M i x.2 then (0, x.2) else (x.2.head!.2, x.2.tail)
  let y := t (if x.1 then -1 - z.1 else z.1)
  let y := if y < M i 2 then y else y - 2 * M i 2
  let n := (2 * y + 1).natAbs / 2
  if V M 2 x.2 then (y < 0, if n = 0 then z.2 else ⟨i, n⟩ :: z.2) else x
/-- Length of a normal form. -/
def L := (x.2.map Prod.snd).sum + x.1.toNat
attribute [grind] V L G List.head!
/-- Generating function of `Z M i`. -/
abbrev T := PowerSeries.mk fun n => (#(Z M i n) : ℤ)
theorem mem_Z : x ∈ Z M i n ↔ V M i x.2 ∧ L x = n := by
  cases x <;> cases ‹Bool› <;> induction ‹B› generalizing i n <;> rw [Z] <;> simp_all [Fin.exists_iff] <;> grind
attribute [local simp] card_union_of_disjoint Finset.disjoint_left coeff_mul Nat.sum_antidiagonal_eq_sum_range_succ_mk sum_range_succ Finset.sum_range coeff_X_pow coeff_X coeff_one sum_filter sum_product card_filter in
theorem trec : T M i = 1 + X + ∑ j ∈ univ.erase i, T M j * ∑ a ∈ Ico 1 (M j 2), X ^ a := by
  ext n
  simp [Z.eq_1 M i n, -sum_boole, -sum_erase_eq_sub]
  grind
end TriangleGrowth
