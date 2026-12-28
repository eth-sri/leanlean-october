module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvRInv

/-!
# Down-phase driver (RAM side), D1 part 2: the cost of the level loop

The level loop runs the levels `λ = p, μ(p), μ(μ(p)), …` while `λ ≥ 16` (`μ = nextLvl`).  Its
budget is the potential `pot f λ = f λ + f (μ λ) + …` (`pot`), where `f λ` is the budget of one
level plus the driver's bookkeeping, `lvlBudget K₁ cnt p λ = K₁ (Kb λ + 1) (lemma41Nat (μ λ) + 1)`
with `Kb λ = cnt λ (2^p + 2^⌈βλ⌉) / 2^⌈βλ⌉` the bound on the chord count given by (I3).

* `pot_le_sum`: the potential is at most the sum of the per-level bounds over `j ≤ λ`
  (the levels visited are distinct);
* `lemma41Nat_add_one_le`: `lemma41Nat g + 1 ≤ 4 lemma41Bound g` for `g ≥ 2`;
* `lvlBudget_le`: `f λ ≤ 4096 (C + 1) (4 K₁) 2^p downOverhead λ` for `16 ≤ λ ≤ p`, from
  `Cost.downStep_cost_le` (the regions are at most `K + 1 ≤ (C + 1)(2^p/2^⌈βλ⌉ + 1)`);
* **`pot_lvlBudget_le`**: `pot f λ ≤ potConst C K₁ · 2^p` for `λ ≤ p`, with the explicit
  constant `potConst C K₁ = 4500³ · 3000 · 4096 (C + 1) (4 K₁)` (`Cost.sum_downOverhead_le`).
-/

namespace Chazelle.Core.DrvR

open Finset

@[expose] public section

variable {f cnt : ℕ → ℕ} {lam g C p K₁ : ℕ}

/-- **The potential of the level loop**: `pot f λ = f λ + pot f (μ λ)` for `λ ≥ 16`, else `0`. -/
noncomputable def pot (f : ℕ → ℕ) (lam : ℕ) : ℕ :=
  if _h : 16 ≤ lam then f lam + pot f (nextLvl lam) else 0
termination_by lam
decreasing_by exact nextLvl_lt _h

theorem pot_of_le (h : 16 ≤ lam) :
    pot f lam = f lam + pot f (nextLvl lam) := by
  grind [pot]

theorem pot_of_lt (h : lam < 16) : pot f lam = 0 := by
  grind [pot]

/-- **The potential is at most the sum of the per-level bounds** over `j ≤ λ`. -/
theorem pot_le_sum (f : ℕ → ℕ) (B : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j) (L₀ : ℕ)
    (hf : ∀ j, 16 ≤ j → j ≤ L₀ → (f j) ≤ B j) :
    ∀ lam, lam ≤ L₀ → (pot f lam) ≤ ∑ j ∈ range (lam + 1), B j := by
  intro lam
  induction lam using Nat.strong_induction_on with
  | _ lam ih =>
    intro hl
    by_cases h16 : 16 ≤ lam
    · rw [pot_of_le h16]
      have hlt := nextLvl_lt h16
      have hsub : ∑ j ∈ range (nextLvl lam + 1), B j ≤ ∑ j ∈ range lam, B j :=
        auto Finset.sum_le_sum_of_subset_of_nonneg
      rw [Finset.sum_range_succ]
      grind
    · rwd [pot_of_lt]
      push_cast
      exact auto Finset.sum_nonneg

/-! ## The budget of one level -/

/-- The bound on the chord count at level `λ` given by (I3):
`Kb λ = cnt λ (2^p + 2^⌈βλ⌉) / 2^⌈βλ⌉`. -/
noncomputable def kBound (cnt : ℕ → ℕ) (p lam : ℕ) : ℕ :=
  cnt lam * (2 ^ p + 2 ^ Cost.ceilBeta lam) / 2 ^ Cost.ceilBeta lam

/-- **The budget of one level** (with the driver's bookkeeping in the constant `K₁`):
`K₁ (Kb λ + 1) (lemma41Nat (μ λ) + 1)`. -/
noncomputable def lvlBudget (K₁ : ℕ) (cnt : ℕ → ℕ) (p lam : ℕ) : ℕ :=
  K₁ * ((kBound cnt p lam + 1) * (lemma41Nat (nextLvl lam) + 1))

/-- `lemma41Nat g + 1 ≤ 4 · lemma41Bound g` for `g ≥ 2`. -/
theorem lemma41Nat_add_one_le (hg : 2 ≤ g) :
    (lemma41Nat g) + 1 ≤ 4 * Cost.lemma41Bound g := by
  unfold lemma41Nat
  rw [Cost.lemma41Bound_eq]
  have hc : (1 : ℝ) ≤ Nat.clog 2 g := by
    exact_mod_cast (auto Nat.clog_pos)
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hq : 1 ≤ (2 : ℝ) ^ ((74 / 75 : ℝ) * g) :=
    auto Real.one_le_rpow _ (by positivity)
  set x := (2 : ℝ) ^ ((74 / 75 : ℝ) * g) with hx
  have hx0 : 0 ≤ g ^ 2 * ((Nat.clog 2 g) + 1) * x := by positivity
  have hceil := Nat.ceil_lt_add_one hx0
  have h1 : g ^ 2 * ((Nat.clog 2 g) + 1) * x ≤
      2 * (g ^ 2 * (Nat.clog 2 g) * x) := by
    nlinarith
  have h2 : 1 ≤ g ^ 2 * (Nat.clog 2 g) * x := by
    nlinarith
  linarith

section
variable (hc : cnt lam ≤ C)
include hc

/-- `Kb λ + 1 ≤ (C + 1)(2^p / 2^⌈βλ⌉ + 1)` when `cnt λ ≤ C`. -/
theorem kBound_add_one_le :
    (kBound cnt p lam) + 1 ≤
      (C + 1) * (2 ^ p / (2 : ℝ) ^ Cost.ceilBeta lam + 1) := by
  unfold kBound
  have hdiv := Nat.cast_div_le (α := ℝ) (m := cnt lam * (2 ^ p + 2 ^ Cost.ceilBeta lam))
    (n := 2 ^ Cost.ceilBeta lam)
  push_cast at hdiv
  have e : (cnt lam) * (2 ^ p + 2 ^ Cost.ceilBeta lam) /
      2 ^ Cost.ceilBeta lam = (cnt lam) * (2 ^ p / (2 : ℝ) ^ Cost.ceilBeta lam + 1) := by
    field_simp
  have hy : 1 ≤ 2 ^ p / (2 : ℝ) ^ Cost.ceilBeta lam + 1 := by
    have : 0 ≤ 2 ^ p / (2 : ℝ) ^ Cost.ceilBeta lam := by positivity
    linarith
  have := mul_le_mul_of_nonneg_right (show (cnt lam : ℝ) ≤ C by exact_mod_cast hc) (by linarith : 0 ≤
    2 ^ p / (2 : ℝ) ^ Cost.ceilBeta lam + 1)
  nlinarith

/-- The per-level constant `4096 (C + 1) (4 K₁)`. -/
def lvlConst (C K₁ : ℕ) : ℕ := 4096 * (C + 1) * (4 * K₁)

attribute [grind =] lvlConst

/-- **The budget of one level against Lemma 4.2's overhead**: for `16 ≤ λ ≤ p`,
`f λ ≤ lvlConst C K₁ · 2^p · downOverhead λ` (`Cost.downStep_cost_le`). -/
theorem lvlBudget_le (h16 : 16 ≤ lam)
    (hp : lam ≤ p) :
    (lvlBudget K₁ cnt p lam) ≤ (lvlConst C K₁) * (2 ^ p * Cost.downOverhead lam) := by
  have hl := auto lemma41Nat_add_one_le (g := nextLvl lam)
  have hstep := Cost.downStep_cost_le (by positivity) (show 0 ≤ 4 * (K₁ : ℝ) by positivity) (by omega : 14 ≤ lam) hp (kBound_add_one_le hc)
  unfold lvlBudget lvlConst
  push_cast
  have hR0 : 0 ≤ (kBound cnt p lam : ℝ) + 1 := by positivity
  have hK1 : 0 ≤ (K₁ : ℝ) := by positivity
  rw [show nextLvl lam = Cost.ceilBeta lam + 11 from rfl] at hl ⊢
  have hmain : K₁ * (((kBound cnt p lam) + 1) *
      ((lemma41Nat (Cost.ceilBeta lam + 11)) + 1)) ≤
      ((kBound cnt p lam) + 1) * (4 * K₁ * Cost.lemma41Bound (Cost.ceilBeta lam + 11)) := by
    have := mul_le_mul_of_nonneg_left hl (mul_nonneg hK1 hR0)
    grind
  grind

end

/-- The constant of the whole level loop: `4500³ · 3000 · lvlConst C K₁`. -/
def potConst (C K₁ : ℕ) : ℕ := 4500 ^ 3 * 3000 * lvlConst C K₁

attribute [grind =] potConst

/-- **The cost of the level loop is linear**: `pot f λ ≤ potConst C K₁ · 2^p` for `λ ≤ p`, when
`cnt` is bounded by `C`. -/
theorem pot_lvlBudget_le (hc : ∀ l, cnt l ≤ C) (K₁ p lam : ℕ)
    (hl : lam ≤ p) : pot (lvlBudget K₁ cnt p) lam ≤ potConst C K₁ * 2 ^ p := by
  have hB : ∀ j, 0 ≤ (lvlConst C K₁) * (2 ^ p * Cost.downOverhead j) :=
    fun j => mul_nonneg (by positivity) (mul_nonneg (by positivity) (Cost.downOverhead_nonneg j))
  have h1 := pot_le_sum (lvlBudget K₁ cnt p) _ hB p
    (fun j h16 hj => lvlBudget_le (hc j) h16 hj) lam hl
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h1
  have h2 := Cost.sum_downOverhead_le (lam + 1)
  exact_mod_cast (show (pot (lvlBudget K₁ cnt p) lam) ≤ (potConst C K₁) * (2 : ℝ) ^ p by
      unfold potConst
      push_cast
      have h0 : 0 ≤ (lvlConst C K₁) * (2 : ℝ) ^ p := by positivity
      nlinarith)
