module

public import Erdos408.OneSided.Moment.Edge.Gram
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Erdos408.OneSided.Model
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Algebra.Field.ZMod

/-!
# The lattice shape

PD `mem:lattice-shape` (M5 of `blueprint/one_sided_type_ii.md` §5.5), in integer coordinates.
The relevant vectors of a lattice block have coordinates `(h, l)` with `|l| ≤ cY` and
`|h + l α| ≤ c`, where `α = D τ(w_z)/τ(z)` at a good source. Test (i) says
`‖l α‖ > Y^{-0.7}` for `1 ≤ l ≤ Y^{0.2}`.

The image of `ℤ²` under `(h, l) ↦ (h + l α, l / Y)` has covolume `1/Y`. Its shortest vector
has length `λ ∈ [Y^{-0.8}, √5 Y^{-1/2}]`: the lower bound is test (i), the upper bound is
Dirichlet's approximation with denominators at most `⌈√Y⌉`. Completing a shortest vector to a
reduced basis of determinant one puts all relevant vectors into the box `|m₁| ≤ A'`,
`|m₂| ≤ B'` with `A' ≍ c/λ`, `B' ≍ c Y λ`.

* `exists_lattice_box`: there are integers `h₁, l₁, h₂, l₂` with `h₁ l₂ - l₁ h₂ = 1` and box
  sides `A', B'` with `A' B' ≤ 6 c² Y` and `A', B' ≤ Y^{0.9}` such that every relevant
  `(h, l)` has new coordinates `m₁ = h l₂ - l h₂`, `m₂ = h₁ l - l₁ h` in the box. Since the
  change of basis has determinant one, `h l' - l h' = m₁ m₂' - m₂ m₁'`.
-/

@[expose] public noncomputable section

namespace Erdos408.OneSided

section
open Finset

/-- The squared length `(h + l α)² + (l/Y)²` of the image of `(h, l)`. -/
private def latQ (α Y : ℝ) (h l : ℤ) : ℝ := (h + l * α) ^ 2 + (l / Y) ^ 2

/-- A nonzero integer vector has positive image length. -/
private theorem latQ_pos {α Y : ℝ} (hY : 0 < Y) {h l : ℤ} (hne : (h, l) ≠ (0, 0)) :
    0 < latQ α Y h l := by
  unfold latQ
  by_cases hl : l = 0
  · have hh : h ≠ 0 := fun hh => hne <| by rw [hh, hl]
    subst hl
    simp only [Int.cast_zero, zero_mul, add_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    positivity
  positivity

/-- A shortest nonzero vector exists. -/
private theorem exists_latQ_min (α : ℝ) {Y : ℝ} (hY : 0 < Y) :
    ∃ v : ℤ × ℤ, v ≠ (0, 0) ∧ ∀ w : ℤ × ℤ, w ≠ (0, 0) → latQ α Y v.1 v.2 ≤ latQ α Y w.1 w.2 := by
  set H : ℕ := ⌈1 + Y * |α|⌉₊
  set Lb : ℕ := ⌈Y⌉₊
  set S := ((Icc (-(H : ℤ)) H) ×ˢ (Icc (-(Lb : ℤ)) Lb)).erase (0, 0)
  have h10 : ((1 : ℤ), (0 : ℤ)) ∈ S := by
    refine mem_erase.2 ⟨by decide, mem_product.2 ⟨mem_Icc.2 ⟨by omega, ?_⟩, mem_Icc.2 ⟨by omega,
      by omega⟩⟩⟩
    have : (1 : ℕ) ≤ H := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 <| by positivity).ne'
    show (1 : ℤ) ≤ H
    exact_mod_cast this
  obtain ⟨v, hv, hmin⟩ := S.exists_min_image (fun w => latQ α Y w.1 w.2) ⟨_, h10⟩
  refine ⟨v, mem_erase.1 hv |>.1, fun w hw => ?_⟩
  by_cases hwS : w ∈ S
  · exact hmin w hwS
  · -- outside the search box the length exceeds `latQ(1, 0) = 1`
    have h1 : latQ α Y 1 0 = 1 := by simp [latQ]
    refine hmin _ h10 |>.trans <| h1.symm ▸ ?_
    by_contra hlt
    push Not at hlt
    apply hwS
    refine mem_erase.2 ⟨hw, mem_product.2 ⟨?_, ?_⟩⟩
    · have hx : (w.1 + w.2 * α) ^ 2 ≤ 1 := by
        have := sq_nonneg <| (w.2 : ℝ) / Y
        unfold latQ at hlt
        linarith
      have hy : ((w.2 : ℝ) / Y) ^ 2 ≤ 1 := by
        have := sq_nonneg <| (w.1 : ℝ) + w.2 * α
        unfold latQ at hlt
        linarith
      have hx' := sq_le_one_iff_abs_le_one _ |>.1 hx
      have hy' : |(w.2 : ℝ)| ≤ Y := by
        have := sq_le_one_iff_abs_le_one _ |>.1 hy
        rw [abs_le] at this ⊢
        constructor
        · have := le_div_iff₀ hY |>.1 this.1
          linarith
        · exact (div_le_iff₀ hY).1 this.2 |>.trans (by linarith)
      have hw1 : |(w.1 : ℝ)| ≤ 1 + Y * |α| := by
        calc |(w.1 : ℝ)| = |w.1 + w.2 * α - w.2 * α| := by ring_nf
          _ ≤ |(w.1 : ℝ) + w.2 * α| + |(w.2 : ℝ) * α| := abs_sub _ _
          _ ≤ 1 + Y * |α| := by
              rw [abs_mul]
              have := mul_le_mul_of_nonneg_right hy' <| abs_nonneg α
              linarith
      have hH := Nat.le_ceil <| 1 + Y * |α|
      have : |(w.1 : ℝ)| ≤ H := hw1.trans hH
      rw [abs_le] at this
      rw [mem_Icc]
      constructor <;> [exact_mod_cast (by linarith : -(H : ℝ) ≤ w.1);
        exact_mod_cast (by linarith : (w.1 : ℝ) ≤ H)]
    · have hy : ((w.2 : ℝ) / Y) ^ 2 ≤ 1 := by
        have := sq_nonneg <| (w.1 : ℝ) + w.2 * α
        unfold latQ at hlt
        linarith
      have hy' : |(w.2 : ℝ)| ≤ Y := by
        have := sq_le_one_iff_abs_le_one _ |>.1 hy
        rw [abs_le] at this ⊢
        constructor
        · have := le_div_iff₀ hY |>.1 this.1
          linarith
        · exact (div_le_iff₀ hY).1 this.2 |>.trans (by linarith)
      have : |(w.2 : ℝ)| ≤ Lb := hy'.trans <| Nat.le_ceil Y
      rw [abs_le] at this
      rw [mem_Icc]
      constructor <;> [exact_mod_cast (by linarith : -(Lb : ℝ) ≤ w.2);
        exact_mod_cast (by linarith : (w.2 : ℝ) ≤ Lb)]

/-- An integer of absolute value at most `r` is at most `⌊r⌋₊` in absolute value. -/
private theorem int_abs_le_floor {m : ℤ} {r : ℝ} (h : |(m : ℝ)| ≤ r) : |m| ≤ (⌊r⌋₊ : ℤ) := by
  have h1 : ((m.natAbs : ℕ) : ℝ) ≤ r := by rwa [Nat.cast_natAbs, Int.cast_abs]
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (Nat.le_floor h1)

/-- `(ad - bc)² ≤ (a² + b²)(c² + d²)`. -/
private theorem sq_det_le (a b c d : ℝ) : (a * d - b * c) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * c + b * d)]

/-- **The lattice shape** (PD `mem:lattice-shape`, M5). Suppose `1 ≤ Y`, `8c ≤ Y^{0.1}` and
`‖l α‖ > Y^{-0.7}` for `1 ≤ l ≤ Y^{0.2}` (test (i)). Then there are integers
`h₁ l₂ - l₁ h₂ = 1` and box sides `A' B' ≤ 6c²Y`, `A', B' ≤ Y^{0.9}` such that every integer
`(h, l)` with `|l| ≤ cY` and `|h + l α| ≤ c` has `|h l₂ - l h₂| ≤ A'` and `|h₁ l - l₁ h| ≤ B'`. -/
theorem exists_lattice_box {α Y c : ℝ} (hY : 1 ≤ Y) (hc : 0 < c)
    (hYc : 8 * c ≤ Y ^ᵣ (1 / 10))
    (hgood : ∀ l : ℕ, 1 ≤ l → (l : ℝ) ≤ Y ^ᵣ (1 / 5) →
      Y ^ (-(7 / 10 : ℝ)) < circleDist (l * α)) :
    ∃ h₁ l₁ h₂ l₂ : ℤ, h₁ * l₂ - l₁ * h₂ = 1 ∧ ∃ A' B' : ℕ,
      (A' : ℝ) * B' ≤ 6 * c ^ 2 * Y ∧ (A' : ℝ) ≤ Y ^ᵣ (9 / 10) ∧ (B' : ℝ) ≤ Y ^ᵣ (9 / 10) ∧
      ∀ h l : ℤ, |(l : ℝ)| ≤ c * Y → |h + l * α| ≤ c →
        |h * l₂ - l * h₂| ≤ A' ∧ |h₁ * l - l₁ * h| ≤ B' := by
  have hY0 : 0 < Y := by linarith
  -- powers of `t = Y^{1/10}`
  set t := Y ^ᵣ (1 / 10) with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow hY <| by norm_num
  have hpow : ∀ n : ℕ, Y ^ ((n : ℝ) / 10) = t ^ n := by
    intro n
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
    ring_nf
  have hYt : Y = t ^ 10 := by
    rw [← hpow 10]
    norm_num
  have ht2 : Y ^ᵣ (1 / 5) = t ^ 2 := by rw [← hpow 2]; norm_num
  have ht9 : Y ^ᵣ (9 / 10) = t ^ 9 := by rw [← hpow 9]; norm_num
  have ht7 : Y ^ (-(7 / 10 : ℝ)) = (t ^ 7)⁻¹ := by
    rw [Real.rpow_neg hY0.le, ← hpow 7]
    norm_num
  rw [ht2, ht7] at hgood
  rw [ht9]
  -- a shortest vector `v₁ = (h₁, l₁)`, of squared length `Λ`
  obtain ⟨v, hv0, hmin⟩ := exists_latQ_min α hY0
  set h₁ := v.1
  set l₁ := v.2
  set Λ := latQ α Y h₁ l₁ with hΛ
  have hΛ0 : 0 < Λ := latQ_pos hY0 hv0
  -- `Λ ≤ 5/Y`, by Dirichlet's approximation
  have hΛup : Y * Λ ≤ 5 := by
    set n := ⌈Real.sqrt Y⌉₊
    have hn : 0 < n := Nat.ceil_pos.2 <| Real.sqrt_pos.2 hY0
    obtain ⟨j, k, hk0, hkn, hjk⟩ := Real.exists_int_int_abs_mul_sub_le α hn
    have hne : ((-j : ℤ), k) ≠ (0, 0) := fun h => by
      simp only [Prod.mk.injEq] at h
      omega
    have hle := hmin _ hne
    have hsY : Real.sqrt Y ≤ n := Nat.le_ceil _
    have hn1 : (n : ℝ) ≤ Real.sqrt Y + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _) |>.le
    have hsq : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt hY0.le
    have hs1 : 1 ≤ Real.sqrt Y := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hY
    have hk : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
    -- `(kα - j)² ≤ 1/Y` and `(k/Y)² ≤ 4/Y`
    have h1 : ((-j : ℤ) + k * α) ^ 2 ≤ 1 / Y := by
      have e : ((-j : ℤ) : ℝ) + k * α = k * α - j := by push_cast; ring
      rw [e, ← sq_abs]
      have hb : 1 / ((n : ℝ) + 1) ≤ 1 / Real.sqrt Y :=
        one_div_le_one_div_of_le (by positivity) <| by linarith
      calc |(k : ℝ) * α - j| ^ 2 ≤ (1 / Real.sqrt Y) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hjk.trans hb) 2
        _ = 1 / Y := by rw [div_pow, hsq, one_pow]
    have h2 : ((k : ℝ) / Y) ^ 2 ≤ 4 / Y := by
      rw [div_pow, div_le_div_iff₀ (by positivity) hY0]
      have : (k : ℝ) ^ 2 ≤ 4 * Y := by
        calc (k : ℝ) ^ 2 ≤ (2 * Real.sqrt Y) ^ 2 := pow_le_pow_left₀ hk0'.le (by linarith) 2
          _ = 4 * Y := by rw [mul_pow, hsq]; norm_num
      have := mul_le_mul_of_nonneg_right this hY0.le
      linarith
    have : Λ ≤ 5 / Y := by
      refine hle.trans ?_
      unfold latQ
      have : (5 : ℝ) / Y = 1 / Y + 4 / Y := by ring
      rw [this]
      exact add_le_add h1 h2
    rwa [le_div_iff₀ hY0, mul_comm] at this
  -- `Λ ≥ Y^{-1.6} = t^{-16}`, by test (i)
  have hΛlow : 1 ≤ t ^ 16 * Λ := by
    by_contra hlt
    push Not at hlt
    set x₁ := (h₁ : ℝ) + l₁ * α
    have hΛt : Λ < (t ^ 8)⁻¹ ^ 2 := by
      have e : (t ^ 8)⁻¹ ^ 2 = 1 / t ^ 16 := by rw [inv_pow, ← pow_mul, one_div]
      rw [e, lt_div_iff₀ <| by positivity]
      linarith [mul_comm Λ (t ^ 16)]
    have hx : x₁ ^ 2 < (t ^ 8)⁻¹ ^ 2 := by
      refine lt_of_le_of_lt ?_ hΛt
      have := sq_nonneg <| (l₁ : ℝ) / Y
      simp only [hΛ, latQ, x₁]
      linarith
    have hy : ((l₁ : ℝ) / Y) ^ 2 < (t ^ 8)⁻¹ ^ 2 := by
      refine lt_of_le_of_lt ?_ hΛt
      have := sq_nonneg x₁
      simp only [hΛ, latQ, x₁] at this ⊢
      linarith
    have hx' : |x₁| < (t ^ 8)⁻¹ := abs_lt_of_sq_lt_sq hx <| by positivity
    have hy' : |(l₁ : ℝ) / Y| < (t ^ 8)⁻¹ := abs_lt_of_sq_lt_sq hy <| by positivity
    have hl₁ : |(l₁ : ℝ)| < t ^ 2 := by
      rw [abs_div, abs_of_pos hY0, div_lt_iff₀ hY0, hYt] at hy'
      have : (t ^ 8)⁻¹ * t ^ 10 = t ^ 2 := by
        field_simp
      linarith
    have ht8 : (t ^ 8)⁻¹ ≤ (t ^ 7)⁻¹ := inv_anti₀ (by positivity)
      <| pow_le_pow_right₀ ht1 <| by norm_num
    by_cases hl0 : l₁ = 0
    · -- then `|h₁| < 1`, so `v₁ = 0`
      have hh : |(h₁ : ℝ)| < 1 := by
        have : x₁ = h₁ := by simp [x₁, hl0]
        rw [← this]
        exact hx'.trans_le <| inv_le_one_of_one_le₀ <| one_le_pow₀ ht1
      have : h₁ = 0 := by
        have : |h₁| < 1 := by exact_mod_cast hh
        exact Int.abs_lt_one_iff.1 this
      exact hv0 <| Prod.ext this hl0
    · -- `l = |l₁|` violates test (i)
      have hl : 1 ≤ l₁.natAbs := Int.natAbs_pos.2 hl0
      have hlr : ((l₁.natAbs : ℕ) : ℝ) = |(l₁ : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      have hg := hgood l₁.natAbs hl <| by rw [hlr]; exact hl₁.le
      have hcd : circleDist ((l₁.natAbs : ℝ) * α) ≤ |x₁| := by
        rcases le_or_gt 0 l₁ with hpos | hneg
        · have : ((l₁.natAbs : ℕ) : ℝ) = l₁ := by
            rw [hlr, abs_of_nonneg <| by exact_mod_cast hpos]
          rw [this]
          calc circleDist (l₁ * α) ≤ |l₁ * α - ((-h₁ : ℤ) : ℝ)| := circleDist_le_abs_sub _ _
            _ = |x₁| := by congr 1; push_cast; simp only [x₁]; ring
        · have : ((l₁.natAbs : ℕ) : ℝ) = -l₁ := by
            rw [hlr, abs_of_neg <| by exact_mod_cast hneg]
          rw [this]
          calc circleDist (-l₁ * α) ≤ |-l₁ * α - ((h₁ : ℤ) : ℝ)| := circleDist_le_abs_sub _ _
            _ = |x₁| := by rw [← abs_neg]; congr 1; simp only [x₁]; ring
      linarith
  -- `v₁` is primitive
  have hprim : Int.gcd h₁ l₁ = 1 := by
    set g := Int.gcd h₁ l₁
    obtain ⟨a, ha⟩ := Int.gcd_dvd_left (a := h₁) (b := l₁)
    obtain ⟨b, hb⟩ := Int.gcd_dvd_right (a := h₁) (b := l₁)
    have hg0 : g ≠ 0 := fun h => hv0 <| by
      rw [Int.gcd_eq_zero_iff] at h
      exact Prod.ext h.1 h.2
    by_contra hg1
    have hg2 : 2 ≤ g := by omega
    have hab : (a, b) ≠ (0, 0) := fun h => by
      simp only [Prod.mk.injEq] at h
      exact hv0 <| Prod.ext (by change h₁ = 0; rw [ha, h.1, mul_zero])
        <| by change l₁ = 0; rw [hb, h.2, mul_zero]
    have hle := hmin _ hab
    have hscale : Λ = (g : ℝ) ^ 2 * latQ α Y a b := by
      simp only [hΛ, latQ]
      rw [show (h₁ : ℝ) = g * a by exact_mod_cast ha, show (l₁ : ℝ) = g * b by exact_mod_cast hb]
      ring
    have hpos := latQ_pos hY0 hab (α := α)
    have : (4 : ℝ) ≤ (g : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ g := by exact_mod_cast hg2
      nlinarith
    simp only at hle
    nlinarith
  -- complete `v₁` to a basis of determinant one
  set h₂' := -Int.gcdB h₁ l₁
  set l₂' := Int.gcdA h₁ l₁
  have hdet' : h₁ * l₂' - l₁ * h₂' = 1 := by
    have := Int.gcd_eq_gcd_ab h₁ l₁
    rw [hprim] at this
    simp only [h₂', l₂']
    push_cast at this
    linarith
  set x₁ := (h₁ : ℝ) + l₁ * α with hx₁
  set y₁ := (l₁ : ℝ) / Y with hy₁
  have hΛxy : Λ = x₁ ^ 2 + y₁ ^ 2 := by simp only [hΛ, latQ, x₁, y₁]
  -- reduce the second vector against the first
  set ip := x₁ * ((h₂' : ℝ) + l₂' * α) + y₁ * ((l₂' : ℝ) / Y) with hip
  set k := round <| ip / Λ
  set h₂ := h₂' - k * h₁
  set l₂ := l₂' - k * l₁
  have hdet : h₁ * l₂ - l₁ * h₂ = 1 := by
    simp only [h₂, l₂]
    linear_combination hdet'
  set x₂ := (h₂ : ℝ) + l₂ * α with hx₂
  set y₂ := (l₂ : ℝ) / Y with hy₂
  have hip2 : |x₁ * x₂ + y₁ * y₂| ≤ Λ / 2 := by
    have e : x₁ * x₂ + y₁ * y₂ = Λ * (ip / Λ - k) := by
      rw [mul_sub, mul_div_cancel₀ _ hΛ0.ne', hip, hΛxy]
      simp only [x₂, y₂, h₂, l₂]
      push_cast
      ring
    rw [e, abs_mul, abs_of_pos hΛ0]
    have := mul_le_mul_of_nonneg_left (abs_sub_round <| ip / Λ) hΛ0.le
    linarith
  have hdetR : x₁ * y₂ - y₁ * x₂ = 1 / Y := by
    have hd : ((h₁ * l₂ - l₁ * h₂ : ℤ) : ℝ) = 1 := by exact_mod_cast hdet
    push_cast at hd
    simp only [x₁, y₁, x₂, y₂]
    field_simp
    linear_combination hd
  -- `Λ |v₂|² ≤ Λ²/4 + 1/Y²` (Lagrange's identity)
  have hv2 : Λ * (x₂ ^ 2 + y₂ ^ 2) ≤ Λ ^ 2 / 4 + 1 / Y ^ 2 := by
    have hL : Λ * (x₂ ^ 2 + y₂ ^ 2) = (x₁ * x₂ + y₁ * y₂) ^ 2 + (x₁ * y₂ - y₁ * x₂) ^ 2 := by
      rw [hΛxy]
      ring
    rw [hL, hdetR, div_pow, one_pow]
    have := sq_abs <| x₁ * x₂ + y₁ * y₂
    have h2 : |x₁ * x₂ + y₁ * y₂| ^ 2 ≤ (Λ / 2) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hip2 2
    linarith
  -- the box sides
  set lam := Real.sqrt Λ with hlam
  have hlam0 : 0 < lam := Real.sqrt_pos.2 hΛ0
  have hlam2 : lam ^ 2 = Λ := Real.sq_sqrt hΛ0.le
  refine ⟨h₁, l₁, h₂, l₂, hdet, ⌊4 * c / lam⌋₊, ⌊3 / 2 * c * Y * lam⌋₊, ?_, ?_, ?_, ?_⟩
  · -- `A' B' ≤ (4c/λ)(3cYλ/2) = 6c²Y`
    calc (⌊4 * c / lam⌋₊ : ℝ) * ⌊3 / 2 * c * Y * lam⌋₊ ≤ 4 * c / lam * (3 / 2 * c * Y * lam) :=
          mul_le_mul (Nat.floor_le <| by positivity) (Nat.floor_le <| by positivity)
            (Nat.cast_nonneg _) <| by positivity
      _ = 6 * c ^ 2 * Y := by field_simp; ring
  · -- `(4c/λ)² = 16c²/Λ ≤ 16 c² t^16 ≤ t^18`
    have hA : (4 * c / lam) ^ 2 ≤ (t ^ 9) ^ 2 := by
      rw [div_pow, hlam2, div_le_iff₀ hΛ0]
      have h1 : (4 * c) ^ 2 ≤ t ^ 2 / 4 := by
        have := pow_le_pow_left₀ (by positivity) hYc 2
        linarith
      have h2 : t ^ 2 * 1 ≤ t ^ 2 * (t ^ 16 * Λ) :=
        mul_le_mul_of_nonneg_left hΛlow <| by positivity
      have e : (t ^ 9) ^ 2 * Λ = t ^ 2 * (t ^ 16 * Λ) := by ring
      rw [e]
      have : 0 ≤ t ^ 2 := by positivity
      linarith
    exact Nat.floor_le (by positivity) |>.trans
      <| pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero |>.1 hA
  · -- `(3cYλ/2)² = 9c²Y²Λ/4 ≤ 45 c² Y/4 ≤ t^18`
    have hB : (3 / 2 * c * Y * lam) ^ 2 ≤ (t ^ 9) ^ 2 := by
      have e : (3 / 2 * c * Y * lam) ^ 2 = 9 / 4 * c ^ 2 * Y * (Y * Λ) := by
        rw [← hlam2]
        ring
      rw [e]
      have h1 : c ^ 2 ≤ t ^ 2 / 64 := by
        have := pow_le_pow_left₀ (by positivity) hYc 2
        linarith
      have h2 : 9 / 4 * c ^ 2 * Y * (Y * Λ) ≤ 9 / 4 * c ^ 2 * Y * 5 :=
        mul_le_mul_of_nonneg_left hΛup <| by positivity
      have h3 : 9 / 4 * c ^ 2 * Y * 5 ≤ 9 / 4 * (t ^ 2 / 64) * Y * 5 := by
        have : 0 ≤ Y := hY0.le
        gcongr
      have h4 : t ^ 12 ≤ t ^ 18 := pow_le_pow_right₀ ht1 <| by norm_num
      have e2 : 9 / 4 * (t ^ 2 / 64) * Y * 5 = 45 / 256 * t ^ 12 := by rw [hYt]; ring
      have e3 : (t ^ 9) ^ 2 = t ^ 18 := by ring
      have h5 : 0 ≤ t ^ 12 := by positivity
      rw [e3]
      linarith
    exact Nat.floor_le (by positivity) |>.trans
      <| pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero |>.1 hB
  · -- the relevant vectors lie in the box
    intro h l hl hhl
    set X := (h : ℝ) + l * α
    set Yc := (l : ℝ) / Y
    have hP : X ^ 2 + Yc ^ 2 ≤ 2 * c ^ 2 := by
      have h1 : X ^ 2 ≤ c ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hhl 2
      have h2 : Yc ^ 2 ≤ c ^ 2 := by
        rw [← sq_abs, show |Yc| = |(l : ℝ)| / Y by rw [abs_div, abs_of_pos hY0]]
        exact pow_le_pow_left₀ (by positivity) (div_le_iff₀ hY0 |>.2 <| by linarith) 2
      linarith
    have hm₁ : ((h * l₂ - l * h₂ : ℤ) : ℝ) = Y * (X * y₂ - Yc * x₂) := by
      push_cast
      simp only [X, Yc, x₂, y₂]
      field_simp
      ring
    have hm₂ : ((h₁ * l - l₁ * h : ℤ) : ℝ) = Y * (x₁ * Yc - y₁ * X) := by
      push_cast
      simp only [X, Yc, x₁, y₁]
      field_simp
      ring
    constructor
    · refine int_abs_le_floor ?_
      rw [hm₁, ← sq_le_sq₀ (abs_nonneg _) <| by positivity, sq_abs, div_pow, hlam2,
        le_div_iff₀ hΛ0]
      have hcs := sq_det_le X Yc x₂ y₂
      have hxy : 0 ≤ x₂ ^ 2 + y₂ ^ 2 := by positivity
      calc (Y * (X * y₂ - Yc * x₂)) ^ 2 * Λ = Y ^ 2 * (X * y₂ - Yc * x₂) ^ 2 * Λ := by ring
        _ ≤ Y ^ 2 * ((X ^ 2 + Yc ^ 2) * (x₂ ^ 2 + y₂ ^ 2)) * Λ := by gcongr
        _ ≤ Y ^ 2 * (2 * c ^ 2 * (x₂ ^ 2 + y₂ ^ 2)) * Λ := by gcongr
        _ = 2 * c ^ 2 * Y ^ 2 * (Λ * (x₂ ^ 2 + y₂ ^ 2)) := by ring
        _ ≤ 2 * c ^ 2 * Y ^ 2 * (Λ ^ 2 / 4 + 1 / Y ^ 2) := by gcongr
        _ = 2 * c ^ 2 * ((Y * Λ) ^ 2 / 4 + 1) := by field_simp
        _ ≤ 2 * c ^ 2 * (5 ^ 2 / 4 + 1) := by gcongr
        _ ≤ (4 * c) ^ 2 := by linarith [sq_nonneg c]
    · refine int_abs_le_floor ?_
      rw [hm₂, ← sq_le_sq₀ (abs_nonneg _) <| by positivity, sq_abs]
      have hcs := sq_det_le x₁ y₁ X Yc
      calc (Y * (x₁ * Yc - y₁ * X)) ^ 2 = Y ^ 2 * (x₁ * Yc - y₁ * X) ^ 2 := by ring
        _ ≤ Y ^ 2 * ((x₁ ^ 2 + y₁ ^ 2) * (X ^ 2 + Yc ^ 2)) := by gcongr
        _ ≤ Y ^ 2 * (Λ * (2 * c ^ 2)) := by rw [← hΛxy]; gcongr
        _ ≤ (3 / 2 * c * Y * lam) ^ 2 := by
            rw [show (3 / 2 * c * Y * lam) ^ 2 = 9 / 4 * c ^ 2 * Y ^ 2 * lam ^ 2 by ring, hlam2]
            have h0 : 0 ≤ c ^ 2 * Y ^ 2 * Λ := by positivity
            linarith

end

/-!
# Lattice blocks in the root box

PD §4, "The lattice box and the clean signed norm", at a real root. The positions `z` of the
root box have `τ(z) ∈ [1/16, 16]`.

* Cells: `rootCell H r z = ⌊(z₂/τ(z))/H⌋` with `H = d₀ Y`. Since
  `z'₂/τ(z') - z₂/τ(z) = det(z, z')/(τ(z) τ(z'))`, an edge only joins nearby cells.
* Line tuples: `lineKey D z = ([z]_p)_{p ∣ D}`. For primitive `z, z'` and squarefree `D`,
  `lineKey D z = lineKey D z'` if and only if `D ∣ det(z, z')` (`lineKey_eq_iff`).
* `kerLe_shiftKernel_of_box`: the kernel
  `[z good] [D ∣ det(z, z')] [cell z' = cell z + δ] e(ϑ det(z, z')/D)` is block diagonal in the
  line tuple and the cell. In a block with a good source `z₀`, the lattice coordinates of M5
  (`exists_lattice_box`) embed the block into a box `|m₁| ≤ A'`, `|m₂| ≤ B'`, and turn
  `det(z, z')/D` into the determinant of the coordinates. Hence the kernel has the norm of the
  determinant matrix `e(ϑ (m₁ m₂' - m₂ m₁'))` on such boxes.
-/

open Finset

/-- `det(z, z') = z₁ z'₂ - z₂ z'₁`. -/
def zdet (z z' : ℤ × ℤ) : ℤ := z.1 * z'.2 - z.2 * z'.1

/-- The ratio `τ(w_z)/τ(z)` tested at a position. -/
def posRatio (r : ℝ) (z : ℤ × ℤ) : ℝ := tau r (complement z) / tau r z

/-- The pad part of test (i): `‖l D ρ‖ > Y^{-0.7}` for `1 ≤ l ≤ Y^{0.2}`. -/
def GoodPad (Y : ℝ) (D : ℕ) (ρ : ℝ) : Prop :=
  ∀ l : ℕ, 1 ≤ l → (l : ℝ) ≤ Y ^ᵣ (1 / 5) → Y ^ (-(7 / 10 : ℝ)) < circleDist (l * D * ρ)

/-- The cell index `⌊(z₂/τ(z))/H⌋`. -/
def rootCell (H r : ℝ) (z : ℤ × ℤ) : ℤ := ⌊z.2 / tau r z / H⌋

/-- The line tuple `([z]_p)_{p ∣ D}`. -/
def lineKey (D : ℕ) (z : ℤ × ℤ) : ℕ → ℕ := fun p => if p ∈ D.primeFactors then lineOf p z else 0

/-- The box `|m₁| ≤ A`, `|m₂| ≤ B`. -/
def intBox (A B : ℕ) : Finset (ℤ × ℤ) := Icc (-(A : ℤ)) A ×ˢ Icc (-(B : ℤ)) B

/-! ### Geometry of the root box -/

section
variable {U V u v r : ℝ} (hU : 0 < U) (hUu : U ≤ u) (hu : u ≤ 16 * U) {z : ℤ × ℤ}
  (hz : z ∈ rootPositions U V u v r)
include hz

include hU hUu hu in
/-- Positions of the root box with `U ≤ u ≤ 16U` have `τ(z) ∈ [1/16, 16]`. -/
theorem tau_mem_of_mem_rootPositions :
    1 / 16 ≤ tau r z ∧ tau r z ≤ 16 := by
  unfold rootPositions at hz
  rw [mem_filter] at hz
  obtain ⟨-, -, h1, h2, -⟩ := hz
  have hu0 := hU.trans_le hUu
  constructor
  · nlinarith
  · nlinarith

/-- Positions of the root box are primitive. -/
theorem gcd_eq_one_of_mem_rootPositions : Int.gcd z.1 z.2 = 1 := by
  exact mem_filter.1 hz |>.2.1

end

/-- `det(z, w_z) = 1` for a primitive `z`. -/
theorem zdet_complement {z : ℤ × ℤ} (hz : Int.gcd z.1 z.2 = 1) : zdet z (complement z) = 1 := by
  have h := Int.gcd_eq_gcd_ab z.1 z.2
  rw [hz] at h
  simp only [zdet, complement]
  push_cast at h
  linarith

/-- `z'₂/τ(z') - z₂/τ(z) = det(z, z')/(τ(z) τ(z'))`. -/
theorem div_tau_sub_div_tau (r : ℝ) {z z' : ℤ × ℤ} (hz : tau r z ≠ 0) (hz' : tau r z' ≠ 0) :
    (z'.2 : ℝ) / tau r z' - z.2 / tau r z = zdet z z' / (tau r z * tau r z') := by
  rw [div_sub_div _ _ hz' hz, mul_comm (tau r z') <| tau r z]
  congr 1
  unfold zdet tau
  push_cast
  ring

/-- With `det(z₀, w) = 1`, every `v` is `det(v, w) z₀ + det(z₀, v) w`. -/
theorem eq_zdet_smul_add {z₀ w : ℤ × ℤ} (h : zdet z₀ w = 1) (v : ℤ × ℤ) :
    v = (zdet v w * z₀.1 + zdet z₀ v * w.1, zdet v w * z₀.2 + zdet z₀ v * w.2) := by
  unfold zdet at *
  ext
  · linear_combination (-v.1) * h
  · linear_combination (-v.2) * h

/-! ### Line tuples -/

/-- For a prime `p` and primitive `z, z'`, `[z]_p = [z']_p` iff `p ∣ det(z, z')`. -/
theorem lineOf_eq_iff {p : ℕ} (hp : p.Prime) {z z' : ℤ × ℤ} (hz : Int.gcd z.1 z.2 = 1)
    (hz' : Int.gcd z'.1 z'.2 = 1) : lineOf p z = lineOf p z' ↔ (p : ℤ) ∣ zdet z z' := by
  have hfact : Fact p.Prime := ⟨hp⟩
  -- a primitive vector is nonzero modulo `p`
  have hprim : ∀ w : ℤ × ℤ, Int.gcd w.1 w.2 = 1 → (w.1 : ZMod p) = 0 → (w.2 : ZMod p) ≠ 0 := by
    intro w hw h1 h2
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 h2
    have := Int.dvd_gcd h1 h2
    rw [hw] at this
    have hp1 := hp.one_lt
    have : (p : ℤ) ≤ 1 := Int.le_of_dvd one_pos <| by exact_mod_cast this
    omega
  have hlt : ∀ w : ℤ × ℤ, (w.1 : ZMod p) ≠ 0 → lineOf p w < p := fun w hw => by
    simp only [lineOf, hw, ↓reduceIte]
    exact ZMod.val_lt _
  have heq : ∀ w : ℤ × ℤ, (w.1 : ZMod p) = 0 → lineOf p w = p := fun w hw => by
    simp only [lineOf, hw, ↓reduceIte]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [zdet, Int.cast_sub, Int.cast_mul]
  by_cases h1 : (z.1 : ZMod p) = 0 <;> by_cases h1' : (z'.1 : ZMod p) = 0
  · grind
  · grind
  · grind
  · simp only [lineOf, h1, h1', ↓reduceIte]
    constructor
    · intro h
      have h' := ZMod.val_injective p h
      field_simp [h1, h1'] at h'
      linear_combination -h'
    grind

/-- For squarefree `D` and primitive `z, z'`, the line tuples agree iff `D ∣ det(z, z')`. -/
theorem lineKey_eq_iff {D : ℕ} (hD : Squarefree D) {z z' : ℤ × ℤ} (hz : Int.gcd z.1 z.2 = 1)
    (hz' : Int.gcd z'.1 z'.2 = 1) : lineKey D z = lineKey D z' ↔ (D : ℤ) ∣ zdet z z' := by
  constructor
  · intro h
    -- every prime factor of `D` divides the determinant, and `D` is their product
    have hp : ∀ p ∈ D.primeFactors, p ∣ (zdet z z').natAbs := by
      intro p hpD
      have hl := congrFun h p
      simp only [lineKey, hpD, ↓reduceIte] at hl
      exact Int.ofNat_dvd_left.1 <| lineOf_eq_iff (Nat.prime_of_mem_primeFactors hpD) hz hz' |>.1 hl
    have := Finset.prod_primes_dvd (zdet z z').natAbs
      (fun p hpD => Nat.prime_of_mem_primeFactors hpD |>.prime) hp
    rw [Nat.prod_primeFactors_of_squarefree hD] at this
    exact Int.ofNat_dvd_left.2 this
  · intro h
    funext p
    unfold lineKey
    split_ifs with hpD
    · exact lineOf_eq_iff (Nat.prime_of_mem_primeFactors hpD) hz hz' |>.2
        <| Int.natCast_dvd_natCast.2 (Nat.dvd_of_mem_primeFactors hpD) |>.trans h
    · rfl

/-! ### The block bound -/

/-- The lattice constant `c₀ = 256 · 2561` of a block. -/
def latConst : ℝ := 655616

section
variable {z₀ w : ℤ × ℤ} (h : zdet z₀ w = 1)
include h

/-- The Plücker identity `det(z, z') = det(z, w) det(z₀, z') - det(z₀, z) det(z', w)` when
`det(z₀, w) = 1`. -/
theorem zdet_eq_of_zdet_eq_one (z z' : ℤ × ℤ) :
    zdet z z' = zdet z w * zdet z₀ z' - zdet z₀ z * zdet z' w := by
  unfold zdet at *
  grind

/-- A position is determined by `det(v, w)` and `det(z₀, v)` when `det(z₀, w) = 1`. -/
theorem eq_of_zdet_eq {v v' : ℤ × ℤ}
    (h₁ : zdet v w = zdet v' w) (h₂ : zdet z₀ v = zdet z₀ v') : v = v' := Eq.trans (eq_zdet_smul_add h v) <| Eq.trans (by
        rw [h₁, h₂]) (eq_zdet_smul_add h v').symm

end

open scoped Classical in
/-- The positions of a lattice block around `z₀`: the line tuple of `z₀`, in the cell of `z₀` or
in the cell shifted by `δ`. -/
def blockSet (U V u v r H : ℝ) (D : ℕ) (δ : ℤ) (z₀ : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  rootPositions U V u v r |>.filter fun y => lineKey D y = lineKey D z₀ ∧
    (rootCell H r y = rootCell H r z₀ ∨ rootCell H r y = rootCell H r z₀ + δ)

open scoped Classical in
/-- Membership in a lattice block. -/
theorem mem_blockSet {U V u v r H : ℝ} {D : ℕ} {δ : ℤ} {z₀ y : ℤ × ℤ} :
    y ∈ blockSet U V u v r H D δ z₀ ↔ y ∈ rootPositions U V u v r ∧ lineKey D y = lineKey D z₀ ∧
      (rootCell H r y = rootCell H r z₀ ∨ rootCell H r y = rootCell H r z₀ + δ) := by
  exact mem_filter

/-- `|⌊a⌋ - ⌊b⌋| ≤ n` gives `|a - b| < n + 1`. -/
private theorem abs_sub_lt_of_floor {a b : ℝ} {n : ℤ} (h : |⌊a⌋ - ⌊b⌋| ≤ n) :
    |a - b| < n + 1 := by
  have h1 := Int.floor_le a
  have h2 := Int.lt_floor_add_one a
  have h3 := Int.floor_le b
  have h4 := Int.lt_floor_add_one b
  have h' : |((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ)| ≤ n := by exact_mod_cast h
  grind

/-- **The coordinates of a lattice block** (PD `mem:lattice-shape`). Let `z₀` be a good source
of the root box. The positions with the line tuple of `z₀` in its cell or in the cell shifted by
`δ` embed into a box `|m₁| ≤ A'`, `|m₂| ≤ B'` with `A' B' ≤ 6 c₀² Y` and `A', B' ≤ Y^{0.9}`, and
`det(z, z') = D (m₁ m₂' - m₂ m₁')` on them. -/
theorem exists_block_embedding {Y d₀ U V u v r : ℝ} {D : ℕ} {δ : ℤ} (hδ : |δ| ≤ 2560)
    (hY : 1 ≤ Y) (hYc : 8 * latConst ≤ Y ^ᵣ (1 / 10)) (hd₀ : 0 < d₀) (hD : d₀ ≤ D)
    (hDsq : Squarefree D) (hU : 0 < U) (hUu : U ≤ u) (hu : u ≤ 16 * U) {z₀ : ℤ × ℤ}
    (hz₀ : z₀ ∈ rootPositions U V u v r) (hgood : GoodPad Y D <| posRatio r z₀) :
    ∃ (A' B' : ℕ) (emb : ℤ × ℤ → ℤ × ℤ), (A' : ℝ) * B' ≤ 6 * latConst ^ 2 * Y ∧
      (A' : ℝ) ≤ Y ^ᵣ (9 / 10) ∧ (B' : ℝ) ≤ Y ^ᵣ (9 / 10) ∧
      Set.InjOn emb (blockSet U V u v r (d₀ * Y) D δ z₀) ∧
      (∀ y ∈ blockSet U V u v r (d₀ * Y) D δ z₀, emb y ∈ intBox A' B') ∧
      ∀ z ∈ blockSet U V u v r (d₀ * Y) D δ z₀, ∀ z' ∈ blockSet U V u v r (d₀ * Y) D δ z₀,
        zdet z z' = D * ((emb z).1 * (emb z').2 - (emb z).2 * (emb z').1) := by
  set H := d₀ * Y with hH
  have hH0 : 0 < H := by positivity
  have hD0 := hd₀.trans_le hD
  set w₀ := complement z₀ with hw₀
  have hdet1 := zdet_complement <| gcd_eq_one_of_mem_rootPositions hz₀
  obtain ⟨hτ₀1, hτ₀2⟩ := tau_mem_of_mem_rootPositions hU hUu hu hz₀
  set τ₀ := tau r z₀ with hτ₀
  have hτ₀pos : 0 < τ₀ := by linarith
  set α := (D : ℝ) * posRatio r z₀ with hα
  -- test (i) at `α`
  have hgood' : ∀ l : ℕ, 1 ≤ l → (l : ℝ) ≤ Y ^ᵣ (1 / 5) →
      Y ^ (-(7 / 10 : ℝ)) < circleDist (l * α) := fun l hl hlY => by
    rw [hα, ← mul_assoc]
    exact hgood l hl hlY
  obtain ⟨h₁, l₁, h₂, l₂, hdetL, A', B', hAB, hA, hB, hreg⟩ :=
    exists_lattice_box (c := latConst) hY (by norm_num [latConst]) hYc hgood'
  set hc : ℤ × ℤ → ℤ := fun v => zdet v w₀ with hhc
  set lc : ℤ × ℤ → ℤ := fun v => zdet z₀ v / D with hlc
  refine ⟨A', B', fun v => (hc v * l₂ - lc v * h₂, h₁ * lc v - l₁ * hc v), hAB, hA, hB, ?_⟩
  set T := blockSet U V u v r (d₀ * Y) D δ z₀ with hT
  -- facts on the block
  have hTdvd : ∀ v ∈ T, zdet z₀ v = D * lc v := by
    intro v hv
    rw [hT, mem_blockSet] at hv
    exact Int.mul_ediv_cancel' (lineKey_eq_iff hDsq (gcd_eq_one_of_mem_rootPositions hz₀)
      (gcd_eq_one_of_mem_rootPositions hv.1) |>.1 hv.2.1.symm) |>.symm
  have hTτ : ∀ v ∈ T, (hc v : ℝ) + lc v * α = tau r v / τ₀ := by
    intro v hv
    have hv' := eq_zdet_smul_add hdet1 v
    rw [hTdvd v hv] at hv'
    have h1 : (v.1 : ℝ) = hc v * z₀.1 + D * lc v * w₀.1 := by
      exact_mod_cast (congrArg Prod.fst hv')
    have htv : tau r v = hc v * τ₀ + D * lc v * tau r w₀ := by
      simp only [tau, hτ₀]
      rw [h1, show (v.2 : ℝ) = hc v * z₀.2 + D * lc v * w₀.2 by
        have := congrArg Prod.snd hv'
        exact_mod_cast this]
      ring
    rw [htv, hα, posRatio, ← hτ₀, ← hw₀]
    field_simp
  have hTh : ∀ v ∈ T, |(hc v : ℝ) + lc v * α| ≤ latConst := by
    intro v hv
    rw [hTτ v hv]
    obtain ⟨hτ1, hτ2⟩ := tau_mem_of_mem_rootPositions hU hUu hu (mem_blockSet.1 hv).1
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < tau r v), abs_of_pos hτ₀pos,
      div_le_iff₀ hτ₀pos]
    unfold latConst
    nlinarith
  have hTl : ∀ v ∈ T, |(lc v : ℝ)| ≤ latConst * Y := by
    intro v hv
    have hv' := mem_blockSet.1 hv
    obtain ⟨hτ1, hτ2⟩ := tau_mem_of_mem_rootPositions hU hUu hu hv'.1
    have hτv : 0 < tau r v := by linarith
    -- the cells differ by at most `|δ|`
    have hcell : |rootCell H r v - rootCell H r z₀| ≤ (2560 : ℤ) := by
      rcases hv'.2.2 with h | h
      · rw [h, sub_self, abs_zero]
        norm_num
      · grind
    have hab := abs_sub_lt_of_floor hcell
    rw [← sub_div, abs_div, abs_of_pos hH0, div_lt_iff₀ hH0,
      div_tau_sub_div_tau r hτ₀pos.ne' hτv.ne', abs_div,
      abs_of_pos <| mul_pos hτ₀pos hτv, div_lt_iff₀ <| mul_pos hτ₀pos hτv] at hab
    rw [show (zdet z₀ v : ℝ) = D * lc v by exact_mod_cast hTdvd v hv, abs_mul, abs_of_pos hD0] at hab
    have hττ : τ₀ * tau r v ≤ 256 := by nlinarith
    have : (D : ℝ) * |(lc v : ℝ)| ≤ D * (latConst * Y) := by
      have h1 : (D : ℝ) * |(lc v : ℝ)| < ((2560 : ℤ) + 1) * H * 256 := by
        have : ((2560 : ℤ) + 1 : ℝ) * H * (τ₀ * tau r v) ≤ ((2560 : ℤ) + 1) * H * 256 :=
          mul_le_mul_of_nonneg_left hττ <| by positivity
        linarith
      have h2 : ((2560 : ℤ) + 1 : ℝ) * H * 256 ≤ D * (latConst * Y) := by
        rw [hH]
        unfold latConst
        push_cast
        nlinarith
      linarith
    exact le_of_mul_le_mul_left this hD0
  refine ⟨fun v hv v' hv' he => ?_, fun v hv => ?_, fun z hz z' hz' => ?_⟩
  · -- the coordinates determine the position
    simp only [Prod.mk.injEq] at he
    have e1 : hc v = hc v' := by
      have : hc v = (hc v * l₂ - lc v * h₂) * h₁ + (h₁ * lc v - l₁ * hc v) * h₂ := by
        linear_combination (-(hc v)) * hdetL
      rw [this, show hc v' = (hc v' * l₂ - lc v' * h₂) * h₁ + (h₁ * lc v' - l₁ * hc v') * h₂ by
        linear_combination (-(hc v')) * hdetL, he.1, he.2]
    have e2 : lc v = lc v' := by
      have : lc v = (hc v * l₂ - lc v * h₂) * l₁ + (h₁ * lc v - l₁ * hc v) * l₂ := by
        linear_combination (-(lc v)) * hdetL
      rw [this, show lc v' = (hc v' * l₂ - lc v' * h₂) * l₁ + (h₁ * lc v' - l₁ * hc v') * l₂ by
        linear_combination (-(lc v')) * hdetL, he.1, he.2]
    refine eq_of_zdet_eq hdet1 e1 ?_
    rw [hTdvd v hv, hTdvd v' hv', e2]
  · -- the coordinates lie in the box
    obtain ⟨h1, h2⟩ := hreg (hc v) (lc v) (hTl v hv) <| hTh v hv
    exact mem_product.2 ⟨mem_Icc.2 <| abs_le.1 h1, mem_Icc.2 <| abs_le.1 h2⟩
  · -- `det(z, z')/D` is the determinant of the coordinates
    rw [zdet_eq_of_zdet_eq_one hdet1 z z', hTdvd z hz, hTdvd z' hz']
    grind

open scoped Classical in
/-- **The lattice blocks** (PD `mem:lattice-shape` and the tensor step): for `|δ| ≤ 2560`, the
kernel `[z good] [D ∣ det(z, z')] [cell z' = cell z + δ] e(ϑ det(z, z')/D)` on the root box has
norm at most `n`, whenever the determinant matrix `e(ϑ (m₁ m₂' - m₂ m₁'))` has norm at most `n`
on every box with sides `A' B' ≤ 6 c₀² Y` and `A', B' ≤ Y^{0.9}`. -/
theorem kerLe_shiftKernel_of_box {Y d₀ U V u v r ϑ n : ℝ} {D : ℕ} {δ : ℤ} (hδ : |δ| ≤ 2560)
    (hY : 1 ≤ Y) (hYc : 8 * latConst ≤ Y ^ᵣ (1 / 10)) (hd₀ : 0 < d₀) (hD : d₀ ≤ D)
    (hDsq : Squarefree D) (hU : 0 < U) (hUu : U ≤ u) (hu : u ≤ 16 * U) (hn : 0 ≤ n)
    (hbox : ∀ A' B' : ℕ, (A' : ℝ) * B' ≤ 6 * latConst ^ 2 * Y → (A' : ℝ) ≤ Y ^ᵣ (9 / 10) →
      (B' : ℝ) ≤ Y ^ᵣ (9 / 10) →
      KerLe (intBox A' B') (intBox A' B') (fun m m' => ephase <| ϑ * (m.1 * m'.2 - m.2 * m'.1)) n) :
    KerLe (rootPositions U V u v r) (rootPositions U V u v r)
      (fun z z' => if GoodPad Y D (posRatio r z) ∧ (D : ℤ) ∣ zdet z z' ∧
          rootCell (d₀ * Y) r z' = rootCell (d₀ * Y) r z + δ then
        ephase <| ϑ * (zdet z z' / D : ℤ) else 0) n := by
  set H := d₀ * Y with hH
  have hD0' : (D : ℤ) ≠ 0 := by exact_mod_cast hd₀.trans_le hD |>.ne'
  refine KerLe.block (fun z => (lineKey D z, rootCell H r z))
    (fun z' => (lineKey D z', rootCell H r z' - δ)) ?_ ?_
  · -- the kernel joins equal line tuples, and cells shifted by `δ`
    intro z hz z' hz' hne
    have hc : GoodPad Y D (posRatio r z) ∧ (D : ℤ) ∣ zdet z z' ∧
        rootCell H r z' = rootCell H r z + δ := by
      by_contra h
      exact hne <| ite_eq_right_iff.2 fun h' => h h' |>.elim
    simp only [Prod.mk.injEq]
    exact ⟨lineKey_eq_iff hDsq (gcd_eq_one_of_mem_rootPositions hz)
      (gcd_eq_one_of_mem_rootPositions hz') |>.2 hc.2.1, by omega⟩
  · rintro ⟨kk, c⟩
    by_cases hex : ∃ z₀ ∈ rootPositions U V u v r |>.filter
        fun z => (lineKey D z, rootCell H r z) = (kk, c), GoodPad Y D (posRatio r z₀)
    · obtain ⟨z₀, hz₀, hg₀⟩ := hex
      rw [mem_filter, Prod.mk.injEq] at hz₀
      obtain ⟨A', B', emb, hAB, hA, hB, hinj, hmap, hdet⟩ :=
        exists_block_embedding hδ hY hYc hd₀ hD hDsq hU hUu hu hz₀.1 hg₀
      -- the source and target sets lie in the block of `z₀`
      have hsrc : (rootPositions U V u v r).filter
          (fun z => (lineKey D z, rootCell H r z) = (kk, c)) ⊆
          blockSet U V u v r (d₀ * Y) D δ z₀ := by
        intro z hz
        rw [mem_filter, Prod.mk.injEq] at hz
        exact mem_blockSet.2 ⟨hz.1, hz.2.1.trans hz₀.2.1.symm, Or.inl <| hz.2.2.trans hz₀.2.2.symm⟩
      have htgt : (rootPositions U V u v r).filter
          (fun z' => (lineKey D z', rootCell H r z' - δ) = (kk, c)) ⊆
          blockSet U V u v r (d₀ * Y) D δ z₀ := by
        intro z' hz'
        rw [mem_filter, Prod.mk.injEq] at hz'
        refine mem_blockSet.2 ⟨hz'.1, hz'.2.1.trans hz₀.2.1.symm, Or.inr ?_⟩
        have := hz'.2.2
        rw [hz₀.2.2]
        linarith
      have hE := hbox A' B' hAB hA hB |>.comp_embed (hinj.mono hsrc) (hinj.mono htgt)
        (fun z hz => hmap z <| hsrc hz) fun z hz => hmap z <| htgt hz
      have hE' := hE.mul_diag (φ := fun z => if GoodPad Y D <| posRatio r z then (1 : ℂ) else 0)
        (φ' := fun _ => (1 : ℂ)) (fun z _ => by split_ifs <;> simp) fun _ _ => by simp
      refine hE'.congr fun z hz z' hz' => ?_
      have hzb := hsrc hz
      have hzb' := htgt hz'
      rw [mem_filter, Prod.mk.injEq] at hz hz'
      have hdvd :=
        lineKey_eq_iff hDsq (gcd_eq_one_of_mem_rootPositions hz.1)
          (gcd_eq_one_of_mem_rootPositions hz'.1) |>.1 <| hz.2.1.trans hz'.2.1.symm
      have hcell : rootCell H r z' = rootCell H r z + δ := by
        have := hz'.2.2
        rw [hz.2.2]
        linarith
      have hq : zdet z z' / D = (emb z).1 * (emb z').2 - (emb z).2 * (emb z').1 := by
        rw [hdet z hzb z' hzb']
        exact Int.mul_ediv_cancel_left _ hD0'
      simp only [hdvd, hcell, and_true, mul_one]
      split_ifs with hg
      · rw [one_mul, hq]
        push_cast
        ring_nf
      simp
    · -- no good source: the block kernel vanishes
      push Not at hex
      refine kerLe_zero _ _ |>.mono le_rfl hn |>.congr fun z hz z' _ => ?_
      grind

end Erdos408.OneSided
