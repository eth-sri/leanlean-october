module

public import Erdos408.OneSided.Model
public import Erdos408.OneSided.Bands

/-!
# Counting boundary cubes

The geometric counts behind RR6 (`Boundary.lean`, `blueprint/one_sided_type_ii.md` §15).

* Cells: the cells `[α + i λ, α + (i + 1) λ)` meeting a set of diameter `δ` number at most
  `δ / λ + 2` (`card_cells_le`).
* The transported ratio `ρ(r) = τ_r(w_z)/τ_r(z)` of a primitive `z` satisfies
  `ρ(r) - ρ(s) = (r - s)/(τ_r(z) τ_s(z))` (`tauRatio_sub`), so it is injective and
  `256`-Lipschitz where `τ ≥ 1/16`.
* Atoms: both good-state tests at a ratio `ρ` depend only on the comparisons of
  `‖m ρ‖` with `θ` for the finitely many atoms `(m, θ) ∈ goodAtoms`
  (`good_iff_of_atomsAgree`); a test changing between two ratios forces a breakpoint
  `‖m ρ(s)‖ = θ` in between (`exists_breakpoint`).
* Faces and breakpoints: if the indicator of one visit differs at two points of a cube, the
  cube meets a face `u τ = U, 16U` (`UFace`), a face `v τ + z₂/u = V, 2V` (`VFace`), or a
  breakpoint (`Breakpoint`) (`visitBad_of_ne`). Each kind is counted fiber by fiber, in
  `u`, `v` and `r` respectively (`card_filter_visitBad_le`).
* Sizes: with labels, band primes and band sizes at most `Λ = exp(2 L^{1/5})`, the atoms have
  total weight `O(S⁹)`, `S = Λ^{K(J+2)}` (`sum_goodAtoms_le`), so one visit makes at most
  `10⁷ N S⁹ n²` cubes bad (`card_filter_visitBad_le_pow`), and the `N + 1` visits together
  at most `n² exp(L^{1/2})`, eventually (`eventually_visits_le`).
-/

@[expose] public noncomputable section

namespace Erdos408.OneSided

open Finset Real

variable {K : ℕ}

/-! ### Counting cells -/

/-- A finite set of integers whose pairwise differences are at most `D ≥ 0` has at most
`D + 1` elements. -/
theorem card_le_of_sub_le {F : Finset ℤ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ a ∈ F, ∀ b ∈ F, (a - b : ℤ) ≤ D) : (F.card : ℝ) ≤ D + 1 := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp only [card_empty, Nat.cast_zero]
    linarith
  -- step: `F` lies between its least and largest elements
  have hsub : F ⊆ Icc (F.min' hF) (F.max' hF) := fun a ha =>
    mem_Icc.2 ⟨min'_le F a ha, le_max' F a ha⟩
  have hmm : F.min' hF ≤ F.max' hF := min'_le_max' F hF
  have hcard : F.card ≤ ((F.max' hF + 1 - F.min' hF).toNat : ℤ) := by
    exact_mod_cast (card_le_card hsub).trans (Int.card_Icc _ _).le
  rw [Int.toNat_of_nonneg (by omega)] at hcard
  have hle := h _ (max'_mem F hF) _ (min'_mem F hF)
  have hcast : (F.card : ℝ) ≤ (F.max' hF - F.min' hF + 1 : ℤ) := by
    exact_mod_cast by omega
  push_cast at hcast hle ⊢
  linarith

/-- The cells `[α + i λ, α + (i + 1) λ)` meeting a set of diameter at most `δ` number at most
`δ / λ + 2`. -/
theorem card_cells_le {F : Finset ℕ} {S : Set ℝ} {α lam δ } (hlam : 0 < lam) (hδ : 0 ≤ δ)
    (hS : ∀ s ∈ S, ∀ t ∈ S, s - t ≤ δ)
    (hF : ∀ i ∈ F, ∃ s ∈ S, α + i * lam ≤ s ∧ s < α + (i + 1) * lam) :
    (F.card : ℝ) ≤ δ / lam + 2 := by
  have hcard : (F.image fun i : ℕ => (i : ℤ)).card = F.card :=
    card_image_of_injective _ Nat.cast_injective
  rw [← hcard]
  refine (card_le_of_sub_le (show 0 ≤ δ / lam + 1 by positivity) ?_).trans (by linarith)
  simp only [mem_image]
  rintro _ ⟨i, hi, rfl⟩ _ ⟨i', hi', rfl⟩
  obtain ⟨s, hs, hs₁, hs₂⟩ := hF i hi
  obtain ⟨t, ht, ht₁, ht₂⟩ := hF i' hi'
  have hst := hS s hs t ht
  -- step: `(i - i' - 1) λ < s - t ≤ δ`
  have key : ((i : ℝ) - i' - 1) * lam ≤ δ := by linarith
  have key' : i - i' - 1 ≤ δ / lam := by rwa [le_div_iff₀ hlam]
  push_cast
  linarith

/-- A point lies in at most one cell `[i/n, (i + 1)/n)`. -/
theorem eq_of_mem_cell {n i i' : ℕ} (hn : 1 ≤ n) {s : ℝ} (hi : (i : ℝ) / n ≤ s)
    (hi' : s < ((i : ℝ) + 1) / n) (hj : (i' : ℝ) / n ≤ s) (hj' : s < ((i' : ℝ) + 1) / n) :
    i = i' := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn'] at hi hj
  rw [lt_div_iff₀ hn'] at hi' hj'
  have h₁' : i < i' + 1 := by exact_mod_cast show (i : ℝ) < i' + 1 by nlinarith
  have h₂' : i' < i + 1 := by exact_mod_cast show (i' : ℝ) < i + 1 by nlinarith
  omega

/-! ### The intermediate value theorem -/

/-- A continuous function on `[0, 1]` whose membership in `[lo, hi]` differs at the two ends
takes the value `lo` or `hi`. -/
theorem exists_eq_of_mem_Icc_ne {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) {lo hi }
    (h : ¬(lo ≤ f 0 ∧ f 0 ≤ hi ↔ lo ≤ f 1 ∧ f 1 ≤ hi)) :
    ∃ t ∈ Set.Icc 0 1, f t = lo ∨ f t = hi := by
  have hivt := intermediate_value_uIcc (a := 0) (b := 1) (f := f)
    (by rwa [Set.uIcc_of_le zero_le_one])
  rw [Set.uIcc_of_le zero_le_one] at hivt
  -- step: `lo` or `hi` lies between the values at the ends
  have key : lo ∈ Set.uIcc (f 0) (f 1) ∨ hi ∈ Set.uIcc (f 0) (f 1) := by
    simp only [Set.mem_uIcc]
    grind
  grind

/-! ### The transported ratio -/

/-- `τ_r(z) - τ_s(z) = (r - s) z₂`. -/
theorem tau_sub_tau (r s) (z) : tau r z - tau s z = (r - s) * z.2 := by
  unfold tau
  ring

/-- `τ` is affine along a segment. -/
theorem tau_lineMap (r r' t) (z) :
    tau (r + t * (r' - r)) z = tau r z + t * (tau r' z - tau r z) := by
  unfold tau
  ring

/-- For primitive `z`, `ρ(r) - ρ(s) = (r - s)/(τ_r(z) τ_s(z))`, since `det(z, w_z) = 1`. -/
theorem tauRatio_sub {z } (hz : Int.gcd z.1 z.2 = 1) {r s } (hr : tau r z ≠ 0)
    (hs : tau s z ≠ 0) :
    tau r (complement z) / tau r z - tau s (complement z) / tau s z =
      (r - s) / (tau r z * tau s z) := by
  have hgcd : ((z.1 * Int.gcdA z.1 z.2 + z.2 * Int.gcdB z.1 z.2 : ℤ) : ℝ) = 1 := by
    rw [← Int.gcd_eq_gcd_ab, hz, Nat.cast_one, Int.cast_one]
  push_cast at hgcd
  rw [div_sub_div _ _ hr hs]
  congr 1
  unfold tau complement
  grind

/-- The circle distance is continuous. -/
theorem continuous_circleDist : Continuous circleDist :=
  (LipschitzWith.of_dist_le_mul fun a b => by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    unfold circleDist
    have h₁ : |a - round a| ≤ |a - b| + |b - round b| :=
      (round_le a (round b)).trans (abs_sub_le a b _)
    have h₂ : |b - round b| ≤ |a - b| + |a - round a| := by
      refine (round_le b (round a)).trans ((abs_sub_le b a _).trans ?_)
      grind
    grind).continuous

/-! ### Atoms of the good-state tests -/

open scoped Classical in
/-- The atoms `(m, θ)` of the good-state tests of the lists `p`: test (i) compares
`‖l D ρ‖` with `Y^{-7/10}` for the omission products `D` and `l ≤ Y^{1/5}`, and test (ii)
compares `‖(D Z - D' Z') (∏ T) ρ‖` with `100 exp(-L^{a_i})`. -/
def goodAtoms (x) (d) (Y) {J } (p)  :=
  ((univ ×ˢ range (⌊Y ^ (1 / 5 : ℝ)⌋₊ + 1)).image fun a : (Fin K → Fin (J + 1)) × ℕ =>
      (((a.2 * omitProd p a.1 : ℕ) : ℤ), Y ^ (-(7 / 10 : ℝ)))) ∪
    (univ : Finset (Finset (Fin K) × Fin K)).biUnion fun Ii =>
      (freshDraws x d Ii.1).biUnion fun T =>
        ((univ ×ˢ univ) ×ˢ selections x d Ii.1 Ii.2 ×ˢ selections x d Ii.1 Ii.2).image
          fun b : ((Fin K → Fin (J + 1)) × (Fin K → Fin (J + 1))) ×
              (Fin K → ℕ) × (Fin K → ℕ) =>
            (((omitProd p b.1.1 * ∏ j, b.2.1 j : ℕ) -
                (omitProd p b.1.2 * ∏ j, b.2.2 j : ℕ)) * ∏ j, T j,
              100 * Real.exp (-Real.log x ^ d.a Ii.2))

/-- Two ratios agree on the atoms `A` when every comparison `θ < ‖m ρ‖` and `θ ≤ ‖m ρ‖` is the
same at both. -/
def AtomsAgree (A : Finset (ℤ × ℝ)) (ρ ρ')  :=
  ∀ a ∈ A, (a.2 < circleDist (a.1 * ρ) ↔ a.2 < circleDist (a.1 * ρ')) ∧
    (a.2 ≤ circleDist (a.1 * ρ) ↔ a.2 ≤ circleDist (a.1 * ρ'))

section
variable {x : ℝ} {d : Data K} {Y : ℝ} (d₀ : ℝ) {J : ℕ} {p : Lists K J} {ρ ρ' : ℝ} (h : AtomsAgree (goodAtoms x d Y p) ρ ρ')
include Y h

open scoped Classical in
/-- Test (ii) depends only on the comparisons at the atoms. -/
theorem goodSecond_iff_of_atomsAgree :
    GoodSecond x d d₀ ρ p ↔ GoodSecond x d d₀ ρ' p := by
  refine forall_congr' fun I => forall_congr' fun hI => ?_
  rw [filter_congr fun T hT =>
    not_congr (show Separated x d d₀ I (I.max' hI) ρ p T ↔ Separated x d d₀ I (I.max' hI) ρ' p T by
        classical
        -- step: each comparison of the separation is at an atom
        have key : ∀ (o o' : Fin K → Fin (J + 1)), ∀ Z ∈ selections x d I (I.max' hI),
            ∀ Z' ∈ selections x d I (I.max' hI),
            100 * Real.exp (-Real.log x ^ d.a (I.max' hI)) ≤
                circleDist ((omitProd p o * ∏ j, Z j - omitProd p o' * ∏ j, Z' j) *
                  (∏ j, T j) * ρ) ↔
              100 * Real.exp (-Real.log x ^ d.a (I.max' hI)) ≤
                circleDist ((omitProd p o * ∏ j, Z j - omitProd p o' * ∏ j, Z' j) *
                  (∏ j, T j) * ρ') := by
          intro o o' Z hZ Z' hZ'
          have := (h _ (by
              refine mem_union_right _ (mem_biUnion.2 ⟨(I, I.max' hI), mem_univ _, mem_biUnion.2 ⟨T, hT,
                mem_image.2 ⟨((o, o'), (Z, Z')), ?_, rfl⟩⟩⟩)
              grind)).2
          push_cast at this ⊢
          exact this
        unfold Separated
        grind)]

/-- Both tests depend only on the comparisons at the atoms. -/
theorem good_iff_of_atomsAgree :
    GoodFirst Y d₀ ρ p ∧ GoodSecond x d d₀ ρ p ↔
      GoodFirst Y d₀ ρ' p ∧ GoodSecond x d d₀ ρ' p :=
  and_congr (by
      have key : ∀ (o : Fin K → Fin (J + 1)) (l : ℕ), l ≤ Y ^ (1 / 5 : ℝ) →
          (Y ^ (-(7 / 10 : ℝ)) < circleDist (l * omitProd p o * ρ) ↔
            Y ^ (-(7 / 10 : ℝ)) < circleDist (l * omitProd p o * ρ')) := by
        intro o l hlY
        have := (h _ (mem_union_left _ (mem_image.2 ⟨(o, l), mem_product.2 ⟨mem_univ _,
              mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor hlY))⟩, rfl⟩))).1
        push_cast at this
        exact this
      unfold GoodFirst
      grind) (goodSecond_iff_of_atomsAgree d₀ h)

end

/-! ### Faces and breakpoints -/

/-- The real cube `i` at the scales `U, V`: `u/U ∈ [1 + i₁/n, 1 + (i₁ + 1)/n)`,
`v/V ∈ [1 + i₂/n, 1 + (i₂ + 1)/n)` and `r ∈ [i₃/n, (i₃ + 1)/n)`. -/
def InCube (U V) (n : ℕ) (i : ℕ × ℕ × ℕ) (u v r : ℝ)  :=
  (1 + i.1 / n) * U ≤ u ∧ u < (1 + (i.1 + 1) / n) * U ∧
    (1 + i.2.1 / n) * V ≤ v ∧ v < (1 + (i.2.1 + 1) / n) * V ∧
    i.2.2 / n ≤ r ∧ r < (i.2.2 + 1) / n

/-- The cube `i` meets a face `u τ_r(z) ∈ {U, 16U}` of the box condition. -/
def UFace (U) (n : ℕ) (z) (i : ℕ × ℕ × ℕ)  :=
  ∃ u r : ℝ, (1 + i.1 / n) * U ≤ u ∧ u < (1 + (i.1 + 1) / n) * U ∧ i.2.2 / n ≤ r ∧
    r < (i.2.2 + 1) / n ∧ (u * tau r z = U ∨ u * tau r z = 16 * U)

/-- The cube `i` meets a face `v τ_r(z) + z₂/u ∈ {V, 2V}` of the box condition at a point
where `τ_r(z) ≥ 1/16`. -/
def VFace (U V) (n) (z) (i)  :=
  ∃ u v r, InCube U V n i u v r ∧ 1 / 16 ≤ tau r z ∧
    (v * tau r z + z.2 / u = V ∨ v * tau r z + z.2 / u = 2 * V)

section
variable (x : ℝ) (d : Data K) (Y : ℝ)

/-- The column of the cube `i` contains a breakpoint `‖m ρ(s)‖ = θ` of an atom of the tests
of the lists `p`, at a point where `τ_s(z) ≥ 1/16`. -/
def Breakpoint {J } (p : Lists K J) (n : ℕ) (z)
    (i : ℕ × ℕ × ℕ)  :=
  ∃ a ∈ goodAtoms x d Y p, ∃ s : ℝ, i.2.2 / n ≤ s ∧ s < (i.2.2 + 1) / n ∧
    1 / 16 ≤ tau s z ∧ circleDist (a.1 * (tau s (complement z) / tau s z)) = a.2

/-- A visit at `z` with the lists `p` can make the cube `i` bad: `z` is primitive and the cube
meets a face or a breakpoint. -/
def VisitBad (U V) {J } (p : Lists K J) (n) (z)
    (i)  :=
  Int.gcd z.1 z.2 = 1 ∧ (UFace U n z i ∨ VFace U V n z i ∨ Breakpoint x d Y p n z i)

end

/-- The upper end of a cell: `(i + 1)/n ≤ m` for `i < m n`. -/
theorem add_one_div_le {i m n : ℕ} (hn : 1 ≤ n) (hi : i < m * n) :
    ((i : ℝ) + 1) / n ≤ m := by
  rw [div_le_iff₀ (by exact_mod_cast hn)]
  exact_mod_cast by omega

/-- A convex combination of two points of `[a, b)` lies in `[a, b)`. -/
theorem lineMap_mem_Ico {a b y y' t : ℝ} (hy : a ≤ y) (hy' : y < b) (hz : a ≤ y')
    (hz' : y' < b) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : a ≤ y + t * (y' - y) ∧ y + t * (y' - y) < b := by
  constructor
  · nlinarith
  · rcases ht₀.eq_or_lt with rfl | ht
    · linarith
    nlinarith

section
variable {U V : ℝ}

/-- The real cubes are convex. -/
theorem inCube_lineMap {n } {i } {u v r u' v' r' t }
    (hP : InCube U V n i u v r) (hQ : InCube U V n i u' v' r') (ht : t ∈ Set.Icc 0 1) :
    InCube U V n i (u + t * (u' - u)) (v + t * (v' - v)) (r + t * (r' - r)) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hP
  obtain ⟨h₁', h₂', h₃', h₄', h₅', h₆'⟩ := hQ
  obtain ⟨hu, hu'⟩ := lineMap_mem_Ico h₁ h₂ h₁' h₂' ht.1 ht.2
  obtain ⟨hv, hv'⟩ := lineMap_mem_Ico h₃ h₄ h₃' h₄' ht.1 ht.2
  obtain ⟨hr, hr'⟩ := lineMap_mem_Ico h₅ h₆ h₅' h₆' ht.1 ht.2
  exact ⟨hu, hu', hv, hv', hr, hr'⟩

/-- The points of a cube of the grid lie in `[U, 16U] × [V, 2V] × [0, 1]`. -/
theorem inCube_bounds (hU : 0 < U) (hV : 0 < V) {n } (hn : 1 ≤ n)
    {i } (hi₁ : i.1 < 15 * n) (hi₂ : i.2.1 < n) (hi₃ : i.2.2 < n) {u v r }
    (hP : InCube U V n i u v r) :
    U ≤ u ∧ u ≤ 16 * U ∧ V ≤ v ∧ v ≤ 2 * V ∧ 0 ≤ r ∧ r ≤ 1 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hP
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e₁ := add_one_div_le hn hi₁
  have e₂ := add_one_div_le hn (show i.2.1 < 1 * n by omega)
  have e₃ := add_one_div_le hn (show i.2.2 < 1 * n by omega)
  have f₁ : (0 : ℝ) ≤ i.1 / n := by positivity
  have f₂ : (0 : ℝ) ≤ i.2.1 / n := by positivity
  have f₃ : (0 : ℝ) ≤ i.2.2 / n := by positivity
  refine ⟨?_, ?_, ?_, ?_, by linarith, by linarith⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

end

/-- On the `u`-condition `U ≤ u τ ≤ 16 U` with `u ∈ [U, 16U]`, `τ ∈ [1/16, 16]`. -/
theorem tau_mem_of_uCond {U u τ : ℝ} (hU : 0 < U) (hu : U ≤ u) (hu' : u ≤ 16 * U)
    (h₁ : U ≤ u * τ) (h₂ : u * τ ≤ 16 * U) : 1 / 16 ≤ τ ∧ τ ≤ 16 := by
  constructor
  · nlinarith
  nlinarith

/-- **Classification.** If the indicator of one visit at `z` differs at two points of a cube
of the grid, the visit makes the cube bad: the cube meets a face of the box condition, or a
breakpoint of the tests. -/
theorem visitBad_of_ne {x : ℝ} {d : Data K} {Y d₀ U V : ℝ} (hU : 0 < U) (hV : 0 < V) {J : ℕ}
    {p : Lists K J} {n : ℕ} (hn : 1 ≤ n) {i } (hi₁ : i.1 < 15 * n)
    (hi₂ : i.2.1 < n) (hi₃ : i.2.2 < n) (z) {u v r u' v' r' : ℝ}
    (hP : InCube U V n i u v r) (hQ : InCube U V n i u' v' r')
    (hne : ¬(z ∈ rootPositions U V u v r ∧ GoodFirst Y d₀ (tau r (complement z) / tau r z) p ∧
        GoodSecond x d d₀ (tau r (complement z) / tau r z) p ↔
      z ∈ rootPositions U V u' v' r' ∧ GoodFirst Y d₀ (tau r' (complement z) / tau r' z) p ∧
        GoodSecond x d d₀ (tau r' (complement z) / tau r' z) p)) :
    VisitBad x d Y U V p n z i := by
  obtain ⟨hu₁, hu₂, -, -, -, -⟩ := inCube_bounds hU hV hn hi₁ hi₂ hi₃ hP
  obtain ⟨hu₁', hu₂', -, -, -, -⟩ := inCube_bounds hU hV hn hi₁ hi₂ hi₃ hQ
  -- step: membership is a constant condition, the `u`-condition and the `v`-condition
  have hmem : ∀ u v r, z ∈ rootPositions U V u v r ↔
      (z ∈ Icc (-(rootBound U V : ℤ)) (rootBound U V) ×ˢ
          Icc (-(rootBound U V : ℤ)) (rootBound U V) ∧ Int.gcd z.1 z.2 = 1) ∧
        (U ≤ u * tau r z ∧ u * tau r z ≤ 16 * U) ∧
        V ≤ v * tau r z + z.2 / u ∧ v * tau r z + z.2 / u ≤ 2 * V := by
    intro u v r
    simp only [rootPositions, mem_filter]
    tauto
  simp only [hmem] at hne
  by_cases hB : z ∈ Icc (-(rootBound U V : ℤ)) (rootBound U V) ×ˢ
      Icc (-(rootBound U V : ℤ)) (rootBound U V) ∧ Int.gcd z.1 z.2 = 1
  swap
  · grind
  refine ⟨hB.2, ?_⟩
  by_cases hu : U ≤ u * tau r z ∧ u * tau r z ≤ 16 * U ↔
      U ≤ u' * tau r' z ∧ u' * tau r' z ≤ 16 * U
  swap
  · -- step: the `u`-condition changes along the segment, which meets a `u`-face
    left
    have hcont : ContinuousOn (fun t : ℝ => (u + t * (u' - u)) * tau (r + t * (r' - r)) z)
        (Set.Icc 0 1) := by
      unfold tau
      fun_prop
    obtain ⟨t, ht, hft⟩ := exists_eq_of_mem_Icc_ne hcont (lo := U) 
      (by simpa using hu)
    obtain ⟨h₁, h₂, -, -, h₅, h₆⟩ := inCube_lineMap hP hQ ht
    exact ⟨_, _, h₁, h₂, h₅, h₆, hft⟩
  by_cases huc : U ≤ u * tau r z ∧ u * tau r z ≤ 16 * U
  swap
  · grind
  have huc' := hu.1 huc
  obtain ⟨hτ₁, hτ₂⟩ := tau_mem_of_uCond hU hu₁ hu₂ huc.1 huc.2
  obtain ⟨hτ₁', hτ₂'⟩ := tau_mem_of_uCond hU hu₁' hu₂' huc'.1 huc'.2
  by_cases hv : V ≤ v * tau r z + z.2 / u ∧ v * tau r z + z.2 / u ≤ 2 * V ↔
      V ≤ v' * tau r' z + z.2 / u' ∧ v' * tau r' z + z.2 / u' ≤ 2 * V
  swap
  · -- step: the `v`-condition changes along the segment, which meets a `v`-face
    right; left
    obtain ⟨t, ht, hft⟩ := exists_eq_of_mem_Icc_ne (show ContinuousOn (fun t : ℝ => (v + t * (v' - v)) * tau (r + t * (r' - r)) z + z.2 / (u + t * (u' - u))) (Set.Icc 0 1) by
        refine ContinuousOn.add ?_ (continuousOn_const.div (by fun_prop) (fun t ht => by
              obtain ⟨h₁, -, -, -, -, -⟩ := inCube_lineMap hP hQ ht
              obtain ⟨h₁', -⟩ := inCube_bounds hU hV hn hi₁ hi₂ hi₃ (inCube_lineMap hP hQ ht)
              linarith))
        unfold tau
        fun_prop)  
      (by simpa using hv)
    refine ⟨_, _, _, inCube_lineMap hP hQ ht, ?_, hft⟩
    rw [tau_lineMap]
    nlinarith [ht.1, ht.2]
  by_cases hvc : V ≤ v * tau r z + z.2 / u ∧ v * tau r z + z.2 / u ≤ 2 * V
  swap
  · grind
  -- step: the box condition holds at both points, so the tests change: a breakpoint
  right; right
  have hne' := fun h => hne (and_congr (iff_of_true ⟨hB, huc, hvc⟩ ⟨hB, huc', hv.1 hvc⟩) h)
  have hτ : ∀ s ∈ Set.uIcc r r', 1 / 16 ≤ tau s z := fun s hs =>
    (le_min hτ₁ hτ₁').trans (by
        rw [Set.mem_uIcc] at hs
        have hprod : (tau s z - tau r z) * (tau s z - tau r' z) ≤ 0 := by
          rw [tau_sub_tau, tau_sub_tau]
          have h : (s - r) * (s - r') ≤ 0 := by
            rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
            · nlinarith
            nlinarith
          have : (s - r) * z.2 * ((s - r') * z.2) = (s - r) * (s - r') * z.2 ^ 2 := by ring
          nlinarith
        by_contra hc
        push Not at hc
        have h₁ : tau s z < tau r z := by grind
        have h₂ : tau s z < tau r' z := by grind
        nlinarith)
  obtain ⟨a, ha, s, hs, hbr⟩ := show ∃ a ∈ goodAtoms x d Y p, ∃ s ∈ Set.uIcc r r', circleDist (a.1 * (tau s (complement z) / tau s z)) = a.2 by
      have hτ : ∀ s ∈ Set.uIcc r r', 0 < tau s z := (fun s hs => by linarith [hτ s hs])
      by_contra hno
      push Not at hno
      refine hne' (good_iff_of_atomsAgree d₀ fun a ha => ?_)
      have hlt := show a.2 < (fun s => Erdos408.OneSided.circleDist (↑a.1 * (Erdos408.OneSided.tau s (Erdos408.OneSided.complement z) / Erdos408.OneSided.tau s z))) r ↔ a.2 < (fun s => Erdos408.OneSided.circleDist (↑a.1 * (Erdos408.OneSided.tau s (Erdos408.OneSided.complement z) / Erdos408.OneSided.tau s z))) r' by
          have hivt := intermediate_value_uIcc (show ContinuousOn (fun s => circleDist (a.1 * (tau s (complement z) / tau s z))) (Set.uIcc r r') from continuous_circleDist.comp_continuousOn (continuousOn_const.mul (by
              unfold tau
              exact ((continuous_const.add (continuous_id.mul continuous_const)).continuousOn).div
                ((continuous_const.add (continuous_id.mul continuous_const)).continuousOn) (fun s hs => (hτ s hs).ne'))))
          constructor
          · intro h
            by_contra hc
            obtain ⟨s, hs, hfs⟩ := hivt (Set.mem_uIcc.2 (Or.inr ⟨not_lt.1 hc, h.le⟩))
            grind
          · intro h
            by_contra hc
            obtain ⟨s, hs, hfs⟩ := hivt (Set.mem_uIcc.2 (Or.inl ⟨not_lt.1 hc, h.le⟩))
            grind
      refine ⟨hlt, ?_⟩
      rwa [(Ne.symm (hno a ha r Set.left_mem_uIcc)).le_iff_lt,
        (Ne.symm (hno a ha r' Set.right_mem_uIcc)).le_iff_lt]
  obtain ⟨-, -, -, -, h₅, h₆⟩ := hP
  obtain ⟨-, -, -, -, h₅', h₆'⟩ := hQ
  rw [Set.mem_uIcc] at hs
  refine ⟨a, ha, s, ?_, ?_, hτ s (Set.mem_uIcc.2 hs), hbr⟩
  · grind
  grind

section
variable {a b c : ℕ}

/-! ### Counting fiber by fiber -/

open scoped Classical in
/-- The size of a subset of `[0, a) × [0, b) × [0, c)` as a triple sum. -/
theorem card_filter_prod_eq (P) :
    (((range a ×ˢ range b ×ˢ range c).filter P).card : ℝ) =
      ∑ i₁ ∈ range a, ∑ i₂ ∈ range b, ∑ i₃ ∈ range c, if P (i₁, i₂, i₃) then 1 else 0 := by
  rw [card_filter, Nat.cast_sum, sum_product]
  refine sum_congr rfl fun i₁ _ => ?_
  rw [sum_product]
  push_cast
  rfl

section
variable {P : ℕ × ℕ × ℕ → Prop} {B : ℝ}

open scoped Classical in
/-- Counting a subset of `[0, a) × [0, b) × [0, c)` along the first coordinate. -/
theorem card_filter_prod_le₁
    (h : ∀ i₂ i₃, ((range a).filter fun i₁ => P (i₁, i₂, i₃)).card ≤ B) :
    ((range a ×ˢ range b ×ˢ range c).filter P).card ≤ b * c * B := by
  rw [card_filter_prod_eq, sum_comm]
  calc _
      = _ := by
        refine sum_congr rfl fun i₂ _ => ?_
        rw [sum_comm]
        simp
    _ ≤ ∑ _i₂ ∈ range b, ∑ _i₃ ∈ range c, B := sum_le_sum fun i₂ _ => sum_le_sum fun i₃ _ => h i₂ i₃
    _ = b * c * B := by simp only [sum_const, card_range, nsmul_eq_mul]; ring

open scoped Classical in
/-- Counting a subset of `[0, a) × [0, b) × [0, c)` along the second coordinate. -/
theorem card_filter_prod_le₂
    (h : ∀ i₁ i₃, ((range b).filter fun i₂ => P (i₁, i₂, i₃)).card ≤ B) :
    ((range a ×ˢ range b ×ˢ range c).filter P).card ≤ a * c * B := by
  rw [card_filter_prod_eq]
  calc _
      = _ := by
        refine sum_congr rfl fun i₁ _ => ?_
        rw [sum_comm]
        simp
    _ ≤ ∑ _i₁ ∈ range a, ∑ _i₃ ∈ range c, B := sum_le_sum fun i₁ _ => sum_le_sum fun i₃ _ => h i₁ i₃
    _ = a * c * B := by simp only [sum_const, card_range, nsmul_eq_mul]; ring

open scoped Classical in
/-- Counting a subset of `[0, a) × [0, b) × [0, c)` along the third coordinate. -/
theorem card_filter_prod_le₃
    (h : ∀ i₁ i₂, ((range c).filter fun i₃ => P (i₁, i₂, i₃)).card ≤ B) :
    ((range a ×ˢ range b ×ˢ range c).filter P).card ≤ a * b * B := by
  rw [card_filter_prod_eq]
  calc _
      = _ := by
        simp
    _ ≤ ∑ _i₁ ∈ range a, ∑ _i₂ ∈ range b, B := sum_le_sum fun i₁ _ => sum_le_sum fun i₂ _ => h i₁ i₂
    _ = a * b * B := by simp only [sum_const, card_range, nsmul_eq_mul]; ring

end

end

/-! ### Counting the faces -/

/-- Within a column, `τ_r(z)` changes by at most `|z₂|/n`. -/
theorem abs_tau_sub_le_of_mem_cell {n i : ℕ} {s t } (hs : (i : ℝ) / n ≤ s)
    (hs' : s < ((i : ℝ) + 1) / n) (ht : (i : ℝ) / n ≤ t) (ht' : t < (i + 1) / n)
    (z) : |tau s z - tau t z| ≤ |(z.2 : ℝ)| / n := by
  rw [tau_sub_tau, abs_mul, div_eq_mul_one_div, mul_comm (|(z.2 : ℝ)|)]
  exact mul_le_mul_of_nonneg_right (by grind) (abs_nonneg _)

open scoped Classical in
/-- For a fixed column, the cells in `u` meeting `u τ_r(z) = c U`, `c ≥ 1`, number at most
`256 |z₂| + 2`: there `u = c U/τ_r(z)` with `τ_r(z) ≥ c/16`. -/
theorem card_uFace_fiber_le {U } (hU : 0 < U) {n } (hn : 1 ≤ n) (z) {c }
    (hc : 1 ≤ c) (i₃ : ℕ) :
    ((range (15 * n)).filter fun i₁ : ℕ => ∃ u r : ℝ, (1 + i₁ / n) * U ≤ u ∧
        u < (1 + (i₁ + 1) / n) * U ∧ i₃ / n ≤ r ∧ r < (i₃ + 1) / n ∧
        u * tau r z = c * U).card ≤ 256 * |(z.2 : ℝ)| + 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcU : 0 < c * U := by positivity
  set S : Set ℝ := {u | ∃ r : ℝ, (i₃ : ℝ) / n ≤ r ∧ r < ((i₃ : ℝ) + 1) / n ∧ 0 ≤ u ∧
    u ≤ 16 * U ∧ u * tau r z = c * U}
  refine le_trans (card_cells_le (S := S) (α := U) 
    (δ := 256 * U * |(z.2 : ℝ)| / n) (div_pos hU hn') (by positivity) ?_ ?_) (le_of_eq ?_)
  rotate_left 2
  · field_simp
  · -- step: `u - u' = u u' (τ_{r'} - τ_r)/(c U)`
    rintro s ⟨r, hr₁, hr₂, hs₀, hs₁, hs⟩ t ⟨r', hr₁', hr₂', ht₀, ht₁, ht⟩
    have hτ := abs_tau_sub_le_of_mem_cell hr₁' hr₂' hr₁ hr₂ z
    calc _ ≤ _ := le_abs_self _
      _ = _ := by
          rw [show s - t = s * t * (tau r' z - tau r z) / (c * U) by grind, abs_div, abs_mul, abs_mul, abs_of_nonneg hs₀, abs_of_nonneg ht₀,
            abs_of_pos hcU]
      _ ≤ 16 * U * (16 * U) * (|(z.2 : ℝ)| / n) / (1 * U) := by
          gcongr
      _ = _ := by field_simp; ring
  · -- step: every counted cell contains a point of `S`
    intro i₁ hi₁
    obtain ⟨hi₁, u, r, h₁, h₂, h₃, h₄, h₅⟩ := mem_filter.1 hi₁
    have e₁ := add_one_div_le hn (mem_range.1 hi₁)
    push_cast at e₁
    have f₁ : (0 : ℝ) ≤ i₁ / n := by positivity
    refine ⟨u, ⟨r, h₃, h₄, by nlinarith, by nlinarith, h₅⟩, ?_, ?_⟩
    · grind
    grind

open scoped Classical in
/-- For fixed `u`-cell and column, the cells in `v` meeting `v τ_r(z) + z₂/u = c V` where
`τ_r(z) ≥ 1/16` number at most `48 |z₂| + 2`, when `U V ≥ 1`: there
`v = (c V - z₂/u)/τ_r(z)`. -/
theorem card_vFace_fiber_le {U V } (hU : 0 < U) (hV : 0 < V) (hUV : 1 ≤ U * V) {n }
    (hn : 1 ≤ n) (z) (c) (i₁ i₃) :
    ((range n).filter fun i₂ => ∃ u v r, InCube U V n (i₁, i₂, i₃) u v r ∧
        1 / 16 ≤ tau r z ∧ v * tau r z + z.2 / u = c * V).card ≤
      48 * |(z.2 : ℝ)| + 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have f₁ : (0 : ℝ) ≤ i₁ / n := by positivity
  set S : Set ℝ := {v | ∃ u r : ℝ, (1 + (i₁ : ℝ) / n) * U ≤ u ∧
    u < (1 + ((i₁ : ℝ) + 1) / n) * U ∧ (i₃ : ℝ) / n ≤ r ∧ r < ((i₃ : ℝ) + 1) / n ∧
    1 / 16 ≤ tau r z ∧ 0 ≤ v ∧ v ≤ 2 * V ∧ v * tau r z + z.2 / u = c * V}
  refine le_trans (card_cells_le (S := S) (α := V) 
    (δ := 48 * V * |(z.2 : ℝ)| / n) (div_pos hV hn') (by positivity) ?_ ?_) (le_of_eq ?_)
  rotate_left 2
  · field_simp
  · -- step: `(v - v') τ_r = z₂/u' - z₂/u + v' (τ_{r'} - τ_r)`
    rintro s ⟨u, r, hu₁, hu₂, hr₁, hr₂, hτ, hs₀, hs₁, hs⟩
      t ⟨u', r', hu₁', hu₂', hr₁', hr₂', hτ', ht₀, ht₁, ht⟩
    have hu : U ≤ u := by nlinarith
    have hu' : U ≤ u' := by nlinarith
    have hu0 : 0 < u := by linarith
    have hu0' : 0 < u' := by linarith
    have h₁ : |z.2 / u' - z.2 / u| ≤ |(z.2 : ℝ)| / n * V := by
      rw [show (z.2 : ℝ) / u' - z.2 / u = z.2 * (u - u') / (u * u') by field_simp, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < u * u')]
      calc _ ≤ |(z.2 : ℝ)| * (U / n) / (U * U) := by
            gcongr
            grind
        _ = |(z.2 : ℝ)| / n * (1 / U) := by field_simp
        _ ≤ |(z.2 : ℝ)| / n * V := by
            gcongr
            rw [div_le_iff₀ hU]
            linarith
    have h₂ : |t * (tau r' z - tau r z)| ≤ 2 * V * (|(z.2 : ℝ)| / n) := by
      rw [abs_mul, abs_of_nonneg ht₀]
      exact mul_le_mul ht₁ (abs_tau_sub_le_of_mem_cell hr₁' hr₂' hr₁ hr₂ z) (abs_nonneg _)
        (by positivity)
    have h₃ : |s - t| ≤ 16 * |(s - t) * tau r z| := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < tau r z)]
      nlinarith [abs_nonneg (s - t)]
    grind
  · -- step: every counted cell contains a point of `S`
    intro i₂ hi₂
    obtain ⟨hi₂, u, v, r, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hτ, hv⟩ := mem_filter.1 hi₂
    have e₂ := add_one_div_le hn (show i₂ < 1 * n by grind)
    push_cast at e₂
    have f₂ : (0 : ℝ) ≤ i₂ / n := by positivity
    refine ⟨v, ⟨u, r, h₁, h₂, h₅, h₆, hτ, by nlinarith, by nlinarith, hv⟩, ?_, ?_⟩
    · grind
    grind

/-! ### Counting the breakpoints -/

open scoped Classical in
/-- For a fixed offset `e ≠ 0`, the columns containing a point where `τ_s(z) ≥ 1/16` and
`m ρ(s) - round(m ρ(s)) = e` number at most `256 |m| + 1`: the point is determined by the
integer `round(m ρ(s))`, which varies by at most `256 |m|` over `[0, 1]`. -/
theorem card_breakpoint_fiber_offset_le {z : ℤ × ℤ} (hz : Int.gcd z.1 z.2 = 1) {n : ℕ}
    (hn : 1 ≤ n) (m : ℤ) {e : ℝ} (he : e ≠ 0) :
    (((range n).filter fun i₃ : ℕ => ∃ s : ℝ, (i₃ : ℝ) / n ≤ s ∧ s < ((i₃ : ℝ) + 1) / n ∧
        1 / 16 ≤ tau s z ∧ m * (tau s (complement z) / tau s z) -
          round (m * (tau s (complement z) / tau s z)) = e).card : ℝ) ≤
      256 * |(m : ℝ)| + 1 := by
  generalize hF : ((range n).filter fun i₃ : ℕ => ∃ s : ℝ, (i₃ : ℝ) / n ≤ s ∧
    s < ((i₃ : ℝ) + 1) / n ∧ 1 / 16 ≤ tau s z ∧ m * (tau s (complement z) / tau s z) -
      round (m * (tau s (complement z) / tau s z)) = e) = F
  -- step: choose a point in every counted column
  have hF' : ∀ i : ℕ, ∃ s : ℝ, i ∈ F → (i < n ∧ (i : ℝ) / n ≤ s ∧ s < ((i : ℝ) + 1) / n ∧
      1 / 16 ≤ tau s z ∧ m * (tau s (complement z) / tau s z) -
        round (m * (tau s (complement z) / tau s z)) = e) := fun i => by
    by_cases hi : i ∈ F
    · grind
    grind
  choose s hs using hF'
  rcases F.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp only [card_empty, Nat.cast_zero]
    positivity
  have hm : (m : ℝ) ≠ 0 := by
    rintro hm
    have h := (hs i₀ hi₀).2.2.2.2
    rw [hm, zero_mul, round_zero, Int.cast_zero, sub_zero] at h
    exact he h.symm
  -- step: the integer `round(m ρ(s))` determines the column
  rw [← card_image_of_injOn (by
      intro i hi i' hi' hii'
      obtain ⟨-, h₁, h₂, h₃, h₄⟩ := hs i hi
      obtain ⟨-, h₁', h₂', h₃', h₄'⟩ := hs i' hi'
      have hcast : ((round (m * (tau (s i) (complement z) / tau (s i) z))) : ℝ) =
          ((round (m * (tau (s i') (complement z) / tau (s i') z))) : ℝ) := by
        exact_mod_cast hii'
      have hρ : (m : ℝ) * (tau (s i) (complement z) / tau (s i) z) =
          m * (tau (s i') (complement z) / tau (s i') z) := by linarith
      have hss := show (s i) = (s i') by grind [tauRatio_sub]
      grind [eq_of_mem_cell])]
  refine card_le_of_sub_le (by positivity) ?_
  simp only [mem_image]
  rintro _ ⟨i, hi, rfl⟩ _ ⟨i', hi', rfl⟩
  obtain ⟨hin, h₁, h₂, h₃, h₄⟩ := hs i hi
  obtain ⟨hin', h₁', h₂', h₃', h₄'⟩ := hs i' hi'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- step: `s, s' ∈ [0, 1]`, so `|m ρ(s) - m ρ(s')| ≤ 256 |m|`
  have e₁ := add_one_div_le hn (show i < 1 * n by omega)
  have e₁' := add_one_div_le hn (show i' < 1 * n by omega)
  have f₁ : (0 : ℝ) ≤ i / n := by positivity
  have f₁' : (0 : ℝ) ≤ i' / n := by positivity
  have hss : |s i - s i'| ≤ 1 := by rw [abs_le]; grind
  have hρ := show |tau (s i) (complement z) / tau (s i) z - tau (s i') (complement z) / tau (s i') z| ≤ 256 * |(s i) - (s i')| by
      have hr0 : 0 < tau (s i) z := by linarith
      have hs0 : 0 < tau (s i') z := by linarith
      rw [tauRatio_sub hz hr0.ne' hs0.ne', abs_div, abs_of_pos (mul_pos hr0 hs0),
        div_le_iff₀ (mul_pos hr0 hs0)]
      have h : 1 / 256 ≤ tau (s i) z * tau (s i') z := by nlinarith
      nlinarith [abs_nonneg ((s i) - (s i'))]
  rw [show (round (m * (tau (s i) (complement z) / tau (s i) z)) - round (m * (tau (s i') (complement z) / tau (s i') z)) : ℤ) = m * (tau (s i) (complement z) / tau (s i) z - tau (s i') (complement z) / tau (s i') z) by
      push_cast
      linarith]
  calc _
      ≤ |(m : ℝ)| * |tau (s i) (complement z) / tau (s i) z -
          tau (s i') (complement z) / tau (s i') z| := by
        rw [← abs_mul]
        exact le_abs_self _
    _ ≤ |(m : ℝ)| * (256 * 1) := by
        gcongr
        grind
    _ = 256 * |(m : ℝ)| := by ring

section
variable {J : ℕ} {p : Lists K J} {Λ : ℝ}

/-! ### The size of the atoms -/

/-! ### One visit -/

/-- An omission product of labels at most `Λ ≥ 1` is at most `Λ^{K(J+1)}`. -/
theorem omitProd_le (hΛ : 1 ≤ Λ)
    (hp : ∀ i h, p i h ≤ Λ) (o) :
    omitProd p o ≤ Λ ^ (K * (J + 1)) := by
  unfold omitProd
  push_cast
  calc _ ≤ ∏ _i : Fin K, Λ ^ (J + 1) := by
        refine prod_le_prod₀ (fun i _ => prod_nonneg fun h _ => Nat.cast_nonneg _) fun i _ => ?_
        calc _ ≤ _ :=
              prod_le_prod₀ (fun h _ => Nat.cast_nonneg _) fun h _ => hp i h
          _ = _ := by
              simp
          _ ≤ Λ ^ (J + 1) := pow_le_pow_right₀ hΛ (Nat.le_succ J)
    _ = _ := by
        rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm]

/-- The product of labels at most `Λ` is at most `Λ^{K(J+1)}`. -/
theorem listProd_le_pow (hp : ∀ i h, p i h ≤ Λ) :
    listProd p ≤ Λ ^ (K * (J + 1)) := by
  unfold listProd
  push_cast
  calc _ ≤ _ :=
        prod_le_prod₀ (fun i _ => prod_nonneg fun h _ => Nat.cast_nonneg _) fun i _ =>
          prod_le_prod₀ (fun h _ => Nat.cast_nonneg _) fun h _ => hp i h
    _ = _ := by
        simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm]

end

section
variable {x : ℝ} {d : Data K}

section
variable {Λ : ℝ} (hΛ : 1 ≤ Λ)
include hΛ

/-- A product over the groups of factors each `1` or a band prime is at most `Λ^K`, when the
band primes are at most `Λ ≥ 1`. -/
theorem prod_le_pow_of_forall
    (hband : ∀ i, ∀ q ∈ band x (d.a i), q ≤ Λ) {T : Fin K → ℕ}
    (hT : ∀ i, T i = 1 ∨ T i ∈ band x (d.a i)) : ∏ i, T i ≤ Λ ^ K := by
  push_cast
  calc ∏ i, (T i : ℝ) ≤ ∏ _i : Fin K, Λ := by
        refine prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => ?_
        rcases hT i with h | h
        · rw [h, Nat.cast_one]
          exact hΛ
        grind
    _ = Λ ^ K := by simp

/-- The number of choices from sets each `{1}` or a band is at most `Λ^K`, when the bands
have at most `Λ ≥ 1` primes. -/
theorem card_piFinset_le
    (hcard : ∀ i, (band x (d.a i)).card ≤ Λ) (t)
    (ht : ∀ i, t i = {1} ∨ t i = band x (d.a i)) :
    (Fintype.piFinset t).card ≤ Λ ^ K := by
  rw [Fintype.card_piFinset, Nat.cast_prod]
  calc ∏ i, ((t i).card : ℝ) ≤ ∏ _i : Fin K, Λ := by
        refine prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => ?_
        rcases ht i with h | h
        · rw [h, card_singleton, Nat.cast_one]
          exact hΛ
        grind
    _ = Λ ^ K := by simp

end

/-- The selections are `1` or a band prime in each group. -/
theorem eq_one_or_mem_band_of_mem_selections {I }
    {i } {Z } (hZ : Z ∈ selections x d I i) (j) :
    Z j = 1 ∨ Z j ∈ band x (d.a j) := by
  have h := Fintype.mem_piFinset.1 hZ j
  grind

/-! ### The total -/

open scoped Classical in
/-- **One visit, in size.** With the hypotheses of `sum_goodAtoms_le` and
`|z₂| ≤ 2560 N S²`, `N ≥ 1`, a visit makes at most `10⁷ N S⁹ n²` cubes bad,
`S = Λ^{K(J+2)}`. -/
theorem card_filter_visitBad_le_pow {Y U V } (hU : 0 < U) (hV : 0 < V)
    (hUV : 1 ≤ U * V) {J } {p : Lists K J} {Λ } (hΛ : 2 ≤ Λ) (hp : ∀ i h, (p i h : ℝ) ≤ Λ)
    (hband : ∀ i, ∀ q ∈ band x (d.a i), q ≤ Λ)
    (hcard : ∀ i, (band x (d.a i)).card ≤ Λ) (hJ : J + 1 ≤ Λ) (hY₁ : 1 ≤ Y)
    (hY : Y ≤ Λ ^ (K * (J + 1))) {n } (hn : 1 ≤ n) {z } {N } (hN : 1 ≤ N)
    (hz : |(z.2 : ℝ)| ≤ 2560 * N * (Λ ^ (K * (J + 2))) ^ 2) :
    ((range (15 * n) ×ˢ range n ×ˢ range n).filter (VisitBad x d Y U V p n z)).card ≤
      n ^ 2 * (10 ^ 7 * N * (Λ ^ (K * (J + 2))) ^ 9) := by
  have hS₁ : 1 ≤ Λ ^ (K * (J + 2)) := one_le_pow₀ (by linarith)
  have h29 : (Λ ^ (K * (J + 2))) ^ 2 ≤ (Λ ^ (K * (J + 2))) ^ 9 :=
    pow_le_pow_right₀ hS₁ (by norm_num)
  have hS9 : 1 ≤ (Λ ^ (K * (J + 2))) ^ 9 := one_le_pow₀ hS₁
  have hsum := show ∑ a ∈ goodAtoms x d Y p, 2 * (256 * |(a.1 : ℝ)| + 1) ≤ 1542 * (Λ ^ (K * (J + 2))) ^ 9 by
      have hΛ₁ : 1 ≤ Λ := by linarith
      have hS2 : 1 ≤ (Λ ^ (K * (J + 2))) ^ 2 := one_le_pow₀ (one_le_pow₀ hΛ₁)
      calc _
          ≤ ∑ _a ∈ goodAtoms x d Y p, 514 * (Λ ^ (K * (J + 2))) ^ 2 := by
            refine sum_le_sum fun a ha => ?_
            have := show |(a.1 : ℝ)| ≤ (Λ ^ (K * (J + 2))) ^ 2 by
                classical
                have hMS : Λ ^ (K * (J + 1)) * Λ ^ K = Λ ^ (K * (J + 2)) := by
                  rw [← pow_add, show K * (J + 1) + K = K * (J + 2) by ring]
                have hK₁ : 1 ≤ Λ ^ K := one_le_pow₀ hΛ₁
                have hMle : Λ ^ (K * (J + 1)) ≤ Λ ^ (K * (J + 2)) := by nlinarith
                rcases mem_union.1 ha with ha | ha
                · -- step: test (i), `m = l D` with `l ≤ Y^{1/5} ≤ Y` and `D ≤ Λ^{K(J+1)}`
                  obtain ⟨⟨o, l⟩, hl, rfl⟩ := mem_image.1 ha
                  have hl' : l ≤ Y := by
                    have := Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 hl).2)
                    calc (l : ℝ) ≤ ⌊Y ^ (1 / 5 : ℝ)⌋₊ := by exact_mod_cast this
                      _ ≤ _ := Nat.floor_le (by positivity)
                      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY₁ (by norm_num)
                      _ = Y := Real.rpow_one Y
                  push_cast
                  rw [abs_of_nonneg (by positivity), sq]
                  nlinarith [omitProd_le hΛ₁ hp o]
                · -- step: test (ii), `m = (D Z - D' Z') ∏ T` with `D Z, D' Z' ≤ S` and `∏ T ≤ Λ^K`
                  obtain ⟨⟨I, i⟩, -, ha⟩ := mem_biUnion.1 ha
                  obtain ⟨T, hT, ha⟩ := mem_biUnion.1 ha
                  obtain ⟨⟨⟨o, o'⟩, ⟨Z, Z'⟩⟩, hb, rfl⟩ := mem_image.1 ha
                  simp only [mem_product] at hb
                  have hA : (omitProd p o * ∏ j, Z j : ℕ) ≤ Λ ^ (K * (J + 2)) := by
                    rw [Nat.cast_mul, ← hMS]
                    exact mul_le_mul (omitProd_le hΛ₁ hp o) (prod_le_pow_of_forall hΛ₁ hband (eq_one_or_mem_band_of_mem_selections hb.2.1)) (Nat.cast_nonneg _) (by positivity)
                  have hB : (omitProd p o' * ∏ j, Z' j : ℕ) ≤ Λ ^ (K * (J + 2)) := by
                    rw [Nat.cast_mul, ← hMS]
                    exact mul_le_mul (omitProd_le hΛ₁ hp o') (prod_le_pow_of_forall hΛ₁ hband (eq_one_or_mem_band_of_mem_selections hb.2.2)) (Nat.cast_nonneg _) (by positivity)
                  simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast]
                  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (∏ j, T j)), sq]
                  exact mul_le_mul (by
                      rw [abs_le]
                      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (omitProd p o * ∏ j, Z j),
                        Nat.cast_nonneg (α := ℝ) (omitProd p o' * ∏ j, Z' j)]) ((prod_le_pow_of_forall hΛ₁ hband (by
                            intro j
                            have h := Fintype.mem_piFinset.1 hT j
                            grind)).trans (by nlinarith)) (Nat.cast_nonneg _) (by positivity)
            linarith
        _ = (goodAtoms x d Y p).card * (514 * (Λ ^ (K * (J + 2))) ^ 2) := by
            simp
        _ ≤ _ :=
            mul_le_mul_of_nonneg_right (show ((goodAtoms x d Y p).card : ℝ) ≤ 3 * (Λ ^ (K * (J + 2))) ^ 7 by
                classical
                have hΛ₁ : 1 ≤ Λ := by linarith
                have hMS : Λ ^ (K * (J + 1)) * Λ ^ K = Λ ^ (K * (J + 2)) := by
                  rw [← pow_add, show K * (J + 1) + K = K * (J + 2) by ring]
                have hM₁ : 1 ≤ Λ ^ (K * (J + 1)) := one_le_pow₀ hΛ₁
                have hK₁ : 1 ≤ Λ ^ K := one_le_pow₀ hΛ₁
                have hMle : Λ ^ (K * (J + 1)) ≤ Λ ^ (K * (J + 2)) := by nlinarith
                have hKle : Λ ^ K ≤ Λ ^ (K * (J + 2)) := by nlinarith
                have hS₁ : 1 ≤ Λ ^ (K * (J + 2)) := hM₁.trans hMle
                have hJK : ((J : ℝ) + 1) ^ K ≤ Λ ^ K := by gcongr
                -- step: the atoms of test (i) number at most `2 S²`
                have hfirst : (((univ ×ˢ range (⌊Y ^ (1 / 5 : ℝ)⌋₊ + 1) :
                    Finset ((Fin K → Fin (J + 1)) × ℕ))).card : ℝ) ≤ 2 * (Λ ^ (K * (J + 2))) ^ 2 := by
                  rw [card_product, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
                    card_range]
                  push_cast
                  have h₂ : (⌊Y ^ (1 / 5 : ℝ)⌋₊ : ℝ) + 1 ≤ 2 * Λ ^ (K * (J + 2)) := by
                    have : (⌊Y ^ (1 / 5 : ℝ)⌋₊ : ℝ) ≤ Y :=
                      (Nat.floor_le (by positivity)).trans ((Real.rpow_le_rpow_of_exponent_le hY₁
                        (by norm_num : (1 / 5 : ℝ) ≤ 1)).trans (Real.rpow_one Y).le)
                    linarith
                  calc _
                      ≤ _ :=
                        mul_le_mul (hJK.trans hKle) h₂ (by positivity) (by positivity)
                    _ = 2 * (Λ ^ (K * (J + 2))) ^ 2 := by ring
                -- step: the atoms of test (ii) at one `(I, i)` number at most `(Λ^K)⁵`
                have hpairs : ((univ : Finset (Finset (Fin K) × Fin K)).card : ℝ) ≤ (Λ ^ K) ^ 2 := by
                  rw [card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
                  push_cast
                  have h₂ : 2 ^ K ≤ Λ ^ K := by gcongr
                  calc _ ≤ _ :=
                        mul_le_mul h₂ ((show (K : ℝ) ≤ 2 ^ K by exact_mod_cast Nat.lt_two_pow_self.le).trans h₂) (Nat.cast_nonneg _) (by positivity)
                    _ = (Λ ^ K) ^ 2 := by ring
                have h27 : (Λ ^ (K * (J + 2))) ^ 2 ≤ (Λ ^ (K * (J + 2))) ^ 7 :=
                  pow_le_pow_right₀ hS₁ (by norm_num)
                unfold goodAtoms
                refine (Nat.cast_le.2 (card_union_le _ _)).trans ?_
                rw [Nat.cast_add]
                refine le_trans (b := 2 * (Λ ^ (K * (J + 2))) ^ 2 + (Λ ^ (K * (J + 2))) ^ 7)
                  (add_le_add ((Nat.cast_le.2 card_image_le).trans hfirst)
                    ((Nat.cast_le.2 card_biUnion_le).trans ?_)) (by linarith)
                rw [Nat.cast_sum]
                refine (sum_le_sum fun Ii _ => (show ∀ Ii : Finset (Fin K) × Fin K, (((freshDraws x d Ii.1).biUnion fun T => ((univ ×ˢ univ) ×ˢ selections x d Ii.1 Ii.2 ×ˢ selections x d Ii.1 Ii.2).image fun b : ((Fin K → Fin (J + 1)) × (Fin K → Fin (J + 1))) × (Fin K → ℕ) × (Fin K → ℕ) => ((((omitProd p b.1.1 * ∏ j, b.2.1 j : ℕ) : ℤ) - ((omitProd p b.1.2 * ∏ j, b.2.2 j : ℕ) : ℤ)) * ((∏ j, T j : ℕ) : ℤ), 100 * Real.exp (-Real.log x ^ d.a Ii.2))).card : ℝ) ≤ (Λ ^ K) ^ 5 by
                    intro Ii
                    have hsel : ((selections x d Ii.1 Ii.2).card : ℝ) ≤ Λ ^ K :=
                      card_piFinset_le hΛ₁ hcard _ fun j => by
                        grind
                    have hfresh : ((freshDraws x d Ii.1).card : ℝ) ≤ Λ ^ K :=
                      card_piFinset_le hΛ₁ hcard _ fun j => by
                        grind
                    refine (Nat.cast_le.2 card_biUnion_le).trans ?_
                    push_cast
                    calc ∑ T ∈ freshDraws x d Ii.1, ((((univ ×ˢ univ) ×ˢ selections x d Ii.1 Ii.2 ×ˢ
                          selections x d Ii.1 Ii.2).image _).card : ℝ)
                        ≤ ∑ _T ∈ freshDraws x d Ii.1, (Λ ^ K) ^ 4 := by
                          refine sum_le_sum fun T _ => (Nat.cast_le.2 card_image_le).trans ?_
                          rw [card_product, card_product, card_product, card_univ, Fintype.card_fun,
                            Fintype.card_fin, Fintype.card_fin]
                          push_cast
                          calc ((J : ℝ) + 1) ^ K * ((J : ℝ) + 1) ^ K *
                                ((selections x d Ii.1 Ii.2).card * (selections x d Ii.1 Ii.2).card)
                              ≤ Λ ^ K * Λ ^ K * (Λ ^ K * Λ ^ K) := by gcongr
                            _ = (Λ ^ K) ^ 4 := by ring
                      _ ≤ Λ ^ K * (Λ ^ K) ^ 4 := by
                          rw [sum_const, nsmul_eq_mul]
                          gcongr
                      _ = (Λ ^ K) ^ 5 := by ring) Ii).trans ?_
                rw [sum_const, nsmul_eq_mul]
                exact (show ((univ : Finset (Finset (Fin K) × Fin K)).card : ℝ) * (Λ ^ K) ^ 5 ≤ (Λ ^ K) ^ 2 * (Λ ^ K) ^ 5 by gcongr).trans (by
                    rw [← pow_add]
                    gcongr)) (by positivity)
        _ = 1542 * (Λ ^ (K * (J + 2))) ^ 9 := by ring
  refine (show (((range (15 * n) ×ˢ range n ×ˢ range n).filter (VisitBad x d Y U V p n z)).card : ℝ) ≤ (n : ℝ) ^ 2 * (2 * (256 * |(z.2 : ℝ)| + 2) + 30 * (48 * |(z.2 : ℝ)| + 2) + 15 * ∑ a ∈ goodAtoms x d Y p, 2 * (256 * |(a.1 : ℝ)| + 1)) by
      set A := range (15 * n) ×ˢ range n ×ˢ range n
      have hsum : 0 ≤ ∑ a ∈ goodAtoms x d Y p, 2 * (256 * |(a.1 : ℝ)| + 1) :=
        by positivity
      by_cases hz : Int.gcd z.1 z.2 = 1
      swap
      · have : A.filter (VisitBad x d Y U V p n z) = ∅ :=
          filter_eq_empty_iff.2 fun i _ h => hz h.1
        rw [this, card_empty, Nat.cast_zero]
        positivity
      have hcard := (Nat.cast_le (α := ℝ)).2 ((card_le_card (show A.filter (VisitBad x d Y U V p n z) ⊆ A.filter (UFace U n z) ∪ A.filter (VFace U V n z) ∪ A.filter (Breakpoint x d Y p n z) by
          intro i hi
          obtain ⟨hi, -, h | h | h⟩ := mem_filter.1 hi
          · grind
          · grind
          grind)).trans
        ((card_union_le _ _).trans (add_le_add (card_union_le _ _) le_rfl)))
      push_cast at hcard
      have h₁ : (A.filter (UFace U n z)).card ≤ n * n * (2 * (256 * |(z.2 : ℝ)| + 2)) := by
        refine card_filter_prod_le₁ fun i₂ i₃ => ?_
        have e₁ := card_uFace_fiber_le hU hn z le_rfl i₃
        have e₂ := card_uFace_fiber_le hU hn z (by norm_num : (1 : ℝ) ≤ 16) i₃
        have hc := (Nat.cast_le (α := ℝ)).2 ((card_le_card (show ((range (15 * n)).filter fun i₁ => UFace U n z (i₁, i₂, i₃)) ⊆ ((range (15 * n)).filter fun i₁ => ∃ u r : ℝ, (1 + i₁ / n) * U ≤ u ∧ u < (1 + (i₁ + 1) / n) * U ∧ i₃ / n ≤ r ∧ r < (i₃ + 1) / n ∧ u * tau r z = 1 * U) ∪ (range (15 * n)).filter fun i₁ => ∃ u r : ℝ, (1 + i₁ / n) * U ≤ u ∧ u < (1 + (i₁ + 1) / n) * U ∧ i₃ / n ≤ r ∧ r < (i₃ + 1) / n ∧ u * tau r z = 16 * U by
            intro i₁ hi₁
            obtain ⟨hi₁, u, r, h₁, h₂, h₃, h₄, h₅ | h₅⟩ := mem_filter.1 hi₁
            · grind
            grind)).trans (card_union_le _ _))
        grind
      have h₂ : (A.filter (VFace U V n z)).card ≤
          (15 * n : ℕ) * n * (2 * (48 * |(z.2 : ℝ)| + 2)) := by
        refine card_filter_prod_le₂ fun i₁ i₃ => ?_
        have e₁ := card_vFace_fiber_le hU hV hUV hn z 1 i₁ i₃
        have e₂ := card_vFace_fiber_le hU hV hUV hn z 2 i₁ i₃
        have hc := (Nat.cast_le (α := ℝ)).2 ((card_le_card (show ((range n).filter fun i₂ => VFace U V n z (i₁, i₂, i₃)) ⊆ ((range n).filter fun i₂ => ∃ u v r : ℝ, InCube U V n (i₁, i₂, i₃) u v r ∧ 1 / 16 ≤ tau r z ∧ v * tau r z + z.2 / u = 1 * V) ∪ (range n).filter fun i₂ => ∃ u v r : ℝ, InCube U V n (i₁, i₂, i₃) u v r ∧ 1 / 16 ≤ tau r z ∧ v * tau r z + z.2 / u = 2 * V by
            intro i₂ hi₂
            obtain ⟨hi₂, u, v, r, h₁, h₂, h₃ | h₃⟩ := mem_filter.1 hi₂
            · grind
            grind)).trans (card_union_le _ _))
        grind
      have h₃ : (A.filter (Breakpoint x d Y p n z)).card ≤
          (15 * n : ℕ) * n * ∑ a ∈ goodAtoms x d Y p, 2 * (256 * |(a.1 : ℝ)| + 1) := by
        refine card_filter_prod_le₃ fun i₁ i₂ => ?_
        have hc := (Nat.cast_le (α := ℝ)).2 ((card_le_card (show ((range n).filter fun i₃ => Breakpoint x d Y p n z (i₁, i₂, i₃)) ⊆ (goodAtoms x d Y p).biUnion fun a => (range n).filter fun i₃ => ∃ s : ℝ, i₃ / n ≤ s ∧ s < (i₃ + 1) / n ∧ 1 / 16 ≤ tau s z ∧ circleDist (a.1 * (tau s (complement z) / tau s z)) = a.2 by
            intro i₃ hi₃
            obtain ⟨hi₃, a, ha, s, hs⟩ := mem_filter.1 hi₃
            grind)).trans card_biUnion_le)
        push_cast at hc
        exact hc.trans (sum_le_sum fun a ha =>
          by
              have hθ := (show 0 < a.2 by
                  rcases mem_union.1 ha with ha | ha
                  · obtain ⟨b, -, rfl⟩ := mem_image.1 ha
                    positivity
                  · obtain ⟨Ii, -, ha⟩ := mem_biUnion.1 ha
                    obtain ⟨T, -, ha⟩ := mem_biUnion.1 ha
                    obtain ⟨b, -, rfl⟩ := mem_image.1 ha
                    positivity)
              have h₁ := card_breakpoint_fiber_offset_le hz hn a.1 hθ.ne'
              have h₂ := card_breakpoint_fiber_offset_le hz hn a.1 (neg_ne_zero.2 hθ.ne')
              have hcast := (Nat.cast_le (α := ℝ)).2 ((card_le_card (show ((range n).filter fun i₃ : ℕ => ∃ s : ℝ, (i₃ : ℝ) / n ≤ s ∧ s < ((i₃ : ℝ) + 1) / n ∧ 1 / 16 ≤ tau s z ∧ circleDist (a.1 * (tau s (complement z) / tau s z)) = a.2) ⊆ ((range n).filter fun i₃ : ℕ => ∃ s : ℝ, (i₃ : ℝ) / n ≤ s ∧ s < ((i₃ : ℝ) + 1) / n ∧ 1 / 16 ≤ tau s z ∧ a.1 * (tau s (complement z) / tau s z) - round (a.1 * (tau s (complement z) / tau s z)) = a.2) ∪ (range n).filter fun i₃ : ℕ => ∃ s : ℝ, (i₃ : ℝ) / n ≤ s ∧ s < ((i₃ : ℝ) + 1) / n ∧ 1 / 16 ≤ tau s z ∧ a.1 * (tau s (complement z) / tau s z) - round (a.1 * (tau s (complement z) / tau s z)) = -a.2 by
                  intro i hi
                  obtain ⟨hi, s, h₁, h₂, h₃, h₄⟩ := mem_filter.1 hi
                  unfold circleDist at h₄
                  grind)).trans (card_union_le _ _))
              grind)
      grind).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith

end

/-- Eventually `(N + 1) 10⁷ N exp(2 L^{1/5})^{9K(J+2)} ≤ exp(L^{1/2})`, `N = 2R`: with
`t = L^{1/100}`, `N + 1 ≤ t^{50} + 3`, `J ≤ t` and `L^{1/5} = t^{20}`. -/
theorem eventually_visits_le (K) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ((2 * momentPower x : ℕ) + 1) * (10 ^ 7 * (2 * momentPower x : ℕ) *
          (Real.exp (2 * Real.log x ^ (1 / 5 : ℝ)) ^ (K * (padCount x + 2))) ^ 9) ≤
        Real.exp (Real.log x ^ (1 / 2 : ℝ)) := by
  filter_upwards [((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp
        Real.tendsto_log_atTop).eventually_ge_atTop (108 * K + 10 ^ 10),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hL
  set t := Real.log x ^ (1 / 100 : ℝ) with ht_def
  have hx' : 108 * K + 10 ^ 10 ≤ t := hx
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have ht₁ : 1 ≤ t := by linarith
  -- step: the powers of `L` as powers of `t`
  have hpow : ∀ k : ℕ, Real.log x ^ ((k : ℝ) / 100) = t ^ k := fun k => by
    rw [ht_def, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1
    ring
  have hR : momentPower x < Real.log x ^ (1 / 2 : ℝ) / 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hN : (2 * momentPower x : ℕ) ≤ t ^ 50 + 2 := by
    grind
  have hJ : padCount x ≤ t := Nat.floor_le (by positivity)
  have ht50 : 1 ≤ t ^ 50 := one_le_pow₀ ht₁
  -- step: the exponential factor is at most `exp(54 K t^{21})`
  rw [show Real.log x ^ (1 / 2 : ℝ) = t ^ 50 by grind]
  calc _
      = ((2 * momentPower x : ℕ) + 1 : ℝ) * (10 ^ 7 * (2 * momentPower x : ℕ)) *
          (Real.exp (2 * Real.log x ^ (1 / 5 : ℝ)) ^ (K * (padCount x + 2))) ^ 9 := by ring
    _ ≤ _ :=
        mul_le_mul (show ((2 * momentPower x : ℕ) + 1 : ℝ) * (10 ^ 7 * (2 * momentPower x : ℕ)) ≤ Real.exp (t ^ 50 / 2) by
            have hfac := Real.pow_div_factorial_le_exp (t ^ 50 / 2) (by positivity) 3
            rw [show (Nat.factorial 3 : ℝ) = 6 by ring] at hfac
            have hbig : 10 ^ 10 ≤ t ^ 50 := (by linarith : 10 ^ 10 ≤ t).trans
              (le_self_pow₀ ht₁ (by norm_num))
            have hy : (t ^ 50) ^ 2 * (4 * 10 ^ 7 * 48) ≤ (t ^ 50) ^ 2 * t ^ 50 :=
              mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
            calc _
                ≤ 2 * t ^ 50 * (10 ^ 7 * (2 * t ^ 50)) :=
                  mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
              _ = 4 * 10 ^ 7 * (t ^ 50) ^ 2 := by ring
              _ ≤ _ := by nlinarith
              _ ≤ _ := hfac) (show (Real.exp (2 * Real.log x ^ (1 / 5 : ℝ)) ^ (K * (padCount x + 2))) ^ 9 ≤ Real.exp (t ^ 50 / 2) by
            rw [← pow_mul, ← Real.exp_nat_mul, show Real.log x ^ (1 / 5 : ℝ) = t ^ 20 by grind]
            refine Real.exp_le_exp.2 ?_
            push_cast
            have h21' : 108 * K * t ^ 21 ≤ t ^ 50 := by
              have := mul_le_mul_of_nonneg_left (show t ^ 21 ≤ t ^ 50 / (108 * K + 1) by
                  rw [le_div_iff₀ (by positivity)]
                  have h29 : 108 * K + 1 ≤ t ^ 29 :=
                    (by linarith : 108 * (K : ℝ) + 1 ≤ t).trans (le_self_pow₀ ht₁ (by norm_num))
                  calc t ^ 21 * (108 * K + 1) ≤ t ^ 21 * t ^ 29 :=
                        mul_le_mul_of_nonneg_left h29 (by positivity)
                    _ = t ^ 50 := by ring) (by positivity : (0 : ℝ) ≤ 108 * K + 1)
              rw [mul_div_cancel₀ _ (by positivity)] at this
              nlinarith
            have hJ2 : padCount x + 2 ≤ 3 * t := by linarith
            calc _
                ≤ K * (3 * t) * 9 * (2 * t ^ 20) := by gcongr
              _ = 54 * K * t ^ 21 := by ring
              _ ≤ t ^ 50 / 2 := by linarith) (by positivity) (by positivity)
    _ = Real.exp (t ^ 50) := by rw [← Real.exp_add]; ring_nf
