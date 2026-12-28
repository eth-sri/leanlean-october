module

public import Erdos408.Graph.Pattern
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The comparison kernels as cell-character sums

Upstream's comparison patterns (`Family.Residual`) have coefficient
`±K_false(D_A, X_A) K_true(D_B, X_B)`, where `A`, `B` are the changed slots of
the big groups in the two blocks, `D_A, D_B` the products of the auxiliary
labels there, `X_A` the product of the target labels in `A` and `X_B` of the
source labels in `B`. Each `selectedKernel` is
`K(D, X) = ∑_{j good, χ} [cell D = j] χ̄(D) · v_j⁻¹ [cell X = j] χ(X)`
(`selectedKernel_eq_sum`), where the good cells are those of mass
`v_j ≥ ξ`. There are at most `ξ⁻¹` of them (`card_goodCells_le`), at most
`Q²` characters (`card_primitiveCharacters_le`), and a cell of log-width
`h ≤ 1` lies in `[U, eU]` (`mem_cell`).
-/

@[expose] public section

namespace Erdos408.Graph

open Erdos821.Blueprint.Graph

open Erdos821.Blueprint.Analytic (cell charValue primitiveCharacters CharacterIndex)

open scoped Classical

variable {G : PrimeGroups} {J m : ℕ}

/-! ### The two blocks -/

/-- The block of a group: upstream's block for big groups, `true` otherwise. -/
def side (block : G.BigGroup → Bool) (g : G.Group)  :=
  if hg : G.big g = true then block ⟨g, hg⟩ else true

section
variable (ν : Pattern G J 1 m) (block : G.BigGroup → Bool)

section
variable (s : Bool)

/-- The changed slots of `ν` in the groups of block `s`. -/
def blockSlots (g)  :=
  if side block g = s then ν.changed g else ∅

/-- The products over big groups of block `s` are slot products over
`blockSlots`. -/
lemma prod_block_eq
    (x : Fin G.count → Fin J → ℕ) :
    ∏ g : G.BigGroup, ∏ i : Fin J, (if block g = s ∧ i ∈ ν.changed g.val then x g i else 1) =
      slotProduct (blockSlots ν block s) x := by
  unfold slotProduct
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun g => G.big g = true), show ∏ g : {g : G.Group // ¬ G.big g = true}, ∏ i ∈ blockSlots ν block s g.val, x g i = 1 by
      refine Finset.prod_eq_one fun g _ => ?_
      have : ν.changed g.val = ∅ := ν.small g.val (by simpa using g.property)
      simp [blockSlots, this], mul_one]
  refine Finset.prod_congr rfl fun g _ => ?_
  have hside : side block g.val = block g := by simp [side, g.property]
  by_cases hb : block g = s
  · simp only [blockSlots, hside, hb, true_and, ite_true]
    simp
  · simp [blockSlots, hside, hb]

/-- Upstream's selected product of the auxiliary labels is the slot product of
their trimmed values. -/
lemma selectedProduct_eq
    (u) :
    selectedProduct ν block s (fun g => u g.val) =
      slotProduct (blockSlots ν block s) (trim ν.changed u) := by
  rw [selectedProduct, ← prod_block_eq]
  refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun i _ => ?_
  by_cases h : block g = s ∧ i ∈ ν.changed g.val
  · rw [ite_eq_left h, ite_eq_left h, trim, ite_eq_left h.2]
  grind

/-- Upstream's selected endpoint is the slot product of the label values. -/
lemma selectedEndpoint_eq
    (a) :
    selectedEndpoint ν block s (G.restrictBig a) =
      slotProduct (blockSlots ν block s) fun h i => vals a h i.castSucc := by
  rw [selectedEndpoint, ← prod_block_eq]
  rfl

end

/-- The block slots are disjoint and cover the changed slots. -/
lemma blockSlots_disjoint_union
    (g) :
    Disjoint (blockSlots ν block false g) (blockSlots ν block true g) ∧
      blockSlots ν block false g ∪ blockSlots ν block true g = ν.changed g := by
  cases h : side block g <;> simp [blockSlots, h]

end

/-! ### Good cells -/

/-- The cells of mass at least `ξ` for the selected product of block `s`. -/
noncomputable def goodCells (ν : Pattern G J 1 m) (block : G.BigGroup → Bool) (s : Bool)
    (h ξ : ℝ) : Finset ℤ :=
  (Finset.univ.image fun u : G.BigAux J => cell h (selectedProduct ν block s u)).filter
    fun j => ξ ≤ selectedCellMass ν block s h j

section
variable (ν : Pattern G J 1 m) (block : G.BigGroup → Bool) (s : Bool)

/-- The selected cell masses are nonnegative. -/
lemma selectedCellMass_nonneg
    (h : ℝ) (j) : 0 ≤ selectedCellMass ν block s h j := by
  refine Finset.sum_nonneg fun u _ => ?_
  split_ifs
  · exact Finset.prod_nonneg fun g _ => Finset.prod_nonneg fun i _ =>
      inv_nonneg.mpr (mul_nonneg (Finset.sum_nonneg fun p _ => by positivity) (by positivity))
  · exact le_rfl

/-- There are at most `ξ⁻¹` good cells. -/
lemma card_goodCells_le
    {h ξ : ℝ} (hξ : 0 < ξ) (hV : ∀ g, G.V g ≠ 0) :
    (goodCells ν block s h ξ).card ≤ ξ⁻¹ := by
  -- the cell masses over the image of the selected product sum to one
  have hle : (goodCells ν block s h ξ).card • ξ ≤ 1 := by
    refine (Finset.card_nsmul_le_sum _ _ _ fun j hj => (Finset.mem_filter.mp hj).2).trans ?_
    rw [← show ∑ j ∈ Finset.univ.image (fun u : G.BigAux J => cell h (selectedProduct ν block s u)), selectedCellMass ν block s h j = 1 by
        rw [← show ∑ u : G.BigAux J, ν.bigAuxMass u = 1 by
            unfold Pattern.bigAuxMass
            calc _ = ∏ g : G.BigGroup, ∑ y : Fin J → G.Prime g.val, ∏ i, G.mu g.val (y i) := by
                  convert (Fintype.prod_sum fun (g : G.BigGroup) (y : Fin J → G.Prime g.val) =>
                    ∏ i, G.mu g.val (y i)).symm
              _ = 1 := by
                  refine Finset.prod_eq_one fun g _ => ?_
                  rw [← Fintype.prod_sum (fun i y => G.mu g.val y)]
                  refine Finset.prod_eq_one fun i _ => ?_
                  rw [show ∑ y : G.Prime g.val, G.mu g.val y = ∑ p ∈ G.primes g.val, (G.V g.val * p)⁻¹ from Finset.sum_coe_sort (G.primes g.val) fun p => (G.V g.val * p)⁻¹]
                  simp_rw [mul_inv]
                  rw [← Finset.mul_sum]
                  exact inv_mul_cancel₀ (hV g.val)]
        unfold selectedCellMass
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem _ (Finset.mem_univ u))]]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun j _ _ => selectedCellMass_nonneg ν block s h j
  rw [nsmul_eq_mul] at hle
  rwa [← one_div, le_div_iff₀ hξ]

end

/-! ### The cell-character expansion -/

/-- The auxiliary factor of a kernel term: `[D > 0, cell D = j] χ̄(D)`. -/
noncomputable def cellTest (h : ℝ) {Q : ℕ} (j : ℤ) (χ : CharacterIndex Q) (n : ℕ) : ℂ :=
  if 0 < n ∧ cell h n = j then star (charValue χ n) else 0

/-- The mark factor of a kernel term: `[cell X = j] χ(X)`. -/
noncomputable def cellMark (h : ℝ) {Q : ℕ} (j : ℤ) (χ : CharacterIndex Q) (n : ℕ) : ℂ :=
  if cell h n = j then charValue χ n else 0

/-- For `D > 0`, the selected kernel is the sum over good cells `j` and
characters `χ` of `v_j⁻¹ [cell D = j] χ̄(D) [cell X = j] χ(X)`. -/
lemma selectedKernel_eq_sum (ν : Pattern G J 1 m) (block : G.BigGroup → Bool) (s)
    (Q) {h ξ : ℝ} (hξ : 0 < ξ) {D } (hD : 0 < D) (X) :
    selectedKernel ν block s Q h ξ D X =
      ∑ j ∈ goodCells ν block s h ξ, ∑ χ ∈ primitiveCharacters Q,
        ((selectedCellMass ν block s h j)⁻¹ : ℂ) * (cellTest h j χ D * cellMark h j χ X) := by
  unfold selectedKernel
  dsimp only
  by_cases hc : cell h D = cell h X ∧ ξ ≤ selectedCellMass ν block s h (cell h X)
  · rw [ite_eq_left hc, Finset.sum_eq_single_of_mem _ (show cell h X ∈ goodCells ν block s h ξ from Finset.mem_filter.mpr
          ⟨by
              have hj := (hξ.trans_le hc.2)
              by_contra hc
              refine hj.ne' (Finset.sum_eq_zero fun u _ => ite_eq_right fun hu => hc ?_)
              grind, hc.2⟩) fun j _ hj =>
      Finset.sum_eq_zero fun χ _ => by simp [cellMark, Ne.symm hj], Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    simp [cellTest, cellMark, hD, hc.1]
  · rw [ite_eq_right hc]
    refine (Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun χ _ => ?_).symm
    unfold cellTest cellMark
    by_cases h₁ : cell h X = j
    · have h₂ : ¬ cell h D = j := fun h₂ =>
        hc ⟨h₂.trans h₁.symm, h₁ ▸ (Finset.mem_filter.mp hj).2⟩
      grind
    grind

/-- A cell of log-width `h ≤ 1` lies in `[U, eU]`, `U = e^{jh}`. -/
lemma mem_cell {h : ℝ} (hh₀ : 0 < h) (hh₁ : h ≤ 1) {n : ℕ} (hn : 0 < n) {j : ℤ}
    (hj : cell h n = j) :
    Real.exp (j * h) ≤ n ∧ (n : ℝ) ≤ Real.exp 1 * Real.exp (j * h) := by
  have h₁ := Int.floor_le (Real.log n / h)
  have h₂ := Int.lt_floor_add_one (Real.log n / h)
  rw [show ⌊Real.log n / h⌋ = j from hj] at h₁ h₂
  rw [le_div_iff₀ hh₀] at h₁
  rw [div_lt_iff₀ hh₀] at h₂
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · calc Real.exp (j * h) ≤ Real.exp (Real.log n) := Real.exp_le_exp.mpr h₁
      _ = n := Real.exp_log hn'
  · calc n = Real.exp (Real.log n) := (Real.exp_log hn').symm
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
      _ = _ := Real.exp_add _ _

section
variable (h : ℝ) {Q : ℕ} (j : ℤ) (χ : CharacterIndex Q) (n : ℕ)

/-- The auxiliary factor is bounded by one. -/
lemma norm_cellTest_le :
    ‖cellTest h j χ n‖ ≤ 1 := by
  unfold cellTest charValue
  split_ifs
  · rw [norm_star]
    exact DirichletCharacter.norm_le_one _ _
  · simp

/-- The mark factor is bounded by one. -/
lemma norm_cellMark_le :
    ‖cellMark h j χ n‖ ≤ 1 := by
  unfold cellMark charValue
  split_ifs
  · exact DirichletCharacter.norm_le_one _ _
  · simp

end

/-! ### Each term costs at most the pattern's supremum -/

/-- On the diagonal `D = X` in a good cell, the selected kernel has norm at
least `v_j⁻¹`: the character of modulus `1` contributes `1`. -/
lemma inv_le_norm_selectedKernel (ν : Pattern G J 1 m) (block : G.BigGroup → Bool)
    (s : Bool) {Q : ℕ} (hQ : 0 < Q) {h ξ : ℝ} {j : ℤ} (hj : j ∈ goodCells ν block s h ξ)
    {D : ℕ} (hD : cell h D = j) :
    (selectedCellMass ν block s h j)⁻¹ ≤ ‖selectedKernel ν block s Q h ξ D D‖ := by
  unfold selectedKernel
  dsimp only
  rw [hD, ite_eq_left ⟨rfl, (Finset.mem_filter.mp hj).2⟩]
  let χ₁ : CharacterIndex Q := ⟨⟨0, hQ⟩, 1⟩
  have hone : ‖charValue χ₁ D‖ = 1 := by
    simp [χ₁, charValue, MulChar.one_apply (isUnit_of_subsingleton _)]
  have hv := selectedCellMass_nonneg ν block s h j
  rw [show ∑ χ ∈ primitiveCharacters Q, star (charValue χ D) * charValue χ D = ∑ χ ∈ primitiveCharacters Q, ‖charValue χ D‖ ^ 2 by
      push_cast
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [Complex.star_def, Complex.conj_mul'], norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hv,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
  refine le_mul_of_one_le_right (inv_nonneg.mpr hv) ?_
  calc 1 = ‖charValue χ₁ D‖ ^ 2 := by grind
    _ ≤ _ := Finset.single_le_sum (f := fun χ => ‖charValue χ D‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, DirichletCharacter.isPrimitive_one_level_one⟩)
